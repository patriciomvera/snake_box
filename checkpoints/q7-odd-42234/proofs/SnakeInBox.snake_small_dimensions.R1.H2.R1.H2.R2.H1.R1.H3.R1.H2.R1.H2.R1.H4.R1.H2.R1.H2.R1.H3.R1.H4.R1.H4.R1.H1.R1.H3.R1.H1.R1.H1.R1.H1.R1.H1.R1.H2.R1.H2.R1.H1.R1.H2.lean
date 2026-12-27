import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 208915598770236) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582308) (lf 125355600674856) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956079) (lf 15101288661)) (node (node (lf 117108525703317) (lf 3162383) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 1785946) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 17248821409)) (node (node (lf 981886983952629915) (lf 3522871) (lf 981886983952629915) (lf 981886983952629915)) (lf 11363464596172608667668) (lf 8560262142083443753096) (lf 1044962122311188646)) (node (node (lf 2886000675) (lf 3391851) (lf 2886000675) (lf 2886000675)) (lf 11584825526706189451290) (lf 1513254010252525640) (lf 13429788191944845393964))) (node (node (node (lf 13423149193) (lf 141304358887615) (lf 13423149193) (lf 13423149193)) (node (lf 128104447385737) (lf 136351522422836) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866527) (lf 1135030266031145164)) (node (node (lf 1253401) (lf 3408153) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 125908377215173) (lf 15772475619)) (node (node (lf 12684861589) (lf 3391811) (lf 12684861589) (lf 12684861589)) (lf 1396149973103820822) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 55528088969251) (lf 3506547) (lf 55528088969251) (lf 55528088969251)) (lf 1548349) (lf 186922681647124) (lf 69826438324327))) (node (node (node (lf 1204243) (lf 141304224555201) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 116561118134336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744825) (lf 15101321435)) (node (node (lf 119307280507017) (lf 3227941) (lf 119307280507017) (lf 119307280507017)) (lf 1369129474381430828) (lf 15503794375) (lf 13134568226422340206628)) (node (node (lf 12819112095) (lf 3342673) (lf 12819112095) (lf 12819112095)) (lf 35737953542169) (lf 14027432133) (lf 61030211084331)) (node (node (lf 125905692598437) (lf 3473789) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 14899789974) (lf 140203773452463))) (node (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 1638472) (lf 3288703019) (lf 3288703019)) (lf 5570601027) (lf 9371954918371161129118)) (node (node (lf 50031738724379) (lf 3178801) (lf 50031738724379) (lf 50031738724379)) (lf 417811) (lf 119310502125765) (lf 1892455)) (node (node (lf 53330676293657) (lf 3408225) (lf 53330676293657) (lf 53330676293657)) (lf 136902151184553) (lf 100949364644900102929465414) (lf 131407411765419)) (node (node (lf 6912598055) (lf 119856968712216) (lf 6912598055) (lf 6912598055)) (lf 139101174472877) (lf 136904298930377) (lf 206716307046456)))) (node (node (node (node (lf 1335443) (lf 141304224653501) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 136350717116456) (lf 97318121824421) (lf 97318121824421)) (lf 8523341883) (lf 14698586317)) (node (node (lf 954848893111279762) (lf 3293455) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906349229) (lf 125359358771296) (lf 15906349229) (lf 15906349229)) (lf 55531042054213) (lf 7181475939)) (node (node (lf 4093878299) (lf 3522875) (lf 4093878299) (lf 4093878299)) (lf 103916265447589) (lf 58829979639883) (lf 66527500755045)) (node (node (lf 11208532131) (lf 3309933) (lf 11208532131) (lf 11208532131)) (lf 105016045559963) (lf 114912791199944) (lf 130307900350637))) (node (node (node (lf 1417373) (lf 140754603065534) (lf 1417373) (lf 1417373)) (node (lf 128105521160329) (lf 109963645616186) (lf 128105521160329) (lf 128105521160329)) (lf 1144019871287591070) (lf 1135026967093543068)) (node (node (lf 31338296188951) (lf 3162395) (lf 31338296188951) (lf 31338296188951)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 1026937276696404162) (lf 15772442787)) (node (node (lf 2214846491) (lf 3227975) (lf 2214846491) (lf 2214846491)) (lf 1515577) (lf 1053962173398221003) (lf 136904835899593)) (node (node (lf 55528894308389) (lf 3408249) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311931) (lf 14564368581) (lf 69826438324271))) (node (node (node (lf 5570207763) (lf 9482770506747171569856) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 126456722931776) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728433) (lf 15101321423)) (node (node (lf 119307817394325) (lf 3309863) (lf 119307817394325) (lf 119307817394325)) (lf 106114751766697) (lf 15503843527) (lf 128108474425509)) (node (node (lf 14966579355) (lf 3391829) (lf 14966579355) (lf 14966579355)) (lf 66524279119897) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 1026915284316102818) (lf 3383707) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115557187765) (lf 14564368537) (lf 1144045712696787118))) (node (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 123159530176596) (lf 3288703013) (lf 3288703013)) (lf 97322144410151951708749891) (lf 193520556818464)) (node (node (lf 10404368998033204142098) (lf 3309873) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148170915) (lf 119310502125705) (lf 13208364209916567371814)) (node (node (lf 106113677910173) (lf 3375461) (lf 106113677910173) (lf 106113677910173)) (lf 1116998273120764072) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 127005338443943) (lf 128653061865496) (lf 127005338443943) (lf 127005338443943)) (lf 7084401006900703232156) (lf 9150593986187708924056) (lf 141303956054201)))) (node (node (node (node (lf 1122313) (lf 2089087) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 105565196386356) (lf 128104984289447) (lf 128104984289447)) (lf 8523341855) (lf 16980336797)) (node (node (lf 1677910035) (lf 3227925) (lf 1677910035) (lf 1677910035)) (node (lf 3288719399) (lf 136354475212896) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 6913024067)) (node (node (lf 10478020867438799962132) (lf 3309885) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 846777897163571364) (lf 113813212455107) (lf 66527500754985)) (node (node (lf 11476983971) (lf 3285391) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 5704933443) (lf 139104127590573))) (node (node (node (lf 385055) (lf 141304359002361) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 125356808634426) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96716463925156082222497824) (lf 69825498701915)) (node (node (lf 10330428900450345598984) (lf 3490077) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040452263) (lf 139653681234026) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 57731139264549)) (node (node (lf 2080595991) (lf 3457353) (lf 2080595991) (lf 2080595991)) (lf 8120639541) (lf 7315497035) (lf 1117020816129425608)) (node (node (lf 10773348927599370608674) (lf 3506553) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 68723570860077) (lf 118761551593620) (lf 13503584176538449985582))) (node (node (node (lf 10403094675) (lf 3162371) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 138551351017536) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545776) (lf 140202833862815)) (node (node (lf 6789122479188201341064) (lf 3457321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105564995944616) (lf 44535120453641) (lf 130307766132901)) (node (node (lf 8191210140627843104918) (lf 3539285) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279021593) (lf 5436465223) (lf 131407546245347)) (node (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (lf 103916399665325) (lf 16711885001) (lf 679987))) (node (node (node (lf 10182981046451145187346) (lf 3211529) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315234853) (lf 1736788) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 15101321433)) (node (node (lf 120407060603027) (lf 3473717) (lf 120407060603027) (lf 120407060603027)) (lf 837768498751226002) (lf 119310502109321) (lf 128108608643271)) (node (node (lf 123708011454621) (lf 3506533) (lf 123708011454621) (lf 123708011454621)) (lf 1531963) (lf 14966972615) (lf 68726792478821)) (node (node (lf 126455515512999) (lf 139648178307096) (lf 126455515512999) (lf 126455515512999)) (lf 1564735) (lf 1558297154224275482) (lf 140754200232120)))) (node (node (node (node (lf 145140367032329) (lf 210015244501054) (lf 145140367032329) (lf 145140367032329)) (node (lf 97318121808009) (lf 125356405981236) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117051) (lf 16980385997)) (node (node (lf 10268893331) (lf 3211543) (lf 10268893331) (lf 10268893331)) (node (lf 7449468971) (lf 128658162139236) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 15504023779)) (node (node (lf 1286299) (lf 3408193) (lf 1286299) (lf 1286299)) (lf 846777897163456660) (lf 129206375243971) (lf 57731139051561)) (node (node (lf 15235113123) (lf 3359091) (lf 15235113123) (lf 15235113123)) (lf 855787295844221082) (lf 12470404363979179180050) (lf 1135037413930401964))) (node (node (node (lf 1433759) (lf 141304358969537) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 136351925076026) (lf 58827831877675) (lf 58827831877675)) (lf 11806208974138999439392) (lf 69825364451407)) (node (node (lf 101715094462613) (lf 3391779) (lf 101715094462613) (lf 101715094462613)) (node (lf 26941189365801) (lf 138555109113976) (lf 26941189365801) (lf 26941189365801)) (lf 13490512067) (lf 59930430971973)) (node (node (lf 6375596055) (lf 3457359) (lf 6375596055) (lf 6375596055)) (lf 3825541145) (lf 14027432139) (lf 1117020815994978472)) (node (node (lf 99517413499043) (lf 3375485) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311925) (lf 14899937478) (lf 131407411994799))) (node (node (node (lf 12013756563) (lf 3227907) (lf 12013756563) (lf 12013756563)) (node (lf 837765199746654370) (lf 123158724870216) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602263833815416992) (lf 140202699612367)) (node (node (lf 7969822190145161576584) (lf 3244331) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3557187619) (lf 12101532530700077023300) (lf 1062977070778040484)) (node (node (lf 53330676293663) (lf 3490139) (lf 53330676293663) (lf 53330676293663)) (lf 101716973658265) (lf 7449731147) (lf 130307900334251)) (node (node (lf 56628003282983) (lf 102264782405656) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021021) (lf 123709622493337) (lf 2039929))) (node (node (node (lf 99516339626131) (lf 3244301) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 123159932829786) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 17248821465)) (node (node (lf 120409073901723) (lf 3408183) (lf 120409073901723) (lf 120409073901723)) (lf 11363464596172608782372) (lf 7969930299079227113608) (lf 131407143526599)) (node (node (lf 1008911880453062808) (lf 3424615) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 94902964506261946789871642) (lf 1712209) (lf 68726792478765)) (node (node (lf 22542605918217) (lf 109962437656616) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956091) (lf 14967070875) (lf 2072701))))) (node (node (node (node (node (lf 548883) (lf 208915598770236) (lf 548883) (lf 548883)) (node (lf 89464347826474012186542088) (lf 126455112319016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956063) (lf 15101288653)) (node (node (lf 117110136316053) (lf 3211535) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 136354072559706) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 9445746397715736690848)) (node (node (lf 981886983818403986) (lf 3359035) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973740197) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 3422871587) (lf 3457387) (lf 3422871587) (lf 3422871587)) (lf 11584834533905444192282) (lf 1513262256791076940) (lf 13429788191944442740780))) (node (node (node (lf 368669) (lf 141304358756543) (lf 368669) (lf 368669)) (node (lf 101716705222793) (lf 138550545711156) (lf 101716705222793) (lf 101716705222793)) (lf 864796144299262110) (lf 1008926177527169180)) (node (node (lf 18143619768341) (lf 3424537) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 15504007363)) (node (node (lf 1286293) (lf 3293509) (lf 1286293) (lf 1286293)) (lf 1396146674166186006) (lf 129207314768067) (lf 136904835915977)) (node (node (lf 55528894275619) (lf 3539315) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026805) (lf 1531270608053633044) (lf 61030076833871))) (node (node (node (lf 1543675923) (lf 141303956119745) (lf 1543675923) (lf 1543675923)) (node (lf 10994736881380318609451) (lf 119859653066816) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744817) (lf 123710025195727)) (node (node (lf 119309428007063) (lf 3309861) (lf 119309428007063) (lf 119309428007063)) (lf 97318524526761) (lf 13893165251) (lf 13134550210374361710628)) (node (node (lf 14966595743) (lf 3162451) (lf 14966595743) (lf 14966595743)) (lf 66524816023605) (lf 1712333) (lf 59930565173323)) (node (node (lf 125906229469349) (lf 3506557) (lf 125906229469349) (lf 125906229469349)) (lf 95507501207548606221221916) (lf 15101272277) (lf 1144045712696983758))) (node (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 138551887888456) (lf 3020251173) (lf 3020251173)) (lf 6644342851) (lf 1843297)) (node (node (lf 50031738740763) (lf 3211569) (lf 50031738740763) (lf 50031738740763)) (lf 3959840803) (lf 128106595147973) (lf 61029942616103)) (node (node (lf 10625612834976808796184) (lf 3440993) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 136902151184537) (lf 14027448523) (lf 129207851638955)) (node (node (lf 10847144907794660253730) (lf 123155503644696) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 139101174472861) (lf 123709622395033) (lf 206716307046456)))) (node (node (node (node (lf 1597587) (lf 17249050813) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 138549740404776) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705583) (lf 16980336853)) (node (node (lf 954862087519248530) (lf 3326223) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8707709976289488486564) (lf 126458870415456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 2214830101) (lf 3178813) (lf 2214830101) (lf 2214830101)) (lf 103916265447573) (lf 58829979607107) (lf 57731273498697)) (node (node (lf 11476967587) (lf 3342701) (lf 11476967587) (lf 11476967587)) (lf 103916399648923) (lf 123159329751244) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 140754602934462) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1144019321196232862) (lf 1135030265628426396)) (node (node (lf 18143619751945) (lf 3195163) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 1917034) (lf 12819226795) (lf 12819226795)) (lf 1026937276964839618) (lf 8634112179769926238370)) (node (node (lf 2214846487) (lf 3342663) (lf 2214846487) (lf 2214846487)) (lf 4362543157) (lf 1679437) (lf 136904835899561)) (node (node (lf 55528894341157) (lf 3424633) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 14564368533) (lf 69826438291535))) (node (node (node (lf 1812127763) (lf 1157564759124213952) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 128655746220096) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 17114603743)) (node (node (lf 101715094446217) (lf 3375401) (lf 101715094446217) (lf 101715094446217)) (lf 97318457409704) (lf 1035941177416278210) (lf 130307497681061)) (node (node (lf 12819095703) (lf 3424597) (lf 12819095703) (lf 12819095703)) (lf 35737953443865) (lf 1941709) (lf 13355938164705535475754)) (node (node (lf 1026919682362613922) (lf 3408255) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115557187757) (lf 15101272265) (lf 1144045712428351662))) (node (node (node (lf 46732801155093) (lf 3547567) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 125358553464916) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 1585320401457250336)) (node (node (lf 102815008792731) (lf 3375413) (lf 102815008792731) (lf 102815008792731)) (lf 12148170899) (lf 128106595147913) (lf 13208337187768711561254)) (node (node (lf 106113677910169) (lf 3391845) (lf 106113677910169) (lf 106113677910169)) (lf 1116998273120764056) (lf 13893198023) (lf 1062978719843958954)) (node (node (lf 127005338427555) (lf 1245208) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401632412) (lf 1794139) (lf 136904835801273)))) (node (node (node (node (lf 40134926082057) (lf 69826438225983) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 109963242962996) (lf 101716168335497) (lf 101716168335497)) (lf 96114251527134608856825886) (lf 15101239501)) (node (node (lf 2080579607) (lf 3277077) (lf 2080579607) (lf 2080579607)) (node (lf 4228259887) (lf 138553498501216) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 6913024035)) (node (node (lf 10805813403) (lf 3309887) (lf 10805813403) (lf 10805813403)) (lf 846777897163571348) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 12013854883) (lf 3309935) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 5704933395) (lf 1135037413930598604))) (node (node (node (lf 647199) (lf 141304359002337) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 126456320278586) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568176) (lf 53332690034719)) (node (node (lf 10330428900450345582600) (lf 3178785) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040583343) (lf 2031736) (lf 16040583343) (lf 16040583343)) (lf 56630151028807) (lf 59930162520133)) (node (node (lf 4228112411) (lf 3162443) (lf 4228112411) (lf 4228112411)) (lf 4362543145) (lf 5436448837) (lf 1117020816129425576)) (node (node (lf 95119098552483) (lf 3539321) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 14967054535) (lf 13503584176538181550126))) (node (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 129204361715875) (lf 139650862661696) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545760) (lf 14967070927)) (node (node (lf 7969714099905612644488) (lf 3522857) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1466419) (lf 57729796874309) (lf 128108474179749)) (node (node (lf 1318945) (lf 3359067) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 6376005711) (lf 131407546245323)) (node (node (lf 2751782947) (lf 3539327) (lf 2751782947) (lf 2751782947)) (lf 103916399665309) (lf 14564270233) (lf 203416228479026))) (node (node (node (lf 86321931657363) (lf 3227913) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 136353669906516) (lf 7315365933) (lf 7315365933)) (lf 15235342531) (lf 15101321425)) (node (node (lf 120409073885339) (lf 3506485) (lf 120409073885339) (lf 120409073885339)) (lf 1482805) (lf 128106595131529) (lf 131407277777095)) (node (node (lf 123708011454617) (lf 3539301) (lf 123708011454617) (lf 123708011454617)) (lf 34638710399003) (lf 16040714439) (lf 59930565189709)) (node (node (lf 126455515504802) (lf 98967321215016) (lf 126455515504802) (lf 126455515504802)) (lf 4362592315) (lf 1558297154224209946) (lf 136904768684216)))) (node (node (node (node (lf 110512261243017) (lf 1720444884026638398) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 126455917625396) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117039) (lf 16980385949)) (node (node (lf 10671562903) (lf 3227927) (lf 10671562903) (lf 10671562903)) (node (lf 4228243495) (lf 1867876) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 15772459235)) (node (node (lf 10805813397) (lf 3440961) (lf 10805813397) (lf 10805813397)) (lf 4228177943) (lf 129207314784459) (lf 66527500509225)) (node (node (lf 8338730055520019054755) (lf 3391859) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844155546) (lf 1744981) (lf 9298226494919463764140))) (node (node (node (lf 1695903) (lf 141304358772929) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 138550948364346) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421881) (lf 69825364451359)) (node (node (lf 119307280507029) (lf 3522851) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737416622121) (lf 139654620758136) (lf 35737416622121) (lf 35737416622121)) (lf 127007083520195) (lf 59930430971941)) (node (node (lf 6375858207) (lf 3178833) (lf 6375858207) (lf 6375858207)) (lf 8120639529) (lf 13758980293) (lf 1925227)) (node (node (lf 125905692565667) (lf 3391869) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311917) (lf 122060287819926) (lf 140203773485263))) (node (node (node (lf 801725406134829203) (lf 3260675) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1053937981860438178) (lf 125357748158536) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 140202699612319)) (node (node (lf 7969822190145161560200) (lf 3260715) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3557187603) (lf 12101532526851584983048) (lf 1044961022799544484)) (node (node (lf 35736342732825) (lf 3318163) (lf 35736342732825) (lf 35736342732825)) (lf 136901614280873) (lf 6375989319) (lf 130307900137643)) (node (node (lf 6912548903) (lf 105563317338136) (lf 6912548903) (lf 6912548903)) (lf 106115557138605) (lf 136903762026697) (lf 25233924200))) (node (node (node (lf 117108525670547) (lf 3260685) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 125358956118106) (lf 12684992683) (lf 12684992683)) (lf 46734143692867) (lf 15101272225)) (node (node (lf 120409073868947) (lf 3424567) (lf 120409073868947) (lf 120409073868947)) (lf 11363464596172608782356) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 1335331) (lf 3457383) (lf 1335331) (lf 1335331)) (lf 11584834534455804051498) (lf 53331750412365) (lf 68726792429645)) (node (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (lf 4362592303) (lf 14698504347) (lf 25502392428))))) (node (node (node (node (node (lf 548899) (lf 208915598770236) (lf 548899) (lf 548899)) (node (lf 89464347826477860678582280) (lf 128654135607336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4228341807) (lf 16980386011)) (node (node (lf 117110136348821) (lf 3244303) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 138553095848026) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 1859683)) (node (node (lf 1286173) (lf 3391803) (lf 1286173) (lf 1286173)) (lf 101716973740181) (lf 50033081294923) (lf 1071983720075411622)) (node (node (lf 6644129827) (lf 3178861) (lf 6644129827) (lf 6644129827)) (lf 105016045559987) (lf 114912858317001) (lf 139104127639781))) (node (node (node (lf 630813) (lf 140203773386943) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 139650057355316) (lf 128105521225897) (lf 128105521225897)) (lf 1144019871287689390) (lf 1135030266031145116)) (node (node (lf 13745439023113) (lf 3490073) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819243183) (lf 1884262) (lf 12819243183) (lf 12819243183)) (lf 954875284611965122) (lf 15504007331)) (node (node (lf 1548445) (lf 3342661) (lf 1548445) (lf 1548445)) (lf 1396149973103722518) (lf 981897982156300482) (lf 136904835915945)) (node (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026797) (lf 1531270608053633044) (lf 61030076833839))) (node (node (node (lf 1812111379) (lf 1157564759124410592) (lf 1812111379) (lf 1812111379)) (node (lf 96218878664867) (lf 123158187999296) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744801) (lf 140202833862875)) (node (node (lf 88520954912905) (lf 3211559) (lf 88520954912905) (lf 88520954912905)) (lf 106114751783085) (lf 127007486173379) (lf 13134568226422339960868)) (node (node (lf 10671579287) (lf 3277139) (lf 10671579287) (lf 10671579287)) (lf 31339638497305) (lf 15906513101) (lf 61030076801067)) (node (node (lf 125906229502117) (lf 3539325) (lf 125906229502117) (lf 125906229502117)) (lf 95509714830349899919622172) (lf 14564368585) (lf 1144045712696983726))) (node (node (node (lf 46732801122323) (lf 3449251) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009387) (lf 139651399532616) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 53332689952801)) (node (node (lf 50031738707987) (lf 3244337) (lf 50031738707987) (lf 50031738707987)) (lf 3959840787) (lf 110514274869385) (lf 61029808365607)) (node (node (lf 10625756950164884652056) (lf 3490145) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136901614182553) (lf 14027448519) (lf 1071986469458690250)) (node (node (lf 96218610196643) (lf 125354526933016) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971885) (lf 136904298930329) (lf 141303956185305)))) (node (node (node (node (lf 1597603) (lf 16980484285) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 139649252048936) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705567) (lf 14698586269)) (node (node (lf 954862087519273109) (lf 3178773) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1433647) (lf 128657893703776) (lf 1433647) (lf 1433647)) (lf 11953868503918762827842) (lf 6778806307)) (node (node (lf 4093911069) (lf 3195197) (lf 4093911069) (lf 4093911069)) (lf 101716973625493) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 12013838499) (lf 3162479) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 123159329734856) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 1153061708313116862) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 119859250413626) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 1826911)) (node (node (lf 10330428900450345598996) (lf 3244315) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (lf 1026937276964864197) (lf 1876069)) (node (node (lf 4228128799) (lf 3408201) (lf 4228128799) (lf 4228128799)) (lf 3825639465) (lf 5436448843) (lf 128108474212521)) (node (node (lf 10773132750418941878306) (lf 3449251) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 33539064504349) (lf 119311307415701) (lf 69826438291503))) (node (node (node (lf 5570224147) (lf 1157564758855778496) (lf 5570224147) (lf 5570224147)) (node (lf 129204227498147) (lf 1572928) (lf 129204227498147) (lf 129204227498147)) (lf 141300197630113) (lf 15101321375)) (node (node (lf 119307280490633) (lf 3408169) (lf 119307280490633) (lf 119307280490633)) (lf 105564995961004) (lf 1646665) (lf 125909316706469)) (node (node (lf 14966579351) (lf 3473749) (lf 14966579351) (lf 14966579351)) (lf 66524816023593) (lf 1695823) (lf 13355929156955920744490)) (node (node (lf 1026919682631049378) (lf 3441023) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115557187741) (lf 16711950553) (lf 811091))) (node (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 126458065109076) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 1585320401457250336)) (node (node (lf 120407194837147) (lf 3391797) (lf 120407194837147) (lf 120407194837147)) (lf 12550824099) (lf 128107132035269) (lf 13208364209916567142438)) (node (node (lf 123708011454623) (lf 3424613) (lf 123708011454623) (lf 123708011454623)) (lf 1116994424494424216) (lf 14966972619) (lf 1071985919098699946)) (node (node (lf 95668787273890) (lf 136349643374616) (lf 95668787273890) (lf 95668787273890)) (lf 9298010295745849426076) (lf 52232909905947) (lf 140754200363224)))) (node (node (node (node (lf 145138219417609) (lf 210015244632158) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160359) (lf 116560312827956) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405487) (lf 16980386005)) (node (node (lf 1252017190694215698) (lf 3293461) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 7449485359) (lf 139653010145376) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 7181459523)) (node (node (lf 10537361557) (lf 3350935) (lf 10537361557) (lf 10537361557)) (lf 828761849185206420) (lf 129206509478091) (lf 66527500738633)) (node (node (lf 15235080355) (lf 3342703) (lf 15235080355) (lf 15235080355)) (lf 7010609527555859234970) (lf 6107586627) (lf 1135037413930598572))) (node (node (node (lf 647215) (lf 141304359002305) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 128655343566906) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568160) (lf 69825498701903)) (node (node (lf 88520954929301) (lf 3211553) (lf 88520954929301) (lf 88520954929301)) (node (lf 8781505959783715651750) (lf 2064508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1468216364308684866) (lf 59930162520101)) (node (node (lf 6375596059) (lf 3195211) (lf 6375596059) (lf 6375596059)) (lf 4362543129) (lf 7315529805) (lf 1049465172316979368)) (node (node (lf 99517145063587) (lf 3187075) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977645) (lf 14967054487) (lf 140203773485287))) (node (node (node (lf 10403111059) (lf 3195139) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 116561655005256) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595480224) (lf 17114587355)) (node (node (lf 7969822190145161576596) (lf 3162411) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 434227) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 35736342749209) (lf 3391835) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 7449747535) (lf 131407546245291)) (node (node (lf 56627600613411) (lf 92369177608216) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021045) (lf 16711884953) (lf 1859763))) (node (node (node (lf 99516071190675) (lf 3178765) (lf 99516071190675) (lf 99516071190675)) (node (lf 90673421238059478307651620) (lf 138552693194836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15235375299) (lf 17248821471)) (node (node (lf 102815008776339) (lf 3522869) (lf 102815008776339) (lf 102815008776339)) (lf 33538661834773) (lf 128107668906121) (lf 131407277777063)) (node (node (lf 1008894837821505688) (lf 3359079) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 33539064487963) (lf 16040845519) (lf 59930565189677)) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 35738356244527) (lf 1558295504352788506) (lf 1153058409375531192)))) (node (node (node (node (lf 11275534473) (lf 1720444884026638398) (lf 11275534473) (lf 11275534473)) (node (lf 101716168319113) (lf 128654940913716) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117023) (lf 16980287693)) (node (node (lf 10671546515) (lf 3277079) (lf 10671546515) (lf 10671546515)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 117111747322053) (lf 15369789635)) (node (node (lf 12684894365) (lf 3522881) (lf 12684894365) (lf 12684894365)) (lf 11437260579666500304918) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 1351717) (lf 3424627) (lf 1351717) (lf 1351717)) (lf 846779546229620890) (lf 46734814781461) (lf 1135037413527748780))) (node (node (node (lf 1695919) (lf 141304224751841) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 139650460008506) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 12913153249393756454942)) (node (node (lf 119307817394327) (lf 3178789) (lf 119307817394327) (lf 119307817394327)) (node (lf 35737416605737) (lf 139654889193596) (lf 35737416605737) (lf 35737416605737)) (lf 13893181639) (lf 57731139018789)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (lf 8120639513) (lf 1679563) (lf 61030211084387)) (node (node (lf 125906229436579) (lf 3416479) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311901) (lf 14899937430) (lf 140203773485231))) (node (node (node (lf 1220629) (lf 3293443) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 126457259802696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4765294659) (lf 17114587343)) (node (node (lf 1269787) (lf 3309867) (lf 1269787) (lf 1269787)) (lf 483379) (lf 12101532530700077023240) (lf 1062975421309026468)) (node (node (lf 53328528777241) (lf 3342687) (lf 53328528777241) (lf 53328528777241)) (lf 136901614280857) (lf 7449731143) (lf 131407411962059)) (node (node (lf 3154436131) (lf 109961363914776) (lf 3154436131) (lf 3154436131)) (lf 106115557138589) (lf 119311307448473) (lf 206716307046456))) (node (node (node (lf 117110136283283) (lf 3293453) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 126458467762266) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 17248821457)) (node (node (lf 837756402579759250) (lf 3473719) (lf 837756402579759250) (lf 837756402579759250)) (lf 11363446580124630417428) (lf 8560262138234951729288) (lf 1071984270166999238)) (node (node (lf 2617548835) (lf 3506535) (lf 2617548835) (lf 2617548835)) (lf 11584834534455804051482) (lf 53331750412361) (lf 68726792429613)) (node (node (lf 57727649128485) (lf 119858042454056) (lf 57727649128485) (lf 57727649128485)) (lf 4362592287) (lf 122610245001371) (lf 208915598770236))))) (node (node (node (node (node (lf 141841429446674) (lf 17249050861) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347826477860678565896) (lf 1376296) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4228341791) (lf 15101288605)) (node (node (lf 810733705035423890) (lf 3260687) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906218149) (lf 139652607492186) (lf 15906218149) (lf 15906218149)) (lf 55530505183301) (lf 6913040483)) (node (node (lf 1946378261) (lf 3440955) (lf 1946378261) (lf 1946378261)) (lf 99517816152213) (lf 58829979623499) (lf 1908841)) (node (node (lf 87650737709102135901454371) (lf 3195245) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559979) (lf 123709085556937) (lf 130307900350669))) (node (node (node (lf 147339658756124) (lf 140754603065566) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289417) (lf 105565599039546) (lf 128104984289417) (lf 128104984289417)) (lf 1144019871287689374) (lf 1135030266031079580)) (node (node (lf 18143619768329) (lf 3522841) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 1026932878649893058) (lf 15772442819)) (node (node (lf 1302559) (lf 3211591) (lf 1302559) (lf 1302559)) (lf 1396149972701069334) (lf 1053955576194228418) (lf 128108608430249)) (node (node (lf 55528357437477) (lf 3375481) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026781) (lf 186922681532436) (lf 69826438324303))) (node (node (node (lf 3422724115) (lf 1157564759124410560) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 125357211287616) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728441) (lf 123710025195679)) (node (node (lf 101715631349909) (lf 3227943) (lf 101715631349909) (lf 101715631349909)) (lf 106114751783081) (lf 15503777987) (lf 128108474425541)) (node (node (lf 12819095707) (lf 3375445) (lf 12819095707) (lf 12819095707)) (lf 66524279119913) (lf 1679557) (lf 61030076604459)) (node (node (lf 810742502202319010) (lf 3359103) (lf 810742502202319010) (lf 810742502202319010)) (lf 95509714816837451367415836) (lf 16711885013) (lf 1076488969238724782))) (node (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 119860995244116) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 193520556818512)) (node (node (lf 10404224882845128286226) (lf 3260721) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550840499) (lf 128107668906183) (lf 13208364209916567371846)) (node (node (lf 10625756967207516225564) (lf 3514795) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 864792845361676440) (lf 14966989007) (lf 1071986469458690218)) (node (node (lf 127004935774371) (lf 126454038577176) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 136903761928345) (lf 141303956185273)))) (node (node (node (node (lf 13020446866) (lf 140754468831420) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402149) (lf 102266661453876) (lf 128104447402149) (lf 128104447402149)) (lf 8523341871) (lf 16980336845)) (node (node (lf 1237015) (lf 3195157) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 1835104) (lf 3288719403) (lf 3288719403)) (lf 11953940561512800755778) (lf 7181492323)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (lf 103915996881045) (lf 12175328513094859710530) (lf 66527500755017)) (node (node (lf 15235063971) (lf 3244399) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 6107603027) (lf 139104127590605))) (node (node (node (lf 13691617436) (lf 140203706269886) (lf 13691617436) (lf 13691617436)) (node (lf 8560081976655523119240) (lf 123157785346106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260913) (lf 53332690034767)) (node (node (lf 10330428896601853558792) (lf 3277083) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819226791) (lf 138554169589866) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 59930430972003)) (node (node (lf 6375612447) (lf 3424585) (lf 6375612447) (lf 6375612447)) (lf 3825639449) (lf 5167996997) (lf 136904835670185)) (node (node (lf 10773348923201055662114) (lf 3473785) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570860085) (lf 14295802005) (lf 13503516619794991923246))) (node (node (node (lf 10134659219) (lf 1157563659344150720) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 136352327729216) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 140202833862863)) (node (node (lf 119309428007061) (lf 3424553) (lf 119309428007061) (lf 119309428007061)) (lf 105564995961000) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 14966841503) (lf 3490133) (lf 14966841503) (lf 14966841503)) (lf 66524816023577) (lf 5436465227) (lf 13355938164155175485482)) (node (node (lf 1026919682631073957) (lf 3473791) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139101174472891) (lf 15101272217) (lf 811059))) (node (node (node (lf 10182836931263069331474) (lf 3178761) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094009381) (lf 128657088397396) (lf 4094009381) (lf 4094009381)) (lf 15235326147) (lf 193520556703776)) (node (node (lf 102814874558611) (lf 3424565) (lf 102814874558611) (lf 102814874558611)) (lf 12550824083) (lf 128107668906181) (lf 13208364209366475784230)) (node (node (lf 106113677893785) (lf 3457381) (lf 106113677893785) (lf 106113677893785)) (lf 1116998273120665752) (lf 16040714443) (lf 1941613)) (node (node (lf 126455112851618) (lf 138548666662936) (lf 126455112851618) (lf 126455112851618)) (lf 9298023808193998979228) (lf 1558297154224275530) (lf 140754200363192)))) (node (node (node (node (lf 145140366901257) (lf 210015244632126) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447402121) (lf 123157382692916) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405471) (lf 15101239453)) (node (node (lf 87421443301523) (lf 3162391) (lf 87421443301523) (lf 87421443301523)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 7181459491)) (node (node (lf 12684861595) (lf 3375425) (lf 12684861595) (lf 12684861595)) (lf 846776247694688404) (lf 120410282221763) (lf 66527500738601)) (node (node (lf 12013887651) (lf 3482023) (lf 12013887651) (lf 12013887651)) (lf 855787295844221098) (lf 6107586579) (lf 1067481769849749676))) (node (node (node (lf 148439304618014) (lf 141304358969569) (lf 148439304618014) (lf 148439304618014)) (node (lf 1400875) (lf 1523770) (lf 1400875) (lf 1400875)) (lf 11806208975238511067168) (lf 69825498701855)) (node (node (lf 84122774184073) (lf 3277089) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450033) (lf 2080894) (lf 1450033) (lf 1450033)) (lf 113812943986883) (lf 55531981545509)) (node (node (lf 4228112407) (lf 3342667) (lf 4228112407) (lf 4228112407)) (lf 8120705081) (lf 7315497029) (lf 1117020816129196200)) (node (node (lf 125905424130211) (lf 3219847) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977629) (lf 14966907031) (lf 131407411994831))) (node (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 119860189937736) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933327044768) (lf 14967070879)) (node (node (lf 7969822186296669536392) (lf 3195179) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959857203) (lf 57729259970569) (lf 1062977070778040516)) (node (node (lf 53328528793625) (lf 3440987) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184565) (lf 6375989323) (lf 130307900334283)) (node (node (lf 3154452519) (lf 98966247473176) (lf 3154452519) (lf 3154452519)) (lf 139100906021037) (lf 136904298930389) (lf 1851570))) (node (node (node (lf 117108257235091) (lf 3195149) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 139652204838996) (lf 11879686315) (lf 11879686315)) (lf 1017924579749298371) (lf 141302345490641)) (node (node (lf 120407194820755) (lf 3359031) (lf 120407194820755) (lf 120407194820755)) (lf 29140480991253) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 1008911880453079196) (lf 3408231) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 33539064422427) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 26940786663461) (lf 105564391079976) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244511) (lf 14967070923) (lf 1153058409375531192)))) (node (node (node (node (lf 13423018121) (lf 141304358887647) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160357) (lf 1474612) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866543) (lf 16980287645)) (node (node (lf 86871620378770) (lf 3375385) (lf 86871620378770) (lf 86871620378770)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 15369789603)) (node (node (lf 1319069) (lf 3547567) (lf 1319069) (lf 1319069)) (lf 1396149973103820838) (lf 129206509461699) (lf 128108608659657)) (node (node (lf 29139809902627) (lf 3473779) (lf 29139809902627) (lf 29139809902627)) (lf 855786745484361882) (lf 186922681647172) (lf 1957999))) (node (node (node (lf 13825851550) (lf 141304224751809) (lf 13825851550) (lf 13825851550)) (node (lf 10994520702001000833058) (lf 109964048269376) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389089) (lf 12913288357382577569822)) (node (node (lf 101715094462601) (lf 3195173) (lf 101715094462601) (lf 101715094462601)) (lf 1369121227842879528) (lf 127007486189767) (lf 13134568226422340206660)) (node (node (lf 10805829783) (lf 3244369) (lf 10805829783) (lf 10805829783)) (lf 35737953542185) (lf 15906480331) (lf 61030211084363)) (node (node (lf 99517413531813) (lf 3441021) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 14497136790) (lf 140203773452495))) (node (node (node (lf 15944596496403) (lf 3326211) (lf 15944596496403) (lf 15944596496403)) (node (lf 1417261) (lf 128656283091016) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 17114587295)) (node (node (lf 50029725442067) (lf 3522861) (lf 50029725442067) (lf 50029725442067)) (lf 417827) (lf 12101532530700077006856) (lf 1062977070777794724)) (node (node (lf 53330676293661) (lf 3375457) (lf 53330676293661) (lf 53330676293661)) (lf 106115288604825) (lf 7449862223) (lf 131407411962027)) (node (node (lf 6912532515) (lf 116558433779736) (lf 6912532515) (lf 6912532515)) (lf 139101174472885) (lf 136903762026649) (lf 25233924152))) (node (node (node (lf 99516339658901) (lf 3326221) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 128657491050586) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 15101206689)) (node (node (lf 981871590655615122) (lf 3506487) (lf 981871590655615122) (lf 981871590655615122)) (lf 11363464594523139899412) (lf 8560262142083443769480) (lf 1071984270166999206)) (node (node (lf 2885984291) (lf 3539303) (lf 2885984291) (lf 2885984291)) (lf 11584834534455803985946) (lf 53331750395977) (lf 13429720636300764741676)) (node (node (lf 89462576903014139050622984) (lf 123156577386536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8523358271) (lf 122060489179290) (lf 25502392380))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afa66cc3f3064131d60b08c7499af1dc43fe4cd583b61baa669c5910b262bea668caf3064123de344877309161afa44fc8f71392227a667c2dd0fa5333618f8ccb96f223ea58cc15b00ce02b242ac9b710a9215e42b848316312c165828036999309bc1348438998f0b54190474f8e9e1d2c298850c998b1e8462c4cc382b20ff421b4cc180ce0bea65fc3a3086932f61a182d707460be243ac875004d32ee1a487de99730ee41a18cb7995e1ffa56dcadb135532d603585a099671c5424486be95ff2e9435f485390a62bfa658c9b110d21682657c9bf10cb21944d587de995b0ee43ff4cab80d60bea654c489194f1afc4b7859e994b00dc3d7888912b6264a11cc239047a17c42f780e101ca328e285850715f532865cc86c0926726d44994c9f88da14ec2554c9d8ffe326e4dc8c9990da271c5744bad80ae027a1f1c3e31759325e30c8be5101e186c5d64c958a7a1492649c827105610745a3479b8a9600bc30d879a9923151c2524c8f8b9a2a22646c547095532066408a9a99173214644c7911621321e34c86da990b203c1f08b1099070d1400980b29903298438c8a0698ff18c45414c7d827e052c22a4b118c222c4263dc35f02e6036263cc3df0625311e25f86fc91db311c4764c778b9216fa63ac3f3086931ce24a86da98e32cd43ed4c6f859208d2636c9a9159131ae4d487da98d307941184c67939a31965fe87da9263265c4984c63972a1f6a630c76f0dad317e0e8870498bb2e744d44c5b850a00ba62cc3ff102d315e34281d10dfd31561ae87f098a70d743f74c51973a169a627c7fb189b2e444dc4c4b8baa1fca624c8070dad311e4de88cc988b0ffc40c4c4396ba25a2486c9b7121931061f2880e987f1a6c3eb4c0f8aa6303a445c2e707920c42430c03710c2222a61ec7d50ecd30ee07d85fe929325244de8960987311ac2654c378f56205261ac2d505f930ce07d839e91a721ac46948cf935a233a618c819172225a2617c301185b309c3ff4c2b974a2d62614c4a10dad309e56c88ee984b2b644a54c238d0e1b9a610c6870dd5307e4b588cc983b197460dc7bf104d306626086fc982f2e444af4c15855e00fa609c86512c530466048918981f155440a4c0d92160f12605c3570fe130264de88ec980f1c3c3f04c058c8216f24b5c9bd12d5300e4d888a592ce22925bccb79102d30063d086ee97ff23dc4e4891697fb21944d548a9936a22a25fdc72f17352fe60a7842897ef20642af881697eb192c4154bf385ce0e625f8c03701d2220c455c9b711552fbe1ea839897db128c0174beb87521ffa468c8f10406219e43388d097d31f4c47589c913312f9e32985210bfd2f963c8802e97c720e45f0c72517bf0d843f74bdd8ffe2f6e4d48bd9937a26ea431c86313761ffa5ebc5cd17ab210c3f64bd3972223aa5e8c5c70fe52f3e2e387f0979b0d5c3f74bcb8ba21fb25e4c31f178f2bc44754bc588322baa5e1c86312ed2f063188818977f18b42de4bbd8b862eee32585bc96e32dc41014bb98cae17025dbc3d5101d23d643588f4976b19544154bb385fa2ec64768863175f26a43ef4bad87c200ba5d5c7e1175326a44de88ed05f9253e2d1886990d2253a5d3c83f0fe12e962d1896f92de265c4a64ba385fa2e864a7896711e52e7e4968b9d937a25225cdc35b0fe52e6659188f0972f0d4c0e1822c972b205c5c9c9a7172327244e34b8f8dce2e365ae89a6971719542e04b8989661b9a5c3c931132e26ba5c2c8171707271c43689a70fbd231e4d288c6920721b44814b8189822dca5b8cb7111a12dfe38e87ec96fb1e144074b7b8bb61fb25bcc9ad13992dde2608700925326944944b758d1e1f4a5b9c5c50b7d2dc643389af0fc12dbe43689a70fc12db641d85cb0c961a0a5b5c7e116672ccc4764b69906a2d9e1ef880e96cb22bc46dc99111b52d8e16b83af05f12d8616a832d03b60bf43758b5f91d62d764e4897496b7151c0174b5989121b0a5abc6870d812d5641b85e50fe12d4e25185ad16a30c5c5a7c3dd07b600ba5a6c58f0fa52d2e2e385bc96931b6c36c854909492d1e2b98b3c968b1f042b9803e9687095c3b64b4183ce1c943804b3f8d121dc43a44b3d856600fa59dc24707352ce62108b37883e00fa59ac96b166726f44d44b31863e1ba4597c8fd12f7265c4bd4b2d83be078456fcadf000d2cae02e85a09653108432f882e964f04941cc4b25882e0e62591c86712dd2c86244859e963f076c18f4b1d8a961d9258dc6a10fad2c6642a8006962f218c4a485a0962b21b44a34b138dba1b5c39581c695f3001c0d58af89623183c0174b0f87b22bb2586c2ed16170bbc0074b098ece1db41448b078a7e00ba582c8831607009c580c85710ed2bfe428800695fb1a9c291876a95f7001c57cc02710a226d443a4af7936a214257ac31f15e7269c578c9c911ed2bbe44089b512752bb63c6878b005d2bae17383c907312ba6204881695cf0ee43fe4ae5898216e2571c48914b112de25b8ae18a3a11da56fc03710aa26dc4414add910600da56dc7fb15b321944df4ad7933227244d34ad588de11b43b24ad3866e2932568c07d0b612b3e0da8314959b020c2d84acb949a2b2619b87de958f070c36d4ac595862b1419d8337038627da562c32906222b0e198833714212b065598a9b0e122a9255fc115005d) (q (ReplayFast.packedGroup 6 0x222401b487b910e00da013c87f004d21e643c802690bf21ec013400790be001a42ec85d000d216e42d800690b321640034e5f8e0e1c4450381c30e1e298425086db0d3a1a7c007807d0faa0c5c09286df0512152c0174b438d522d0a72ec6891699346638c8d1898871a1c6214ca98e1632a26acc6a31ab134c602c8d309a2b0d2468a4dd98d0e376271ac69b1c692c661a08b1898031a3c6004bdf8e562f7a5f7c2e717dd34be3868d2e96831a945a04e5b8e52349270ac2791c29396641f8e1a9caf0d5c4454df786a637da6dec53b1b79395639587f29ca717343f84e518d0e1a443498851800e06bc42889b51179393e13b82cc9c9b05841a084349c9704943158e49805a0fba723c01b01b13916290876a96eb161427c499b937a266c5ba4e438a421d92720c5210d421edc3b24e3f8a4215da4c1c997130538f671987de9c77172c2dc4e39881e205a71bc01b01b526060e0823491df26b44774883937a260243bce2b0f4e00dc44189b710ee1fec3bc8777004d38d63c387650a761b5a719c9bb135138c60a483989c5f093c1cb4881910200da716c27d04b538ae1e087fe9c530a7c14e831e9c4f1044712c6371031388e03383c105f521f6013895b10f936566ca832290ab2154003492392b6248a710c62d0b812c060138b0111c530f661e83969c3f0a4c148831e9c3b09541cb4e1b879e203a70cc5e70fed385e0288115011538560c581cc9c27064c0c88396937726f44dd87fc9c2309e41cb4e0f828605d2706c1d10645382e1cd82ed04b538260ef86930dd1381e29f87988feb1cbc2e887f49c0b1e8440a4aef8b022bbc01b4d858c623612701c257072d38066f8844e9bff12e42df4dfd85ce0e5a6fdc72f0fe537e624a86d69bef070c4454d8985de36226fac4b90b7137ce32a882e9be304f408981749bdf1cac3f74ded87421ff26f5c51f08ed37a624f86d69bcf0e7c1cb811716111e563b787668f271e4c01687949bcb0b74204837c9bc700ac01487969b4714f401744278296053c5a54425884e00e42124b79937e258c6d187fe92f32de44bc4de18fbe2ccc17c4ddf8c3e18740174ddd8c32186c017421d843e08742804ddb805600b41f44dd98e121f745c686ea9baf0c5418881210111375651a83a9149532a63438ca89ba70ccc6e8c2dd07e60c7a653c58f194d373e4cd87d2899f133c3334b318d1e2cc26e6c1b70db12e7e5cf84da9b970abc0f64b218b1e2c825a6c489169a1afc591899e9b9300fc59c8dc78cbe20aa6dfc1a91b7e34ba6e2c14b0b81370e005800d1b0d370634386891545307e60f8202910326d44404dbf97320be26dec46d0a4d310e3738c430d7d36ee41788270832213a4c6c9b5131936e616b82f892df167c4b786c29b6f2cbc18f4db59062209a6d9c7710ff536c641c8422929726b44a54daf8f6a209a4b2c1610cd225944b389d1188936b656c86c092db26b44b648a3935a228a6cccd99139d36ae41c87f09b531d8c2ff4da785aa32b41958d9e925f26b44974da58b8a2b926aec3f11ab9368e08686689b431a3c3d08ce89b3f26fc47d83209b3b01f41894d9b85aa0cc46684901923e24025c7cce70d0e2e3a6ccc97b0dcd365e2578d95811e17026c9c00b00aa33ca6c8c05901f9363e00584c7013e17026c6c79f0ecd362e1af844e9b1301541cc4b6f82c219ba4bacb6f12e92e4e5c98814938f271c40c4d8785e21f5a6c2cc671029360e68e88149b032f6c3ee4d7f85ce30fa6bec71d0dfd35464de876f1aa135ee3ed8c5d0b3d35e617587d69aef1a640e187210db535d623c859e9ae70fe440b4d7195e2251a6b7c6890d8135b639086d6910b221401b4d6b95b61f6a6b4cb8f0fb5359e5ed87da938f2dbc4e34c17982e19a26b2c8191ac7347c19049ab82c219a44d587e29ac3259c4b24d5f801603ec6794d5d811e0c826adc52315fa0e4c2ff4d598dae1bcc23b4d57875e1ffa6aac08f00b5354e3b287d5073135464dd87fa9a9f32bc3fd4d4d83b60c8a57bc00715ee22ca66ac68719a9352e5ae89b89a931ffc0d48d47938a23d417c4d458106036a6a1cc4d0ffd35063fd8d3f989a205269ec6690ffe2f644b04d3b85aa0be2682c4af1a0934ce02e8d329a730fc43cf88289a6f01f418b4d3586d2020c1b74d3388f216c2698cd0d0fad34be0d48b5690db269c436897519d11d7e3af839e9a5b175462a4d2b87fe206a694c76f0d7d349e26087230ba213fa692c5d10fe5348e0b086689a4301ac17e4bc383b61f4c3748bc31335347e4e688fb935a23ea68ec9cd1a3726b44bc4d1983520be45cc8b589a2f2744434859e9a2b01ac65887e09a271a843b24d11869e1f7a667cccf063e266c4de88f89a1f0b544ccc86d13321f4a686c00900161aaa609c34f02c21f7c33489ab982626aa685c3a10ffd34261a8871b0fc1341e16a82fa9a0b1e7c3734d03978e0c82680c79f104d31c638a8c7116b133fe19887e099fb0d6c3f74cfb93521f8267ccc710d8133de59a86c095af1f4c56b87e099eb1f7c4d3886d138e3112679c5270bfd33c61fc8bc099df1aac3eb491d93a610d4435c86b123933b63d086e6962b163c5a685a3162a2662675c2dd064133a60ed86e895b32b644b64ce78e121f6a672c3370fc1338e38387da99c31e843744cdf8e2e0cec3f04cdd863e07dc2194cdb890e) (ReplayFast.packedGroup 6 0xb5c3168631150a2a0c53f85c70fe22d2c7618329011e290c1fc8d03132d3b6655a8bd31dc5387e2cc82d7156e15442cd8a0b140227f450286311d8627dc1fc83a3103227344e589d311de23ec5fe890510d60df41bd8e4d01c203944ea85c91c3e282475087dd0e2a1c2438389f914061a847874e1f87460b5c3f88329086636e417d82691c3e068c038824111b6224a2ccc599140d221e76c87dc8b332adc2a88f230b32221c3838ab31d5f171c3f648879d5e166454d81a90d120b5c4b58c0912421b0c2308f2b05fa01244434f2b86522f3c559488783521a244b586c10eea1dcc60482d71b720eb443c8859047a074c0c3459985ae166c1a385990c6229ec34481a90e2e1f744d4896b1812248436086c305f20bf402487730eea11841d6888710e916662cc85c51e561c1c38b8711152e36945c08f0f029a1a8c3528661001e3a4c04c801c9e5717141a382d70fba26a454d86891e5306a479345998b321c5c38d8a5a8b330d1c16b859b0fba26a44d3896b18122e4440c8815081a102c3d38f2914f6295c34481a910f6266436182fd009211f42cc4f29868e1f744d48c09123e25ac54d834705ae1a240d486c105f21cfc1b985f29e4f25ac60486c31a660bf22a8ca8f0aa23c9655b8f238c622a0264ccc99134d3c8634a8f1f8b2a248278ec1d903aa2b7a2a8c551156d3c361d182fa97272e4c3ee45518aa23c3278dc61d1bbe0f8c3c8880e9e3316542cb868f0f420b5c3898ce10dce07640ea84b310b23bc44298885081a0df41d683ab1e2a21d278bc711140d3c562bf86669e2732f4788c1fd08653c3673889cd17fa3c32787cda5170230642ba814d0cc13c3674f8ab29e171b6c36b8287038d3c2640c8f07939a3c165fe87db15653c0e1d58f01834a0be22a8cab50aa22adc77fca811dfb18c45474efb9dfe377a2a8c551143d3bc62cb859501c62b7a2a8cab70b8e1fb438e87f11df627344e589d1123e35846ef825f1dfe2a3c540832905ae346c47d87070b8e199c7788efd0f9a165c2ca8aab0f42338437384af0b7e023c1908551081a102c56e885503aa281a77fc7910d36203c142827b0dba1d9c3b5849b0ade325277ec8b10bde17c477286910a5a153c070850f126621d277dc819102a0fe477187a115493be634d87850eca203c29e8ef29def241c4ab823906f53bd62048e9a9de704943114ef18e3a2a92777c86b13a53bb67388409065a076c68f8e9a9dd70d8c3fb4561812607440e985609dd31024190831f012602440e8856183ae216437f8701110a1e7c25785090afa1582773c40906413b9634787a11242272c40a4ee395563b0c5264ee18d321c7437e4edf893611da76ec3471db71f7c76cceb9134d3b5e34c86d699bb0fe419f83a319ba36e276ac6c115ba1dcc5814ed3881a102c5824ed1868e1f7a766c2031d9a081a767c07110b6224a766c29116020b02765c0e515f53b262ef8eba9d8f224443c4ec58e461fb2761c61f0c3a2bb41f1880e9d830b544904ebf85ba248275ec2d712413aee1b187f09d732e447384eb79136221275ace711d6724844e54eb182c6217c45b4eaf939639c2756c2d7173a302449082fd1b721a2c346806d00ca0eac42988751d57122c2cf4ea993523a9e34389209d4b22cc0b14bd387f2265c5e988189d4722ac56e4ea19d420d341a189f29d4327dc1a38a109d3f1f7c74ec33b066227ca4cbc3a3132d3a6e16e831e9d3309243b44e978cba3a5632f803e9d27159c2b884fe9d23003c23985be9d1f0fcc1d484329bcf095c6f34e8d810a0f741894e8b867a0cec4ea4e89829203fa743c1eb0e093a1601e856d1d071db44ad82589d0315c42b6847699c31a3c6704e779ce239da73ece7d1cff2ac43b88aa09cfb2ac473a8aa09cf7370473cc7710d7d39de6228a269ceb1a2435f4e7395561dc454d4e7188122062737caa1141a33545544e6d8aea198401c814d0f961bcc2df4e6b8d5239a617487d69ccf1a9c3eb4e65892613e2731c6a30df9398617487d7031e0c42727c31306320ba40e44dcf86660cd44ea4dbf801a065c292876c992f1a9c354800e98eb189c4e4c1230b61269630489a4937b11b424b89b69347002417589a2936f1d944ad879c92b3062c4ac49b586520d7463a89ea935b06a45b149a58bee18344ad802e934701f44d0c31506260a140e4499f8bb6267639187f2932f0b5c19f81a905f126462918476930f176c4b3c7290fe5256e3b2827d0ed9256613c81c692ab0b741f9833303b60c7c5ff843292a7069c5ab49458e1a36fa4a1c841192d24561508e4e804f24540134007922a001a01bc95b006d21764ad885c912b256c44a487b932221ea42fc99110bd216e4c8885a91cf26444734859934a2162460c9a51181226e4d2889a912326944484873934a21ca49cc9b7130d24d64db893491af26dc46b48bf936e22fa447c9b7111d221e4da888691ab26d446a4897936a225a458c9ad116124864de8dce88d326f42344187937a061a48fc9bd12a924164de8904921327244a94275923e09d243fc91f10fd237e48f8908914f247c453411192ce044245dc96712b115864cb85608fa7268c3e948b993421f4a458c99d0fa522264cf87d28b3325142cc4887928616622b0c9390ac111a6490846884eb237c13a41879172061a43fc8bb030d04464588110806f))) (q (q (ReplayFast.packedGroup 6 0x281c4548e191e763ae43168c8505ae0dc478186ad0ede1844771806b08ce0bf43e688f1164634bc3608c811e9a2a92771cb110c1e1e7c7714eb99e06281c75c8e710ede0b5c4e689cb12da23bc79682fc9d73203c1d08db91d7223aa79dca07115238647a8862d10263cec48d879f06e2183c3088a4d07463d245884f51940e386479d89cd1ce13d3e24486c49e9b17447624f3b91de36e41d18a4c9d473a8c40c4e1983523c0c70c81a91ce23cec7a5cc8915353cee1b8880f1bb618441f48a4d101e18441d088130c5a1e7c1b88f3b181224647a4ce4d1dc53cee407861107421e7c16b837105f601ac7714b6581d22d941204ee39e7627aa70cc1a91e06274c43589cd1dc62932454ca07115238645744f4780d612242d34f458e521fb270cc9cd11de36e41d18a4d1e0627344778db90742203c3b7896d0c220b5c17e806b1e921b043448aed155522a65748a07035222a431a86371e063862751c3f9149938664e688ef1e3217ac7518a4c9153281c16b8815139a272c4e9896d11de21ac57b88a9081a3ce470c8db905fa0e84035880f0ede29347968c8b13ca15861b185609e5b01ac7a48f2d0d81386620688151e8a274c4358f39149922a620485eb140e20544e689cb120a274c4358ee311de3c6416b8e1907420bec1be806500d603a445488b302c6305a70cca07102a27344e9886b1dc623bc78c82d7101e29347a282fd00d63d1c7a48707191632044f283631c313d26356870d190227ac55285e71d893d1e035876f13a235844e6896d1e061b142458eb10cd13d160d48f029e8717442804ee391de23ec7714f418b223cfe34a88b09e7b01ac7268c1198220bea79dc5d50b7a16e404d809901fa17fc2b584710a4e003c57683ab8d5209343b3403593a621ac4e58905139a23bc1d183f90bd636e479c83ab00693ce61d1815908690eae1d582d70356098c500837b19160fe44fb4035939a23bc78c89d310d6272c48282d707f20e8c751843306fa0bec01a88e7808a03a445788e7057d3cbe19589f69e330b5c1d68ef980da0bea751c9d310d6272c48289cd11de0b5c1fc83a306fa0dec17d8433008a03a41478ea283f33cbc5058ab91df218d431b862d068e1f7c4d48c091746269c57889af1262241416b8f19102607e41d68f3785f6041c1be41f98f3e30245058ab9068e29d40fc82fd06420c7c714804303a2076c56e8aa7111e2c0c34c8da50e0a01c453184af014a3cda0fcc79f14162ae41a3831f1c5207440ed81f915ba2a9c58186991b4a1c1453184af1e6f15fc26e4f358026081278cca0b15720d1c64c87de9df318d431b8a0b15720d1c3ef89a918122e8c4d38af112d60b5c54f81a90e2e3be41d68c991daa3c647148ca49e671a6c3c486dc9e63004c26f4f2f8e221c6c5538da514c53c660d486871a5e1eb47974ed58d121ea476a4f11868e2aca781cc8b15353be60d4871716d636e2774c1a90d893b960038ab51dbb182c5384e1f820e2fc614c8bf099bb2bb44074007800e287a5e3c6311ce122d665887de8aa31a443498ade800f2a3c55b8551140e001c79188b497470d1c57bc2d71e05295617e859d8f9a167436148b59dba281a003c007156915862ea87f0800f001c7918e708a9f2f1c4cb4467868a0ae60358ba3196909d636184871c3d001e4e88d611396247c4e6894b05ae0dc42b08a731506163c31888b1196a17c42f7868501c203940718503000e2a7413a8aad1df21e14407876b024a09ec156862304b2151c0c586dc84eb119c4e5891f13a608e434b85070a121d0c42a885310ea2b741d581a5057209d2003c46717a61a243468855000e22d449b81630cd614b42a7850e8ac33c8c2b08a8091b316442c988528ac327344a58f110ac22364538858f196a29542ea89ea94ab1fb43f88a5506c6279438e8eed13cd29567768f3291b3274c43589cb123e24144e688ef05ae0fe41d1833f1c9a0df46dc82fb06f610cc07080e5033e069415d824111ba236444a80710b1e17bc458846710b115864e6894b19ba3cc42ea85d10ac20d144f54561939a252c4e582d71e4227446b0891f0ac2163c45885f1196a19a434b80e101ca038c57b81628ac3273416b89cb1e4223ec4e78a6b13be29542b088b11dca1a1434b8a6d0e3a3ba22b0c9d11ac2272c48289cd1a3623ec4e782d70b2e3c6453686990e3a102419085611d353cc616b87ed0fe23cc42c78ee5196a3ccc1b189e50e3a279a799ca470e3a2922798ca6b0e3a3bb45364cdd93a621ac4e688fb11de0b5c66e4f11939a252c7888329068a1fc42ea85d113be2c844ee4f118352273447789cb05ae36e41d08f3112423c442c787070e321fb42e88a549e63272c5388f2d8f9a3ab2788c9cd12da3cb43604ecd8b1e29c270fc8ef119e36e41d683ab1d9915462a88a8e9a0718b40478b4a8aa3154450f49c78b2e2162443c3f9069a271a2ccc74d06ee17ca2a8cab70aa20b5c2cc8e1f1a060d1c4438a9f14f62a643188ec3148e0fe41d18819139a274c4778bfd10d60be478887dc910f0d1c38b87dd135230244cb88870c622a1453f8ec31485221e1a38717110d3cbe3618add0a6e2c0a796c76f101d3cae3c080271315340e6818a9f14f62a7454c86310b8e39c43f88ec3139a274c1948a4711de23ec4358ee387f20e8c76cc4331b7207dc74d4d039db2) (ReplayFast.packedGroup 6 0x3cdc2cd84091f053ede36e8fb592b21daa7d9c3f91f630e8c7264f1387463c4a01ac0351566281c4e68bfd1da100d601a8a8e9f5f1aa43eb4fad81c217c201ac0351ce1058e0b18fab90f622da0fcc11500a2021a01acab30c5a00d42cd8fab03f2282a7d5c631006a3ea63058a809f4b1c440ed87dd15e63a6a756c08f0b792fc60ed8aa4806b00d45474bb18e3e30620ffc2d705f60df41bd8065026a2fc201ac0351e46281c0ff8fa514e111fe46b8240806b39c416b86370c6a00d450489fb1d3a1f7c2048ae91e7626a44d38b9d18122bc475b8e9b1c5201ac65a8add05fa05f47af4035806a29c42f58ab30c6a18dc23f840b176100d653885eb156610241a38ed11352302475680349f4b2064205840d1f4a2aca7d3c19f05f93e9665d847f1362358470c4f3d8f0a1b72660c2d7075a3302796c2d71e792ec6035834505ae32ec4d48c091e5a0bf223fc06b068a0b5c65d8bb113522e7460482fd033e11fa0ffca7103fe2aca459c2370ecd07fe40c83f9081610347d28ed1136235844594035868e00d40ff4fa5868e1f7c5998f1897630d1c5d8426787621ff4133837a9f4710342058adc92a71df44a94fa186523b9e16e8ee69f3f0fe47cd4007800e287a7cec819081610343ff87fb0cce38641d8853516092bd638881db15ea1f727cdc3a91f33058421a4f8585ba3b92003c007156d3dce2048f92800f2a3c7b9800708123e4c5404ea59c3219a4440810b1d4914b67c280610c6238643338add1606215429685950bdd3e5e08f80da9f2718c47c54f91989a206263fcd57137e26e45fe8b910fbe31fc40c41318262012c0744f8f995e355a7b9cab7151e3dcc2f5800708123e3c4fd8f931f213e5619789d49f270ca474e8bcf14113e467c58f3705ae0ebc31b86351aae26fc4dc88ef12062e4417d837d06f6205c0228bf09f1f0cb479b8f829f1b1c747574f3785ae0ebc79b4f838bd60b5c1d78d57137e26e4477890317220bec1be8819008a18dc07488ad11223e0c0384f49865a0b5c1d78f491e6f38ac4df89b911de240c79b4f499e923e2e40c8f8993963e1e5ec8d569e9317ac16b8d571f062f647a489de9f0b38ac6138e229f0718d431b82d7075e355c4df89b911de240c5c882fb06fa0dec40b806117e13b1e76380709f032c0c7bfce1915b93df634d86dc9ef7128436f4f79833e2bea7bbc8af01d12ec65d88ba29ee72adc00384091ee62a3a011c2d7137e26e447788b112060df41bd81850e8a090401181a501d2019417f4f758e8a09027b9cd5713722e4440c86350c6e205c1d782d712060dec14c837d137e23bc4a585eb1eda21ec56e88af01d201b417f85a102fe3d7a7b7c06d05fd3a7e31a86371aae26fc5fe8f6f1d3e28227b7c5eb1edd3dc616b8f1905f601940744f6f9aae26fc477894b05ae0ebc56e88ab1eda03a403682ff0b42067c7af4f6d8b2601942d0488992f6222270cc6351c31001e0038a1e9ed701a40594f699912203a7b3c1db143511fe4408add08fe3d7c45a447f80d2018c43a847f10a9215e7b289990d860b8c42b4f658d1a1a2c42a4007800e2a3a7b1c7a1151918f6430895d0c79001e0038ab49ec332d47afc5910b2621527aec8f310d223c45918f509eb711e436d4f598d361b627abc6991dc2131c5a44f559102221442c847f10e93d4e0c882589e931754772c8f913960c8440c8bbf811e2efa756cf2d197900d63ef89a918122bdc78c89b11ac2269c5c8819f1e5a3ab4206840b102622ca003cee5006a001a7a2c61115da321201ac035156d3cf61d18f3c9e23179c7a24467933225a43604035940e00d42338f109d73174c26085be806b119c2f58035085a281c7a48ab3081207fa459ceb902c619a20ffc2d70fbe26a460482fd00d6019457b8f19136235844d38b91135e219c4828817103218dc31a8f531a5e220456e886f1166238443a88ab02c603a433783830afe060400b82c103fd3d4e14a8299053a07fc1c1820101d21c6c4568873002d3d4624487190b3e1f345ac4f4b852a0a741004f498bd606a40cf81a51e921f7c4d489a7136230245c88d611e323ab47968813081a102c70c8d2f8fbe26a45ce8d2e9e5b1f7c4d38b91103218d431b88171352302478c8905173a067c16b8f3b1e5a16442cf846388c62482796c85b10b222bc44280e91e593d266458a9c9e5b0a641c14ee3910221d424585a69d5b1f7c4d48c091e32269c5c88b9d102a205c31b8635081634be440888510ea11fc79d8858806b119c2f580351a5e3b8c31b86351e5a293c3ef89a915d2204c7568f4b1e913ab6604896b05ae06a438b8a551d593d263ef89a918123c6448282d7101e0e841be837b17e23cee2c98065116911fe2c8847f0b3d3cb62f58467006a3b8c31b863507f234bc40b82d707463cf416b8f2d11d62bc448183211d6e012c1be4f2d85ae3c6417d80651d6e3cb447c4eb7864238a475b80949e5b24141be8bf106f53c0e2cf868508f21b72771c5eb1a5e3a8a75cc8b31102386660786669a5f27345fe8d2f0fbe293a697c9cd11de2bdc78c82d713a621ac4e5890507f20e8c79c843306fa0dec6dc82fb057605fc03280e911b722b4457885911b622a67a08240806b0b5c2f58a0913ee0fe41d180350fbe205c40c89a90c6e18d460489051e320bec1be837b00ca2fc2233ca07065a)) (q (ReplayFast.packedGroup 6 0x316a805c3f320160c82806c58f1969402e49088f8a013294c1f98a3ca00f0e6413d839ea00b2fcc1ce82ab1c59400e0e186d8a00325b447786c10f9e0be2246c52f09193ffe0e18ffd8f121e1c1888315024200ba57cc1a315f13fee1df877d0ff93fe634682d912413fde5818fe09feb2bc44cc8321063e1a44048809316593fce1d78ff185f62e842d04fef86aa222a7f6c65d0f7e20ba7f5c8390ac13fa641d8bf49fcf051404f4fe58d463f8e352800e9fc3156c09d8adc9fbf0c8414d83229fbb018416d82fa9fb716c40928bec9d071f547414fd98e2e1f727ebc17301b53f5631c8c369fa316fc2b88c389ea315cc61c4f3f8c72205274fc58f0be136e60278086995700d45034b3380d632ec454cb3305f5098e0bf8263048100d601a88a91e912bde4218ec891533a7c2048cab065a0ebc16b8d57137e26e4477890317222d8c17d8af706f60df440b8bf7033e019409a8299110a00dc42c88dd1151237e48389cd11bd32ae1968a71075e0b5c6ab89bf137223bc4818b9116c60bec57b837b06fa205c5fb819f008a04d414c8885006e216430088dd150209042f68f3e92ab0a0416548df86f61d0440b48db937224242f7474591be271223fc0e501c201c201ac035140d09d643488b8830b0d046554035806a3d2413a88db156a1734526833f07460fe416b8605150218e431d895511d630244818b9112320dec1be8817086617b414c82bd13322b743a2818508fd255641e833f07460b5c4cb8db905f62a6c0cf8b7f0c2a2a94538858f00ca25540ed82bb1d362b7447c88550d22248246dc8db15693c4e2d88eed8c263b462718c8388d6129a46dc5cd065a3f3c54d81a91086102416b87f106c627ac46d8c091dc9236e16b82fd00d63f4213ac27511b6293213ac03504ea3d222cecba10b4509d6421842d156a167453083e115562f5c2b0870713d60d140098e71139a3bb44b68aa50e3a2a6c0d4868904e9167642185e11d8a3bb45524035806a281a1f0c61b07c103a63268649007d00d601a80e9006a16747a44be58352080a5d1c06b1905250e3c78be4910f04ac0b3459d95662ad453083470e361f744d4896b173a3f3c54d81a90c2a3d4453840359e92167455a803515663b4452683f9110e20644e689d311de3c4a2cec59d1e910f8666e83e11bb9215e440886f002d16765598ab5068e186c2ce89a90fba1c5c4a18a9a8b3b0d1c21684cd05ae25ac6048ba30c2a29c47e78a9b03521c5c17e87dd00d6167403289af134e215c433887111c6005c103c20704060a441604fcf8c36250a5d8c699176103a60748fce9fa712142cf40e99da20b5c5598a4d14c20fe41d1871b0fba26a44d38c09120a2e4457b8cbd05f60df41bd8bf7102e067c09a8045020e0a6401b887b15ba215446e88af04823c840744fcf95662934530871b110d3b461a3833f149d00d616b8663156629341a383f907463f3c76887dd1352269c4d98c09120a2e4443582fb06fa0dec5fb8817086a042c09a829900693b465598a4d07f23b427e7cab3068e29341d182d71f9e1f744d48c091ee23f4630a8a709f9f2acc768ced115660d1c4d489b318123c4e4358f1295cb172c5724f1395663c4c5264fcd86963e7a7e5c3b30ffd3f261d887fc9f8f0814101826905813f163bc87fc9f87029c1024fc186963efe0b084369f7b1a4c0ea86e89f7711b429d84a69e933d2450f4f9987f23e627d5cb0302b20aec56e4f938bb63cb27c5c87310f13dbe2c7859e9e93001c55b4f19808602520b2c6990e6d00d67d58164800f001c54740238bce259a003ca07000e00d478c84091f260ebc7c586370c6a3d246ab89b91722205c16b89b912060dec14c837d137e23bc01b887b15ba237445780230b263d7c074819f1edd3d267c98f4914cd3e2636c86dd0e521292613cc271aad3dc61a28caa9e6f309c17d4d998f5612cc6cc8c369e5b12842d84f19806a001c20485c705ae0cb46ab8ed997b23b9274fcf891ce12f4e2e38a838e3a1fca0ffc3411e59001e5038035000e2a0c0ff8ab491b70cfc1fc83a3103227344e988ef11f621ac76c42398e4630620ffc83f03fe0b5c5388a81149a3cdc318858f07f20e8c4e58bd31242241448f8a9b0d0a0dec11c85ef046e2aac28187850ed507fe2f58e9f03fe27344e589d3120a21ac46d499d8bce267246dc8ef05ae29c452683f907460cfc79c843305f636e41be837b15ee0aec022819f11b63dc20ffc5eb05ae29c452689eb07f20e8c19f8819102e2fdc2ea8ee51812241478c81fe9d3f0d1474f4f838ba22b9274fca71149a0fe47964a8398fe2ad42cd8035000e20fc74f8a83139a272c4e988ef10d63e0a7dcc68711613e0e48282d7150229341fc83a3067e10d421982fb1b720df41bd8af702be0aec022819f00e2223446a88531e420902541c007150600d279bca8119e22932752c3f910313a7e0038035107e2a0c4e9886b1f662932541ca831e46206263fc60b15692a0e1fc8849907e2932296c56b0a4d00d600380350ff221247c18a09065a14b2448c89100e114b654883af05ae14b42048a7318fe355c4dc890317220df41bd88171d3e2062296ca91141210b41d782d71e6e2a0c3188f931aae103420589bf1372270c4778909172235845b182fb15ee067c2968ea49d3f0a6474f4f839d3a3e3c01a4f378812) (ReplayFast.packedGroup 6 0xee46a351c3875e1ff28e0c1c306a60c428dfc5df237b0d943f951bb87fe43da8dcc19303d946de0f691b583261f5a8d9c18903d946c641c8ec8a29b1a1c8a651af831607228d6c05d063146ae12b87669c670e8471951a981060c5a719ce330fb533ae1f98ceaa34f0fcc7cd51a585ce1f5a82bd0570cd1468e21a843905260afa8d0c4191051467e16a8322a33b20d4211519b8d1a05f4360519985da0e5a8cbc7ad102e0a6c8c45195833a33e28c9c00b010d46462b0809ea31f350c40b426d84da09cc21c518d8a6a19ba8c5c26b057d462634386e8a1830d048605187831207228c2c34d1fb1460e1ff86870e1a076c4bc86e8a30318c4622517f88e2132a8bec5c90b7926f624d89bca2f70fc440b5179877a1ffa8bbc0db01b2013c0455175866e0c9210fc6d70dba087c39b46b38d66123a8b9d101086945c60de8316a2df10043d6881698c327344e5894b17b231842cf516d984a41524aec02712b945ae0ce8202a2d30ea43fe516781120c5a8b2c0190165375e18a804f1bad458e0ab8668a2c311cc265515f84da10ca8aec7db166a1b0a8adc0fb073945663b886c09b0336043fd51578fd208ca8aad0b50869454e33085bca2a3058460b514f88de12aa8a6c48922971afc8a4cb2313821fea8a3c46f094d451619689449f4f0b647d34c6188f231843fd514387e220628a0c787093244fe3b2857308ed44f6390879c99431c640d48ca1132d44ee1ea8dfca273048c64891378016022289ac2570ed544b618a8311024244b2899c2e7062244c61e883d3005d44be174869f062a0c4436c86db02421524896c289005d44ae4308994a25309541cb82b30ecd449e3928b9aa24b0d6c1ae801ca2470acc215803b0f91448634f86dca23f152c88ec125005d271e2ca89c6a2370b9c80951198c621f6c4d489a7136236146bd891f1722358424584891d3e206470c866702660a7c577511787ae203a88ac58f15ad444e0f486fe99b71dec66d51119e2a199c334857d021a2c12887c41d1055443641a910b8f82106c41451099b4a2e04883c14d013d4416174910385d6003a880c81717ee42dc14a8adca1ff0bac35082e9001e0b9c741853f08da11c438281ed1aee1e7287ed0b105be216287dc02713161dfa62fc40915d20c7c3cf8c5ea1f301f404280fea1ef0b54195831ea1eb057c33450f389de3242878c22f0fd608aa7b0c06b02c2434c0598f6110e20062877c12502320e6a876c549094d43ae29d8524a1d30a0416650e7856e08ba872c8651235438e4e6833710c9438609186230b5e16ac27c50df84f2096286ec11f02e9436e08c80fe96d70cc416a8b6aa1b30c4c18b835b0391435e350870495f3122c2418af8a1ab07647a586e887c321041f050d383460b6417e50d18bc23b1262ecc5d0b452e960358ba4984f309c5b150458d421ee482250cf8f6a20a25d2c71909122e942ce50cd876a06ac18050cb8cae16f215ec2bd034e0802864c63b1031431e42284528b3b06a42ce87cf16b143163d08816a187058405650c1a1061f4465a50bf88062c1285ec83f0fdd42ee2ba8764a1731eec32c882ea16f04b40978818a16b2f6448c50b3853642ca0c1c18302fa0be2859c29108653cf634d8f3ca1630b842c98920a15f05f418f50ad8cde154c2c050ab88f62bea813c489204e32ca854c3d5062d40468088434a123023c84850a7876a3c02852c3b505f2428e1348432a14317242d8509f8ab61b9a84ec2550ed9426e1598428a133095420f839ea12f0ee41ff82d5065627344e9909591de23ec43582f9063e07dc849c3b908653de60d28f789df30edc77c509182a6034a65fc32b07e632fa847c7250fe542362418858a11720645fb863ca1132f6c56450878d1e22e2842c08f1779420e1dc907f80d641fa840c7f10fda1cac1b3507f85f623bc83ec9bf19593d760358f5c8b3b06a438c859ca0f73cdc3fe507983da1c1283bc7a7110141d6208832120e704e440c50718ef61fea837c04501cd41b6208809306411af645c87d3124221a447a89a90b460bf435e87e0a0d718c440c85f107e203741cc490f878a217c4874fd78bca3f5a834c31508760c5a833c3311f1d143622f850c9fe7163c7f95065934e2bc4191506390be243c1e14ff380d63fca830c999134d417e1ef8316a0bb0f241cb505b8d1e2f0a82cc2a70595415e316882e9e730fdc79c440d881a389282ac58f0b41414e41a8c92a0a310dc0868432a09f174c2de504d83463d7a825c645105541260d583b505f1411e2078e29102d411612a8766a0870ffc18f4e21811e3882359cbd90d661fea67bc71719ed1ace5ce89210d66167a5b5cb6b05f133de1a381a90d1233da820c717035233de67b87dca07f053c0a4839aa07b052c068503b82c210d448d8bfd1a2140e62e690379086302a45ec8d9117a06b281ac09b02ed40ce345868d10a53d760d48f5d05f940c6118823505460b322cec48916b20bf43e6859ca05f1754816c3650fe140ae5d690298076132a813c7cd0b454096345868d15f5408e06d80d7204304fc0bb4949929219a280fc419107220aa80ec48b09062bea80dc999137140663db8e828287050c0bb50178efa0eec4024d6f835635ba80ac7890f0e00ba809c083062540461d08316a01f0f941f3802e96b7203c1f283e716b5316e40786d9024a)))) (q (q (ReplayFast.packedGroup 6 0x2d3c96f5235836a48d29a1c547169d4d0600d85e301b50b961728998a67f1ed4417533da20a1f5a99dc7d506294c3e34c81e7261d4ce634c86fd0e0a1c840f65337813a170299ac6a10f6a3062999c6990e424cc60db8b48a65f0bac1749314a65b4c9404185471bbe403c995c1bf06314ca62dc85bd09924c9e04d803ea64b020c85053238e0a1c0c34c8738a6431a6439086fe9d97038476552f389824bca98fce971b494c7604c805a8e8b1d141be52478b8a491a98dc5b11392021a98cc2c704554c5e01f84c325d54a7e3df929ea62b131c0075313877210d2988d1ed0e014c3e3908700a61b131c382530b88ee3a0429453099292168259ec575029e2cf27b5c15b1ed54c1e7f28704a60b1ee43db803ea607230443c53018a4649aa97fc4c9007d4bf61d48f9b10c6246297dc12301114be6119823104fe0b3297bc6a3001d300e1a880130fc6300c0574b7186a2004c5b852f584fe0b2a979c7270e054bc60de831497b72f6c5f552ef8f7e4bb63e0803ea5d73a5c2e052e9897a16ea973c2e9001d4b962a5883f25ca1154228811f06c600bc13e839b072e37c409e82ef0c0a03fa972c54b050600bc971d0ef05420b2a970c36108a2114c164811f005d41de3d49076a5bf01fc18952dd8b1e22d2967c3ff0dca4b3a96dcc5318aa179c39a52d98b8e16e296bc3d71c5d4b5619e833713b54b4e40792d18c3a403a967c81713962f6465652cd87060dfc17182e507660ec457d52cb850e4b262a58796a58f06dc36d4d838f42360c67052c5907e3b0a961c1b50621094e129803ea583053c327841b007d4afe1f28316a57b1f0441452bb873a051c07f52b9872e0e7421080fea56f0f341e5802ea56b0f641eb802ea5670f644a152b18a0e2c12957c3111a6a0c5a956c81717ee32928afc27322bd428e13790a2a5570ccc16f81d320854aa607f802f028e0f5c1258396a54f4a9c5008711152d4a9e384871714054a961399062a1b70e741cb814721b54a8e2c885931659386e41a8e1aa5431c240d58b5704e60be294fc4bf0e054a7634387090d7d4a6e33a8620a5331834304802ea52f0c540da800ea2b31a248ac4fdd86823f7294ad00f101e4a4e1438316a5231964947c65b007d4a366ef8798a25b070c80186db0a9244b2945cab707fe2932944c1db1515162634185430b114a1e1429285824a0faa941c289050e0c62940d0b522d149fe03f83551c9d49f65768766a4f716e42e085d3013d49e62b792778bfe2e2c86ac119243138c62de8c0d809e027a5aec41f072e0ab441748d3829e38c2217c4b30afa1372135c32d03b61c3434381a90d8625a44b98b5d15e2234c47a91890dd60c7c19190d504020be417e855d026e09ac217810f1102303293ac7d50e02398c939c2b103d92eee2e68bbaa4e3184c937c617005d49b668e9188a4d71dac3b282ad04b149a63b292690ed1223e4478898a4d31aa4933c2ab04b14996307861124c7403c66e526182460c4a92fc83f1e89497625086d70db6272492dc54b050e00ba92cc1db0e261baa92bc6d70dbe140434f801b038d49562b584710a49494e39286fe96ef1c9c5bb525185da003a927c7c1105d4466384858f223148660a29218a49b1c5424484d8a49703cc1ce5249849e1d9a923c4bd0b7149163d08a1c9d533aa43ed524382e61a0a837c5f50bde04d48375241846e0a2a56bc68915ad48fe04e800ea47b052c02d42238446007291dc40905ba0c9a91ccf49141d2e7e0098b9ea46f17448bf523583ce08c2919c09d01ee016a918c5cd0b71310e2448c42a45f1024916c92113962072915cc4d1d4948a63d09182a44f2e444848819102a17bc14f8559194939e63448e7898871c2c621522585ba283a911c53d0a4d33661958cd8a443406c3fd521f8296108a90ec5ff023203f290dc0290c55486602a80fca3e320ac8f88826a42f28444eb8a0f234f0cd48d352158e162982908c6872421484e86089eaa4231b9c907c70d140d483604c808b01b5482e53892099eba2982903c251072d48162b185ff0232150c31545638ac614e42c55203993e17fc08c85470c5548060b089491969430e0358341218547fe09083eea3fb19748fdc7bb104d47e63de8828a3ef0acc3e351f589fa13fc2a084aaa3e70a9411951f182962d1a8f7c01b046947b6158803ea29b279c8418a48a2831c1c3fb4c5f85ba317a01ac1f500693d76385914c9eaf0d147ae4b3386922cca655c8111955001e17980069cf71a9c8a04d6f8e3a3d5a3e2c73b1cf51f0e3ba8d6e8c4b1f0c01e87c48c4318840158624a1fb1f3c87e4035902200d22cec7190b3932ae1798caa800f204400351418a2245027f9c2d71fe541061a390409eaf2ec47ab49bd88de26f26dfc7d51b7d26ae1a789aaa1070d0484150a7867e429a742c5751d0933b63478cec92a71c344a94e878d4a3a1a89ac6a9226947ae3da90d6891b117c2464edf8d3a3b7a7a9c2a91ea545fe2b5917ea1bf062c86f4fe780aa3f9a623cc47007d47a63da8766a3cf2f743f151e5838e1b728f1c8a712a147861b08e5aa3bf0d5c72d51dd877234ee1958d3aa3b701742d351d985da1f5a8ebc6310ccd4756004808691a3004c4688d20a3a70cc46a751d1875e41ea8e7c06b065e0bea8e6c35d1895472e1978d20a39318d461b51c7810647161ac83149a8f) (q (ReplayFast.packedGroup 6 0x4f949b94c8b907e322a9f2c14f0c824f94a2c545b952a29dc5128a53240227c2a2cc72b0c56048c092938d06320d5c21254578c0e00baa2ac14f0ca6305401f82b30e094f8e83484a90d8e4f8c25085af0b52514c9b9871d029e194c3eb84cb0b7e2eb421283630ac211149aa5373a8a64dcc83454538caa41a2a28d44315654f8e834814f09521b4c363854719223e24396865527c64f9658884250856322c1f1844305560a2a9f1c62d07e21c1ca2793e327c9513e320862b280f4414a0d5069a80e41a2a15ca6f285629daa26cd57143d511e34782d704e950ae8628a6ca837048c0928316a0d312a49bd941b0b52183425090692846132ca1554238076508a834c6010b5e1b4c2a38721084a4e349fa92e720d1506e9bd85a90c1a12a425086c7281e506ca23544b969e4d42a0dd40f2532182c30084a90da61b1c38e87d72896106ca0d8c1b088610f4145819704b9512e427842328930acc41354478b7245fc3eb8d910bfd4dee64890f326f510fe21f84410d0551165158a7719562852a21cab50fb651064d48bd9287f287ca1ecd57146d50e641a8c8aa48720ec921542d85d641a2722c24d007e1aa47224fa58f7600fa698c3af0752284254ec05b001d1dc651d8aa715723e9450544a98a8e3b4425486550ee112a62548a9d029e17dc9fd842a953b151c7688771a712151c2568fbb0c1a16a4a1444a9953a50b40a78d3109524a6430585af0c02151c1f884790e0e194c60a803f05661094a1c84930e5e1c8c3b8910506ae50ee5a78312a8733b448a384a70e0a1f5c005800d0e6a0bc41b09437837e2d3c18c4a9da85a18b469884a90c160fc423c8a9ca86b4ea455a87fb137e26e44b68b91103239f2a19c319286306e400747719e9228d45188a3b0ee24dc2a17d371156950b625485471da218342d48d31285750a42dd8dbd0296508aa14c5bb243217fa698c6551a61509e4df896d284b1afc54d4d319a62501e005846d282534c6254940f0c1618342a384a7280e506ca108723084620e4413856f0bfe34c407e54218e0e50765598c6b98d6502e9d4940aa83700fca07c03b028e36f42ff54078952182c3068601007a00e4159841b1b7a17fc07e88271a621c8c42744a98a8e327c2548c8d229e12b400584ef280e503c2ff814f28365084a0e5423807a10aaa10c5bf0fae2eb4212941f907e1582a0ed373283700340058823101e50568078d86a81f151c2568c8d193e0fc423c8707281e50545568723282f505c55a5419a8322ad27c8cf91156d506615782b307e21c1c38294179ce64dc2a0acc9f191a002ca09d4070bfd5046341843f0fe14dc66e087fb137e26e44b68b911cfa1afc9b8540f8016501c32a85fea81b26a4a05cbd928131fec55a54078232051c07e5405892a003aa01d131062d425e5038a4d212e287aa00c575007d4ffe39187caa7fb053c742803ea7f70acc74c9268a7f303ec00753f79a3a43129e7cabb279e1f729facb4f1a6f0bac69b53f38e820dea9f8caaf154e368450553efa7ba2ada9f6c5c10b7217547f353eb943e2adc40c89cd17fa33fc55953738c5a4dca9f4c53b08da12929f3ca3b157a282c01a8a22a7cb1f6c51c8abb195628829f1c9a71722206455b53e1944607fc4f753df85ae0e8c1be4eb38d1e3acc86253dd943e32ac51b53db9e9228f29ecca4b218a29229ebc41527ab194c01f53b1a76227329e9c46d001d4f4698a85be953b1c1c54e5245a48a286a9e7c33114494f3651b91d1143d4f2e55787a1154d4f261ac8312a78f072c14553c58e4a41e29e1cac30656293a9e0c8fb198d3c263168f08a6e70fc43838f08955b18b454ed373103227344e58bfd17b21f6c54e8aad1b662ae2784cf09156d4efe0289390a77b39cc3fe4e7d9cfa2af29ddc4ed0a8212b29dcc02b005a0faa254c4e308d612a273fca47077228624a2caa1144a28345548a531cfe0b5419683b912894ede3f38e60a76b0bb49b053b3939a2ff49bb53b192da1b0a618cc310d8a2a6a9d7c25103354eb6210803ea75718b46e08ab7153220644e6896d0d7e4ea67398ab4a74f4b543ee4a9994022a5c54c90c5274b34746d053a3954a431455553a1a72a00fc9cfc14b0b754e767a4937714714e6e4e68bfd27331f8c559539795ea27529cac2b305561d9a9c9d15d15354e4608a80fca71f1cac9c6cf49146d4e2e0da819aa36b46d4382538989de16e262ecc5d0fb54e1e9bf8a70a70b035c06c811b01154e0e34786e8a7032a2c5198a4914363ec44f3537f946e293450f8a8f03fe27aa9bec4ef26f7138c2dc5379807a00ec21453779d3a1f729bac35520254dce55d8abd0fb62cd473e5371902e4dbe54c87a1152d4db675087e29b07076c6c1536b86b64b0a9b4c35b06214d9e54f8aa71416288c135c2d504d54d9655b8aa51b062aaa6e0cdc115321a3c54b41f183361cb40f84cf79556281c54d8ab319ee287a9b1cc6710314d8635287d6a6bf0c4418b835901114d76344915c9feb1a7c8ec45519fea26642078550a6b714d495253598cae00fa9abc0f9007d492e898924aa6ab036c72a8020a6a706a419f820292eb1c244ba9188880b10142038adca6a3070c1a98318980f0d24603534f8d3216fc2de857122c14d360ab8669027202c29a5c1d926931e9437450a985ce42a29a3c49109f614e423b5345805e) (ReplayFast.packedGroup 6 0x5144882903aa91728ec5748abca91300e43e55487a8fa51fc7848730a07706fc18b831516a20e841948359274e26a45ec87ff1476294454989ef07e640eaa42c7bd04921d9aa41c0f7001d520616481970366064c1458447045551fe39393baa8fb508439c873309de138c3508e410b72195c01f93050ece1c141248f52a8f71f040f48704a8f306fc18854778c8216e2a3ad3c3143d51ce2048a36a8e30ba49b0546d8ade36f2a35c27b062d51a61ff8a26a8c31154228835521b90e061d78380a8bb16fca29c04f001d50be35482530ecd5066354824d0ed54fae0ed897480f701ec007522585aa48929ebce8b0fb939f62048a3a9cf3102473c4ab195422ac455e8e7d15b236ca73cca311cf228d29ddc547094d4eae51d83f914a14dc651a83f91495425e3058c8c9e1313bc27191769c7f37c422a4aad8c0232323b8ca3b1572282c528833b07e61dc2276c3f3148d12a690b8a16818f1c1c2a384a9018e13b4236846f2776503c55686d309361c74395946b1c7e00a4784803f08523964315864328a53e4655287a115553c261f8946f07420e241eb85ff0c5a2ad47c887fe9c7f0fc4588802f01e6048c2ff9069156e18b440c89cd1a364fc49eb9096955b12a427693bb281e11bc235846d001a031c1f884790e0e2ab430593a928d6506401f942f278a1f5c2ba93ea98770d5c1894aad895213b49dd940f08de11b4063854708f212b439787230e0e51ac61d83f1155a2adc9d49371281625dc9f84aad9cb20f5c214946f155a1f5a61dc3f1162200bc07993ab0bfd13b606384a90a8e3c2427686c70da61c743958f8925320b3c21f44ed9e12151c06384a91da212ac253929909da1c8c1278e3f087e1aa461d85f725b130ee3b482b327fe15d461d800e9c7f107c2108e3f007d3c2625494671e11509e9ea92d8a7d70e3c2ff42cf883e1064167945c9e13151c06384a906e211e438384ab094e16bc30592990e5e1c8c9d48f0926ce1fec6e094269e130b9c83481b919dd2ab61739460818f12a42a383f10e0e031c236846b2776503c55686d3092a4fac588860507ae3da4a37803f0b1a51a4426844305160e4478485fea8d351a44108576a7d7031c556849b0da612a49dd940f08de11b42a3870728da4faaa37c2ab054a0a2aa36c64128a551aea349452a7d70fc431580f3024617fc834862d28d24faaa00c5ff023218aa556c4a9018e4eec237846b155a16a4249946b0e614eee237846d0ed64e5456a83910bfe053ca004aad8a8e12b427793bb018e11bc235846d0952503c5568b1107ae51aca37862528da105401f86530aed51b658883d70c0a51b2a37c41f007e19642bb8821101d51b6426880ea8d751542dc4aad8952031ca078547095a13bc23584790b722ab4a34c41f0cb200faa29c5ff286b0e3c3eb541786622862814c24f0ed52ab61f887071559031e25490f3018e4a64a299435282e1b1c36984a10e4251a481482c928b951a636986c709520a94a2ec3850fad505e06394530a8e50d487984a908f21c1c76884a70e4e517494c83cb0c160fc4a0b824f087e1aa43ea915b001d517630583f1282e4a64a2e82b31d3217dc2dc54358952519c2549435018e105c20a8547094e1ccc9ea8da4a86b12a4a1a94678d8e518aa32c429281f053ca075463961a1f5aa1ac5470952031ca2990f30c1611e43838ed1094e1ccc1f88da528ba18b48229434a05351748148428a8c30bb40e5545f8faa1aa454e545d885251660a5814f0b75514e063860b0b5e12a42a38419272e1b4c834942b8e0e2acc3ed89a928072f6455a93fd943e4e866568a4ca73b19548bb8b47104d4e5e879854726f73b448bb4e3f8cb21eec71f51778caa16e2834c2e72805031e87984a90a8e11e43838c8d19221b1c36984f309c613b438f872d104a41a4303802f087e031a423c24b001d10fe9ca824f0ece1dac29087ca818f181430383f1018e2acc55a8e9d26ee4dec4d489a7173a2f645c88a1f0ffe50ac55b88190c5a10fc423817322ed211e2d382f500d64e5c4f340c78c0a0b9c8989133289e0c5c21f8847018e0dba834cc8d0a8e11e4834939d272a4e7c9d085210ed60e442ff539d87e24ff458883d71ed2213420a8417273a023c9ea85baa73b2acc74e939ca7fb0fc45598e9d0c56211455a80290246047c092937b273a105404782cb01a60db422c539da6ee269c5c88af1285635ec3e88320a6f72acc9bb89a9134e2f645c88a1f195a4f6455b50698a8e0b9ca0d91330c562d6c220884c9c8b2c441eb8f688d07093c1454385871a0e1414540c7818e1a0a412c65526f512a62a384a90d8e1b4c8349395104a4e747228f89084e10aa9cec00d27fa4dca722c82520d212a436393951c8a18049ce814f08553916879882520d212a436393951922138c38f8e45273f17dc3b285750f9543ce2d490f2a73b209483484a90d8e4e5423c8707273e12842d785a9284610ac0a5814127c64e743909413899616ea9cec0211e924e7406989f5145226bc4ec89310026136c25785bea73f324487984e31c8b4e7c2154825a0d212a43638e450bee20943b253e586220c64175808897bb2f743ed4af586762bd29f1c7d71cd6440a722d06909521b1c9ca87d726e64dec2d492990b7a052c02b8e45001d4dce0058523282541a625486d30a8e41a49f1849b28a6))) (q (q (ReplayFast.packedGroup 6 0x4d92558c5f9018e4a6455884932aa20892558c60b253216bc2d484ab0cae195432085f90bee18b42a380c708f21c1ca938ed1094e451caa485bf00165264a4b8725278646443f3884b2a52212c162802127862ac46188b4f0896036c5038ab5153628dc50f89eb03520d146134c31a75218b4145819d186239f43fd8ad91cf154a695b839aa3231fc48c8809f06ba550c5585497956e18b4a4b5527a53217e406394e709360894aa78b0aaa4b20fc64254cb88aa1f9c2275497aa2a502c4e544ab8caa031c2fc84ab1622552c59d8707292d519e3169526a7870ab4a924b3b87ae2cea255d55528ce12ac2fc862d0a8e031c38386410c56048c08f81250caa552ca0e88450e0e11bc23586d3156e4f0ca94872127ba0c64a48832927354f0e1cd8bf305520a841568a1f0e0a11549e194cb1565555630584ab0936519ca105553956a35ac5595467895611bc2fb94992a9512ae06382250a8e554ca3384aaaaa717e494c9551aa9e2c2c803554f85da092c1cf554da78a1cd2aa5c65326b1552632b9426aa8f15d43e455458c8e00faaa1d5412a5554fea9f89beaa834ea44e6953f92da2a6c774cee91cea2872774ce751dd22812a9ec39705421142a9dc6d3093252e695b94b9005d4dc65578a4b151a27a450e8dd526e23932a9ccab318ce5452276c4ed1461534ea698814aa6f44c41cb55358ffa54ce55b9531937254be5c8952aaa5b0f2ca5c552ba5162062a5cc247297154a638395279566319663289cd2a2a2adaa92c2a90e09548e1ff8a4eaa433114523551f807e07bc15a5509848e5424145551d866e0cec4fb53ff8f964ffc38e8fbaaa370e4c3b54e0385da380a708c2ed1c2154660f282b4aa2b3e4440a550d85da1c1c125950d072e07441e58ab315861f744d789a717fa25ec5c895151f22205ca8293832a2f0ffc5255515944a541c55e5513801e544617787d6aa1f2c2c61f538f8ae215d438241eb85da1a949c781eb007d5436125819aaa170ee45265509841e0ad2a83d07d149954161ff8a489c23095c1cf4847844a031c17388470a8e16bc94c91311c2241a254cca4707fe2a62a81d361001d540617383c926e953fe2519068908f08940638547191a32448988bf301f6211a3e2c7c515b2335aa7ed197160948a653689fb148248a453754f5a71e50ce0f2803ea75f4a2c40b538fa75e00fa8b3c2e707923fbc8b35097a26a003a55fc76529321f2a423c6d305ce127c8989069072e2fcc4238abe844b412c84b904b044a4eea973c0b5089d0896a7e92e7044a1cbc9c694f5271e1274112872f20960d5c5a789a30b5e50cc94c54f5a5ce2ad4a7f8ab729ea39daa7fc62d26f953f68258aaca9f70d843f8538f991a412e11286c725ce412c99e8601271d53e657494f7939a23ec77354f5a9e2272aa75ccab143d53a63f58318a9cf1b1c3eb548b9cd6003a9cbc5e5206d4b9e112939725ce1c7439193baa72f0894418860b101e151c6468b11050a1b1c7c452e7a5ce4e5aa09d4e714994b9e11292e71072031c5da52e7844a1b1c3eb872b25ce28dc55a8aa5140e2934a45943ea5db0fcc52452e79af24b9a825c2250e52324281dc31706220d740444825906e412a112c70720761b4c112860b19221cb44128ab30c0a4e34302860b0a8e11e45ad884d29d2504a412c2250c162092112cab325da40ec112871f192218042d787210a8e1b4c36394eb271a4fd49738b50a9d71c84383933d29d553ce4d494f197b25372976cab3018e089481d871f19221c1c30092ed0a8e1b4ca2193f529df51c400752ed909e20ac414865b0cb24bb2a73cbeb291726fca27c8fb1ba548ae9158beaa82744145a84225844a2aca879cbeb189a35ca112d4e721e640ec36986c7018e1c1ca278c910e6e18342d792990c022114a4582c9044a31f61d08ab50e0e2f72112c22508a20d7c0ba8e0f007631f4a09548ba9161f6c4d48bd929ca2ad2a45cab7220a0c5c8e2827b274e2ff4a6189bf139a1d9c685879f2915513e369870709421cb4a2793e729db51049bb54eb9d421f744d48bd929ca4f9aa27c547289e4df2a74c05d0fb626a45ce85a714e1539e06390f32076209425094e29ba7076c6e954e58ffe34c45078cad144d538e8bb8df30ae6132aa70cd31295e283aa6fcab529bb28dc5f58a4ca9b71c1ca6254d9832e1f5aa6bcd731421535651483f9147d534e40c93710f42531aa68c5710995530e7c894c2970f2e1c79854cf95d251a440b54cd8662287aa65cf911725532602a800ea98f28cc1fc8a48a98b3e443ed94c3934e53065c894bca97f1ee401f54bd95d228da863c1131b210896863822508a94f069e089cca9770924a5cc2c50515094e129819aa177148485d54b787f228daa5acac30fc652ce4d48905146e287ca5293df149952c62658b8aa95f0ee451354ad8f7a00faa55d4a5146d52a61b480d09a9b29b46a689faa94f01ac62e5303a60606b2a52c3f31499528e83087daa94300fc743800ea077425c81d48a991521f72a4fc3f3148152761b789a0a9370d4c18a503b955a40eaa4bcab30c5a525aa4cc765055a1daaa43cae9146140ee383903b0c5a521c55994978fb6269ca4acb9129272adca48ce71146d523e7388a32a91b1da401e8258a8ff1ef474c547d943e0cc417d503ba8fa51fc55987312406127438385af2532) (ReplayFast.packedGroup 6 0x250426d4d8d920e27341bd8817046e36322c1c1390b0556161d782d706f5160e09780b089b7136c26e85330b05560e36780ce993b0ebc64e5251a2b64942ac0c3ff14a155fe12b800eaafb2f643fe8ab4aaf70f2c13e8396aaf3152c3cc55779566087c3b795758e0e35ac55a557393962f6455a9555943e2b9c5265523aa462aea8c8c0f307dd3df61c7851d0bfd087e063821f1efa1a6c89f8b110d3610fc8c8517b92b21d9a7becab715663df47c8821f0e0e2c441eb87db134e2e448bd87d52aaa459a7bec21f018e1b747be957183822c427bec21f018e1b7439b8f7d03762c427bec6dd217618940e382851ed218144268959038e0a148ad84b71efa55a620b9551882a00faa8fc1db1b420b545979042a6af0bb41cf82b526ad456e177915aa17707145884f7d838e09fc4ac937b01f2547a10fc21f0d363df485d85f7157d3df6063821f1efa1a6c89f9569212e554428d852104ae06ec3b3802f0f964e54877556985de03ecab685ff087e4e5428d8521005e55a401f5551818e318a89fc52308ee1d94783c573157d318e6318521227e003a631d3cf157d087e55b821f18c63c1caa88ab2aadf313c40b55518d921a7c1739551065244cc016953922cd55467c887070fba269c5c8881707e255b48b34c6398c63c1e3169515139a2ff46718ab298c7087c06386dd15663e443838c631e0d54e617380fb2aa13c1e0e181bd038a0b9cab695510bf61cdc0078c7d897211da10fc707043e519c55987d51f22459cab68c6387e2318a10fcf910e0e31f410f83f11e0e205a63ec62d2a71087e63e872d018e1c1c3eb821f0dba070410d820f156655c42ff94570a7a2114017812508a255baab8c2ef05da189407980f9072600bc15a800f0a2e00fc2618476aadf3e4456193b38fba269c5c893ae98fb1c1c9d98c7d0faa459cab6862d2a2a27345fe9377156555b607d9007073217fc94c9457024a14f4315556b8d3a003a63ec7072766031c63e80f90dba25649bd82ed073d4ece7c893b3156531f6ab58707018e1cdcab681c705da25641cb8c7d156555b64ac8f910c4a09fc14281bb15664ecc1cb82ef03de0ad401f84b7896e003aab5c0c70db94ece1f893b3102d4dee4ac937b038d4d161aa9344aad3052c091805aa8af180ca2b55678b82026c2f45565a2fe1702ab1c3bf1f8955861df87feaabf1eb4440555d838a41a2aadd0072531556644088e10581555e28e803eaaab03ec1cc521b805a486aaa8c5ff0a7a44c4aa6cbf3073a5526155825aaa77459c3eb54a98b72173c04f53898bfe03ec1258247001e130c33f537b850a0e6a8b3c69d0d3e003a423c357134112ae3448a9a818f033c06385471cf21c74255937a844b1c94391871d0f925532063c0c7019e12ac112933f105e51b43df86f3249e49dc33fc03f01f217fa112c84722ce08942358611095619fa8b3c8470c1612ac2a394a9108e2c441eb825f0c16181430880cf0956151c23c87070da61c7c3908f690b1a4fa4252884d0bfe002c235953b22ce03e401f854d0aee1e7ca7382d30b82023c5598ab726ee26a44d38af117222e7440a881702763a745038a71143e169c8cf8fdf00da074c69748478a8e211c76884ab271216a42dc5389908e151c76884ab271212b2a9bd3a91ad5211e36388470936518c1124847819e1c7c255854727d21294005846b0bfe0464315884724322ee407e48478bfe03e42dc85cf1b1d033e25588470a8e033ca54d37d095919fe236867f0bfd50062049008a09728d451e8a33198a289a784c0212951033e067904b08da12ac2ff846b023219fe90c85c0819f211c2558547018e033c33f8729104a20ac9f48831280119fe33f8f091622033ca1c86050da61b1c42384ab0a8e031c38384a50e6e11ac9f485ff01f2097c1eb8b8b0fae023c41782d305ce0e4c3cf828b056e0b0c01f854d156629c45528a8f143e293456187e1135226bc4d389b3181225ec578886b1df238247ef8cc31a5d3c260678f092a6d550e6568a1eaa6f033c42384ab0a8e031c9f484a508d617fc08c862b17ea19e48bb40cf8da61b1c42384ab0a8e033c3948f8927d2549e235950da7da17fa067c6d30d8e211c2558547019e2c44308860507ae3da442694b926fa4fa4252858d205211ac31285ff0aee4d5a067c4ab0a8e031c067802f01e604941cc82ed05de4f4c2ff53cf8a46003a067c0cf0cff12ac9be40cf818e12ac4238547005218ac9f484a50e6e1b1c8148625229e03e433f800b08d6033c9e7467f88d600a42a392b72a760b2401f85770cfa19fc22a53cf8e0e2ad49fe950d137e3e445fe93ceaa1b1c1c9fe89bf13722ff45c893af279d033e36990692266022406780b90b75525e0ed89faa83b06fc18a4847908e12ac2a3937b253212ac063849b044a453c07d800f05da539a9bdced125b14d9683482e704f254da423c8470b52151c9bd849b0942031c42385a929c5211e30580c70e0e211c3988493044a507494c91910faa1aa49fc9006908f182c94c84ab018e1b1c369849b044a211c8c8950d27f2453a8c8d0290bf655428a7c5ff2a9e401c17793d29cf31c7439184ac956309ec3b544ab895617dc31685470e0e19543298ab123221ca43978723229e39e28c8cab10ca6195425585f70c5a151c38384ad0d8e1c743958e79957e30c65038aa503b6)) (q (ReplayFast.packedGroup 6 0x33e0418fff019e4a62097c13b025e087c55987311f162a3c50f8aa5156a1c1c98c8cff154a1a1c55a89a9134e25ac5ec95a5172234a47fd8e2b102a545440c8c371da61e7c63e83f1033628da98cc6350c6e0cc43ee89a9135e269c5ec95a512f62e447fd94fc9f173e2c98c50bfa64a42fc2499104a6332ad4547870718ce10b438387db05e626a44d88bfd17b256946b095a29f171c1c63384cd0e0e2a9454787db135e3e2c4bd9196a17f4c949a193749f172a943438ab50e0e26a44d88bd92b4a3584af395b28277087c54d8aa502762ad263dc1e5263104ee300821f15661cc4383813b0fb61a1c4d489a712d62e4469488152a2a20641f8879f18fa52440cdcde72b8e003a09dcab30e0e1f6c53886870cc604bc10f8ab30e621ccc38385eb135226bc4d389b12b3225ac5ec95a512f62e4457888a5155634a48cb813b0f56204c0cd8a1f0c7a04e4129c331198d04ee4d38b910275066e343879f0f56204c31686630bd6172cb058c7d0c7a049c09c90b70336094c2c1c33d13d5094e2e5835302e6006c63d80db0132514c64b81b50b0628dc9c8923b17ce0744129458396861484a7a419b827213340fa819b13d6160c05695e7003201a47c5419b8b960d4c0b9801b18f6036c04c94531dce0c9464b81b5146e074412b819a825f04bc10f8ab3154a2a6c3838ab5149a2a3c3ed89a9134e56dc5c88c37217d04be3008641025d42fe5ec8687102a206452687ad156a579c85f412fa8562a9410f812f1535047608d811d062504be55987070fb626a45ec85eb0e0e087c3998ab30cc655b409787310b96582ca2b81bf2c11582e6fa9104825f269c5c881f5065239dc55a812f149958261888d0b1569581e4ec89db17d627baab6c21f0e0e2acc39987db134e2e4417396072c12180c9d19131226641a41f883592ada2fcc0798088ac1306fca2b560785ce181c3019457226206fc127915b26bd01260248070ac0b01f4ad8c5c50b61033e94180ce85cb21d446c82e510a524f643a8b03110224f40ac95b0ac0709548ad560185da0e72affc6c3173234eaafec2d50d0e06a41968da114aa25daafdc2ab073157e616b8998abef091c1cb4a5592d6302452a8920abeb00240444c51980e01ac62889a8abe70d4c0df822a9a1b3434a8855f1962217dc2fc95ef87ae093c81487d5073941364b58921209a1b0aaf6c3a3068610caaf5ca2f05ae285aaf4c2711e55579e3be8cf904de1ff2af2ca0f1d4a2842af1c55d0aaa4932af0ccdb0f9a3f4aadac2f70b454c767e495b4a59b1f0c56c8ffa9eef01dc98e413589121a1cade8f5d0efa3ddcaaf89bf137225b44a58d1b120604d27bbc4890d0e27344e5896d1296346c482813596b2167c45e859102fa05fc8c488130abe4b3409a8f76abbf169c2cf806d19a5557e31a86371f9656d443a955f102d57761e881bf05ce0c427e4c77d1f913dde3e88593117a05f40bf918910261eb41c1837b10f604247bb51ad833a46b2980c00d0d4e4c02aedc1b3049a0a2aaecc35f02e61162aebc6a70a46256aaeac0752389574e5198beb149157465148beb147d53f671594fca47b0bbcab6923d007d573e925851b0ed5492e173924b005d573633c85b8ab973684aca8976ab930b5445855c781f60bbcab68be7073e571632b95c384aa00fa6f3c6a905da379aae0c2ef2ad956fe4a9877d229156f63bd91492b3556ee4a98ad9202d31f6353852318f956e67388a2eab6f26a44d789a717b256944bd8b91202e465cad745818cd2199c85b88811276160424585350d7d56d67e58ed2ab570e641cb80f32b5542fe5ec95a5217d3d2e4d88d61135225ac0b0918d0cde14cc94e429b9e96205c149829b040104ee09d8816825f1f744d38b91135e25ec8cb89b310d626a4ad28bd922f2405c09d887d16062fdc4748add057e04bc21b55b38c6a18dc4408f810ffe24ec08695b18b0219ba4c8c6a7132156be31a863715ba45e458155ad83b21eb48c455ab849e00baad4c9a917b245e2ad2cbd920e104ee34389a7172226bc4bd9197102604ecad286e6ab4f374c5234e398f5a38e2ad2c55b0c7934a638384791a52033a8d7c279235d568e3fd8b791f3a568695287fea17f45e485f559f895e023c2dd559d896a1baaacdc48b0ef61afa8c2c9cd17fa4612662c7dd134e2e446625599ab2a26a2670cced0ab633843ee89a9134e25ac6048b910f8623dc862813b05363fdc56e806d21a63d7c760559783524562acacbd91b65564e04780b0aae312e400754db954a33845554c99869a0d3c4ea421f956e560c64c94db0f0a1a6c36e9571043d56463ee89a9181232f451b421fab063264a6d87850d361b7410f90bb27b9535ea6b8a0ea9b72acc10f94daab1f3e44a5e504b95d2412a10fcc991912087a64ccc99156d563632085cb0b75562e34d8523227e55de2ff81192029326664c8ab29fff17745664d8d83861a6c7ff86dc993355dc6c6872d146e32646714ffd8da23ff2ac4c6d10f0e40545a7958780fe0c6264cc9a717223264a48881305ba281c57a8aa4a98b0cec5034d8d9b1a55dcac187070e6e531455a81c30d361b743ed876f15b5470e5ec87fa89cf170427385bc9b1b561cabb87072b12489434d87db0812287c55a89a917b22ff41d791c30ede3632ac4d577146d561eabb94da92830cc450944db90c2) (ReplayFast.packedGroup 6 0x17fc0c687530db9587e63e85c509ce1f5c2d889c9220a00fc04d8057010d559e10f8d672b0600643dd87bd0e6e587ca6f8019007e568cabb84cb2ace538aabbc5232aee4c02b0fd29929bf07047994d67956a587c3838d6729bd56de25e9176a9bf0064adb963929bd58ee3ea86c9062158e601d88271be6139c25e843d088249ec02b804f062650fab1bc0dd0705537e00c821f0e0e1cdc3ed89a917b2537c38387db13522f643ff83a12b0658acb1a8827088220bab1ac7070fb626a45ec87d50d920c44a1f562b8ff61dbc36e81c3287d56de01e803b109e56da6c6c3531b1958963b787faac3f0064413884f2c3e37cab0ec52112b5352e6a591888ec31d84415421f843e0064a40c82b104e1d8615995a3168e49e401f421f956a00643b0883b0e0e2a94b0e80190ec21cc4383821f0fb61e7c4d7897b0e0e172c8bb84af04b3308c54d421f80321d8441d8259043e20ba275c1410296036210fc7310e660064383937d0b9631f4ad19177182a00fc27582a529e61f749d383291586087c0da822a8ec32ad43b0962aa71726fc3fd4761956a1cc412c948100325894671884f0e662a944d48bd90ffe0e843de879f0e0e139c9be8c7d007e02740a2800f0bfe1aa428d87610c56048c51b8d5727162864b19c353036a0c629c5c9af12f626a45ec9189287e0744174938aa8770d4ca1d562584b25892b18c68715352c7628d8b1cac4b589400c562f8f8e20baa40d481156958b6304860d0b8a33ce2739177243212e46795481a90258ae9d487071ad55896b12882ea903180400c87330e620964a40884eac530b24227562786a650fab12c84f2c47106cb10c41d007d52062e284e726fa45dc63e84eb2c3e37cc3de803f013a051400785ff25321aa43a994810fad587e20d95a3007d58769d487db13522f64b0dca372aeb45a45264e3b897a38ea12cc259275255d227ac9bf2811096600c84f504b2152c3ce961b1076486ab0dc0190f7658664179617807a00ec21142598a4200643dd803d0e621d943b486a904b217fc014921909cd13d629080190f7600f401d87310e6617fc300860d253236449df80fd109e0024164882f088210f40f983132c2e0a1c11584f509e616c2b0bc0c70ed216c470a84f5045558566e98b2f24b1584e2118df2ac231084ae0800eac1f14f42ff54979456525c74d4f679ece27ca67fc52119fd451616e83af2289583634387ff137e25b4acd89b91206252c2448b591eba167c2d3877d0fa216441be837b020e05fc17248b387522f64482916906f61dbc459555b8bf2556ab04d21b2a71579e25e8d0d24f542be85788bcaba316ac71855b7884620b2ad9ca4722d228c2ad1c6550296051cad185feab4f569c50055a389ce5592ab6c41f1bce003aa7ecd310ff936a607d8da922b5536635494d90ecd34561828e6699c357445314cc586b2036c1108318923b19a448e4af98caa209a48eca4517d628ba10fc655001e02642734019956e087c54d8019156521c648e90c489c71f4477c412f8c222bb200cc707043e1ccc39884cd025e138c662887103ea182c588878d1b822be450d89e7197626a44d88b9d1812229400c487190e2087c6e08cc509c604bc383860b154a2be67c88a1f14e227ac5558349197626bc5c9897b19c121c657c8aa48033279c1a4860b16221814536825f151601ac68a90d30b4e3d7c46c848b10e221d400c815d016545ce2b1858b0ad21d9257cc12f1622183c3058687198a138c10f87330e0e45cc1f182c90fb626a45ce8a1f14e23db457c54f5849e456a57cca1f13d629c41a48cbb00d634544d487d1173a302452a85a7033a2be41458cc1049e28da8b9c12f0c0a182c2718707109a45cca33c60f256a203a662ccc515654c6658888070592114276ec2a9032207ca662caa5043e1ccc398812f09c6331498c8aab143e1c1c76e86870fb626bc4d3897b172238141988ce0a633174c98c86050d0e0d7c00d870728ce1e2c576816f01b604543ed89a9135e25ac4bd8d290dce12bc27c8be70b15519e38380c70d0e183c58882c90fb626bc4bd91890dce0744257822b09f238542b1858b0ad21da298cc5d30f5a1eac3cf8605151e0d7c00d84cd0e0e182c5888a710f1a0eac3ed80c7135226c45ce8d61263231f4a15c099001d4c6606b80d900ba054c2d386690cde122c31b8aee998b2acc98c84e30e0e33129f2c7d10b4133165528a4d143e2aac1a18cc4a6334c645595391850a0a041155173949a287c8b983a3146d4c66271812f0e0e182c588931907420f5c8b9534394920d0c50d5173954a293450f8a71146e1a1c1a187db07f20b5c4d489a7136629544908b9110d6068c7af91732bd94c660978605109a184466e504b8f1a2454161927d0ed63ffe2b787ca89c72acc097821f0e621ccc2718f7700363e2e1a983df162206fc16495f306220ba40f982af05521144403828a9eef0d4c1ef860b16221844769c1bf27c9138e09786050c1604bc426870709c649947c8860f1622403c407827d274e269c5c893a320960fc489d44e3825e2134932821f0e621ccc38383590ba6183c58886111da606fc2718c9f2266519ca144ed38ba6006c1ac860f1622403c0df83110faa0bac1749105096e12e42c584f8825f04bc55b4cff92b64a620cdc0fb05de3dda09dd283253104be10f812f1535))))) (q (q (q (ReplayFast.packedGroup 6 0x409209ac21f03261ca4a208135043e064c39593ee832704d410f81930b8e2d2c96c84e7288247c4912872f26fa491c25c88390b6258b4a298a1f253201743548ab52c3e28dca42876f23a20cb479744e7843e064c09a84e70e5e18049c644e7843e592c0c9c135043e064ca20872f09ce17442dc91f110722ad49dbd3b715355106a20821ea76f28dc5038a1f149a06a419f8c268327087c9db872f2c9e064ab33cab714e229847c88c428327087c9db872f0326482aa6cca71291b1224530548995361a1cb31520ba7522ad49058a9aa7570abc0f943ed807652220c9c21f0e5e04d490d96652c9a1fac3f285d503260fb46f8917f0b82023ca468a3b14ea2af454989ef14a2288c9d581fea91b53944df88a31b2537c635490d50b8245842b9948c87db599498086a9001e59342ea83ed0a4245fc29e9337005e437401f8125058e11621f6d64d0baa43542ff85c1023237c48b083ed2846114a0c9d64d0baa007cb3293010fae064c007926b00ae55920c9c197031a53640c9876b0ade08ac15387caaccb152c3ce566394e2281c54d89eb143e06a40358b60a76f4fbc09ad3b7026a087c394964aacc31a7c734565f838a4cec94186dca7230ba473087d7032a4e429dbc21f276e1cbcb258134a83b0bac03e941d25314ede9db8846acb720ac413961723ed521e1ab8daa908f1c1c423965ca827521c5504135826a2ad27d2c1191b2104d6b2d821f026a1ca47d2821f2c9a1f94a5a4fa5acb6087c09a872b146e281ca0988391056209c20e841b1f49596eb2d821f026a1cac383965d956e4e967c88aab140e4e94a5e565b826a560cac5c69b2b164cf2b2cc69b0dba44fc0de960d9af2003a09acab5276e04d454d53b7843e4edcae5c72f288359343f29480a76f087c39a85d109ce16e4b0590d5097a12e48f887d710721f9cab386a928824edaab3d453134104d610f956706b61cbc0fa8a370e0e17acb27964d0baa04d27aec48914c904d634382f3156e29c45308a8f13d612247ae840905ba56f409a960d0efa20641d083b3139a27448d68875129623ec6b088d90b4e19a40ef80a3064d559e423870715562adcae58a06908f1cd410f85d10b7212e425e960b09ce4df473587d721aa559c0f794530eba1d8c4238425056a0b4413f8281062d513e529944f137e2faaa27d44f1419595e5ff8dd2a4b325dc92c51ad891230ac169899912d2251c5ac91ad0b4530ae2448313062201740ce8c2aacab0624007564dac9a16f2aafd55f1f39592e5a5964b25b12b666d98ad91ce9594e005809eaca31024515564f8b9a3014b26c5b92c9745fc86a5245a48a2892b24ca5f0f422992a5ac827296a20aab09c32d144152d693c91f6a1ab43542ff4cf383820a2a10fc21f15651d1616e83a922d20fcc3a24c858f2206ec36e4757838a1b7210fcc850e6e006410f875719e6183c30896432c254afe5208a111a42276a861c9fb13fe27cc4fb90c313a9321600c821f0eae3214ac18cf32c8650e43838b110c1e1e440e086dd0faa1a74b2385ff01ba4efc95f94b4ac8f15bc2934cf3843e1d5c6798c84ac4f269c57895a3946e2a946c3ca4d1ba6281a6b3c00d0d3a361a679c0192b4637cca1c860f0c22359c39b961719e5359e413880b162250e40e08d66990b1d5c64296430e62087c00c860f0c22584e93c8cf29c8726c44528d93951e29c45268a1f218627aa6b3cb11104e37ccad188071acd321610f8019190a201c57c4c85843e00646c988351909364e10f86110c1e1d5c39880191c8600f401c8cf389ce33cc2e98d93013d390e00c8e43007e568ead18df29c87006401d961281fb00ec005851d01fa17fa08bc285022e00ba3abc21f0eae1ccc00c869b0f0a390cac186dd217625643b387bd0e6e2c440dd95668eaf087c3ab958329be2c423abc21f0032357400c87570f7a1eec398821f16221e3406396271cd6559e2739567013a00fa5b2c433086a0a3c0948b64ac4f1cc49128ac3146e1c1c3ee89a715e2139c0479240aacf31f40075241a94a0c823abc21f00321d5c6aec8351e89338e50c868714351d5e00c821f0e621d5c00c873119c6269c5788ac3244a357271dc2d7197a0e8caf6819d06f60adc9204d67a8de108a3abd26526fa31f42738df31cd6487c00782eb00aa1f5c2ff87571622202c0df946e9abb139c6ae8df28ec329341d18a1e843f2ad4b1387371ace087cab38e3b0ec151069dc85268ec3591c6b3962700321c1ca20883b0ec1591e00c821f1ace559cb1387372c8e38ee2e58e3b09ce582cb1a953aac8f1c1c413883b288351049b642e5847a0b92b22c5730ade11dc0075643807600e43e356419076443aab3cab51ace087cab395830e0e515c79981c529d958e63c49456ac575874a2b54838bfe5064a414e438f76390aab3cd67043e560ca6f9456a4f315cc93c4d679ace559cb1587c70072589c39b821f2b061c1c273963522ce1f6c4d48ab517b258e4007963f897249eab1ac0552c1e364ab15cd67043e1c1c3ed89a9156a2f642b7803b2c5658d2b1cc7fb0ede1b740de943eac6b17fc08c8d910fad58ae3ea86c90bfe4efc3ff83a1062e50fab13c21f2b061c1c3ed89a917b22ad4a6e87ff2c560e84b139634aacf087cab38d6700321ef43dd95832c7158f690d9576ac731a6c63e84e70fae00fc0a2809d001e) (q (ReplayFast.packedGroup 6 0x16f4194808f1be23e7c34d964f2c161f5a7cfcab71f2253e451b4df1822e17342de808f155a04d43f98bd71dd637c434d87d700ae0bc40c696390db137c6194874fa44a2adc51b8f911be22ba450f96711399045e08b874f19aa49827cdcb2f1b41335609a883910e321c43f6474f822e2ab409a874f224a33543f485bd0b724814b2690d51e86582c25e8c3f1b7937c620494f727b134c65f590b51f3d33563a781350fda17444388cd5022e0d6ca6b8f9a99ab33545564871904e52d441591fd0f7a37c23a7c11726e22ad43a787e92c991d3e4388aad026a1fb42ea9371022e0ca42f5874f0d3658f43eb8b49218206340074871955a4dc4a5894b48e9f381c909874f145629a452089df14de34c41fc816110e14dc608b8329155a04d42e887ed0b7a16e404784bd0972212c86a93710d361f5c1698057001e063436c876f0ea620bc1f88ab5292f28dc6cf94fca6e358d46de852722ce5a1a703d49714ed087e36b8e0708ed045e552821f155a045c9b88e5b19ab58f4648958a843f045c5568135043e33549b8555f889208d266ac7f30baa396c00f8cd529af5974a69ca610e26281a66ad12f038608d411882c703e5087e10f8117a6e22ab409a87f30baa1fbc41c8cd5022d4dc655a81352abe4edc9b8907fa0fe28da9b8caad026a396c34d963d0fae2d240c682f12183016402b8be70996170283fcab7143e3e4464e474fa4261d3c517907f13c51d3ea4b94e5137e27044dc89c3138a252c4c18b911ac221ac70c94d326e218dc34787a129ae1d3c51390c113b11d3e5c888172bf2102c2c88add126a3d7c11e874ea92f294c5128abd147a525c4f8555f956a04d453887f30baa557ab44ca4d210627aaa58c1350d3658f43eb8b49031a0bc402c805717ce52c2b43c53f0dad44be0de912ead0b151c36b5683875e28dab40c9cd11f6361ab3fcc8d066a275ab3ec075062559ee0de8b48acf34fa4b3bd49921be1daa83fd5eb1a62291483f8a16ace70d740114f5b833a3d6a08bd661026a5594b398fa5022d59ce2ff921b0a7a18ac942879902460c4c3ea82eb27a61b5aab2c03b2c8620bc0a3940f0bfe486c29e87990a4e3d1e34e86d69acf063436c4cd58d3658f49f14b5f8bfe14f429396691acd2ab655a8b5f026a48c42e684af19aa210c55690390fee0d845528a9b140e1c34a444cd5946e335454d4eeb8b9a16f4918883723e133565af964f154a2d7c91885cd0b7a023c25781351dd620dc5388ab7149a33544f58f47143e0d743f94f4785ba59ca66ad497066a287c7738bfb11fa281c4bd870d19a93bae5af85cd026a1fb2556c8430bca3baa33ec67d0a0213fc2358aac974b0d145d24c8d86560cbc4ed4b5f956a32347a38839104e1e7cab2832906ae0d8451b8a9b154a287c5038687135a1c345af8ce8aacb04d46468f47276f20e43f74f47956a2a3c7a393b7146e53744e2886b149a0ea44da53b7951e04d43f985d5146e53744e2886b13d6469c5264f479e8e557c5384f479e8e0d949db555f943e4894a638a27289f420c4ec5213946629b45248a1b292e279a7a3c1351a4a59342ea8a711e8e28c45238a19292e27927a3cf47137e50fa7a3c94b143e484c7a34df18ba200fc0a3814b2aca17fa646cdf124c23e6c55a9261151e28dc64693ef06ca58b2646c32906b60d74a278c8c9be337c410fc84b043d49861ab8361271937c65528ab51be2498451b8a71298f489450f89eb287e0ebc197806b1e6d498609a8c4a9be304d43f985d1241639ac09a87f30ba2486cb329301001e0bac3eb8df10a7a18ac5a792609f370ca45538aa9298e574c7cd8bd90baa0d749128ee4a89f513caaf8beb137e271447d886b1f3e374c4ea555f8812291c4fb86872b7e1c340ed95bd1d3623e447f88fb17b235844e68fcb2abd59d6458907cace741f4b38c8fb19b141fe1a0907eacdf1c2c3e2566d86563b929dcc08f1b4d045eb358313062a4ee408b566b80a20454044565b9dce2832ae5c1610812246c4b189cd1f3210dc70c866f081a2ba41d283a7052a15fc5824b2b85a61f445958312a92f0b5c8414fcd984a43027a3ca3f1e8e276a7cdca33154e2aa45458a49298e279cae990b51f35323653a8a77293e27ec4ef8a41292e2ffc7e648478d0e3d1210fc7ef026b04d4305821f191a211c09a88311ed250e4ac18b11050a3cccb2d4c8d826a181410f88472b963232932c1ff13c93d162448ed2991b4994646854f940e28dc5528a9b143e29342a78d86991b1cd44238135043e20c44158db52a4a324c3088f45083a47dc2b48b11101a0a0cb3587eb06c6007427c80fd191959ae3f884590bce05d2b34c00b2c8e17fa932c847026a087c41892652cd23e2cb2d5669826a087c423883124ca3cbcb2d561f8c1e2c448078287101d211e09a8605026a087c4238c8b0e5259343f285d52c5a40967b4860f201d211e09a8605108e04d410f90250e5e59343f587e50baa007cb0f962d94e24a2c9bf561f9622183ca9283e305920a1c98c822b26fb1164a1181411829409642393ee9ddf3bbc7d94ed384ea167a423caa51da6211a7c5c35b2a4a20fc7bb8f8b1622315406692829da7087c1ad872f026a59343078611162217548078ed29e5f549441f83570c220f7c58892db09cf0a1c94184e7062104d609a8aa489cf014c044419380ca) (ReplayFast.packedGroup 6 0xe84b01443f887e519c3fc96892db65b768ec800ead130bbcb4456db887e519c3fc939fad324e7ab6cc5d12daf1cbc3f65689ab8e03ec5f3968901f62f9cabf8e4b2d3244a401f56d59a8654aaa98c62d2a622adab69c2a704655a2632b803f04aa4e548ad95f185125992a98d5310ff557162a484aca8cf2ad409795f1025e1f5464b80fb10162f9c1ce95c51b5104be0979466abe31f5c17682ef001e201caf88d5a887f29c4b69843f109630fc16996d52d1230fc17782ed0d363c442ea80210fda003cac1852308ee44fc80a811f01e6048c2ff85b701a55b56b69843f109630fc169964f2d135a2450f56d3956a10fe73d869b0f0a4ad421f56adad5a40a2b68c459082e4372b67cf370ffd5b3613a8cb4ad9746bc1cb4c2b8d0e1c2c61556c9ab922732011c36300455b1e0e19368ad8b252c458908d8b3e0b8416f908cad7f2af49e596bead870b8442c56c19f22206ab5ac0fb1b525ad42ff56bf954e294454f8abd2306282ab5ed0992d77500401f56b9a35e0724142915aad6f0f5458894f5001d5ad628d9130a73f148c89f9499273e480ab59c02b00521e6284bc35d28c939ee34d87870a36526455f939f1cf617fc07d9096ad631cac1ad912ca8cb0b9c89891330626071403f802ea4971e1c925502585ce40941ea96a72d62201c3078611162242ec81d913301f6456c3f38bef048e519436f56b18d361e1485d96af8dba031c36c443f9622093c814843f2d5b17ec1cd56ab8cce1554895d12b0f6159d6803825aa4af495c36b86df050a09e4642869d22b6003a967c2d506564b3cb3a56a98cb6108441556a790623912b52c15d0cd1500621096a2a133500417780fb21315a8e07c8e112c2300e432d969f2c215a862f391bd8e5e46f2b4fc5230cfd50063de825528021a9cb4ec5230ed95a6e32c90b90a421eec2ff921b2cca0e443b45699a4365992b4bc4af09ed5a5617788d3200e47fc02d5693903220541f8879f1bcd59d616a9674ad2356544e5557f807203e42ff853d1c96486c315839d024648f4abf8527001a096aabfc5232afd5a3e3959002ad1b17844b34eb585ba3ad2b45c8f906455a1e0e1912f1f1559fe3c290bb246e560c36e4f8b846a08c415181f29e5f05840af806e9a17322c7c58f2e8feb0d6c3fa4b2b973a2f644908d0b165559e61b0872f0fed4b3e9679042ace3322c92f8dc0a3f3106c8fc565d989a39c2b27c3651bdd3b3e1958d3b05f6068c76756418016003417845458a8a162aaf9c2c9038237c2af7c49f005d572e43a887910a6230403282fb05fe0cfc0d743f787ee4f7aad6c06d0b4121de3d48876a55300249544b718e362dc2ac5c663000d20364068e58a4ff0f7493f556d8f1a57baa2ac4c728a9517e353945ea65b0d64996554d8b1e17d277dc60b1df554fe3da8af90d42433c60e88270cbe00fc155876d272a14fc60a92550e093d861a08f609dab1e9c76a553d990254fa10fc69d043d505695a9414aa3f2044a95523d81f648f2a41cafd29054aa6954810291a30d14468467d8cf219f298ccf43263153e619f951ea7ff15bc9ff54d7882a54f29aac2e72a9946d635291b498071c6c60152e580464d52406c80d25c94a560169294a4ff00a493f54d58e12465a802c2e7200900d61798034a9631c34ad65365805a4d92a2ac6a328a94cce0069332a6971a3c9a55275801a49d293bc65524ed474616b91d099b30b5466c54018f7a55b29ecc6512c814dae16495f287030b5c1c052f185d24daa946c7090fc147be2a5928c9f4f0d1c7d3513986e2500288fc42d2cfd43ae3208eea990b1a7c64250c785d24bc2286c52f0a1942be2d79138827b04f48634f5988da43aa7a1c289223d37c61af91ee993f1e147ac4aad82b219a2438c7a503c24e0a111c06b1169045e08b8df1026a18141119237155a21c4b2685d505e6497c5478a3714e22a6c4f58a61091229341fc8aa5242a1a1c58882dd066a572c769825f12da23ec5ac8dd3215d2ab62e885bd0fe643548928563193e1402111c135022e37c4302925f044659342ea8aac83ff535452c8a3f142607fc4ee42238c0a497c2e885bd0b721fcc3f690d50972158c28d93d9193e3d0c05f836704460874588880b100e576c145800f0ec6015c3eb53d98d361e147c487d700ae063417853a58d361e1436b96790db14df61d18d3aa46f1a6c3c290bb0db1484e2de92370b8121c64388ab69e8314fc3cb4df1826a484c8e692131be2045c403880b1622183c41e81351e82071436c86df0faa1a749b48311062e129400e87e92cd617fc2b18dbd0ad613fa7a0cdf1022e20f441f8871146e2adca008f9115d227446b089cd11f6272c6e08a8f154a29c452689eb1556058416e83351e8242c4334831f20da18d45965213822e37c441e8871026a484c9c6937186ca312a909c871022e37c441e883f2c5937c608b86051be143064f88a2503fe294a6f8c871022e04d43078611162237c46458f69204a250c1428c5b0dbe1a743f68c910bce58b26f8c871026a37c4629938d06ca1fba6f8c871026a37c467e87ed0ba2320485acab7274a2a926f8c871022e04d49128aad1be21fb42e88f9f94e23d5e54d8a1f13d629847ab8a069be32c44a928283050e183c1f1836126324df41164aadac5a21c608b8135106221c208bc135155a045c2e68eeb0fe6))) (q (q (ReplayFast.packedGroup 6 0x459cb6e447588ea11cca8653678d3e58248b352db801e495e04c85bea44729d454f8a6309124d9a905c00f013e37fa7d7c2ed1f5d385e2dc85bd28ce12f470b51418b7216f48bf8da8a0230b54841443f89fe13f42a0858a81172adc21f808b022e18b4a488fcd939a381e47d95a2887f022c21f85d117f65a84b164ce186423b9ca3448bd945e29a452289e3142e0e8c0c2443f956e22f404581170c5a10fc00f8e070b1a29c4425952b139a272c4b6894b17b2338454d962d1cd60d6c3f887ef0b662a9438384890d0e2d64694819d1322003c17591db0629381e4688e07156a54ac4e58bd929c910fe42585d506ca593c62a87f7151e1c1c21f8ab6928b290419a89de91a31cac1ad968683ff07fc51448bd951e022c45e81170c5a2adc51b8a4d13d6454475148bd8116045c0fa862d0baa0d946258e550e0e251455b8aa511a20bcc5388f911c8a273468d8e091b8225b44e58a371536298455582dd09122d644908e750eea22f2505ca41198e28524a2c7f9156e2a3c5268aa514e21cec3838a37153629847518687091227344e8896d1ac22d6435f8f1521ea57a2468ca8f087f29345388aa5244a28dc54d94a50ec2298450f8ea30d0e0cac2448d99139a272c4e9904d11f621ac87b8f3921662b72045c43f0116212c46885d50ba22adc2c6894514160b9cb3087d722ce5824705c62d155f4b946184a0b86ce1fbc3838a0b14da290453789fb29f22852505ca4d1416287caa18fcd13d5282e5578a23154e53e45054945887e022c46885d10b1a212c6f7835b1c1618b44a28a4c9c17022c425843f11a217442c68def06b6175490d8e4b1c160024ae0954922b5382e3958e0b242617fc079802f0a96151c36f86d7036e55aa705cfe722ce027c3eb80390296382a70ac25b0735251655b952b13962f64aa18ab491a3022c425843f11a24ea4538858d1c2a5afca9885b90b7a12f425c89451c2f3f9c665d2230bfd251654d92db1c2e25148a08cca9c2b10fc04588d10b1a360e42596d691a310fc045884b0fda1fc438387290e560ca455b88d10c5a39144e689cb13a6346c5ec886b27e22a3c6c183ff2a860b9cb308c550fae27ac34e86c9269e0584a29901091a31fb4ac187290b7216f48bf921b0bfe03cc07d8fe7005e459c62a854b0fae0bb4589458da4162a92045c43f11a234340458ab71f222a942c68a9b24ae29322c6c5d1154a16343168e45139a272c4e8896d1a36358470a50f1ab26170270acf911b822a6c52692150dce38245558a7121622a3c90a88f721ea29842448b5909621afc1388afa8b1b17442ea8d0d0c1e18445888e15256a0224257858c9c2b2a6c5268aa5242a2aac1ff93f68b1b17542e8801f27da170404f803902960e6caa793651c2a24540f990f08aef15dc307858c811710fc468808b2a1218b432b809f0b7e12bca938a9b156e3e4472289cd2bfb346c9088aa4aa4f2adc0fa8f911c8a27344a588a311de346ca938b9b14e23e446e08a9b2bfa13345268a8f143e3d867b089eaabfb2a9490a86e6aa4f370438395178dce2a92a84c5bd28ce3f9c04f85ff0076488aa0ac4fd08de47d29fbd3f719d9022e21f88d101162adc5268a9b1f222a9492bd183140d2a8e55191831409332e6658f671ed3292450889f72bfa292a7b3c32b066627ca70bc32906ba2adc665ca4d07fe16f40478ccb198e3d9c1924ccb9f22332a045c08b05ce0f549b48385837e2c42045c43f11a20d94625872f156e2934816862501160e1400684731d2216e4047862d1c8a273447d83ff1c2d0e163ea86ab031e06641c286530cae00fc58885f91016201ca3790069c2f287c663c32b198d0e162dc85bd0996026c405803d08520e5a045c365189640b43eb8e170cae552c40383650c222c442fc808b02ee2cec16183850442036a70bc2ed001e16e42de84710986026c01f860f1622505440385ff05860e3ca8448d19c2e234434f869d0ba2003c30786111622324495a89431ed2456c3f282790dbd40960e086de9c2f234434f869d204a10fc00780fb1c2e194c32b803f2a2e495c84055178d3a1a7c00780fb1c2e194c32b803f01324d3c78892579622202c123915a9c8b5b04a8296c11c0a545a70bc5b90b7a58d4644c56b0bfd234653887d705de0bb41699025087e5adc70b85d50ba2495c644862d1c8a1f9436c819d2a4e28945548a0d14ca27c4a6988d0aa4f5b6c972d4d31549495e2e8860f282a3da43f28f0b27a6549c2524e17ad6e1f5c17782ed05a6409421f8e170c5a552c3088b110bf2250c59d9257054a0e141b3819d12ce1fcc38396db144a2aa45068a6513e223460ed88d0a4af5adc81287d705da0bbc70b86530c22250c307858b001e4b94394849524ad5b6e6c18aa5143e281ca7c8aaa9b0729244fb8d8314954b96b5b80210fae0bbc17690251c2e552c31682d3087e183c3088b11282a17e40458143048e0e6c97280d307e20ca40478d632d822ada70bc00f0b7216f4a33846b08e2026c78585ff0c1e1844a0a8e1702ee3da43f392e4ad6f1cacb44c6111622250cb01c1c10db1519e2dc85bd08e236a67f385fe887f10fc1738e6b187e1f5c73396b7001e571c07d96b517ce195c01f909b04aa456c89883d10a3659943b4443fa8ce1fe421f86a70d52003c55b96031c9636a2b01c0fb17ce18b432b96d5007e) (ReplayFast.packedGroup 6 0x31665268f9118b13e7e16a832b2d9d39ee70580f92b8238440074e0b807200ecb4f444786ca3952045c05b0caa045c04585d122ee16f425784bd097247c44188d0b007e107c84c8df32b821e7c00782ed1fea2d749d483a1013e5a8454d8aa5242255f44bb408b80b6195408b901f011504be20c882a8117016c32a8117011604bc6858e0b2d3634342238e7b05ce47343eb809f08ea2e2c909800f0ae617fc0c78df3071259ac18b4e7b80b6195408b812f1a16382c90d803d059a022cb4d8d0d088e39ec9728a9b27520dc49118f9f143e175416a809f171612bca44914d14d9111e045805b0caa045c0978e0b2d362a6c68693a91a1641fc8bb9141088e3e7c8bf84c306ba39842ff838929c541fe2ea87e5013e2be42b98b8a9f3f19548bb85bd0986023ca7183f120fe3e7c5248a1b1b4e2a9a83fca4114ea369c50a4f9fa4122ad273dc03d0caa4dc48a0801f013e2e2c90993170ae617fc00788271be60e3c3f487d7032a08ca705c05b0caa045c0978d0b011600fc20f90991be6370454d879f055a2a9487792150c5614f4a8684af0dce25dc55595951569342e01d8b2908425a8cb21421f807655fa097c655106236d4097882b2d5247dc5a3856f2a19022e02d8655022e5a9c7fa921b0116087c68589272c2200fa685c05b0caa045cb53921b043e55e412d8e7b22ce4d9c725915a924f30fc85c838f17cd111e32a9177228216f4261942a843f5a9c32a841f21325704abc91671cf5022e02d8655022e3fd4b53872b26e2450400f808b043e00f40f992f90fd22be42b785732a19087e32a803f083e37cc41591ed054e455a045cff500765844ab2405b80b6045c316808b043e111c2e892612b261fcc3838c308b1b06a452a4447843e016c08b808b088e163441f95251a1618442b08e0f244a2c447a1828308b20d847cf444780b6087c08b86570ca618b40458c8b156e2abca4883611caa1cac4e685d511de007c4688a71088e067411894331f15111e83f96b6843f016c08b862d0116497c10f85d1088e4984ac987f30e0e4e3455a8e6b273e1f5c4d0868500ba2adc5388a8f2922272c5ec8aa50ffe1fec51b83b30762249a223ce5b06ae0d849f7421f8116497c10f805b022e195c329862d14e200fc5479261240e39ac223939f0fae4b6c34292e51342017455a8e0b154a1ffc3fd8a3707660ec455b8927a9223ad44e689d10b22252c68d8d610b4e14dc5818875124e23640ef8e090dd61eac26784b4a73f1f54175939f001d4b6e1638e6b0c5a399c0078ab51c161ffc3fd83a10ede0c4c1888079037e383c017844f0a360acc9344447a40e087c045925f00b6045c32985d5088e1f549cf9104a40f022c92f805b022e18b450f8ab5287a382ea4a89b8888f399c3eb84cb0d524b6a10fc69b0fae022c02d821f271a0d5c22395832cb2405436883dd02460c62223c08b00b6045c34d87d7043e4e3422382eb1cd60d5c32987f30b66003c2918991157e126436a8b4f215e0c62223c3571896560cac49658843f022c92f82d30d36016c08b862d06c2395439585d5003e2344aa582c7046608d415482b1033a1d9c3b78ab5043e0bfe51b83af143d087e3fe89bf137223bc5c8949114ee27c4512806b05fd023601580290f39016e70586570ca618b404685d1043e016c04593cf1a1a00fc20a8c310e0e1fb43f9844706c6482c1769206a79f174472d8ff500461ca490587ed05de03ec01f9319888e519a705c08d0ba2087c0458e170b7216f41b1809b097a12e4b1a803f0c4a003c20a825105da0e5c3f887d7089206549ab408d80b6087c705808ca27f17542dc408d811a486c10f805b011616347fa95791cf61a7400780fb2b8217fc20a853d04b64adc8ad4e7b9fea1f5c17381c70db2560c58945b58ba216e42de84bd09723ebc00794532b8e105491e421f811a022c10f862d0ca6195caf4421f843e02347d7913e879b1054aa5421f811a3fd473d8c3f05de4f3c32b8653011655440468ff51cf630fc17793cf0cae194c04592b7007e09542fc839a811b016c045883f24be322c40685611a1a105c20a808d0ba24f54a84408d811620fc2b0805b101a105c645925f1a1a027c20a808d095e4f542e0408d8116016c9728d0b191620fc2b096712cc62a9202dc08b06c24c6402d83c91bee4bc4ac9858d2c1244fa02dc08b26320d84ac995490ca6195cb04858d1caa1cac7fa85d50b6a16cc00f8f8b0382087c00782ef01f600fca33805b079a0232b5bca2305aa5ada10fd54b082a552c10f82c7093208cc95b802f055203cc1cd56b79446472c4f756098116195c329862d263257a67d7803f082a0954ae3800f0d4e148c57e876d0ede1e7c55a8d41156d552604583612b264c64aa4858d06c2564c98c8bdf1caa1cac7fa85d5003e57a420a84432bf707cc11955e99fea486cae095d3013e484c2e085ff001e03cc23a846b0c56152c36b55d3807600e407c867f04b614f4a94554981164c647d79549227d564e2e88dfaa27f480c0459699227e003cae380fb082e1054ab5cbe7007d44fe23a913eaa933ebc0459319187e0bbc73d93cf8c5603cc9e785fea6330d8441f9525079e1584588931905925b42a98d5d3154d2476b0381611239549e17387d71f5e003c07d96b50cae16dc01f805b0616519eafd839ca7e316f42dc80990972)) (q (ReplayFast.packedGroup 6 0x3e4911800f0a465a643b280c70de62642a19c4c728c550c608b91b70e3a08940e78e492a8a39fe82287b904aa1db42fe85232be24942724c1cf022e46dc391871d0e4a1c1c8d2862d143e2ad4a9993bd1cfe4ea45738a4114a63924a8f53fdaa6a2ad29acd31522ed46de1128117236e4d648bb94032b8e4c529acc657039d488e0a6814f2d2946de1128117273e46dc01c8f4f280630cc98a51b7844a4d640e75093acea0e7a151c2a705461bfa7a7c2a9055a1bfa338c6710cea1fb2112c1cf022e00f49c785710aea1bf439291b6839f073c08b82250d421a943518e7b0c8e045a73dc1eb001d39269d489cb2a822f642448ae7147d0896911822494bf2a6c4f58a07174a2982323c4c92461089608b8225039e191c3028a5f0e3a1e4c06392b328c5297e0e78117044a36b42ff80fb1c91191e3db962a844b488c1124393a2b2297a112c1cf0c0a191c08b8e7b0e3a1e4c39291a503960e4ca2b952d079600fc07c82249c934c549184393839e181408b86471cf61c9438e91a503961e4c9d48e490fae2ad4112839328ae1fec14589c5056e21ac9458a1f149a281c1999092844b07ac00787250e3a46940e586050f2617fc2389457044a091ca37839a9c93073c3028117234a191c38e93a90e461c9438383a11c9139ee3238117273e07ac98a4e49956a1ffc4df896d153653647744647822e4ed408b86470e3a073c302860328ae392473d94f5007e3d0c8224e7ba97e003c29189b69c93382ca894647839e181408b860328ae191ca0195c11cf6003c3c48523007e1ee44db4647839e1814a2b8029049e382c323800f07e253d41d08b090f3e2ad48c78ab6843f00ac72441cf822e073c01e821f0d461a94350800f01f617fc29e8f4f26af486c315825b024a456a7a7c1cf043e045c35286a3001e03ec2ff853d0d4200f401d8f4f256a456c7168e59085148f61b1899c9efb14847be421f843e488e1769361022d3df63db8b429abf0bb43078b11256a356e125839c843f3d3c0e795110fae3df400741cf822e073c350922303d703ecb078d5e839f3d3cab48d5b022e4d5c38e8725043e0bb408b91a5247a07ac90d81cea6af3d3c10f82ed1ab6045ca018417247b4694abf421f9e9e55a47a79435022e3d3c10f923d27da17fc29e852708e24ff4112523d822e1c746ad8f4f247a03ec1c8800f2d322bf291ec1170e3a356c7a785ff0a7a148cb4c862b272a048c91e800e843f356c7a7811728064d5c9cf80f9234a087c2ff847116194d5e07c9356a80745dc60a8b470dfd4d5e8d285ff1c9614f4291862b001e048c17794672479356e08b93571e9e045c8ec8d5aa7db0acc3e44d5baa224fb43eb838f0bfe18446ad800f08e2089415993fd855e1c126adcd5b001d4fb600787d7071e18442ff8d5b08e24e7a9eac17902a14ace2628ae0a4473f9408b519186c207a4163822ca29f2034874c83f17c13d3e08b90e91e9e5704b4c92031fca4644720914ea323045c7a795c11fca43a490196991cf6453e8ec921b001e4c5423b853d0c5643bc9e1825a9e9f045c874860f256a453c26485b90b8217446c48fe51e9d453e307914f0d424aca8a7cb110c1e46443eb8d5f05da2c349ea9315229e488c9cf53d58fae0bb498a93ec9e9f045c01e803b0c1e12b43eb82ed05de2c34b2284c52aae15da52fcf4f14bd4f3e16a8a189cf739ec9e5d045007d4e7e38086fd05621f229c4c72503d21c02988d31129414d5e350860f2567357c7f25275897649d2911cb11232211dc2fd8b3b0449464630792b516221844576824f2d59356e5768d5aa2ef1c048f686fca1d3045c34c871d1fea1f5c177800f262a1c0437e950d24ea07a42b785230f9136b62b7856b0df9310e37f85730e012a8e87492b30dad045e04590eb022d18969d48dc1100a36b454d45b586ba2d520ccc5ff01f60e3ca9d4195ac92297208bc08b0c82173408b8605032a210c2b091410b6a385a0cac08b0c82045c2e685bd246218140ca82e70fae11cc0cc84bd17f6189455a8c43156e2a6c7c88a4d18b25a445514c4385ce1f5c73596b5001d18963eb8c3f2c6a459a0ccc08b0c82045c173923122fe180c30394570bfe44c407d9431207506560458641022e18142e685bd2462488c5388a1f188612f425c93890c4a343400782ed0fae06640ca919107e245da8c8c2ed26ae0e5c1cf828123214e260478faf001e514cae382ef01f6026491e8c8d05aa0fc4a338321074223e46049209a39e27aa621c08b0c82045c3029231095e488c62193a914e248249cf8aa92cce2a82904cabd27964f3a621c08b0c82045c918917f0bfe03eca2b93890c0a488c53884af1f5e003c23a8afd0eda1dbc3cf93cf24122aa45328c43154148269459208a79f298c5538c43153d488e32092310b9a3fd491193f10972543c70b52238c821814918917f0c0e515c9b39222a73f4a2c9d189cb17b24ff2928d25128cd45de55b93a922ed4e36afe89bea33330cc00746478c8e39ea619c2ef186543a636d8f0b12b24662709d2f903e606dc70990e90469313640c8c4d0ff94d9e34d824f202a1daa96dc7350fd94986b188aa4960f455c58386d6a39f0b548e75223956e481c94593a2a423287c6638a4ca413205c4e58bd92aa9481ea0189caa2ef3e44ab98816a2af1b6c14386d6a29b22c483fc2d5143d) (ReplayFast.packedGroup 6 0x36eaa0ec1772a25505e3da8827267e1a840bb92990c165874a879621109d2c1e34c8dad1b7a1b5cb598b06a6474b543ef49a38076522212ec82f104e05dc3c9950f109e107421e844108864acc01f932304ba487400786a51b59097600489a304b94c8e9918dad0faa51e44a05323a43a50744a0cab3156a50fc4df8bfd0fb61f7c4a08715282d41e675088a8991305dca87882f20f246e401f8d9119124c8aa99c6cf018d41e601d8147199617fc00686a308e241e2a89c60b2841543e3e0924f1bab209c20d884e967f4ea45ec8883156a4ef46ea8b3f2b6554266e88a44a5671a8c959803ea9eb1f5c1738ff502ee126c01f96a9084203e4427937b2a5209f436e54e387960b1422754d98d3252fe24d8ff52a254a467be93bb1f7619fc321c6a30c8539ee34c86d722ae47ba6c5c16b1b1514ee0f4932082ef14ec0bb8cd58caa36920bbc53b19aa43ac32a85c716964b6426484c723e220c473d92190d421ed458d933f05a6441402b800f084e3054a01942f02ee027c92987e70ede008406d805d156a29347b393cca43343542938ccb0056486273dc53b0caa4b6426384c9276a39ec29d8b1b1f5e42641778659001e4a44b4f54a183d21c0a67fccff142d525e0af8434a92b0b9c83483d104f20e72a44c82f028e332c2ff948188e2398a9e2c039105e051c66585ff001a1a8c23893c4a8ab1efcb0c53c7865e47429c6cd61149a2a3c69189ea99ff0b541dc8cfe84bb09749e3520fa41e2a928dec33f13a934ce94c81c1046a0a0c36f4bb585ae28da29dcbb510622ad429d8bb5106219542e392d91a1612bca2a8d331c2e491c9f884b9237a066c01f93a9001e2a6c20f825105da37cc1cb879f07424e344024d338a7619545da88311a1651542e38cd5228204ec0cd8d331fea003c24d90a100ba29348488a1e9a67171c6995455a13250f67d78659007d34ce9d48d33149942461dc8f9e9e6f177c2234d9f80ba424267fcf3715cd196632c87bb0a4233fc2ff86a727f105de08f81769a67287c1dc8aa515362aac19582d5242a1f14699907a8a772ed44188cd50caa04d46cf85df02761fcc9128329156a2d2c96c964b011e026c04c80b921aa11c4923803f001e428429d85270f7a50bc417876f07e2525a6cfc655026a2ed4418883719aa592c6cf8ab4a6af1a6c92e4d9f949a171c3f983291696023c9ab8a2f05ba0fcc6cf94dca6af4d5ca18943f138a21ac9fe8a369acf1a6c07680f7202a359c1785435801600341788e66a86700fc8f696d2a3e7585c2118c1523e52b3603b85b08277020c1ae813b0bbe0d7456680c70fe526ee1d489bb11f150c62ed8bfaa7fb469c4f5535793d62a3c97bca372b462ffc8d344a9a44a26fc4e288ef10d64bdc2544bb5976a4d5cb54909927fa42e401f53fd976a4d5c9fe9359104d4ff632c8b38a6b31eec59c53579d5e1954a404bb5976a00ec01e86591056209c5a39426a633177c816528f86b657725dacbb50f8e4a3c4134bb595f20acc5da52f787720be2887c5db2dad335641c8cd5221e497e32c8c1a99ab443c32c901f19a92dee3948b7aa21f196c41c803f08362ed232dc8390cb6443a889c7b92225488e5a48f0b038e00b425251d9907a1fb289fcdad08e245da73cc1171cf2031a725c4c7227e363a70ac76f0dae4ea259bc7b90ed9267674d8a36904b17fc08c80fc844b045c0e782250cb61084b54901f267e209441893b501f2108401c909305ce392c90d8e14844b073c32a82248a270d744ce4225844a073c08b8f7d0a262cdc9da81170e3a089428992f7044a144c08b81cf1efa00fc0e781170f7e003c9598db52405144e08b81cf1efa002407d803f0bfe1efc29085131b6a4d5a7bec41f249d2cde59b803f022e1a940e787bf09921bf259bc1cf022e4bdc00786432806493c01f46438f7e131437e4225839e045c41b8645104a306c59b41cf822e073c11286a30d4a1a8432180f9029e357a619c69909821744a0a85bf0fe602fc00e46438c86045c11286990d421a943ea81cf18661c9439186531fca03ec01f96b9082a519c72b914f07424ea49118ab49867190c08b82250d421a9435187d5039e194c619800f0b664bfc07d87ed26321fca321c117044a190c7f280fb0d421a943ea8e7f28ce0e8408b82250d321a840e7862d1efa0f541eb9198a36f23ec66351999622392a321c1cf0c86045c11287d51fca03ec01f9467039e045c11286990d4218b41d086051efb4ea49fe4e7f8852424a619cc33182a4fb43814c339cfe00fc381800f055230ca73fd547055a46626afc039001e0bbc8494d439a8620522fec547095908960e78657044a17f492f81cf022e357c38e8e7f236e3df401f51b7822e073c11285fd24be357c38e8e7f007e497c38e8e7f0e4a47626afce49286645da2fec225039e045c2fe914f082a17e401f95471abe15c49e28e488bfb045c9da8117234a46dc38e8793018e4ea43918725044a073c55a85fd161a003c07d8653007e519c1d092238ffe54f4a6c8a9aa3b307b49c745fd80164acc01f9315082a4f0c23b85fd0a2e54a28dbc117276a045c0e78e49280600fc7a78c3326b139262b885750df908968ec8e49044a073c32b8117039e5444007803f28aa2cee2fc8b3b162139e62a48e789c93045c9da8117234a08940e791b70e3a50c47248e7f007e)))) (q (q (q (ReplayFast.packedGroup 6 0x196600d822e84bb107caa741bb868247420bbc6010376097489084a1093a05dc32a8dd505d601f430592c70cb22be4919803f0f76209494c4af995f206ea32cc6590f39375612e912102ee124ca4581ba8cb30a241438d3682ef195432c81bb04ba05dc30592470b8a16f404e8dd4a58f426496353bb8e2e281a32cc1bb0caa4eec32c929ea77705dc12e91210caa4eec0dd860b281a500455984a11582510aa06c60b0caa06ec0bb8dd59baa00fa9ddd4170375448612e91212c0a4eea949cf4325254eee89081bb04ba31f4a455399a7321f6a890c1bb0caa505c94c9121026a50740dd8655224205dca0b860b158251429ccc9af12f60964552512183761954890860b258f1964b5d529f8076148490e51218376182c0bb8dd58f7a31ae6ea882e975f1cb4963467f86620cf44eb456380a6003a0ddc60102ee2acc0bb825d18d6128432a81bb175e158c3058479158219fa2b1c17704ba128424e860b2a1e1e4c06385af092618342d493990ac617eca368dbd224251ac4179455253e4f4c27f942d041b08340f653998bfe4e6407b94eea73317fc12e921d007e36440049455253e50ec0f64cd585d60c4a635cbaf037619543058c6b04ba335409a9661253207148ab86df0d3a3d0c9cc4cd5a81a1a64b3090f12c1931ae66a81771582182c6354cd599aa09725d7c17715664eec12e860b094206ec5d753bb8caa09749dd92990376539409a91570d3e1a7400794f5248e332aa7ac0512b61539638f869922ad51ae2b584711995448600685272c8e15ac8da4e7bac86051c4174e47a99a1f7a63fc35f1c8d12de0de9120837706ec173929907a207c4a35865504ba491c01f41f1883e57da0ddc177156619549dd8e7b04ba128494c81f10b6212dc0dd80fb00ee17fc2b1856b09ee13e4396801c896f09749dd84a103e216c402e8655253207ac25b876f143e0cc416a916722ae2eae36e8707033a2eaa25bc65503d64eec12e84a118fe4a647fa800f0d3a455c383872d15b64dda0f8c5c504b906ee01e825d0942459c25b91570376092c17681f09cf70974250871f1cf54eee0bb93bb156551ae21080f9200d19fe9d4867ea86f1a643eb42ff85fe2ad2a06c71f160d4fd6272822ea777182c9d48ab523a6287a299c5330ccd43c625d84769e671a143eb4baf956a287c1988baf17b25a0c9de4e838e66007427d463f88361ef4416425d8c7e180412e4825875600f42908825001e1da4741807d21be51aa2a9c1c51e65097632a855304ba05dc9dd93f5281a04d4b268e6b0b92182c8788c7f286e4a642d481f3287a1e7ca0e8c070fb626a45ec89af12f6007c51b8beb15362934343936b297333a4503543d9be6209c20e884ea86f154c32a825d0c1659340bb803f23fa2f9c85c884f0c1a16ac6c8843d08820c4aa12c0f70bfd507634d9156a81b4fd49dd855325320b9c01683d12b561084a1e46598f7614845a18658a7eb09749fa860b154a301ca2153f58aa6182c9dd95130f765aea9ddc55315f31ef40bb8af91be6106c305884ea68720d476150f184ba2a926d4c7d106f93546b1387da9a6706fc11745538c02154a603c70f14c1154e2a9863f82ee2aca2a9c65504ba05dc94c86090c16154c31f964d026a16a46039291038a59848ab869d1a174fd40074c0784ba195431f860b02ee25724c0c4af09a243c24aec84f296918fe2a9860b2532195412e8da9083254049b28d0b2ba1154e94c860b0caa09740bb85530c7e593409a85c9003e2ad4a1f89bf17fa1f6c3ef92e515820ca416489808c7f154c0bb860b0c124a64306865504ba10646f995c11a162ad49888ff5001e1a7424d964522ae00fc38387370fb607044d48d512971154e305929904be195412e88110bd636a4b2681350b52172400f855329ca26fc5fe87db0fbe0ca475093431a663ec22a9caa71526298c5288a23147627bc38783a305ae0d0c6038161182622a44d889b300ce3584435866f1e72154c2bf895d0c7d36a6305865504ba05dc4278dbb1a1620ac8fb8b47273a15bc2e085c91b514e6669b800ea6232b04a9b5291958231aa832c69f03761b627d8c7090e1e296a644c08306312d7e176803f04a22ce41cb494186b244b233fcdc10fb626a44b594248c872a4c51d8a511f62288a12ec25d0caa1804a0b425d84ba1a6432a86430f7e1f0433f92990c162504583915721aa16a42de494184ba190c3df87c10cfe1954305817725321a6438395330de649dc2dc85fb0b562d7c0e2965f0dba0ca43b7940d273119fe34c87d70c0219547fa82ef001e126c33f85171cf64a64390860b29e9190e12e86990fae180432a81771be62be4321860d0c163224a87884f0e42107497f86fc8c871804a89425d8caa09743df87c10c1200fc4a086430d463f944d1c0f7199525060a3814b2cd2332c5dc800d2629190e832860b02ee18049d4825d0f8219543df8609007e4a64415884f0c8616e42d59553128232041a994368c87182c2638ccb01ee003c3eb82e9128109768328601283a19544d186432776182c12e9298934719544d1860102ee00fc305950ea0cb1804a0e865502ee3df494895130f7e07ac7f292990c12182c55993112d52108407c884f200e553c95b952905a64c5413b85c10e02023c09f81d1089e0ca483287dea6231efc9598b452621544e32a81770c16) (ReplayFast.packedGroup 6 0x507432a813d007e03dc9d687c726e608340a58b8b0996338c257841d02ee2b0499189a9135e26cc604897b10d6049c3cf875d09d9049e32a813d007e1f1c0a580f7275a4dcc1068b8b0996338c20e8177264626bc4bd8ac1095e0fc49c393e30d0a049c3738d5c824f195409e803f0f8e083407b8b110f1a0eaca16841d275a4dcc0a58b8b0996338c96a8147102205dc09383f1095e4e1c9f1945f00ba22d42c88685001e010499189b11ac226bc4bd8ac10e763574375829d151e5aac2af8b2c9abb083455247c78caa04f407b93ad041a04d401f81771056357440387c70d36327cb3f93a50dae1f5c6718495031a003c6b38611013a4f523e3c20d01ee195456081771be6357409e93ad007e1f1c93b8bb90a46023c04d875d1c864e9a3e3c20d01ee195456081771be61e7c6ae813d275a00fc2578e3b0972338c3ae93a7135226bc4d98c0912f621ac276c4ed0f8d1d769f18e6b0eba50940074ce38136413a276d225171e22f49208d690d0e338c52384ed24c949069769380971f28c45c78a329c77083407b8ac10fb605dc32a89a715e23574415813d275a04d401f964d22c245fc26585e900160034588880703e6520c3eb90df04ee0bc4ad1835904591f1e5368c2314d5083632a813d01ee4eb401f933f0d4254fc1f89373083a2c44405880727c62b0c3ef89a913663024482886b146e293471d8a1e81ef195409e803f0df237cc3e3865502ee04f401f86f901ee48146f9946b24821a64a059277177216e4a36809b243217a4006871f243655e438084fb041a1b7aa05d2410d3251ac32a813d007e1be407b84c7267a419e50f8a3720ce2ad2920d46b0caa04f401f86f901ee05dc145942d15b2130499b927717723f9409f809b2432145c315940b024a048c4d487df1c8e0ca47458319089e08245bb4ad9a7522ad45558a9b14c2122438a8ad88df3052c0a38825171503de09e8df30caa1f1c415883528d600fc920921919962e2c06e80f70df24c547348ac329661f7a920c13d1be619543e3882b106a51ac01f84c70d462ee4047809b25aa4c8c4d387d715e20b4c9208a36a75b2c443c6824f07ae456c57e93ad1c06003aa35c13d275a51ac32a813d275a05dc145803f01f2332c006921b2ba551ae32a813d007e03e42ff946b1772026c047817717de493c7219322a887269c578944291672a4c56482dd116626a2a45c19103d952163dd8d5d2c312c7658e862aa8071eec41385211622201c1278768a7771a944d0537f812a0c92927c835025d47ce13c825aa133070c1ac83109f7f1efc01f486d85da21b40074f099536298434484890e2a31c462e819d18d701748544ae38d4a079c6214aa3891231724aed50310db05dc2fe92b28e8b2acc9dd8a9a870b2acc1bcca9b0e2a29821b5ca6915c62a2209ec65502ee04f408b924f0f8236d41b586a11baa4e5438e969886d704f432a8177022e3e0c01c87c1044a493c15794a1104e106c1f8803d2432332c2de93bf0fca17543f49403003e1f5434c86a523e626849c342e58e8a2ad2145c84f10550986005963e827b04f455941eb82ee29d45158a4117b62b2209ec65503d61ef409e8c6a83d707ac09e86552a1e28dc63582a7007a00e48f6879f12ba04d455a8aab154a0a2c3479067143e2e5c503871110da1f6a09ec1eb007a195409e87bd1aba098409a9485158237cc1f882af054a4dcc172836b154a29343ed82dd15ea0cdc4d38a0715e20c840478b8b0b7a132c27485d3045e0e149bf436b83d628da172c177026a29b45158a4105ba0cdc6728af5134e27ec5788321011e2e2c2de84cb0ba613a4119822f070a0daa130c655027a1ef492786a10556184493e413d8caa00f40f5813d296a20d4146803902ee29c45478aa5146e293455594a50d1e0b7419b8acb15ea26a44d389b3120a2484578886b133a0c840ef808f11b22e2c2de88e105ca332c26580dd0ba609844f582bf1f7d0b96005948a827b07ac01c803d0caa05dc92787c1221a0fc415794a12432332c5c585bd01ba4efc26085e9027a2a6c5388a37149a2aac530868918e20b7419b87150fbe26a44d389b312d62414490886b11ee0df41c1859121460e9c172413d8d324c843eb933d027a3c220f5c41f02ee42640f595131be61e7c32a95c11efa00e401e8a71156a2aac347828b22ce469450f833105aa1f7c4d489af17b224844bd87ff0ff638ac1d083bf0eee2d7c43a800f11b258fc6038e0885172b0454d95990fb507aea89942d0caa53bc7be94f5083e426401c803d15861f7c4d7897b1be607ac3cf82ad054e54d48b38ff506f2003cb1f8b1107ae1e4414581c10e6e2a8c23c8d7b0f9a52e2a9ac41f1be61e7c01e8655213207ac7be80391b822b0437384af171616e493d809f0e6203040618ce92866281aa89c6551efa2a92a84c01b2d0d42268448a48a9eb107c41a882aa90b1a6c3c29485162153be17383d529dd0de65528c070e220de450354ef83e22c421bcc72d2d1109861d2843304c20de2a72c3a51605528600586a30e0a522e238921ca8a31a843929112a1134224a985443866e3a6aa1dca8b0e1e29627d8cfb114ba1c5454b542d82ee29c2a0bd509145d503634495f8a58f1c9ca50523394c232cc54d5121980e2a92668d22519a1375601c803d267e1a84a014af9a54e1f72412d46b0bfd)) (q (ReplayFast.packedGroup 6 0x5dc32a813d0182045c11280f7024e4cfc3da86a107e24dcc413883903321c7471a921f1f0635bc99e85bd094a06742ea86d70ede06dc5288a271422323461341b7a44a06dc172831d22d2447c254431da89e283a172ca2b128a309c50a41b794ea2a4c9f08a3a8333030432a8177022e049c3da882710721a8499f80f7044a04f490f85bd03321f9437f4199a4365a647a98766824f19540608177022e03dc11281270e3a1a6458387d70bfe3e940bb80c1022e03dc093871d160e1a6432a85ff243655e40769685005d049e0bb80c1022e1954093819901ee1e7c37c882b0cb600ec1128a37149a06dc1f982dd01ba332c41285ff08ea2e2c2dc8503011e026c3f28b3f0e0223e40e8831d066a27aa12cc72519f907aea0d903a836f29349d482e4833300ec0bb8117278a5222093c127018205dc08b813d0caa306c01f4127824e03040bb8225027a36c2093c0c102ee045c09e86551f7e20ba07bc1770182045c32a88311b6a20ac3da86f902ee030408b86551062306c09e803e81e30cbcb6740c181822aca068c0f91995030632a80f7033249e4093817703d603045f3869b253e03c458e40c183d6195407b819924f2209c12c8df3087a11040bb8127007603445c585b9075604d406085d3181a2eb490d957914e20c4c72389a9173a2f64604943f0ee10306093865501ee066493c882704b20eac09a80d124ee14742dc8b8b03d637cc221844109d2030404c80bb001e431c2bb81b7046915de55a92e529d90eae32a80d11716023c0cc81eb01ee49e46f983f1027a1a6499c86fd2cc24c3c3838a1f1b364dda068c199024e07ac32a80f724f2209c12c8df308861114220803b027a12f42b584c9288213a490e85ff21aa00249df81f301a200845cb906683d7195407b819924f237cc093817703d6148490d966524d107ae093929101ee066432a9279104e09640f592770a3a16e45c5808f1be610f422083f1024e00ec1d585d3181a2eb41898e47135233445ec8331287e288a1d5c5b9171605dc2f480991fca4c1c00786fd03ce1ce20f5c12701ee13249484199824e03dc32a81990f7636ea0ccc3ab02ee049c07b8655033210646f995c11fda15bc8b385ff234a03cc50f862b0a56151cb22817b14e2391c4d48bd9154a2ad4555868f0ffe0b544908e2b077e334a0ccc6550756049c07b828b0caa06647fa851d03d50eae09380f702ee5a6c32a85770756049c07b803b02ee343493d8ad914e115de09380f70caa15cc6dd43ab82ee049c32a920301ee00ec09e8fed09921efc9598419236a07ae09e865502ee003c90d825b2a7246648ad4127824e50e407b865504b2249c0f54259a4f2585c6f941eb824e50e407b8655007604f47fa8643171616e4047825904c2174ca298fe7175a424c588860f07e2525499189a715e207aa12cc65501ee049c32185b91716023c09e8ff504b250e40bb83ab0182030c04c9167001e1f5c8d2851d15c20b4c5618577033211e4a9987df0f3e384c4d789a725ca25ec5788d4d1af61f343e3d4b91549190e2b9856b033237ca12cc4c90f7e4ce2093c0f70caa049ca019484824f049c07b8655007604f412c9279296a46746f94259824e03dc01d865504b2579c1d5c1770bd2450212cc0f704b2174cadb42598caa03dc0938ac102ee1f6c4d489af134e25ac5ce897b15e229c412c83f107562e2c2dc808f018602ec1298a1f07aa13b61738312875705dc32a8dc1095e15cc2b584c315562a9441385ff0dd62c44308880b01f60e3c0ef81db14c22a6c503825f001e122447b81b326be577c50f425981ee19540938ac10fb626bc4bd8731249e370409e8df30f3e15cc55286e9171616e467481d10182030c97c8a06824f195407b84c91716023c92f88351fda0fc401d813d28aa049c7f38c0d2646269c588860f15e252540f5c253143d049e26485b9171600ec04c85d310da257207bc65501ee04f401f812728020eac0f58259285a190c99b92770a46003cb3084ec8ee327bcb5b8a23033a01ac36f875d88f2169a321c655027a00fc07b812728020eac0f5825909d250b434d84b9267a13b212cd40102ee026c6718b8b2c7a132a0f5c0f702ee049c32a9203027a00fca0083ab03d6107412c84e918fa37cc3cf8ac1240a29c49cc84af266e49dc741800f0a3618ac09281232c6613b651b94c7156913a60bb85e92c990966a0081770136338c5c584cb041b486cb32930083d70eac07b8655027a00fc093940105164dcc0a58b8b095e132c6719089264626bc4bd81eb0f3e2b0412c41eb82ee049c32a813d007e03dc14581470bfe146c315810528024dcc1d5814b1716132c67192d52646422426684af03d628c42768709171d07ae32a813d007e03dc093828b029616f4a00937307562e2c2658ce325aa05dc991814713522f64b0385ff0a3618ac091945f136621ac08283f103d64224274921b026a08343ae817b11662fac3b887c7036a190a459cbd914a2291c3fd82dd0d0e24843be877b19a51f1e4d9886b288605840e890e7086d1d760a3814b28be4dcc1f892670ece4f8c3b794fd0c8513b64d889a917b2581c6b08a2f144e28c451d891d1e96376480b855f053a24f21d5c0f70caa04f401f81270f6a50f2106c8b31489049e07b8655027a00fc9d6820d026a1f1c9b9814b171616f458884cb09c2) (ReplayFast.packedGroup 6 0x177c06d80d7023e4082668c78d1bb912ce25884b315bd31ee50c8a7b1512163c9004c6d8c924ba2634c83d18cb203c1eb8ddc8d2b40cc34a877e98af3fe416c877f0d2f1a5c4904bf5949a0cac16a82f305f623ac6048af1123226a487b8bf5149a2bc48368b91014242cc9918ab3107a17343f887ed0c0a0d9c3928a81154a1a1c7ea81df1332309e4e3888497eb29347268a8e972f3d0c9694b958e4a1fba293cdad0a4d2e3eaf995ee971b08cc11882c903992dd601789431bd12d1ea6089b8967f1f5423b4b3b8ba6025a2c2c68719f1025e04b835f0036035c63f807502d62cec59f85852ae216ea59fcb3b012e4ba259dc09700360d7c06b808300ba2cfc74985710ace1c1c393872f003213e423c8b3a967f025c63f816b00360d7c06b80750b0a55c404b85be8b0b06d463d803e897f01d40074261837e3e2a04bc5d3217e026404d858504c2150400784b924f6174c04b84bf0e5e006485f858504c202642a0800f09722cfc1ef809b00362d1c01f8661058e2104aec4b47807a159c0f984f926d612440174b3f87be20d42dc880f0c9614e62a5862284c314e45a3809b0132025c25f872f0032174c2c280ff06be006c59f8b75058e0abc115936b036a00bc00784910a3212e4130847696eb00fc21584bd07920b9c1ce824f04ae00bc007849116e92cfe20d803f097a2cfa5a3c4bf0e5e1cb4a104b3f8cba16e22c2c35f00fe11be0b78e3684c312e404d8097097e1cbc00c85d300361f54237826109f2159c01f8c1508364dac3308587268914e625f872f0e5a026c04c87070ba60d7c00d8b3f168e12e427c8579171a161c2c28539007e11dc16386a704c24ea43168b8f089e0e8455a87ff1e0a26fa5c7c7d50d0a1c1c0a980b526760c4c0ce83a1171e25ac5ec86c10ffe2a7a5c7c9610cd62a3a5c6c5d306be2e2c71b816f15c12e2e1af807f016a2d0a5a3d105001e06d463d803f097a13e42c28b4f06212cfe04d8099012e0d7c00d8b3f016a05bc5a3803f15c2124400781b518f52d1e01e8b47001a12440f9936b005d2d1e8829296967f42fc25f84790e5e025c00c87070ba60d7c71b805d167729c45598c5d163b163c5404019818200622a0c1b505d20f7c9af44bf8136174c25f8b1d0a8212f401f45418ba62c741638df1036a0264ab844bf812e174c1af801b010601fc05a854128a612fc25c84fc8a8300340da912f18d200fc25e91f4897f514c2488b4f005e0b2459d40978ba60d7c00d8727246a2cfc04b803f097e2c7427f84fd0106514c2b48495282a306204bc72706be006c91a85d3012e052c0b5800f1c6e12ec03f84ff09fa15045a1cb4f2c5200ba59fc1e9058e08ca59dd5fb007a00e41638233182a113a58ec35f003638dc27f84fd02de1504570cb4f265600ba1fac5d31c6d0aee15d83f51f812b6634c871f0dad2b0e023810f15f52946042835d0bbe3e5a516c58f150d25761ef883f101d24f641e8927901e186630c900e923b02647f293150e0922ce99385bc90db1a6c3c293a510da15cc37987cb22fe5262436c69b0eca1d9c238917f27d21c8436e933d12b11dc63258eea8df30ee41ff8cad20fa42544e2465b91f641f232ac81f10420542322c5b90b7e197432f8057001e00fc3de8dbe8c871eec3da84ca8b031a6c80a86dd038a06f46d1926a8aef182c30a8a2d0c6228ba274c3ff172a339223ac0b70b7503ee07d8ab2825b030432985b3273d03ee07d8ab5025a269c3ed87df0e0e0ca4198833d0676287c4f58a07225e070c0958f8b154a006c603412d81822adc3168b91292220641f886570ca62cec01f412b8d325a22093c12d02560c8207dcab3156a18b4060864101f62b0463240fb824e18b4060860b156e2a6c54780fb0e0e1c5c38a8a0714c2195c32984c1007e0b1c0f492c70f3e20544e68bfd0fbe0ca419e8233003627aa07dca711556030455b862d0fb626a44d389b117223584a48881907e211d407d8a1e88eb20543d38e270f522b744b5868905aa41342448580847f08fc3a640fb85ce2fbc3eb80fb1fc90c7653b8f5d1541049e31680c1156e2acc526833719e9030609390eb0181049e0938ab285cb0cd44f64127824e030432282e523f6049c17280c10c8a36bc18e43ab838a1b6218ec0c10c8a2fd423a803f0296051c6028b8b0bfe172c8bf42e5824e030441d82e5007600f418e842321710c7629087bb018219145a194570bfe575c9fc42e5818220cc41d81272d7a0c720bbc7212005049e55980c10c8a049c172817724f2209a0bbc12702ee03043228bf50df200fa172c12702ee030432296a917ea13a4413413d8eee1de443c4127824e04f4060883b05c904f6060883b149a05dc1d580f9007e03ec09e84c3001e15dc09387f9262232e4b308a1e8aef132409e451d93ee0d444ed412782ee0304322812717ea209c37c84e9807e2d1c2b7939d171617fc2e78fe68953248462b831e82ef0304322817708eb51245fa417782ee2aca1d5c0c10c8a2094ae64177818220cc41d8177063b2ad4172ca4d29e231b20dbc699267905de55580c1107620cc3228f7d0072107cae0813d095e2ad46f9879f149a2a9434781991582301c8b391a5149a05dc53880c10c8a287c1dc82d5166627ac2e793f083331b9c5c68ce4827b030432294a91715049e0608833156903de16e8a368183))) (q (q (ReplayFast.packedGroup 6 0x1c44674881315e944e63888da0924f20cc493510f805a071a7dbc7850d363eda781cb9d1e062482166c283059933466688c64a21321dc40b8815081e18d444050eb8b1e0ae263fc5d318fd439e0e1949aa0c31f84347906089ff5a3439484ff0fd9345e2c78d17230113fe3f3867709fd4356014824f24f942e63c49248a12b17dc23b5089a60a5a72827c84b0fe141362b884bd2281412e2a385b09b37172c26085ba950b366c7b78a8494af28fc50989dd03fe03044188a5714c630968068c25195916de2db814d22ed40d67249177029a16fa0ffca65142628fc2cd866313ba07fc0e78a572067163c3189200a04b378c29c42f185d22eb498a82f09ebb171c1ae8a5101063d7406b80db107e40d2810c4c11a4e08e42b4939ea02f4a0474750098d323b847f6d2730e013f462a38317283616bc3114fc18b4229da62bc5090f461d22558c8430bc259e2359cf43024a1a9c35947439e86049435386dd0d67151c2368ab1005d1a5624d8f430db90bd61a995dc80072f645ce858f0ffe1fec2cf8273021e14dc43a885f004e224c492898b0e86000c03782f518ae1a5449040038006011c3594743973a163c2cf8537123e122423d877f18ae01bc023804512421d0caa64c57973a167c29b8f6d18ae214a7d2c003008a553474f85578aae143a7c2c5b10946189a7becd792cc24694007849b0b013d76528813b264a151c3134f0d8052189a782cbd91f093bae11d837a9d130e9ca724e438b1e390a741c0dd07e22fca722cb912301390e534836b0b3d38ee1ce8397028e426a709c9cb299d36ee804913928d136be47d89cd299d366e5318489153d362689c8e9a9acf533c4e688fb064a48eca344d4d8b9a16f2682d1e3016533866ae8c3900763032212c2d5084932fe8e894af20f5304680391ff07312fd6898849d26491d3e08492a4863731141ff91b713990bc60a685b88427014c051c5c70fe60d8404ec84b1d5d014e2e38d9b106220fc41e82f10fe64dc45cd8329013a084c051861d0c16202c02987d50d461a948a385b100ba514ca2e8b4b099218b433088d3244a2adc3a7951f1ace0c6c4e688ef17ea275c4ed8f0d13b12fd651b8a9b143e1d845fa40538b8e1f5c6088e490cc205342df84c7094e16c4029931a9823171c96c8b4b098e015c253931a97ff245c5c8891b11f639dc6818ce08e9f4894a8f89cd11f6410c18f8409144d1aae2df85b9029a3412051c2f11b36027434c8ddf100e580a04ec5c705e21fcc1948b9b26e2366c41e883f1062028c35584a1093635747f3808f1bbe202c40381c120ca1b6464f800f0faa02743a794671cfd1d3e3a78a53152a27c45128a3d02c232fc5ff8cd88e9f3e44a6789cd11f63622355c2f11b36377c40390248147171c17887f306522e6c9b88d9b107a20fc41880a30b62182c98d861d1bbe01740fc80090016013c029945d16961f5c92a862d0d5655b49128daf14a62a544f88a25147a0584212c3a3182232fa051c2f126e2171c5cd87f31a9a366c4188329107a20fc249849d084a2dcc5a584bd0c5a182c3308427029236ec71a874f156e39dc4f58daf13a2028c6b08669151d36ee6a68b73097a20c45a5883d0c16198401c87cb0292109c24e9255092620fc709805d1b7638d695a8b0d073136ee5a5862d1b75384ea2f88070ec936ee55b8daf946e287c4f59491139a23bc9128daf149936269128ce08aef519c21444258c160bc49b885c717361fcc1948d9b0c3e353424e8d8925b249549238fe7092620fc418802f0aee027402b803f1b76202ca3384248aef3f9c0478831107e003c40588072832356c55b8f911be623ec4e685771c8936ee923808f106220fc004809d00ae00fc40390070fae2adc3558e990f3e37cc47d89cd2a5615de57485769b13023c418883d107e18b40a6809f0cc200f440584291b12359e9128ab72922273447d8ce09a9b171c6b342f19b361cac39787251a9a4cb46ef8831107a20fc2e382f10b7e16e40478099013618b46dd8ab71c8a273447d8df29bd3285c6f48a449be74a2c9084de987fe331a6ddc60b00522bb474486610ada55b46f442f1805a20c4383883f095e45fc7688acd100e0bc46f98dbb156d37cea0c902908e6003a6ddcdc11f2236ec9d74d5b85da356a178c80722fe12bc4188707107e2adc6f48f9105e2003426585711696023c7098dc11be5384e5138a4b1c2629226f9cdf3139a23ec68d86e72a0a331c50d4df3902a35cc2bb42f1801e0bc423987d69bd350d4a0c800e9a9b1c946cd87e70e5e1cac383883d107e20c42e38d4d19f2182c6ef880b100e4a3ca3c87d51be62d2c2df862d1cda12bc8bf87651b822adc7c88de89be735346ef87250b8e1cbc67c8d9b0fce202ca3c87d5037e007c9c8928f0c1627243958707107a20fc4188bad007205340f992d9045612bc8258dc11be5384e89c93f69be72adc7c88de90aee2ba44e68d1b0dce37c653e8631151537a673b8dbb939a346ca8b4d4d8e4a1cbc3958d4d1ab936c6a3c802e9b5f0d047864d5d8b8e35726cdc5c7221e3abc3f893190e561c941ad8d6799f235346aecfd1169535366828d0d8076053461c92d89a0b027c005861d094d33e62d8931b009e002c5a594d10b7d084e8848b811b4a027430586611d2615d410992f299eb2644672cd052bad2b362ef8acc99a7) (ReplayFast.packedGroup 6 0x1a841a98cd506222cfc9f14cd58d42496a5c5c417072d15061a9820904362b8429f9015045a2cecae2835319aa0d4cb198f770625086e015802907ba01fc9a8879c84130d4c1ef82090a821e2c576878d02de01fc9a283192c660b9c175800f100e116422982c70436086481e8f468a830d4c1048b3b07be08b42a0928326a20c4cb198f412b8a0bac8829315167d1e5e98a86fd2c8a4e7a2a0c22d04122cec03f89432b8a01d42a0800f0f2e20d41a98db125924c5423b853f16862e2c06485bea59707a41088d8b007d4b2603a835324b6222c8919423262a1c146e28c14a4b70c1c3eb4797841208b43cb83df0182152c92d812326a2378a92dc02f0c460b24aec479784120f7c1a987970e42378c92d82e70a962b8401782c908b21144062816b284630549b5525b8f2e1c841a983df25960c426d8c7d50d461a9425f8c788f2f08243cb828703864b223cbc3df06a60c6403f854b005e0b2411a80c508b108264038db107be08b41a9925b04121c9c39093990bd221242a587968413201c1ef822d06a6152c97d8319062658cc57087d5262a047c380820908b1496e1ef835305d631e4188807924b54e661ef835327324e7418881b527a14e7617493d0a7330f7c1a9809f029604fc227821b05e20c429c0c5830fbd44f62e085bd098217a280cd4bd156d37160a78dc49e8f1a8401f913f20313a3634c912c8f2f378c27387969b631c946d6c83f179908b6116854b046131be1a987252abe2f321bcc3790fb655f44d446fb86f21f6a118c3531d1a2d3c6d8422d98de08c417582e90faa003c1a986fb1aee378c9cc879715c20a1c0418797059208d4116801f03d212ec87886fd1b5a1f2406085288df70d4c24d85491bc61e5c570828701061bea637c3530e4e1c8463785491da244f47a38de315c2020c2d686aa9e8f3d1c9c0513d8e4e1c842a484a70f2644f44de93810dea020c00f936a98df31bc9ccc53f05d60ba47bbc7d5001e4c5423b4c6f8e421c9c17582e705d20d4c5a78c6f0f26378c3cb800f15c20b24041801f26d61bdc37a8b3f21fe4e647bb8528a73300eca11844f08a221040ba50ff8faa030441a85291d02209a637cb4f0e4e0bac1748353270202140418aed005e007c164936b03d21bdc0078991167e147c01f85ab0c4e05b4a2c844e84634e0418382e9010a2bb4041807d0d420d4c00786fb046200bc1648235003e12ec87887530df91bee2a48493005e007c63742318d42444c016853f21fe11dc87886fb003e08c29c0d3810a964e461a9928328961e729c0c35326e74a0c6ef4d898ff62af24ddc9bb1b114d7e95b841708a9167603581a9065a0b546908b990b390c7634386ad150e163c2cd831d1da52f9e0ed8dd892b72f9c29081190f6e1a84720895b15da5992993c83b22154c4632e865f09824b1c01f530984ee0b2a983caa527d6281a980ca490e2227da979c6311c4e4ba693d9110a5770b7c17088590a1617ba959cb831ced2efe5df8ee6a53f023cb4552978a8e4a4609286268dcb0b74578923b0dca077c4e38998965f3684597919c9d8f068c00090d305f2043c7634f539ea61db2643c35900361cb40e18941225e5a1c64382eb28094a0638a87daa4f7205414f8818a4ef1cac9db52738e5a30a28fcd3d9106e47e48fdc03f0c9e47ea934c4191019499663291538c36250a86dc69b0f0a1b5c62dc54718b534de2e691d89093186c66e41ebac2e20a42ba882a80ab0d5c5d3404f80aa34dc02a90db24ca212437081eb106220fc88d82e707aa49dcb35804f28ce1f5c214803b11a64cdc741c5bd0ba2458202ad11b07aa0b9cb63801d24e649a40f5800924ca20f43eb8c3f1d0603bc02a8051062642a43f387e90d9a188c2a18501269d3a0e1ea915326a921269349265106220fc41e911b05ce0f543eb884924e61a6461f8a4913ce2aa45368a8b14fa3e440b086310cd225844af891f17223a7c741881a90930b9c0f587d724d200249328831107a446c1ea88491a6e49dc02e966b00f249ec9aa86a113ce2aa45368a8b14fa05842c78631261149ee0168622a4ef49a40f5800924ca20f417383d521b2454e01680290c4534de86d81eb24d24994418883f107a0b9c1ea8d370b8e014c21391af08520e7401e805522a549ce0f583d51a6e07146ef5269a4ca20c493b50db83d6002417383d517de01449b290d89e8f021457641eba4ca20c441f911b05ce0f54403927721b607ac6ef861f0496003c93387d711a611cc96c41eb83d6062c13c800f1e8e49a434e87d69e8f003c044802f062643642a387e71e8d4996939926524f3030493bc60b039d49ce1ea880f0a964874173800924d23374017900500a24a52934c02902464362932c3d5101e152c90e82e721b609f46ef802f03d6048c0c590d8a2370b9c1ea835d062601d4188911b044a01fc927818b04f24992933c2e701fe519c2148bf2a4cb0b9c1ae831300ea01fc88d82250baa3a4600782e70fae3a44353809b01fe4d52927c2e707aa493a92fc831156d493e95d913aa493171c26087231b4a48d6749843ea43f46bc188521d85ce0f544078b7d12861e4408c941b037a4d52908c8391b8f47e48fe803f083a371a8ffc7770ff5243e17e82f9021e09cc48751e38a66167a8dbc01309b5467619d81db1de9466661b87ab0ab61bb28adc7d10f9a)) (q (ReplayFast.packedGroup 6 0xbac98a8feca563142495854e585ae22e2779c80f1bb63bca7a0c3f3199d299e7a08a6694f729ec2c78a6aa9a3277c2c789e08d5716e42df86ab029a30342d854c7aca229daa60c9c710f152e6414814f104d115620e8454945b28b453b54b58ba21c8c2608f830aea16da8d0c839234152ce7448adca95f0b9c1ea90a9073a014408a924ea953047c2c454a1ac423a52a4dd6211055522624d86dca7ab152c7a193d49fdb3fb437e545580521e1479e941b28830ba4a2a52e186b2561a29cc539101d49461f392e0927b20fc1ef895d19ba1e34a20484990923d0c49e4f89a4a23e22818c69906b6070c0bb8235050640c2a42c7f30fde17344254f9780fe3e5a818c1c32061520e91a85b8887f17443948d2709822ec42b4843ea8db131c0db546b801a1a7cb3d48098d32070c0bb89431012561aa34c83d127a454c1f38942a2a31cac67e4ea5949a45447524ef39de6203aa2fc69f038d186630c945e8023004427c545f9066454a5add21d0f0a2df45ad81250b01454e8a9880e80f301e400743ab8f220eaa328c64f0ca1516eb358312a8b30d742f28a82a8af20fc5ef4bcd90862f32a2ac2e705d64f4c935544f86ba4b7a278c72b2d0e395436d84f1003d512608d944388a6116415282caa883048c1ab87f51c9d3e2634d878516fa049401782850e863e22a1ec69b0ed659dc18e8958a4a314f42a38fb68ca3194401f4b0ba4a2519c0cb8b0aa873176c9ab54338d361b5c36c967712b250b67ac856f0ecd509634d8faf187e3c2c177849b001d4336a6c8f0a8deb003400496550dea1b62180d0cd05fa434c18082db076e4072a11c6870d1a078a240c85509022c0aa10c2e70739333e16e8ccea09b1d9c2b7876a92b70b9c8268b1b12b54136173803d04aa519c1cb82b31fce413418b83131f5e1f5ca1081c9207a1a9c2e3802d1d3208942925421807a0b9c7d787d70b7e072481e86a72a4e00b42928e98a09b0b9ca3380511cce3a0e7d7800e92b70b9c4ad8311062646bc1cb839d028e413401f495b92b60b9ca1191af04ae0c5c3eb86a7001e514c0288399284200fc0a78e831b89508601d94210851508e1cb839d18f6051c7f3803f284319748fe87e90b79413602881152cd603fc2e386531c61256e1738e5707920d5c8d78313072e2e2c1ce8415007e014408a966b1fce03fc2e385bf12b64132a0cd6c918890c2e898830b209550562648e4925b1502eaeb9298a80b0d8c5d34f2586b6564a6f7c83d185717843f64b1d8c322122542c4e71881290e244859f129626fc6d9835b0ffe2aac1d08c2b16362a923a7cf2315021d3c78a8ab5210e252c4df8b792b421fea3a7c58f12c625844a58bd9123e2a147e987fb0ffe1d3c2f8431d844a1884027831d143d2596ac9801e863b2a3c53882250c422c74418831d1e4a2adc79189650b1e37ba4b2ca4312ca2782792ca71044a188458e8831063a0d94b5085d51caa3c941128ab7150254ac9f5c9cd2403252c843ca6116422a6a6f7ca4d240227aa63dc39d072e051c2144949a2a246020ffcc7b129207fa63dc9e518f6291a4a4ca1f091227ac526806b02c225242d34b1da05e37bc53882250c42013cb6c89eb143e2c7465a895110d223d48e783a1101e1dbc5308aa5210e32a45be8a9aa5c3378c4074def844a18845ca836514e237bc18e804f257a4fac9458b1d103227344a592e0a7d72a1c2c7945aa57b307459c8e95983a20ac95e8e949bdf29c431682250c42013c6f7882710560acc210803f0f7e1eec9f5540390d2421a9f5d02f27c72c749708869143e421e5528aab05aa421a970ca1f196a27aa6f7cab70f3b089477f436b8b42167c035836b2c9e278a18ec22515022a3c1128621009e29c441f8be11cb2152c1e792e108320d8455293e30c622894ac982d5063a37bc3ce53e394e24fac1128621009e20fc5f08e590a960f3c97083f108320d845529403139a4f8c51282d52b260c746f78aa0a7c7163c9f18687143e0b54b665403929650068068a1ea7d727ac112941f0c414f8e40e8a9b16fa3e429f0c6311a814f561cc957b023200ba3c5c3cf1cb220fc406878b25c1472e16a91caa7a345b43fd411d823a05d2855c58f20aa167c7e9806900c642aa9e2c2572c014eb63d6840b102d236e46d87fa9e3f1a4478f539da5f200e4a19539989422eba9c8c49309ed4b2e35184c7259316e432485b695a3129c568800e872b00b41259131072916de2df85b70b712fb636c86d7038a2fb2178c699286e35e417852c3829620ba92dc6990e3e3dda81ec28703913dde72491769d1b1c8474642f185e24e727a3c6a10f6a3d4c8f54217842e3d1a6c4c05d1b12299c53a8a2b14ee29a43fd86312cb93626540858f0b42251c4a58b91137e36243fd8a3b178e2a4a7a3c6a1041208b46bc854b25f64e427a0c63114d1335652c863114c91e765508a890c6229ea10bc2170a831c949b8453f9722524210bc2110412086c80a876f042d0de63e68c5c842f0e8459d8379156508461a9854100ea084400782e925850846263854100ea08b459d820904364054ae286a106a608443db853f0e0a079c007851f167e0c42108c2090d420d4c66a86fd0e0a1c940f48211042e4b2c01f84eb02d6107422c85cf108914fe14381b50f3a003c29f847699ab15041168b3b0412086c80a95c50ea6) (ReplayFast.packedGroup 6 0x313233cc3611095191e0608ab68893016455a43eb8c5a12bc96c436b8faa36747f24121824217fc9e9931a8503022439280c10c02084a0e6c5df06ca423a0ddc5d50136432a044c089025b150408b40fda96a3062044c0fd00b24ea404480c1039e2ad450f8a7113d601ac52681bb146d03f607e81170e4a0d84096836b0502073411a9191003e00fc32b8f82839b0024044805903990dae4218be0850304b41b080fd0012022408b872500b2194c7c18647003e08d40e6d21b039904b61b080fd0012022408b87250182073c02c82c72b2604b455b801f156a00fc97f8b8d0ca617040e8808f287e26fc47d923b146d04b632b8121801600ec4d140fd822e03f4060800d1fca1c9498a8e6327120daa07ec1171fca1c94060800f15c6079c5a086ff0f9200e407e84c10182045c3928ae303ce1bfc3e482a70112073c00f823306c258b207ec5cd013e3012044c1170e4a449c07e8fe5025a03f404482810bfd022608b872501823f8c090802b01120faa140c0c1022e03f4b3583eb001a0a047f2872500b2480c3cb43eba20a2b3c0074281822e173489341218182145c7f140fd822e449c3928cfd0cf203f400482eb0242436402e835b2b2601649d48ab52716252c54d8a71291a169a090c0590182045c3928cfd10960bac09093a906b6073c1d0830f0892564c55b801f156a08cc3fe81d1137e26e447d8903146e379491d80dd1aa9048607e811700b20d6c06081cf26d20c5409083eb12ca31ba07ec35b022e449c3928cfd0182016401681bf01fa0bac9b48b4f0502212c11a85e1003d03f6014802d018202245708679109501663058b11273a4cc41f28059037e0d6c9b4831905d64bea02cc60b16224cc49ce861100b203f43c885bd0b723f9c412479187ca1fac3f28a8480b34cc4305811700b2149e3ea812b85d253b202cc0fd0c16045c9b08059007a13240f6950d0ade1c0a02cc60b022e1f5c7f286a301fa2c4402c93310c0a0304645939d039e4864665937d00a24a543f493ba81fb322c9ce8605018218b455b951f271a274202cd39d0c1e18143088b110c16045c06081cf0e3a1a643c886d720ca04ac00e87d700b239249cf843f08d6324202cc0c100b211ac07e939e80b3149c00780590bfd4cc66458605273a4cc2645d39d0c1e1814588860b022e03040e78c8b2a4a20fc1f1828317c205041ab922514e23d347ab414188b211440a090dca73b4ffc588860b022e500c1f2939d0faa59f47f2539d9622500c1f2860b022e4ffc730939d0fae35e488294330bfa175498a85b90bee2cfaa19c71d0755500e30581170182073c2a093eea7ff030430581cf06ca0d749f753e3956e0c6c50f41438b7a050c069539d8c16045c06081cf0a265a849f7537d956e28dc54789eb0b7a18b475253318c1603040e7962c959f0d6c567513f839e4fba7f1d13f29023f8c2934e63898e398a89fc56f0f92591c01c8fe5227d096e1ce946704b5445e6ef8791222d34e65268a1f140e2aac7b382d51336076ca7c868f11f225dc55b8b1f0dd220c469c52f3907a4992977c74f156a281c8438a9b05aa0cb44a38951173a252c0d48b9111ea25844df82f91ff64bca92fca61108e2a6a8dec7ed1f121cd28b6c64b104d1be616a833f0df123ce39588f283ff18c40ff5107a2da32b215cc2d50571162601d816d0c9a16227b5ca8113d6287c7f98a36976b2e4480c4b179ed62c5c45049f393e6276c8de89d693e727cc1a2834113ed27ce508834b13e52e8665589d8830b2ed454089eb146e1d848068ba1030940968438a809f6b290465a89da9de71eeca564a7fa04a3bca537ca7f14dd35c66b88b1e90db2a043188c308b03082c34d87851f6a1c742c0811710da3e2441887e5107a3bec3c2869b22fe3edc7a887649df716e42df814d1cda19842b6876490db16047da804f16b620c43f2886d187e16e42df82eb220d16067da871d0f0a171c77d8c3f1062497c67c89c9009e160292fc71d0d36126c6ae8057001e065c04f876b0ece00e49ff4fb58f0a082c69b8c9f24be3ed42e387f3187e0c0c586860b28653ed634d87850dae327c9d293e9009e3ed292fc69b0f0a1b5c64f849b08da4e94027943ca417003400585d1097216e42df814d241543068608a1e91e71a7c998420b8e564dc410592bf11e6497c029811725de4e949f1511fa8064032646d11f191a284299bca8113d643ac50f52ef84164afca2b872b26e234dc02996d9106258b295fc72b26e223441ad8964a4bf014c53850c195022e5680689ea96ef18c47024b45a4be5b6253fc9e914fe403450e4a1b93ce32d450d4a7983ce2dda105c20b11e7014c3958d37063922f641892bc86d753bc3e4803b1b1d082e34c94570e564dc469b805304163b849c48b41296a007c9d2903129de370c007933725de58b2105c20b0e561a646be937109821e7c02984c71692070c69b922514e22d1451788bd142e23ac4798b9110d20dac5748a9486d703044188a790b1e0daa5a2c0530e5634dc9b884c10d32131c5a4819d0386082c2648d7d003e4e741948a71244a2d1495f8b951a42287a5cac9d726fa27625a2ca3714e21e7c5ca8b451062197c41583f1270d2e564758b911b762ba4860420b8982014c34c872b098e2d240e19333001e4dc469b820b172a42f441895112c5953be74b9546a9db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a9452680cf15361a1c8c187ab0f5a0af450f82e706ba312c00b8a81067e29c424583a106260c44a278075235e499c476c03918f5122e2c796d50ffe18ec4df844bad8a221219fc2e717ea404a15ec3330895033e06c95a311f22f64a6e8010802f033c08b4011949a036455a96a1140e004450f8d2d239a446c418883d146e2adc54782dd066609ac3168631026a2a02008c2d5156a004441e8a8f10622adc06c8017150218c4b508a07149a0cfc135cab7154a4a2ca9581059a3e2c7a00bc60b022d004655a96a1140e293419f82f30bce036455280a10fe21fb478887071536153c16a81db0d0e06a41b8826b24f211e454080111a72163c5388f27214225dc05c8c21095e31da008c2d503b60af41b8826b08f22ad40d48687067e133439d87af14e2122c00b81051df201b466e88f116c24ad443384af0a8600449a9401790f23cac4398b57002e307a15ec33f214e23b415e491d943e0b5482188f91242266c3438aab1f122a6a3d7c6f30e330f5c6ef46f38c3e3372340c3e71c9d00c601880330f5d119e16a81a908cd112e1dc82d51a9103662ea844701b20304540844b0e3a1c9457f8a9b140e00843408ab50de620e441b8a4d06661c6451b94dd137e252c4779087132e29c47ae8a1e8e331f5c8d282d3143e06a438c46f38d022ad42258725140e1c7454d8707088e03642ea8c552a7e287c555832d0352565c4b988f516c64af451b468188961c94503871d1536175457f8707088e03640608a8114c220c445e8c552a7e1f5c74a8a37244a1fc47f58a1f155659041f88761065229340d48689132e57fc68c8ca111d611e4243847d14e21dd44818acd001e4f7c0bd8eca8897111c06c85d50896150641887ec889717543f69371239a287c16a8ab5088e03640608839149a0cac41b83b9168206747cf805d08961754503802103522a6c4e786d90db62d242a494151f0a047cb5980d316361ed46df942a8897473450f82d5088e03642ea86990a821fcc7f587ed1536281c1948a4d106206a438c8ab4888f1c8c75c80fd032702647f240d9956e1754530819318aa4734893871d15fe008454d81cf14e20364244883f107a29345478d17150239a43eb80591cf235e488293151321073e1ae85d51eba1a046a240d9832647342ea8aff156e03649459127140e29341998ab5234a06ee51b8f0529b9036653885d50326449c01091cd0e3a0bcc5308ab7085a40e454780d9037610243a781cf146d03662ea9127239a1c7493f835d18aa16fc06b80d909921bdc26386f300ea441422341bb94c229c40c99039151e175489391cd0e3a2a6c2448ab5004231541ae8ab70376169c02e80db0896486c72741bb8136251c4a58b91137e206440b87fb0c5a3c8c3cf876f1ce616e4720942f0dee24720c9ca1f150a1504503832d0baa0d8c5418c8100422e9c55b93dd03260fc45718af71646066e2ea83630fe62bfc5418ba70376066c9da9463262a392ca1390952786031c8448792964717543f98aff15062a6c0d4832d156a0b5459182fd00ba428406d8547023e189a591c8f111de2c8c4df95970ff62aac3b79463098e3bea5a0cc2d05f12b8e55a8ab71956281c196802106c610b416a8a6114e2073c54092ef151e210c0b98fd708a601741d096ce83271754542836315062a6c5d38ab5143e0b545308ab71dca25ac604886307820bfc0c981cd0fe6281c0108c8115fe06a4acb82fd15560174a3190a101b6035c4de813f2609064e5ec8ffb173a29c40e784891502163c3fd85a512421dec0c94a85949a2b8c2ea8ab70a821fcc9ee93b515fe544498a8a8495ff3f94378925695c7287c526832b05aa2adc2ea8365140e2b8c3ea86a10d321a947f28a9b013206a42de85bf0e3213243788ab523b201649ee8661007205240a7909295c729341b285d5156e4f74a3184c7150b16e42df862d011e4f8a4e7c00d098e402238ccd471959111e225844502d6113481d803f235e0ad213fc4890e32329a0ffca9b143e29c42c7835b2b2629848438ca912962a944df825910625022096ca71156e198c179812d13d609fc03587070e4a1cbc3958aa5022e298454d868715021224806858f03fe21a457f94e50ede28dc72c8ae3156904b6b508a71025a2a042c785d5088e2a6c84389470a822a943438d0e84ff09fc1798a71156e27ac03589cf217a2ad45428a6115c62a040e78a3705fe0b5c0784ae38c6240344a38b9d12962e444b089bf0cd21ffc0ab83bf25d12a1613f9592939f29c44f582f3156e198c526962d2022089455a8a810416564c0ff427f956e198c179836506c227ac526821314e258b411290331501021e0608ab7022e1fcc02c80c10fe218044258e55150a045ca9985b113922aac7c8811725321c1c02c8aa515c62e344bd828504fe273ca8a88170c5a0fc409a95c129962d040434b8d9f2254cc383811700b22b8c4bd89cf2a2a205c31683f1026a57041e58ff5010e003c34e86dd0506532c5a0c0b516952b8e060811719da12bc618862d25b12a1608b87f32532016406087f11346212c72a8707038a222c85a49a38c02045a4b2c0890e691f2604190228f2f176c827444995163d8c54a4089850202243cb8707018201649d484490ff626fc4dc8d1b17222adc5558aa51c0a0fac67647978112180402c80c1014602223c8d28b2a16) (q (ReplayFast.packedGroup 6 0x293455b80d9002e045c5408a71156a163c5528cad137e23ec9674017802203645528221143e025c00b8a4d02762a04306826b018e560c54d89650d0e34a4576896d20fa2ad2135c5df01b22a941108a1f002e293409d8a810c020304945826b156a212c19f87f703b60d94503426b9f5204ee09d8221143e005c526832b012e0b5400880d9154a4dc47578a0704d6076c42b8ab48277005c526809708f2088450f85df01b21c1c2da8ab7059e0d94395902d16aa2a6c4188ab507721f1409d8aaa859f16d455b87070bd6005c04b8221143e177c00880d90e6a128c24d86cf0da61b1c1678a8f05de2aac245800f0fae19140cb86430ecd0b3e41b82ce85df281c52688f1156a20c417748f1954a076c195885787721ffc385c9bf0df3357447d865b811e467a177caa50d1e281c0ed8a4d06560b5453082ef222e203c47c88fd11f628dc1d0890512f6246ca528f392c2a4f7c1bd938310e212c42ae80e5047a2b7a167c0972632005c2ef801101b249c41678c390c9f192c2dc42cf8c9e07ac167882a8c4b1a3c4cd92588b6b005c04b82210bbe004406c8a4d07fe204450f832b05aa3574772808f17b24f8c6568631156a0af630a8a8e802f025c11080d90bbe00441b191b1156e1fcc57b8707151e005c395849b2b064f74436848b1d05025e04b8ab5283e177c04b8ab50c162a041108a1f0b6a281c19682d501b20af43f8826b907a20c45478ab70c6209aa15ec097156a16d41108a1f0bbe004406c82ef11f2302415e42ef949a281c55281db2b4643dc9458831222e4b6a15ec097156a088450f85b5140e0cb416a85df139216c402e82fb05fa1d840ce81a9146e2a6c88b89430fce1b7a04bc625012e088450f90910ac2293204bc5b5057a088450f87f90022036455294d3159a177c17787e70cb6428402e8081012e424457b8a4c812f2adc9ee8a8f012e021c4364097a2ce40547d78c63012d196e17787e70442287c00885b500422d548d88cd3044f089c52642ef8442287c17791b1149a4244312c05d21410bbe2da8a070442287c55b86f905de293215ec221143e281c54d8017057a29322dac5df1e6e16c402e85b500a62ad22dac221143e005c175d091149908862ef80830b62004428282eb01060d742ef8a6101b22a9423c85b505d21fc45cd800f0a8e088418c83a110161acc55a8aab2cde395454d4221837e0884528802e8b6b020c1ae91c720262b3c0df800f092e4472175c5df0012002c1758acd2baa070c2a38ad08a0b00840e7c1cf1a5904ee55a8017149a177c09d93250b62287c113c05d212104ee06c80110916325c54d8d5d013606243cf8ef3149a177c06c8aa5156e212c8c1902d140d005e54d85df002203641b191b1156e507c55a82ef0e6a005c014808102de036c3069271024a089c5408a8f299618c41f8881913962f646d98aab0916428464b813a85df0d8c62541899f76062200bc01101b21cd41b185df002e020c8258ae0802f46c455b801101b22bdc54782ef002e004406c848b192e1f5a245c0991aba2b32177cab512ca4ea47c893e11501005e06c85df23622bdc3ea8017012d04ee7dd813b031326f48768764827739b47a885b8812f189c29e854b0eca3c1c77d401781b200448d88ab5156e2a9454d868714c21c2c04b8a3705fe005c204879f231d025e3ea8faf05de003ca05879f0a464a64814876f1a821fec31689bf2a1a346c67240178faa269409a40118022005c54080d9022e0d8c4c38a9b0276287c55285e7012e0624100c2d50d0e0cb43868f28812f005c54080d9022e04ec50f82d500220d8c06c80171502045c4c38a9b01822adc2668aa50142025c0c4d593140d025e4e5897711f223340ed832d0e1a025ca58919920ea215a00bc0110ac200441b180171cb62a6a00bc011107e2ad400b83630bce028406c8aa51b562adc16a842d0d0e5a84503832d0e1a06a45a083bf078206245ec8c09124229548388ec72981062638681db119a23e44bb89cb040241d4a5891992ab1025e0ed832d0e1a2f9200bc01106c6179c6d58ab7143e025c06c8aa512ce40dc54d8a8f0d0e18c42458a3705ce0f2493f85eb002e46bcb3e818889173ad42c790bf14e106261e49421171603fa067c18903dd005e7f78315146e020c7668eb480235a8450380d9154a141454d870d002229342da83fb07fa0fc400b80c11502033c0ed82bd143e0d74173848b14e2163c31287ff07425b2c18846258d0e0fc40608a81102226fc4dc8d1b116224248c48c210f3e15744178861110a18b44ca92bb0f61141652685b507f60ff4008801701822a045038333019e0dc406c8aa50d5a59cc50f83b905aa3e7c6568b4100ba26fc4dc81a5033e3e4c477890914e2163c77c806511621a44ae58859115a2214282906e8b6b004450380d9154a076c52685b5067e287a2dac011002e03040678a07149a179c06c8aa506ba59cc17385b50fe62a6c54787070c4a44c48998313289e196a312c2e7018200ac295862507420c4c188865b80ea46bc95c46258d0e076c19987ff137e27144b68d1b10d6254c6748c21086a10cc2ae815f1f55122e2f3835d0fe61c1c17396730ff2404c04183a12262268418a854b0a7a067489a8624802f281c06c8aa503b62934008928b002e1ca419f91cd143d0cfe32d90f6802f004455b8a0701b2) (ReplayFast.packedGroup 6 0x3c2c235879f0eaa11e42e08ab50736023c1d08805137e252c4518d1b0b3e430c3e68ce885a3001c3c3869b007a1ef46df92231e165904236909c83df07ac2ea92110f120b4434d87d70f0a47f43fb82ed03de372420f87bd04aa0ad2278c4f10c871ca4a1c44f1800e40543c3869b0fae171c4e48d5d0936015c0078645032e4954321876c83d713c48fc8837202a07ac42b85e51e22192ca54485781b247e441b85cd2101036606c8771257e00443c28c3f05ce036490887f690370fcc97e47f78daa1f166e789db067227da36acab50cf32a3c51b89eb149a529497e44f1906e13c4210841f23f513c641b882b10521ef4328411b94ea28ac4ef8a4125fa29a2076cd791cce003a06cc69b234a40543c380d9010a03b41ab8b4f06321b542e389c881db036480a87850c2e212c2e38eaf0d9e272206cc7850ede1a6c08d80ed0e560362076c4f11096454407687ee89e319e41ad81c309e2179472a411b8f0a2ad43c38b4f06ae1f1416980070f1240543b787f70e561b4418c805d0236510c421881a8fef2d3c1ab87ef0fe6210c3fd89bf13722e4455b9491257e175472d87f725ca017418c819d123a259442b8953251218c453e496593fe18c44fe495383b6215a48ec9e30c62278242bc8fb119e0ce410180a506451f163c280070f0e1dbc34d96b101da3ff43f787c5169e210c6c4831290371fec4df894b0fee28b47e047f78ff626e45c889bf12965244533905515011f16b588679a90a03b61ab80d9956a1fec70389be80b7116406c8452800f1e240609639000e03b494c805a800f03b43e280070ede1a6c6bc9661001e2b6c3fb867915651fde24a8c7c8cf344843ed40ed8dca001c3c4869b01da148cabb84c72a964f0c59b40ed8d361f5cb309102800f1e2494c87850dca1dbc40d8857000e2ae451c8a2114e6254c4f640078d361dbc3c280c10dca58e442b80070e3a03b49f38679147a29dc4f88a0d144a0d1403591d08cf33d24a2287f7141e1fec03589bf129623bc2d38f5b239503b63b787850dca001c42b869b0f121c7448e901528a200fc076867926661f5c32b82d32aee17fc5a4800f0ea6047c0ce805724a605440e883f112ca29d451189ef2d6e0cbc5e449658ff626fc47d831f13d60cbc50f46798f0a0304b1c80070ba2423c33c8b7e92a701ac9e3491d8a421edc7a98c4290af206c0088ab28b6b444c2da481b943e03043c280070dca206c9f38a3b157a39f419887df134e2e4457888171d361e7c0e89320800f1e143729067018258e43728ab7156628dc50f805b000e1cac10947f79742275a372c6e50fee0892372cab30dca287c3e2881b8ede474a3fbc78925311f163c28ab48e9f2c3461f46e5a02a03cc3c486e50eb617fc80a80f30f0e44c4173946711a655aa372c69b2496573a2dac03f0f6e311a2b0c2d305aa287c1ef831118f203dc02e8ab30fa212c453888b527ca0cec19e8b9d140e27ac4d48df716761bea258c1231bbe182c03e8279249d122e1ef880f0246587c4a1828715da152c3cd91ef0c450d962a5845308a2047c141802e85df1c5c56b42cfa61e4ce2135c3df0412203a110c54b101d04162078e291035036615292f48133020c1aa937325a501d634c87210412400a00bc22d02ed00462ea8221156e01d406c8017022e2a04538801114c22a9404c883f107a29349458a8f2302345c4e68489020a23ec54d8a1f257e446cad1409984422adc03a801714e2036408b8a810b1e2a9404c87f706520d941ae8363140e29340ed891c81331c1c03a801714e2036408b8a810b1e004455287f1205a315404c422180ea005c53880d9022e2a042c78011154a20c43f687f1205a3154383809986c646f469c407580ea473450f8c4b26e20d8c16a8220812f0b544234075802e29c40088a6101b22a9408b8a81156a163c03a872b1536211c16982d51486287a03ac09701323fac526801714e2004453080d9154a045c5408ab5140e008439a813b143e0d7411082dd146e425c01580752045088606c8aa50022298400b8a71022e2a0455a8a4d140e04ec50f835d0666076c010858f044241544a38af11332568c34291a48443036400b8117150229c4050805d00064a7c06b413b8666163c1dc82d5195a441c5a089bf00da01944a588b11fa61a447bc4099906e192c2dc91f11775025e04b8ab70e0e036400b8117150229c455a858f154a028404c8a3705ba102409d9039151e18c440c89cd1396252c110413b956e4f74a1f872b137e3ee454d40998132287c16a8363156e036400b8117150229c455a858f00222a94050813b151e04b492f8a07004221b434d81db065a54449c2808f233e23e45ce82218006168209dc8430ac1041616a8ab7150204b43188a0710320cb4082409986e20d8c2168ab701b2005c08b8a7100222984179903905ce0f2454783130e9e01d603a91672349025e55b870701b2005c08b8a8114e22ad42c7801114c2293404b8a1f06ba4a2c09d80992a565b5491589cb074228dc48f82e71d3e0c4ca2780dd00ea50849e2824f1d21026606c801114c2005c53881171502163c55a8707149a4a2c09d8aa5156e025c50f862d0c7218ec2de808f0132325c8d28a3721e608843d6888484432fac87986e5137104ee55b8aa515563e449d193f71d66463cab789cb09620ef487e813c812f))) (q (q (ReplayFast.packedGroup 6 0x71430f89430b5e1b746428b548af718bc2bd86669a8300b43c791e49a733ae42e9809b24b616e2694c8271052107c74b4c83950250040b842cd803e48fc02b8c8d19062adc0478c3f059a287a641c71d0d322a0c97f82a306ce07a462cc1c1045d0b3694593c12745040e00885cd02060b3433a86130c2e2d2c96c8db9190616c2166c01118b2184c1664ce1a3264754a2e4c599d5e31642e68f1298b33abc08180111a5211ac7688ce100561bc462c4d298b9a3abc081801119f2272437884c718b347542b187d6820700442e681031d5e1fc41ad86130e6a0b34627c6f11a510b362e692310b7e19340ddcc0d2ca6129c2d84103820619d49184103907a173481b80110ee20b343f98b9b0652040c30981bb189e44c44ad4c4f8ee2173441e903727522ad455b8a57989e3162081c2cd0b9a4b2c3f98329107a185c81b80110ee2180433a861324e22d2c25381450b62003c7188427020606ee6dd8ab703762ad2166c5cd00223bb433a85b10c02184c92a85cd1696023c938883d0ee21f9c81b801f1c6200ec01c8a571a521cd44f584cb251e06fc0068a3703e608ac15b8d390f960b3448a87689a734ea469c8abd14a60cd480b4d399f22293419a8daf1dcd34a6263933c95cf0b541ff8ed915cd349e35094629a3309f41cd48f591f62c7a218c3a311ea240443582fb19d6367c2184d138fa623d47b84d0f81fe2c3260ad617084630543e087049a0b1a1c244894f929e5392660cb5b1f110cb6196833913ad238e1d88fc489031a3c21cc1db1e810a4e4df89cd1c4e21da11fc3b90d1205849668ae7137e27044e2896d11de40044c1886b0d7e3f740d18e4d234610e447088e305262354429848108be330411f4ce39d2e491c671803e828750ac0a147c986b21f2267fc4031c4933f625c939099cb151c8a34cd38dd60a743734ccba2aa1ffa653c5c7290d32863bc8e05218a3fdc6764c9785aa2fa48e74c7d81f22baa637cc150e05318e457906e98af252c45882df2155315639f85ee8d2f0b7c34b4c4d800626a20c9c5bf0b72026c0c98f7698970b7419d82ee828b312c0a28008989753240a280fe88ab170c26485b882db05b422a486f986e1eac84f401589121c543e6915d196606a40d581a311b221bc43a85350b4e137c0358014988f42dc0b34c398e420062616c33105aa41d2615c33118530f048f34c1f8c76100c40c4bf5907a43425f2c5d11e9a13044219483003a0d848474bd58bae2f52282c5130a092f26735800e9777176c7624ba18e3a4e925cbc72301f92e3642190d096c31304a3b4b57894215142c58c290dbe00b4a2f4b558d3a003a59bcd5d0b611bce5cb86f28bcf179ca024b35acee5aba597c5df0fe529ce0d18a731ff12c8e2e88bfb003a3d3469387230982520c33b92308067163c2f885ef1f4a039c019850e962f07046ee4aff8e2a4a0459a8e7495c7193404d8d9a95bf0d7c9a04ad780d222d2568d077102d2b3ead294d516092b3631b90b70cd12a1631b916280072e74001905494fb0b6c03282fc94e71f343e88a54919323240f144819eca1b0435f81a30901299e35186a528a5295e378916094a340545f64a438b8a497251cc5490f3108b6116900294370b7442c8855110a10147754a0f906220a24fecd050b4127ce2c78013137e270c4a588a3119e358482a859f269a0174031847b062a3c748b549e18cc60c724d2c8112da926460348b168c8b03043224973a48228ca4b3c2f320f11096195842492cb052473d4953a20a559a479c00d11e524763888b2e90af1a3c62b439581ea357a081c2ed072901f63da8d12801f01f400740ef81de003a07ac0f5001d01ce039800e80ef01dc007405780ae003a028c051001d0106020800e8017002c08140ff801603fa004c00901fd027e004809e906f2a3c5b78a4c8fef12f42e985ba8eb73c5c3ee46cf8b1e12146bd44f18f0a2ad4075876f000e0364165872b26e21fec4df894b218229c2165c0eb0e56036400390150f0e1a6c16593710b8e33e424d8d5d09e2185c10944f18fae40ac32242cb8e5650e20b8c01113d505a602e90548227210c61540eb8226001c06c901501d6185c5528011143e281c4f58a7115020cb403582d51ae24152075c785156a03ac089800701b21dbc55b8a070ff6287c4df89b911f62e4440c82d5065a2c7c6f841138f0a001c3fb862109e22f5c00883f109e203ac06c80070f1240543c3869b0d9e4fbc95b811302e24b8ca654113a56e0b2ca65811302d20e64a948b0d04aa1d6c01f84c3167d201650d8a6c85970b2c82c82a1007a00e41cb876d0cc22eb490947f78c8603ac3c280d9202a1dbc30b87f727b62ad43fd89b91722524440990188fef03643c2876f0d362ad450f8a07154a00440ed832d0ff654442e389bf0df24c6a278c78501d603649458ab5149a2a9450f8a0703b60cfa0f5d581157904ee55a8011143e27ac526901114e103ae06c80eb0fee03ac3c2800703d613c406c876f24221ca40089081156a2a944f98a71100a295c50f8a07149a04ec5404805942e278c522806b19fd1fde3f987ed10720b46008836683df3a5c2dc40eb8f0a07ac27880d90d36174497285d50fae48445528a7103de1f9416887f7161a03ac5d693168fef27cc36a40eb8d361f5c1688e9724221e1480a876f05da2c34594842101d6) (ReplayFast.packedGroup 6 0x29840a0801102e22aac5038a8f0f8a004c0b0868f1ba60b74b0a81db11f223f447f84af120a219c4528203016202cc0ce808f0126024402e84b3047a067c1bd8a1f0b7e0e84a74414182822a920aecab700be1e7c5078db51d2e106c526801102822a6c6e08ab700be1e7c5078db51d2e106c4188d29146e1974a5c877100b21c1c0ae872f0ba200743f8836703424b4c2a28f431bbe0a1c5528a072b46076c47e897b184212bc27c8b731cca3f4404f805683431f145388aa5140e2a042c7843882bb017c3cf8ab7141e36d474b82a5055e106c4188d2902820164383801f0e6a014c0ae835b045606745388a61153637045ac897110d240920a0c72314c2017c3cf8ab71b6a3a5c88688311a5228dc52682dd00be1e7c55b8a0f1b6a3a5c88688311a5252e40a08c4f182a1a8c3ea8e870e3a016492881010e4a34b43e28a370e460fc431687711502068402e89a1252a2a743f590d9011e1aac1d081711556281c5478a71002605842c780b111463bda0d0c05f0f3e2adc5078db51d2e44344188d29297205046278c150d461f5438e8e870e4a34b43e28771034e4eec00781a0834f017c3cf8ab71b6a3a5c88688310282313c38e87251a5a1f1439187710fd61aac0d0c171140e2a3c538801302c2163c4fe414180be1e7c55b8db51d2e44344188d290e461c9438e922502810576418877100b229fa0a0c0111eae0d9c20340d380ee034a088cddf1e860a0c0a0405f80be191c0ff871d00be2a6c5558ab50d121e4c06393a90e4a19ac38387a90f4e05c45308a07002604448ac8e7519b6069c2448a710c02171c54785b12386017445089cb0672389c059888102ba21d2088c1ff0e3a2ad49d4914880bf2aac55a81ff0e4a281c0ff871d095619ac530805f022207fc38e93a902e21c7438380130f3e468451b87710dc22a6c5408a8f04fe29c416681a104760a7c6538a1f2b2e56144818968859b15f431785090aba13744968bd9123e220c2cc8802834309fc538879f234228dc40887b3132600dc0d089691372456466d8803034e0ecc43e41a18f3e468451b80e30ee22a3c3198903121217cc3a383810e15044602f81ff0e3a4ea4392866b0e0e2a6c3448ab70f521e9c0b88a61140e2a0408891492b2e39d450f8489206e175c538411195364ea454787fb0c62357c6d789c312da069c6b08cdb150a5a9458240df8bae40da02fcab5149a07fc38e82cd0ee22a6c383866b0e4a2aac34493a902e229845038a81156e1ea43d387fb137e26e44e1896d1722456473a8cdb183e2c4c0d081a708fa221443a8859077a056c06f805f02210b3655581ff0e3a4ea4392866b058305c455a8a61140e2a6c5408a4d151e0d2c0b080130d1209fc3fd8a71137e270c4518d610162340c33441ff82e219ac5308f91156e1dc45478ab501822a045558aa50d1e1e8c00887070f3e0b045268161066a07fc0fa80130e6a0c541b88d290fce1f941668a710d8e163c4c887770ef21cfc4fe8c5710be255c63146c794e21fec2c789bf2442453416989f2859b3fd4166823f23490c5652692f702e108fe5aa86c70b6107fe0b88a4d066a1dc4547816101822a0455580110e0e281c39593a9153608fc3fd86d5143e07fc4df89c316520b9c1ad85c712da35848ac8669033a18b4718831485832a943358a611f222adc0608a8115561a3c383879f234220e451b82dd0582281c395836127522a6c5a68407979e29c2160c79f1f222adc8d08a3705ba10b455280c115022aac34787a30f4a29840b88ab50026076c19c82c10eee1de43a086f90b8e29c42c78ccf1332101c465955904091be63cf8f91156e468451b80c115022a9455587a30022521c50f8f6b14e233e437c89072b0a0e0420280e116051c2e2e39487143d0b06530879f1f222adc8d08a3715562a9434781710672076c009842d156a030454087a30f4a0044160858f14e2171ca438a1f05fe33e4385880285830b7466788b11332101c4df88cb1102200c10288e107620b02335c7070f3e1c8c394872f1f22370455a93a9153600445558ab7140e2a9400e87a50f4603043b88a8103b619ac8d08a37228a287c2e894868cd72a3c0b884cd149a1fec0b089bf138625b468d8d610d7e308423c84af08ba12d42e884f9125615e443086330cd536be9d48aab156a45248ac4bb5976a269a6cfc9af134e25ec5c894bd1cdd334641e8cd09b3b173491885bf0c9a594a4e7c71d139d36263cf8f91098e3b826bcc3af239d35c638e8ed69abf258c4df89cd0ffe1fec1398a850c624ba26aac6a10fae44140958523098e39e459f4d498e2241825abc4cd0df52c4e60f88f1910241dc79f467183f23042166c5c70ff20b342e385bd11e212842518d5d269e2dfc38e86710c4e212c01496b31d2e207c36c853b038d23c62e385bd139223c43f986710c4e00b42a5854316261b7c9a7821d038d23c62e3871d0e5233e2166c2cd0b6227248c99452859b0b34526872b143e1c7425088f1140d0b3624d8c8d0946532402b87f9059a189c014812504b61b52166c49b09421dc49388671059a4b6234ac565038a3f6c2d88313093644122b2c3150d2a0c6227ec4a10e52176c28084fd0aca2d5a6a3cb0d286d1a563ea8695220932166ef83e519092d5634f8b54990b187c6ef8943038a321418b8d458faa52248824c859bbe)) (q (ReplayFast.packedGroup 6 0x1a6c64f878512b21b5ca16876a88cf1ca45e544238e5237ba203c345227d0e0611293dc868b1ca41a2923700b10d160278729067e0d1434c8dad156e04b451b94cf2d022a921a2d33d28d21ca4b39801d0ba212e4a41433f8d36327c3c296770dae3d6424f8495007a437c1574315a4ea4412185c54309f10c26041869485ff1e1c80a8b4f00f301e461d41bb8b8e4b642df814d03750b861008976859b051c004425785ce03b412b8b0927890b064218f48855f1d9c3b5856f0a49064638081911fd90a8e1cb8e3b18f60abc37f429390862f7a011cb7b0526008c425429586b63952149cb7b130e212c1ab8361003a13f2065c72909422f4406590a084ff11e42bc850084eb1a6480141ff801e0c4a0f1c94b09e9069e2e38ce50b6105062a088311b6a283ca5c8c1d0b6631ba02fc05f155604b455b81a70f3e050455a8a1f0ee22a3c0b8832f03c629341dc8161195a332c4e183f11ac2415a0f1c0c1150205c48d08839146e3abc7f98a70834f017c0968ab703421e7c5558141156a03045408771151e05c40d38a3703c60fc4417862d04ea25845ec891f1b662a6c0ff8a710ff6163c62a41ff85ce2f442e387d7061607fa13ac1710ee22a3c0d0823b9a4629320f1c171025a2adc0608a810ee22a3c3cf805f1556050455a81a1149a069c51b82e7066a05840f187d105c208ec3bb877927521cfc66583a1077a5b1c43a8a0703da2a943d187a503b622040498633064a17bc45d88fe847705843fd89c510d610d421b83bb077a0a5411d862f0a12236a11dc7fb138635844dc890902c208ec3198668847721ec95888af01ce17d20f1c171025a2adc0608a810ee22a3c3cf805f1556050455a81a1149a069c51b82e7066a05840f18435074208ec2c787d714e22f440ff835b224a4ea41608a070ff649244df88f5154908ee02f812d156e068452681710ee22a3c0b0879f1556050455a833503c610dc14a8435077a0eec0608a81047618bc3198881006e21d44c987770f661a3c910423b82e2017c0968ab70342293419a879f1556050455a8771151e05840f184350742069c51b866912c22f6411d93a90ff508ee17380c1150207b455291a503fe29c42c7899a83ff171c5aa85b10d9a0c5a0f6c2e7286d078e0b88aab025a2adc3b88a8f0f3e017c0a08ab50342069c51b82e7149a0cd448d891911f62f646d98a9b0ffe0e84b638a07163e50dc55241a7949a0b74a5283a9234e24645ec890527e620020d0c357276d061652683350da905060608a81106236d450794b90fda1fbc19481411b5a013c1ad8a4d146e108c50382af1d5e16cc53887030b1e05762408aa48283287c5078db5106203040088d291d2e3abc20d8a71030a2932096c11d156a0164540881102e2017c69b8a8f0c6206840a0812d143e36b40278ea5146d05060d08f9100be1e7c0a08c331831050608e8ab500be3e4469b8a8f00b22a040d08a710b1e18c43cf8e63028228dc0278b0d143e50dc0ae414182e2281c19c801105ba3a946d6933702823d5a0d0c11d156a0164540881100be3e4469b8a8f0c622aac3d387a902e200447578bd1042620fc194801d06ce2934a8f9249009e27344e889d314c228dc47d8d6110d63c5416e89b520da52ca09eceef19e1047609e8a7102e2047450f806b15560b540d082251502163c9e890550e7a09d20d0c171065e0b5403587f9146e0bfc9e68d79081223bc46f411d827a29c43fc8811155600447c8805f0f3e068434c8d7d03a20474526928b034e08941738a812d62163ca428d6f061246cc7a782af18c20e6c8c088191fce2a3c3168d4c834f05c419a8811251628dc4ce82dd13760ea447d88de823b1e7c7c8805f03421a646be81d102e200445e68357225e3624882912d140e07b419c803905460abc08e844f07420f243ff8a37137e0b7420488fb063d06865558a9b0d1204f453880111f222c8c5308489034202241ad908f150217342c78a8f1da6278407b41a1953604f453880111f222c8c530848915561a243fc93a91902452a0c1d597140d04f6408805f1f2204f45268bd5151e1fe455587a70f5205c40088bd10b8e028c1948357140e2f9450f829305aa298447788fb1c4641b443b888113862f646b08ee510263c5443a83bf1e0104f63fc80111f22204402f879f085a04f450f85c70fda212c7318b23220a50dc081413d8b8e05c41a083b9085a2aac3d488111f221b840d081f52516424483e833f00ce23bc0c181e315ce231c09e41a1885a017c3f982f305a1067e35186a5001d05060ce8d6e80bf05047c881a1033e017c0d38a4d00b22a04391871d15361c943838aab140e1a240818a8f0c62171c02a8a1f08ce57243b789cd1cb252420d3c1a1033e05047c887230e3a040c0a08171085a017c02c8a81151e18c40b08c172a3d0686555814100be0164540858f14e21f443e68f910e46298438e8a9b0e4a1c1c3d487a702e2281c00985c70342287c0d483451e4e233447c820320da074c61341a18282017c02c8a811f221c8c38e858f14e2040c547863102e2171c0278a3700aa3a920cfc1a100be067c50f804f01ed0686555814114e23e4438e8a9b0e461a247a28a60833f05047c887250e3a1c8c538815d8022297a0a0c05f0f3e2adc50783f11b6a20c43b887071a523a5c51b828d083629340ae820b0e52) (ReplayFast.packedGroup 6 0x44bc90140cf8ba6309c59d83550fb20f7c63180c1058a05ac07d80c5016a3ae400c8b112c161fdc2dd8311007e12bc24590bb019e111422691af254e37f415a4b118ba648d425c8e61097d03ee1ef87f9063231e485d8e61220a582c8d7903d15fa03ea162c5d306aa1f645888c792c1618441624b118fb201fc16283df06aa174cb058311162206e46fa84be858b0f7c3fc835501f6552c5768ca1162217dc16293fb089d318e59d90bf18e60f7c2e98c2706aa34e40b78d4d05d2441463184b9128616fc81e80b50631353669c83df0ba62cec1aa87d918f20c4406280b51a9a00f425e87f723663a4c2b3857509f21b4c3998db10e09353669c835518f202d41ef831102d605bc59d90bf18e6174c6138661007e16ec29c84af098212e4222844d019e12fc0de818b254e44ec15ac2b50fba1e7c6cf4d399a720d5459d88071a3934e659d90bf18e60f7c61383550fb2318c63c831100fe188c01685430a8e14f469c8d4d031e357c547418f831e12fc34e81c89abf309c59d87d9136e2afc3ee89af12f6357c25784b9097e06f44368e6e9abf174c27b8733037a11dc25f4d4d87be174c59d83551b622ab42609187235e1c143b5905927da113a69cc5d3007a12f48d984f709f202dc3fb85751a720724399818f0e0934e60de963b1d0212fa631c5d30faa0b4c17382e9220a582c63184b90fba16fc4d3808f01362bc4191866103a23a149c790b49a3b0f7ca218c57188131ce1ef835518e534260eb81e11405340e25f831299eb0a8498444ed879213b2672cf171549336e76d8a3698b7210462d4cb186f60e0c0848130994310546fe82a1089d316e1ef8b3b06aa05cc62d4c73906a14e4407816f18ad309e19d8c2689230d541888313038a06f425f93450d3a124425c8c6f8a7a11da451d1050bba228a633cc4d0fb5318e88287d50e0e0c546fc92a698b7203c62bc4590506510a451c08311453156314944298a70c449f88e610391309e59d8a06983b299c9dd4c15981a2eb418b4c0198ce2f025f2c7270982174c0c94bd786ba2a0c38e8c5328b21a644a090311aee09d40e1880905ce03349f48549250626944258f470f312e1e223836696c31c8c91e8be4825f0f24173812f29ae3a5a595c5c51e592c967bd81c11bbd2c4e3fd87ff0bde17c41398531021243ea584c69f0d3a0bfa556c71f0d32130460c84f70ad216da53fc2df2d85283e2e7924293e7287c1968f6a93c31ffc51d49bb88420e647018e6701e926de38386d7158126d692a89b6934b1b6c2358b4882831c94a28814093430fc499f41418d421ed437e87710182050474b92ff267e109c31049799d2e4ca24b8ca1f286229824b4c4c11a7124f62e284a1139124b63168eda923720cc62d8ad892331cb40e183110faa31cc882490796aa1b6a47fd3d5101d23d68e388df837e49c2466c6312a29232e2638d9c918f1f6c2c78cb08757327c85d83ab0f0a1b5cb3b833f1bbe4fa2451c4930b6122867c3834719f5218e856866890530d4c4454803907a1fba400c6d70db2128c0e0926e8fd7212c12c47e58b962d823d2cb871a111d1e34589208e1b53242e0463f8c9620ec31f870c8e7b20ec3da870a8e1b20ec8fe93d9007d1c2e41492c1104d1c0e47e897b27062aaa37cc3611ca90cb6179832d1f29118e38e8bd6884b0174212446188c2118a363c8411d8518a601680290c51169683785a48cd7346c67a4647a532556c8038fe71695166624991930b6115e6733800e8a8b0ea48f3451388f2476a284c0f9164913fe2e984f90a02130400c44f59b4a2e040a6809e8617171499285b113920074007802f09720c2a270c6d722ae1e62255c6331559120634682e3133110fe5be90db1e7a1d0c3968c90880f217c43c88af10b2117c8374381821a043c05942ff80ee16c20adc00d0d520aba096c777194103ae0758513164503ae075807902b62adc5268011156a48ac51b82ff025a256c1d089a485ff2adc5528a0723062a6a0adc07914e22adc0758a4d022e281c54d817115022ad4552870d2b761a1c1a5863b0c7256f417f888110ea4a2c0ad42ffa9621eb4200897882b7056c1de8cca81d740e41ab8079156e03ac3838723022e0bfc5388a8f1dfe2ad45038a9b02e22a0455295bf0b1e1a1cade8b2b12c225dc4e58a852d4a52c48e48b0485ff0f7c41f893d0583494429c40eb86ae349203cc34523be2adc1c0834508ce210c03c8ab7095629c203cc34500f203ac08b8225058228da075c345080e01e634d872906ae44bc17f80eb0db21b5c0e2849f092a51045a78079005d0bfe3948357225e0c5454190090976138417f8ad8880f101c1a2923d0e522f92160cf4905824342203c72901d61a6c36c84070dad0d161a2843f00220d9cb4684dc887f2adc21f812d068a004400e84dd09ea1204503928b15562a94257881703b6347460044f58e521a6481044dd9096119a21fc011003a137421f872909ba1a6c00887c5003a2adc2f08d7f09821c0477084ff0b7607443cf808f1acd137634d80eb0e521b6436b81c5037a13d424f802f092a4de426e913101de2fca26ec34509b913d608b8f59157d137651b8ab5149a0ea4ad1886311f112062e884ff0b71101e4ac849f092a0aba1a2cab7068a101c538872908461204255c12d151e12ac4a58c828957273479188148903)))) (q (q (q (ReplayFast.packedGroup 6 0x2ada4bac9750a1d28960088a24884740fc33040cb80a6108c27e80cb00392c96396893d12862c92239c5c508e633f41148e64983b197492348cf83b6233a5f3c02d1e192cd60038b3494a31a6c5284bb98c3a451a5b6c3592655073e0e785c705e12c46757805317a22ae641f8366950f00f43eb91b9188528b6a3795f6944b28dc7d989ea8197032c27e4a238d4643c24f0d20f153525d649a8adc921f131c76f48d181060d640e185648fef3cdc1b08987003e1fdc46848cfa302347c821421d8942152c2a1821d1ef520961418c588fef070c893835b1aee16b42b241658dba059436f4757810a2d543ab802e8fdf070c3968f7a8fd3203c30e83e28fb3128434d92731f6d13aeaf28a24882f05345d641eb9512348c4f241a58d3a1a7c25f414f834a0efc5b540d1836a20a200cc03901f20344006841700320b9c849814f02964a644128609292a16ac2dd40198c16105c07c803900320486aa5882525b1006620b8019024203e401c954b104a03045dc808f013613ac99189a9134e2f645788395144607ac12944eb9572293c51095231b4d105e0688e0b0a461a9c94c824f20520a2481f4151995e0e52090c0f909d6195c4128121027e1702090c41718fa03e432b86092a524a6413b84eb0182182c01d85ff1b7a0f2c068800d0c0205449af844f018604843f488448187030c05c85b08dcb1dcc487467da54e3602275c41701f2182494c824f2a510e5673987fa86d32aec55089751551034607c8369161a4a6480380d102963ebc54e85ab0b790da6586814f2ab5034601d865701a100662758019072a0da43728afd049e4a621b4c49b0d3a0034275801901f200e484982e72532455c61c836889d713ac94c43959fea1d3c1ca44eb81f213ac24d8b0d0e9e503c80344eb9fea03e421390070faa0b9c8ab872b06d34dec36e82891a3100660a7929906d219f43ec8019029613aa33ec0f92532052ca99940f09361b945869065153913ae5dc9437098e2c321b4c0f9082e053c94c867d0b5616bc3ec80190e3e1fbc61c802106d213aa3f7c0f90b5618348ea91930e9e04823ecc03b22ae507434e80d08cfb1824a4a81c5226634d42d78b5518721b6a33bc3311bc119ce3bc877710e9193e74e9613141118a60de8fee8c43487c3b345b5804601e22c3c85b115d142658f8e5084d30edca4b420383b6004c19c894b119e346c10182051c1209a485544f789122d6435f8271260512468948c7a842b1fbc3f885d10e69083e88287051cc646e410a820f06310dcea478aa8862b1a1c75a42c181820f7c41a82c0858b1c9c35085b4856b1a8c352923e84a344dca2940b586a62462026c5d3016a0134260864f00b702d42e9804d09822b8c1aa8c5b184e2cec02d83a1169e0f242c382511b36023c2a384f7156e1c1c3ee91e7134e28ec5788ee684a31304324925b156e16fc12887d5183909462db87070fba26a44d38bd917222bc462f89e080b7174c02684c1184e2cec02d862d156e16fc04782510faa0b4c18a87070fba2e4c4d3879f15e238343824251809a174c26085bf06aa0c4c53387d680b7130407d404d86aa02d40b985d316761f6402686410032180cb058b4f058a0944ac68313062202dc33e805a809b0d5405a8c5b217e174c59d804d07920b9c1b986290cea314a067d3071535013605a85d3184e2cec0508621169e033c15a87dd134e2bc433982c506e620ec55b8a37009a567c773437398b605cc85f8b3b06aa3152162c5d32c16124215acb4f02e6174c59d83550e0e4a9c89782b5092a1a748ab9443058a19dcb0540cf816a05cc2e98b3b06aa0dcc38392a7019e14221b9cc27217e02d462d817316da18845a785d316760d543ee87f706e618b4b05862905891fde3ee89a917b21ffc55a43739352269c48f8b91292228345438a3d155228b42f882dd06e62bd2310cc27217e02d462d81730b0e2db455a802d0fb2174c59d83550142151c28491e70742510c94d960b09221cccb4b804c8a13174c38392a7225e13dc25c82b489ff4414188444da20a340a132c16b01360352067d12f092a0ad2062c1450b7d02d605a80cf217e188205ac5d3016a09945a78251018a16e2162d2df005d094606085d3184e2cec1aa80a10fb212bc26084b90032441415a912f009a14241284265816a033c3ec80c10ba6309c59d8355014200b442280c528860f2413284af098212e402682b5003244ba15ac4bf28560352132c02b0a7a50a2026d2a70fba26a44d789a712f62e445788e6f009a0b745748e710812012c83a855f0003000475b404d946628c45f389f48097241416e8ae91ce21024773904720ea157c75b8037009a012c46e89211bca0e0c1328f7484a30b9c1e484b9097a00fc20a94671bfa09449fc40b582d6030406785d306aa1f6442280c52c1603ec25e80b5056a00fa07dc5d30b7102d61aa8c27019e05ac06080b5018a174c0a98b3b098212e425e803f051a03ec863942b0b7903ee55b8cdb254e2a3c51b87dd0c6e0b742048ab51352269c4d88d4f17b224145c88d61231a3f2c1338f80818b552c31680c1019e1f644228c2706aa03141e482e729ad03160608cdb156d02d606087d9108a2adc85f85d306aa031405a8eb9003203ec316954b246a12e48828edb146e0ad61e494d681f73ae400c85d30b76481425c84ff097e) (ReplayFast.packedGroup 6 0x1d842c4415d93ba277c4f294d1108d02be1a08771156e02bc22c8a3707f22fd455a883d02e2287c530884900be01645558a810c2a29c42c78d370b9a1c1c3f8832906b6281c009899103ae2a6c38e815c83af0b742c786891cba48bc66787750ee618e40eb8b031abd0d0622c8a37015e2ad43028a810c2a05c41a083a305ae29c42c7858980d63fc222ccab517ea013c668927925e618545408a1f05aa2a6c555817114c229c4244868900d62c52057cab517ea02bc027907f18d2013c008883d0b120ca464687f1079e19ec6ee84590592315a2c4d27915021854766804f143e4bcc30a8cd114e249e45408c690ede16245308011107a16743838c8110060d845264589907a4bcc3318a47191e53ec2c4459d969a39746e08a4b13d22f845d28a048b13334402f92f3009e004441e8d370b9a1cd43f88367101a16241f8841525fe253a057cab517ea00443b88ab7107a28dc52683e11916017c540859d207234dc2e687070fe2489419483610c4a28644f28a5b020628042048a6b14f6004c4a7806b015e12bc04780910b4616f423d8485113d189641e85cd0fe20d841948a372072489469b8c8b15020f8438e86151d9a017c3b88ab70812253c2578aab154a281c3128a60913f18b440e89cd1a7223bc7bc91ca815f0c8444f80ae929f17343b88ab7246216fc316808f1ac620722ced0390c2a28dc538801113d629846458a810b1e1ab41f0883d091216745f08dc1143e01ac4a7459d943e16745034d5f9f462b7431d922c97eb004455a85e123b21cbc3b88ab71abe2fd41f8880d28e52fd65fa85e10ee24764397883d0fe20ca46af805507c22a943838ab71556281c50f8da103b60b546db4d5f8ee22fd441e85e10fe247643978707156e0d9c0278849146e2a945558d871f36281a6a6cb6110963d325e1c687178503d607a83989a73272c48f89cd1296168408385f09913307c93d8adc95df303c5774b9f8b7216fc0a68afa8fcb176c6fd42e18d0e0b8467445a3973e168a2dac7e5022d044e39481130df216d25dcc5250ed12c6656e808f16322c0a154c2a929152dc6260877125b24c7c924881f258e007257dc09f2ca6254a55dcbcf1d5e0d8439a4a398b8e1dc4060876f275228e43dd87bd007e3a5c61c92d919f245fc8b08be71cd646949354a39a7521dbc3b880c11472171c2a3853d19f216c43b28e6b0d4e003a51cca39228e06224aac95508a5299653281a70d4e1aa403b4a6594ca062461c8ef294cb1dc40608a39005a14f4b32876529321eec74b803f01362d2a262c00d098a4ce2174c69d234909d617491708117022c38e869904ea5ac46bb96b3220a126431546c98e3a04d472b86c9234928369da86990e3a4332464c69b09e21b6208ac2e726aa0c4c1cb811500a2108407f46c780ca01b457d4445910219ca157c85d119105d67618807055e11bc1ef844526861b1c962860b02b6377c0ba8279049207cc153801f26d62adc77f9491139a2ff49eb8ab2854f0d546444175855e0f7c6ef93430d8e05d43ea91050ece1dac1f6846d0ade00fc9ca94bb054e0c1c18185b1089e172486e4175855e0f7c30e8ddf0c3e4d0c237860b02b6111436392c526ea08c45dc817516a231e40ce8329141a3bfc9cd9490941b2aec5328aa913e228340ed8b7082eb003c35387670ed60fb42b78175007e52ec153830d089d2ee60ad93431d86110463c800f0d4e1d9c3b593951ffd11be76182e70c16377c12792d7295e11042588c78855f4b1455992c50d8e4d0c22280d508de182c3ed89a7172226c46b08ddf04be298454789eb154a3bfc54082af1e2a2a147ea96a50f5a2c1223ac48710e911be9a18ab6888b4b143838d1907090abe5598a8f1502361455b40d7a4aa132c2b9876481ab3b0c9a186c70b92201c06a846f1bbe1874305880b01ae2ee49f740d7849e40a415792550a3e108c2dc40d59d86172440393430d8e035c1e78ddf0c3a182c0ad824f08ea2c3403b942b072e111422080d488eb172424984b90d4e348c8509173084611d427c40d78b92035c51b4bb988de182c6ef861d02b62ee4a1a80769a47130c6f54bb986be0994a1a942b055e092401f8e850b7911be34d86a70d522ee417f40d78c161b1c691835f003611bc576815b1a721a9c03b942b01ad34e630e815b22e634e485080d7092650aa69cc07709724382691d3430d8e3d22237c08108dd347e6d284c10cae3dda68cc69b0f0a327c36b84a30936182c15782791bbd343e30f82ff049b18746ef860b256a4aa46ad415b8c3a377c305824d02b52ea61a381a917523f62237c35f08dd1f2600d83591f2e1f22136c3bb04da38f25ccc80f1bc614e2097c357107204ba4d6c9ad1732565a650d657234d0ae60d482b897af20fc1ab83df1a3a047c29c4a398b8e31d2479d26d102d085e2388ca081b30d5c72d883f0e56070c9b8801f046a5a1c1648d7704ea085c51c40cd8e5623cc1ad81c3052a343400f80cd17ae471499d8319220a5a3c36d8289093203643cc4d0d83861cac1ad90311f15340e395835b1a4932862618abe98fb2cfc5864c7385ce4172631c0c12a520e5c4b28d0e87cf048c1f3831298b73634251823098b30ce458f4c5586c249da629c83f1d91310e2b88e3083cf50540f381e901d200fc91f8b4a987334346ae4c278a8e3b440dd486d90da)) (q (ReplayFast.packedGroup 6 0x484488f89ea812f00440f18141012e022c0608a810b1e166c16a93a1137e252c47788b1034240347da859f2b5a3db48ee86910e5627742428f7913a9078e0a080970e520044a8381a185aa03f404580c11502163c2cd894b11de22c48068fb523ba1a3c0ce88c913d1025e07e8aa5151e022c0608a8101fa287c04b883903421a1c16a808b01822a042c796cd02e106862c78a97279e291caa1832b2122420c4df89b9138a019447d88b1121221ac348869310aa216444c88ad032a17c40d0812707fa4c4a0d0c09519b211ea0cac8990c5e18cc56e80951fbd025e50f808b01822a040a081951536163c04b8a60832b5b6450f8a9b01160304540858f0022281c15c89ea82832a9407ec1a10116078c0a080fd1ce6030454087f90329078e7a685d1098216e440f931081fb0684392869901fa06840458c550d320504392801101822a042c7859b0ff2007c8188b0703c6351c73184c708ee1f0423c92eb0b3e023c4a888a71b25078e64686788343078c38e81a083c7022c00881e310724af4196834b0f7e1f04a50434ba90e20e41a5848f22163a5a247c357107220b42e0841d15f50d2e26485b32c4620b2196c08b018227ca0d0c08b0182078c41c92bd002206844f941e38116004400e848f01822a04196855903c50cb6276808b0022007424784cf01822a043da834b0fce1c7452687eb06590d2e04587b50022007424784cf09a61bf42d9834b267d15663fc808b00221f140608a81149a27ac36a8c2503da287a276c7f9011600443e292bd0da9134e008801d091e133c3f9836702562c6c0458011003a123c3f983670ff21f140608a8103c607b436a41e38ff2078a267c7f90116030454086a10d32078a247c7230ba21304a41434b8d42375437f8dcb23724d82196c7ff0ff65374aa183a10ede0b9c310423b847605c2106ca810b1e297a0f1ce73032b078c84341338696281a045c59b065a06540998a81000e089451b81170d321c7455b87f900be022c70a84092add022e2cd832d032a04cc540800700be089451b8ab70116326ca26408b8b360cb40ca81331502001c08b87f90116273c6484007822e1a641128006826706542c78133041a1c7434c8c60841b2a3c55b813313962f643fd86310b1e247c2f785310ffe09cc2f8810913a235844e68d1b032a1ab4106845f004e249424784cf23ae2a9458984d319d9083609989cd12963dba099ca8f156e18c42c78195041a04cc82a859f00ba11e455b88150f3e54aca8a94910d3613c436b86dd0ece1cac4ac835709d904ce5478195041a163c099876f1aea35c2099cab70c6249ec40a88190b1e1fec46d89b90ab224242f8813315ba22ac73885a108f7011408380e6841b2adc318858f128e252c48489bf0ff61ffc13985f1021217bc2988819102a49ec099855916090656196867b041a2a044018a8f156e18c42c7842d032a27344e5894b17b2247c3fd83950ffe17bc2f885310e76042413990fb1642297443e8687122222c475a82d5078506565478ab70c62163c40c88151ce20fc43cf8a37032a251c4a58909137e17bc2f887fb107a0e520cacab7151e18c47388a37102a1e7c40c83f10b1e065423d8957137e17bc2f887fb107b1ffc28180dd0ede0e846a9447b951e2adc3188815032a1cec713927b0b1e20f452d8a971fa647242cf8add08f624d449c850f0bde236c45d877f138609cc3ff483d9c4e18c493d858f1642297434391c9089506560ca8b2126dd200e547820d15020cb43708ab70c62163c9f586b50e76421c4a38e27244d1fae90089be8d6b017c69f8394841b19ec55b87f90b36089435a87eb041a017ca5e47eb8b36089451b8a1f1aae26fc4778d7902e11ad62cd82250cf61fe44e58bd9072a0834a1f467b865a2a3c55b87f90b36200c5408117044a1ad451b8dbb138a2f64435883d0cf6291c16e91a713ca17547728333065628043f58a18907b08946dd8a37022e2adc3fc8a3f05ba469c4ee85d51dca0ccc19589f90fd6284a33dca8f156e0cb44018a810d6a270c6b089b9120626fc4a5859b044a36ec51b867b09123864a67840d0b3e169c3e88593149a0ea41be8e1f06f5200e33d8ab70b1e18c4a9088031642251c5ce894b121225844df85f10cd21fec3ff812904e64ba2401d181147d19ee4e58bd90d6a19ec54046b58b360894a6e467b956e272c5ec83950e761ffc3fd8273123e163c31885ef0be214c408490fb139a252c312cb2114c113760358002865b137433d832c8b472e44484906a85730ce415c432d8b36045c54087f900f203ac50f801105aa163c4f5832d00d65b3487593d10d6a2a6a26ec59b09ba089454085a30c4a27344a5900d2d4227aa312ca8f156e166c26e8225150218c439786252a5519ee3fc8d4c89bb168c26e8a8f156e166c51b8f871396524c318867b1501168e26e859b0b4619ee08b82810d422e5a2d1c72f0b4618961b08d248b472a04b508a8f156e3c9431889d71292284226ec7f909ba1fe42e881128b3b24646bb849f169d001e0038b3527d235c2106c225022e1a846aa87d704b2036410691048b130ffc2c78b9d17b2247c7e990550b3e1fec3ff8beb00c609cc20390fb05be3aca22cc631182e39c21a0d137005251220ebc33507e64bf455a82dd085a163c530820b1536122468b8ab71062211c5528259143e) (ReplayFast.packedGroup 6 0xb54823482da0ea38a484548038ef62c0a0b3c12702cd1c2e41d932727b23efc385459d86a616723cdc84107c22d9c143879a87031f7c4d888a50702479a1edc08324e20f6c5b647f38d0e21bc56747eb96761f262ee87c88f83070c1c98c868d270ff456e46518ca2213a16fd19b05be0c7a33dc3590e5a54220fec10f20c504a6396935682170e8c16b8343139a272c4e988ef17fa24144358cbd05f61f741bd93df086a429421981fd02160a3c09488e68cf3170c3258bbd0ce347c42dc46658d262162322ca7f1331189626085c08c431c7c34c8a42875f0d4c1d745e58d3e4e62116c699045a234496a45e1a20a03b2186cbd10b8e33e42d8830d120d13f63fc80af190a13f22dac99f15722eea2d9c963137e27345bc86670ff61ffc7ce935a8b131a848d24585915611ea2acc1c31286403c970451d99321472276c53721f5134e0f083fb063d133e4d9886b134e2bc41fe81270869123e4438c028897226c04a434d869a1c440ed87dd15e645d21a8c3511e690ebe0e19003225a1b6c2a49105289612548574393834a4cea1a5c57f0cca3a2421a4253866e0b544d48c0905f626cc43589a715e242941298e4d10f2010c44843418f7a3a5a0e3c1c71ef50cb616a8fde859b250c04085b085732c5c64f427f8a0e17ba106c9b11ac2269c5c88acc8407269c5788b9113523bd40e9804a83431c248af90a30b09044e33881130b6104ee0e08f7a823b00fc33085bd181a3f9c2d8929728cd044e2a3862702322c9a06bc4a30936128406082cb0d361f5c06b8644819b29343b88ab70116175c6568bd90341025e60f8fd51101022e5388007802204ec54d808b012e0334089820d1502166c1128a370d4204ec0038771156e04747398685040609fc4b6948d0d7d09fe4df9574841b04ec54d813b019a044c3508e730ff626fc4a5820c800f022c09d8007012e1c1c64085cd1735044e09d800704fe1ffc1ca811307420d5c1ad895b29b909fe09d859b022e09fc5404113811604ec04b8007019a1f543ff839507421aa4353831328a61734089413b819a1a640458007207204ea066c007011640e406642038b360894003808b1086045c5f08bcd0e0e4e5c1ab80970ee22adc739820312da0e4c0ce829307422d1c3fe429386320c441a091048407166c1128a3701161dc415c8ab6819b001c04b859b01161dc455b80cd0b9a00441018a81022e08946028641224e28dc2dc8c811aaa131c08e910515360a4c15cc9cd15d10a4e739808f000e025c0458771156e166c4b688fb072606747d08dd684070334101827f937e252c54d820d812e1892101c007234a53720f1c0430641033600380970b361fe4066813b000e1c740c2c12b0fad04ee3fc8007012e166c06692e5002229343fc808b0ee22adc04b80070b36033408b8a810f8a163c3568a0713d6298455281db002626442c488f912ee568c6bf94da822716fc2de864922c1001e045813b1086044c045813b1086001c1b08e52800f022c00380970b361dc455b8a1f195628dc112820c82771fe42cd813a800f1fe42cd808b000e0a4c09d400781161734008800708c60d9c5414007812e022c008800715021dc455b93dd030a2abc31d8639040626fc4e687ff0ff6287c9d183c1081e22040f142038116025c3b88ab7000e2a0400893dd030a047497289eb14c2281c1018aa483c719cc55541858ee21a6c2789463042e3672089c5e51d75001e045859b000e089451b877129d62ada003c59b044a022c1498a37012e001c3b88ab700be384c05fcf87143d025e3fc808b0bc21dc405f81130b36025c09d40bf817e28dc04585e10ff2166c3b880970b6a2a042c7818510862ac47a68a1f05ae0ebc5038aa5002227ac54d86871a2506160458771017e28dc55b81e3195602fc0f1808b0b361fe43b885e1012e53840c287fe83c7022c2cd87f90ee2178404b8a1e81d706a48e540bf8ff2166c04580eb017e2ac450f8a4d195a0ee40c2c9bf11de06120d0c2d507fe59b20c2d6a1241102fe3fc859b011603ac1128a810b1e061405f80fd81fa287a05fc5e10ee21c8c2608b8d18663494965939f06ce47d405f8c6c830b1fe42cd808b01d6061439184c1171a1a846928c190e020d9c3db8ae323d906163fc859b011603ac50f82251502163c07ec2d5154a00444f58a9b140e06a43438be9239503ae2f08771012f2fec075408b8ff22a3c04580c11502163c07e8097154a00444f581a10ba22feca438a07030a29343e281db02c2078c54d8687241e09fc4ad83a10ffe332c69e89bf07fa0fec317844a84ff017c6a5839483c700444f585d1290e29340b08aa517f6281c0ed801d01822a042c787291afe520c02f8aab095e1a3c377897712fa2e746b0859f04fe19ba0d0c0fd154a00444f5809701160304540858f0ff2068495f8a0725ca076c0f18a37030a0b74908805f15561a3c444938283c700444f580fd012e068495f8a07067229840098aa503b64b94547808b01822a042c78371025e29340b0899113fa018c6bf805f1556080c9c1895712c626fc4bb88370ff62e744cd857f0ef2167c16f84068343298400880fd154a025c04580c11502163c54d9087242a211c65486870912252c16982dd1ce625bc4df8a37033a1ffc1d0936912b50506166839c812f287c07e808b01822a042c780971fd6))) (q (q (ReplayFast.packedGroup 6 0xd04415411d8c5a0acc08e8ab6856701dc3ce4145aa3e08943d9411d9b6a20c49ac882a81e33ebc5878aed05d61f5c57681190f0a2c3c08e875507360acc9ac8145007615d42b980f0828b1d543a98b0d00ee08943e58423070d04765868faf161e01dc0a2831d15da04641c482eb1a524c3408e43898552372c1cd411d961a01dc0a2831d1f5e2c3c57682eb0f0a013c10a811d097211c439a876d0fda0e342ea878b06cd04760278077044a0e241c58dc502390e2e33080f0871301dc1128b0d1f5e2c3c57682eb009e147c3b6838d023b1e2c08e4387898e3e0cae28b3e85d71f543a4414580ee20fc418804f044a047655b8eff0f66547a078c5b90b8217545d640c38f5e202c6ef824f073501de03b811d1f5e03c4061814501de0e1a0a2c5c7139200a401586a70926126c236846b037652642df85b90c1a49c40f7809b0aea1982061c0f11f5e01dc08e80c3005e25f40a282eb070f2c343af946285d703c4061802f12fa01dc73386a7092e14641738c7d1a465264304919324e2131c01f809b16960d0445d414580a2399c35385192a35030e08e85c701e203141eb824f005a051480387d5161a40a457e86b308e2189c2df85b91b3a030c33a87f0828b04742e380f1018a0f2c1eb83d1049e00b47d7838b07120e1a062c24f072e0e6c3ea8b0d20522bf423880c481e3171c03b811d0ea2152c3aa87531e861f5c8d29463073643bc0178aed202a0a0c55a80f118fa16c425c805d03f2040c5f38a1f0bf22d2c17580c325cd03c62e3849308d6040c2dc85f917cd01de0a2824f00ee1f5458685c701e2152c01789c90926126c6ef818881e31d9456a8519139200ba03bc11d07220e640a2824f024a00bc4be8145023a379c1278ddf156a0e441cc83a11cce01745e48077143e27ac16a80f08723051408e8de71cce093c077805112fa00ba0a2c11d1bce05141c487d52d3a2c321c4ce6727f20e7a0a2c389023a43bc1c7802f07220a245769015072e0e6c3ea82e7028a07e44da8c768723379c61e876722624ad495b87d50d4e0144608438987120e3e2a5853d0ed10e2608e90ef07124b1495b8627072e175c58689bd0b610e261c4946324fa26f42d885d70c4d0e2608e802f26ca1f5496b8387887a189a08ec11d071e0e440a38e671f5e4fe4077838712de0e242bb8aed0c3a4de45dc4389823a0e447d7838f1cce051c1c3896f01de4fe41c493790ee2189c28a854b0ed10e261c3811d07220e3c7338faf27f20144077814712de2ad41c48b39156e32543b4876f0a9600bc1438317087a287c77f8790870f04741c78faf0fae399c9fc8c3f01de532402892c52ad2171c0d3897d18da189a08ecfaf02390d8e9f08a8e823b0e1c2148363023a399c353838d0b8e109c4b7876d08da11c428f89c90b624b642df8ce11672198433a80b90fe10476586946308761d8c1ce811d10161eba08ec5c7161a518c21d8763073a0d8c1c38429023a087c20f8e9724aa16e221dd4630e9e13cc210841f007e10ec41185df28a62d2a2efcc1d034d10ee279843b1a5115de41887ae89e70474ab68dde823b0d8c9bc8b0d070e10a421e84f30b8e109c08e44f3961a01dc54e8be702960fbc2bb443d92b62ad221dc363084e25ba1b1c4f306c610f421d8bce89e7106455b92c5156a55a42148a811cce1a9c28f838d0eda1dac3cf8b3d0ad21dbc9f08a8f0bae210ca08436388322adc21492c52ad20e1c1f88b0d0e9e0e741278797153a023c4be802f06c649c450f89eb1dfe0b541978d6486c70d8c2ef8af7165e05bc63a80db09e6129a4bec5c720951e5ea298b4b0ae216aca2e438785ce399c1c383c9179230ea1c3c2e71cce3ebc8d28d7f17922a740a5879712de25f4127838721b125f6a1087690a9644c24b7cef321351e5e3b194210a7a44c2214c0c1003225bc214879705565084304913092df55a42908609253217fc95b824f167a0e743ea961c8f2f0064060842921361e5a4adc0cd143d1e5e0608faf0c16180494c95d728c62c2c3508f431d3217dc2e38b4b0b7250ac8bf8d8306ce1e5a1f7c12507dd1ad65478ab70c621ad244bcb9702051ece4e6894b0eb3320c53847498d4e1d64077839c8a0f022c55a414182820e5a22ec689136235844d48883131e21e42bd87730a0e1ecc3a443258686412216dc6a92355078e384868706864a840d081ab05b6204c8ae885508ba308a087d18d0ff501be192888d008e01bc0879496808f011c0f14325912e220478c829d0649255e45a93e50b263ada000cbf705ba0004025494fa1ca469a4a4cb550d9a53fa337c161182619bc31689808d6f1f3435b8c5c92770904658493981064f2249ac69d2911249661e824f1bbd00c631b80311029246620c933e90ef26a44d38bd9172221dc40a4913a21a3a5a29cc1190a71244641a910d1836526a484c3cf268620d420c880f1bbe187430f827d18c5241e41a8dc691cf20d478d43c381221542086c273121624ec4c283c3004a043c08688e70efd240e1e482e7062e0c4c1a981c88e1b1aa435387630ada15ac386942091cf169c244886291b71ddc6c047798ef20ec471e48c9a0ee2ba2126c61f049922ee2ba83ed0cc1227e82392ac9123093c6ee488982aa024c0564887a65e16e209dc72d02752126b3590a88827244c209483d9dce41b40488b2c906f) (ReplayFast.packedGroup 6 0x28dc0b880a10672328403d8713013901ee2e381db003228dc0508339194201ec5259487143a33e47c38d5d11f2196a04ec5c7003228dc16e8a3f290e33e45098d5d1f0e4a7a03dc05f0b8e076c00c8a3705ba4e0c4bf89010646023c6ae8cf9290e293203bc361174d013e0c591f2803303c403d80770196044c55a8a8f00b202744f0886d019600640898ab5009e03344188226822701ec54d8077013a01ec0658e73238625dc02f920f1b821f1a078c019013a01dc03d8771015e2adc7398a56819b0064065807b013a01dc0668771015e2adc54d80072451033600c80cb00f602740088a71000e2ad40278367151e085441882251502163c04e80cb00f62784027801900ee370455b8a9b143e18c4a0c8f68803301ec00c85c70b9a141c1128077079e20fc5cc4019819601ec04e807700321fe402c804f283e0f3c41f880d1cb202bc5cc8ddf084e378c55d827d01e216640a08cee80332ad40038a7100f601dc02f80cb013a00645ea80df143e1c1c5528a0705c22a6a00cc07b019a044c5408011003201dc07881151c2e4a64329954b0796091cab48396822b0064078809d22820f3432340f1813a0b9c5868bad0b7e12e42358cf8819b01ec04e8839203e46c455d865f019a2c345d68dfe819b468480f8e97055a46c420c812f073e0e5c0fc897d256d032e03d807701e2171c02980cd01122a0406583611b56044a065c07b01e20334547801101e2014c55a807b00ee032c73987fb143e271443589c1130601ec0788053013a033403b808915022ad4089805f1ce6171c6e082e717f64a3c52681bb15561d2c4f58237066a058408a83a1086a0fc41cf896521f104561ad807725e20452089c0770501032e0788053156a01ec06680771ce6171c02f80891502032c1b08dab06c62ada065c07b00ee022454080f100a62ad416a82f3019a39cc2e38a4d06560ee4065907b00ba16c408980110375044e03d80f1019a014c2e38c1d2d42124c59c8b0d022503360298ab50206133455880cd12e103c65388007015e0c7203dc07b0242069c078801100f60894540809d00ee017c0e3858f000e2ad402783cf107e49a44068e59151e14e455b83f1082a18c47fa881d1c5a27344e5839d12960b4c402899b14dd071e03d8a70834f01ec0c1c08b015d03c60c180f100f60894540809d00ee017c9728507009e287c55282d514e22aac503858f20b5060e03d812081e301ec07881218416141a078ce5b002201ec1b3804f0a0d01ee00885c700f6126c2d889c90d3a46948c9407b9fea01ea065c09d156e171c03b80cb15ce2932065d24527c2285a03dc0f1161a01dc03d8029024a096a03dc07b28a625f4017955d00f6514c4be802f0196171c2d8942b161a0484a7385c717a22c441b38bd51f0904862e380530df22ad44ad8f84819701eca1594531656007c2e385b112fa03c4586809d00ee560c043864702421f5ca4a8eaf2756110415286cd045e0d9a03dc0f1161a171c04e8b4b0b7e2a742b8800f00f6132c5bd89870e52032c33a81830182008a0c1cbe70c4e08742a581c681e3171c04e8ff500a253245958b36813b060c3b7809d0d3203c4a5f8d70813b03c403b81831ce62ad40e5876f0c3a187c4078e59015e073c04e85c7276a079c2d881a70e461f9c61380212045069e2e385b11622111c0d384a708d63fb20f3c0f1276a171c30e807700b2073c2d782b5161a343c0f38b10856b1a8c263930b0b71072e0c180f100ee072c73987191569079ea2e86f128c5072e0c1876f039e03c434c871d1ae21b642518285256e4ad41f74183830603c40e7809d1419066e16a8ece830701dc0f381cf013a03c40c18a81018201646a6819b1096089a0cdc1cf013a03c49da81cb00ee01643c9819b037607e4090952d2531089e1688bce830703c403b81cf013a089c45e92bd156a1fec4df896d0306111c5b8418399022aac50f81831535089e03b81e7044e0a0635a8ab4844f03c40e7809d044e111c2da4227956e01dc02f81e7039e02746408227151e18c440a89cd13a625b447d886b155605c4526928b143e2a6c5038a611dd21f0c6f992ab066a09a423e848710f2024442c422781e2171c04e880d283e109c20a92ff0d55079e0e7809d01e2079c34c8103133e2d845c341e781e2175c0e7809d03ce118c1688a8283cf225c07841cf813a03c4282801d05ce073c04e80f10a0a2c8a0e7c1cf0fae067c0dd409d81e202742e39126813b1c94078809d06c22f4204ec72501e2073403b82eb1d5e089c04e8b9709ea18846d28b8124161f5415a828114ce53244be8e7f28ce19d4948409d81e21c940e68077003e027408188cb0d32079c400854b104a1e6204ec0f10e4a0272113c0f10e4a3abc1758ab5039a2dc41c38a1f044e06ee2e3897d0b62129c23581ba870f1a64175872501e201dca6c8d710a961382175c05301e329c40038ab5117a29c40038ab5015e089403b82eb01e2453c41f83cf2ad22e6434c871d150d03c65268a71000e2ad455b807700be013c11280f085d72adc5388007156a43a45268a71044a001c55a804f00ee017c078c3ff0f66205a03bc0f1015e001c03b8a708567290450a832b141609a40238e4d00e205164478094823b049c1fe8cca81e303c403b850681e3047403b82b3156e03c472c804f02890ace4188d2926b2)) (q (ReplayFast.packedGroup 6 0x119a02ac02300aa01e48f0805880ef00649124055804601645b0811715021744283807700aa29c42c780fc8047298406380cb154a2adc00c8a3708120b7402c80d706ae2f4438385db00aa037c01190bf13d603345038a9b03b6316447e88fb12f6273461083eb2925035e06b80cd80b20d843f240cb80b22e347a6883f1a99031e2ed805910721fb43838bbb16f659e4a43921100be2a945038a9b05c2287a043c5c700b20d5c34a808517a208fc7be80868117016431686310d922a0202cc01100b2022c00c80cb146e29341f993868117293404580cb018e1b8403d80f100a6212c06640f18032031c04586e100f62adc02c81211ece287c0788a24818f2a9406381150b8e022c02c80cb16fe1c7434c94150b6e131c08d8ab500a62c4462480210b5e377c30f880720ca050a08dc019146e0cac090881b02e10456063808b0242006451b801102e206ec0b084248117016408d808b044e046c08a883100220502045c11b022a174402c808b156a20c416887f08237006451b8115102201649128121168a2ad400394e10ffe26fc4e288ef11f621ac08d949f142a290419582fb023a0aca08dc121003204544088b4500b22ad4a7087ff138a21ac4df88fb11de1cbc2e89225146e1f948df8329242e2d8c52682fb033a0fcc87b8cd91d1e01740e8808f056e16c49fa8b72822b01640658019146e3d2408a80cb0e5e084a08ac0190196016451b8f492d42016406580192c59031e02c8a1e813b3b2c2f94059802201640908019146e031c08d835b034e045404e8053156a28e45269169138a21ac9fe409d949a046c06381a7013a02240908a81003228dc53881d702e1045608a818a834f046c1ad80c7003e1cac8978d0c82bb0304540411b818e027402c92e50f8a2a945268019146e0b7402f83f3140e076c5988aaa818f046c68180c682370074063814109fa0d144188466818f01645528f25140e006451b94a50f8a006451b82dd013a016458f88fd12f6370402f89e119d1027604e8a7100b2027408b8a81034e0574008811b018e07343fa81170236278454081cd0b1e006451b82dd039e071c3168d01154a072c0f3420b93ca2f0c4ea41e7948e2f0c4fb41c7954a163c0908019146e0b740e389630475073e00c8a3705ba2a040908ab71b7618c440c8aa5038e27320e6c58f0242006451b8831156e18c49308eb4834f057400883292b261f120aec019146e0b7402c809d022e2a0400881a70b1e079c0ae81cf066a07320f3c011013a160408d41cd80b2027408b8a81034e163c00c8a3705ba07340e7ca49147e211c52341cd80b2004404e8117003228dc54082dd02ba07340d3415d82ba279a0e6c019146e163c09081d7154a072e9308439140d071e47d88b10d0e569a0d3c09d14e1046e55a811b000e25120c5c121022e2a0455b8631003229c49f58e76818f0064394833e813b02743218011013a176c0638133a20a582c25c841716e5031e04e85db1cd60044a1887c50196399c5e485b10316069c5f392930182031c09941a780324a1486c418b803228dc16e8011013a50c43e2805902421bcc305883115022adc5528a4d119e281a04ec01100b2027402985811cd61cd40dd8bd11a2a003a04ec09d00222f3c1ad8140813b032c4258059013904ae1838578822719547794059824200640c580590f3e017c350812b0e4a044c38e835d1a5a04bc41881c71b762adc54086311cee272c48281a724fa00a403f8680834f006451b82dd046e0aa48d7837b261a0e8427f41138316016409587250f3e017c35082390b02069c089412b8f3e017c3508e63267901660c5805904161c7434c812b286d01660c5801100b2069e2e38b2328e206ec35584c7001d01660c580111646007c0b88a4d0242006451b8a7102260d6c12c8725106236ec55b82dd066a075c6668a8103a20164a2892f88227062c54d8011164629845388489149a32040898a07038e2a040d39086838f355402c41a782e2004c0908a4d003228dc4a68951173a24c4453886b12c23cc49a682bb047615f456e83f3069506362dc84170b7d062e008818b0e4a05020c5cab5000e048400c8a37239a062c1ad8bd11482277ca4f894525f9062e8e681418f8a032c00c86d482372ad400380cb003228dca4f811a82672ad400381210196006451b8ab710963abc5208d3113bd04be0e685048243032c54741158196014c2e3904e81e3006451b82dd122e2ffc5c8811723022a02065c18301e2032c2eb9431052a040a078c0f1149a044e099817081e3006451b82dd0ee236ec2eb80af156e53c477240d7956e00649ee40cb92b602ba03dc07b013b1dc406080192422171c0658053013a2f9c06b81bb2cca048c2d7862719f214f47358bc90d4e49aa06bc5c70e56035c186409d80a63cdc532407b80f60272066c5c7179e3abc817835b0e56309c67c409d8b8e02746d58361140d027604e8053140d02763b88a4d151e2ad4503809d003228dc1f98ab50b8e4ea495f8f3719f2287c9dc8d5c813b006451b9169138a21ac8d3817080f707d403d809d019700642e380cb0d3613c406b87d7139216c436e818d1efa50d42b140cb8b8e1cd42a08bd114ca06ec1b38d1517910276908807b80f62ad40fa92e500be20c40ed8019146e3abc39a88e70e06361a03dc07b0ee22a3a03dc1db0032) (ReplayFast.packedGroup 6 0xdbe9fc8a8086db17dc54043698c122a021b3c60d15010d963088a8086c717ec54040f381e62a0207cc0f915010d8628b8a8086bb183c540435b8cae2a021abc64115010d463038a808697181454043458c062a0219fc60115010cd62908a808657194c54043278a462a02190c51b15010c76351800d098e3fb218ac32b0861083e3ea820e861f0cc441b430d8f9e142210bc6a7042d033e0678076860f11b487f42eda0e24c72175d47d00ed04ce451813285cb347c7874111900e0442170c28909cd0b46919807684ff163c13f42cb8e360d4215dc33511110ad601e84c485671c6c3d242ab971623b2152c6a50de90a561ac880885271cb45c7428b86a62d0a140c02d2929028e32e80a284b31a9c69140178d32005a126c69b075508fe351930c82db20ec0b6423b8b8a33f2110c3df044108e67a18364813320d404c42278e5a57ca112c35315c1085634f8bae84271054a71420b8d42444a0f3c3590f810766569807683af0bb412641cf8d4a29e20bbc69902ed0736a1d811683973a7408d41c78bfe2a020c0c18116c901a6a15806883771a8437e4007800e51d20d5c0070c9d069e0038744832b001c1b44165800e05920c5c0072939060e003913c82e3001c4db4157800e15820a1c00707090506003828a826b001c67b412f800e4aba090c0071a690476003836e8237001c5044117800e2a4208ac007149d040e003884c81fb001c1b640fb800e211207ac007109d03c600385e881bf001c51040d9800e27b206bc0070e6d033600387308197001c39c40c7800e1cca060c007158102fe0ef8e091bb215743d840a98b2e163c16a8b6b0346271c47291a302be058476740a3897a03ea045c3370e121f744d4896b253a1a1c36089b310d6269c578891f05aa41040d181ab12423c7c2698597138e215445688e510f20afc7a5852f1986065407385f281133a5c4118e1c810f1c542448d7a81033afc67d407b800e4b541728a4e80ef001c5594073961a03d2034c0731539017e97f933880b3001c8678651267d01562cf85a100d24072029c3d1048e5082011d3250a8e24e48e3932d22624a1a00cc05d0102250c2d78b0917561b5a008c2dd2015001e0088aa500b2014c00385c706ae2f440978bd3224e313c5cf401180b2014c00380df00461334370801103ea015439a807b0032022c5474019803201ec02f853f12bd017e01184cd002207d437080550e6a001c03b805f059601ec3d587ad0f3e014c02c80df151e00641ab85c70d2a021411f81711e2a5a943348a8502a6220443a825f005e128c36e838f061e33d486f82ab299501de01184cd002207d437080550e6a01dc55a800700a6021c540805901be2a3c03d86ad02e2004c3898019146e20549f089cd139627444978d1b17b2241448f8d61085e3ef478a96a5150a02240ec840b26961ba487d87cf04cd02264428881138e19cc589407b80b2014c003835700f62ada03bc007190a014a02ac05900a6001c1ab8bd0802305c450380770fa21f3405086e100b2014c00380df01462adc0088055156a2a3c0448a810b2e16540298059000e2a04011835717a21c1c6cc82f3085a16cc47d8019146e102422c8157165a26740548326811301640298357000e2f443838ab70fee008c2668019011206eca488bc9184e4a6433589cc814701640298ca7000d01ee41c8bce80ef1b840038023099a01ec503805900a60d5c00386e1156e2f3c00880d9003228dc18a8a9a80ab0164029800706ae20fc5e740118c5a2adc02c8053000e037c1ab801917a204d477f400780220164029835714e2001c55a883f1b5a0f7c02a945705261b444ae40559536014c02c8a71000e2ad46d68c8b1502163c011870707be0d5c8d6868700b2322c02a8053154a43a45eb405580b240e4029c053030602fc02c8c8b1502028c55b8efd00aa008c266805301462adc02c80bf21d2322ca0f807714e23d5c00c8a3708122e8402f87b3103902fe02985068147014c2838055015e016203cc95508ad014e03c80550046133402c8019146e040c0518ab500a63d24057c9131221028e03c8023099a016402a85c7003228dc051921117c636ac6408329140e2a6c50f89ad1555028e03c87f90046133402a810300322adc9ee8725014501e602a805900321c7423180af107201e455b40af9f1a015606380550032030455b8a8f015e01646458ab5146e02fc50f40c79346015205fcf8713965242057c05501822adc3318117003218b409a807984264f7202ac05514e201e40578ab71502016400c8a37017e314c55a8f73143d02fe00c80790cc602bc55b8a810c62171c01184cd00b228dc67c8d5d1872151c0479653094e1be405f8ab51ee648e205fc019146e102402c92c5174e017c19494f7103902be01184cd00f62a9203cca8f00f201545384079815e1dc455b85cd00b2210c01184cd003228dc5e78ec9065233e49128d5d0812023c19080bf11f101565408059000e2ad441f859b00aa2a6c5ef8cc10b362a042c78019146e2a943ac8a1f288e2aaa02ac0230b1e006451b8aa502e2287c0358d0480472984011805900aa179c28340558046015403c80c700b2484402f87231b8220e42e88c0b0e5e1c1c00c8a3705ba1dc40608a81154a141c5cc83a114e2163c50f8c970415031e02c8839179501e602c80551072))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc44d4896b08ba271c16f81d30ee62c0415f4521a64a17247dd84a708d651fc0f7451f9cce2f2418b451b8266399a265c6710b7911a660e81f116723a5c98f962e87cb0b9c8548343833e1f5a161c01f019a08d212ec07b265a046a129c3e516d9046e08d951d022909163188b928477118c6ef422b808e01c2114c63315b907de1fd869283cb0d0c4d9886b04d2094a0d9c1991b8203043f189a912d62a6c0ae86bf0ede4ea430a892714e2287c2c794a713d506666e080c102ba2a3c3f189af134e26cc4bd8af110d629845558a9b154a27ac57f935d0ee60fac3ba8871033221d443e888111d20ff4661809322ea07dc15f41998fc626bc4bd887107d626c46b088a5134e26a4b52866f0c661bac0cc888503be1cfc4e384690c8904860df932d003e1aac090916109961f5c00683051f15048601d8c42818f07943258c1d0c3a162c41a81b3018e048411d82290a36202c32f8c1d16be153a114c00f201e39820d9c61d0b8a06cc122900f037e04cc11d84b91cca08a418841e58c3a20cc60e858b0b8a36942de81e503661fac71896432585079603b85c50b7a16e425c94530c3a20d40f2960b201e06e409741e58b8a16f42dc84b928a600a402e815d143e001c6dc851f0136338c004825d146d06ce0148521048a16f46dc94530036338c05c81b303ca0b0c11545218972166400d8e648a3f0b5c0d387611151091640f8e9705864c4428f82450a35147e74b8823103e5464988851b8ac633ba28cc1430fb9145e5e08fa88a2b124c51145098d321c7c2608fec8a0f40d42dc41ff8faa1aa435381fe8a0b070c6a28c5a8a030f2408090452ad200fc07c8bf288972cb4442844b247513fe19386a70ec913f620787ad03c223ca094c12900a113ee1ce904d06c50e763ea86a706de0e7227cc5d30036483463f4363849e40a4ab483632a5113ce34c8d6c84ab09543de876689e33824259869110b112ce70486e90dce078425944c985920f2c1278cf2897b05cc25e956906a20f2cb1444bd866a0e3c1a843efa08a1a8416d8765066a0c9c1909569007e4adc03941018d421edc080433186621d921a4c861131622043fd8273021a1dfc7e5834782c64632198c321005d0cbe07488b2858f1afc362868d04de4c0a149d56908a10a2616482892bb1096e2f181231c6d072e39084c90325040619a876481930f2c93840bd906a05bc0ae801b044e1cb41498943005e2dd423685430a0213ec70d87d50d3a032405e8c9302022a7200ec5c5264a13046d2801d09f2150c2b3858a82770bcc1a381ca80a3188402840d9a99a01da028cb250e5a290c3ea8b2b16aa179434e80510b8a517425e94530b7a18b409d825b156a0d2406c421d866217142f28b2b0e5a290c34e94530b7a517425e8b2509422c2402e893d02ba588c5de8e97071a383c163854b043a1b7c227819d074230ba06cc5c50bca2cac3968a430d3a514c2de945d097a12845848b55164a24f406f80d9156e0574b118bbd1d2e0e3470782c70a96087436f844f05aa0cbc1f74349964a1cb45218b2b16aa17142508b090bca1a74a2e8ab50faa014425e94530b7a18b409d825b127a287c4f58ab706920574b118bbd1d2e0e3470782c70a96087436f844f05aa0fbe0ce83a11681096e7c8881513962f6455a8d43287e0e8410fd569073104ee2e285e516561cb4521869d28a616f43168b2516aa04ec7c89207102904ee59285c50bca2cac3968a430d3a514c02884a116122d543ea805d127a04ec10f8bbd156d087e55b815d143e0e34016821f00f6096c9128cbf156904ee59285e516561cb4521869d16aa01443ea805d09421dbc03b813b0dbe0fbc0ce8007143e096c9128bb289cf41541a544a58d46131c23b4351868a0d44017433981fe0142102c0130672081220bc4710a59059641991531bba0a1401684170d32118c0b28dc309490466992849b220a4c942a3838d283604640de806889c30c4c18b81c30239052688b815d0c3e18744058d47056a24d424d8b39070e25641cd8d5901fe052441744c583be48ea243c80f06ba4ad2236c69f1b99119e34e849b0dad118e34c87212c05111e1b2844688b359ac21d430b8b8a128425b89c9190a0c2c016838c88af001c33d811a88ab18c42d94439902e1ea421c444786ba00ba21ec0ff001212fa21dd42128ce013a21cccff17ee2b72218c039009e0aaa029c2e728e21f5c1b2835d0d4600bc1b7828100a612fc533832b030510be67f8ad086570d6c195803e847b1a2411e81a303be21fa080c149020110a606f80071a0d057e352946282b3057c0ac8b04884f247c4828fad01c236a2212c0871535108e4f58161151d107e503871b14c1082ea7987de80b3082c02c44178e3e1a6448d44158c3a171495a85b906822492205cc1d0c3a2ce495a8ddf0f1a24921f9c68f21664d221f5c68f0f462e221ebc72d0dbd0f361699225079e23fa199c58f20361ffa08dc3370666046a1dcc71515450c5616a831485b30b647634217898e085a099c5c5026508b6390822c843b1cb410e41118c2a0442170c02905c10ad63df82b4859f14ec16743ab8d3651521cbc8350fd10e463248454844320d4110438f80524d9a1c6c5eb0c4d0e2e2f58660871317ac311400b8bd6002a004c5eb001103fe2f580fe870f17ac29443858bd61492080c5eb0201) (q (ReplayFast.packedGroup 6 0x68c1db885301161dcc43a40e5814a002c30a8007022a287c072873b14c2050c0ae88110fba26c46b088a5134e2bc44d7897b135230244b58a8f084627ac55282d509a604847a58687254219a43198b19041d0396530800b014a287c30a80070286057408a82d50332204423e87dd1362358445289af12f626a45478aab13d603941f5899b1826165c3198b2d0cde376208aca9b149a029408a8b1b0f6a2c3459484c71cc608fc06581e91d2e07bc2e48d8e822b002c0528a1f0c2a001c0a1815d102204542e4815f12f218b4530828d0b92028437087dd1352302416a8325136621ac4d88d610b362a3c5558f150d123c8416c89211e52271c05483b708b90456530815d05aa1b840a1881101cb1f744d48c09064a26c46b08a8f1556108c4f586891e4204840fc892107f60ff40fb8597110221540d190d326ba019c23a40a5814a2ada06fd3df01ca066a052c1150c2a002c2cd80a5022e3ea406c80de814b0454052800b0c2a001c7d4815b03d607c45238a271e9239dc4e68bfd0fba32ec384814483e3002c30a80a5022a3ea40ad81eb000e166c0f889cd1396274c4778bfd120a21ac3ee8d1103e60b5c1fc83a3197a4f7caf682fb06f605fc072828f08fe223446a88531e42098a0f9ca3113b23f6438489f517ca28ca0f8c00b0c2a029408a8fa902b639da0f5c007170613aa0adc0070c5a18c46d295eb148a2a245178a1702b62a2c38486870fba26a44828921035b17b49ef414593b62f945244115822a2ada09ec819102a0fc43cf8924822b01dc005800717063ea408a86312a3d04560058615000e0294544813d022a273447d8bfd0fba1c245458b81011e37a208ac62d022904f630a80a51b4a07c45448a8b0e12112208ac61503d5029655b80a500163ea40f980d90b36002c30a811701bf18c408a8a3707f2037c1d18e77035a04f44e689cb13a60c6c47d842710d6010c1158f39028907ce7d480a50016185400392b3000e18c4af58a45151228bc50b815b03e60e8c3ee89a9134e26cc4828b9110d60df4af6843501ca17b48808f651d7902960528ab6841f18b431985c1095e1b9c669912a83f31a244d382d5133226a44b587c3136621ac578843704d20a4487b40a5814a18540f841f395121c5452c40a580ee002c0038b83014a547a0afc5b90b7a131c0af942a807b00f41c540a5801618540038fa90c5a18c466a8a890e2a1f744d38af11bd20294047917c814b18c44f180071512335438a87dd134e2bc45c889af1262285c31d86390c5a37a40f9808f061e02942e084af09b507ce00387dd1352302450b8a8921a6269c5788b91151a29142248de90dc20b5418791bb01223c845d482ae83e3040c3d7415b82b629120f5cc45148906ce0fc91931c6906b608a84291c8a23aa0cfc70708da107a0c5cfbb228e1daa0bcc62d2a3d002e968800a82b72a541fc8a2e824315f4317866c814752dc55b401da9b62ada005c00b003a1bcc09080830bba05e40ae8ddf0c3a201c2d884930146338c1c2947e824332146ef800b02420074379880702b6002c28d800e82f306cc00ec00b00ee321430a801d0106177445187eb2352067479985b108f2069c9c9401d803a32140bc800a818f062c0ae401d803a1854642815d0016133403b825d05e6166c6ef861d0b56097c0cf8dc101823074063858b02661f5c26592d30c5a1dbc143812f06221f740fa8473135226c4007896b123e35840bd81ad03d6291a0d6c6c10d7e06b44618923091a17bc2cb859510b9067e0ae819f28e21f5c00782e70a2a062e1c3856d0ade586200ec00b00ee007404185dd1146185449c91a9190a46bc0ce8fa91bbe06e42d884790926062ca158b81254e112455b92a71b822f049d88a9883170fc489d8dba803b002c00e8c8502f3377c090c5c50b62124c882818a803b18547d485af0016321403b825d156e00740608f91048a112200ec5c5098200740cf87270a0d044e1258d5b05560022067c517156d002e6ef861d190a04843c685250a42033c12e861500ee321429281430fc6269c578861f02f2007c0908ddf0f1a056c3798fa90a46062c3ea9105001607c4066820f007207cc0898d332b45044e13b87670226023c52689a715e233ac51b420f8faa2eb47799317049249f20f8d1050faa1ed4263927d0492083a067c25d190a007c0908ddf0f1a056c2d5800f0d4e1f5c09586ab060a11c42638765019a1e7c7c580ce83671bcc30a81028243321430e8ddf00ee0974090808304a6032c9929147094e1f5c18e82e72c4e2be2090c1210c2a14946428ddf1f5201dc12e85230316441422d8a8f03e229340a181b314c227ac3f189b11ac222944d38af1135605845b786330c5e135451b94a5154a26740598047165907c630e8fa90076131c2d486aa824314942d590af00ee097464281430fc6269c578801f0c3a377c7d481f107ca033409095a287cb067c01d933c83e3321430f8ddf1f520b9c0eb81f10962003c1f2812f019a07cc1178277284244ec21080fe8a53129426383870ada16e20c5c3170372062a01dc4a5070e00ec2b68d8e8a47321430e8ddf03ae148a292c25d00ee18547d48c850a49112654a8a45089213a2292c143156e1f8c4d38b911dfa547a0c5c18b062d148e1739069031706fc0c542df801a401407f80391c5a0aaa148c291134e) (ReplayFast.packedGroup 6 0x3e4406084e882270f541738ddd06964a4c08982df097e010a02fc05f00ed05f617383d5112212420adc4f31a8105264b58b9d124256d45ac405f80be2ada0a2c3371ba1017e02f8a4c8243163c755411595da0cc2067c31f124212a4a1181f50195017e02f800b022a28dc0678785274a1a6c38387db134e2e446b9879f0ece1d949f48f3d04f23772067c115014628dc005805f0e76198c3fc8a6114e21bec4d38b9117ee35cc578814326c62a6c0ec8ee701c604e40674115a516017c00581d90fbe269c5c88115102e1e7c08bc69b21aa377208aca710fbe269c5c888171536050c53087df134e2bc45c889af12621cec33187f901c60394af180ce81cb307c1a540e39536298471487d1010d033e24487df136621ac4d38b91135225ac01b8ca513124a740d087810d9e422a02fcaab00be198c0678077156e293405180e314c201dc3cf8f910d32039438386ff03b207443ef8af3133903963d487a700ee1f6c4d489af134e24c45c88af11f221a643cf8a3703b2267416e907518be074400084af264246dc50340e3902e03864e680df97fa2b2a067c143001601dc5308a71153612241a5858f1af5017e03b800b156e29c41a5858f00be287c00387df134e2e445788049014a4484a1b8b0d1be6547c2638e20814b2adc5388a1f149a298400387df134e2e4460f89b310d626a46048aab0d9e022e55b8a4d2516205c16a9077214a3be443a404994e22aac54d86890091017e0058a710696163c5558f0924ca022c3ed89a9173a017a045c3d50e0e107c890946b052a070c0bb88492009017e6ee84e7038a31aa024c1432946298463882f7077101161688a70808757d4b359004806b1a6c12a87b516520b6c02f4019a9b213ca005c077149a002c50f80070116006401a84a10c42010c3c2869b1e7a05c40ce95908087022c01a80190016287c0288621146e2a9450382d707461c444b3805d165500d615e808b00861a6c3c280350032002c50f815d000e166c51b82d707461f7c4d489a7136630244828af110d60bec17c819d1e7a24d42518045154a52ac024404582ba1ed403e8767070a08dc2b689a106f5010e0058615006a006402280a5143e0574003859b146e0b5c02140a5943e057400395eb145e296454581cd151a0e8c3ee868f135226bc4d389b3124230244828f1f12f62bc44358597197a02941f583f315ba21540be9416808b022c34c80350fae0b4c15e80190016287c0ae80070b36010e51b8aab14c252ac1d180430fbe26a44d881e5120a35840d68f148033002c01a808b008a00643c2869b222e019c41087d928c611c420a4019811600d402291170016001c6ef861f0c3a202c50f8b2b0b8a30742348b3905a600640d940718942177416640458116002c01a804500ce1ed406740678d3643546ef404594c2019c022870f15490116045800b000e00d403382bd154a377c12f81d7143e1f7c4d9886b1362358445289a715e226bc4bd89a902ba2aac038849b0b522c343eb934f285627ac0228c1280e31f7c4d7897b15560fac4d88d6100e23c54334887102b101c65558a1f02ba1f7c4d9886b1362358445289a715e226bc4bd89a905aa01144f585c900324282033c0350016022c038803501161e3c03340cf819e035ca1240cf8d361e140ae8ddf0c3a093c1c794df209a126c1c240a989e645ea038cd47093613cc0a4406782ba351c24d82b5070e129201ac0350c2a002c5298067148a001c3ef89a717223ea43188e7680cf18540458103222d0186030809101590116319868f02c2048460482d509a63c7c4cd88810b2e2cb45b786eb0afe1344059806710ea0ed46648d3a806b002c30a800701161ab42cd8ab70206445c51b83f901520b5c1d18035151e033c4e689cb13a623bc5fe890510d632f417d90a51a224f7c1bd826902fe06bc02288c3112a01c2054c00b0c2a001c50b8b83019d029607183f6811701dc0458a9a809301248528047061901261d182d71812241478f8921197a0bec9ef837b0b2e17b4070817f1826216c449804881172934045800b244a02a430a8007014a287c0ae859b01821f744d489b3181224144358a8f01be045449040df8d0e1a2c519897325da0e8c050826901bd02a654d8a4d057a02a4005808b014a50d40a28b1b022e015c0ae85950b2e001c50f859b01ca2e0428c41458152002c04580a5286a489435086e10c2a001c50f859b0fae045c02080571702050c3ee89a9134e26cc578886b028a29343ee89a9244a1d1c07241459812291451794171ff224841d1899721661a2c157411796361a843da815d032e46d493e876d005615ac1c240a98016185404580a501522a6a021c3a30fbe26a44d389b1099e079460489050d2e3c845788d610af60bec6638043143502a650f815d0b36001c3ef80a9151e293408ac5950b2e03964d48c09136621ac51b94ab0ec209a4726819a81531f7c4d38a37281a2aaa045c077014a022c30e85c5183a4ad459c80a90f5e102c7d7881f00e73bcc2dc84b900e502a630e92b5183a05746ef838708d22c3424984b918f9022e54d8a4d022a002c30a8007014a0dc450f815d01ca172404585c90f5e3ebc4038ddf0c3e1874405824f018a062c59c825905fd022e0a18dc1151e1f744d9886b135230244b58aa515560b5410087c31e42266c79385970152))) (q (q (ReplayFast.packedGroup 6 0x269c5c88af11dce000404780a10305010e03b804300be040c55b800b008a2d6c5be90db000e0494383808b0f3e02945228a11048a045c51383e92b160a1421f40a580be040c021804501161e7c86d870716b6001c3ee89a717222adc54782451ae6033a045c78516fa049434d87670eca09ec6d14045949a011455b800b0116001c05280b081c3138cad640b181821f744d489b310d6269c5c889af12f629c454d8aa5143e34ac3438d6918122e744b58a73102e45bc7f08f5f03c656b47558ff6814b022c02f8ab7008a287c0058a710086001c54780c10fba26a44d9886b134e2e440818a9b154a44640528ea3146e0d941ae92b519b902963d687ab0c6e204c5398269034234ba045c0450182010c02f8103156e002c0458a710fb6269c4d88b911ac2386405240458086017c0818ab700161a84045804516b6436c383871f0e423d24058879f1b0a033e08b8a3681631e143b3876512b24fa479e4045808a2932052c7db1352247c0518cff19e218c44638e9f0b0a3222051c36506ba498a022d0e3156e4ebc005808b14e22b2c4d9886b136235844d38af1135e24c44d4879f1536010c35086e10e762adc3fc928b03b2028c0e8829d0e0a05e42578a61249a578c022857f194a457c31b90f51e55028e0ec928b00862adc4ce91bb0b12287a022c79f153613340718b9d12d613348138cb3008e1f343e78f65118a033a021c077149a010c05180451a222a943ed89eb0fbe115c60340a3949a269c5c8804500be2adc0218f91020635cc0458aab154a28dc5bb81168117017c5474045949a2adc0cb8043949a0114021805f02062adc54780a3146e03845e0835d06ca00bc4a1846318823d22022c04300be002c55b8a71149a2a3c5558a9b014628dc02287730eea2b2c4d489a7173a24145c88d73085e10e43a088751d120dec1bf810727c9011655b8a8f1556028c51b8acb134e2e4467f8819102e10bc31688e10f522a6c3448a8f135226c44d9896b114a21ac02284c10b7217042e9808f13d6108c1a78f99086e075c05883a7074a1c5c0fd8ed48087017c081800b00861a6490e808b090e203c95a854702b62b640cf80a48117017c0818043243a002c4a1836514e229342c780070fbe26a45ce859f136621ac4d88d61134e2e446048ab7183e2adc5478aab143e18c4299808a8087017c0818ab70016010c5db800714e2052c5478a1f15361f7c4d9886b134e2e444d48c09149a2aac3b98cff0115010e02f800b0ede378c0a583d505ce152c017929328e21f5c02186a3097d052e09a8a71000e1f7c54d8a1f149a26c445289a918122e744b581f5151e2aac34482d119662f947b04117890e0d944a1410b8ed60e14142874281cb0ca406c912d0235017e03b811702964fbc02f80e503d2042a0beca71143e2ccc4f5414b80be039408b810b02960934383872d1aa1052e34d87850b962ec438f84c1155a1edc64f92cb0366127c1c296768217045c6dd80e500be002c0a5819102fa2adc5388a1f1f22205c4e58a4d155628dc552868f0216163c75e41919b762adc7c88fcd102d05f602f80e50296045c6dd81e700f62adc7c88b848297172c38f84c10d324b2208bc0e500be052c3c2869b039a05f408b83ed12de07a41a587850b9606446ee861b0189064634d92b507b2127c6a080091c21052e55b81911f22052c0058aab14e24a2c5528a1f0d1e205c16a89cd116207ae2c7834a8323017c2e580e50e3e2ab4965849f161a4ad40c8414b80be172c07283d505ce06440a58ab7149a3e445038aa50e2213a20a5c2e707aa002c39681e703861384b358bef2842519c9bc8bf9122a3b7401f822f029616ec2728215200a1b7a0c8c71f09821a640cc8191054507a639682b883cb002c53841cd81ca1a6c3c2817d00be1c7c56c8c9f093e125495a82b9161a256424840e581ca01da0d9c3570b7105e626090d681cb076454d8a4d156e017c0bc81bb0fba03944d380a317222fdc0d941bb8b961c1c06084c10d424b220d9ca37001629c43ee89a9134e2e4457881b3154a1a1c0cdca37133a0b7483a819a836713043508c5e81cb017c1a581b30fba03944d386392a5d06ce0608199034d03969d9817900be1e7c07281ad8e0e030426081ba81cb4a2c54d800b14e2017c2e587f90fba26bc4d3897b17222bc407281b3154a07340d68a0683af10dc8c58434839b0d340ed808f1842547c257862d0b7506ce0bc873b0dc21624652830f143d06b63ee89b310d6269c57889a925160dc40fa8199154a1eb434381a115ba00dc48688e9057e10cc82883c721ee0b540cdd2a3124105e602f817900ee2adc0cd80c115ca07644968a3683372934274819b139a2ff40ec87dc83373e4451b8ea30c5a2b920bccab700be002c0bc819b149a065c03b419b8332069c09a8077149a29c450f936d1d4226a4604896b034e2aac54d8a070eea1a240d48a7314fa1b0c80e806d0601066626085cb15ca073c393864d01d24b2c2df92c7161a5324156909b073d05e602f8077149a05e43b78199032d05e65268077032e0f5402f85cb098206640bc81a717ca073c2df8fe720090666632867515c905e654d8a4d00ee017c0058de3033606640bc9185140d066e54d8aab0d12465403b417987aa0b9c00590a90622010c05c81791b3506661ea82e721520c441ac8042832f) (ReplayFast.packedGroup 6 0x269c5c881651782056ca6341659c8629a203ec00700ae0d4c00d80c301e2007c173888b00fa31e4b35848b15d6110c08580cd275608ca02bc01b000e030c09e814506ca0d74576802f07c60b24aed80570036030c09e81450df6269c5c880f129220526316814882b30c9c10b8476829316e42de917f1fce071a02bc6a10fae590402b818306560db4a4c4045934e2e4476d8ae9081218b40224145800e0f3c1b2835d15da00bc12782c92bb613ea09eca710df626a45ce8b95143d042e3508d270fae131c0c640c38186042c003861d024f04cc118410b8216006c06c87df134e2e4407041219dfa5242089c7270d420b92085c00702160bd46ef410b8186042c7d4801b01b21f7c4d38b91000e0f3c2e28ddf005216645868113119a2a3a089cb811b4a3f9c31691430731042e7d480d90fbe040e4d38b91000e3b0c1e7801b100e3bf409e40c38036040c06c87df134e2e4406180e1951e28dc20485168187001c0708175020603643ef89a717221a8476183cf28c6131c35588070b5204f412c862d2ad217047f380c28207001c0708175003e0d4c6ef861f0c3a0b249b581bf044a08d42d586f70d550386070801b01b21f7c4d88d61134e2bc45c889a912d6050c54d8aab143e27ac5308a8f185a1f0c1878fa91c3218c456e96a51e2a2c0a070c00706a60f7c00d8a9b14c22a3c94089a71722145c1f88409146e20a46398bef009e0a8470040dd800e0d5468e40b194e22aac5528a37143e281c2c782d702763522054c00707be4702052caab154a2474503401b800e3f3c00d407580ea001a032ca1f154a0b54753401b80ca006a021c1bb0285006e0528dc1018218540038a7115362a94555801b01b2287c16a81eb0085006e555861514e2001c1ef834b0036163c51b80b1189626a4503928d06a60cf48d689eb009a2982052c615000e29c454d8aab014a036450f82d50086163c1ab8ae50117050c53087e1091226a44b58b9d14e623dc3e195de80872a6c34480430115029630a8a71000e21041a5858f003628dc625826b140d022e0a18a610fc212240a489a880cb0f84003404385de1a2450386bd00ba01ac4f5817315bd006e30d800707c221040898bb6800f001c03b4011973a02947b68586800f001c526400b90aa02a2003c0430022287c045800700361f7c4d48c0901ba2e740ae81e50b1e167c23c800b02063cf40ce82f9076a0e8465e87850d3605c439d92dd00ca26c46b084ab01c2269c57889af12f620445528a3709a609540858e091eaa15342bd803f0d8e26ec22d8b0c8217052c8f186690cce15540ac408b802241fa00dca4d151e002c0088043143e001c06e815d106649948a992250742376c0f28a372956006c55587850d36022c6ee87bb04f6042a00dcaa50b1e1a3c6a4899b2bf23d043e98c97140e26a447581d113d61f8417c87072242067432c85e300360adc18a400b8016293208dc633024e19a2054c89915ba0254196400b808605740088a1f000e1f7c4d48b9d03ca163c005859f08f202a4081d2dd00ca1f7c4d489b11ac2269c5788103155502a606e86990022010c3c287b501523cf2081c2d509562e74806858f1e421a5c42a8859113222b404a8cd91fbe0104052400b951e010c41980dd24ca00448a9800b1e86059206ec0770022010c00580dc81ef3c7c332892081bb05747668a1f02ba29c40038a4d15361f7c4d48ec10f9e1f7c4d48c09173a04841928ff90d16031e36382fd0d621ada03ec3d5278a06d442440418c5e08a2008c077008600440ae80410f0a1a6c02381e50b1e469412687070fb6269c5788d7b08f23cf40e195a2808f1a6c3da807d02ee1d9c15491eb08e206da020c0c7002201043ef93230fb6046c0f3912080830104063804302ba07944d48aab0b1e011c5524041818e010c0ae81e50b1e004430c83d505ce0ba456288b500ba42a413a84e1038610ec02080a10fae2a3c06e8685149a1f7c4d88d61134e2bc42c789a909562aac48f86970be217d4490862f0a1629fc42a8885113207dc684937e818f079400880c7173a26a400887df2646046c0bb878f0ab1031e0f6804302ba163c2cf8479286e4414252853d018d011e07b899a80232a6c0088103001629c4526804302ba163c56489a715e2011c0608089946e2a9416e8ea8808f010c0ae858f010e1ed451b8a61028a07440bc4011953629340f280110086040c0ae858f07aa0b9c4dd8ef31a5202242c48b5d105e030401f83f10fb635ec4d489af134e26c42418b9d12f62bc46b085a1151e12ac173805d06260ca42a68d290112011c5528687165a1bac6cb917482072a6c00882f3008605740058a8f149a29c455581d91592163c34492dd135226c40438b9d0d2e42c44908d610242167c0818483127e216c43188931e5d004654d804302ba002c4198b1d14e2163c9288191146e293455581d901621a244d480110fc2023c06081430c96366a058c0b115550646493815d07aa0b9c6ee827d252644eca10842100120ce20adc6310b1e26a44d389b1041a2e7448f8b91244e35848f1859f0bde49ec7ea845f12e9052e2af912a824b1a1c38487df134e2e444d491c914e6528c083cf5f15b9040e3e8908c81c741d484540a58b1e2e7405240cf94d2460452040b18d123afa052c91f0b4211ec74f405f8cce083457740459352)) (q (ReplayFast.packedGroup 6 0x18dc5c88af1000252f2024c785000e111c1ae80a8808b3ea4008c01b008a2a3c53880491556163c3188a1f01b21f7c76d82d51352083434b8f210021012600d8a8f008a29c439d815b1c8d011650f804527ba006c00a8a8f0276019c01285c90c6201243108071094230c458481708093006c00a8a8f00ce00942e48631083e30c434c946309361874294404580362a3c318801500a603643ef8edb134e28dc5c88815119a1e7c34c87211cc6518a012c01500362a3c4f5833d01aa29c43ef89a7172201f47138025143e022c0248a37008a52f2045c00707be2e44090858f05ce168a012c01b151e0cf43ef89a717222aac71389b11ac22bc44d4888318122e7453880150d5a473c8e5830f004a2ba4022c0451f210096137806b201a001c21687f9196a3db470c85a70f9a1644440888510c2242c4c28859126e0f140bf850d004a1e0c3a6407d81aa006c4f5833d0fbe269c57889a918122e745388a8f002a1cec0518a1f0116281c0ad807d018628dc8ce8aa4814701ac05191ca81ab0054642801b002a2a3c4f58a1f1976269c5c880e11f5227ac50f8cbb134e2e4419e8067119a18c434c8815286e3fd43cf8b0d1cc6126c3908d410075019e0298d19190a1c1c9ee8fa900ce1e7c1224049800e0f7c90e804905ce11041cc966b26ca111a061d43728da51c428480f1031902a634d8363066a0e3a051c19d0eba3cf2045c0a9220a001c1ef93510386014c1d5913680a71a6c3c2800724e608ec0ba401f910a271c31e40158036001c00a80a1003e2a6c5478a370812014c02d814314c24a044d489a726c62e745c88af10c6218dc07094bd14e20004244833b140e0d941ae85a700ba089202bc2dd0d0e4eb4a5190b10b22112a029c01f146e0b7400d8a8f002a03649f78a1f01162aac0298a7100ae3b6c5f286370249014e04580d900a60052045c01b003e036451b82dd151e005400380d514e21f7c76d8637008a049200fc015000e2a6c00f8aab0d12022c02d8fef2a0229840ce8c7114e1022e54d801f15561a2400d8a8f002a036450f82d500a629c43ef89a9134e2e44713812500ae2f940d3858d140d015e0458a9a80a7287c555801b151e2a6c02b81a700a63ea202bcaab00363ea454d8a8f00a603045f2814280a718c416a868901421f745c989a9134e1e9c790892117222bc42cb8e27001617240d18f26803f2a6c00a8007003e016c1aa846f05ce3fbc0a18a6114e231e40ce848900ba0de4638401f9536005406c8a1f05aa014c7d4814506ca29c40d39377140e007c4d481a9154a1a1c52a405381b21cec00d8a8f000e0354538815b0fbd007e57680070d4204041ae8363005d005600d8015034e3a2c00f80530fba27ac5478a37134e029416e840917222bc483685170089014e00f80151d16006c5038a8f146e0b742048f491db62bd43188aa50d421f5c8828527064e131c06584a509de063200fc015034e006c00383cf003e015c1738a9b1556281c5478cdf135e269c4bd8da1154a030c53880a300a5030e0d38a071536006c66f89af12f636845528a8f134e2e4417380070a2e0fc463991af0686417a051c58f0b45015e00f8371002a3a2c0d38007085a1fe407e93771352302454d8aab140e287c09a815703521b9200fc01b003e015c0518efd00f9028e00a81a700ae1f6c4d48c090145007e00a81a700ae1f6c4d48c09003e01f4051ca9b140e29c450f80eb13d501f600383cf05ce028c1b2835d005e093c96b94210882516a00fc015034e006c02b87db134e2e4439d969310320fc403e801f14e101f600382e715d64b5cb35890280af3ea4003846f002a069c0819376802b006c061801500fa041402b9381134e2e44a488a8f0c5a18c4a5e8f91000e073c0c1836506ba09441124057820a01f400a801b0186041c54d8a7113d62a3c51b8409067a18c431a80570fbe2a944d489a70d0e2e44578819a820f04144f58a37067a3b6a02bc05702ca1ee41954105800e01f41a9801b018629c4173804918f20174b358aeb07e205142c78efd103227344a585a080fb01f4061801b01b21f7c4d88d61134e2bc45c889a918122e745388a8f020a18dc31a8c0901b22a6c5558a1f13d61a2416a806b12420c3c8698106820b036454d8aab143e27ac16a810500d62ccc8368d212d4a205413787a71dc5017e06c87df136235844d38b911352247c00f8a8f0c6249ec13f805e80fb006c061807d244a005409e8a8f029218b431b8a7102ca049606c87df134e2bc45c88a9b143e2a94187812482cb073c31282c51fce48fc19381c6829301f406c8cda827b03643ef8115934e2e44090407d8e76030c00d8a71028a007e06c87df02b62a3a00ac01b0186001c37d89a71722007c547801506a60124a48862d0c620d941ae8225005e44dcafa9453059206fc0c182c28093001c1ef82e71116116463c40158036030c09e801f0df626a44b58a1f151e26c46b089af12622e740788a710092052400a404980361bec4d4896b143e2a3c4d88d61135e24c45ce80f106ba005431681830b723f9c20b81c6802b298454d89eb00925a9400a4057800e0d4c1ef86a1041213fc1b2910528f2045200fc07d000e015c1a980c3003e0594066836506ba089401795f504c1059600386a1041217f43eb8159220901f603e873b0036030c37d89a9173a) (ReplayFast.packedGroup 6 0x18aa074c007153d03860038a3a81bb1df4401405380a62a6a039ce030b8a307406e834100e5037659495c31879019659684f110260c7a029c031154a001c55a870900621f744d4805301b61cec50f815d0e121f744d48bd91c561a1c4b580c31f0e269c57889af12f6031c43c887d11ba01943e889c70346077c704831f030e0a7c12140db97b20e5206ace2903c20652063c77b1b01014e018807d143e2adc55280c10fba26a44d38af1172226bc4bd80c117b23fec02940af8e121f744d38b91135e25ec8cb89a92b4a1a1c4b58bd9018626cc43580af216e100cad48b0103ad02be38480af0fe5030e3be87fd04de1b0205ec63b0822206205dc7090fba269c5c889af12f626a405d83b323cd02ee5ec8fc90e121a1c4378acf0163102486440539c56014a04bc7dd134e2e4404b8875015f0ef48f34059800e1c9c162842100b102a635091eb28f6074474b8d94806300c403e80a91a9e050c73987b5035902a603e8031143e1f744d48bd91f0e28dc3fd8cad072a1dbc52690451d2e2462051caf1172210245df881880632adc0188099943e001c55a8cb91499017e08093ca80632a6c0188099143e017c051807d1a9e2a3c3b78e730efa1dec08981430fba26a44d38c291f0e2e445788875146e389c18783ef11021e7c31a8b9281470cfc02f40319536001c50f86e10146069c55a8a07151e1f740d489a9135e269c4d8896b17b2219c5c88d612b2e3fec8388e2b053621d44c680311f01028e02f833f01332a6c55b87df00fa287c4d48bd91ff638ac4d88d61134e2bc45c88099151e18c4838927b160630b47bf409993522f647fd8e2b134e2bc45c88f8700be565451b8aab061e30b41c885c30ff61dbc3bd9045160600fc0748add0b7216f431c84c72d2648fa04ac1a71b01022e2049075113d017e03b8a7100be2a6a038c58f01ed017e02f807d01b2287c060807080bf29c454d80d900fa287c045815d00bd022e3ef92dd09ba26a202fc07d0116287c55b80710fbe069c0a1871513522f645f2839500be0042045ca71153603640458143143e01c403e408b81b22a6c50f87df13522f6403e807103760e5203ec007156901c63ef89a9173a30245ec8ffb00e21f3c3e6868d0d163aac063406d878201b4b674075890a3142038c7dd135225ac5ec8a732b363fec715887511b23b02029c68710de30b456740498742479a022cc4d0fbd009619384a480170d5c572400780ee001c022802507be002c5b48ddd050605b47e7879b106a2c743858fe90c9645b482991f70ad2283c60a85c0808b00940228007001620d4110815d00920e2408f80dd07be00a4a218b691b8e0b0403887d700a64414235849501e2132c2df865f175901c63ea86cb2835014e003800b106a371c0578045004a08840ae87d7220a0c0c36d80d7097211dc183856f070d0126012800700162da46ef8287050602649a1822107be20d40578049104e414c26585c12c8616ac5d68b5080933a5c32f841b28c10116003800b004a08845b4883502ba0d4c0228049071200bc14482e08093001c0058025106a2da41a982390836107401f841907be0f9c09187d526a258cc6f18e851de6209a022c00716d2026408840258016287c024813b004a001c02288e7106a05746e38a07154a29c4555858f0162352420c83cc8093002c003804501b200944738a1f106a05746e38aab154a29c416a868f0b1e22e4b66892110d227ac4d485a106be1f8402e8c07017a0fd2022c00b143e057406c8a9b05aa00940608aa50d0e012430a800b02ba036450f82d5004a030454d8aa50d0e0114024d11514e1011654780d90016287c01280c115362a940228aab000e05741cb89090ede28dc3f0868705aa26a44d789b312d63024482891f11062484790897b047a4a8442b859710e221547788405008217cc1be83ad194501160058907000d009600580af000d002e0058ab680370d540b7807f01b500560478fde80231a840b2872709820d6c7bb400b802a0094005801b000e016c0088045083e1f6c4d38b910092014ca48862d146e0294003835507be50dca3688870b8202ec18c81c5088d014e003835506ba5192024c00706aa0f7c090862905ce3fbca32843b18f210c40158338808b0094003800b00b60f7c00a91c100ea070c9a888d10faa4484970805d0fb6250c53889a90dba2e743ae4011804a001c005805b06aa0f7c050801500361cec3c28c850022107c3ed89a71722011402484470aa6324456a879f2979011620f87db008a056c538404593522e7453489ff0b1e0cec2d0805d06260b9c1018a2e8023321400383df0d361e148e08075038637dc88292e11e7a4fa424c8ad5157e0e241f685751b22071a005c0450022009405080150036001c06c8053151e287c53882d50fbe26a44d789a7136225ec5c88af11ac2389c1878071022e111c4038f3b1c32221444d807d140e002c04a896917e2467a005c007002a0094022805314e2006c5478a1f05aa2aac06c87df135226bc4bd89a71722389c00889b11ac22bc418780a100e2111c08b88071c3201f4503888511363cec20f8da1154a50dc04a8b0d233e116c0e9800a80fb070411384631e062a9489092a3003901c67138a37297a10240004067890a169a029c0d90022009405080150036012451b8a8f08121f7c76d89a9134e)))) (q (q (q (ReplayFast.packedGroup 6 0x1e600e807900ea287c216815d01b21f7c4d48bd91c5626c46b089a715e202845478a61008a55843fd82d514e21ffc08d85c9035e0a344bc4079803a03644b4803080eb036450f87df012601d407e89b1134e2e4404f841f1ac22bc44d48bd9003a00c435680fb156e1b8454793ef140e38ac16a9047185a04640a792ad15560fc43fd876f21f64114087815300f1027e049801d00621a6403a80fb156e188438f8bb109821e7c3808817102a0ac41f8862d01fa142403c8183027e027a049c075156e1f7c050801d006210b44d489a713622f645c88af11ac225a420f8a8f140e38ac16a814f1c4e411c7c0810f1c32058a03ac0d9143e2adc3ef801d006226a44d88d611f0e2f6435686e1085a2a3c51b81191c5605c416a8aab02ca1fec07990fa80e70b547c384091dc9007600e807c80c310647f440538b1e088a00ec01d13d62a9450f806102761d6c4d38af1172226bc4bd89a91812281c388805314e201ac0ca8fa702ba2adc16a81db20da38e48cf919915ba02447af855080a700744f58aa5143e018409d875b134e2bc45c889af12f6219c5038711135201cc216833f05aa076c0a78f1f233e023c0498091177a2adc7ea8e390aa22214aac87cd12520b2cace401d81422a9450f806102761d6c4d38af1172226bc4bd89a9140e1c4402981b500e6173c16a81db15ea467c1f8808f026e0074538819502ba0d5c55b85bb1c724664257887b0dd622743e68f19116900762e78bbd24e2032400e80290f120312030c0d903ea2a940398663085a02ac0308a71143e1f7c4d4819502ba2adc5ec8e2b13d6269c5788b91135e25ec02986ad05aa38e4616816501ce1c3c03a81291609039e3ef89a91812472c4d38b9115e230b471c82d517b238ac03589b1114a26bc4bd80e7186e1eac2ad82230f9a164c2c886ef03be2142094c86f0f9a088a073c87b110a22dc439816722c901860398061156e019641d867880c302ac4f58a1f0fbe26a47c389b1114a269c5788b91135e25ec48f8c0917b2014c55280730cc610b42e1812905aa38e4616912114c2388c0b2833f1faa3c7c43d888515ba22bc45b8b0302ce01846c0806501ce14c42f940ab943e1f7c4d48f87146e01cc050817306be02ac55b815d107610640018453019229c2055caa500e6014c50f87df13523e1c51b81a114e206540d18aab134e2e4471c8bd91c5626bc4bd80ab224204b48e141a386be12f2055c35f02e602aa0d0ca1f0fbe26a47c38a37134e2bc45c88c0900a62a9403985d9025244846158a1f185a38e42cd835f02e602840fa833f1faa49c4064803710f658a4461889307e206a2055c25b09f101ce03e8a8f143e02ac0d1842d0cfe014c3568aa5140e06d44f587110eb60b540ed8af51142053c4d489af134e26c461483f117b2219c498897b15e23584191809303422adc0ae81950ff6479c538876f074206b446d85370a6a2aac798807314c106b687d887d10e2104a0d0c1db15e20c8c048809317222bd43889199081e1544aac915b1f8619a2055ca8f0342057450f81a30cfe014c3568aa513d60b543ef89a9135e269c4d88bd918120654498897b15e2358471595610ff650fc538876f035a1c3c0a28aab21f61d3c8c685350a6e24d426f819d01560bf20a2c87107d605120d0ca1f151e2adc0d081a30cfe1f7c4d48bd91c5626c46b089a71722014c5528e3923920b5408c8e2715562b740b28b030ff614d48eb80f282cb0efc3fe82710ced03ce29592b70ff61dbc29a84c90cce00bc31680f302c906ae0ca8a70834701f4547842d0346287c05081bb03562a94503875b0e220b540ed8af5135e269c4d88c2912f62bc46b08323011e04dc0ae80a118ce29c42e48c770b7a12bc3168e970dda19a4333828d0aaa058a0ddcab7151e287c0d58aa5140e1d6c38882d503b62bd44d489af134e26c40a78c290822103c5ec897b172235848cc816315ba043c58141b5954a28dc50387111141068e03e8a8f0346057450f80d900a6028421682d50fbe01144d489a7136229c45ec8af11ac2172471587fb2ac21ffc08d812914c206bc1468fdf1d2e3ab20d7d1110c5e01040b1918d160506b6530821d14e1068e03e8a1f151e068c55b41a985aa036402986ad04560c7c1758c3503be0efc0d741a3814210b406c8cb7077e1f7c4d38b911362358470c820d13522f643fd8e2b00a61ab455281191c720d1c87d41a1943e01f406c8f8f146d05fe5ec8fcb081a1fca0bace2b02fe05d20cfc537077643ea0cbc76f1b01025e04b8add0a6e14c445585a4832b2e7426e905483231f7c4d38b9115e230b4187908a831b3e1c4e588f905ae10244168c9c83131c4438789f882ff0c3c61688f082eb19cc3fd4171936235844d38b9117fa18c440a927b041a386465288770b6505b689c89d482cb071c1938335161a087a08cc9a9134e2f645c88e2b0231056e1b3802e8233558c8ff811882af077c12041498ef2236c58141458ff6046c222414186ce0da4017413da10a33aa08fd1fd1a522ce41a0811e823321d47139108800f001c08c4135800e0e32092c0072a610236003808c8247001c0c44121800e086a08fc0070281045e00393a88227001c73e40fb800e03ea07ac00701e9044600389ee820f001c53a4105800e2a9a081c007152504060038abc81e3001c53140eb800e) (ReplayFast.packedGroup 6 0x2c00681bd280d024e005869b005249ac193933c80f3405403c806d01d501e6005901501d6127c25b802d0d364054190926a8003269c5788b91135210240008ae880db002c016869b064249ac0068c91096d012e3ee8a37003e012c08a861724e200b401a800b0fba269c03680d714a2029201ac00b094200d4595406d972201ccac7405580661152025c7dd134e2e4451b833f00962a2c20689a917b23f2c578890506e618d416e840915d2411c1338ca511b62c12025c01f006e1f744d38af1172226a451b842d0d5a01e4025805500da2a3a03cc9a7172201cc20493a280e7002c1a981c30aca021480a850480db1f744d38b91275a26bc43389a917b23f2c20691c915ba220445588bf11ae0524470806d00263f1c0ea80730762479a039c0330362081a036c9a715e226a44828bd92cb604c416e84091dea0e0c133815680ab46744fc4039821a38e44404037801612845958369006b065c3ab401f806e00d400f8a4714620ea465b401f806e00d46dd801f00722aa453b8a3d14a61a1c38483a905ba0ccc3ee89a9134e26ccad4896b17b224148588af110d6030c66b837b06fa060474d4039806e00d401c8055149203042a24055806e00d401c87090fba26a44d789a717b225ec5c88af11f9201b40bf806a807336ec5198a270e1200e43ee95bb069a26a44d789a72b5225ec5c890730fe500de00f810501c204040748037020e1a1c384866305ba1f744d489a71242163c0354035806a198c02a8a97154228c43ef89a9134e2e44578806d00d7102416e8b9115e201cc7384055956e00d4331801f00d628cc53687df1352269c5ce8bd900f23f2402a800280f328cc20482dd17222bc41b98073a08e2fdc03c406b806a198c00f86870e121f744d489af134e25ec5c88af129aa21bc51b80bb00d610240cd404b8096077c77a406ba98e0b74071406780661ffc0fe9054806b00cc216801f0fbe26a44d389b1173a2f645c88af11ac200d454b8aa1151228c4a098a6b275a389c8e482dd1dea3b9c3d087ff06924a8c1e140358fbe269c57889af12f626a45ec896b003e00d45548a77147a1a1c3848db31f96031c16e80c3004e21d406a8921132a02fc46c40358fbe26c46b089a715e22e444d48bd9003e00d45198a8b00ce3f247e58e27018e386416e806a806b1f7c4d38af1172226bc4bd89a917b225ac00f86870e125354061886f006a01cc0bf95b905ba01e683a863c80ab163c82a848100c60152033c7df136235844d38b9113522f645ce89b30e1228cc5458a6d1f92353c7e5840d1c3241c458188750d721aec3578add05da167c40b87d111b20a6414e887e806b00cc3ee89b11ac2269c5c889af12f626a45ec8b9d146628ac5178a3129aa1fec8e491e71b6604341068880803f00d40338105020203a4343870901c2198c3ee89a9135e269c4bd8b9115e24eb443782dd1ce23bd483a892103be007a03ac8df0015019e0608ab70fba26a44d38af1172228dc0338aa500db02c405d8fd528260b742048ef500023c7c41e4067867e00d601b8035146e2adc9538af91352269c5788b91135e25ec0338a97233a2802033cbd91f92019c5458373018e3f2c20682dd00d9019e5ec8fc902fe46744ff4037820a038408080e90206044c384868705ba13f43ee89a9134e24145c88af11782205c5fb90c5081a3bd4773803710f6000441e88dd115e1184658826322b900d60fa8035007215140058fb10fd601d43848067155101d6544894f13c9019e5458d3113cd00d651b803500ce03043ee89a7172201d45508bc7151101d63ee89a9134e2bc45c889af12f62f648f383b1076601cc554868705ba031c6d980d5124221e443e89c7132602fa039c0bb151618c41b940678016019c7d88369024d019e3ee89a901b6002c1a98ab70e761f744d489a715e22e444828bd900ce2a5c54493ad2392103416e8ef51dce102456e81df04ce22ac46b893a80cf002c3ee89a715e22e444d48bd91f92479c1d083b303fe1f5c169806715160dcc063840d00db18d4035d0471609019e3ee89a917b23f244d38af1172226bc4bd90750fe5014e005808306ce0da41124045ab5e19a201cca33147a02bc51840359492291c5138a53148a1c2467389a9135e269c5ec897b17223f240bf403385e6002a018c0f5023d002e03b800b013100761e58e2e80331a6c1a8802d071e1e2419a8362801701dc00580190e160072005c07d01b2002a010c5570065002e00e8019143e2adc005802113d6014c53885c300e628dc3ef89a9134e2f645c88af102ea042c5554021956e002c00e80310032028401a93ef0076173c0b98621072249c406480212ad20cbc014824700720e6c00480ff2992034a01ac0190b9e02840058a1f003a00c41af81cb006a00ee0228a70806b173c0b9927100e60cbc1098a368017287c16a801d00620064331842d00160d5c0c68a61146e00ec4f5833f14e205f43ef819100d601b41df89a9135e269c4d8840f08222e746048931172222948e5806710be2c0c45b8add006a311c6078a07015a1c8404785c1095e01d4331885f116e311c05984d70b4d01d60ce8bd909b211e4b1286de80770d5c2e7815e806b01ac2478ba2803301f406c8079003a01d450f87df13522f64018815d03561fec3b7943f02ba351c7fa80350032126c49a910f0075)) (q (ReplayFast.packedGroup 6 0x28dc023873b002d011e0058089015200040bb841f0fba022c4d3404180160224054800102ee107c3ee89a70026198c55b806b146d0056005946d0b9e06ca009c00b001a000405480890fbe26a4009815d1a9e1dbc0bb8a37083e005400bc0bf14c22aac0528a70802b011c00540138fbe26a45ec962500160224054800102ee107c6c08ab70fbe269c5c889a917b202a43568013151e029c51b87ff081a3f2c03c4013815a1f7a006c0a9001a004c000800b0b860bc2009c00b06aa1764184400d801602240548001002e107c0cb800b011202a40008017083e3604005803301c2003404480a90002005c20f87dd136235844d38af1135e219c4d48bd9085a1ab40648a8f0ffe0e8413980a7002a05ec0de84b704ea0a9c2d6801307660b7443c8b03023623040d880a30c5a01047568fde802b002c000808901521a6400b80e10192029c20f87dd13522f640068a8f0ffe09cc06c89b11ac2269c57889af10ce241421680910dba067404e85b10b92004c00a808e814f1ddc555408f8016441416e811b076609cc58180a30c5e01042028fdf1d36023c14b96371539028e139887d11d219a40518eb11fbe029c1038a06813b002c00080a90d32036404886dd033a022400b841f0fba26a45ec800d01c2032454787ff04e626c46b089a715e210b40418757001e004c295801585ba046c1d98b0308b6243c2638503013a18b402080150b81027616e891f0be6028c2f7809d06ee1f340ee818681931ed406440e18016003404480a90002005c20f87dd085a01ca06cc0a908ce02a400081b70015028e8888a60801b002c04480a90002005c20f87dd134e3604005815d156e1dbc06c80e1001a06f425b910516a6028c51b40e180161dbc34c80910dba07140a040d980161a641b38bec81ab002c2a9815a81a700cc3ee89a9173a479c0fe85a6815302a4739808902863602063c1f50066050c7398a9b14e22984af080c6816728fc38a8a468153002c04480010d4202a406581848153002c000808902861a843ee89a715e202cc3eb94710bc20b4c26380a88193002c35094710ece1784154823e818f122416340b38112050c3ee80ad934e1cec045c0010dc228dc0458ab68157002c350933c81172bc45c882dd01150226044820a80232f94008408981120004005859d0e3e1a642608bb10a121c0405582a48113000404484c1015a054435087b523d6353c1548794815b1c9c99a815081130224055c76f1a9d022600580890002054434c871f0b3a1b640de85088113000435080010fbe269c5788b91156e28dc2608c5e81031e7c80c407397fa01c655b802980aa2a3a000c07d01560004014406582ba013605080be805328dc52680ad13d5000603280290002013403891210fc226a451b89eb14c229c40ae863f014a2aaa038c001005201940388aa5146e29c416e800b02ba163c32585cb0c7e582c555868f1a922664503894702d2439a038c0c100ca00040ae8a9b154a28dc538868701010196005807100ca2a9451b8a4d1cbe1512038c0650052000406087dd134e2bc451b813d149901960008065005301f4105807122421f744d48bd90002057403987fb00521ab40444073951e00a4038800102ba44843ee89a917b21fec3ff8273016626c46b089a715e226bc4bd86ad154a28dc53089eb1f960b740a28aab21f601cc29a85370566281a038c029000201c43ef89a917b21fec5ec86ad02ba02263ff8273146e3f2c5ce8aa514e2163c2cf82dd133613b2038c0290fbe26a4005800102ba2f643fd876f0fde0c2a014c00102ba03043ee89a9146e01c40148a61151e03043ee89a917b200040ae83950e761fec3ff8273136235844d38af1135e25ec4088a9b154a1a1c04482dd0b2e046c2598e2902964442038cbd9146e030448f8b9d154a1fec739873b1f961ffc53882730b1e41546bd853710ea21e44998fa500e20b8c561837508be5532014c00101821f744d48bd90ffe0e541d0800b02ba1714099851f0fae39ac0ff812b06a616c40e4849d005204d2059c07d0157013405980ab29e61d6a05dc00b01061774796404d814200040ae804d224202fc005804d22421f744d48bd90166035c1aa80bb001644bc3fd87ff0ede0e84233844c817702cc05092a7018e002c00080b315f226a45ec94dd009a0d5405d40b3816644843ee89a917b2537400580b301922344005800102ba44843ee89a917b21ffc1d0935100ba4b7453840c9801602cc89087dd13522f641ac80a1000202ec063c001018b057405fcc6714e102ee00580830b924c941328547072a451c77981228167002c59d81e7018202c6a7987dc815b2f6c68840ab995e0492026c04d001502965ec8b9d0b1e1a5c47190aa802700cc3f089a917b228d44ec8a2913ea236c3ff87fb00260e04952409f9ce63602040c58f0101000603e820b00fa000455b40998016185c5288099006a035a04cc02d24e1024e00581c307ad024600584a309361b4c6854001946e00043ef89a717222bc45748ef50dc62a9203cc3b110ea232487d404b8016290c5aa8b2a803f062452e871b1405000651b87dd1352269c5c88af10096007c05894910c720b742048ae9208e3b9c00093a314e22214048873b0b1e03dc652401f8fba269c51b801f0cc601aa00fc04b0fba007ca618079013236043b780928133) (ReplayFast.packedGroup 6 0x8e011800100fe046408883a122422f7205dc023001a000408180830176001c850951d25ca035c1b3811b00af36043b780cc8047008c02b812b8182013202bc023018200340ae8ab714e22a3c52687db041a26a44d389b113662e745c88af11ac221ac70c803381420cdc1ff88170066255a011c00d01ea000403f80830046428402b951d0a8e1dbc08b8a8f15f20244051811f134e46bc55b8b91092229348c081298d520e72005c3430015049e21d800a824b147c005412383fe002a090c4e10015001e003800a81db03b4005406fa352002a019c03300dd046e4a4800a8233426400541159272002a089c70d001504460f3800a821b2f24005410b9206002a083ce8d00150416174800a81a30344005410391a2002a080c1a5001503fea38800a81fb31cc00540f78f92002a079d465001503c647a800a81d320a400540e796aa002a071c257001503865e2800a81b32944005400f801e002a069c4bf0015033e1b5800a819b2fb400540c982ee002a063c2310015031617a800a816f469400540b5a526002a059c281001502c64a0800a815b00cc83140ab92a6002a054d365001502965a8800a814741a4005409d825e002a04bc03325490246898800a811f37dc005408b9116002a042c0850015020e041800a81132bac0054087862e002a040c313001501fe173800a80f30f44005407387a6002a038c3c9001501b60e2800a80d706fc00540678386002a032c3530015016e1ac800a8083353c0208d6a80af002c006800105ce008ca8e867c80a7002c041932524e2128caae402b801a0284015404787fe4c0201fc9fb0e2229b201cc7dd13522f648bc89a71722307c3fd87ff04e6163c5ce891f00020dc420095051faa025a015cc67019d004600580830bba16c41b38369092600bc83481b906de0a02006c00b00020b9c1e48355001a51943149099062600ac25f801102ba2f1420c80ff18e605ac67a844e8023002c1aa800105ce0f24006831300ba4264a80801100b6107c3ed89a9004b2e7482a8a708023002c1aa8001001a51941a2800b06aa000417383c9001a0c4c31484bf28ca0d8484c802d0622063c24c847701f6510ca6b816b098600fa006c00100220094006807c804b002c1aa83c902ba2f1420c8c73235e33d418c844f00fe05ac21e400d9536002c008800100b654045388a61034e10b4a62800c802301f400580012a022cec050801102ba006e0a180be802f2e745ec80668023002c59d81430002540405080bf00162cec37d89a917b20e540058b3b0002005c00880cd00160d541e485cf06ae0d440df82c916da08d405b85bc802f002c59d8001085a1bec4d48bfd17b20e5400b80710021005e0058001085a540459d81430df626a45ec83950e7626c46b089a717222e7455b8a71151e1fec1068bdd002700cc70c800106e200e4552401180160f241088500801b479c6c0827300020dc43bd848901a5000600080108007448405f4001801a00042c1807d0016000c009801700020ca40e1839300ca002c0e18b3b0e0e448456386d9134a2d240908549056a2d3c0179177059210746c5401780162cec009800302ba005c074810701e2163c043401780162cec05080130286031400140138002160c00580830006000419485c9264a004c2a39105169e089423582a702de006c0f782190836113a001c00300230764000400380060036a628000800700042c1807d00162cec00b8011001a173c00186990e4201aa001c00b002e2cec0a187db135225ac5ec8a37173a0284008800d14e2000c7e58025018e4ef2012c00b16760d1401240118002160c000800d0022011c1948053156e44847c88bb50fb5014e00581c3072605cc02987870a8e1b72029c00b03862d3c8e092e1220a4054017828b042e52ec6e2842a808f002c05a8b4f093e3d0c04940118016005c006866303ea000451b858314e22cec530807d01822a9455b803316ae00444d38b911ce210244d48bd91f962bc44b593ad1536422c34395a50272131427b4017801a00042c183db001500462c78424801b002c000832901f6014c00886990b3a08b439081771aee070c5a4800d008e04842a4846b005e2d3c16782c922461142008c0010b0601f4005801100020ca402980170df626a45ec842d00e60e5401280570ede37b4108405786421a844d38b9101021d92012c4ad004a02aa00bc00b01061724992801304ca151c3ea9105110e2d3c11284c71eee05bc66240118016014c216800100b6005c9c080731352004406d40538002160c0058b3b22422adc02987db2986015c090901480af002c59d912100a623443ed842d156e01f403994c3134e2e44a48862d0386000419483930dba4fa402b806d07da071c9df944a80af44843ed8ab70eca530a029c00b167644840508ab7146e2a3c20487db26c630044d489a70c6a18dc0298b9115e229c455280571535010619b80b28047008c0054017867a0442009c00b0462151c992400d80161c841d7400180fa32bc000800d2c350006005800d01520224000876f02ee107c058400d80260034054808900021f7c4d48bd900821cf43fd800b02ba1dbc51b8177083e005a020c7df13522f64020406b8326070c4d24041ac4a0102023c00b202a0f7434c872104220eba020c00b001a02a4044800102ee107c3ee89a90082))) (q (q (ReplayFast.packedGroup 6 0x143568013003200745ec8b9d149a29c48bc87ff0ff6067c7b7401d80261f744d38b910032547c31880050d3600049458a8f102e49c43cf90b88033004c21680190037006c5384019800a0004047842d00261f745fe80990051004e3ee89b310d626c46b088a5134e2e444d48bd9000a004c0018aa513d62934945801d22de0084845401380460014000873b0fba10b400c8d8123ce26c46b089a7172226a45ce8a8f041a004a011ca7100020014001803706d200fc85780d48043000c000807f02aa0ff415d843507420174090401da2de0584136802080371f744d48bd9173a00041b8858f0ffe319c6c08f6f15ae14dc04b4017935e25ec00189f113ce05b44f44005800a01f2006c58f15ad00260ae807f0d4200343da80ed011a379c0718421001100163ed89a9000a036a003c0070001004603f807100ca034406380cf0102003c24b84c718dd002e000807f016e002c07f86a306de011a002c001000a001e03f8b1a800b001400180071ce63a2c33e4007800e057439d8017000a001c00d8001000601fc008401b800a0004003807f00e21064701801d03920492008c7d700621a9c3548bbd023a02aa003c005000e39cca62867c800f1cec0088007002f005c5384007800e2adc008842d000a000c7458af9135225ac4d38b91135e219c48f8bd913d62a9405e8fd51c722a6c430892b15ba1a1c6c080c3140e556406e81db1bb2081465b84b50212165423285f48023000c00080050fb626a44d389b113662f645c88d6110d6004428e8023005619f2008c01b14e21f6c4d489b11ac2269c5c88bd9173a000439d807f00e22f743fd876f004e00441a8402780061fec55b842d13d62a3c542801280370014001801b0a3a2be44d489a7136226cc5ec8b911ac221ac19f8023949a000c4f58a8f156e0584136802122de2a92010c10f0089006e000807f00e235ac1b4876f06ce00bc008c01d049e55a4094904c800f0014001811d0a3a000403f867d23ce1dbc1d08123225231ec8d7809c800b000c0088005000e0084739801a804300140ae873b0046005e2c7800106e21f6c00b8bdd1af626a41de83bb173a2f6448f90550ff614dc013885f126e22bc837845f0041008e0088a70800f0004001807f00e20194070966b010100160028e73004600ea002c73b00460044001800106e227ac96a8a710fba26a44d38b9d17b2247c5c880070b1e415400b87ff0ff63dbc56b806307762adc29b802710be00e42038937115e2fdc002850f20dd001e011800325aa1f744d489a7172226bc4bd8bd90ff62f640008ab700562934a8f8a8f22f218dc31a8006802f1f6c4d48bd9002e1fea011c023013e000c2c140239ad60044538842d0046005e2c7800106e21f6c5ee8d7b135209cc29b8016804700043b780330e760044538842d00062adc4f585830fba26a44d389b1173a2e446b08351004500ce038806b05921a0a011ca8f150a004c65b401b80f63602008cd6b1ce60044000800300fe1f5c35386a9021a00540189271177a3f9c0594015818a042a008c011154a2a6c55b800303ea00042c187dd015e2ff4526805501d201d4547401183ea000c0008aa515362adc00892d5015e2932008c07f06d2031a001c00300f9003603f86a10f6a0b6c076400795362a943be8ace8007000403f801b000e1a64001870701620042003c01b000644840888ce48007000c00680072a3a3602003c0030002006c03f8e330231000e00080070036014c050876f000603244b4841f017e0052001c00319ca0004006800700361dbc01180530099000e000800d000e006c3b7802300a6028408880028047173c03f815d06ae0d141a8809101e601b451680a318f602e4080824b0b761b7423580d28037010c01980a10082008c02d8be50035010e0208023000e045c021804c80b70104011812a8083001c2e7800106ae057c000800d000e00ac060803b95a63602015c15d00fe1dbc08b8351049e01e409484908047001c006800100fe020c078833f214249c43098079016a028c8d78033022e02cc054818b028e25bc24987670ed2044c1c24007804600ec34c800d000201fc0038d6b0ff61c1c4df80e510c9001e006800101ea008c95e8ab700761dbc0648007002325a420f4007801a008c01d876f019254743ee89a71722001c01580108077008c006803b00822f94019403b8022008c00680f500021dbc08b8a8f023e1a8455b803b17ca54740d382450f3e1d9c15481788077004400380a100350046000802300fe50dc00680110ff6037c4df4033801a547404a401182ba0004003802300fe1dbc08b80330d4203e41ad809b1d7217f40e381590642024407593c500d1001e01d8007002100ee006803b2a3a069c3ee89a917b21fec000800d004600ec0d3807f0ede045c350904517ba0e8403791af23d231ea008c0830002004401fc36906ce028c036802e802300ec00080110046032c01f40478166050201fc08321420c741b484a68077008c006800100fe016c08380f7022a050c1d08bdc80671dbc02f81168047003405080bb004600cca8e803a80670334006815d156e008c05d8a8f008e00fc9808ac91352269c4d9820d173a2e44578886b17ee00ca066c023001a54740ae8ab701761f744d489a713662e745c88af110d6547c5388a8f001a389c31a80331499) (ReplayFast.packedGroup 4 0x140a1800d0e0e000403f8071018a034403280e9018e00540679271001e03ec25d8515268e144410c8292802f0004038800300fe022c040966b024d001e003800d80fa00340028ce500ce005c5389121000201fc00e87df196e353c4d483a10ede2e7404385130125005e00680050032005c890805119c9005e00680050e0e000c000807f002e036200cc00d000a1c1c000808f0096007a006c0c1000b01f4000800d02ba006c00c8003274e26a45ec87ff0742001403f812100ba009200dc019000601ec000800500fe1f5c0738049024100660028021003200340ae842d0035008600180050002023c006841901fa008474580e100e210b403f8371020a1f5c030869f01ce03bc04380a90fba00bc0278bfd0a5636048f38b5d151e09cc3168b790159008620c807100fe1a6c70180ec801b01f40068005003b2b4c00cc0010006023c745400d800a004c006401780e602140904013800201fca1b400d956e004c3ee89a7172226a45ec800500020dc49d183f1251610b40478019002e007453887ff0ff600340538096803b001400080130fba269c5c893a32516023c1f88019119a2a3c03f92710c2e00b40368035014a035c0738056803300040018071011e03f40448cf500320cfcb3580a906a1006607d8e3e80272adc39d87dd1352)) (q (ReplayFast.packedGroup 2 0x1fca1b8007000a050c0018009001e0052004c00d000201fc02c82c500e2234c48c4003800e00340008003001200447398adb2645001e0068013000e002c00acad302a1002e0058007001f019400b400b800e00140a1800f00160034001800100fe13d45c08da51fce053473f81990079002e005800c801f) (ReplayFast.packedGroup 0 0x1dc03e800100260032000c001034e0012000c00d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h107 h110 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3182 u46 46) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z4041,Z973,Z973⟩,Z1543,(R u110 Z2356 110)⟩,⟨⟨Z460,Z3382,Z460,Z460⟩,⟨(R u70 Z1097 70),(R (R Z4136 u56 56) u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,(R u110 Z2477 110)⟩,⟨⟨(R Z630 u69 69),Z3579,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1295 u58 58),Z1851,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z804 1),Z3803,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1453 u61 61),(R (R Z2034 u8 8) u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3246,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z993,Z4060,Z993,Z993⟩,Z1576,(R u110 Z2376 110)⟩,⟨⟨Z527,Z3433,Z527,Z527⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1733,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z676 70),Z3623,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u27 Z1345 27) u59 59),Z1892,Z2677⟩,⟨⟨Z849,Z3840,Z849,Z849⟩,Z1481,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2817⟩⟩,⟨⟨⟨Z368,Z3306,Z368,Z368⟩,⟨(R Z1027 u5 5),Z4091,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1620,(R u107 Z2409 107)⟩,⟨⟨Z562,Z3491,Z562,Z562⟩,(R (R Z1187 u8 8) u56 56),(R u107 Z1780 107),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3696,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1387,(R u70 Z1944 70),Z2704⟩,⟨⟨Z884,Z3877,Z884,Z884⟩,Z1500,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2850⟩⟩,⟨⟨⟨Z424,Z3328,Z424,Z424⟩,⟨(R u6 Z1060 6),(R (R Z4109 u56 56) u120 120),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1649 1),Z2432⟩,⟨⟨Z590,Z3545,Z590,Z590⟩,(R u57 (R u27 Z1232 27) 57),Z1827,Z2594⟩,⟨⟨Z758,Z3759,Z758,Z758⟩,Z1419,Z1979,Z2742⟩,⟨⟨(R u27 Z916 27),Z4023,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1522,Z2266,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,Z4045,Z978,Z978⟩,(R u27 Z1547 27),(R u110 Z2360 110)⟩,⟨⟨(R Z469 u66 66),Z3388,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1103 70),Z4140,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1707,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),Z3596,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1306,Z1866,Z2649⟩,⟨⟨(R u65 Z821 65),Z3816,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1457,(R (R Z2060 u72 72) u120 120),Z2786⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3259 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z997,Z4078,Z997,Z997⟩,(R Z1585 u91 91),(R u110 Z2380 110)⟩,⟨⟨Z533,Z3441,Z533,Z533⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1743 u66 66),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z688 7),Z3645,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1375,(R Z1902 u69 69),Z2687⟩,⟨⟨Z860,Z3859,Z860,Z860⟩,Z1485,(R u110 Z2154 110),Z2821⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3313,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,Z4096,Z1034,Z1034⟩,Z1628,(R u107 Z2413 107)⟩,⟨⟨Z566,Z3505,Z566,Z566⟩,Z1200,(R u107 Z1789 107),Z2571⟩,⟨⟨(R u71 Z727 71),Z3708,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1391,(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨(R Z894 u66 66),Z3881,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1508,(R u107 Z2253 107),(R Z2856 u120 120)⟩⟩,⟨⟨⟨Z434,Z3337,Z434,Z434⟩,⟨(R u6 Z1069 6),Z4115,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1661,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3550,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1251 121),Z1834,(R Z2616 u59 59)⟩,⟨⟨Z768,Z3775,Z768,Z768⟩,(R Z1423 u91 91),(R u71 Z1994 71),(R Z2750 u125 125)⟩,⟨⟨Z931,Z4027,Z931,Z931⟩,Z1528,Z2275,Z3097⟩⟩⟩,⟨⟨⟨⟨Z141,Z3211,Z141,Z141⟩,⟨Z984,Z4050,Z984,Z984⟩,(R u27 Z1553 27),(R u110 Z2365 110)⟩,⟨⟨(R u27 Z477 27),Z3415,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1116 7),Z4144,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,(R u57 Z2502 57)⟩,⟨⟨(R Z656 u46 46),Z3603,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1317 u122 122),Z1879,Z2656⟩,⟨⟨(R u65 Z830 65),Z3823,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,(R u57 Z2072 57),Z2797⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3291,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4083,Z1001,Z1001⟩,Z1608,Z2385⟩,⟨⟨(R Z552 u44 44),Z3456,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1155 71),Z4161,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,Z2545⟩,⟨⟨(R u7 Z697 7),Z3656,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1379 27),(R u6 Z1915 6),(R Z2694 u120 120)⟩,⟨⟨(R Z870 u2 2),Z3863,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1490,(R (R Z2167 u105 105) u122 122),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3317,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z4100,Z1041,Z1041⟩,Z1635,Z2418⟩,⟨⟨Z574,Z3512,Z574,Z574⟩,(R (R Z1215 u72 72) u120 120),Z1806,Z2580⟩,⟨⟨Z735,Z3715,Z735,Z735⟩,Z1395,(R u7 Z1965 7),Z2727⟩,⟨⟨Z898,Z3885,Z898,Z898⟩,Z1512,(R u107 Z2257 107),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3352,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1076 6),(R (R Z4119 u56 56) u120 120),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),(R u110 Z2462 110)⟩,⟨⟨Z613,Z3568,Z613,Z613⟩,(R Z1263 u91 91),Z1840,Z2623⟩,⟨⟨Z781,Z3782,Z781,Z781⟩,Z1428,(R u71 Z2002 71),Z2758⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4031,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1534,(R (R Z2299 u46 46) u61 61),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z989,Z4056,Z989,Z989⟩,Z1564,(R u110 Z2369 110)⟩,⟨⟨(R u107 Z504 107),Z3424,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1126 7),Z4148,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,(R u121 Z2516 121)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3615,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1321 u122 122),Z1884,Z2663⟩,⟨⟨(R u65 Z837 65),Z3833,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1477 u125 125),(R Z2086 u43 43),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3297,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z4087,Z1013,Z1013⟩,(R Z1613 u64 64),Z2396⟩,⟨⟨Z556,Z3479,Z556,Z556⟩,⟨Z1164,Z4165,Z1164,Z1164⟩,(R u107 Z1774 107),Z2553⟩,⟨⟨(R u7 Z704 7),Z3684,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1383 27),(R u70 Z1935 70),(R Z2699 u120 120)⟩,⟨⟨Z876,Z3873,Z876,Z876⟩,Z1494,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2845⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3321,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1051 u69 69),Z4105,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1639,Z2422⟩,⟨⟨Z578,Z3521,Z578,Z578⟩,(R u57 Z1225 57),(R Z1820 u44 44),(R Z2589 u122 122)⟩,⟨⟨Z749,Z3739,Z749,Z749⟩,Z1415,(R u7 Z1974 7),Z2733⟩,⟨⟨Z905,Z4018,Z905,Z905⟩,Z1517,Z2262,Z3052⟩⟩,⟨⟨⟨Z453,Z3375,Z453,Z453⟩,⟨(R u70 Z1089 70),Z4132,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,(R u110 Z2473 110)⟩,⟨⟨Z622,Z3574,Z622,Z622⟩,(R Z1291 u58 58),Z1847,Z2632⟩,⟨⟨(R Z791 u72 72),Z3787,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1449,Z2011,Z2762⟩,⟨⟨Z954,Z4036,Z954,Z954⟩,Z1538,(R u110 Z2306 110),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z975,Z4042,Z975,Z975⟩,Z1544,(R u110 Z2357 110)⟩,⟨⟨Z463,Z3384,Z463,Z463⟩,⟨(R u70 Z1099 70),Z4137,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,Z2486⟩,⟨⟨(R Z631 u69 69),Z3589,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1297,Z1852,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z806 1),Z3806,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1454 u61 61),(R (R Z2035 u8 8) u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3247,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z994,Z4061,Z994,Z994⟩,(R Z1581 u91 91),(R u110 Z2377 110)⟩,⟨⟨Z528,Z3434,Z528,Z528⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,(R u121 Z2528 121)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3639,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R (R u27 Z1346 27) u59 59),Z1895,Z2681⟩,⟨⟨Z854,Z3841,Z854,Z854⟩,Z1482,(R (R Z2141 u44 44) u58 58),Z2818⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3309,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1028 u5 5),Z4093,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1622,Z2410⟩,⟨⟨Z563,Z3495,Z563,Z563⟩,Z1190,(R u107 Z1783 107),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3697,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1388,(R u110 (R u70 Z1946 70) 110),Z2706⟩,⟨⟨Z886,Z3878,Z886,Z886⟩,Z1502,(R u107 Z2250 107),(R Z2853 u120 120)⟩⟩,⟨⟨⟨Z425,Z3331,Z425,Z425⟩,⟨(R u6 Z1063 6),Z4111,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1650 1),Z2435⟩,⟨⟨Z596,Z3546,Z596,Z596⟩,(R u57 Z1234 57),Z1828,Z2601⟩,⟨⟨(R Z760 u8 8),Z3760,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1420,(R u71 Z1988 71),Z2745⟩,⟨⟨(R Z921 u3 3),Z4024,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1523,Z2267,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u110 Z3200 110),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z4046,Z979,Z979⟩,Z1549,(R u110 Z2361 110)⟩,⟨⟨(R Z472 u66 66),Z3390,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1105,Z4141,Z1105,Z1105⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z644 6),Z3598,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1307,Z1869,Z2650⟩,⟨⟨(R u65 Z824 65),Z3817,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1460,(R (R Z2061 u72 72) u120 120),Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3260 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z4079,Z998,Z998⟩,(R Z1586 u91 91),(R u110 Z2381 110)⟩,⟨⟨Z538,Z3443,Z538,Z538⟩,⟨(R u71 Z1150 71),(R (R Z4158 u56 56) u120 120),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1744 u66 66),Z2537⟩,⟨⟨(R u7 Z691 7),Z3651,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1376 27),Z1905,Z2688⟩,⟨⟨Z863,Z3860,Z863,Z863⟩,Z1486,(R u110 Z2156 110),Z2823⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z3314 u120 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4097,Z1035,Z1035⟩,Z1629,(R u107 Z2414 107)⟩,⟨⟨Z567,Z3508,Z567,Z567⟩,(R (R Z1212 u72 72) u120 120),(R Z1795 u67 67),Z2574⟩,⟨⟨(R u71 Z729 71),Z3710,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1392,(R u110 (R u70 Z1951 70) 110),(R Z2722 u61 61)⟩,⟨⟨(R Z895 u66 66),Z3882,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1509,(R u107 Z2254 107),(R Z2857 u120 120)⟩⟩,⟨⟨⟨Z437,Z3339,Z437,Z437⟩,⟨(R u6 Z1071 6),Z4116,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z609,Z3563,Z609,Z609⟩,(R u121 Z1252 121),Z1835,(R Z2618 u59 59)⟩,⟨⟨Z771,Z3776,Z771,Z771⟩,(R Z1424 u91 91),(R u71 Z1997 71),(R Z2751 u125 125)⟩,⟨⟨Z937,(R (R Z4028 u56 56) u120 120),Z937,Z937⟩,Z1531,Z2276,Z3098⟩⟩⟩,⟨⟨⟨⟨Z161,Z3231,Z161,Z161⟩,⟨Z985,Z4051,Z985,Z985⟩,Z1558,(R u110 Z2366 110)⟩,⟨⟨(R u27 Z480 27),Z3417,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1118 7),Z4145,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z661 70),Z3611,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1318 u122 122),Z1880,Z2657⟩,⟨⟨(R u65 Z832 65),Z3824,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,(R u57 Z2074 57),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3293,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z4084,Z1002,Z1002⟩,(R Z1609 u64 64),Z2386⟩,⟨⟨(R Z553 u44 44),Z3469,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1156 71),(R (R Z4162 u56 56) u120 120),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1752,Z2547⟩,⟨⟨(R u7 Z700 7),Z3661,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1380 27),(R u6 Z1918 6),(R Z2695 u120 120)⟩,⟨⟨Z872,Z3864,Z872,Z872⟩,Z1491,(R u107 Z2201 107),(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3318,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1043,Z4101,Z1043,Z1043⟩,Z1636,(R u107 Z2419 107)⟩,⟨⟨Z575,Z3515,Z575,Z575⟩,Z1216,Z1811,Z2583⟩,⟨⟨Z739,Z3733,Z739,Z739⟩,Z1412,(R u7 Z1967 7),Z2729⟩,⟨⟨(R u27 Z900 27),Z3886,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1513,(R u107 Z2258 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z448,Z3353,Z448,Z448⟩,⟨(R u6 Z1077 6),Z4120,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1682 65),(R u110 Z2463 110)⟩,⟨⟨Z616,Z3569,Z616,Z616⟩,Z1269,Z1841,Z2626⟩,⟨⟨Z784,Z3783,Z784,Z784⟩,Z1431,(R u71 Z2003 71),Z2759⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4032,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u27 Z1535 27),(R (R Z2300 u46 46) u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3236 u59 59) u64 64),Z187,Z187⟩,⟨Z990,Z4057,Z990,Z990⟩,Z1569,(R u110 Z2371 110)⟩,⟨⟨(R u107 Z507 107),Z3425,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u7 Z1127 7),(R (R Z4149 u56 56) u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z670 70),Z3616,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1339 27),Z1886,Z2667⟩,⟨⟨Z840,Z3835,Z840,Z840⟩,(R Z1478 u125 125),Z2117,Z2804⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3300,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z4088,Z1019,Z1019⟩,Z1614,Z2398⟩,⟨⟨Z557,Z3486,Z557,Z557⟩,⟨Z1168,Z4166,Z1168,Z1168⟩,Z1775,Z2554⟩,⟨⟨(R u7 Z706 7),Z3689,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1384 27),(R u70 Z1938 70),Z2700⟩,⟨⟨Z878,Z3874,Z878,Z878⟩,Z1496,(R u107 (R Z2218 u105 105) 107),Z2846⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3323,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1053 u69 69),Z4106,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,Z2424⟩,⟨⟨Z579,Z3522,Z579,Z579⟩,(R u57 Z1226 57),(R Z1823 u44 44),(R Z2591 u122 122)⟩,⟨⟨Z751,Z3756,Z751,Z751⟩,Z1416,(R u7 Z1976 7),Z2736⟩,⟨⟨(R u27 Z907 27),Z4019,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1518,Z2263,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z454,Z3376,Z454,Z454⟩,⟨(R u70 Z1091 70),Z4133,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1695,(R u110 Z2474 110)⟩,⟨⟨Z625,Z3575,Z625,Z625⟩,(R Z1292 u58 58),Z1848,Z2639⟩,⟨⟨Z792,Z3789,Z792,Z792⟩,(R Z1450 u61 61),Z2013,Z2770⟩,⟨⟨Z963,Z4037,Z963,Z963⟩,(R u27 Z1539 27),(R u110 Z2311 110),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,Z4043,Z976,Z976⟩,(R u27 Z1545 27),(R u110 Z2358 110)⟩,⟨⟨Z466,Z3385,Z466,Z466⟩,⟨(R u70 Z1100 70),Z4138,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,Z2488⟩,⟨⟨Z633,Z3591,Z633,Z633⟩,Z1298,Z1854,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z811 1),Z3810,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1455,Z2038,Z2784⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3257,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z4062,Z995,Z995⟩,(R Z1582 u91 91),(R u110 Z2378 110)⟩,⟨⟨Z529,Z3437,Z529,Z529⟩,⟨(R u71 Z1144 71),(R (R Z4154 u56 56) u120 120),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1741 u66 66),(R u121 Z2529 121)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3641,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R (R u27 Z1347 27) u59 59),(R Z1900 u69 69),Z2682⟩,⟨⟨Z856,Z3854,Z856,Z856⟩,Z1483,(R (R Z2142 u46 46) u58 58),Z2819⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3311 u120 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1031,Z4094,Z1031,Z1031⟩,Z1623,Z2411⟩,⟨⟨Z564,Z3500,Z564,Z564⟩,Z1191,Z1784,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3703,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1389,(R u70 Z1947 70),Z2713⟩,⟨⟨Z889,Z3879,Z889,Z889⟩,Z1505,(R u107 Z2251 107),(R Z2854 u120 120)⟩⟩,⟨⟨⟨Z431,Z3333,Z431,Z431⟩,⟨(R u6 Z1065 6),Z4112,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2444⟩,⟨⟨Z599,Z3547,Z599,Z599⟩,(R u57 Z1235 57),Z1829,Z2607⟩,⟨⟨(R Z761 u8 8),Z3762,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1421,(R u71 Z1991 71),(R Z2747 u125 125)⟩,⟨⟨Z925,Z4025,Z925,Z925⟩,Z1525,Z2268,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u110 Z3204 110),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,Z4047,Z980,Z980⟩,Z1550,(R u110 Z2362 110)⟩,⟨⟨(R Z473 u66 66),Z3412,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1110,Z4142,Z1110,Z1110⟩,(R Z1715 u2 2),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),Z3599,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1309,(R Z1874 u5 5),Z2651⟩,⟨⟨(R u65 Z826 65),Z3818,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,(R (R Z2063 u72 72) u120 120),Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3261 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z4081,Z999,Z999⟩,Z1587,Z2382⟩,⟨⟨(R Z550 u44 44),Z3445,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1152 71),Z4159,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1745 u66 66),Z2541⟩,⟨⟨(R u7 Z694 7),Z3653,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1377 27),(R u6 Z1909 6),Z2689⟩,⟨⟨(R Z866 u2 2),Z3861,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1487,Z2158,Z2824⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z3315 u120 120),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1037,(R (R Z4098 u56 56) u120 120),Z1037,Z1037⟩,Z1633,(R u107 Z2415 107)⟩,⟨⟨Z568,Z3509,Z568,Z568⟩,(R (R Z1213 u72 72) u120 120),Z1799,Z2577⟩,⟨⟨(R u71 Z730 71),Z3712,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1393,Z1958,(R Z2725 u61 61)⟩,⟨⟨(R Z896 u66 66),Z3883,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1510,(R u107 Z2255 107),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z440,Z3341,Z440,Z440⟩,⟨(R u6 Z1073 6),Z4117,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z610,Z3564,Z610,Z610⟩,(R u121 Z1260 121),Z1837,(R Z2619 u59 59)⟩,⟨⟨Z775,Z3778,Z775,Z775⟩,(R Z1425 u91 91),(R u71 Z1999 71),(R Z2752 u125 125)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4029,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1532,Z2289,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z986,Z4052,Z986,Z986⟩,Z1562,(R u110 Z2367 110)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3418,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u7 Z1120 7),Z4146,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z664 70),Z3613,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1319 u122 122),Z1881,Z2661⟩,⟨⟨(R u65 Z834 65),Z3825,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1475,(R u57 Z2081 57),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3294,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z4085,Z1003,Z1003⟩,(R Z1610 u64 64),Z2390⟩,⟨⟨Z554,Z3470,Z554,Z554⟩,⟨Z1158,(R (R Z4163 u56 56) u120 120),Z1158,Z1158⟩,(R (R Z1768 u3 3) u43 43),Z2548⟩,⟨⟨(R u7 Z701 7),Z3663,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1381 27),(R u6 Z1921 6),(R Z2696 u120 120)⟩,⟨⟨Z873,Z3866,Z873,Z873⟩,Z1492,(R u107 Z2203 107),Z2843⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3319,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z4102,Z1045,Z1045⟩,Z1637,(R u107 Z2420 107)⟩,⟨⟨Z576,Z3517,Z576,Z576⟩,(R u57 (R u27 Z1220 27) 57),Z1812,Z2586⟩,⟨⟨Z745,Z3735,Z745,Z745⟩,Z1413,(R u7 Z1968 7),Z2730⟩,⟨⟨Z902,Z4015,Z902,Z902⟩,Z1514,(R u107 Z2259 107),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z450,Z3372,Z450,Z450⟩,⟨Z1079,Z4121,Z1079,Z1079⟩,(R u65 Z1685 65),(R u110 Z2464 110)⟩,⟨⟨Z618,Z3570,Z618,Z618⟩,Z1275,Z1845,Z2627⟩,⟨⟨(R Z787 u72 72),Z3784,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1434,(R u71 Z2004 71),Z2760⟩,⟨⟨Z951,Z4034,Z951,Z951⟩,Z1536,(R (R Z2301 u46 46) u61 61),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3237 u59 59) u61 61),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z991,Z4058,Z991,Z991⟩,Z1570,(R u110 Z2372 110)⟩,⟨⟨(R u107 Z513 107),Z3427,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1730,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z673 70),Z3619,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1343 27),Z1889,Z2675⟩,⟨⟨Z845,Z3837,Z845,Z845⟩,(R Z1479 u125 125),Z2126,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3302,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z4089,Z1022,Z1022⟩,Z1617,(R Z2404 u43 43)⟩,⟨⟨Z560,Z3488,Z560,Z560⟩,⟨Z1174,Z4167,Z1174,Z1174⟩,(R u107 Z1777 107),Z2557⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1385 27),(R u110 (R u70 Z1940 70) 110),Z2701⟩,⟨⟨Z880,Z3875,Z880,Z880⟩,Z1497,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2847⟩⟩,⟨⟨⟨Z421,Z3325,Z421,Z421⟩,⟨(R Z1056 u69 69),Z4107,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1644 1),(R u107 Z2425 107)⟩,⟨⟨Z580,Z3524,Z580,Z580⟩,(R u57 (R u27 Z1229 27) 57),(R Z1824 u44 44),(R Z2592 u122 122)⟩,⟨⟨Z752,Z3757,Z752,Z752⟩,Z1417,(R u7 Z1977 7),Z2738⟩,⟨⟨(R u27 Z909 27),Z4020,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1519,Z2264,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z457,Z3378,Z457,Z457⟩,⟨(R u70 Z1093 70),Z4134,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,(R u110 Z2475 110)⟩,⟨⟨(R Z627 u69 69),Z3577,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1293 u58 58),Z1849,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z795 1),Z3791,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1451 u61 61),Z2016,Z2771⟩,⟨⟨Z964,Z4039,Z964,Z964⟩,(R u27 Z1540 27),Z2317,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u110 Z3198 110),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z977,(R (R Z4044 u56 56) u120 120),Z977,Z977⟩,(R u27 Z1546 27),(R u110 Z2359 110)⟩,⟨⟨(R Z468 u66 66),Z3386,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1102 70),Z4139,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1705,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3593,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1303,Z1860,Z2647⟩,⟨⟨Z814,Z3811,Z814,Z814⟩,Z1456,Z2048,Z2785⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3258 u123 123) u125 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z996,Z4077,Z996,Z996⟩,(R Z1583 u91 91),(R u110 Z2379 110)⟩,⟨⟨Z532,Z3439,Z532,Z532⟩,⟨(R u71 Z1146 71),Z4156,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1742 u66 66),(R u121 Z2531 121)⟩,⟨⟨Z686,Z3644,Z686,Z686⟩,(R (R u27 Z1348 27) u59 59),(R Z1901 u69 69),Z2683⟩,⟨⟨Z858,Z3858,Z858,Z858⟩,Z1484,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2820⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z3312 u120 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z4095,Z1032,Z1032⟩,Z1626,Z2412⟩,⟨⟨Z565,Z3501,Z565,Z565⟩,Z1194,(R u107 Z1786 107),Z2570⟩,⟨⟨(R u71 Z726 71),Z3707,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1390,(R u110 (R u70 Z1949 70) 110),Z2716⟩,⟨⟨(R Z892 u66 66),Z3880,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1506,(R u107 Z2252 107),(R Z2855 u120 120)⟩⟩,⟨⟨⟨Z433,Z3335,Z433,Z433⟩,⟨(R u6 Z1067 6),Z4114,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3548,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1249 121),Z1833,(R Z2615 u59 59)⟩,⟨⟨(R Z763 u8 8),Z3763,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1422 u91 91),(R u71 Z1993 71),(R Z2748 u125 125)⟩,⟨⟨Z928,Z4026,Z928,Z928⟩,Z1526,Z2269,Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3206 u122 122) u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z981,Z4049,Z981,Z981⟩,(R u27 Z1552 27),(R u110 Z2363 110)⟩,⟨⟨Z474,Z3413,Z474,Z474⟩,⟨(R u7 Z1113 7),(R (R Z4143 u56 56) u120 120),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1716 u2 2),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1312,(R Z1875 u5 5),Z2655⟩,⟨⟨(R u65 Z828 65),Z3821,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,(R u57 Z2070 57),Z2796⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3263 u123 123) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1000,Z4082,Z1000,Z1000⟩,Z1589,Z2384⟩,⟨⟨(R Z551 u44 44),Z3446,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1153 71),Z4160,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2542⟩,⟨⟨(R u7 Z695 7),Z3654,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1378 27),(R u6 Z1912 6),Z2693⟩,⟨⟨(R Z868 u2 2),Z3862,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1488,(R u110 Z2161 110),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3316 u120 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z4099,Z1039,Z1039⟩,Z1634,Z2416⟩,⟨⟨Z569,Z3510,Z569,Z569⟩,(R (R Z1214 u72 72) u120 120),Z1800,Z2579⟩,⟨⟨(R u71 Z732 71),Z3713,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1394,(R u7 Z1962 7),(R Z2726 u61 61)⟩,⟨⟨(R Z897 u66 66),Z3884,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1511,(R u107 Z2256 107),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3351,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1074 6),Z4118,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1676 65),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z612,Z3566,Z612,Z612⟩,(R u121 Z1261 121),Z1839,(R Z2620 u59 59)⟩,⟨⟨Z777,Z3780,Z777,Z777⟩,(R Z1426 u91 91),(R u71 Z2000 71),Z2753⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4030,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1533,(R (R Z2297 u46 46) u61 61),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z987,Z4055,Z987,Z987⟩,Z1563,(R u110 Z2368 110)⟩,⟨⟨Z501,Z3422,Z501,Z501⟩,⟨(R u7 Z1122 7),Z4147,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z667 70),Z3614,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1320 u122 122),Z1883,Z2662⟩,⟨⟨(R u65 Z835 65),Z3830,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1476 u125 125),(R u57 Z2083 57),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3296,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1004,(R (R Z4086 u56 56) u120 120),Z1004,Z1004⟩,(R Z1612 u64 64),Z2392⟩,⟨⟨Z555,Z3472,Z555,Z555⟩,⟨Z1163,(R (R Z4164 u56 56) u120 120),Z1163,Z1163⟩,Z1773,Z2551⟩,⟨⟨(R u7 Z703 7),Z3670,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1382 27),(R u6 Z1924 6),(R Z2698 u120 120)⟩,⟨⟨Z875,Z3868,Z875,Z875⟩,Z1493,(R u107 Z2214 107),Z2844⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3320,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1048,Z4104,Z1048,Z1048⟩,Z1638,(R u107 Z2421 107)⟩,⟨⟨Z577,Z3519,Z577,Z577⟩,(R u57 Z1223 57),Z1815,(R Z2588 u122 122)⟩,⟨⟨Z746,Z3737,Z746,Z746⟩,Z1414,(R u7 Z1973 7),Z2732⟩,⟨⟨(R u27 Z903 27),Z4016,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1516,Z2261,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z451,Z3373,Z451,Z451⟩,⟨(R u70 Z1086 70),Z4122,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1687 u105 105),Z2469⟩,⟨⟨Z619,Z3572,Z619,Z619⟩,Z1277,Z1846,Z2630⟩,⟨⟨(R Z789 u72 72),Z3786,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1436,Z2005,Z2761⟩,⟨⟨Z952,Z4035,Z952,Z952⟩,Z1537,(R u110 Z2304 110),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3245,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z992,(R (R Z4059 u56 56) u120 120),Z992,Z992⟩,Z1575,(R u110 Z2374 110)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3432,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,(R u121 Z2523 121)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3620,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R (R u27 Z1344 27) u59 59),Z1890,Z2676⟩,⟨⟨Z847,Z3839,Z847,Z847⟩,(R Z1480 u125 125),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2806⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3303,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1025 u5 5),Z4090,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1619,(R Z2408 u43 43)⟩,⟨⟨Z561,Z3489,Z561,Z561⟩,(R (R Z1186 u8 8) u56 56),Z1778,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3691,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1386,(R u70 Z1941 70),Z2703⟩,⟨⟨Z882,Z3876,Z882,Z882⟩,Z1499,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2849⟩⟩,⟨⟨⟨Z422,Z3327,Z422,Z422⟩,⟨Z1057,Z4108,Z1057,Z1057⟩,(R u1 Z1647 1),(R u107 Z2427 107)⟩,⟨⟨Z587,Z3534,Z587,Z587⟩,(R u57 (R u27 Z1231 27) 57),(R Z1825 u44 44),(R Z2593 u122 122)⟩,⟨⟨Z755,Z3758,Z755,Z755⟩,Z1418,(R u7 Z1978 7),Z2739⟩,⟨⟨(R u27 Z913 27),Z4021,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1520,Z2265,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z459,Z3380,Z459,Z459⟩,⟨(R u70 Z1095 70),Z4135,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,(R u110 Z2476 110)⟩,⟨⟨(R Z628 u69 69),Z3578,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1294 u58 58),Z1850,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3792,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1452 u61 61),Z2022,(R Z2776 u56 56)⟩,⟨⟨Z972,Z4040,Z972,Z972⟩,(R u27 Z1541 27),(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
