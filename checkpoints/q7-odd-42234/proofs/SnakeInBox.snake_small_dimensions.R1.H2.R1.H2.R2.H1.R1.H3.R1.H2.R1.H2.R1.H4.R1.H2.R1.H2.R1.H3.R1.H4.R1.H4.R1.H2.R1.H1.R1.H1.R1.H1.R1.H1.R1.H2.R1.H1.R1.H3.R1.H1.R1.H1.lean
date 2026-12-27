import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2441057 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 136351522422836) (lf 548883) (lf 548883)) (lf 11879702699) (lf 5704933443) (lf 16040911023)) (node (node (lf 47830836387863) (lf 138555109113976) (lf 47830836387863) (lf 47830836387863)) (lf 3691421721) (lf 67626341212251) (lf 140754468831420)) (node (lf 14832607389) (lf 4228341815) (lf 1144036915530088606) (lf 3309861)) (node (lf 10846928735012546469922) (lf 127008023109831) (lf 136904835899561) (lf 3441009))) (node (node (node (lf 385055) (lf 119859250413626) (lf 385055) (lf 385055)) (lf 132503030849705) (lf 1744981) (lf 141303419347177)) (node (lf 1253401) (lf 991257) (lf 122610245001371) (lf 140754602934462)) (node (lf 12819095703) (lf 140200551866543) (lf 128108474179749) (lf 3408193)) (node (lf 92919941079177) (lf 13893198019) (lf 15973564586) (lf 3219847))) (node (node (node (lf 10403094675) (lf 139652204838996) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 121510330671253) (lf 811059)) (node (lf 10404368998033204142098) (lf 105015911211163) (lf 12839492372788972978204) (lf 3350935)) (node (lf 11476967587) (lf 14161584323) (lf 130857454854310) (lf 3408215)) (node (lf 102816082649251) (lf 14027432133) (lf 15906676941) (lf 102264782405656))) (node (node (node (lf 10182981046451145187346) (lf 1966192) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 99517749035156) (lf 118211661586583) (lf 8523833435)) (node (lf 1946378261) (lf 8389107741) (lf 52232909938719) (lf 3244303)) (node (lf 125905692565667) (lf 125908377247941) (lf 62129454227497) (lf 3424613)) (node (lf 15906218155) (lf 13893198023) (lf 69826572574799) (lf 119858042454056)))) (node (node (node (node (lf 1597587) (lf 116560447045686) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 5839151123) (lf 140203773452463)) (node (lf 10256632915856673923090) (lf 991287) (lf 104575551798932480008470554) (lf 69826438225983)) (node (lf 4228112411) (lf 8523341879) (lf 6778806339) (lf 3195179)) (node (lf 127005338443943) (lf 126458200178887) (lf 1080992019110461608) (lf 3391859))) (node (node (node (lf 1695903) (lf 131953878499386) (lf 1695903) (lf 1695903)) (lf 131953275027624) (lf 1531274456545771540) (lf 141303419314385)) (node (lf 119307817394313) (lf 94905178124558541550665770) (lf 999920078253801626) (lf 141304358969585)) (node (lf 1297054836638056472) (lf 860289795624386718) (lf 129757741613220) (lf 3490115)) (node (lf 128104447385737) (lf 1679437) (lf 62129722662957) (lf 3441021))) (node (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 972894631594852500) (lf 1720498)) (node (lf 120407060603027) (lf 855787295844155546) (lf 139103053766861) (lf 3514795)) (node (lf 12013887651) (lf 945866985711370435) (lf 62129454243941) (lf 3359067)) (node (lf 837765199746654370) (lf 15906480325) (lf 139104396091621) (lf 1245208))) (node (node (node (lf 99516339626131) (lf 126459138850916) (lf 99516339626131) (lf 99516339626131)) (lf 30239992635415) (lf 972895731106496662) (lf 68727732019261)) (node (lf 4093878293) (lf 103916399665309) (lf 69825364418591) (lf 3522835)) (node (lf 125906229469349) (lf 1026937276964839618) (lf 8121098345) (lf 3424615)) (node (lf 12684992677) (lf 16040714439) (lf 13503521126143398363182) (lf 131952670539816)))) (node (node (node (node (lf 1245321) (lf 125356540198966) (lf 1245321) (lf 1245321)) (lf 16040452263) (lf 14295916739) (lf 13577312605488510992464)) (node (lf 118208171548823) (lf 434217) (lf 104576584825607806998102042) (lf 1720444884026638398)) (node (lf 6375858207) (lf 69823216705591) (lf 1876069) (lf 3375413)) (node (lf 127005875298467) (lf 1663051) (lf 16040960203) (lf 3252619))) (node (node (node (lf 1812111379) (lf 117661971955796) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 119311307530437) (lf 8892402629997261095088)) (node (lf 972861642219094152) (lf 94905178124557991190806554) (lf 51133398294605) (lf 141304291852528)) (node (lf 1335331) (lf 1144019320927797406) (lf 13208364209916567371846) (lf 3342675)) (node (lf 1044931881915957384) (lf 7315529805) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 7748434236364146507923) (lf 139652339056726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 1540282755446358086) (lf 140754200363224)) (node (lf 120409073901723) (lf 4094124085) (lf 1135028616763703500) (lf 3178765)) (node (lf 55528357437477) (lf 55531042021443) (lf 66528037642343) (lf 3342685)) (node (lf 4094042157) (lf 7449747535) (lf 139104396091565) (lf 136349643374616))) (node (node (node (lf 117108525703317) (lf 139653278580836) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 119311441764505) (lf 14020088513050138345532)) (node (lf 10537361557) (lf 139100905971885) (lf 140202699612375) (lf 3277079)) (node (lf 1026919682362613922) (lf 5839118407) (lf 132506789404901) (lf 3244397)) (node (lf 1433647) (lf 7583965263) (lf 16175194287) (lf 100067638165556)))) (node (node (node (node (lf 1417373) (lf 138550679928886) (lf 1417373) (lf 1417373)) (lf 7583703087) (lf 14430134419) (lf 141303419363565)) (node (lf 118209782210711) (lf 8120606761) (lf 121510733439179) (lf 141304358756543)) (node (lf 14966595743) (lf 69823216672799) (lf 13134550210374361710628) (lf 3391803)) (node (lf 1035927981531660455) (lf 120410282221763) (lf 15973843146) (lf 3449251))) (node (node (node (lf 3422773267) (lf 126458065109076) (lf 3422773267) (lf 3422773267)) (lf 3691405331) (lf 117112149942421) (lf 1007715)) (node (lf 32437539397651) (lf 103916399648923) (lf 68725718605853) (lf 3195139)) (node (lf 3422871587) (lf 5570601027) (lf 131407277777095) (lf 3473749)) (node (lf 11745468587) (lf 14027432139) (lf 16980517101) (lf 3539327))) (node (node (node (lf 46732801122323) (lf 138553095848026) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 119311441748167) (lf 140754200363224)) (node (lf 981886983952629915) (lf 68723570860061) (lf 1135028616360984732) (lf 3293453)) (node (lf 95119098552483) (lf 55531042086981) (lf 66527500754985) (lf 3342687)) (node (lf 90673421238059478307651620) (lf 7449862223) (lf 1957999) (lf 100066832859176))) (node (node (node (lf 954848893111279762) (lf 139653412798566) (lf 954848893111279762) (lf 954848893111279762)) (lf 104465886920854) (lf 119311374647448) (lf 141304224653501)) (node (lf 12684894365) (lf 1135011022429913244) (lf 140202699579599) (lf 3277083)) (node (lf 56628003282983) (lf 56630687948871) (lf 132506789404841) (lf 3285391)) (node (lf 7449468971) (lf 16107839692) (lf 140203907735759) (lf 1474612))))) (node (node (node (node (node (lf 548899) (lf 138550545711156) (lf 548899) (lf 548899)) (lf 11879702695) (lf 5704933395) (lf 17114718415)) (node (node (lf 47832447000599) (lf 139654620758136) (lf 47832447000599) (lf 47832447000599)) (lf 8120623157) (lf 52233044189211) (lf 140754468700348)) (node (lf 8117414157133615939732) (lf 4228341807) (lf 1144036915530023070) (lf 3211559)) (node (lf 100616656707747) (lf 117661570228418) (lf 136905372803241) (lf 3457393))) (node (node (node (lf 647199) (lf 1523770) (lf 647199) (lf 647199)) (lf 132503030833321) (lf 51132995625029) (lf 132507057856721)) (node (lf 119307280507029) (lf 8120508441) (lf 120410684874907) (lf 140203706269886)) (node (lf 14966579351) (lf 140200551866527) (lf 129757943210180) (lf 3522881)) (node (lf 128104447402149) (lf 14698537163) (lf 1941613) (lf 3375485))) (node (node (node (lf 12013707411) (lf 119861129461846) (lf 12013707411) (lf 12013707411)) (lf 12148170915) (lf 990910679573217476) (lf 679987)) (node (lf 102815008792731) (lf 102816351084699) (lf 121510733455565) (lf 3416479)) (node (lf 12013838499) (lf 13624729795) (lf 127558852591782) (lf 3424599)) (node (lf 11745452195) (lf 14832771277) (lf 15906676909) (lf 116558433779736))) (node (node (node (lf 86321931657363) (lf 2031736) (lf 86321931657363) (lf 86321931657363)) (lf 846776247694688404) (lf 122609976533143) (lf 8523833403)) (node (lf 4093878299) (lf 68723570810925) (lf 69825364451407) (lf 3260687)) (node (lf 125906229436579) (lf 116561924366530) (lf 8121032805) (lf 3457381)) (node (lf 11879686309) (lf 14966972619) (lf 69826572574767) (lf 1376296)))) (node (node (node (node (lf 1597603) (lf 117659958689846) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 102157552558725185994768402) (lf 9372026984762097385646)) (node (lf 100615582834835) (lf 3691323417) (lf 104576584825608357357961242) (lf 1720444884832075870)) (node (lf 6375596059) (lf 8523341871) (lf 6778806307) (lf 3244331)) (node (lf 127005875314855) (lf 5436399685) (lf 1117020816129425576) (lf 3424627))) (node (node (node (lf 1695919) (lf 136351925076026) (lf 1695919) (lf 1695919)) (lf 1466419) (lf 1531270608053633044) (lf 141303419314353)) (node (lf 720660063086346376) (lf 94905178124558541550665754) (lf 990912328639266970) (lf 141304224751857)) (node (lf 88521357631641) (lf 1144019321196298414) (lf 1892455) (lf 3457353)) (node (lf 792726454291169416) (lf 7315497035) (lf 68727060930637) (lf 3473789))) (node (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 990909030104334484) (lf 2039929)) (node (lf 120409073885339) (lf 846779546229620890) (lf 139103053766813) (lf 3547567)) (node (lf 801734203301724323) (lf 1613893) (lf 66527500755045) (lf 3391835)) (node (lf 1417261) (lf 15906611405) (lf 132507057823949) (lf 125354526933016))) (node (node (node (lf 117108525670547) (lf 131956697071716) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 999917878962077846) (lf 1711436586065690716)) (node (lf 6241361941) (lf 139100906021045) (lf 12913148743045081579550) (lf 3178773)) (node (lf 125906229502117) (lf 125358554316997) (lf 66528037642281) (lf 3457383)) (node (lf 15906218149) (lf 16040845519) (lf 16175194343) (lf 136350717116456)))) (node (node (node (node (lf 1376393) (lf 126456051843126) (lf 1376393) (lf 1376393)) (lf 16040583343) (lf 14295916691) (lf 13577312605488510992432)) (node (lf 118209782161559) (lf 434201) (lf 122610379350227) (lf 14093884496544365527102)) (node (lf 10805829787) (lf 69823216705583) (lf 59930162520133) (lf 3391797)) (node (lf 127005875364007) (lf 1486230763086635074) (lf 16040960171) (lf 3375481))) (node (node (node (lf 1812127763) (lf 119860995244116) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 119311307530389) (lf 9445818464107209818288)) (node (lf 972865490711134344) (lf 105016045559979) (lf 68725718605909) (lf 141304157634800)) (node (lf 2617548835) (lf 4228358193) (lf 13208364209916567371814) (lf 3375445)) (node (lf 1044931881915941000) (lf 6241755205) (lf 13429734148748914294828) (lf 3408255))) (node (node (node (lf 1220629) (lf 1785946) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 1540282755446358038) (lf 17181909224)) (node (lf 120409073868947) (lf 8389107771) (lf 995415378645057692) (lf 3195149)) (node (lf 55528894341157) (lf 5704884293) (lf 7584161895) (lf 3162463)) (node (lf 4094009381) (lf 6375989323) (lf 139104127590605) (lf 138548666662936))) (node (node (node (lf 117110136316053) (lf 131956831289446) (lf 117110136316053) (lf 117110136316053)) (lf 104465887019174) (lf 136903762043033) (lf 14020088513050138345532)) (node (lf 12684861595) (lf 139100905971869) (lf 122610245099679) (lf 3162395)) (node (lf 1026919682631049378) (lf 6912860231) (lf 136904835916005) (lf 3309933)) (node (lf 3288719399) (lf 7583965261) (lf 140203907735783) (lf 102266661453876)))) (node (node (node (node (lf 1679517) (lf 139650191573046) (lf 1679517) (lf 1679517)) (lf 7583703085) (lf 14698569923) (lf 141303419363561)) (node (lf 819742003801809042) (lf 8120606745) (lf 121510733373595) (lf 140203773386943)) (node (lf 10671579287) (lf 105015911309487) (lf 13134568226422339960868) (lf 3440955)) (node (lf 1035927981531652258) (lf 13758980291) (lf 15973843114) (lf 3473785))) (node (node (node (lf 5570256915) (lf 131955623329876) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 121510599237829) (lf 1007699)) (node (lf 50031738724379) (lf 103916399583387) (lf 68725718556749) (lf 3219847)) (node (lf 3422904355) (lf 97322144410151951708749891) (lf 131407277777063) (lf 3490133)) (node (lf 102815948431523) (lf 13758980293) (lf 16175177933) (lf 92369177608216))) (node (node (node (lf 46732801155093) (lf 139652607492186) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 119311441748119) (lf 8523849851)) (node (lf 981886983818403986) (lf 4094074925) (lf 1826911) (lf 3326221)) (node (lf 99517145063587) (lf 117111747289283) (lf 7047274537) (lf 3514795)) (node (lf 11879686315) (lf 14027448523) (lf 69826572574823) (lf 102265856147496))) (node (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 855784546461073558) (lf 136354006220952) (lf 141304224522429)) (node (lf 14832378013) (lf 1135011022429847708) (lf 140202699579551) (lf 3178785)) (node (lf 56628540153895) (lf 118211393151171) (lf 136904835915945) (lf 3342703)) (node (lf 4228243495) (lf 1728595) (lf 140203907735727) (lf 125356405981236))))) (node (node (node (node (node (lf 141841429446674) (lf 139650057355316) (lf 141841429446674) (lf 141841429446674)) (lf 12819243183) (lf 6107619411) (lf 17114718383)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 450601) (lf 51133398278171) (lf 139104060407996)) (node (lf 1302559) (lf 4228341791) (lf 1144036915261587614) (lf 3309863)) (node (lf 127004935774371) (lf 126457663250626) (lf 1117024664621465828) (lf 3482023))) (node (node (node (lf 148439304618014) (lf 125356808634426) (lf 148439304618014) (lf 148439304618014)) (lf 97318457409704) (lf 51132995624981) (lf 141303419347153)) (node (lf 119307280507017) (lf 1531963) (lf 999920078253867210) (lf 141304359002361)) (node (lf 14966841503) (lf 140200551833775) (lf 129757943210148) (lf 3547567)) (node (lf 128104447402121) (lf 14698504387) (lf 68727060930661) (lf 3391869))) (node (node (node (lf 14161191059) (lf 1753174) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 8117540287063797563540) (lf 1666398938913718322)) (node (lf 120407194837147) (lf 855787295844221098) (lf 139103053766869) (lf 3449251)) (node (lf 11476983971) (lf 14161600707) (lf 130857387475110) (lf 3473751)) (node (lf 12550791339) (lf 15906513101) (lf 16980484301) (lf 117657945423896))) (node (node (node (lf 99516071190675) (lf 2064508) (lf 99516071190675) (lf 99516071190675)) (lf 103366241058964) (lf 999917878962176198) (lf 8255135803)) (node (lf 6241361947) (lf 68723570810909) (lf 69825364451359) (lf 3293455)) (node (lf 99517413531813) (lf 125358017388738) (lf 66527500738601) (lf 3359079)) (node (lf 12685025453) (lf 16040714443) (lf 69826438291535) (lf 125355600674856)))) (node (node (node (node (lf 13020446866) (lf 119858981978166) (lf 13020446866) (lf 13020446866)) (lf 16040452267) (lf 14430150867) (lf 1974385)) (node (lf 118207768879251) (lf 8120623145) (lf 104576584825608357357895706) (lf 1720444884832075838)) (node (lf 4228112407) (lf 8523341855) (lf 6913024067) (lf 3309867)) (node (lf 100617059360931) (lf 1477237857751449668) (lf 1117024664621465768) (lf 3473779))) (node (node (node (lf 13825851550) (lf 138550948364346) (lf 13825851550) (lf 13825851550)) (lf 3691421747) (lf 12544200348022960848916) (lf 9445818464107210014928)) (node (lf 7969714099905612644488) (lf 94905178124558541550600218) (lf 999919527894007962) (lf 141304291885304)) (node (lf 10805821596) (lf 1144019321196298398) (lf 57731273482311) (lf 3162443)) (node (lf 1044931881915957412) (lf 5436448837) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 990910679573102740) (lf 25233924200)) (node (lf 102815008776339) (lf 855786745484361882) (lf 139103053717709) (lf 3383707)) (node (lf 1351717) (lf 5704818755) (lf 7047274597) (lf 3440987)) (node (lf 7315234859) (lf 8707854109071898132676) (lf 132507057823917) (lf 126454038577176))) (node (node (node (lf 117110136283283) (lf 136354743648356) (lf 117110136283283) (lf 117110136283283)) (lf 105015642841239) (lf 999917328870719638) (lf 1711436586065690684)) (node (lf 6241624093) (lf 139100906021037) (lf 12913288357382577569822) (lf 3227925)) (node (lf 810742502202319010) (lf 1630279) (lf 7584161833) (lf 3506535)) (node (lf 15906349229) (lf 8781650092566125297862) (lf 17114734831) (lf 138549740404776)))) (node (node (node (node (lf 368669) (lf 131953610063926) (lf 368669) (lf 368669)) (lf 8781505959783715651750) (lf 14698602707) (lf 13577312605488510795824)) (node (lf 100615985488019) (lf 991285) (lf 122610379350219) (lf 141304358887647)) (node (lf 10805829783) (lf 69823216705567) (lf 13134568226422340206660) (lf 3424565)) (node (lf 819750800968704162) (lf 1486237360290627659) (lf 15906463915) (lf 3408249))) (node (node (node (lf 3422740499) (lf 1736788) (lf 3422740499) (lf 3422740499)) (lf 3959873587) (lf 121510330785989) (lf 9445818464106941382832)) (node (lf 972865490711117960) (lf 105016045559963) (lf 51133398294557) (lf 3162371)) (node (lf 2885984291) (lf 1441185969645944864) (lf 13208337187768711561254) (lf 3391829)) (node (lf 1400875) (lf 7315497029) (lf 13429788193594314162220) (lf 3441023))) (node (node (node (lf 46730922074131) (lf 126458467762266) (lf 46730922074131) (lf 46730922074131)) (lf 3557187621) (lf 1540278906820018198) (lf 17181909208)) (node (lf 837756402579759250) (lf 68723570860085) (lf 1135028616763703452) (lf 3244301)) (node (lf 10773132750418941878306) (lf 6778626117) (lf 62129454243881) (lf 3211615)) (node (lf 7315234853) (lf 6375989319) (lf 139104127590573) (lf 139648178307096))) (node (node (node (lf 117110136348821) (lf 136354877866086) (lf 117110136348821) (lf 117110136348821)) (lf 104465887019158) (lf 136903762026649) (lf 1711436585126035516)) (node (lf 14832345243) (lf 851282596235411612) (lf 140202699612367) (lf 3195163)) (node (lf 1026919682631073957) (lf 6912925767) (lf 128108608659625) (lf 3342701)) (node (lf 4228259887) (lf 14027440332) (lf 132507192058063) (lf 116560312827956)))) (node (node (node (node (lf 1679533) (lf 116560715481146) (lf 1679533) (lf 1679533)) (lf 7583703081) (lf 14698569875) (lf 132507192074449)) (node (lf 963857191877664914) (lf 335897) (lf 122610245066955) (lf 140754603065566)) (node (lf 12819095707) (lf 105015911309471) (lf 130307766132933) (lf 3522875)) (node (lf 1384489) (lf 14698520779) (lf 130857723052202) (lf 3506553))) (node (node (node (lf 82814444134824463330082835) (lf 136353669906516) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 121510599237781) (lf 1007667)) (node (lf 50031738707987) (lf 105015911276715) (lf 68725718556701) (lf 3227907)) (node (lf 6644129827) (lf 13356277955) (lf 128108608413863) (lf 3539285)) (node (lf 11611234467) (lf 14832738507) (lf 16175177901) (lf 98966247473176))) (node (node (node (lf 46732801187861) (lf 1867876) (lf 46732801187861) (lf 46732801187861)) (lf 103366241173668) (lf 122610110881991) (lf 8389615707)) (node (lf 981886983952621714) (lf 8389107765) (lf 52232909938767) (lf 3162383)) (node (lf 125905424130211) (lf 125907840311491) (lf 66528037642341) (lf 3375461)) (node (lf 11611234469) (lf 14027448519) (lf 62129856897103) (lf 116559507521576))) (node (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 450613) (lf 136354006204568) (lf 139104127525053)) (node (lf 12684861589) (lf 1135011022027194524) (lf 1144036915530088654) (lf 3178789)) (node (lf 56628540137507) (lf 127007486173379) (lf 136905372803301) (lf 3375473)) (node (lf 7449468967) (lf 5839167571) (lf 17114718439) (lf 126455917625396))))) (node (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 5839151171) (lf 140203773452495)) (node (lf 47832447049751) (lf 450585) (lf 104576584825608357357961290) (lf 2089087)) (node (lf 2080595991) (lf 8523341883) (lf 6913040483) (lf 3162411)) (node (lf 100617059377319) (lf 126458200121538) (lf 9150666052579048063144) (lf 3359091))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 131953275027628) (lf 1531274456545771588) (lf 141303419347121)) (node (lf 119307280490633) (lf 94902964506261946789871642) (lf 999920078253867162) (lf 141304359002353)) (node (lf 8191210140627843104918) (lf 140200551833759) (lf 127558718357668) (lf 3457347)) (node (lf 128104984289445) (lf 981897982156300482) (lf 62129722662989) (lf 3416479))) (node (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 990910679573217428) (lf 1728691)) (node (lf 102814874558611) (lf 855787295844221082) (lf 121510733455517) (lf 3482023)) (node (lf 12013854883) (lf 14161633475) (lf 1908841) (lf 3490135)) (node (lf 12550758563) (lf 14832738501) (lf 16980484269) (lf 119856968712216))) (node (node (node (lf 117108257235091) (lf 2080894) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 999917878962176150) (lf 2072701)) (node (lf 2214830101) (lf 103916399665325) (lf 69825364418639) (lf 3326223)) (node (lf 125905692598437) (lf 125358554259650) (lf 7047258153) (lf 3408231)) (node (lf 15906250925) (lf 14966972615) (lf 69826438291503) (lf 126455112319016)))) (node (node (node (node (lf 145138219417609) (lf 1490998) (lf 145138219417609) (lf 145138219417609)) (lf 12819226791) (lf 14698586323) (lf 62129856946257)) (node (lf 100615985504407) (lf 8120623129) (lf 104576584816600607743361050) (lf 1720444884831944766)) (node (lf 6375596055) (lf 34638576148527) (lf 6913024035) (lf 3391789)) (node (lf 127005338427555) (lf 1477237857751433224) (lf 1117024664621449384) (lf 3506547))) (node (node (node (lf 1543675923) (lf 139650460008506) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 1531274456545656852) (lf 9445818464107210014896)) (node (lf 972865490711134356) (lf 94905178115550791936065562) (lf 1810525) (lf 141304291885296)) (node (lf 10805821592) (lf 1144019321196232862) (lf 61029808365639) (lf 3342667)) (node (lf 1044928033423917192) (lf 6241787981) (lf 68726792429645) (lf 3359103))) (node (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 1761367) (lf 141303956185305)) (node (lf 120407194820755) (lf 1548349) (lf 139103053717661) (lf 3178761)) (node (lf 55528894275619) (lf 6778560579) (lf 57731273498665) (lf 3277149)) (node (lf 3288703013) (lf 6376005711) (lf 139104396091597) (lf 131951596797976))) (node (node (node (lf 99516339658901) (lf 138553766936676) (lf 99516339658901) (lf 99516339658901)) (lf 100617327796375) (lf 136903762043093) (lf 1711436586065559612)) (node (lf 10805813403) (lf 139100906021021) (lf 122610245099727) (lf 3211543)) (node (lf 1026915284316102818) (lf 5839052867) (lf 8121032745) (lf 3178861)) (node (lf 8707709976289488486564) (lf 1712209) (lf 16175194319) (lf 139649252048936)))) (node (node (node (node (lf 147339658756124) (lf 136351656640566) (lf 147339658756124) (lf 147339658756124)) (lf 62125695688745) (lf 14430134467) (lf 13577312604388730732592)) (node (lf 118209782145171) (lf 3557105689) (lf 122610379350171) (lf 141304358887615)) (node (lf 12819112095) (lf 69823216672815) (lf 13134568226422340206628) (lf 3359035)) (node (lf 1035923583082487970) (lf 13893214411) (lf 16040681643) (lf 3424633))) (node (node (node (lf 5570224147) (lf 125358553464916) (lf 5570224147) (lf 5570224147)) (lf 3691405347) (lf 121510330785941) (lf 9445818463007429755056)) (node (lf 1269787) (lf 103916399648939) (lf 68725718605901) (lf 3187075)) (node (lf 3422855203) (lf 5033730115) (lf 13208364209916567142438) (lf 3424597)) (node (lf 1342097980676988962) (lf 7315628109) (lf 16175177957) (lf 3473791))) (node (node (node (lf 46731190509587) (lf 131956025983066) (lf 46731190509587) (lf 46731190509587)) (lf 29140480991253) (lf 1540282755446259734) (lf 16712007896)) (node (lf 981871590655615122) (lf 68723570860077) (lf 1135028616763637916) (lf 3260685)) (node (lf 10773348923201055662114) (lf 6778691653) (lf 8121032807) (lf 3318163)) (node (lf 7315365933) (lf 7449731143) (lf 9298240007367613317292) (lf 98967321215016))) (node (node (node (lf 810733705035423890) (lf 138553901154406) (lf 810733705035423890) (lf 810733705035423890)) (lf 100617260679318) (lf 136354006221012) (lf 141304224653533)) (node (lf 10805813397) (lf 1135011022429913260) (lf 140202699612319) (lf 3244315)) (node (lf 1368103) (lf 56630687883331) (lf 136905372803303) (lf 3162479)) (node (lf 4228243499) (lf 16107839694) (lf 132507192058031) (lf 117659824472116)))) (node (node (node (node (lf 13691617436) (lf 117660227125306) (lf 13691617436) (lf 13691617436)) (lf 97318524526761) (lf 8043744303020015894674) (lf 132507192074417)) (node (lf 963870386419851410) (lf 991273) (lf 122610245066907) (lf 140754603065534)) (node (lf 14966579355) (lf 140200551866551) (lf 130307766132901) (lf 3350935)) (node (lf 26940786663461) (lf 120410416439491) (lf 15839346858) (lf 3187075))) (node (node (node (lf 10134659219) (lf 138552693194836) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 119311307415701) (lf 811091)) (node (lf 10404224882845128286226) (lf 105015911276699) (lf 12839352759550854397980) (lf 3326211)) (node (lf 11208532131) (lf 13624713411) (lf 130857454854342) (lf 3359063)) (node (lf 12550774955) (lf 15906480331) (lf 16980484325) (lf 100065759117336))) (node (node (node (lf 10182836931263069331474) (lf 1884262) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 103366241173652) (lf 122610110881943) (lf 8389615675)) (node (lf 1286173) (lf 8389107757) (lf 69825364451415) (lf 3211535)) (node (lf 99517413499043) (lf 125908377182403) (lf 7584161893) (lf 3391845)) (node (lf 12684992683) (lf 16040730831) (lf 62129856897071) (lf 117659019165736))) (node (node (node (lf 1237015) (lf 139654083887216) (lf 1237015) (lf 1237015)) (lf 3691421737) (lf 1794139) (lf 140754468831452)) (node (lf 14832345237) (lf 1564735) (lf 1004422578034032798) (lf 3227941)) (node (lf 56628540203047) (lf 127008023044291) (lf 132506789388457) (lf 3408241)) (node (lf 7449600047) (lf 6107603027) (lf 16040911055) (lf 131953475846196))))))
set_option maxRecDepth 524288 in
private def p2441057 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x148c407816d010606a405587c891af237443286c7106a0b6c43388c30902076442e8595038e06fc1cb83a1003e003417780c7049e1a0416386a5063e223443148cb8b2e07140e388a50e1e00b41f083a107c611b400680490c911c3e19184fb0d451b1e46e88650902230c0df86c7077a133c00f46c791ba219446184810b2a071c34288eb056e0034244c4130c910b6e46e88650902230c0e281c7037e19844658853074a0e8c1ce88ef001a00b400f80d3049e132c47241d99186071424081bf11ba21940ec82ef003e0e5c01682eb0ff20acc15b859711fe1a8a0ecc8dd10ca230c24085950d0a237443288c30902165c0e281d906460c7c016880f07c6235c34e41d99186120446e8865037e0ef400f80f50996214c06f86c7095e165c1c881c5036a18ec152869f058e1a8c35286a70482136c1f1886310c21fe40168429084e227c082805906b21e4c3ca86cd0d861d243878489017e1bcc35b86d1002e16a416d81530436076246ec481118607140e381bf0cb619744338853074a0e8c1ce88ef001a00b400f88dd01a6093c1918101058d1b1e46184810b2e07140df83bd003e132c429866110ce229c34f869d06461b1a453c7350d861e5445386a510c523961638125094d237624088c3038a071c32d865d10ce214c1d28903001a233e06984a68d8f0f8c0164481918607140e3863b0c72233c4728647114a23bc42288530cc219744338865120e16642d185c50b7e16e442e886111ba0b1c191831f005a203c489800d082620d41fc83570abe14543ae87630d9a1b1c39f8739123212bc240868308a21a641b683ec92371b1c3b149138c7210441a2883511ae1a0c257891312221d8c3638739123318ec48bc357084d245647c873e9227151c2a4853f10bd237646181c711ca23bc429865d10ca241c2cc85b910c216fc42e88bd0b46233c31c804f0186003446e841110c620d42ae889f0f2a1b0c3af891186ae1452483c8c3038e239447788530cba21943308867114a211446786390bb2164c2f685fd0d02218442f86a510c6227c2a887930d9a1d94482c3750a6123d61e5859891cb230c47288f385861922472c9051186233c47984ad10a61984433865d10ca23d447286770d39239648288cf11e612b4429866110ce197443286810d4a1a8c4728862920b233c47984ad10a6198443388c50646244247ac8f50d0a164c35148f3919e230c0e281c7037e23cc42986610cba219c4328907120a244c34c86829227233c488c2c7121f091c486c2411217203c484c27d0ff1241e2c986950d0124162cc86770d3e23d615e864891e712ac48188670cb6219447984cb003d233e46181c5038e0aec47a8867119e219432e885311de12b4481c4f7120313d401648cf91ea219c46182b3056e0bac47687f90b32231446786a111ff048c47d48fd80b210a247dc27d04ea203a47cc6cd0e6523de29485230b0205b247ac8c30576071c0df865b0cc2219442982ef003e23ce26484ab11df107446dc41b0019231e264801e9187230c463886711de23142d088f305960b24126824f11b60032479c8c710ce23bc46285a10b36230c47688eb10ca197442983a3005a0c84478c8e1059923be463886711860c8c16482cd0c8e0934127800d11d6167c47688650cba214c27b84ac91db0bbc45e48eb874a0e6c429865d10ca23a617782ed003d231e461865b0cc2219442988c7074a232c473c2cb11c3093446fc24f0019232e32d886505de232a463c59f117a0bbc26582cb0c8e12aa461c8c701e6230c06888d1118a219c32d88cb10ca236645e859e91a3166c2d081ed077e007a461c8c701e6214c468865d1185231e46380d3049e031c42982c50cc219744338865063e22f4407868111af1a941448862918f237c06880cb118e003412682c511ae166c2d088bd07462194016865b11b1237e46f886310a6198443388e1001a093416288e5863e238e144880e91c3238c46f886311c20b1446b88db0b41238e429866110ce237c4318323058a238612382411115237e46f824d057e0034463885311ba198432e811f10ce234c43248c781a2032c46083a5117a1684432865b118d237e162811d11ae166c2d083bf11b6003446e80cb0746007c01681eb041e052a46ec85301ae198432e80f510ce2194352868291b70e941d08853005a198446cc32110cd235e08e8213005a180c1f288670b3e196c330886510a6235606588bc91a3214c32e88650b3e03cc17682eb003e1fe41de88d091a71a9435048d190a61974432866110ce19fc467c6a5119b0a5443148cb8cb61984432885305da23261ce801e918f219c462c6050dbf180c01646d38dbe1aee00b86bb0da5230e45e88648d6b1ad400248c1874a167a45fc005002e1ad43cf86d0917b171c2e2801e91770e8c27a84a491730c4434648b78b4a22d616e866c91670e7c1a448b182fa05fc457c005004a1ae43d086de915b1b7c01248ab8d8a1ea2454c33f0b31229e353889f10c1229620b84190019228e04984689143062c2a1489f8ad2193244ec15b04c1226e0398448912f225c44cc2891029225e1448813112b1544326489380e60982448c1690a4d2236445888d051205a4447c29f0fb1223612e888b85120a543f84889911221b443a854910f5222644488690aa221aa444c54b0aba21ca443c0f1003d) (q (ReplayFast.packedGroup 6 0x115a558c4e90d1d2abe31e864114fe1a32556c4cf099a007a555c01b003a0bd2554c125065d2a9e130825d01fa01e21e2c3c507e9279e28389e69547160c32947898f12191250acaa30d5217b434f88cb14292a962fd83210d3d2a8e27c88c2922f0ffc48b4a9b864e1a8250ac6a90ca61aa434f869d09f213ec54d8a1515430c940164a158652081450a4a9f845e08b44034a9d881a11bc2234a9b8c460fd41e1867e95330c9c27d86a0952f04842364a9581e612aa36ec79f0db926ae29889ab0a29287e3228a1f08a12a4e359869c8eef1e7c3bb46f1804a022437187790de11d7e3d3875e8ec7109c3b1851895231a9434e4a8f8cb619aa546c5490a292a2e11f825e951312643244a878b4a0d5c3358a85931a109a39bc7990e6d2a0e3528a528ec31e643b04a7f94fe1eda540c415143929fe240853094fb013406a4a7b882a1922488c5070b4a244253cc5d90b3529de1ab842e94eb11442988a7389021d123cbc5a50cd61ea43cc87970aba1932538c9c50f5129be17f827294db15cc2a04a6b8ae6195a534c34b14c91e0e3c2878294cf15a4532c64d137e109a531c2450c912986206846494bf05a42ba852694bb0c1c3464a5b8bb60dd452cc9af0d15295e1758936883f001c005841e84d709ac29b46e18dc2009252ac37508a9294e2fe869c94a31a9c4a24a4f8c8e0e9446082c3095929360e382cc949717b43514a498bda1aca523c3fb0c912916208864892bf197c4af4a438cbe27a2520c14d140528fe18f869e947b176c34547af8f5e28ee3d8877c9473182c2cc4a3780e602d251ac9b90cdd1d7e3af8926946702dc2454a3180da098a4a5c093129528be2398654945b067c3094a2b8b461662514c2470c91289e2d18514944b24b43994a238f6a1da63cc8768944317642cc4a1f8e821e9c3c4491587fa0dd41ab8451122a109a50ec23f0c91286e167866e935b26b45064a198bfa1a7a50bc73f0f25020e0418452942b16e43194a1387fa109a508c41d01a9283e2ec869c941b0ff42144a0b939e145a504c1910a89281e0c88542940b1a9c34047238d4e19fa365c6cb0e4522ae4558760940708fc12e4a018a9619324ffc3750a6927f61aa851493f715dc4fcc6ab0ca527de029826093eb176429f49f3800a1c0c35cc7a10d711b4e369802493e3020c22a46d18da2005a4f7c3fd00b610a24a1c56312211ade4a185148d6b1adc35a49ed86ea11424f5c64d00b61e74364842893d30b7433749e786ae14543b1842692bb10544ae472d8f3e1cb217cc33f07760da217bc2f900320bda4f2c40f094d278e3418681099e25da4f0c0490135277e0c581b093bb0f141e0852293b717dc0c7854093870e044e149d9878e0d8a4ebc3c706d1159e2b3856d0abe1f924eac8470a9221222b3c86b0ace1fa24e9c54d0ace1f9a463c4cb118d252e238894a93a317ac29f49cf914e19324e6c7950c99272e0c182769393191c13a49c78f6a2716362864c8e571e1439549c38bea14fa4e0c19104ed26fe39a8794937b07a400f49bb82ee09da4dcc93d0f4526de2398656936b176c36649b38bda23aa4d8c3090d1d26be49984508e871e643a149ad922a114239fc7b10e7d26ae496875c935305a42bf8524934f16e433f49a5836a166a4d1c2410c9126860b4857f133f16dc29247538f3e1d4a373c7590d83009436086e6933b0b54155499b881e19224ccc33d0709265e1758684932b034c16649938b96007a4c8c5e50d15263e4a1892892ef173c4bb498d91561cda4c5c5070a6126262838534930f141c2ed85490a6526160c585409307091c18f82c6930313e44bfc6070d3925f60c5892e92f7083c01648f991f21eba389c7a70e2525e63d3875e92ef174400f46c58d8a1e5a379c79f0de525d6092833092e71a3c1ec868c92e3090416346f58f421bd24b7c5a50a92249a4b6c3a5095525ae22883d70d1525a617582c692cf091c13a49658c061a724b1c361003d258611f827492bf0b4c337495d89de256e1d184ac92b30d6c22149578baa007a4aac37f08d9254e33789518f2a1e963d387a48d871b0c3d2866e929f11bc32b494d88de19524a5c40d08d12526279846c928f05a412e49458bda1a7239dc3a509591b3636687af0d191b26364873a928710ac3b1c7630f0a1ce239ac7a70e692506346893f8f2624f63d887ae927713c423649398bd6150238bc6cd0e2d24de2df8680926b0de422883d90a6124ce3a187990f6924c620284dd06f21142497c23f04ed24b63d8876492570f1c00f492986ae1462493c5070a2d249608084d7077a0f2c2cf48dd877a2372491c40d08de119a490c5270a4a0f242e6801e923f149c29283c906c524761f488fa922718241f4802c920f071c2d048ff8bd6168247dc213005923ae354869c91cb0efc25548dd877e19fa46bc6470572129a465c323064200b2461c5f90d4e1a72453c75f0f4e1e523b5c087010a22c2363c7c900b61fe2240c7850ed50b6e029842883b30b6c43388c3038a235c016832311ba219424085970b2a1a8c09181d90d0a0adc17588fb0ff1076616d88671186071446b802d064612042cb86a309b61b1c46e886511961a7c352863b108a218c3538861113e1e4c366873f08a6229c0918119023e20d40ec885d0b2a071c0df84af0cf6109c21482c70696014c12382410a52) (ReplayFast.packedGroup 6 0x169c30b4c0d867e302e1dd836498132f742254c0786ea0e3256fcadf0a52149430d88a906c530161ff842697ff06d405b82ae86df0dbc5ff4c03881e1314223413d827a06da600c3630a512f0e5e1883294ff10342078b3c86e717941b98a7f13212ffe203845097fb1dcc2d94bfb816202cc07b812c97f30ff42284095812a09d25fbc09308e602ca5fac5990cee12925f3cbe709492fce2db852297e314a45f7c7490b3d2fb620e824b0c912fae394849097d32f742554be7823e12aa5f2c2490c912f8e0c9854497c306341394bdf8a7e21225eec0f1008201da4e4c09313922e0a5edc5bf0d092f6616882aa97af09fc40b4bd58f36120429b4b238cc62c8a5e9c2d70cda07341544315862a0c4c45647478b621d1a5e8c2850fe12f3e1dc83f4979b1e543d2895e97971e945214bc9881a11223a7c9b90d1d041e0838033018107de0fb81b6897f12fc35f874e978f22ac3364bc5805e10242294bc390121f0c5de8830978310240198452977f0d7c2214bbd882a11cc5c148fd880623f25ddc4810dc525ae273896a97730f5c2284bb789ce26bc4c84bb58ffe176c3fe4bb38d061a042ea88c69763100420186b8975f05140e44a69895e29a25d6c5bf0a492eae1fe8850975309245d3c24b00192e9620a8ba108da2e8e277802c97430e040164b9f816e129a28dc3570a352e762df867e973715f43294b99837a166a5cbc3fd08a52e4e2db8b92972b170c2944b938ae2149255ac87d0bb621da559c6830cfe2acc2534a95898a19fc2df84c50d0619fc0f6840f156a2a5407e801f11ba12ac0208b20952b07b420784c508960f241b2801f067e2a525c8c50f115d1ee638e87b8971f217c2ed8860971b100420186b49717133c45e4b898b6a005c3ba4b8788de19425c2c40d08e22e0e0498466970327741fa4b7f812609d25becaad0cfd2dee08084d296f324cc3454b7785261f4a5bac3e907052dce2b9853e96e310441af834896df1f9414887fa96db0c5418986d296d71f7c14887f696d315dc3294b6790060a443f64b658d7a1c2c0db40bd817a22fa5b1c4750ca92d8635c86ef01112d7e180881a96bb0a443f14b5b8fc62d6614887f896af08bc3984b558fba0a443fa4b538cc6199442d4b5185221f7258ecb1d169f1cc43d94b4d895e2d2e2d1867e8fc30a443f04b498fd62d1e14888008533220c3f7829910092d16202845296870a7c14a87d696832d0414682990fe12d063eb82830fb12086331866110412cfe3318b1e967b219c42984df10892cee0dc859c967313e427d802c8547071c55d428f851e1f6415187be851f0a3c14687ba966f173400f8b3586c214a2599c20d0422052a598c18f0a892cbe0e38ae70b352cb65738598965700ac594c3e3164f16840f081c8964b0f9c1f18348963f2c7c591c3070d1d2c8608f80d4963f26c440347a78f0e1e9a58ec3110d1d2c6e27e83eb0a06009c091860b0a7211a258cc3eb0c161406013850489fb140401484fc962f186c3108598962b197c32d882e9627048c04e4b1184861922584c25f04ca090c0b747b18f621f6414387ba8f630a7414287be8f4f103c1af83a5089616640f084ab0b82221a3d0c00b02920e9c2d0479f889203fc2214489848a12223c3c4c30f0d1e6604b82748f23197432f88208f1f0cfc1ad878c8f0b001c12287848f1b16640f085d68f1714a43a4c1410e911e262a487e68f0f125426381e1003d1e16036877984c2097c0f4816e8eb7103c1d2839d092a0d942214757881e0d7c3a5c3a5069107862cc81e10b411d260ee816c8e8f0544493471f84022c2200bc71f002d001638f8004804b1d5c01246d78ef21b5a35fc7790d7d1af63c886bc8dff1e4437f46ed8f221bb2384c7a10e111c1e3cf87068dd31e6437447318f4e1e22394c7a70e951c663d387188dcb1ec437247258f621d2201ec72500791c76392871c8db71d6c36d47278eb61d1a19dc785067519163c786448dd31e2c32246e58f0e1912371c78d0c89102e398840a86771c9c19d46db8e520cea01ec6e90079009637280248daf1b8c01240178db6005a36ac6d5002d1afe36b8016800b1afc00246bd8d7a00124d5c5071355279e2a689e69223154c4884ab784922ada4b4c24112d122e633188b8961f196c45a4b0d8cb61a32585c5810cad2c260ed8226960f091c55c4b0582021364581c01d05f92c061d184a495ff0e042a24afd874616621efc62f07be18da57dc38b0c212be61d185ff0b312bde1d183ec95eb10542324af38b2a12aa38ac7990e292bc60b3852495df17042cc83bb0a452bb607a82c695d7047c1634ae9880a20c2573c5bb0b7a007a572c8bd0d012b8e0df82c48dbb1b740124ae1872e166255fc375157d2b7e1e385288db3005c3ab86d895bb137c56dc40508a12b6631f851495af168c2944ad58f4a1d02569c65b0cd91ae635c800495a3071416247af8f5e184a567c93301052b362fe86a2959705f428785329593071c1624ac789e21a8a55fcabf0a612b162c086529477169455e476594761d92561c3a106912b062028832957f18fc22a4abd8c2619b43d2877e95770b3416280f311a1264e2df859a8b9b17344c94ab9831609ca55bc19104f52ad620784c50d062794559c4a503da03cc46e801e865b0484092892286570cb4013832a942f155c1ba864d142e))) (q (q (ReplayFast.packedGroup 6 0x2cfa608c65f18212cae1f58b2a8eff197c6a647478a9e1d1a2fbc5f71981138e33084e2839b091c3bf413d839a04f25d7c209175d34661f08d18994b05046524c25808e309264bc047192d357612686489ab710343244d598e6a284a6abc247063e09ca6aac23f012609da67cc23f154e33e40038ce29aa71d242cd4d518b02352a6a7c07308f5353616a866c9a9711d432b4d49849e19226a3c40f1451051e0a386489a8b05040b74d4380a609926a0c073089534fe0e3859a98ab0b3c62a493b882a24ea56cc73512f22b6269ec18304e534ee2c4865295b32b642134d398d4a194a69bc50b0266145a4f9c9f3030134d62f38b0d03f634a2699c5af0da534c600480769a5f288c3484d2d88ea304a695c35914c934a628385329a4f05d40a54d25847e09ca691c2cf029a0972690c13f02dd347e1238a7a9a3b16a43684d1b8b721a1268cc3430709345e20c86488bc30ff42f084509a2b101426f89ec8f1f0d7c3c7410d8d1e04342294d1387fa2992688c2e11a1f12f43374d0d89760d4c2134cb9843232e2685c5ad0436184a684c57713a1341e19881450599341620d8648862f178c18b8b0c97730f645dc496b8e7e24f44b548cf883a233a4c6c98d18e9315e32f8c569a070f3c1ec86109a0305344934cff874a129267ec575114133ee2b98652914f158c1ab88a6971307545c44cf984c200fc55348a78c9a229c28c4cf781a60b2a67ac6ed00bd33ce033847a99e3034c2554cef94461a322f0c36d13a10dc639f893d06e2178431d868a99db10445df4ceb870614fa674c073088d1c1601287050301339e169880699cb0bac12082c4981722a46054ce384ee31f413a4ce1801201e266fc1c70b3d335e130825d01fa335a66ec24104ba336e17382e9003d3366121826104ba149429380fd0792335e0f6801e99ab151c29285b719a715a44394cd1864218143514ccf8cd619bc2d582d90da13056496873f18293336206846f0885332e1e58101003d33261208c2c998f0bb43404cc58d0619fc1778976998722f41798682998315e465fc1890a8127f62d789fc9873103c61c89e4997b191c13982770242027203dc04500f52f465e887d68d6f0d5c35b4cbb84c201145534cb984361b4a65bc10101ea0b2265ac3c906c932ce1b2844a9963198426f868a995f0eec1d34cad83ca089a655c0f301a932a60ef859e994f1b1444a4ca583ba0722651c35714c9328607a80d6926b03fc12f46db89d20c343484377926a0ddc1ca86da993f11541ea8452937f26fc2154c9d813209d232cc5830cb1326e3008c5299331a9c34f4c978236027264ac4e50d1d324e04c827a9923139c4c84c8f880a323a4ddc07f1375323e26f8452969712bc5a54c8d8bda28fa645c30d0da5322633084df0d1d30862bd8c20990f1294642c3eb0b31320e30184f50d4532062fe854498df065c1088c6e98ff1a8c30d86a098fb083c0cb4c7b8d522e6a63cc7a50e4131de259865d0cdd31d61ff84b308512f262388bc898e715e42a04c7187aa14c2637c2090b3531b6109833098d7071419082cc8e9f196c25984df0e9e31421b8c4e706e21142634c5d909b61a72633c115013d31962bd865698c707141664b4b96961452630c5a50ce9317e5d888ac98bb06542a24c0f806202fa171c2e3181d316e1f986d298b313141d7c40f08950eb61d683af142503b607680e9141929662738a5898af0b4c3364c5594e219b2629c1c50b3529763318a5c8a271e9433587350e62144c2134c518cb627a2627c125023e0b2237ecb8d0dfa0552626c5430bee0652625c0b5016202440964c498a12142c35a4c47835e06cc1018226988b196c2ed8abc98870b7433a4c418a7e150c3008194987f02d40588115025930f61ac8351117d30ee2ff8b2698730f8c2554c37823a0ca261ac6050d3d30ce08c812c986316c416f8674985f170c2e0801e985b01cc12f4a7388aa29cc29a4c2b86ee0de44574c2985e20bcc00f492b8d0219fc17882f31255309e340867f0a4a04044de4c238792007a57dc0cb095528b616381df05991e060b485248eff0c7c16241d983b2199441146e38dc614523bec1690ecb170c2e0825d04c203f400f438b8cbe0cce0ec8822846305dc53741f585c616c433641d38a1608c439841d18cb6169428385490bb6074c34681d10a621d9c3b487a50f0219b4199861283a7176c2a485070cb616943da87b30f6e1d843b487a50f06249c28a8987145a19ac33681d302660ecc07686d90e022c3c0aa41d18bb61524283865b0b4a074434587b50f6e1d843c18afb0a2907460e885db0a92141c32d85a50f021dfc3be87610f4a24f449385150cd619b434681d306aa03b40fa86bb184507462ed85490a0e196c2d286110c260fcc1c585150eba246c49e87ab0d1a19ac33681f5184603b40e886ba83eb176c2a485a503f607d44c387650c25309608d809a98470f5408888ac9843062c0d74c1f888e1124080896289c7138c4c84c1d88d20f9c4cc4bfd87fe122a52cc5e106e22962366c6cd0f451c7636c8bfc8d931c743d646458d921912373c33d06c913ae37384ea98370d0c1f083828dc7246c3714c198cc60c4c2f1868c92af174c4ab4c1786ea3056298863f08a1304e2bb865697c309245f04c1185ae303e2d6866c945b261c2d28a2d124d1dee3bd85e88c2f) (ReplayFast.packedGroup 6 0x51c2a24e678746399a4dfc9bf0c9901f605880b301ee01f2738c7ff05261f3a736c83b07fa212a733ce67005200ac736832e9cdf207c1fe881c9cdb399c014800b000e39ac06a801b06c539ae27a84a89cd30dd44394e678746337a732c9c70d1d398e1dd8cde9cc30be466f4e5f8f2a193440b82810fa13976177801e9cb7168c3354e59803e0e745964e578482166c2dd8ae71b37336c6cd4e558242046c1664e538236011c04f485590ee12cc42a4cff883633fa728c2f10ba21a02727c4c517393936319862d0402076c2bf82249c97284c21383ff108539262bf8dcc9c8f38143244e458aea390e0ae891e9c83374c2388ce89c7f11c45e48073088e0f1c5568c2902ca09925e4c073179102f62ba8540817702ec05e40d981e60362717c3571509324e27d84f91c7e064c64982491c5d324e0c9827b1926118c5984e3f849600b40c98dae9c7b1b241554e3b8492003264cc5fb193138e6193802c9c6f11243cf80769c6b2ce4719c18704f138c6193808f04f131ce2f98c729c1b0dfc0064c93992636bc7068e2f9c520032649c327192538b61c08e2b86360c740164e2986fe1512713c2050c6538961f5812511f5388e2a28e218c0217fc0164e1f8dfe1b5270ec3a51b7d386e11f8ab89c331acc3504b9f92be0aac2578b9e9c2f06c40d781e3044d385630186a29c272a9c03c801902dd38460b182609c1f064c19282729c1b181c304802c9c170c7c3514e098be208843184e05848a090c006467d8cfa3812703c06f04bd381612f806f12ed380e0c582769c0312cc2474dff8c5618840f74c23953a333407e8c229bf737ec2534dfd881e27946fdc4a5019623226fcc41d001929862378a6095c70bb457149e3847e335a3dfc2a105121efa2e7c9e30b9e37de340867f099a30a26fac5c10ae62dcc2a080b9028a16826f9c15b04b937be341867f0b9f173c6144b758a822dd42a141c3838600b259ac4ff0d4510de21b82f105e62cd221bc64704c637bc21b89570d0937c6165811d01ad37be323807504c52cd600f8957166937b6184880a9bd7241c2cd88ed03da0efc2eb4de9838e052a6e9c40d1ba6379e144880a9ba710346e98de5852a1fda6e9c40d082610440068de5197a01cc6e98de29bcb060c6f1c29f0fbd378606b801f023a0bb40dd82c4927f24fc52e4ddf8bde37762f8802c8acb16642cf820d0bde00b22acc5650fca156443445658a9615943f34ddb85960b14650c11d19413766283854b0a29375e2dc859c9bab131c261801e9ba7191c208841304c2056c0064dd180e603e407d8c2d0c8e111a6e7c4f7005937360b487810a4e0f2466b4dcb861221fa6e4c1e91b8f040417d4dc583da07ac1324dc3917a166a6e0c2ef05da0ad400f88c7073a12a26afc2770a86357c2a04cd582d233526dec3e51b6f1054256893b094a36ce07a8d6c9a5f00fc04d4aeb824a2baa594c5db1a5e261a42dc4c30955216642c88850cba216a42cc65b0cc221624fbc87d0cb621fa0bdc17b08d709046d9417b9b7a330c6da8821105e11ac2dc8db70b7e209445e84cf01fe19f41e585a30c722ca400582431622098c20f814d0282056c4b287db074e15842d085170bb218142fe875d005a209c49689f7064e14cc0bd8806965336f4661846b117a36d4410882f1652181434f820f0b8e36e41e584cf103a16fc41285a3095e18ec2d080b919023702594cdbd198636d4410882f1b861a7c34e8125165200b26e1cdbd198611ac45e84cf103a36d4410882f0b7e20942d184af0c7617f46e0c9e7104d11ae661868105e230a417583bd08d636fe2cf8599041a0722235c46b1b7a1a041758cc31b6a20844178c29077a0bc4556859f0b320834301802d13ef1a8458884fb083d11ae6de868105d6330c6da8821105e0bc4556881d18520ef4080892b095e16646dd85d90426180c2fe869b1b6e209c01681211b7e001c1218b110b3e107c6528529104a1524235863b13ee10a2235c6390e661cd449687950a6222541b6882b08d611cc5534dbf9b72167a6deccc31b6a19944294dbb8bda2cb26dcc20b039136de414866510ad36d626484cb15cb30a45724cc3998619fa6d9c2eb15ca24d43414db182f6156c29a40b987c20d0c1d340578af6150201ec6bb0d72015c05c803c9b5f025c13d4dad82ba2cca6d5c24d001936a6004809c9b4f18243514d6d823635b26d2c2c10b3d368e28389429b43084c105859a9b3f15c42a04d9d8ac60d5c1c64d9b81960b2a6ccc067011a02ba6cbc11d094d36561938aa086ab0fcc1aa838c981f123c243810b181d364e2fc869c9b2306d40f74d8f82ee34a26c6c7a90e6e284a6c5c12100a136261ed8bce9b0f0ff45434d8583a21ffa01cc039017d360e52e89b918ad04ee09d81b69b03315c6bfc9b9164535f63d28c569af70e941c14d798fe608d43f8427f8fb609fc40347d984fa0a443ec4d7782420ca26bac4ad094a03d406a4d73803213626b8c8290b4a20926b7c66b0cbe310c3f94d6d808e03526b5c7f1050e1ef2546c50715191e663cc87fc9ad320d425988529acf0fa42cc4d6585f212b425280f5078e13626b1c18704e5358607e82fc986b0c9461a496589f225926afc12112393536108802c99830a4c3df479985261f3226ac24b0f311346268801b09a92f4e32f8bd295bf16dc56f4b3f854a)) (q (ReplayFast.packedGroup 6 0x16641dd8c29001a092c44b4f07854e2e9c34284a5077630a43248ba9112f1fc44314723802206aa153c2a70e45020e42480830f991c8e207822919063ca2153cba7081e191c34282cf0e4608a427b8acd1d3e167c25481b5016e3c0443188970f2a1c6441182a7101d07de15781f705553bf632f8f06974f2e9c27b82291c3213dc77e4f35805a0324788801e974f2e9c799c2290d663c96350869f0c0a240a5d3c2f90bda3c9420788bb1d8615fc3248ba7001a09145a44ba7974e1922792c2291e4a320c01686051d8623ba798c0c900193c9645d8f250d6622ec1148f2f8d3e18140164f2d8fd63cae14288169e533a7c793c56500593c962f68ec31d4d0a6e14d87f29c3f387c0aa4f23937e03ac5324f218c2608743f24f0f805a2cc400642a7846a0c0415342f99e1e0be278fc0d503860fac25445658b3208342cf42f98aca0be42c24b3b8c0a2cea78ecec3001935c66b88dd49e3705640a54f19905a29744424f17804e182c7814f15804e182a6b8c16504c119d633a866f0cbe35c2789c82914861ffa788c6050372166a1b4c0cf00190be657c82f9181a0d94777859910b6180408f802c85f32be44eb836905f200742cf8be7038636fa775c60903121512770c16504b9302e3bf87f88acb302c7758f111dfe3b841dd8be70ac93c4620789a705f22c5a605cc0b1e1f103c1b34f0d96b6399c12e4f0b8f720aa2784c82f110a201458a8f0785aa0aba782c03f00193b0e0e1859a98173b0c6054e91837a167a605cc0b1dfe3b8400d801d07760d9c77784ab14462f9c59080071bbe16740e48447005608847484f03818a033c77dcefb003d3c0608d80cf04f605140064a23894a288c2554eff981a162c2f585989dfb08a463f4efb9732003277cce8704c5302e2f68c0a9af30a244034a9f953e35e277bc64704e5288e08f8e868d27288c3494ef5832609ea779c4ef09e613540168e8d97c200323f8c2891d1a1fc2778c82d06222062633c0b50f0a319c0584eef981a0d941e384a49ddb0c1c4164eeb898a275a146c8810fda0a3440c4ba397462982767c57d06c908a61148eb71d9d3ba625680f509b13ade19f841b0b3e368445482c1095a049475b4ee786422402772c1bf0b3d3b8e15087d49dc315fc1b24ecf84523b3c76fc40f1dbb23843244af789ea180c57b4edb8bda166a76cc4f115e93ace1208eb29d8336840df859b0b3e0e8c3054ebd824200b275ac6b11255369646382ed176508a66d28da10452002c75a8e829cbf049401642299b4a08a420789d8865712542cc83eb0c1509fe21d89d8845308a46d289d908820cac6d08ebd065d08a67608da10a4236941e384af1db23a0c72f857d0b02300420784c51baa19241158ba91c8e0bfc17b822904fe07ba76cc4950d36166276bc82b14862002769c25d04ca091403c4e5f9b4a3a0c6d084af1d9e103c220843b098a3b4c76a8e5e92a7254c326495b92b600b272fc547065235dc72f8117015d3b565d486489da736947418ecf1da3103c7234e8388363a0a767c9d91b4902ce05987b09d0700241d28e829d9b03fc08082629d97084c34e4c07980e217a764ca7d09593b1e40e8e6f14c93b1615087c29d8336947608125092a3a947628eb711513b166d28ec3878e0d92760ce611b493af65f28ebb82420474006824b00a109fe0da8ebd17a209fc758c2d51486197c36482a89cbf397c75888809cbf397c3e082a11055397e32f82d30cde3aec3d28e5f10013afe4af88249cc30f1c1b58c0d06ca103c26384ad00123982713c2131c4d3af640c82850fd93aee32687950f4a19bc758c2a10fa53a0e74184ac9d53193441e8a1310993a0e07a8e61823a03526d2ce611d5236946d08eb106be3a0c75d8ea300193aee20789e5057e1922758ceb11d3e38942cc4eb19d5236942908cff1d620e746004eb399b6098a6d2ceb31d52103c6068da509553ae640a827d0ffd3ace7548e6105f239e46788eb11d66166475bc3eb00593ace10988a900193ac66d284a89d533ac47418ea91b4239841af8eb31b422c040064eb19b4239847588eb5824a3ace595802c9d63398467f8ea696031074580802c9d5f0474755c00d083a129a753ce9f1d4e0d8a754ceab1cc23aa4741832f1cc23aa4756869b1817302c2cc4ead881e30342524eab8426302c7524ea985f239e4752802d11de2cac2524ea7803a36fa752c2130b313a8e01683e319e310746784a31848a28c2612c46d08ca11cc6124b4996822d22750c3f907d93a7e1dd833f06c53a760f7801e96ef2ddc4014bd9845e2f6274dc9c71cf53a6601583289d2f1ab431985849d2b08fc13049ab86ea26aa749c33d07053a4674786330c9e1ab2747c3c107e931762bd8c5c9d1b0a5413e88169d170a244044e8989ea23bc2524e87808239d2742c8ab18ad399e00d801d05f539867338e611d063684016445d88ba0e0a741c125023a279273bc6af0ca93986733800b1cee39842908e83005a034409284a9073a0d8a741c24d041e3a060e0814a9cff0c8c0164e619cc239de7338e769cfb2c54331882c9cf72e3c346429b90560a6c3e04e7780160d9c1b1852100360eec73b8e79824a04742544e77800e00b44bd80d5041612ac323814a9ccf399c20783a30b3238942524e7581e20352642c3e3190939ce42889ff10f12676117899c828f) (ReplayFast.packedGroup 6 0x14140918119015a3e343f7829d0fa93e5e15d8dd51f1e2c647cb4f938576125c1148f929f2f0aec24a88a90b3a06fc4eb4f959f1e3aa415d84950ae62c642cc4f9393ae3e467c388df14592e8e279856517453e3e15d8ea90afa0f1c1b58ecf9baa11042c18ecf1182077c0ee826516b53e364328f899afe208a7bfc20d041215127bbc2091efd3aa67bb800b057612541e3834b0a8e22a44608c850aca17647c1802d09ee3e247548dbf0032077c26c8f8d1f1e0daa75aceb516b53e3e35889369f1b2c5c3404ea989ee136c25781bf118e219c2cb865b0d161ed439b86c51d51165e2cb88809f133ddc15d84950aca321401684f7098a23046ea81dd03be06fc22088a90bb2136c257854704ca3e244408f8b852a200a7c4cb151e2e1ea43d186c5127a193434588829f0f09340dd82cc9eef0aec11489d71eee237c7c2c4930c913e0e27784f300593be67b0802c995732ac77c42bb85760cfc7b64f819dd6163a7bfc20303dd3df618488169ef7061c10a4f7987fa27b27b9c289111d3db620d8be7190e3c9a7b0c6a915490b0e161859e91e723cc2cf42bb9ec2275c1148f6d057608a44eb8f6d1eee3d9c11489d71eda3dcc7bbccdf09422932564c24d15910aee15d83bb1ee30aec2508a4d11be0b340df81c5003e03f40068f711d453dd67ab84a111c20b1a7b9c4a111be0b1a15dc2bb095529361268a4c9ee3048c0284f6f89ee093c0698c6b1d453db64eb8f611bf606fc46782291eda36ac1624f6d91ae19227b5c02d01a20b327b4c2ed0d093d9e678800c9ecb0f9c1f585449d030934740818f0059068e0d182149b97372c40a4f638612204a7b0c41d001a275c1148cdf0c8e128c5264eff8af23bfa7afccf11eb13d7647786489d033a040164f5b8bda39627acccdf00193d5e2cc85650c153c3625482bb8576167a4ebc27f1e1a275a7aacbaf0b353c366068f0d06c92106420809c8a0300ac2804f53881e288c2234f51832609ca4ebc36704ff3d444eb827f0b02103c76a8f2a947315946438a389ea33b444eb4f1f962200324ecc40f1439275e13f85730afa0be44ec8f1e85f3275c17c4f0d80360f1c20782a70c91275e13f86a5152a19fc34083c713ae231c0f48c0085f308a413f82f91e1a103c60683651dde0f1c27b84f5144600b422386050c9e1a7a7a7c7e7050a204a7a6c7e5050a2042786c27f05f2103c32485811e193d2e3f382910ff93cae3ec8bd09e1b2ea477d42f985f20d9a77dc7e314fb0a1440742f984fe1484600801b0b02276474f8f0d054f191c2558be714f909fe153827f098a276213fc8631e560be413f82a70a4215d45a18575095e151c7a1864d162a1e543d28a1b1df53cae13f82a713b208a456685fd0f0d09fe15382f90a4209fc2bf89d908823caa6bfcd7f12bd3cae7958b5a9e932c543374f43853e1fb213fc27f054e3d0c43a888310f6176c440882b095e3d127a3c82b1e8b257c4dc8a5c9e8709fc15384af05f214842a389d908823cac32687950f261e9449e8f17105a221443b887d1e67176c52e4f2b9c0a098278bcb150cde0b4c4178c510fe52f367638bcd0c9909fe13f8862851b1fac76a8f2a84ff08a4153827f05f2276476c8dd50882103c25785210a8e3ccc2bf8f171daa0a3278bc64d0f3612043ca87a51e2e099479ecf410cbe3cf27a0c66f05a627a43f94ed99db22b1c1f483849e2f0b3c0ef8a791e2d3ce616982dd0fe53c5e33786390cbe209c482881e9b1b36344af4b37811e00b22cbc83f1a26213a153cb3705f215c415385971e171ac433f4e9d853e1f6a59bc2f9054e165c33f8b370afe1ac2747c5d914b92cde33f8685059e14842c6861b162e166c1dd8e9f036a077c614840f166e03cc25384db168620ac44188010cc60c1c1178f0b1645305e14987c097570f9c1c24b5f9036220a023c04700192d265af882e929310544a44b33860e209a420c123023612a230fcbab1081165e2cb82f91692103c64382a71e722cca2cbcf1705f22d242078c8706c20a9c59985211d1e15fc2b880270332103c5f385470d5a3cdc2ec861f0b2e3a744f284db09e6305a74ec0cf1d3a003417b824302953ce67478ddd0d5a3cda78bcf1716913cde726859a982f3cdc75387b50e861da4362864d10ea305c4264f3791063c1e14f87ee9d4f29744114bd5910621e4428864d06ea2f525a4c2f9166615fc2908e9f06c63a9c2cf81491e192cce17c85211e0e2ccc79b85751df62d2274ecf03018a165c74e4f37854e2ccc78f840f1c8e225a643c3a3190d3bee702825c96673bec5994f298386052a77dc2291df63c5e2078ed49df72be474f8ea71e52167c1248ab71e02048c2544b339e0e0a9c17c85210452151c2c68f1f1406103c1b08f39087e2ccc77d8c850a0a00b4238812f1e6d3bee014802717520464091811f0c1601440818efa96673c7c20789e5094a0e8c78b802d030e09e4023800d04922ccc7614f3f860e208a79cc40f088e288c1d18f3913ca136c431864d0f2624f479f882d1646221279fcb151e763a6c1838f3d852a1fca79dc29510093ce678b8e869e6f15942508103003e06e410f81ee9e3f3a7c1b18ea70b32167c2b2801b000e3c7c014860a9e0f0bdc7338ed106c5206e144881a974f10540148f1709e6129a153c2a7174e1a1433f88bb1e0e13dc34a86491d86)))) (q (q (q (ReplayFast.packedGroup 6 0x124e2078492988b23bc531800c892701d42494a798192129a4fbc71b0f6a0aa434681b514f11b6e2bf8b5a8d9b0514637463985aa08bc15442af8a3a02ba06fc5470532147c76385c1185e3bfc3668d1f048e3bfc06f85a30c7227dc43a887b11062204400884d055e176c32d8b0f188a1eac3d1821b04321e0c49e86110db6324462d49f79dfe3cec7c580cb0b46196c62a8eb48c73091c0658101058e0bfc431864d1e7618e442f8e9b0bb627da77fc0cb0482336c7668eb58596165477f46cd85323b1c2d187f110ea21ec44188811002176c441865b1d6a1b345874eff99e212ac323841b05963ba60e3800c9d9f37ec25486470b2a0b2a6e5c68f0d16372c2ed8f629d8f16dc14c4eb59efa220a754cdd513c93a8e75188ce9b4b13d46c94d7386ea213a6a7c2bf073e12b214cc229053214a44eb8c5319ee1b246a788c717b60bbc00f8d53873a3d7a6a7c1e91d823c9c5ed4cf78afe186c6a94c539b4a19fa5ebc24f19ed275e4cb816b118d1b2620d88f085330a643648c8513ae368472f49d7990a3d5c1d2849d092a0e747b88f748d930a64364841b083a3d641d184a311de071c526859b1b42182a364c229053214a447886c91eb2275c1ce83a3038e05842cd8dfb003e182c6d08cb68d93093c06982bb119e12b47608da1073a0e8c00f86c90059275e114800d11e30e941a4859907d23d5a46fccdf038e052c1d1859b0422182a249cdd508950e6620d84a7094a032c1cc801e8577034c4678a2d058e12b46ea8101077a136214cc2290afe0aec5eb829884ff1d2413f816c85770aec2bf822909260904294816b13ae2bac1748cdb1cb20e7430e8f850799124e46985970f1623042cf84a1005a049447842bb8afe08a42498bd705751b2609086c88577165c469802d0a5203443a488c111be05b4526831d0575237e0f4816111be0b2a249c22909262f5e294816315bf09047ae49d791a6165c01648f3882a268a364c0ff00a1124e46985970afe08a42a386c90c9a14a43a4859b0b3e176431c82ff005a124c0688647059918e63c9893d0f3612043468b0d0c723e5a249c39d0e9200b406884a7092632dc26c48d38be2314a364c57f0d911fbe236809108f91b2668f8b408cd334642364597874617bc2cc45218886353c225449393ca0b240f48dd486d700746b942bb8fd62f5c400427f83d20b22114c0af092608a456680af04fe0aec1e38ba3081e15cc6068493095a0dac1b28649045602dc2628577095e22a446085d9036a21844328b151f323c643d987a50cd6169475f436b815e09fc15d83c71746103c2b98c0d092623ca13fc0af092608a4566827e85f3106c01680d1095909fe15d827f098a0f1c1b5827f015e15c42ba8eb484ff02bc15d84af0452151c17c827f13ae22a477f85d90b1e3c5c70d8b5f1d4e1ed4362864d10c509fe17c8c0d04fe0aec7728dd485f30aec1148f8f04ff124c15d83c7095e0d2c2a38e9f06c6002420d833d095a03d417c8d6d01aa25242cb40af85760f1c057827f06d50abe16e880084ff124c11482af04fe234c290427f8cd209fc19f841b015e124c15d83c71dd119d67bb81968a430aec1e38493015e19a413f841b067e0abc3f78009095a03d47c342af8cd209fc19e833f083602bc24982bb095e0d2c2a384ad016e14846db8649045623040da82af143a218c763864d0f2a1c6440783010cea0ac2157c8631d8e19343ca87190ff20b4415786758c7619d2290c66904fe002415d86c909960cfc20d8493095a03540148f57015e0aec364866904fe14844638adf118236360ef868096930c1c5a44bcd802602aa364c66904fe0cf419f80af09260aec25786c91b6e0d2c2a385978b2e2f34630c83d1056363442646c98cd209fc19f841b092612b415d80af067a12bc1a58547115217643648597179a3d1c44146c981ea35b4236467594ca20d2334c0af05760f1c74f849306c6106c25680f505f33b9400f40af89260aec25782290696151c207843b098e11046ea84c51d9e31fc35185d91f223aa417c8009067e12b43248589016e35b406a822b022602bc4608011036a077c0ed81dd04ca06ac0bb88651f3a19a443987fd104e0b743648c608cd3141c694876712f21e9428a86750cd23d027cec7fb104a3afc364c6c91df923ce47984ac9d9f124c15d8ecf098e103c75489d700120cfc2568f8781aa00a47ab4ea9857608a46ea8ea9037e2302767cf8705760f1c7674f9b8a0e241278ccea71e313e6658a8f490f4624f438b8ea7055e20ba7cbc84f120a21da7cac5ed11513e1e7c382bb092608a47ca84c51c313e561148f87092631fa7c8c2bb1baa08a41af89d71e4f3c9c7724f87857613146ea8441095e151c7c3833f1152230477285d903be07741328f169e330b4c4174f1790c619343ca87930f4a24f478b8f189f0f0aec1148f869f1f0d7c7c3c9d71d533aa46ea859f1e4f126c7c84ea9837e37525d1c57306d51fbe2be836a8927124c3f784ef09e23aa47c782bb092a0f1c1b585731ead124e15d8ea90fde12541e384930dce2e8a249c2bb1baa125c24982290c920d7c4eb8f8711bd1fbe15d87ef09ee13d424a8f269f27375427b84f5092a2cec01647ef85760f1c3f784c51f2a0daa3f7c2bb078e3e541b582bb1baa3e4c7548f970af6004c220843b09b612bc4608c85037e) (ReplayFast.packedGroup 6 0x1b3c50183a50692165c1c48bc90f7d1dc615d84db0a8e19343c9893d06d633fc5ea8223003a022c3b8841d094e129406783a31bbe3a5a3b8c823001a3a3c5cc46cf943610be0ac800c88072e343b7415982b206f40f7440182ee2c346948b32801f21dc41f88030a0e0d5c453864d14ca053c3ca879b0806100435e8b8d0e6a2b6439587710d9e10bc2da805b001d3b3e1d281e09c4f257c4134d0f848a343a15dc4db0116151c15d85a30b7a2b9c6fe80cb0c9a1e544bc87a51b1e37e6251886e9b1f168c5478ad3095e0b3c76744a390ee368c41f42bb81160aec42e43b1873a337a15dcbd50946136c6fe8ed7037e0ec426d8dfd044606fc00e840f1e360034069824f05762f5c25681e907461ab41fa86331c4e377c6c5831d00ce066c39144a38a8e2f5426d864d0f3612046c78793127a3c6c77f8dfb10ca128c0e38df88947191c2cd859f0bb2128c58682ff05993bfe26d8f1b1dfe071c0e28df91e4e13641ce84ad1e77034c0064f2781fe032c25683a3001a362e12782bb1b1600b277fc4db1e363c9c77f84d89e4f032c08082cb1b572f5c6d54f1b874a165c46982f89e33006c72c4f17926a007a785c0cb09593a5e1fa8e969e13366c77fc39d0b3d366e1208d9b003d363e1b58cff119e217c0df800d049a2e6478d85d91b1d0ec60ac824d0296060c3f8438f89323b92007c00f07620e3a778c2950fe93b5e1738223037e05940f74eb58482336c75a4e75882a034c12782bb12ba0b3427981c500590a8e12682a28e8f093c15d43f186160fc21bcc5e506f214c209dc9790e321d1c36c86bb0e1a22b408582ad02760aaa6fecdd51bf939766ea81bf0b35322e1208cdb1915396e4f28cff03e20ebc7818e749a3723a468d4d7d99162b8c72e4d4598521a12687c04104c533de100859c99170b1c16280cb1569321e3d289bb07e12f56045858a976b0bfc1838309103a20241238ae3127d0cce3318332974f0a7c3f34b5f8b620b7c5694acb82f2179c6944abf876e145255ac1bf003d26ee3d289790b5e37641d98a8e81db141c3ca897905361e4c49e879b090234d43d287350d12044429883d50cb603b4275493f918e37ea441c30b0d191df61ce83cc85cb0b9468746db8a8e0d2c51380ae881707746a243f19a22322a076c4e9115a1aec25e80ed0cdd0a6e1ac85af0a290a664f18e671405037e14f82a10f75022e045888301be0abc2df82990a52042479d41f180da0eba084c40b0ef9022e06f82af021207c42df852901160a6c0b388c71e150a6e3f583f108162d1a045c2af01be16fc29481090d9207c42a386db02d205740b381a91b7e231c1ce8bdb003e03f407c80f30fe2271c4dd893f0cc6003414d808b015526ee14a8bb4927f1a2c26d8eaa8db70abc06f85bf0a5204240f886da8efb05ac4638bda8db70fc45a1840b83d216fc0b18c29073a36fa1f8c6b1176509ae18b828e83e3037c2df82988213037c15785c905320424294816b02c6231c6df8bdb073a30a2084c0df055e17242948cf70cfe2ecc0f488c681bf0abc20583f104d607c4205888501be20bc32f86db10fe220c43c82af0a8e2014117877d112a1e543cd87930f4a1c642408c110efe290c2d185ab0d922ea449f85d90bbe17742cd81b51e1218e408480e50da524fe39f887910a22f544dd8abe8efb037c36d81f11106201420588850a8e29c420a882f055e1dfc2d186c91da9102e0f88b5e862312f425d86d083e30abc188877d03e209ae11f851e83e309ac18888750db621ec2ed80df1cfa151c49f884d06ea102c3da87b30e861da43d28719120a14dc287817703e20bfc13c894180fe2afa49fc311082a09ac40080df1056220436d82af08161ecc3d2877f1dae168c25786c91472321c1ce8ba7005a36845f084d50019226e25680f5185d1df6188826b0db6037c5ae8801047e1fac15783190d9214a40b581631b7e00341ce841d003e01a4064805101160a743e8440b84d61b6c06f882b10ea3ccc43d431184d621d436d887b0bb6037c41588811cfa0abc2a38817062222e43da87b30ed21e9438c8acb0efa07c40b4840b0a5107c6415888110f6200476b8c110efe267431c83b70b4603940da859b0b3e1b641d1870d0c1607c40db477d84d63cb228fc1690efa14a2135c26b01be1b6c2a3851f0c991d96045800c8a3f39f43c9893d127e2c8c3448e7a8817168c62b426b84d6037c36d8e5b07e31b6c2c643198a3e1d9218bc06f04c90a0e207889a84d70a0c06f8e7d0db60abc2a3847f0b1a05a429485a304d60c5c43b887d1de2176c4a0889e862f05a4294864d0b4635f43ca426b905a209c41488070bb6227c3cd87930f06120449e873f0c221a34345831707e20c6413584ea800b001420542838a8e193406f86db0b1a0a0c72d8e7d060e1e4c49e868d156a08bc5da4ec781ea12b272dc19d1cfa0abc2a3882d0c9a20a441385db04ce1e543cd87930f4a120449e868d0d16044426d8e5b103e0dd448284e70a6e143c0fd87049cb7105432482490496003467f88f1095e396a141c6db01be151c1418a9f1cfa19341838ab58f2624f43468bb5156a3a6e3ca87a50d8a0b543bf89f78b4627da141c0df0506201a135c37504d62afa141c0df05061fca604cea91baa302262dc41d0c911b6e15786db0b6e14a40b580df02c636fc62ac3a51889)) (q (ReplayFast.packedGroup 6 0x2bce264867e94230e940064a0b83d207940d549cf8a0e282a38fc5c70e3e087c6e1859f07ca182a4e3c0cb15e6366a4e2c1651da52466342825f00de22f2464cdb51985229e0f08dfc8ea337146ea44c183a22182045c0170ea21302007c00f011616123bbc2950ffd1dce43e8f3310591dbe07b80f904bd108e3198bcf0b390dde2838731047608f44bc829b097a1b44396842306ee1ad21d8c5bb07611c260b781411e11108e1a884230e6208f411d86b4801f003c433461d849a0b2a217c20b058d0ade2528a11095107ee26289a682230ff4404400f90c60444007808b0a8e07ec15b89cf0b7208a41c78d1b003600743be861d1cb10e3e46384951dc90ade15b8547071d0ade2a3842f0c9a1e4c49e83330b7208a4345868f0bb20bfc15b8d7d073a0f34314867e856f166c15b8684885f16e425788c7098a125432687950f261cd449e8ee5085e1a2c2ec81e083f704440078bd50a8e0ccc0fd864d0f2624f434585d90d1e0bfc384838f8c9a1e4c49e838e8e1333fc4678689854600320fdc64d0f2624f40fd838e885f198c48c881c871f2c8c411411190c6022c0078bd510ba136c08885b90452103c26289e5094a1a1467f867f075e0e7430d88871e060bb474341118a8e16e4114811110be0ccc28385470c9a1e542dc838f085e0fec33f86850e62186c58b859b073a077c6a2801f05de17a6411822f0ff110be326879b09021a247cd8844871f16e42a388c7071e126458b8d8d0b3d0e3e25785e9106a0d5c68941fb918e16e41c7842e8223136c2dc8415022213144f284a508860ebc1ce84711a8a2f72088c85f09b619343ca873512f21054333860d0a0e10bc088863b0cc620741ab88a71232250c79183b71711044620a85070c9a1e6c2408793127a113c23f85e90d121a342988d29022207ec1ea84ea8d13136c252839d0b72351425380b70c9a10bc3ca87190d12208c5ec87f88bd3193426d8507085e1e6c2408793127a12bc2f4868d0a6234a408881fb07aa2ed41ab88a714ca04cc62f45e9918e088c25785070b7211fc34483d90bce17a2367c165048a09722f4c64d0f2a1c64411883509d60d5c453810b14ca053432182ab05620b3c6c8442f8b723c6c49f82ed044610ba007c00f10c503b61248d3c815f0a543fd400f8a8e271c0578e7d01da003c58f89d9052a16d659187f2815f02bc1eb4403852a1ff21ebc2950ff102be0078bd50482128c0578dd50b760e7466f8cf1062b291400640af894602ba172c547138902be6ea8c8b1b36007c16084931d6a02ba007c00f10c507d60c3802c82b31ecc591400f81da022c5ea819d0c1a151c46481f50d9e217473e81f50a0e0b9441f8159105a200c45381d5045e19340a7800f0f2a0edc39884030b690b962838e7d06e60b9440e87f50c9a08bc16a87950f261e943898719137624f452182bb0d1e0c545b6870901d6039412c814f03ed0b962838e7d06e60d5c453864d0f2a1e4c4bc87350f4a26ec49e89430d1e16c45998c870fe507d6434883910ee1ff432d864d0f2a1e6c3c989790e6a1e94395893d03ea0b94345868f03fe1dbc36887770bd20f5c1e88d9c8edf27f431f8d0c8d9f151c367886f106e196c32687950f261e9449e873f0d161a3c2ec82ff05463de44238e75001a0e940f08b2d0b32168406581c51f06363a367c19d0c1a151c28386cf107e05644018357114e054c0a7800f076e16d43b78773171a3872367c65b0a8e19343ca879b0f26120449e8d3513221a3c77889790cb61b3a599c2e5029e1b445c686e504ae10aa464c0ed0a8e232473e8b330c9a1e4c49e8eed0d1d2cce4648e7d01da022c2a38e8f1b4619343c9893d16661a3a747c547139f273c4124da3919239f407685470a0e0dcc32687950f361e4c240893d1a6a20d434789790d9f141c3678942990f2db425e82d91e91273e4e38b22919321945ea84a301da196c2a3864d0f2624f4345868f0bb20bfc78c8c8a8d9f16c464340ed81da218a251c5bd1dad10be0df8bd7085d0b5e2078442857716c416b8ad282b3273c25140ed811621740768ae70b7a168c26d808b0a8e05642078dd51d5212940788c0d075d0566326879512f2217c6d1883481db03b4045885c81db056411484db057603b443242bb881e04c66ea8ea9094a0e7444383ae81db151c32682bb02b237cc73e84db17aa06742a387950f4a1b3c74784af104623243ca87a508fe217c41a8131045e07d40768e9a8d9f056415d84db17aa1b3c77f88c9883a129c25280c911913bfe2a382530f2a37cc0ce81308803165c200802c826325e442f8835001a141c4dd83570262250c49485b102aa1bf43808e1d9e461b62367c2bb1cfa05643ca87a51be6136c25786cf0cde09141678e1d1cb70e7478b4e1d848a1074256804104bd350e0a68d429be7002c70e46cf857639f43ca87a5095e19bc2a38a8f10460b642d781d70d9d1dc61218df28d9f20d400683570da204c45c68a64880317c476141598116217443284db05761dc41148bd50a8e1b3c4f2840102b201041d7415999fe088c00682f702b110062078223003a396c0b285210bb22f2432680110f361e4c0d58481127a1002367c2bb0ee239f45ea8547095e1b3c74bc64d0f2a1e94747c82314861fe2367c4af0a8e059432687950f4a286c5188165095e103c11182291436) (ReplayFast.packedGroup 6 0x1ea439b87a3045e27bc02e86e50a1e1af435c86f70daa1bbc06085ad1c7a02227a3c8c70932171c7484f3799fe0da42534e3d846a197c1698c57060238f210cc2190bbe28ea60bcc170fe53cd60b48e949e3713140d14e9980523a623f7c3250d450e7e0148009073e035425645878fde01ac78d85870b7e0abc294810916853ca65ed84a71e4f07a4079801e9e371fbc2c282af1d5716fc75a8529118e37cc0b4815d17b60bd40798eaa957f346c6a243b387662afa78cc8c70cf605945014afd8c062bf26dec3e91b793c5e67f836b11353bfe207889b0b862e54776c1dd11811fbe2c28ead10ca0abc00786030c0a01ac2c681311d6a1fbc1c4874b0a8e19343ca87a5071600b476c852902d20574006841d019e129c2578f409db3168c61785910cd6031425784a89b2f3d0435084af1b2d2b5e0b48ad70cd51fbe0078415005a18ec44d83850fde3b6244dc3a519fe226c6f94131881e3ad40984ed79d863cd40064ed3898e37546178b9503ba166a763c3a303c13ad60b38b948b0b01ac2c24eaf842638e2756c06b1526003a74dc3a30f193a5e14488189d0f023c4b04e75975209ca6ffc8d103be0bea678c289102133462d28c5698ff39b4678881491eb0e7447a462380360f2c15b406b90c601ac007862318fe37fc6684c7f8b9231fa668c06b0c46003c2f685b719a23c6c2cd8597038e00b46c8c323001a1d1e20e874698ff1a9c6294623801e01ac63f84a38bda16dc25186231e6d31fe0078c7f00d615fc15785470c42186c27884f709ea166c2cc8ec3074a127424a8e750c9a1e4c016873f03723d6c6c8878a9ceb14843c54e6f82d637542904c7f801e31fc03582af001e39862f685b71c3918e632f86389cbb27941d7811d1d0d38766d0859b198f329429445d1918e17446634dff9206234c3108aa49bf30e8c6a48ec71175229e1d188a69baf1a6c6ddc20b1bae12544d34d8f9cc23ab26a4cae70b2d01ae0358862934b0b4c32f87a50e32315c15485a3134934f60b2877899e308d43984c878bb2382a458c8b10a69317e1d7877904c2057c6ea4a4b8a6a09a43724945904e207c73789ec8fe320e47cd88308cd30c9434f463b89e207be090811d0cd212b2035c00f00d618840f78aa50bda240c34e462b86421a220f7c06b001e17b43108d0f0b72168c0f785470d3a136c3268f8b0c531e543d28c570f261cfc3ca87a5104e1fcc40f863b11690dde75681a3881e129c743844a80d7003c03581a309ee13d425185ed0b160fd431982210059068e007894500d70ddc11481ef001e17b435386290fe20bdc2c58a4b09ea13dc34c84011f262a243be802d001a068c00f806b075d068e3158c5f0372068a525c7f10c520ddc2078229001e17b46438cff094e1df45254c8783de003c3538f8b0a8e07bc3f884af1d2d317e0dc8dfe94973c0c74383ae8fe3003c1bb81ef0bda1fc427b84011cba3dbc544800c8fe3292c18f87f08c47251427a83f48947006c62f4377801e17b41bb8623128a13d427b802d044218cc21183f50372006c7ad4377990e07bc007854708fe1a9c32687950f361e4c3ce87a509021cfc2518c7f09b613c44228d3d19e2208c42e82d31b6a16c41bb8ef09a7b21dc7bc883e99e3389c7a0863b8c7627b2544c3a51ed9128e0f7800f0946100419387f08947003c34c81ef190e1a9c5448cf109452a262f6836b151236e42cd4cf1864a1fc2643c00f0bda321c34f83211b75321e64385ed0b3607144818c7e990f0c8c34c84011e360034580c41d1a912a262cd859902922a22311c1ef1685128e67f8c7f001a3abc58041ef801e17b4311840f03de188457385bd0b76131c24989c7181a0d942d0800b1b1d07be31182290b1607bc249c019092507be00781ef003a34f20f7c01f0446128c2f681ef03be23420f7c1651732280c0f781b90336321c131824514222c9a643c0730e45188e2a3800f19e217b464386211a1e19343c9873f0f2a1e944bc85bb0b7a2b9c31185a30b1611dc70e8e9b1bf236d41678e750016090c0ad838715ee1a7c34e84f712f63ca273aceb51a1e211434f869d1b72136c27b8ed300fe39d409781030942168273ace7501613b4e50b8b9710713ad603488db00d228445114e9b8b7a18842f6869f0d3a369427b84950b42070c6dc4e8f816a39d60d482649c3b09040658c8b18d636ee1918da5005936d6336865f1045368e62b88229b1f36e434f4d0f89e21a723a5c41b0e95321e643800f0a8e363c68780191be6162c32687930e7e368c6c880070486056c5534d91801a01a46c84da3803237cc0378d91113b090c44e4d919e6200344778245094e014426d84f100fe21145cb845706ea20e2687cc87001e162c7ad85ed173205942cb859b0b323c440ef83a5001a1074687802d09ee129a1bbc3fd10ba217c411838b06ed363e643800f0bda09046c7801b0032032c6458d9b18d60c8c2cc81c71d4628426c7c00f1a7a128c2c54d8d80f2097a69ec5ed003e346e1ce8598990f003c6438cf18d4e2322643c36b001e33c46f98c870202346c12189349a37040400682451269344e046800c99e3090464380ff0202097a643c36b1eb5317e1ce8dba97ab257c4114b0982022c220f9c4810f06177c69481f30c252ed651183ae971b22f42658b8991da1a0a5abc4c911d21a02599c66316ad))) (q (q (ReplayFast.packedGroup 6 0x1435286a1064e2a4410986de8fe31fc42c447f58d4a2a4433f859109511fc60028a5103a91b360ea8005001e191635288c883ab0014007828103a90d9e46381e917290ade04b8ce2850316045ad857d055e16fc53941d586ce0754007847f0c8a113c15b85831b660a3425784731ce21df436687f905021f221b3c00f06ce099c0ea800508fe19142278415177a0a343278ab3095e1b343bec7fb05261f2a366c8670f32176c36688230ff21f2402d8a5d11f229da366c7f505262f0a322c85d06ce217c00286670a8e11fc43383f78bb620d4098c13110890d9e00782b70b062182179c645084d0ade5ad81d5800a003c2a381d510ea0d9c42f8133833a04ca0eac2b710bd04ce179825310ba219c41185db0a0e198c52e87b50ed21fc4299876106ae24a4407851503aa04cc11a86fd0dd10d9e00780051b660a3426484cb118e11cc61489c485e71ffc43042b7856e21d400288c91e3233fc1b3885d000a003c2a388671046141c4648f19047e1ffc2ed8a5d0f6a1d843b4853302ee24bc1398121065e00ac1fb82f30b46171468089e285e71df46a242b785e6003c00287ff056e21aa179c00f000a0a3432788c8856f141c00780050ffe20ec414887f0cc608fc2a38e6d109639a4366858518520bcc264839d1cf20ada43ac00f000a16243ffc6ab1ca2231c6f747f384fa204a002c00510bd102620784088e070a743e945d38d421a7461a83270dbd130678b8ed4800b003c002858110ea2d6a204ceff1da9101e5dd8904800b003c4f8876d00090ce614887e483e709f440c400590ca001442e4089811209e2002c7ff13e2130421088750a8e11fc28385a50ba62a7c0f9881f0fee202c32f82d50cda1ea43b086e91c7a25bc28a83390076053c00241f383e6201c13e87f283e7197c54f85a50a0e151c62b87a90f561da437481f3080e10247cd87a90ec225bc3d187170bb21a8c17f87f90c72053c0a98b648ba71ffc2e9858910ea21141338547104606062d28507033a197c62b87a90f561d843b481f312de1fe4117814f0dd2101c20486b90e0606044ff47ff898221d42e9884b1d72174c435850710ea1ffc7348829001e27c42c4819d081e151c4f98f9b0ece25e43d286db1e2612bc4f28443075e11d45ee49f384ce0b5411785070cbe103c2a385d90d3a1a8c32782ff1b1e110c22484af00a63d0475887a903f21c543b486e904b214d42038409029e27ca747c8051d0b0a4c3ea4e1984fa20226d9c415094e129468c8c248983174c43284c110cd36c625681e1009a03546b8c0291e29350e13e8810968f0f2c2eb4875801e2d1c2078875055e35c46a18875055e2d1c6ea8d8382d62e526b8cb4710ea0abc24985d3055e30bc5394d438886397432786a090eb21d45a3840f0ba6350c6068eef045212941ad85d7088237126a1c00f0eda103c2498c611e3e319e0f8824500da35c2630c74b073e0e225ffc4151e2e391a5a3c9f1168e003c5dbc5811df52d1e47d89f0961301fc6714af38bb6360a539c5290d92058c62248fb855e08fc50e8319083a106c2948163001918ee20a800f051a193c350869d0c76259447d49f79e0a1de24d5c86103a2219a098c3fd06ae3e6c4d587670b52169c098458592c201fc2c249f190ca174c411885d106a263e43085a51d0a244243ac5d30b111fae0a680531d291306260885c8dc7198c37186e913ed174e42f800f1366219c432800f0ba61db420785830afa004c5ad8a1d0f621f46039847518cd1db6237828c8ebf08d440746ef86ae1b3411586e50eba1ccc4948d4308551b361ab825f04ba014c0a6898e8c3704fc00645d3801e15f44d985d30c9e188430d828d10ba39f42c1850710462d6c0678a1d083a106c2cb859b001a3b0c366892f011e32f22e9c00f0b062d6c00785d30dde208c28389b31cfa160c2a380cf0caa287423c83fb083a106c09dc23f0fc6211441a800d06ea04ec4c48177125e01fc051808f08aa09842008741029a168c3af413b86ea2edc18382d30a0e1d9c3b689790f4a1cc439389fd1a222abc4f685e70275033e3f18845106a203c1ba83fd019d1bbe007857d0b062d6c20a8b11143a1bbc68c84ad094a03d41b58ae71b7d0a3620a828d08cd1bbe20a8b111aca11b4612874b0112129c782839d06d62c2426c45d3801e15f442e41318e6a04c450945878012026a2c2ca7308aa05dc3a0827304561cc2098c13108550a362328d19011105862e98af2826303ac04540cf846a2eec6d84089894a36cc256400f8b0a0abc035800f1d56163202ec529027e09ca007c0890b0e017420d841d001a105442686471056220432f8585055e21d4007854702ba14a41ba8ead0bb2180c3028593005a052c76c81770f521da429b405d8b0a0abc0078ead0c061814016805d19fe129c25280cf018a0e74006801f02c22e5202ec00f00d6161c2c282af11023ab43018605005a04c42ec887b10ea0a3402e8f2d0fd628745a3405d909a12bc41582d30cbe19bc3d187170f521da42a3805d0b820e7448284ad0b3e19045ff428d80d6003c31d8e18826304c477f828c811301ac2c6405d907a21341fe84af10560b4c32f866f0f521d0c39b847f18c20dd41a6835308aa1144506810f00a600bc4008a1d02d23ad440b8529003e27c4665847701f63a3c3e8402f805e0ff4169865f0cde) (ReplayFast.packedGroup 6 0x136c19c881f105a2074355852d104a25143a083570a9a24544bc8b4a897716dc6d043399b3212ec10d84db04a60ce45ad858313f218be427887511090ce63548b9b1b32086c35484f709ea12ec26d82530c5e0f645b584db043612ec27a84f70d5218bc19c86a9134e12bc48a462f909e00b443785fb06ae15347bc869f0e8208141058979144e108a30acdbb1931172623c86548a5f079431944bb843612ec41f452d8afa1722286c3d916b512ee5a883d98d562a8a10dc82309b620d410d8844878b1d047bc43058c5e0f1431a42d1986a00b210dc65f045e07de1fe8375143d043e287850d0a0e197c1fe81f70b5a086c60887a90f561e8c3a187830e2e0b4422a8451060a2bcc087430587b20f3c30a410f821e13b43aa87590dea1b04083830317b10b46296852f1a1507de32f82d1045e07dc25d8daf060a1c4418389b483ef197c168822f07fa27a43d487a30e6e1d0c38b88fd0d7a1bdc38581f7020e03040858452860b197c168822f07fa36bc35f86d10e221c5437c87070d6a1c5c39f87a903ee041c5e08c9f060936be36886d50d6a1bfc02c82590522055a182c2d10cbe19b44af83b7045e36bc085830517b136be27687550eb21aec360830317a5054e2d48153124d36660268862999f30446674af59de62bd206dc00701b518ee20a863a856f001c15b4d39975234e2649c3251925363e2e38ee49a1f15347cd4ccb87fe332a5ffca8517fd2ec61258dae930317f46878a1913021a7427d897b0a8a00b410585a11b420efc05c43f18cb60fc201ecbb10079333e32f8cce938f271c00f4d8b881e39ba69ec0d31b15036e6f080da86e3139c1b847b98cc61ee215bc24b056d08662a482189a7304747804c938c12324a69ac1c71bd534ce2a58d34968313d46fc4acb8a9e2b2a135c26b168134060058e4499b3103471f4ccb8cba38021aac55f06a932f62788db6974b064c5d2462b8c0a18aa657c22f1df932467418cfe933b197c4ce4c23824a3b9a5ffc1ed18452f0e2278e4090b7103c42d4bbb88e236625a4c2a516910b5e26282d688bb0f9c22e4b9d848638425cac6871cf92d9619f8cae950b07b466547f181da060c1928e168bbb177445645978b6e165a367c863051b0a843e4404d809a1fc45428b65082a0a344648b11150236cc463867b0cee2e5477d86cf00190a361468b64972b105467f83a51be629ec2658db096cb2a140268b6508fe001433389ff10c2217c1fbc85d0a9a0fda4ffc5bf0a4627fc2924b658fe2219a5b0c5bf021214923dcc30714ba1ee45ec4b33883a106c599815d00192cce20d891e8107020c4094ab3909227541fb8846950b013400289f88b931aac2e443df8c6e0f7c1fa47f1809a001469c45c982c2172461344c18de603020f7c69d0d4236942fd81ee8277105423385b70c92149402481430019013602687f117fe04ea026c13b000a194c542804d02761fc420a84c0955f2fb4553ce3b0c9101363f8813b082a001478b8649123e050c128804d0092257454ac38512752a164f886ae94e705a45014a2582c6336244dce9f17dd1fc63f8886483e707cc40147f190be001444d89f30fe204ec00285b70a46149474f816b02c636fa3f8c89b0fe204ec00289f196b616dc29185251d3e059c0ae8dbe913704ec002889b14e6208c002813b113629dc133883508fe197c16988450bd21fe44308293005e12bc67f891f029a28941a9c37507fa1c543a186e904b23de422a850d0a1e01640878b60805f0dd41fe865f1e8227c43d48353069a1cdc3a18a0d1ef21154087802e94ef1aa4329489b921604ec002889b1df529ce50e841d083600340b1891e913705a46e68781123e191c2e1889a944b1ea445a85a30a4627fe74f83678aca0d9a4f9c6af0ca527c65428f4093c73a64351498f901e0a1c3e4480990120a1c3e1413b90ca217409d88351046263c42f428d851a11cc4e2c7f913570a4c3e441ef882a07bc016413b936604ec3f8c6af05e51b8e43284eb90ba26ac42f413b89d604ec3f887f905261f245de86cd84fa203a09dc85f10ce217428388650716208c41a884507fa04ec3fc85e916661ba43d987a91d4e324459188b51a222d7c2f384e91a6504ee00286cd0276195a366c7c9050e1b34407413b90ca217441a885f10ce0e2c42283fd0a0e13ac2a686ef19fe04ec25380f305f62c44006824500ca34f4130413b90be141c432838b106a21141fe854d0dde0d5c1ba8823060e0b4c323841d0dc600343af8aaf027617640ad8dff01fa098243ac3fd0feb2c8c59987b28fe7156c12f82611cce3c9a3f8c415143a36ca366ca1d0c7708fc20e841b197a186c553455b808203c403c44eb86d6371c257847f10be219442e88351046219c1c58f8d17aa141c16983071e8a0f643d487a30bce1cdc38b82db045617a216dc2ab0dd2042c1fe84ea845708ac32182db04bd0d9e652859e85e7001432941d58a0e0d5c17940cf8ab61f92007c86510ba208c1c58507019d0016007800503aa103c54a84c50c9e111c4f2844301e222f411441d5800a003c0ea863b06ce1a945ce4367801e18ec0ea80050d4a2ecc15783668c771b34002800f03aa2a4435286a104261764333854708fe1fc42c1863b10ea0ca408e87f5095e1fe43f989c51a8604c470c49c5909620ec43583571f3628945094875801e)) (q (ReplayFast.packedGroup 6 0x1af2098c64b001e04c40cc83c5065709040e3832b1cae17bc01680d105960ec466d46458d16196c43243c58262192c007824118b60f122f8c3fd13590f16325800f026209041e2432b8be2071472b41998332192c0078131065619143af47098e1600b2195c1990c96003c098832b0dc6071c12082eb19ca1dc416580cb117a097476087088657192c00781310482237c478832b04b923d647a801e8657336c173839d0656003420e80d311ca12b46428f5691e3192c007824111e205bc20581eb03d23b0416248f18c96003c12081650656003420e80d311ca3c244788c850a0a3d5c575839d19b523962eb8b4711c923c6069841d048237ec3a384ad0566396a195c3a508360cac2eb8b47079233fc5f38b250a090cae20d83a5147223c42b2832b1ac9237e12082eb04ba090446f816f03d63b0457148df82ca231c4cb85c511de271a1e2cd05001906661e2864b001e04c4120862b13e2237c0cc8adf0482058c6f448df91f6289446f4a1b803205ac49048df94522fb446d43c58c96003c09889d504820f1446f857d0b2e18542db88d30a4a058c0b58a1b1916336c00f8eb706622bac006841d00d234f250dc39d06ba0f1c7b348df8262192c007824111be3d724f8c5811b99275e1208cdb19ba097c0b5806f003d237e1208163038e237c2e185c11b350f165f68d05078a15f4512800c878b1abc1e249d58b7e275c4dac529045214924d2c5bf134a314c33d88c7037e3b94760849b89360b224d2c5bf17b62a246a988e88e071c0c3f64945848e09ca098c7f902622d7230ac57d17e504c63fc81310b02192c007827d0c2a203a47ec4f70feb0c8c3504615966628a20b0c6a517660584474413190ba217c30a883511fa1fd443386670a9211fc2ed81308c2b185443048fd8fea192c007887f8d4a21d65c68b570cfd1fd630a87f50dc520a6016871186461c423fac6150c96003c3afc6f70e8b232c3888715805a18ae315824f01a631aa388c0d1149a1c2e01384f71b220be61d282f88c5718140e2862b0e0f0e942d046f789ea320c1d18603120e23bc74484ad06d62d1c375c2c10b391ad6526800c8c5f0dac5a346158c96003c30a85d18d56174466246158ff22194422861510ce1ad441a885d0cb600ac014864b001e09f440782470c5e12bc75183a30bde3414483800c8d6b1fe4325800f0c2a1ad42828123024a1baa37ac24f15d628b46b080508dd709f44b3880e8d6b1fe44328845106a1854433885d0c96003c32d827d101e091c682862f095e233c00681c71c560b3415180d11bb918d6347868b05fe1764151462f87fa38bc4f446158c96003c7b086a91b4a373c4d945b587463c2c6a44533804e034425384ad077a2c1426c82cb01fe34f41d28ee88a2316043c044538cbe198c44242818cc608d458e422b82d22894099400f801e218a0fbc5bf02122d841578528826706cc0d78203033500be24a88c70cee2cea007c85f1046003c283802f026607dc3fc822b05022172115c04d1632141c26d86af10ba08ac1e2c8fb0ca508ae3208b4910ce219459189a50f6507de3fc8645009a13dc27a84db108a20d41158641005a219430283c48267141c02681330a022aa43fc885d0afa07dc11f8d25144a37340cb41f78a0e21742be85b70f023bea099c04d09ea13dc28886a9154631ec2838f4c801f217c411804d09b600bc41a800f03ee1404554813308a61fdc428884b1a4a2c8c2ed81770f6a1da42a9853288a7003c0fb804d0a022aa443087f91a4a25840bb807f07fa136c22987450e8612043da8b230aa639ca099c02f106a003c0fb86150b6a1fdc425880b050a1f7c31a89d5026516d62da8efa85030a045b045b5805e013441a800f03ee16d430a862f0c6b0134280828102d228940cd81ad044e079c3c0462f805e013441a800f03ee16d430a84db0c5e154c099462f90fe198c6e58c7f0f6516d61fe84db100a2a7c3318b4f0b69185630a804c83ef07dc35288c90ff107de02684db03ee013427b84f50ff208ae10d802c81471cd43d28731143608aa02fc6eb00bd003e026800f014616163ff850c8147140455487f90c2a21944b08d250cbe21141fe83750b0a151c2a6865710ba11e451280a31e6a065a30ac4db03ef219432f88450ebe07da007c04d09ea13dc354800f005a375c19c400f8d52013427b84f51546144400786a9154629dc2be8f4c8a2300b41fbc3250671003e288800e84370c945f088ef143900be0178862821f17ec3538614805f366410d885f005e094c0878b5b0a0e11fc317866707ee16044ff43f790e20fdc435462f84a62d6c28386af158a2172182ca5b10cd043e283825316b6160c4f8885c805f13dc27a802f0a0e1a94016885d0b7e18146d0869e805f0c1441a8823108a2194129847f10c2043c25e802e878b203c18089a507890c1627b84f50d5200b42fd8339064a0814317857d060918be2838d428437086c42f43398d5217ec34f421b9b32086c19c862f105a18d435a882f105211fc1fb4635905a13d427b86a5005a09f461a88068c5f366419c88350436136c23f86350c5e1bd442588510d6a2aca37ac3fd0fea219a35ac28113fd18d66cc88350436136c27a84f70c6a213c352802d04fa30d4405463587fa1b3443286a50ca6151c1ba8a750bb22a8434f452d84fa330219ccd990436) (ReplayFast.packedGroup 6 0x341d28be70b3212bc58285a315d6091c0f988510c3e2014442845115aa310a0f9c5330cb607ca299c5390f6a1ecc3a187a5022219ac29945399362203a088c80b0222114224fc6890f9e00b21c7c3e707d614fa0e0c161009a17d41c7800b049a192453d849f03810e3e58088db0a722c042fa8161071e0344092800d078a25b21c7c64902c221d41c785048fff0f245d145398bea058402685390c8e106c20a849f11aa07063ff802d03820b3410983831661235647785399aba14e2469c0d10fff04945264539809a268c2fa816113e615cc3ff802d01a21bd400683a517ce18bc2cc82290a721d2a3ffcc9b0c0207142d084a1074a237c3ff46f58246049437a47cf8c0207142d087cf14211d1e104820d0a8117d60b0804d1eca17d401580290c8e23bc24f81911a0d17d602684eb009a05841f383eb0a7e00ac5148c5c8b6b06fc2de859a873300341d2878c856b006c581416187320ad40268161065613ac715890a8a6709f44014399856a05842e8804d0aee17d447785b4856b0ad4026839909d70e8c2ff890689b30f941f08a08837706ec165439982c20ad44778b010c92353c00642b5809a1d1c2b9857b09b209340058007073205840e384eb082a265406882cb1a6a14ec0a581e902ea0ad478444eb849a01344d18533005a3a042758c9a8e8f0e644f94533934614ca26cc74711de01342b9839902c2136406982c1001a33fc31788c089b301342b9839902c212b425383bd074a18bc26c8da101fe34f40064747873205842fac04d0d120344098800d083a17d2344c89b12f624742a045f59346129c2568b05077a0e9426c800d01fe093c2178d3c873305841cc824d0c9209346e08f47038e1a1446a82ca87332c0446d8b010c920afc25384cb11a600320b0c3990ba21d1c026857702c217d429f837d0d110586026857702c209342f588fa82c31744026874702c22b9c00680cb11de1cea459c37d11650e66026839911ae26b44dc862f15f2013446b89b9073226b431781609373013446b83c5135b105446784a70c9228a41268e0d1849235e46b8399009a26b457c83c50c5d26b646b804d119e17fc67f868891af0e6446b89ad0c5e01340b0c161193600b24d6c8d70e8e01340b08cff132b0e0c7878601005923ee2a0818f028a3daa46bc8d7078b132447488c7099622f40df83c491af235c3238d7d0b8a0e74786868491af192449f88d711e3171c34248d3917a293a44dc5431a9a14fa1ccc04d0ae60e644f9487f87ca0f8429f43e98a820fa42a14399809a15cc1cc89d50b7e2eb444d8522873301342b98d0111e2233c00683990baa23ea404c9a5005907460e887d28fff36ac21747cf849e2652067c9d3019d0ad666d82b5150a0efc25440cf819e21a23a2c65b0d1e26e456941118222202a35ac01d077e23da0e8c7cd0f9e07443e541ef8a4e07ac2914161826203443a386b48263009c01482f8809b04c405684f1009a1aa40f7404d826202b4278804d02c221fc37b8131015a13c4026887f0e89058609880ad09e2013420a81611aba18ac38487fb882a192464182bf12b91c2e014870a8ebf1ff440288031b0a1fea383c01b0032175a37ec2110b4107d6049875f16fd06c61108187036102b64698efb11a602b437e87ff026207d402684db082a160c3648867101200441158b95163e1ed43b08b1102660534383885f101e217428389ac8e0f21dc43785070e0d234e37e8a8102611bf609880ad138a2d6c364c583136d10be21782ca8c6f18dc3168207044907d637e86c903ea1ec2364c0ad0ba204c436489c709de13cc23986570caa00b431088d2938f04c423984151b661194233836b1a3202446ef84ad01963962479c09900591bf609888f30df926b632d89b10f6a1d8442e87078a9a24a237ec0ad0262160c36dc9b7138907d668f8130815b02b40fa8efa815b07d4056898e82fb160411540ad815a01340fa84db026211cc4db8b0b033a242c12988670a8e208c42f883510ba21844078b3f060e141c59483570f6a0a040be87610a3214542d486fc83eb04c40fa84150db507d60fa86af026202b402684f309de00b40c3870708be19520fac131082a07d436dca1d16b507d609880ad009a13cc27786db08be07d4383c27704f20924125832f0416084c383800c8db704c405689ad009a136c20a8f830cae061c4e386db162208fc4978d050efb025c00646db8efa3a3c73887991396151c20a85db0a0e1a2c3da87610ed21b6c298836d0e9611a4324826d15e9272e3318c16938f024c71984690416084c68c85a0935b01342778415143a16fc4ff8a7b1eae0abc12484950a5223dc0f48bda934b091c18d8d6291f7148c342835d11d123c626588c712ae2bc2056c131082a268c05645ef83d205d2275c1eb02e902b62f780ad09d5239610381b085fb07b417e48df83da23923b8c09313951b261238bbd16fe13bc71545ef815a04c43648b7710ea17bc098475f92f609da364c6e308e619542f7ca7b071f1054126824f001a0e941c788bd0cee2bea1c7ca89071e293a056c9a50d5e04c468f85ef015a0ec62968d6a815b1054324824f049a11cc0098651001a0abc1d283490d920ec461780fb019603fc2568463015917be4d2849b8d5e2b121d8ca39076212aa1e2c49b1dc90ec60658c2e84731aa455141998472))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222a0c4c02d051230d44094087881e13140438e4f0cfe1a0c45e80f301fa12ac6068c58810f131402b84f1012a136c2078699010e14841a5885f108a285c01b807f12c2203a043c09509b613c434c8403111637942ab864d0f261cfc3cd848106ea285c4f6807f0c7e14d40bb8278806f155c32687930e7e1e6c240872b06ea285c1b789ed071a305401b80870c7e0f44458413b8c56240a06ac22302ca06ca04ac09509e22b3406a8c9103120be40fd85711cc210ec09d42f9812a06242078b4109e22b3406a8c910bfa3bbc17c84c71baa130c57383f50b362e646d081db001a00b43188327022e15e45dd87b085f339745664189812a035427882f9031207ee566840f1176129c72e811d03f61a2217cc09509e22b3406a8c91081e3bbc1fb40d58bfa13c42fa88a70e1e00b204ac5fd01aa025417c84c71da606246a48e9308890be617c8095159a32442fe840f117639741c1844583f614fa04ac40f0c9217f427a84f70f0e02543d383831e1e07ec02183ae81ab17f417c840f01aa2b3434e8c911dde0fdc5a08383190214fc4bd820f0af2188408e83270b363aa40de819487ef2b3472e81898bfa1a7402b84c50d6503562fe82f900ae13d427b89030f0e06242fb839901aa0fda1ccc5fd07320e941c18c8112f6082450c86210b350e6637a8b17041628620c4c4f509ee13ac2fe878712060be402b840f088a0e0c0c48009074a0e64255801b164111167c0889a83130e0c19e818905ad10262af886c83f7147411440ef8c122a4a06ac013081e0024428853f0a82288c255833d0326111406a8e5308f603bc05541f18d4e07ea04ac4f509ee13ac04a835f07ed07be60588228313103c22e833d0686288c62c416d99e6110a0a3c3f50c61025627b84f500ae07bc293889b1b1605b44818913031202f202bc095081e051c278892314c20e041bf85fd0c922b34702832d04da25ec02b8f2a828f025420781f10bfa0be40a384f509ee10240168e931efe2dcc46b41478bfa2b341578c910706320429f8147041e3172204c2f9012a103c32485fd09ea13dc3c384eb0896288c0218a1085f3103c3248d5d0c56093c3a8800d12060be21fbc4f509ee22ca17bc3430a7d0abe30389e2843f1aa45b442158be623aa0f8c095081e2f942fe8bed145200341d28b2703c230d41fb8dd50d4a1e3c5da41b9864a3bd20c3c18b1c2d025604a84f1042a103c514876c82e3325c13d4095842a07c4352840f02e21c2c5f28095055e2fb4006870306be235477f409582e207c43528215030e1c0c46a809482e305c410a8bed081e2f940f881b90d2a1e9c00641b983e2103c10a8bed17ca1a94384840906be00320b8c187081e08545f281f10d4a1c2435481b90cae087c26d84f50d321a5446a8389143a05c4606843b0f1e12ac0068c970496338a0b8c2f702e21d2c006824b19c609cc03f803f075e12bc6ea86750b4635bc3d487431e962dac1ba8456843f07c43548215081e1a9438481870372195c5f2821f143a237c00c8c610eb72fb4006409583e21aa410a840f0d4a1c240c381b90cae087c5f28095047e319c18a421f881e3bbc21d8cfe812b08540f886a9081e1a943848187037200443f888df003a00641fc8c61070e2bdc6ca821f1752025400641b98b1223540024187881e07c435282150e121aa423a86570b12001427a84f70d321a543ad802d1ea6061c0dc8dd48e130c7c3158d5d19061c2246fc40f18110abe10a81f1081e11d432b82af088611240338a29000a13d427b8699092a0e240168b711d19235627a84f70d3200b40c3827904e6092c589470b881e18ac6ae870b11a9236e23a85890cad2356016875189ea180c45340f7825a03dc07d84468947103c74c83890eae391a128c00900160944522421f8d460014641802d1a9a239210ac4a3131d06e60dc821f0429128e141890a85e7019c224428388ea103c67480730ea211d414182290cad07c625182f303e1128e31588fd12021b7c34e41f196c60ec446a84a30ca62b1400284f509ee0e240f88f2e8947128c61a88db11fa0c7c46f48db89460bce61a82f30d42320c6e742f3986a0bcc19389008947128c47e862b11b6237e641802c91b7128c611869d0d37180c46544a39e4a194c00284a30d36103c3d884750ca216241578ed308852356278876c83e3103c58884f70d360ca4105878711ae1d2c0f8800c89472a8c4d984f71b4a3be44d984f71b4a0b4425185ed0d3e369420788d50416081421185bd1baa235c22184750f61235e60685a091ab23ac34f84f7065118063008cbe91a717fc74d48b38706226a43ac18b1abe2ae2428c87f0686226a3ffc04d0ffe08a2405ce130ef11f3e20d83a51ae91bd630085a0873f12b425280f5073d07060268161038213dc1918acc89d7002c01683830c122cc20e0c161038213d438a41c182c201342fa86f509d607043e7476f8ede04b23e7c04d0ae61bd402681610bea00b40b0804d0c0e23bc00688b31522359237ac04d02c217d420e80d312b517d61908da689d717d401684eb009917d60b0804d001a14cc2e8c6891b4e00b2299c60706fa14fa24fc65b146a1a2a0f9c40b05950706275802c82c3058402681c10aee0e3c0f989db11a600b20f9c04d02c207042bb838f0ba2136c47789a30bd627442da836d1cb2032c24f84f30dea) (ReplayFast.packedGroup 6 0xdc0c7800f0c0a13dc27a802f0a8e22242df8b611d863c446f9800d17da222a017c2ab031e00bc10d803709b618ac278800f1bca0c9432687930e7e2e5c03f8e33168500be088836d006e13c4315800f0c9a1e544bc860509ee13d41d78289111623240fb802f10222afc28385a30a2a0d2c3a58c451622070c24e85a0822300dc26d84f10c56003c32687930e7e0442155c62b09e200dc0c7826b801e00dc745821b1de1063e0c7886305f20db42fb860509e2136c13582ab0c9a151c14485410326223a17cc4f709ea13c41cc89d084d717dc01b81b9853e1f720c7c03709e218ac27b84f509b6063c3598a19041e1a246d08c810a8e168c1b681b90c9a213441e882b11020ff422882d315aa36d20dcc79505561e9441f8c571039063e4318605037219342a386010e8e15045a185a1031e31520dcc1b90f261cfc01b84f109b609ac192820f19020db4088c289022109ae2788a19108a1e4c39f860509b62fe41b68c8117c63bac1048dc30b3600642df86791a4209aa0dcc037107600dc1aa864d061e0db40dc832505f10d562a3856b0c021f72187c60517c63a2a0dcc4db0f261cfc01b84f11062115c03f82f9037238cc5aa42f9806e3a2a168c5570ac621a2155c7930e7e2fe442241b9847e06e2111c55719a5088642f88351ef22112100c835141a21120fdc0270056174209dc62702750636192818d049209ea0f8c2211ef505b60a68eb2828f00a41d18d74812b18145494087803600643c685d7074a3c72035caab0d09015e29286310402329201bc05710c6021c04a8057006e17b4035814703e205b42db859717e6286c5778f951dae3aa20f8c40f00520b442638dd509862b9c5cc83f50c62076c0f281e3118228c4006416d806e07c42f6808706ee131c6ea8ae705562e6401583a3164d051e01b81f1012a015c03585ed010e088c0b68ac7192207ec1c28147024224ea0fdc5ed081e22ec1d184c71baa32f457383dd03f5051e04385ed158e051c016416d806e17b4043816d0d450b4667f84a5094e0e740628ae71e0505b601b85ed012a015c03581f1044605b4193888a844716dc2cb8b810a4a166c3188ca504421d220b6c223006e07c4207816d0aae19343ca87a5055622ec2578f3c855700dc0f8809500ae01ac01685ed010e1a8c0a3c40f192208147778e5d098e130c573814682db088c02b8087006e07c404a840f0ffa209c43485630c9a1e543d28a430efe12bc2d18cff1dde05b2111c087006e29447c541f1810e17b43a888cb0d4500de0438095081e0b441c482f9006e0c3c0f882ab00520fbc2578557044507c60438095000a103c58881f110c90c3e04a89d9075d0aae0438095000a103c58881f100ae00b4359896483e3103c2628f3703e100de04a838913b200dc2ab83ae806f0e2402b808705f2025400282d1073e0fdc01689d9020a1a1c200847f06aa00dc1a58d8b0a4d00de4078861104608d432687950f4a304432f879b0e561c644228c07006e0f3c1f984ed0eaa1d643a986bb0d82333c16c80e5061e0aaa1aac8610c9a1e6c39587950f4a10844118c110cbe211442e83750b4a1e5c1aa866d05b212fa200c09510bd0fde02b808707120be404a800510ca103c2628b6119fe3bbc29043ef99fe129c1c2811b12750f464228d0f10b90e7e0438095081e22ec1d1839f09860e1c1fc8af68713015c04a808705a20be41c486b307a2180c1f785570c9a1e543d283f7081e1004411865f1b2d100604382f90712015c35985d31d2d0fde16886df07a10fbe0168a9b075d0f4617c838900ae1acc043869c875f0a244094389812a021c002840f098a07c479b8be511150be60438dfd05f20b441c4860310510e260438dfd05f2015c54942f9898a171c7b442d180ae0254043862b000a18140138a9303e3103c2628f1b19fe3bbc1b08f291759062632182aa810f015c0438862827708042cd408789ea13dc1e885570c9a00b41e8855700ae13c426d879b0e561e543d2840f09ea13dc04a808703e206241a583af07a20fdc1c485ed00d60be409d843b0b461004006824500da111c23d82d11bc6136c1ba8a17071a01fc1f780510c62128467b443b98ae207c01b8a1d100d0fde4278037143a20621e8c3af012a0f44326856f0ac61f9c66a886887a3021c0f8809510ee015c27884f50bda01ac17c81890276209c27b8389075e103c3ca87a518ae168c200800d048a01b4223847b05a22e9a1c4c09500ae13c404381f109ea17b403582f903120d2c09d83af0712103c1d28a890eae12ac2d180b7148a08fc1e885570c9a1e544bc8dd910de209471e881087a321dc4138e3d10250ebe0c4834b09ea021c04a805700d607c427884f709b604ec2018f8b005a155c32686291bca168c2ab864d0f361cac1ba838d07de38245a1418989ea021c2f6809500ae01ac17c81f109e213dc26d840f0a421c540c442f9898e3754261849515ce0fd40fdc59d03b618c20c4c4030aae19341c4874b1f1618a42d1816d88020034207816d075d021e02b886300ae13dc27a8095010e1acc09d81890aae07ec2578865044719343ca87a517a907ee278805703f6103c29080870276088a168c07304be0984733816906c9088e27a84f700ae13c4359802d012a181461a878f0d3e128c1058c0d196a16720fdc057010e13d427b86b305a2)) (q (ReplayFast.packedGroup 6 0xd9224ac5830d562e1a01fc40d089238dc01f800912462eac234447d8b06195a179c47508260bca22ec68117161a0a222c5a71a39073e049807c833f249c3098d37039e067c70f443b90c2217c42981d9147a219a204cd6910c9100634c8e3487ef2a146fb43ef8af621d21eecc650316380c2bd80a51c2d0f3e3f5842a878b2ebc37e43ad82460e621cfc64706910e6627f802f0a090e261e584d2870f0ffc1fe884286ef16945e3896e816b01d423a8dd101690dae120825f19ba01d40f5801e86ab11c445143398c8e2efa093c6950d2e049a193c02f0b4205245938db90056009c59a431188ca11a427c84fb0092003401686050f410abe617852902d6058c6df83bd003d08567768df2835b05ac29240d3853e1fa2059c5750f01022618f86a0810f182434e40378bf619a2017c037005e021c044804d03822b3464880d3055e0ddc6bb80b3082a391c23384730761034e044802f006e01342fe869d159a085406981c1010e06b461b8d77064e105425384670622193c2a04327806e02240e08087005e01340698215035a02ca188c36b0c5e3d520d6cacd06ee0c9c1d18af90c46234a059c037011200bc02685fd0d3a07045668c91010e06b46bb83290706045c29f857b0c9e004c05942f998f219c2157c037009a15cc29983e9035a247c5f6861a835b00dc0e082af009905fe2bd8652828f0d0c1c140d3806e0224026802f150502264318089082a00bc0bf81ad01a636f40a38a9281a706b40bf802f01a6180c2cb8a9283b715c429f40d3835a05fc04480370c060e8c4ae8c830dee241c06580d30582003457388c0835b05fc0448415005e06b468f8dbd0d3a0e8c5fa41ad82fe022401787fb1b7a3a64563417f82fe02240178087005a0ce43888c91035a00bc0438089082a00b40bf871105f106b60908a9482ff02240178087005a06b4090817f19220c4454a41ad805e021c0448415005a06b404c8467006e11f474383d6835b0224043802d035a252404887be835b0c44044802f0d42021c0bf8005082a00b468c838507de002c46386770336167c65281db035a3bea188c02f010e02240bf841505f32b341bb8c911c8e222a0bfc415127e171c0df82ed17ae230473f8ac90019022643182f9005e02240bf860319061a7464886b306222bf4312838715ed051e1d18603028e12b40648b2c86230e8c47f8ec7162e2ebc2a041f798220c44667417f805e021c47180891c720ce2062c5df02fd022617c8089005e021c1eb86030d463a646488ba90746180c0148ec70b422fb44638ca5195639aa044c02f05f2021c04480c506ee0d540fb8de486ab02240178a511096021c0628377109222543cd84810aa200b419386a30bb2211c69481771cea106c50e8de4818b379c044c02f05f200dc04388e306ee00144ff88e31b2a00bc528808711c60ddc444864d0f3612041c485d9011203141fe885d0a0e34a4298817706da0d5473a40c5805e021c1bb802d073203141ce85910eb60e7c50e84991a890e7e0768f4a818b031425684a91e8e23ba062c0c51a7223621ccc41b143a100a044c037005e294404388e306ee2224326879b09020be41c485d9005a20e441b83271a5205dc73a841b074a02221c4c02f010e38e435143779c722b321aaccff14d21d2a17cc087005e00dc17c88290c060e8c48388ef1d1212b41b580cb11e90ce63518a490d410be617c8603119600b409880d1149a00341e288ce85f300bc04382f90d461a7401683a3120e23bc74484ad0cee1baa187c6130c220eb465c42f986461a8a0bfc17f1a510aae67e818b017a38c448940bd831602f2153c731139909ae087887b031b158c435410f8ad2102204ac83506ae2172043c02f006e025402681c11b4e182410588eb15221a74043841503f636842d085730c9e18bc1df85d708ce129c00c8d6c810f00bc0138037012a013430481c11b4e083c043802b0706320204ac86304d6181404a802f0fde379c56384bb0d3a0a9c1d7818d0f2a1e94017862b021e18143f7826b012a379c563869d054e0014102802b05560be462b85a31d4a0c065e7863085f318143f78e96855700bc15542a783f618846d0426b805e18140878a9284370b4c5cf410f805e18ac15384150436043c135421b805e181420a87ef04350aae30287ef1af10a9e01786050fde02546f3410f8c0a1a8c34e820b021e3682135c0270f9e003210dcb11111503be4118301101d025601b844f01de0254315800e812b00bc04a85fb043506365008cf0812b0634017809481df0634227802f01de009c015839903f5063601b844f031a18ac017800f0c0a086e3f788e2831f18143f7418d8c1200bc6d3820f004e17d4043820b0d3a0634015844f004e13ac00640878012021c2a2418d883a166c087cdc30cee29e2043c41b068635d2017c4f709ea00b4017818d006e01340878a190d4a0ce4302862b09ee13d4278819317c615042b9838317da383c1d28ecf010e15945a382a6831b00bc01b804d1df604462bd8600821f00dc026860509ea13c4107820b190235ec2d0402f89e2211401b84f1031e18ac007885f021e00dc26d84f10c56063c007802f11c6044441187950f261e9439f8b9700fe0634192862b10ca2f5462b84af0b462a24006824b04e9044601b84f10c5609aa087c5570c9900be087862b09e2) (ReplayFast.packedGroup 6 0x6fc55641a9926a36320b0c4c502c1050612082eb1992097412f81c100de019428e81dd003e050434083cb0d05050612082eb04be019412e8cc9038201bc28e8141001a077400f86a5035215ac2d38b3d117a0e6c2cc85d90b2e1a2c34886610131165e12082eb04be01bc66481c100ca147412e8141117a265c25785a700a6165a2d9cc6514d6102a2d3c24104be01940068241082e192228ec24105d614722b5c6a510cd06a6352886704820bac12f806f04ba33240e080650b4e077400f8141001a1a940d48b3d0ad622f448c839b0b3217642d9897105fe1a422d9cca11d0e035a2d3c24105d63394165831d01ad15ae1758cc90482097412f81a900de014c2b585978f6a1cdc100456b895e22f44cb41a9936e045c0d480128a3b37c4672450585d617141b544ff96ea0d142a141a5936e045c6aa81a5002513ee2df8bf089ef171468d40859262154420289ed06ea2954270808489eb323c26f8b7889e3101433084df14b512562be89f8892715f44cf445f803206fc6e144598caa195c2c186ae88a311241e38a9c810b02143b585370a6a177c5c8443f847e373221ec46f016a01cc6254117847e2fdc5bf81170edd0fc611f8b7e87d315ec22f43d399fa0dfc0c5857507d202f45d8800d04922adc6d688f287572a140808529078e0cfc654801e86ab10441af844b150a14a20ebc7a50e6a19741ff8c770cd6109c0eb80e9076a005c3ba873507fe109c1da83570b65000632e80010062332c5fe834987a60e4a19cc40d09122c4432489a3001a0d7c157833885b70f1c26b41f98032135a089c355012e087c4fd834902260eac433886507162f5441187a90f460b4c39b893d0e2e0fc423f8737060e20d4196863f0c8629744b982a903f20b6a1f8c83510a60ffc19643ab82260d2410f8c1303820eac59e4113822627ec10f835510ca219c4228f8918260eae2bb89d108b2268a089c09713f60d242bb8355075620fc0898a130e661cfc2f043ab812e0d5410f834907550eb66ac87408757113c42e8867071620d416b80951afe284c41187330e6e070449e872512d61ea4429868f090e2a3c61883ab07e10d26696898f092a304c2378d2d0aee27ec10f8355012e0eb442c8b3d0f62219c432884510a610146bf882306921d043a187a50e521ed4337848b19120b3c05b82ff12e10d26202823f0f0a323c228807f06da2584503831d001a1de42088851087e0d221d6cc131a5a15dc04b84f10bd6103c3c28f1f081e11bc005853f0a820cf41be8493075a0e644cd82411d910eb63c2846f004e065411f83ad087a317a278cc1308de15dc2f582f785ee21fc67543ad908239e44b04355875a0d5469684ed8fc613ae14e87c886ab0d5424ac57708bf08fc43a43ad86aa27ec2bb865708120eb42398a1d083623bc0c88b74875b0d544fd84090382087c11f85770cae12bc04b87f30c760eb4275849508be13cc5d2827689d712bc1aa823f13f610240e087f30c76129a24ac23f0a022aa46928961032227dc0048b12875b380c25384ab08be0f8c1d643558aee195c4fd835508de102420a89d106fe391a1aacefb13f615dc32b898f08ea10241c3835510c90e1e20d841d001a06145ba43558aee3bec32b898f08ea27ec20481c10472219c7238823081212bc1aa8d8109b633fa1aac5a315110cb641a8095084d07ce12086ab198a0bac34089771d9a03d40f942d7908a0ff441a426f8c3e00bc0c942278b462b4a0ddcce71031066e16582c5023a31b20c9c26f070e20c2089c35710dd0266184880c812f025c0b18b92812f15dc0898227012e195c11f88750bd62dcc6cf837f067a0df40c984790026148c01680990b99025e08981bb0aee076c04b819a84df0e1c560422782260d7c30a41bb867a18520cdcc4d03b5044e684800d091209143248113009601144f8819b03761dbc5e641bb88f229aa0cdc11300520e0a095c02b0449044e006841914c50266047812b00de02aa04bcaa30c321e02046c0f9022604b2033c46f00ce195a03bc15d175901ae24e8d2e80cf2534352846f081a16042bd807719b2019c0498b8506aa12841f3879f05ae30cc2818bf7065a069413c4067881a02345568ccd153a01c4033801f07920d6c0068d5d00d50236352846f081a02642348465011a024400c88bd012e08a416b4097803222f428183e31b1e025a04cc01d1a321b9c1798ccd0cee3b9404c409b849a06ea04cc01d0dce333433b8d19012f0944748800c80ef15ec4a686a5092a11bc2068077199a0b5c33b8097124611a458d8d190b31025e03b8ccd155a15ec237803f129a19ec7708165140610340088b110f3e1a9424a89e1004e066c38f81aa80ef15ec4a685810942026c03b823f012e2ab433d8ee0812f11bc206894d0d4a16042bd84a1012e02641138465047e2a7403a826f1852128e770801e84df0f241ad8229132e003428180ed00562aa2113c6e7067a266400684cd079200ac0768997065d01de2bd84a10b02026c04b822714c21b9c00d84cd00ee2a72113c40d08de160460684a30af6128404d8099129a1a9424a8b1b0a0600ac1138447099a19dc4548364844f025c0088077003600641b28227001605cc0d5826f0c91128e60184c517d11286237840d183a248a04dc46f081a026c24ec02902462664530409b9a5e026c2238009099a))) (q (q (ReplayFast.packedGroup 6 0x117417688ed16f907d604981f50c8e270445241f588e62e0c45181f509aa118a0fac47311460e045c1812503ea2474124824b0bc1118e7068463156d1a56092868888fb11bc23e41e388ea31920b9c57b17ca004461089df03c605ca2c2c2430b091a0e1bf853e810f1a844bf80871cfd173e2b985ce839f27144528647039e1dc4009441984fa1d7a0e7c473081a10640e7467d82c20f6233bc5811c8519a66b4898d13d1125632383ee83a307443ea445b88b60a4c24a462b89f2364a0e1c8a503860f62314cd95070228222e7c5bf0a462eb44ff8e9f00f22fba03bc0670b0226dc31480770022173c2df8bad0a460d7419f862a8b9f160421f817c80ef160403b85ce83b316044db822a80ef16040ec8077001918a6033866903b218a4680800c8c5319a403c80670b02050400586290b7e0d744ee86b5079919a62c085cf80ce27fa2c2c23f048a3834620450d84162f8c0a386f483e728642fe8a53024a0e641e48b2b07ce282201bc03703e620d224ac29d0fad116e3dd82910f7907ce4fc858316b61aac2e74037806e116c50a84210d56172201bc45b13f2160c24a86ab03e6108401b85b90b0a1aac3408aab0cd100de22d8a1508421aac33b86ab1ca237bc50a858513f2160c11f80370cfa089433483c30c6617e42fd8eaf1d0d07ce0f98c8d0d05116e210850d13f215dc2c184950d561bac34a86e70caa08fc67c82b7101604fc497845b0c911b9e37589f90b061ec234ac50d0d2a16144fc85770d561b9a375c50d0d2a16144fc85770d5628bc373cb3d10be211448a86df895e330a34ac49510b91a0e34189f90b062f42341c9f90b061f6233bc3c90bf617b433b4297852e1fda028c051001919de34f81250d3917ee01683990bf623aa312c1250d3d04e62878731027214d21c4c68307121a021d5c965186a2a6401641e78c4a0eaa059c169016606cc0f38169188d19d60b480b312ae19e418b4671883e2c42334c67f16f61a022eac2250c61134e01784d2855f295c2df8cc3126e24ac08082ae80d301a400641ad8baa06b231fc9dd0c6d18ee20f8d5c8c5f0fac1cc422b8b02004411543ab8b7e24dc33f8101003e07a41d58c008c57167c1b3874911d205045ed46298ae627fc5d685bf00f223a429186851d3e05045f746278af626da312c5c50cfe23741e384fa8c3f0f9c091802c8c3b2d941f2859a82c300a40b0455b84820b2a21dc59b07ca167a216c5ff15fd0f762ad825e87b3105c20a83bf8b3616841df83a6860b1a7434f8aa51cbd095e18d8c6284ab01c40808446849f11d403980b0846300a4015832e833f04e42a48507096212d40cf8c3d046214620cfc54902a616a40cf42318272095470f422d846a07520ecc24f1a2d05060e084d100f21fe441a84af0382134411686ab0d4a08c442981d907fe050426d89ab10ce218423989b7161631942a3885d012a217c2ed850704ae1ed434682ff061227244074141906a070442983ff09a208b435281d904621aac257814108e626dc5858c650a8e217404a885f0a0e10ec3da82578ec21cdc374892904ae10b20a0c6cd106a1f2402d81c110a60ffc268822d0d4a219c0ec867b0d5612bc12384290e6624f4392848b016e0b1c17f814107de217a118c1c109a208b435286ab00f212bc11887f9106a2cf442286cd0f92091c4f78733127a0fbc21d42318382134403c87f90382064c268822d0d4a1aac3668247134a0f7411881c109a208b4355886084632cf442f884510a60764182422d838213441ec81c10c4a20d41168231095e214c40783ff0c3a05fc32a8733127a187c18f843a8c4b20d411884af108a2b140bf885d122a217a116c17f106a07042688079095e214c0ec87f910be0ffc11681d510ba160423546238c0a2ce230fc24704ea116c5144231906a136c118869d0d361a82118c1c109a201e459e8231100a28bc74242318382134403c885307fe19843fc82310d9918762138ac5012908c62578aa3048e2b14430817f0ca62174196885f0a8e1ccc2ed893d125a1a341188d288c3728940b48619047e338c32b809d08b6287230cc23f19c6009c09081971a4918560ce8013050a203c08b84ea8c27106c39d4611838e1872189c5e706261a32304c5250a4605ac4b141eb805a06547b2416f83d605ba303c5751b9918063238cba8bef17f42cb8c808ba70efc05c85d28be71e4433645e19c1a15144bd85d7824a2a5a2d3c02d10a230ea0c6c4050b4d043e326810f0319174e2c8853e8ba3062c2bc8938852f1f1414b87de8b9b15e40ca45b3991224cc64745a789be26bc6444597975e16821e9c7250f4502f605e83d3031633f448e812104ee0dfc5d4456b8ac6193228ecdd5176907fe34581ff0d1d1416202840688d716fc33f8523078e309a1e4ce990d3e0fac35041dd8792110a0b0c02b06610506348851d0d1d01e6175824100f2097c022864880f311ac35586a5028209041758161132e07740e0850504ba097c03c855b00360b2c21789710b26071c2ca840b001a15ac18e88091452105c1a284fd1d4115ae0e0833115d604842b5864f0c92105c1a2853f0b2d15ae2d9856b0b2f211459e81930f92203c567843a8ad7105c233451d8cc2176c42b450582c216fc4cb41dd82c214144cb41a98886111c1e4888682c311ac352814104820bac0b08ddb0352) (ReplayFast.packedGroup 6 0x1b6436a86d10e1a1bb4379829300c216a421280c1004204f4398413584b20a4409a88610db222dc0ab46518a0e121624287308bcf3e541b2450b847e355463e8b7e81ab160c141801101a910de79d82ca85e310dc1788d408477142c11d86e482af1c040ab4501971219fa114c6bf0daa1be435e8337181d08567a88b3704e9059e00586da821326d410a840f1daa0424207802f0c92050c0218c0308921abc1148650821311bc08489b506ce085423a839d0a021ec40ae8167003e3cc47544501936a0d9c1d1802f0a0232942cd8cfb0c15042623a89b5042a103c01786af021219245d483b081331a2c04c868c85372b2c2f3830b19dd093e2d7867d0535026612780988def32940158b648c3b2eb42df87490a4618742cf462b80e618aa2c3c40d08de298423481230b0d1bae08e80068dcf090418a81c711a2184236dc59b0b3e0f941d346b5848e28a4522806d19be071c21d83a7056a1a5671582c48beb00ac01383990be90eb61d68bf8882f2a4434a84168d57213c4188a87108d14661f38a9088cf14fc1c084670d46048434443cf92f21cd41e785188d1f103401f8ccd0f3e05345018e6709ad19f64558a8e8cef15cc29141ef822607ba2c2ca7b1c0a16141d2837f0ffe0e7a0b9c5eb0b3502f605e81728c570d540b58c1f0892097c1af8e0486ab09841aa82648c33266c0e0435586aa3812178caad05e2133c556895702d618641318e050c370d7c2944619955a05ac2678957088214a22f2c69d0d3e0c8459c45879a5e161c1b284488bc3268c45281c70cfa0a8a078c0f1001117762ef85dc8bb7084c75e45a98966257a0f3c2af03cd169e2bd89848a63091c5148c9b00da337c0e384d91c5600b472a8ab683fb12cc08a41d98a6a07f4298411b8c560762086c3ff014502d6274810c808f01cc23a80b5187d0026004811b000d0026023811b0011157e4c885e518e1154e6af827282ab04dc0aa44e589ca0c3434743e985ba31da02dc05b0cd105ce1f4817283e71a94096c98103e502c60f1847500e6004c05880b5146e023c09645518aa201b450e4551847e0644139892f013b048404e451d847e356a28dcb1100190e3e5578cff074a0e3c5f38398898f15cc4ff407d88e601f222ec77d0941027e04f87b087ef11741fb8cc289131e7c26b83cb07670ef42cc4151876634aa05fc55f0b52054428d402387fe19742458487000202fc0118392886f10dc0b1806c88a726ec69986d2887b0c34558441d8bc6220a08ac7350229106e408855d1029105e352869e88270644201c06d0c91086e32f821a80fb07d403e4311805e0c42041c44f01050f1600585a6821f192c087422b882e08aa1c3c00b0ced0c4e3318312840f10541c3413b840e04ea121c2490ee1054e2a481528297090c0a54071881e01c21a9c23f1c0d03162a480c4864b293c4704257848e095a06bc5fd0b3101b620880d6801b01b400640c7818e0032066c0cd0019018e031800c80cb0194006404380860032027c04f00190126024800c808b011400640d788260032020c0410019012e025800c8013002406b4007800e035a06ec00701b90276003809c80df01bc21d429582ba1c8a037c5bf185e00d4440829f05420a2414a87ed0fa62064401806f1e69063e01580270732063a01ac5a30b6e16fc05680a5024e0adc1928035064f214c32e8864806b20d4430840903261604432866b0f521e9439b83270142109c1a58527029a211442987f910be09f416e83530aa600d2193c1930d8e10a2192c1270b02029436d431988de2c2a15bc1271aa202944e241cf839e28a2122c05318e908ae59c846483b32ce43fa802c824f02945ad40a9916a1fe2041c9ed0105029615b8241047e09142e18c2f063205f40b4822b16162b142c081d90152029405382651aa2149c0798e9f064e1814301812700590c6615b823f1df5052e0b1814a862b122418a42b7856e27c477d42b7848a19244f885c30b820c6466b8a250c32338c025861b001a275c1a382b7064a0f1469242b7839200b430185a0849f137c6f642458b7e16dc127823f0489093e3578ac51df5091618c89f28193215441c40ad8b8600bc12280c9049e0adc28e80ac85e703fc05542b7849e15cc01785bf0b6e27ca127c0c90b82093c11f8a1d083a106c15b800c81932d6c1eb80c90b7e00bc2db886303df1abc0bf40c9805e16fc2db824501921ddc20181ef087a168c79c84530cd907be2a884c7110903262db8861185e03240f7840f00e211d443140c9819207be0268862819316fc12285c3185e168c6ea82f310be00bc747802f087a219441185db01921ecc3d281ee8193103c34588b909b627940648aa7101d14761798ed0842f306410b87ae898f19343c9893d0ee5114e65387a8887b114c58a882c85e7103c1d2835f0a390ade0b18cd6848b091415b81c0848b218c12283d6856f30bc06585c3081e3754134c4ab074a3b72127c8e310c5091661780cb0b82336c3088ade83af0ff44b5411587fe045201ac64106ea0ffc3a087671ef224c422a89050a6a138401a826903fa1bc203ec09300260adc08b807c822b075c214407180e2131c223409f80e611d400980b5146e093c08a82f3087a027c3e8824506c230b44de826085e7093c23a8a37022a0bcc5e4809e89ab01cc74a4463981a1e3c65a85988497)) (q (ReplayFast.packedGroup 6 0x199c01786af0b0601346a5840f021202b426d80d5002237540be8b1119fe3aa47778369034505ce77d8109805e001433386af021205cc0898b5a82e72d6c4ec804c821300bc00286670d5e04242e8804c82130014333802f0d5e160c056840f1a9600440d88be5104600bc43384db0c923b5411f8613074a1fe405b8b270bb21ee2056c02f000a199c35781c1081e04c426d8dfd1bbe357400e85bd037e3b3c2ce832b1e760e8c3fc802d04ae1b32043c0ad0211001632984db000a021c0b986a10d3a0c8c2fc845482e7136c59e81c10262103c6fe8d5d1bbe16f40df8ecf064a167421b8d890a5d021e33384db010e05cc59e86e30382103c32482b7064905ce26d86a10d3a0c8c3018454810f136c2bd87e305221fe40b98087167900161c588450a8e136c41182d304922cf44338005060e139c27485770af615cc43087e310ba2d6c10e85a519a2080c3d68285053a1b74365880f0df60cd410b8835025212f46c3424990460b4c27f885f080e217c26d850710ba09245db44ff8716151c26d85770af615cc43087e310ba08745078a3a880f151c2958845005e214c202838b09b6092434e880f0bb208d420344c59b3a183c4a143d187a2217a250cb53104220ba1c2c0b91ace0e121bdc37b1585036e3cf8ae68137133455684c511d2036c04d43878eca09da10bc6550ca62d8c23785510b11080e2f18216836703cc12b41af848e01e429884030b8e06440e38d2682bb118c666406b999a01ac54e40b3881a11bc666879f09ad029605285c30b82174c2fe8a6d13ae165a053c3870166004405380a50a2104ce2c08185056e1494291815d06be238420140f788e62c2c00980f700f902ce0b48581035e06cc10180b3195a280c0994249811226cc61a869d04921a821cfc39f11c1124e015802707310ede321863d125a1cfc1db406b80d61282124c4930c06365204ec2490139127624e84a0898309040e3840288b711d422d44939ae20cba131c06d089505be0b78262890b00ac2fc85d483f300740fc447d847e30b20b8c31f02e2260a223c00d088d116e039845b0c55119e0398a1d08b72e74036445787be3b5222ac399005a3b2c35044318c8e086a1fac3f50ac21e221fac7e90a9e21ca1efc06d081a064427f435580e605a41aa412b8c6e0f7c09583f4884b1f8c2b68860882f058c24943ef82fa0eb62bf843e83db060c50541319dbe103c09883a517ce37540df8ee503da313a0bbc27704ea05dc1d6415f9752057c0b2876519c50cae1958cdb037e3cec2ad43c596be344436843b7949611521d6c2ff07590ec6435803710dd0eb63498d2886e70dd42f843678ac615bc3f242d599be0ef40b340dd823a037204ec277013a09ca158c5a107c60efa083ce05020d0aa6004846884b3381c00f410780ca097a071c2a90562038c08342378b820e6c1b340a794d615cc32980971b9a02cc52f878102d219d412080a71d3e37141b985f70d5d084e34f869d1b422ce20ccc23703310336118832f04261432064c8770192389a061c1c7037e0334061839b003d061612c857b0bfa15040c2811105a90dce293833d123d09662bd85fd0b4e04442a0818504b20dcc0f182db043e21841d68aef13ae242a1d6c68704de00bc2048865076220d42fe8541030a14fc1b683ad09b62b34191802d10fe14cc2d088e11dba0acc022825f12150eb604a83ac8763210c32e86aa86e717f42d3898e85b714fc28c841685ab17f42a0853f005e2c9c2e980b90b360a0e00e8bae84b317f434188a51672119c2398e470761095612383ee845f160c6a540c7818e007a10dc89302b601b208cc013008d03de2068475170a2fdc08c80f6835b142c09f8d5482e7090430c4157975a06b42df852306ce0eec74f8aad1a8904f63ae87a30a2e348c33641358c8e1122082c073185a33a4141844904aa0b6a040c581087d01761d28be707890086466802100ba1e943bf87190062168c32f82d50cde12bc04080c190c2169442e40818d5226cc2f6869f05fe049431c81b50b3a235c1f18ccd0bf500c604087a50cce00c202ec05d010300bc010c02110cd017602e80810cce2f2c20484750a59020602e87a50cbe0b5433382530efe19bc2d1840908ea0184291858108b501861af84311da9017601d87a50cbe0b5401088670cde12bc333802f081233b45d4877f0b461c641178ed51ab6063c0368ba9005e018421d86db1c720d8402e4061836a051453782a88077195c2c087d88063102452140218e321e9432f822f161e0c1c62885a30c7226740da8021006201840b9803b107201342838485106500ee1298b5b060e1c643d28b0f00620204117840f0436267405b8c51095e30e423f85a30c7206d4010817301ca0edc5e9865f04a6160c23e865708ea0e643cc81050a0e1cc4368803b098102063d28c51161e168c38c83070c7206d4010803102e62674040865f045e094c3f086511e950206010847d0042160c11787a518a22c3c2d18719060e18e40da803102e6267407283b717a61a1c32f8253167a211459187b50e861da46a5879906ea153468a850703b2115c1b987c701021b4a030c7a505aa108463b885302e60132018c7a518a22c3c010860d0e320c1c4ce80e5076e08bc5e9871c80431e946288719060e26740728b0f076e18e41178bd30e26197c16a81350062) (ReplayFast.packedGroup 6 0xb2a03ec6a9079218942fd405b954a046a02ccc93167100ee2fe8649159a18a44524031892a07d405e400180021fe44d58001007621843fc80310d5201645628b5c80b31084000803b10c200c402c802f1ad21aa442e80a310be05fc5ad40598d5211cc32c807d1df500c605084210cce219c018847300b2203c22c807c80b300044844031800200ec3fc8421108a001416b80590382208c018815880b30b741c5842110a635a4334874f03fa127c02c830d06120c2c3a08bb90de2323a000c66700b6029404b857310c20004429802f13e5029602d8421009a214c00088610afa0294053808109d9029e430857d131e0296210804d1ad2214c4db80a7022a1d0202dc2530842016c026885f10a635a400080a510ce21742a68507049e0ffc210809507160cb44f3876303aa1ccc39b85b1026e24f43d484e309ca34441e28e1f05361b72052c85d0146218435482390fc628bc27540a3908a001448a405b80b600bc4298001043e218202dc42110ba199c433811303de218400085a510a607042c28823000a360201dc60d0716199c3fc803b10ba0a4445b87e30f521d8405186af02fe1b8a01dc60d0cce00ec0528853005e1abc67d403b8ff21084026885300b60fa43d48743014e11cc07b803a814f001411040a581e2219c00087f907d21ea43b080a300b62d7415586cc8147217414889110fc6061442f400189660ffc1c580e900b61834078886709660ffc23f838b0842029c3f18615108a0014000885f0ae6028c3d48737084e0d2c0528676814715cc5ea89d70bfa2bba000c4b307fe27b41b987410f4a028c337850f05be0002078c6670d0e183435784b307fe0e2c02d8a2f01c22a1c078885e80b712cc1ff838b150e016c42e40f199f62172074ca8710b9039e070885e80030ffc39a87a50e523434213866f069a03a436a86d10d7a1cb400040e189e2211202dc7c90cce183427587e3093600bc42983ff071610846b48a8710ba18340708863014e016a070c85307fe0e2c2108d69150e217444f8a670ad21e541a589eb0f4a2b5c3fc405b80b61fe206ac3590962284a062c7b30e521ed439b84b50852038424540b1830637a2056c83f0812245a04fc46f08b1018618f82a2808f1034237802f0b46011c3018605005a2ce424e8a61199a00fc68c81f91622268c6df40478b4600bc0ae83b308c602ca00ac01508c612744624015805e02cc666801d077a2d1c2cc85650c062ce401680911245001600280ad167a214c354865d00c21f8c43080150f52011c6b480b110ba0a442d287f90cda03c404f40b1818a02b40238d6900c21f8c22d84ea808f02b4429865d167a00543d480610fc627a43fc80b10cdd005600280ad167a1aa443080610fc6214c26d8047108a1384084885f01aa177414887f9002a0b4c16f82e101e2208c35d880f07520a2c4eb87c8802b00140568b3d0d52218403087e310a6197426d80d50bb21a8c17f812705221fe40238109108a1374270885f0bbe1b7437d85dd0e6e087400a81290e420a7419a87c901ce116c10041298cba1b0a00ac015043a1aec09485ab05f1005610e80150b5a0be40944127815a2cf4023806109b6042409380d50bb2166c0da86a305fe214c42284dd09c20014354886110be177c36e86fb0bba1f8c10e865d1ad2120c25b84b90d760b7c09487210f4a1c6417182ad0ff213044114129866a0a7409440d5908a136c0568b3d00c2011c084885f10a6137427087690fc600143548861043a197406a84b7097210941ba853702f21b7436882df0b5a2af2084c5730bfa2b340fd8b7314da2bbc05c859903c216846fa8db91c16065206ac0ad167a00143548061084a03144228047015a2cf43b487430e6e01843f180050d52218410e88530cba0a1414e880f0f9203c411f845b106a19c455e8a130b460d2c33b885f1282338a062c06116b5011e0238844816303c453e4047815a214c0028b3d0d52218442e865d0162011c6c38834808f01843f182910ff20a7400980470f9102c603087e3015a001459e86a905221fe46b48285053a203c3e480b111b5018606a80c510ba160403087f902d20422030c005015a2cf43548853108a218426e84e1018a217432e80610e361ea41f482e313d220d424184b7097204cc36888230dba0c0c4ce40618e6e1b34056884501aa031442e858100c22c2a09ec0f30011018601a8523069601846b48a131069042601a8524818b035442f819d015a214c32e8005167a1aa428380c510c21fe42d28549116e0b743d487ab04321d843c1896f1a06053c4228769080a138413e86e90e0a08cc6158534818b035442f80ad10a619740028b3d0d5204240a680c5101e03c41bb886081e30b3c1698a8b10460c7c4c180f112c10316084814d01aa217c05688530cba001459e86a9108a101427084dd10c216944b7813d0eba246c16f82e1125a1eac062866b0dba12dc368410981aa217c05688530cba001459e86a909b6211420284e109ba2184084880f027a0b3c169825d0482208a09ec5a50a0e19b410c87a90dc21d843748199069e2a32084c5490b4a094c283819d047e280c74a813d059e03f4372866d04321ea43d586e10ec21e0c37f896f02aa199c0e58d0b190e0bea06ac0ad030a2cf2056c0050cce00bc3578109101e02b40898908815b04244858173000a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d94059816701f61764226825b0cae053429d83d0811f293456480f3011d02460278edd121a2912038c1f50f51010607d804f081a04cc0208edd081a11bc3cf801b06be0cfc19e85870aca11a42328071045602441f585028083103476e840d1aba04cc04b801f014e010407d85d9009e29141ad839b048233341cf837b11ee159442d8d31155a0db41bf802d10a62194048865d1246136c311886702fa1a2c36487b5019e1da45b7898b1e9d01060208a4507360b0a04bc133081a3574237806f037e04dc2218a9d012e238419f8ee4826f01bc206846f026604dc17681bf003a04f451688e11182135a09ec06f081a11bc09981370572291476e4137837e0b1416488e11dca23041a182a8826710346ae846f01f601bc027880f0266164c2c88bff0806268c76e82c9026e007c45e8ae7185e04f40a0839f08920dfc5ee801508310506237840d067a119424b81f8827b11bc2068443067a11943118e76826f006465b81a882670f2c0ee41318b3222a41cd879f003d03ee07d82410211044e244844281f701bc1518402812f291402082cc80df01bc04b82bf0805025e03782c11aba103c15f8a450dd6006c36d811d009e025c1df82b102c226cc03d80fa80df01bc084c04f121503ee383803502660422059c1c7150a0b52053c46f08a101be037885300f2219432e82ff009e268c036840d0982184416782e90dce176404b832310ce1a343da87b30ed21e9404d82d502ce217456985a510c2044c1e8409b844e219204bc8c518d901be2078131005e013c6368269081e37547678edc809f013c6a3806e80f71a94125406f809e03ec03d806f063e013c123809b1592071c492407b80de0c7c12381d500f601845648a4d038e23140798e5512c2023e17e80a680f703ec027406f848e013c201807b10ca00dc027800b012e02cc0e3806f011e264a059c57308ad025e04b804f048e01ec432885310ce19840598067167a09cc31a8e2b0f661ca45f281c7035e0fec51981f68167025c027824700f6219404d8079029a17bc4788174812f01ec4328079006e214c4338661009e091c0c88145030619241fd8a7f012e02cc31a81370f661edc2d188ed0e521e0c564861104e202dc24883910b4217647a581771e420ec2059c865006e0fd41d888690aaa1f9204bc07b10ca064401b804f048e0adc20181c7026d01ee03d8667012e1b8c333804f027a1ad404b813d009e091c522866710ce214c33085a30b7602a43d1893d028232d40594141809e091c43380050c6a100a09ec04f027a16ec66d836a827b013c260843b1c5604f44b0409780f6199c0278247056e1ad42018417012d01ee027824700f615cc1ef864881f701b4514407b809e091c03d8577082624e203dc07b0cce013c08986af16c625342a84097809e091c15b84c1080604dc0a5408f811e182a03dc667009e091c29886490e0e01b417e8096809f07640e081cf009e01ec0a081c110a6091c07d82ff063e219c4228b090b6503ee4a281410382091c0cb802b038a04f413a408f8636055203dc41f17c9013e02781cf048e192403d80fb011e219a07dc5fd05b5023e0e0841f00f200dc0a088530d0e13f4123808f04e901ee0e081cf009e214c17f831d063e1a2443385ff0a7e0db40c68844809f07040e78079006e0504429824703c2192420f8013009e14040fd8193063a0c6c18f802d10ce13f42ff808f00f60e2407d82f2832714041238273032614ec03d41fb839e07841238649009e17220c9caed071101ee47488ed11ba1662027c1410026070420f819300f200dc42982470d4a193c4338b3d09fa1984047827704ea14ec29e82ff063a25ec22f8bfb052e01ec0978c890f661ca402788bd15c2007a027c01b05de0fe41f68391068e121c02784af0205023e123804b068a0d1c0fd808f1c4638841388599042a171475041fb80fe198414b8c971b5213d409085d9058e23b42cc41e1806e07840a0858883ef10ec47682ca83c3073c03c81410382091c31d861d0c9216fc2b98c6f04ee012c1a3834109f505060ec814104aa07540e08867006e214c0e780e781ce21820e7c079039d07664328001106906be0ec8867006e12bc23f81af03c22cf45c786610d161ed40fac76907a107861238a45081a33346ae845c835f09540d741d9895e07563528500839b0a8c1208abb0b6e059c2cc80c312e1072e2db859b0b32362472641b18126091c2368e2d16fd068e11f8c2906a6128a004c241063e0d4c4c1800904e903c62f686a701e21a7a0ccc1cd1c16071459c409b899e026a08fcac9149a047c079800682fb0fac6b8850282f30bac11f89a3114a06440e3842d0d2905ce294834b137d059e66d83610a52058c12d826282bb1b043bd413d848e1a5409e82cc818f2ad436d40c3838a06fc061802d072e0e84063412980da2564094415998321b740fb4155848e08341088257058a04f413d414d849a37a20a4c8a508d9051e1388d5e826f167c2cd8d7107ca3532094c06d088d01266ad86a30b360af4206859b0b3238740a48d1906be012423641278a0e26240ec870482370d3c28a40f786c20bc2078c323064200b42fc85b911860f8c2ce82b30d0103a63df843f01bd02f61b0835f081a00bc15b8649070a0c42053c1c715920ad40b340a590fe051a051c39119bd025e56481c70dd6) (ReplayFast.packedGroup 6 0x34fc16082b3057a00b409788a51ab60e841f0839708da13440638d2f020501262f6805d0d4612ec2db8599008632942948b9300923a7a02ec5b70bda084c353803f0b32010c0178b3909f2071409d8b651b1218c42a3857f0c9a1e543d2805f05421f4c3e0805d12bd017e129878a80bb10243fc851d1df501360ed85710149011e1d083e11a2611b2021c5b71db500fe0008862807b0d042944037805e214c012883f08122ff201ac59b01861662018c06300a10096193802f10ca196c4334015838a0c6c0f8400f97920f1c616889319b2336c6e440078272049a002c02f10a5000600087e3053a0092000c025033a0014007801510ce00d400080310079000641a800110ca00dc43080071046198c42e885f009a2e3c283885314ba0ffc3da87b70ec21cdc3b486e90f060cb44c3823d033d00d6033809e802b00bc429800f000a009400a8067006a0ffc41a4015805e003c42e8005089e009405080071046219400082d3106a11bc4a78c650a8e160c42f804710c2005428385f3101e1ea43b0851512de0d2c347403590ba028403386a5106a05fc329885f0a8e141c01a86b713ce1b7c363403580ce20d43528007104600bc42986650b4619fc25783ab045a203a007c00500ee16044328001129e20d2002c0250142001c4118035001e00dc2c18865000a194c01f86a900220fbc43387f9164600843d9403f90ba003c01b886500020014003882305a6197c2c18845006a217c32986a910ce0dd41838745164635fc0c685af0b621ed43d984bf0e861c64072818913d9003e422803510be009405080071046218401f800f005e214c3328405008621943528ac50ca6195442e84790a8e141c1ba805d0bd214146348a1e80bb1a941fb4043908a001c411800513da1d043d2802119a21fe4040885c801f00d4003882310ce198c1838e7b0f6a1da45c7864b0086214c007808707a1010e01a80e710cd00fe012803d850e203a01ac185000e208c433803510ca001459187b3004207bc3fc4035822200dc01280a10022263c2bd8186804b001c4118043004a00f442280350af605fc3528867060e00fc3da8c8914ba2c8c42985d913ea136c10380a517e900fe02187c9004a00d40f1803f012a217401e884502fe1a9416b88350af61cdc3a18a130856044425780eb00be081c1c7864900ba3814485405d800e017202fc867000e208c183857b10a62cf40c68bc506da2284407828104fa312402f403f80861f240128035000e078c2634035807a010c3e48025006e001c411885f006a219c3318307171e39ec3da876907a216046a889fe807b009402180370f92001c411862700ce28bc03b885f009a20d4352885d10a61284433850707fe2e3c52e87b50dd208d42f481a5101d00963f18b590fc61f240098025022e29f2012c007104601bc4338043006e01ac212803f0fc6218442282d700e2173c3318a59060e094c41a821d10ba025403c885300fa1ccc39c873d127a1c5c11d891b0f0610f452e841d017e009436b85d9115a1c3437c84f7036e30a437786410a12038c03d803c80fb214c10e8667142610ac25780eb00a601f452e8b230bb2136c55f8cff0cf2381412f407d8f6a1edc3b08783017e022c03dc3f30c2d01e664484df0f6a03143b087370e8602fc06a842b0daa2f1467a4071908a001c4118307106a33ec04a8cc3119212bc4298e4b11f23222037c04300d6001c0f9406b80861f2442f806b0d4a28bc01a406b807e010c026885310be1f8c01b886110ce1854070403f807e1f22021c0430f922194000883508ea001c4118d51045e078c22c885d10c2217c66885a50f521d84546834b00d601cc09a807080d7000441a8d5110ba16940f1885f000e208c66887a90ec22a341a78d4b0a8e141c4fe896f0f461c5c017885316c6197c3fc8153029e02ec5ec8e3d01de06044228b8501261002021c7c910ca000441a803f82322d6a01ac7c90a5600dc3528861007e1d043b3803516c62b141108c6907a100fe352884512f21cd401a8b63158a20d404a885d151a2d3450940358d4a00dc2958b6303ce34ea00ac267108a00bc003840d08de01e401a8067002a01ac0fc831900de2d1c07f844109ae00fc1de8b111b7d00560338d51002900d6003840d08de01ec01a80bd1ab61e7c224852902860ce4128804280f701e42c4894e80f3001c4d986a90bda01f44b281cb0d3e10342378b390416081446b80db084501c610d810480df11bc20680a708920d9419e85868083071464d85d30de9001e02088650002001c41a404f8bca1a6c31186a0808301e40844007809e01bc07d85d9008202441fd840f10a601b45648a4d01e602dc003807b117a219c53f8cdf0cc202641c88beb0f65001e037809100da103c047804110ca0014048840f10a61974037806d149a2b2405b82cf023e0fec07d85d9000e1a8443386450f661e94394809b01461242003c06f012201b4564804110ca103c429865d149a03cc16780fb0bb2001c2d18ae7185e1abc2fe80710cd9001e037809100da2b24173804110ca001420788530cba29340798007005202dc05984110c8e0fec0278cdf02ce0e44248874d0e86025c23a84330c9e0e0c44e82611a42150c0418844812f01bc048806d149a02dc20788530cba0fec020800519be0e44248874d0ed22b2407980070052)) (q (ReplayFast.packedGroup 6 0x344c0184001800209aa033c0011525018e000852080c30004358405f8002205a02ec00110f5016e00086ac809b00043594049800211ea023c001100100e6000858c806f000443640358002163a019c0010b1500a60008888802b121c247810b0071001e01f80210052011c0198015007e00bc42e885310be28043c9879b09021e542a58845080a009428382a7033a00bc429885f108a1cfc4988507080a009403384e106ea0edc0034021853e1f8a00ac021002a017c02e805f0bda01240108d3f114a005402d803f0066011c014803500c23e541bd4035805e1024120870f004a232c01686a318d6136c05b804d006e21bc3a686c50069018601085ed009234fc4528edc80bb01744c7405f8002008400a8896804300a40238033007e0084471405d807e01240148bc317920f1c2f3403594020eba010c02f10a6008402e8409006a217402f87950ad5017e20480250f4a03244af8507021a207201ac86f107e0ffc02140219f1600843ca856b015d005601a85ed1c16005459c405d881a2c44017823f148a1df428d805104ea097c08e80d8809b00bc4298b39009a071463582cf0b3a02dc337839107a6123201ac001006a3bec5ad83f10d9d00d601a80491b4100d600080330052162c01a40418c02271201ac5ed006a01240178041017200741dc85d4808317b40248598806b17b459c86a3006a010446580490bda16642da805c808300d42f68b390d46012402083291d32175c1ec88a5037a16641128300808317b43518d9500be0104236405f809217b4452843b0b3206f402ec3db0909010604984ec806b000401980290b1500ce02485ed005e017469f8c9b00661c3c59c8ba10082382c2e68c80806700fc2f6804901ae0bdc2bc80471e8601242f6805d1a7e00d464d80d70722011c0148025005e214c17b85470af219343ca87930f4a1ca439f8c1b190206541238e0b130601ac26d82cf12a6102442284b9096e217418a8405168a1fe42d8849100660dbc0e988be80bb012406b85ed0b36011c017805d175e08240a2801d017227442a38579032a00fc32687950f4a017c11f831508122f54432405f96ce008641180210ff10176000804901ae011c0148c8118e624e41a183e10a8e0e0c431805d0c9a1e543d28b43005e38146ad840912be3afc40e8a4700850176017885310de1fb42b587950e6a02b414888031c0a356a024c02f0b7a012402e812d0c42174c49c8baf11fd01760008029008e168c024886310ca368c3d486c50c9a155c2b5886880af01440318069138901262dd8ae70b46011c01485ed005e00fc02b870f00b60124310805d0082017a02ec0570bda2b9c024803f008e3a5a02bc03f15ce16ec2d18047005200bc02b805d1d2e017e012805f0f2a25e43d2866b0152102442e807510be141c2a5816d0a2d017e14488111402204a02ec057007e168c02380290bda00bc42982471c160c7c0308a3f031e136c310805d00be01c403587a90e861b1413a807f168a01ba038c0471ae621da02fc86500be01ac3d4874315b601be4238a0117bd01ae012866b01520c54204405f8f261cfc56d884480bb0c7c123861f04e9015e01f85a3008e17b401788530bea015c29f85d306da241c02e88cb005a1a8c09184db12ce017c0358adb1bcd01ae01287410f4a19ac74b405f8002102403689a3112d01762f685f500ae14fc01f83e71c16238a02bc5ed0af2188451f869d060a1a7c09283e3120e07aa020c041138600b2026cb390d322b42024ce0b033206cc59c40478b72281435389a7008e03c42f6810105ea077c6e140478b721a9c2f6868119860ecc61440438ac6328a007c00f178500a60148043007e011c18f82b3057a2232023c0010052012402185ed0b6e34fc2cc80c3008e01345f985290afe004c13f897119b60ba412d83bd187e073423b404d8bda16dc2cc802f16ca0f8c70a4049800217b42db80291a7e16d4023804900da11ec0988edc809317b42db8599005203c40218d3f0186071401784d100921a8c19182b3057a00b4097864907420e5c0228103018d012601480f1005e1024343804704de009401f85ed0b6e16641c8885309b60f8c2438b650e9a0b945f940298bda16dc2cc802f00860174652852916ca00a402b8e9f07763e542b88547009a012401f8047036a214c461812f004a19343ca87a50e321efc5d486a30c920bfc0368439086a21940de80dd003e01ac0818bd5059e120c156882280bb17b4021804904161a8a02bc5b70a4a1bdc5f9404d8bda16dc2cc80431b12015c2bf85470bda16dc2cc8047009a362401f80430c1a3934353805d00be01ae32687930e7e019e0178853108a10144f6885e80bf06d4017885310ca19343ca87a50e322f5424188231df632bc0c787f9194a135202ec02f10a610243268865106a04543ca4049808e17b42db8599008600bc1f1849316ca331a023c03f0bda16dc2cc8391008600bc10986a700923624023805d0056009c105813b16ca070c351863109b6151c02f84710225017e012802f10a6102432687950f4a1ca4411848707fe257c41f405d8bda16dc0218599008e00bc59c86a300ba2d94730405d8bda1a8c2db80430b32011c1f08e9912963a7c73040478e1e34fc0e2802d114a2ce402340498b6e17b410986a70b32010c017805d0d4612ec024831f0646) (ReplayFast.packedGroup 6 0x2440c404d80120132046c0090fa501f6004883e80f7002443e407780122192038c00905f501a6004886e80cf006c3354061803619b2025c01b0ce5012600487ec808b011c021c09900d500ee00d87a50576152c283855f1376114c5b68c94806f006c321823d016a30ac36088ad15ba1cbc35c83950675009e00d873f127a101426f8cb112d602d40ff815c804b029457380a2803b19340fe879480370024012401987fe2ba2004c03f07ae00fc00d800500920074471823f000e16fc3248027017200640158c6f001200e40ab400985d6002401b402b9e6a05a401e80448033009c11f85fd0032035c70582eb07c62bac1cc401d90ba018400d800507fe010c471823f0036094c2578cc3003a00ec015802710be01f433c8a40803b006c003806110c2238c087879b09021cac3ca8979095e330c422801d01da217a00ec01b031e007411f8005009217f450e8019017219e42e388bd039216841a3804b00d225f40b74061809220d200ec23f00360124175831f0012019a00dc03f07ae00fc14f80610fc6268400d804900c2036414f883507fe1f8c42e85d110be152c2838a010f2a02541e7401b80c2012400d801d011a01c45ad808d0afe27fa00ec01b00c2012400e890b00e316e41578157162e023c74f8d451b0601ea00dc01b007d007603085b9015e01842dc80a311d21844045801d00e236844ba407191d20b240df807b0d0900762dc80a311d201dc03581bf0122239a00dc86700c2238c00d808d1e7d006e1eb801d0a560184471829f054201c4331801b0fca02843e5401b847e027429580610b7228043c9893d14ba1764067801b014e027c33d801f04ba05940af80de80e302342dc88250fb61f0450081a30f26023c038893d09b62884348401d87ae0184471808d003a209c331829f05421f9c3e680a1834601c426d82d11cc901c6047809f0b72006c0388ddf023a3a1a00ec5b90bd628742cc80a10037351400d801c811b16e4051808d015f027c04780ad19be022a046c257048e23a430882c70596022c18e81bf005a007c04c80a7018d01de03b80af00f7029c00f406180c200fa03bc09f016101861eb8061013a01dc03d886700922e3c07a8793127a023452e868d10460bfc18480e5101d017e144805e813b330c053809f15c901ee030807b055e11ac3fc857516b901ee433833310c2012441a885d021e1e543cd87930e6a1e0c49e80e70d1a1a2c17f809d0612136c40780eb01de1fe414987c90362024c452807b017503ae199893d0d1a0c3420e855d01d62112073c5d910c221742ae8049106a01844718095021e1e6c07b872b0c1e0e341b6854501ce14fa07bc55d113e0d5c3ca8ad9095e330c1eb40f590c2225442f40c98512158c408401d917a032400e8d4481e7023c1e640f186a222ba072c24101c903be12082eb02f2268c2f088a5038e066a076c5071a1e0dd426240eb86ae0ff41b88f230dba111418740e7831600d2066ce1b12fa048406640c9917a0322072c3f100cd01ee1c0846100f502ce168811a815b023c05980a3815a028c6ef4049809203761eb803e81b703f4079844b181a02ca062cc0d0b3d027679f8866811b32c4422407b9c562ada013c0270189014611f815b01b5012606e80d9007e014406f80e5099a012404e812880a3039426680d9047e1354039847d01ce03840ad844b06b61d94028808d0156068403d407f8106374c53f827704e601fc17f8b450b661c9c438879d0ad5039e06c823f0c92036407280f7047e135400e8d21081600fc00d80831ba609dc139807f05fe16cc4338d95117a10ea072c03f01b208fc614847d04be097403a801f02ca037a019c62d0c66069c01940e3847e1924070c40d00da10c404ec183013903762068a1d01b1036e0c180ed04ee06ac0908205065d0366471803e81ab064404e40d1811e167a056c0a5019e2cbc05640cf81221662064c0c90b31032e2cc85b50193023c00f40b1811e02c2063c0a5016502ee55b8148805f2f241af8e05081a11c45e48ce9078e02ec76680f502c600ba04dca250a15025e05680b280cf0bac1ee8968808f026c04b802c8057011c0338027804e00ac11f860503861922033c04700ce168c062c3ab047e031446286971939031659c823f0d46382c6ca8a1d087622942cc8ca5037a0e5c00f8ecd1a89019e59c8007008e08fc062860300cd03166ca8c9d0059030e2b4856f0fd102de04e804b04ed00662fe859b01ae001c11f8005025a013432483470032365405b82831ded00662fe859b01ae08fc1f18e15072e13646dc8d45062a0064269404787ae011a05fc1910aa502f66aa820f07e100563218014817711fc26b40b988fe107a05bc47f074d02ce25588528163129442940af894e214a056cf3b10a502a62618852814f132c42940a58196214a051c0d110a5028624c8852813f1324429409b89e6214a04cc3a310a5025e277885281230e94429408f873a214a045c8ef10a5021e20a88528107103c42940238966008a00ac63d0029020623f80ac806f091c0b8403199e200da017c8a500610026017800880b309b40a3403b80b200ea03ec54b139d01ee5d4838680f30934058405d9132017202fc41b00bd01de0bd802480df024c12188a500dd01c6254885280df062c701827917520dfc7148e2508d901ae25688528063))) (q (q (ReplayFast.packedGroup 6 0x16411180610b4614a474f835d19be019200dc007009a002c027800f800e029a004c00b121e003c07f801a800f001c004408581360372041ca7301b902064a380dc80ff03a406e407d8c0e037203dc35501b901e64eb80dc80eb10c406e407388fa0372038c4d501b9019603280dc80df182406e406d91260372034cf3501b9017674380dc80b7268c06e405984c2037202bc97d01b9014e70d80dc80a3336c06e404b99ba0372024c07301b9011e12f80dc80870b9c06e403b85d2037201ac16901b900ce0ad80dc801b03740058241185a0b44006401b81ba002c120800f1ee5002606e800b0482006c080804701ba002c120801b02023c1c06e801b0016090408080090a8e04342db81148013037400d80090ae2286c0058241020204542e589d680130374019800b0482006c0808f7301ba002c12081010c1a275c2e5800901de11f41678167095e033a004c0dd0016090400481ad01ea00d2019c0dd001600dc04589a28037006c023801b0c1a0d9c019801d00363dcc06e807306ce002c12084d508fa1de420582cf027e033c030807f095e168c062844a8067006c783803b00360d9c783800b006200dc045401b80ee219c01980c9008600cc00d860d0039006e06e800b0482003c064864d0f26211449e84df003500ce02d80430c1a0124019801d803a20d2019c0dd0092002c02582410862135423e800f059e336c03080630c9a168c3cd8033090217641e84043808601da025c0dd0af22c1c02c897c8087010c40d803b801600dc064802a806f03740128036805703743268793127a002c0128241011600ac2ad842f12e20bfc4ba8331161a01ac09085d90075010e02188668093037400582410a8e0b44583818b1abd010e00585d105a200c4045803d81ba056c03c40318016009412b8030807702442ca8057019500de0e3861119b616ec068403180560374005802512e20bfc18e80eb005a136c021402b81ba002c1678cdb019e16ec25780ac8017037400580df131e08fc01881691e6a29cc05280fd00e20794076802b0c910046150808c801700ec00880c301ba00ec01e800b00623dcc0028047037212cc11f80cf00920b3c0b58163006e096201ec0dd00763dcc233803080770374018800b000a05a41aa803b007a020c03e807b1e6a02941ff856900a605ca01ec0dd007600c41aa8169007a3a2c02e85690093037400580050966033c32682cf0f2a099439a8244807b0374018816906aa08fc53980a5014614a41b1803d0c9100ee06e803106aa05a40058005009215fc4d48083124222442d1831706960b3c74584b300961ea439b8c04806300c40088567008e29c408440318076020c00880308077002c002801101c6043c3ca87350f4a04240344037846e041a01ac03b04b9007e085864c8027217c014864d0f261cfc42e879512f21e6c24080c10a0e2184407884501660212008c0070015003616780608017007c00680df1e0e3dcc023800b01a606e40408011018600d40098de2806b037411f809280270ff432687950f261e9449e873f018e02d40ac4011801a3a72005c0dd001a3dcc06f807309aa11f40f480d700e203e40058b9d002601b401b400b81ba003406f8f7300e608fc023801f0ef200d405f800a801b0374037898f047e00340288f3514e6028c07e8ce106c6147a006c0dd00de263c02881691e6a29cc052861b00ea004400681ed00e1014606e806f131e007c02f818b1c3625f411885db024201446d483831c45017e15080ba8063017402f80310b4a018414480ae80df238c040806f0199020600f8223003e219c3268793127a208c4308f3310bd0186326895100c1007e00f88e280c703741e183c100c501a60408068803f007c2e8802081272dfc05e8d5504622aa40c888a501262554089401f803e0362041c289012901261d680dc808f0a7c024401f803e0082005c0df020a002a01bc1030155002e06e80df08fa135406b80a300e608fc2ac80370ef2020c0058cb280770b3c067401f80ee037400f83ad05a200de32687950f361e4c240893d0075007e00f8047006e039c168403781ba217c43380371342217201bc64d0f2a1e4c39f893d0f3625e42838823108a20d416b80370161011e14680dd010e02f41f88093008e0cbc236811d1a3201aa00fc0dd075a0a3406e80e108fa135405180d702ca036c00f400f801e0372077c64d0f261cfc00e88391a2a20c201dc7a510ba208c077885f0076219a028c0dd031625f40378e29002201443be411580b618fc09540e381c60372066c0cd01b9044e06e83f11aaa06444bd80651d75044606e808b02b61802086ca1b01b9042e4a880f68213208c4308cd110b9041606e823f09aa11f4039816301ae338c036810388960d7c3b241019c920372078c01d0f85039e4d080dc806f039c2a5850709020de411e80b502a20c4c078803681ff03740d684d481f70d2401140f780ce03d6259883481df0b6425c8f4881db060c14a402f863a327200dc01b0a710026004802e81d7006c732408180120202073c01b0475039600d8228816b006c05a40d780123722067c01b12a5031e00d81d6817700240e840b9803604e2058c01b054d02be00481ba814f002437140a580120a62051c0091ccd028600d8c0e813f006c688409d8036144a04cc01b0d19016e004805a812b) (ReplayFast.packedGroup 4 0xcdc07d4009801a0052001c00700be0034007800b0c1a00540018037003600ac4334003800e19343ca879b09021ca43d287350f26002c1528019096631d463b800901e2027c16f842700ce01541da80e50e3a005c35f80030172027439786f900460f54009401b801a001c08880311dc5003e003800f00bd00560038ec4801f003c306800d0039004e1c98014801f002c0038025131e021c487802f04ae0114016400d800e038c3df40099092009c43c400780ee03640108009000e002c487807d00a6015c4d2818b021e0bfc18f831d0f26219c016893d013217642a2837d007a1d92004c0091ee6003c006804e801f003400780070052030400f400f80123dcc002800f000e002c4878035010201e4167822300b6018404585a31cc614a2004c009000e002c026801b001e004c010401b863e022451f805d0c5d004e003800b010601a403c8035059e088c03085a30a520d7401e8064801b00e47b9803900920024003800b121e01ec006804700ea01b401985a300a2004c031808f0152006c0794039801601c4039804300b200e46908d57001d00e6005807300760b3c00380c3007201bc042c5a300c101660388007006a0304006401b86b6025a004c0091ee6002400d800700720212004c0090036013e003800b121e020401a8079059e)) (q (ReplayFast.packedGroup 3 0x40058009121e01f2000c0050002000a002c007000a002600480030a8e001c03f400985a2000e00180070021000e0048003000e037c00580350082016a004c003000e002c06f898f006a020c02582cf06c202142944003800e004401080070006002432687950f4a00344c7818b0016243c003805700a60c746d480b7134a00b464b8e231c423d9460d8a2b01ee01aa006c8e30006002c487818b134a00bc216802c8013000c003800d051e002c4878d5b000e035420140058ba2263a001c00701be000c002800907fe12cc00582a50c9a033c532879505c20b7c39a87a50e5231d403383b5002e1afc39786f90142) (ReplayFast.packedGroup 0 0x3f0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441057 : (runProg 6 (evenMask 217) (s2441057,get4 s2441057 0) p2441057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h58 h59 h64 h100 h112 h113 h117 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have good : Claims4 f s2441057 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1139 71),(R u57 Z2072 57),(R u117 Z2845 117)⟩,⟨⟨Z481,Z4165,Z481,Z481⟩,(R u28 Z1378 28),Z2279,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u70 Z679 70),(R u32 Z1535 32),(R Z2431 u112 112),Z3495⟩,⟨(R Z919 u3 3),Z1789,Z2688,Z3828⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4081,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1196,Z2117,Z2896⟩,⟨Z527,(R u32 (R u28 Z1394 28) 32),Z2317,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z729 71),Z1575,Z2583,Z3615⟩,⟨Z980,(R u117 Z1890 117),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4122,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1249 121),Z2161,(R u57 Z2927 57)⟩,⟨(R Z602 u5 5),Z1468,(R Z2353 u48 48),Z3328⟩,⟨(R u65 Z824 65),(R u65 Z1675 65),(R (R Z2642 u113 113) u123 123),Z3718⟩,⟨Z1041,(R u70 Z1944 70),(R u117 Z2785 117),Z4018⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4143 u48 48) u112 112),(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1319 u92 92) u122 122),Z2211,(R u57 Z3117 57)⟩,⟨(R u6 Z638 6),(R u32 Z1497 32),Z2395,Z3385⟩,⟨Z878,Z1736,Z2660,Z3778⟩,⟨(R u70 Z1093 70),(R u71 Z1997 71),Z2814,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1148 71),(R u57 Z2080 57),Z2850⟩,⟨(R Z495 u3 3),(R u32 (R u28 Z1382 28) 32),Z2298,Z3231⟩,⟨(R u7 Z700 7),(R u32 Z1541 32),(R u57 Z2496 57),Z3519⟩,⟨Z931,(R (R Z1797 u67 67) u100 100),(R Z2696 u100 100),Z3835⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4086,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1214 u72 72) u96 96),(R (R Z2140 u44 44) u58 58),Z2902⟩,⟨Z571,Z1450,(R Z2326 u125 125),Z3295⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1581 u96 96),(R (R Z2592 u113 113) u122 122),Z3629⟩,⟨Z993,Z1905,Z2766,Z3876⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4126,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1257 121),(R Z2167 u122 122),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨Z613,(R Z1478 u125 125),Z2363,Z3337⟩,⟨(R u65 Z835 65),(R Z1687 u113 113),Z2648,Z3733⟩,⟨(R Z1051 u69 69),(R u70 Z1950 70),Z2790,(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨Z453,Z4147,Z453,Z453⟩,Z1336,(R Z2220 u123 123),Z3167⟩,⟨(R u6 Z650 6),Z1513,Z2401,Z3410⟩,⟨Z886,(R Z1744 u66 66),(R u36 Z2664 36),Z3787⟩,⟨(R u70 Z1100 70),(R u71 Z2003 71),(R Z2829 u53 53),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4070,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1155 71),(R u121 Z2098 121),(R Z2880 u64 64)⟩,⟨Z507,(R u32 (R u28 Z1386 28) 32),Z2302,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z706 7),Z1547,Z2541,Z3563⟩,⟨Z939,Z1852,(R u117 Z2729 117),Z3854⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4113,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1225 57),Z2145,Z2908⟩,⟨(R Z577 u92 92),Z1454,Z2334,(R (R Z3315 u96 96) u112 112)⟩,⟨Z792,(R Z1585 u96 96),(R Z2615 u59 59),Z3706⟩,⟨(R Z1002 u92 92),(R u6 Z1921 6),Z2771,Z3881⟩⟩,⟨⟨⟨Z417,Z4131,Z417,Z417⟩,Z1263,(R (R Z2191 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨Z622,(R u32 Z1482 32),(R Z2376 u112 112),Z3372⟩,⟨Z858,Z1701,Z2652,Z3749⟩,⟨(R u6 Z1071 6),(R u7 Z1968 7),Z2794,Z4029⟩⟩,⟨⟨⟨Z460,Z4152,Z460,Z460⟩,Z1365,Z2253,(R Z3182 u64 64)⟩,⟨(R u70 Z664 70),Z1525,Z2420,Z3427⟩,⟨(R Z895 u66 66),(R u36 Z1751 36),Z2674,Z3813⟩,⟨Z1110,(R u36 Z2017 36),(R u117 Z2836 117),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4075,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1172 32),(R u121 Z2106 121),Z2887⟩,⟨Z519,(R u28 Z1390 28),Z2307,Z3247⟩,⟨(R u71 Z721 71),Z1553,(R Z2565 u58 58),Z3591⟩,⟨(R Z949 u67 67),Z1883,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3861⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4117,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1232 57),Z2152,(R u57 Z2923 57)⟩,⟨Z586,Z1460,Z2339,Z3319⟩,⟨(R u1 Z806 1),(R u1 Z1649 1),Z2626,Z3712⟩,⟨(R u117 Z1034 117),(R u70 Z1935 70),(R u117 Z2781 117),Z3886⟩⟩,⟨⟨⟨Z431,Z4138,Z431,Z431⟩,(R Z1294 u58 58),Z2198,(R (R Z3104 u92 92) u122 122)⟩,⟨(R Z630 u69 69),Z1491,(R Z2381 u112 112),Z3378⟩,⟨Z872,Z1710,Z2656,Z3757⟩,⟨Z1079,(R u7 Z1978 7),Z2806,Z4033⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4157,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2271 u100 100) u112 112),Z3199⟩,⟨(R u70 Z673 70),(R Z1530 u96 96),Z2425,Z3446⟩,⟨Z905,Z1763,Z2680,Z3823⟩,⟨(R u7 Z1126 7),(R (R (R Z2063 u72 72) u100 100) u112 112),Z2840,(R (R Z4055 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4061,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1142 71),(R u57 Z2074 57),(R u117 Z2846 117)⟩,⟨⟨Z484,Z4166,Z484,Z484⟩,(R u28 Z1379 28),Z2280,(R (R Z3207 u122 122) u125 125)⟩,⟨Z682,(R u32 Z1536 32),(R Z2432 u112 112),Z3500⟩,⟨Z926,(R (R Z1794 u67 67) u100 100),Z2691,Z3829⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z4082 u48 48) u112 112),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1202,Z2122,Z2897⟩,⟨Z557,(R u28 Z1395 28),Z2320,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z730 71),Z1576,(R (R Z2588 u113 113) u122 122),Z3619⟩,⟨Z981,(R u117 Z1892 117),Z2753,Z3873⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4123,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1251 121),(R Z2164 u122 122),(R u57 Z2928 57)⟩,⟨Z609,Z1471,Z2360,Z3331⟩,⟨(R u65 Z826 65),(R u65 Z1679 65),(R (R Z2644 u113 113) u123 123),Z3719⟩,⟨(R u117 Z1043 117),(R u70 Z1946 70),(R u117 Z2786 117),Z4021⟩⟩,⟨⟨⟨Z448,(R (R Z4144 u48 48) u112 112),Z448,Z448⟩,(R Z1320 u122 122),Z2214,(R u57 Z3118 57)⟩,⟨(R u6 Z641 6),Z1499,Z2396,Z3386⟩,⟨Z880,(R (R Z1741 u66 66) u100 100),(R u36 Z2661 36),Z3780⟩,⟨(R u70 Z1095 70),(R u71 Z1999 71),Z2815,(R (R Z4040 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4067,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1150 71),Z2086,Z2857⟩,⟨Z503,(R u28 Z1383 28),Z2299,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u7 Z701 7),(R u32 Z1543 32),(R u57 Z2497 57),Z3521⟩,⟨Z933,(R u36 Z1800 36),(R Z2697 u100 100),Z3837⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4087,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1216,(R (R Z2141 u44 44) u58 58),Z2903⟩,⟨(R Z574 u92 92),Z1451,(R Z2327 u125 125),Z3301⟩,⟨Z766,(R Z1582 u96 96),Z2594,Z3656⟩,⟨(R Z998 u92 92),(R u6 Z1915 6),Z2767,Z3877⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4128,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1258 121),(R Z2168 u122 122),Z3052⟩,⟨Z616,(R Z1479 u125 125),Z2365,Z3339⟩,⟨(R Z840 u113 113),Z1693,Z2649,Z3735⟩,⟨Z1057,(R u70 Z1951 70),Z2791,Z4025⟩⟩,⟨⟨⟨Z454,Z4149,Z454,Z454⟩,Z1339,(R Z2221 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u6 Z651 6),Z1514,(R Z2404 u48 48),Z3412⟩,⟨Z889,(R (R Z1745 u66 66) u100 100),Z2665,Z3789⟩,⟨(R u70 Z1102 70),(R u71 Z2004 71),(R u117 Z2833 117),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4071,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1156 71),(R u121 Z2100 121),(R Z2881 u64 64)⟩,⟨Z510,(R u32 (R u28 Z1387 28) 32),Z2303,(R Z3237 u59 59)⟩,⟨(R u71 Z714 71),Z1549,Z2547,Z3564⟩,⟨Z942,(R (R Z1875 u5 5) u53 53),(R u117 Z2730 117),Z3858⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4114,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),Z2147,Z2909⟩,⟨(R Z578 u92 92),Z1456,Z2335,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u1 Z795 1),(R u32 Z1589 32),(R Z2616 u59 59),Z3707⟩,⟨(R Z1003 u92 92),(R u6 Z1923 6),(R Z2776 u53 53),Z3882⟩⟩,⟨⟨⟨Z421,(R (R Z4132 u48 48) u112 112),Z421,Z421⟩,Z1269,(R (R Z2193 u44 44) u59 59),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z625,(R u32 Z1485 32),(R Z2377 u112 112),Z3373⟩,⟨Z863,(R u36 Z1704 36),(R u36 Z2653 36),Z3750⟩,⟨(R u6 Z1074 6),(R u7 Z1973 7),Z2796,Z4030⟩⟩,⟨⟨⟨Z463,Z4154,Z463,Z463⟩,(R (R Z1370 u92 92) u123 123),Z2259,(R Z3183 u58 58)⟩,⟨(R u70 Z667 70),Z1526,Z2421,Z3441⟩,⟨(R Z896 u66 66),(R u36 Z1752 36),Z2675,Z3816⟩,⟨(R u7 Z1116 7),(R u36 Z2023 36),Z2837,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4076,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1178 32),(R u121 Z2107 121),Z2890⟩,⟨(R Z521 u67 67),(R u28 Z1391 28),Z2311,Z3257⟩,⟨(R u71 Z723 71),Z1571,(R Z2567 u58 58),Z3593⟩,⟨(R Z950 u67 67),(R u117 Z1884 117),(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3862⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4119,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1234 57),Z2154,(R u57 Z2924 57)⟩,⟨Z590,Z1462,Z2346,Z3320⟩,⟨(R u1 Z809 1),Z1661,Z2627,Z3713⟩,⟨Z1035,(R u70 Z1938 70),(R u117 Z2782 117),Z4015⟩⟩,⟨⟨⟨Z437,Z4139,Z437,Z437⟩,Z1312,Z2200,(R u57 Z3106 57)⟩,⟨(R Z631 u69 69),(R u32 Z1492 32),Z2382,Z3380⟩,⟨Z873,Z1724,(R u36 Z2657 36),Z3763⟩,⟨(R u70 Z1086 70),(R u71 Z1988 71),Z2811,Z4034⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4162,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1374 u123 123),(R (R Z2274 u100 100) u112 112),Z3200⟩,⟨(R u70 Z674 70),(R Z1531 u96 96),Z2427,Z3469⟩,⟨Z907,Z1783,Z2682,Z3825⟩,⟨(R u7 Z1127 7),Z2064,Z2841,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4062,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1144 71),(R u57 Z2076 57),(R u117 Z2847 117)⟩,⟨⟨Z490,Z4167,Z490,Z490⟩,(R u32 (R u28 Z1380 28) 32),Z2283,(R (R Z3209 u122 122) u125 125)⟩,⟨Z686,(R u32 Z1537 32),(R Z2433 u112 112),Z3505⟩,⟨Z928,(R (R Z1795 u67 67) u100 100),(R Z2694 u100 100),Z3830⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4083,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1210 u72 72) u96 96),Z2124,Z2899⟩,⟨Z562,Z1428,(R Z2323 u125 125),Z3291⟩,⟨(R u71 Z732 71),Z1578,(R (R Z2589 u113 113) u122 122),Z3620⟩,⟨Z987,(R u117 Z1895 117),Z2764,Z3874⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z4124 u48 48) u112 112),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1252 121),Z2165,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z610,(R Z1476 u125 125),Z2361,Z3333⟩,⟨(R u65 Z830 65),(R u65 Z1681 65),(R (R Z2646 u113 113) u123 123),Z3721⟩,⟨(R u117 Z1045 117),(R u70 Z1947 70),(R u117 Z2787 117),Z4022⟩⟩,⟨⟨⟨Z450,(R (R Z4145 u48 48) u112 112),Z450,Z450⟩,(R (R Z1321 u92 92) u122 122),(R Z2217 u123 123),(R u57 Z3124 57)⟩,⟨(R u6 Z642 6),Z1500,Z2398,Z3388⟩,⟨Z882,(R (R Z1742 u66 66) u100 100),Z2662,Z3784⟩,⟨(R u70 Z1097 70),(R u71 Z2000 71),Z2823,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4068,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1152 71),(R u121 Z2093 121),Z2859⟩,⟨Z504,(R u28 Z1384 28),Z2300,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u7 Z703 7),(R u32 Z1544 32),(R u57 Z2502 57),Z3524⟩,⟨Z935,(R (R u36 Z1820 36) u44 44),(R Z2698 u100 100),Z3839⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4088,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1220 57),(R Z2142 u58 58),Z2906⟩,⟨Z575,Z1452,(R Z2328 u125 125),(R (R Z3313 u96 96) u112 112)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1583 u96 96),Z2597,Z3661⟩,⟨(R Z999 u92 92),(R u6 Z1918 6),Z2768,Z3879⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4129,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1260 121),(R Z2169 u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z618,(R Z1480 u125 125),Z2372,Z3341⟩,⟨Z845,(R u36 Z1695 36),(R u36 Z2650 36),Z3737⟩,⟨(R u6 Z1067 6),Z1952,Z2792,Z4026⟩⟩,⟨⟨⟨Z457,Z4150,Z457,Z457⟩,Z1360,(R Z2222 u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u6 Z653 6),Z1516,(R Z2406 u48 48),Z3415⟩,⟨(R Z892 u66 66),Z1746,(R u36 Z2666 36),Z3791⟩,⟨(R u70 Z1103 70),Z2005,(R u117 Z2834 117),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4073,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1158,(R u121 Z2102 121),(R Z2883 u64 64)⟩,⟨Z512,(R u32 (R u28 Z1388 28) 32),Z2304,Z3245⟩,⟨(R u71 Z717 71),Z1550,(R Z2562 u58 58),Z3566⟩,⟨(R Z945 u67 67),(R (R Z1876 u5 5) u53 53),(R u117 Z2736 117),Z3859⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4115 u48 48) u112 112),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1229 57),Z2148,Z2910⟩,⟨(R Z579 u92 92),Z1457,Z2336,Z3317⟩,⟨(R u1 Z798 1),(R (R u32 Z1611 32) u64 64),(R Z2618 u59 59),Z3708⟩,⟨Z1004,(R u6 Z1924 6),(R Z2777 u53 53),Z3883⟩⟩,⟨⟨⟨Z425,Z4134,Z425,Z425⟩,(R u28 Z1271 28),(R (R Z2194 u44 44) u59 59),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R Z627 u69 69),Z1488,(R Z2378 u112 112),Z3375⟩,⟨(R Z866 u2 2),(R u36 Z1705 36),Z2654,Z3752⟩,⟨(R u6 Z1076 6),(R u7 Z1976 7),Z2797,Z4031⟩⟩,⟨⟨⟨Z466,Z4155,Z466,Z466⟩,(R (R Z1371 u92 92) u123 123),Z2265,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u70 Z668 70),(R Z1528 u96 96),Z2422,Z3443⟩,⟨(R Z897 u66 66),(R u36 Z1754 36),Z2677,Z3817⟩,⟨(R u7 Z1118 7),(R (R (R Z2059 u72 72) u100 100) u112 112),Z2838,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4079,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1181 32),(R u121 Z2109 121),Z2891⟩,⟨(R Z522 u67 67),(R u32 (R u28 Z1392 28) 32),Z2313,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z726 71),Z1572,Z2579,Z3596⟩,⟨Z951,(R u117 Z1886 117),(R (R u117 Z2750 117) u125 125),Z3863⟩⟩,⟨⟨⟨Z391,Z4120,Z391,Z391⟩,(R u57 Z1235 57),Z2156,(R u57 Z2925 57)⟩,⟨Z599,Z1465,Z2348,Z3321⟩,⟨(R u1 Z811 1),(R u65 Z1670 65),Z2630,Z3715⟩,⟨(R u117 Z1037 117),(R u70 Z1940 70),(R u117 Z2783 117),Z4016⟩⟩,⟨⟨⟨Z440,(R (R Z4140 u48 48) u112 112),Z440,Z440⟩,(R (R Z1317 u92 92) u122 122),Z2201,(R u57 Z3111 57)⟩,⟨(R Z632 u69 69),(R u32 Z1494 32),Z2393,Z3382⟩,⟨Z875,Z1725,Z2658,Z3775⟩,⟨(R u70 Z1089 70),(R u71 Z1991 71),Z2812,Z4037⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4163,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u32 (R u28 Z1376 28) 32),(R (R Z2275 u100 100) u112 112),Z3204⟩,⟨(R u70 Z676 70),(R Z1533 u96 96),(R Z2429 u112 112),Z3488⟩,⟨Z913,Z1784,Z2684,Z3826⟩,⟨(R u7 Z1129 7),(R u57 Z2067 57),(R u117 Z2843 117),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1146 71),(R u57 Z2078 57),Z2849⟩,⟨Z493,(R u32 (R u28 Z1381 28) 32),Z2297,Z3211⟩,⟨(R u7 Z697 7),(R u32 Z1538 32),(R u57 Z2490 57),Z3517⟩,⟨Z929,(R (R Z1796 u67 67) u100 100),Z2695,Z3833⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4084,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1213 u72 72) u96 96),(R (R Z2138 u44 44) u58 58),Z2900⟩,⟨Z568,Z1449,(R Z2325 u125 125),Z3292⟩,⟨Z735,Z1579,(R (R Z2591 u113 113) u122 122),Z3627⟩,⟨Z990,(R Z1900 u69 69),Z2765,Z3875⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4125,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1255 121),(R Z2166 u122 122),(R u121 Z2944 121)⟩,⟨Z612,(R Z1477 u125 125),Z2362,Z3335⟩,⟨(R u65 Z832 65),(R u65 Z1684 65),Z2647,Z3722⟩,⟨(R u117 Z1048 117),(R u70 Z1949 70),(R u117 Z2788 117),Z4023⟩⟩,⟨⟨⟨Z451,(R (R Z4146 u48 48) u112 112),Z451,Z451⟩,Z1322,(R Z2219 u123 123),Z3158⟩,⟨(R u6 Z644 6),Z1512,Z2399,Z3390⟩,⟨Z884,(R (R Z1743 u66 66) u100 100),(R u36 Z2663 36),Z3786⟩,⟨(R u70 Z1099 70),(R u71 Z2002 71),Z2824,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z4069 u48 48) u112 112),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1153 71),(R u121 Z2096 121),Z2862⟩,⟨Z506,(R u28 Z1385 28),Z2301,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u7 Z704 7),Z1545,(R u57 Z2503 57),Z3528⟩,⟨Z937,(R (R u36 Z1825 36) u44 44),(R Z2699 u100 100),Z3840⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4089,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1223 57),(R (R Z2143 u44 44) u58 58),Z2907⟩,⟨(R Z576 u92 92),Z1453,Z2329,(R (R Z3314 u96 96) u112 112)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1584 u96 96),Z2606,Z3670⟩,⟨(R Z1001 u92 92),(R u6 Z1920 6),Z2770,Z3880⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4130,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1261 121),Z2170,Z3095⟩,⟨Z619,Z1481,Z2374,Z3351⟩,⟨Z854,(R u36 Z1696 36),Z2651,Z3746⟩,⟨(R u6 Z1069 6),(R u7 Z1967 7),Z2793,Z4028⟩⟩,⟨⟨⟨Z459,Z4151,Z459,Z459⟩,Z1362,Z2252,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u70 Z661 70),Z1517,Z2419,Z3424⟩,⟨(R Z894 u66 66),(R u36 Z1748 36),(R u36 Z2667 36),Z3810⟩,⟨Z1105,Z2011,(R u117 Z2835 117),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4074,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1170,(R u121 Z2104 121),(R Z2885 u64 64)⟩,⟨Z516,(R u28 Z1389 28),Z2306,Z3246⟩,⟨(R u71 Z720 71),Z1552,(R Z2563 u58 58),Z3589⟩,⟨(R Z947 u67 67),(R u117 Z1881 117),(R u117 Z2742 117),Z3860⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4116,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1231 57),Z2150,Z2911⟩,⟨Z580,Z1459,Z2337,Z3318⟩,⟨(R u1 Z800 1),(R u1 Z1647 1),(R Z2619 u59 59),Z3710⟩,⟨(R (R Z1027 u5 5) u53 53),(R u6 Z1925 6),(R u117 Z2780 117),Z3884⟩⟩,⟨⟨⟨Z428,Z4136,Z428,Z428⟩,Z1277,(R (R Z2195 u44 44) u59 59),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R Z628 u69 69),Z1490,(R Z2379 u112 112),Z3376⟩,⟨(R Z868 u2 2),(R u36 Z1707 36),(R u36 Z2655 36),Z3756⟩,⟨(R u6 Z1077 6),(R u7 Z1977 7),Z2805,Z4032⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4156,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1372 u92 92) u123 123),(R (R Z2270 u100 100) u112 112),Z3198⟩,⟨(R u70 Z670 70),(R Z1529 u96 96),Z2424,Z3445⟩,⟨Z898,Z1760,Z2678,Z3818⟩,⟨(R u7 Z1124 7),(R (R (R Z2062 u72 72) u100 100) u112 112),Z2839,Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4080,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1190,Z2112,Z2892⟩,⟨(R Z526 u67 67),(R u32 (R u28 Z1393 28) 32),Z2315,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z727 71),Z1573,Z2580,Z3613⟩,⟨Z952,Z1889,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4121,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1246 121),Z2158,(R u57 Z2926 57)⟩,⟨(R Z601 u5 5),Z1466,(R Z2351 u48 48),Z3327⟩,⟨(R u65 Z821 65),(R u65 Z1673 65),(R (R Z2641 u113 113) u123 123),Z3716⟩,⟨(R u117 Z1039 117),(R u70 Z1941 70),(R u117 Z2784 117),Z4017⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4141 u48 48) u112 112),(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1318 u92 92) u122 122),Z2203,(R u57 Z3112 57)⟩,⟨Z633,(R u32 Z1496 32),Z2394,Z3384⟩,⟨Z876,Z1727,(R u36 Z2659 36),Z3776⟩,⟨(R u70 Z1091 70),(R u71 Z1994 71),Z2813,Z4038⟩⟩,⟨⟨⟨Z474,Z4164,Z474,Z474⟩,(R u28 Z1377 28),Z2276,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u70 Z677 70),Z1534,(R Z2430 u112 112),Z3491⟩,⟨Z916,Z1786,Z2686,Z3827⟩,⟨(R u7 Z1130 7),(R u57 Z2070 57),(R u117 Z2844 117),Z4059⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441057 ok2441057)
