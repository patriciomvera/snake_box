import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2476674 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7584211023) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 15033475168) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 15101272279)) (node (node (lf 647199) (lf 2072805) (lf 647199) (lf 647199)) (node (lf 128104984289447) (lf 16107044881) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545776) (lf 53332690001999)) (node (node (lf 118208171548823) (lf 141303956250817) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 123159664394326) (lf 16040452263) (lf 16040452263)) (lf 1044953874766020804) (lf 9445746397715736690848)) (node (node (lf 10537361557) (lf 3309873) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 62128917192783) (lf 15638257893))) (node (node (node (lf 1089541) (lf 132507192058063) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 10200743943) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 52232909905947)) (node (node (lf 401425) (lf 8389361724) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 126454038577176) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 88520954929289) (lf 3326211) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 131956428636256) (lf 106114751783085) (lf 106114751783085)) (lf 119860459299010) (lf 57731139018789)) (node (node (lf 6375596059) (lf 3162439) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 679955) (lf 16712016041))) (node (node (node (lf 1368199) (lf 4169459615997977296944) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 15301640199) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 68725987057755)) (node (node (lf 10403094675) (lf 8523726942) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 139649252048936) (lf 7315365933) (lf 7315365933)) (lf 47834057990211) (lf 8265145767599913156766)) (node (node (lf 17044376608787) (lf 3326223) (lf 17044376608787) (lf 17044376608787)) (node (lf 3557187603) (lf 138555109113976) (lf 3557187603) (lf 3557187603)) (lf 15906480331) (lf 61029942616103)) (node (node (lf 53328528793629) (lf 3162463) (lf 53328528793629) (lf 53328528793629)) (lf 103366643761306) (lf 50583038361620) (lf 1941613))) (node (node (node (lf 1286289) (lf 141303419314353) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 12080021521) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421881) (lf 139103322218715)) (node (node (lf 702645114753925252) (lf 141304359002353) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (lf 8486466157489704943750) (lf 436899747296051232)) (node (node (lf 837756402579759250) (lf 3277089) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685090997) (lf 6375989319) (lf 1071984270166769830)) (node (node (lf 123708011454621) (lf 1187973) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 122060287959238) (lf 68726792429613)))) (node (node (node (node (lf 548899) (lf 62129856897071) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 15436128358) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 14564384921)) (node (node (lf 1433745) (lf 2039929) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 16912449553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 69825498701855)) (node (node (lf 963857191810515078) (lf 9482770506747171700928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737416622121) (lf 136353804124246) (lf 35737416622121) (lf 35737416622121)) (lf 1044953874766020744) (lf 6778806339)) (node (node (lf 12684894365) (lf 3277117) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 14027448525) (lf 132506789404841))) (node (node (node (lf 565253) (lf 140203773452495) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 12080021511) (lf 99517413531813) (lf 99517413531813)) (lf 8523341883) (lf 414381199000682522)) (node (node (lf 1450129) (lf 17249050861) (lf 1450129) (lf 1450129)) (node (lf 102266259734699) (lf 139648178307096) (lf 102266259734699) (lf 102266259734699)) (lf 1613893) (lf 140202833862871)) (node (node (lf 119307280507017) (lf 3227913) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607919) (lf 126459138850916) (lf 132504104607919) (lf 132504104607919)) (lf 5167996997) (lf 468429893160960036)) (node (node (lf 10805829787) (lf 3342663) (lf 10805829787) (lf 10805829787)) (lf 34638576115739) (lf 6107586627) (lf 7449976875))) (node (node (node (lf 9740061023700435124228) (lf 132507192107241) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6912532515) (lf 16107044871) (lf 6912532515) (lf 6912532515)) (lf 1144019871287591070) (lf 6241869853)) (node (node (lf 29138736029715) (lf 69826371108926) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 119858847760436) (lf 15906218155) (lf 15906218155)) (lf 12027736546106338197510) (lf 9371950412022486253726)) (node (node (lf 50031738740763) (lf 3277077) (lf 50031738740763) (lf 50031738740763)) (lf 3959840803) (lf 14832738501) (lf 495453140528414790)) (node (node (lf 35736342732825) (lf 3342697) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 48934106488855) (lf 7584194605))) (node (node (node (lf 1417349) (lf 9445818464107210014896) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 12885426193) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389089) (lf 139103322218701)) (node (node (lf 1677910035) (lf 141304358969569) (lf 1677910035) (lf 1677910035)) (node (lf 4228243495) (lf 138550948364346) (lf 4228243495) (lf 4228243495)) (lf 14564335815) (lf 123710025212065)) (node (node (lf 2214830107) (lf 3309861) (lf 2214830107) (lf 2214830107)) (lf 12148056213) (lf 14027448519) (lf 66527500755045)) (node (node (lf 8265006124671624773776) (lf 11275378728) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714830349899919622172) (lf 122060220711062) (lf 139104396091597)))) (node (node (node (node (lf 1597573) (lf 7449927759) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 16644087928) (lf 55528357404707) (lf 55528357404707)) (lf 1564735) (lf 136904298930329)) (node (node (lf 1695879) (lf 16712016089) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 92369177608216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570601027) (lf 69825364451407)) (node (node (lf 48930482233367) (lf 9482761497348356702400) (lf 48930482233367) (lf 48930482233367)) (node (lf 62125695672361) (lf 125358956118106) (lf 62125695672361) (lf 62125695672361)) (lf 6107553867) (lf 6913024035)) (node (node (lf 14832607389) (lf 3244351) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 15101206733) (lf 16175145189))) (node (node (node (lf 1613957) (lf 1080995317645164718) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 12885426183) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341855) (lf 122060556427466)) (node (node (lf 1812111379) (lf 141304224522429) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 117659019165736) (lf 3020251173) (lf 3020251173)) (lf 6778626117) (lf 122610245099727)) (node (node (lf 101715631349897) (lf 3260685) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607913) (lf 139653278580836) (lf 132504104607913) (lf 132504104607913)) (lf 6241787981) (lf 15638241477)) (node (node (lf 10671579287) (lf 3293515) (lf 10671579287) (lf 10671579287)) (lf 270248416591036442) (lf 6241804309) (lf 7449894955))) (node (node (node (lf 368657) (lf 141303419363561) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 16912449543) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260897) (lf 8389402717)) (node (node (lf 29139004497941) (lf 140203773386943) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 131953475846196) (lf 12684992677) (lf 12684992677)) (lf 15503777987) (lf 53332690051105)) (node (node (lf 10404369013426501156891) (lf 3277079) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33538661834773) (lf 1695823) (lf 495452590436827174)) (node (node (lf 87045020344130017658339344) (lf 3187075) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504349) (lf 52232641372183) (lf 8389501005))) (node (node (node (lf 1679533) (lf 9445818463007429755056) (lf 1679533) (lf 1679533)) (node (lf 468400752277372936) (lf 14630469649) (lf 468400752277372936) (lf 468400752277372936)) (lf 141300197744801) (lf 1135030266232520860)) (node (node (lf 5838675991) (lf 141304358772929) (lf 5838675991) (lf 5838675991)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (lf 14564253833) (lf 123710025113761)) (node (node (lf 2214830101) (lf 3309863) (lf 2214830101) (lf 2214830101)) (lf 3422871575) (lf 14966972619) (lf 66527500754985)) (node (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 5973401625) (lf 1135039063399366860)))) (node (node (node (node (lf 1335443) (lf 69826438291535) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 17046741118) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 52233044189259)) (node (node (lf 927837191354318982) (lf 2072701) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468899) (lf 117657945423896) (lf 3154468899) (lf 3154468899)) (lf 6644359235) (lf 105784551419033653416149022)) (node (node (lf 396334361072533512) (lf 3219847) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 91882494582086001678942224) (lf 138553095848026) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410282221763) (lf 57731139264549)) (node (node (lf 4228128799) (lf 3178821) (lf 4228128799) (lf 4228128799)) (lf 1116994424494424216) (lf 8855446076609906966672) (lf 15638241449))) (node (node (node (lf 319495) (lf 62129856946257) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 120960977551514)) (node (node (lf 5570224147) (lf 139104127525053) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 7969822186296669536392) (lf 3211535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827497287824) (lf 139653412798566) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7315628109) (lf 15369543845)) (node (node (lf 14966579351) (lf 3244369) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 6241689621) (lf 495455339215929386))) (node (node (node (lf 368669) (lf 141303419347177) (lf 368669) (lf 368669)) (node (lf 1035920284480454790) (lf 10200743953) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738289143856) (lf 8389369933)) (node (node (lf 83417800140907063963435012) (lf 1153061708313116862) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 436900847076180048)) (node (node (lf 102815008776339) (lf 3277083) (lf 102815008776339) (lf 102815008776339)) (lf 32988906012692) (lf 7449747535) (lf 130857454854342)) (node (node (lf 123705863954585) (lf 1089543) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 423386749323493398) (lf 62129722662957))) (node (node (node (lf 647185) (lf 6577340466) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 15301640209) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728433) (lf 53332690034775)) (node (node (lf 5838725143) (lf 141304224686305) (lf 5838725143) (lf 5838725143)) (node (lf 11745452199) (lf 136352327729216) (lf 11745452199) (lf 11745452199)) (lf 15638143173) (lf 9445746397716005191888)) (node (node (lf 6241361941) (lf 3309867) (lf 6241361941) (lf 6241361941)) (lf 3355754518) (lf 16040845519) (lf 66528037642281)) (node (node (lf 3422871587) (lf 14362386518) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 8120967257) (lf 1135037413527748780))))) (node (node (node (node (node (lf 548869) (lf 7584210991) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 15301640197) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 136904298930391)) (node (node (lf 647215) (lf 2072757) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 16107315312) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 69825498701911)) (node (node (lf 118208171532435) (lf 141303956119745) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 125358687682646) (lf 16040583343) (lf 16040583343)) (lf 972891882010476680) (lf 9445746396616225063072)) (node (node (lf 12684861595) (lf 3326257) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 62128917192781) (lf 128108608659625))) (node (node (node (lf 73733) (lf 132507192058031) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 10201653272) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 423388948615282762)) (node (node (lf 663569) (lf 68726725247036) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 131951596797976) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 140202833862875)) (node (node (lf 101715631349911) (lf 3350935) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849709) (lf 136354475212896) (lf 132503030849709) (lf 132503030849709)) (lf 119860593516738) (lf 59930162274341)) (node (node (lf 4228112407) (lf 3211591) (lf 4228112407) (lf 4228112407)) (lf 33539064487979) (lf 6107619411) (lf 9150666052579048063144))) (node (node (node (lf 1630343) (lf 508967238280806448) (lf 1630343) (lf 1630343)) (node (lf 6912548903) (lf 15301927012) (lf 6912548903) (lf 6912548903)) (lf 864796144299262110) (lf 53332555816989)) (node (node (lf 10403111059) (lf 8523726910) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 9371954918371161194654)) (node (node (lf 32437673631771) (lf 3178773) (lf 32437673631771) (lf 32437673631771)) (node (lf 483379) (lf 139654620758136) (lf 483379) (lf 483379)) (lf 14027432133) (lf 61029808365639)) (node (node (lf 35736342749209) (lf 3277151) (lf 35736342749209) (lf 35736342749209)) (lf 104466155389082) (lf 50583441014804) (lf 7584194661))) (node (node (node (lf 1417361) (lf 132506789224625) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 12080783412) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421857) (lf 123709890977949)) (node (node (lf 810733704834072708) (lf 141304359002337) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 14564253893) (lf 123710025212121)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996881045) (lf 7449731143) (lf 130857387475110)) (node (node (lf 123708011454617) (lf 10200743941) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810925) (lf 122060287959190) (lf 139104396091621)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826572574799) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 16107044869) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 136903762043033)) (node (node (lf 1695889) (lf 17249018089) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 16912621692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 52232909938767)) (node (node (lf 1253401) (lf 9482770506747171569856) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 138552827412566) (lf 62125695688745) (lf 62125695688745)) (lf 1044953874766004360) (lf 6778806307)) (node (node (lf 14832378013) (lf 3309885) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 15101206735) (lf 16712016103))) (node (node (node (lf 1122437) (lf 140203773452463) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 12080701492) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705583) (lf 423388398255423514)) (node (node (lf 1712273) (lf 17249050845) (lf 1712273) (lf 1712273)) (node (lf 102266259726498) (lf 98967321215016) (lf 102266259726498) (lf 102266259726498)) (lf 5167947843) (lf 123710025162911)) (node (node (lf 119309428007063) (lf 3178765) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751766697) (lf 131956697071716) (lf 106114751766697) (lf 106114751766697)) (lf 6241755211) (lf 486444291670442020)) (node (node (lf 10805829783) (lf 3162443) (lf 10805829783) (lf 10805829783)) (lf 2287666513556575436826) (lf 6107586579) (lf 7315677259))) (node (node (node (lf 11342651529) (lf 141303419363565) (lf 11342651529) (lf 11342651529)) (node (lf 6912598055) (lf 16107233392) (lf 6912598055) (lf 6912598055)) (lf 1144019321196232862) (lf 68725718605901)) (node (node (lf 1677893651) (lf 141304358887647) (lf 1677893651) (lf 1677893651)) (node (lf 11879686309) (lf 123157382692916) (lf 11879686309) (lf 11879686309)) (lf 12027736550504854511622) (lf 1843297)) (node (node (lf 50031738707987) (lf 3162391) (lf 50031738707987) (lf 50031738707987)) (lf 3959840787) (lf 15906480325) (lf 495453140528414758)) (node (node (lf 53328528777241) (lf 3162479) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026781) (lf 52232641470535) (lf 8389501029))) (node (node (node (lf 1679493) (lf 8892402629997261095088) (lf 1679493) (lf 1679493)) (node (lf 216195324652584968) (lf 12886089792) (lf 216195324652584968) (lf 216195324652584968)) (lf 141300197744825) (lf 139103322218653)) (node (node (lf 47830433718291) (lf 141304358969537) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (lf 15638077639) (lf 141302345490649)) (node (node (lf 1946378261) (lf 3162407) (lf 1946378261) (lf 1946378261)) (lf 846777897163456660) (lf 14966989007) (lf 57731273498665)) (node (node (lf 8265006124671490523280) (lf 12080021509) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 95509714816837451367415836) (lf 1777753) (lf 139104396091565)))) (node (node (node (node (lf 1204359) (lf 7449927727) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 16912449541) (lf 55528894275619) (lf 55528894275619)) (lf 4362592315) (lf 16711884953)) (node (node (lf 1433759) (lf 16712016057) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 69825364451359)) (node (node (lf 396334361072549908) (lf 3162371) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 62126769446957) (lf 126458467762266) (lf 62126769446957) (lf 62126769446957)) (lf 6107521091) (lf 811075)) (node (node (lf 1302559) (lf 3277119) (lf 1302559) (lf 1302559)) (lf 864792845361676440) (lf 16174948557) (lf 132506789388457))) (node (node (node (lf 1105927) (lf 1144046262788145326) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 12886007872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96114251527134608856825886) (lf 999920078253801626)) (node (node (lf 3422724115) (lf 16980484317) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 119858042454056) (lf 4094009387) (lf 4094009387)) (lf 11953940561512599404548) (lf 140202699612375)) (node (node (lf 6789122479188201341064) (lf 3293453) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 131956831289446) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315529805) (lf 15638241445)) (node (node (lf 12819095707) (lf 3342667) (lf 12819095707) (lf 12819095707)) (lf 279255615845777434) (lf 5570600981) (lf 6644391979))) (node (node (node (lf 630801) (lf 132507192074417) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 16912539772) (lf 127005338443943) (lf 127005338443943)) (lf 35738356162593) (lf 6510321693)) (node (node (lf 1946361877) (lf 140754603065566) (lf 1946361877) (lf 1946361877)) (node (lf 15906218149) (lf 136351522422836) (lf 15906218149) (lf 15906218149)) (lf 14430101703) (lf 53332690018385)) (node (node (lf 10404369013426501148690) (lf 3162395) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 29140480991253) (lf 5436465227) (lf 131407277777095)) (node (node (lf 87046200935750735069642768) (lf 3219847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860085) (lf 423386749323591750) (lf 8389500973))) (node (node (node (lf 918828892453732484) (lf 811091) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 468400752277356552) (lf 14630920282) (lf 468400752277356552) (lf 468400752277356552)) (lf 106115557171377) (lf 1135028616763637916)) (node (node (lf 2080563219) (lf 141304224751857) (lf 2080563219) (lf 2080563219)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 15637995657) (lf 141302345474265)) (node (node (lf 4093911069) (lf 3162411) (lf 4093911069) (lf 4093911069)) (lf 4228177943) (lf 16040714443) (lf 66528037642341)) (node (node (lf 3422855203) (lf 12885426181) (lf 3422855203) (lf 3422855203)) (lf 106115557187741) (lf 66526963769431) (lf 1135039063399366828)))) (node (node (node (node (lf 1597587) (lf 69826438291503) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1187847) (lf 55528894341157) (lf 55528894341157)) (lf 4362592303) (lf 52233044189211)) (node (node (lf 1187857) (lf 68726792364093) (lf 1187857) (lf 1187857)) (node (lf 3959808043) (lf 119856968712216) (lf 3959808043) (lf 3959808043)) (lf 5570650179) (lf 105785658228184424664121374)) (node (node (lf 88520954929301) (lf 3227907) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494649641645491191824) (lf 139652607492186) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 120410416439491) (lf 59930162520133)) (node (node (lf 6375612447) (lf 3195205) (lf 6375612447) (lf 6375612447)) (lf 1116998273120665752) (lf 712787) (lf 16712081641))) (node (node (node (lf 581639) (lf 62129856946225) (lf 581639) (lf 581639)) (node (lf 2751782947) (lf 14630838362) (lf 2751782947) (lf 2751782947)) (lf 140200686117039) (lf 122060489179290)) (node (node (lf 3422773267) (lf 1153060608667254972) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 131952670539816) (lf 7315267629) (lf 7315267629)) (lf 15369609413) (lf 140202699579599)) (node (node (lf 7969822190145161576584) (lf 3244303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 434227) (lf 136355548954736) (lf 434227) (lf 434227)) (lf 14027432139) (lf 1062977070777794724)) (node (node (lf 14966841503) (lf 3342673) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 50583441129540) (lf 60480387891242))) (node (node (node (lf 630813) (lf 132507057856721) (lf 630813) (lf 630813)) (node (lf 1035923583082487942) (lf 10201735192) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738289143840) (lf 8389369885)) (node (node (lf 86321931657363) (lf 1153061708313116862) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 117660227125306) (lf 3288719403) (lf 3288719403)) (lf 127007486173379) (lf 436900847076180000)) (node (node (lf 120407194820755) (lf 3178785) (lf 120407194820755) (lf 120407194820755)) (lf 29140413874196) (lf 5302214727) (lf 130857454854310)) (node (node (lf 123708011454623) (lf 1106053) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 423386199232135190) (lf 68727060930637))) (node (node (node (lf 253959) (lf 2072825) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 15302008932) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728417) (lf 53332690034767)) (node (node (lf 84023517438318590189256710) (lf 141304224686273) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 138551351017536) (lf 12819226795) (lf 12819226795)) (lf 15637979273) (lf 8302034753247350751392)) (node (node (lf 6241624093) (lf 3178801) (lf 6241624093) (lf 6241624093)) (lf 4161060886) (lf 8781650092566125297862) (lf 13282160193960349040680)) (node (node (lf 6644097059) (lf 14630469637) (lf 6644097059) (lf 6644097059)) (lf 139100906021045) (lf 6510288921) (lf 1957999))))) (node (node (node (node (node (lf 286739) (lf 69826572574823) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 15301910628) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 123709622509721)) (node (node (lf 9961593105864873607174) (lf 1876149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222793) (lf 16643981329) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595480224) (lf 53332690001951)) (node (node (lf 711652314142883974) (lf 141303419248833) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8781505959783715651750) (lf 126458199326806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044949476048404616) (lf 6913040483)) (node (node (lf 14832345243) (lf 3178813) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 12396644407632502292496) (lf 136905372803303))) (node (node (node (lf 172037) (lf 140203907735759) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 11274616839) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 423388948615282714)) (node (node (lf 1187977) (lf 68726725247036) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 136349643374616) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 119307817394327) (lf 3178761) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783081) (lf 138553498501216) (lf 106114751783081) (lf 106114751783081)) (lf 1679437) (lf 486445941139456068)) (node (node (lf 6375596055) (lf 3227975) (lf 6375596055) (lf 6375596055)) (lf 33539064487963) (lf 5839151171) (lf 7449976931))) (node (node (node (lf 1122313) (lf 508967238012370992) (lf 1122313) (lf 1122313)) (node (lf 3154436131) (lf 15435874311) (lf 3154436131) (lf 3154436131)) (lf 1144019871287689390) (lf 6241869901)) (node (node (lf 84672462880915) (lf 8523595838) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 105565196386356) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 9371954918371161129118)) (node (node (lf 50031738724379) (lf 3195157) (lf 50031738724379) (lf 50031738724379)) (node (lf 417827) (lf 139654889193596) (lf 417827) (lf 417827)) (lf 14832771277) (lf 61029808365607)) (node (node (lf 53328528793625) (lf 3318163) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 1761367) (lf 8389533805))) (node (node (node (lf 1679505) (lf 141303419117745) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 12482723857) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744829) (lf 139103053766861)) (node (node (lf 810733705035423876) (lf 141304359002305) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228243499) (lf 131953878499386) (lf 4228243499) (lf 4228243499)) (lf 15637995717) (lf 123710025212113)) (node (node (lf 981886983952629915) (lf 3195173) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685058213) (lf 7449862223) (lf 1908841)) (node (node (lf 7084274890716363292816) (lf 10201636888) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810909) (lf 118761685827734) (lf 132507057823949)))) (node (node (node (node (lf 1204357) (lf 69826572574767) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 16107217008) (lf 55528088969251) (lf 55528088969251)) (lf 9298010295745849426076) (lf 16711950553)) (node (node (lf 1302663) (lf 17249018073) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 17046683665) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 69825364451415)) (node (node (lf 18143619768341) (lf 9482770506746634698944) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 139652339056726) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 843875)) (node (node (lf 12684861589) (lf 3162431) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 16174948559) (lf 136904835915945))) (node (node (node (lf 1220741) (lf 1144046262788341966) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 12482723847) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 122610379350171)) (node (node (lf 1204243) (lf 17249050813) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 55530505150531) (lf 140202833862863)) (node (node (lf 88520954912905) (lf 3195149) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833321) (lf 136354743648356) (lf 132503030833321) (lf 132503030833321)) (lf 7315497035) (lf 486445941139210276)) (node (node (lf 12819112095) (lf 3195211) (lf 12819112095) (lf 12819112095)) (lf 279256166205636650) (lf 5973368901) (lf 7315677227))) (node (node (node (lf 6198790635083801870468) (lf 132507192107217) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 16643981319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1581121) (lf 68725718605853)) (node (node (lf 1946329107) (lf 141304358887615) (lf 1946329107) (lf 1946329107)) (node (lf 12685025453) (lf 125356405981236) (lf 12685025453) (lf 12685025453)) (lf 13893165251) (lf 53332690051161)) (node (node (lf 10404224882845128286226) (lf 3211543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1482805) (lf 15906611405) (lf 468430992672604198)) (node (node (lf 53330676293661) (lf 3285391) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 52232641470487) (lf 7315693645))) (node (node (node (lf 1417373) (lf 9445818464107209818288) (lf 1417373) (lf 1417373)) (node (lf 468400752277372964) (lf 14362001425) (lf 468400752277372964) (lf 468400752277372964)) (lf 106115691323553) (lf 1135030266232520908)) (node (node (lf 2080579607) (lf 141304358904033) (lf 2080579607) (lf 2080579607)) (node (lf 7449600047) (lf 117660629778496) (lf 7449600047) (lf 7449600047)) (lf 14027382921) (lf 123710025179297)) (node (node (lf 4093878299) (lf 3211559) (lf 4093878299) (lf 4093878299)) (lf 4228276263) (lf 16040730831) (lf 66528037642343)) (node (node (lf 1335331) (lf 12080685108) (lf 1335331) (lf 1335331)) (lf 95509714830349899516968988) (lf 6510288983) (lf 139104127590605)))) (node (node (node (node (lf 1335431) (lf 8523735119) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 16912523388) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 1117015867454570648)) (node (node (lf 1695903) (lf 141303956054201) (lf 1695903) (lf 1695903)) (node (lf 3020251171) (lf 102264782405656) (lf 3020251171) (lf 3020251171)) (lf 5033746499) (lf 69825364418639)) (node (node (lf 396330512580509704) (lf 3187075) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 62126769446953) (lf 131956025983066) (lf 62126769446953) (lf 62126769446953)) (lf 12175256455500821782594) (lf 811043)) (node (node (lf 2214846491) (lf 3309887) (lf 2214846491) (lf 2214846491)) (lf 1116998273120764072) (lf 132506252353741) (lf 16712016101))) (node (node (node (lf 73735) (lf 1144045712428351662) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 14362001415) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 122060556427418)) (node (node (lf 1812127763) (lf 16980484285) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 123156577386536) (lf 7315234859) (lf 7315234859)) (lf 13758931139) (lf 122610245099679)) (node (node (lf 7969714099905612644488) (lf 3326221) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855234388183685070992) (lf 136354877866086) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241755205) (lf 128108474179749)) (node (node (lf 14966579355) (lf 3178833) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 6241853509) (lf 60480388087882))) (node (node (node (lf 237573) (lf 141303419363537) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 17046683655) (lf 127005338427555) (lf 127005338427555)) (lf 35738221944865) (lf 68725987057741)) (node (node (lf 3556974613) (lf 140754603065534) (lf 3556974613) (lf 3556974613)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (lf 15503843527) (lf 53332689952801)) (node (node (lf 120407194837147) (lf 3195163) (lf 120407194837147) (lf 120407194837147)) (lf 33538661720085) (lf 5436465223) (lf 131407277777063)) (node (node (lf 87046201075363972919820304) (lf 57349) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860077) (lf 423386749323591702) (lf 68727060930661))) (node (node (node (lf 253969) (lf 811059) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 15033171985) (lf 97318121824421) (lf 97318121824421)) (lf 106115557171361) (lf 1135030266232406172)) (node (node (lf 47830836371475) (lf 141304224751841) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 15638077637) (lf 123709890961569)) (node (node (lf 6241394717) (lf 3195179) (lf 6241394717) (lf 6241394717)) (lf 4161159206) (lf 14966972615) (lf 62129454227497)) (node (node (lf 6644080675) (lf 12885991488) (lf 6644080675) (lf 6644080675)) (lf 139101174472891) (lf 53332287348761) (lf 1080994217999302828)))) (node (node (node (node (lf 1597603) (lf 110621361578709332299202606) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1105937) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592287) (lf 51133398278219)) (node (node (lf 139273) (lf 8389492828) (lf 139273) (lf 139273)) (node (lf 3959775267) (lf 123155503644696) (lf 3959775267) (lf 3959775267)) (lf 6644392003) (lf 105785658223678075989245982)) (node (node (lf 84122774184073) (lf 3260675) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645356941328) (lf 125359358771296) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 113263389532354) (lf 59930162520101)) (node (node (lf 2080595991) (lf 3227973) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 745555) (lf 136905372803241))) (node (node (node (lf 1122439) (lf 508967238281003088) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 15033171975) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 1810525)) (node (node (lf 3025491222364862709779) (lf 2089087) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009381) (lf 136350717116456) (lf 4094009381) (lf 4094009381)) (lf 1026932878448541828) (lf 140202699579551)) (node (node (lf 7969822190145161560200) (lf 3260687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959857203) (lf 138554572243056) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 3195229) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637210) (lf 50583441129492) (lf 59380205174826))) (node (node (node (lf 630829) (lf 132507057660081) (lf 630829) (lf 630829)) (node (lf 1035923583015338118) (lf 11274616849) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 35738289045536) (lf 105181121531399715726917660)) (node (node (lf 99516071190675) (lf 140203706269886) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 436900847076114464)) (node (node (lf 120409073901723) (lf 3211553) (lf 120409073901723) (lf 120409073901723)) (lf 270245118056103956) (lf 6375989323) (lf 1071984270166769830)) (node (node (lf 106113677893785) (lf 1187845) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 122610110881991) (lf 68727060930605))) (node (node (node (lf 385031) (lf 2040037) (lf 385031) (lf 385031)) (node (lf 101716705222823) (lf 15435874321) (lf 101716705222823) (lf 101716705222823)) (lf 141300197630113) (lf 69825498701915)) (node (node (lf 87421443301523) (lf 141304224555201) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (lf 15638143185) (lf 9445746397716005191840)) (node (node (lf 3394471143134332141588) (lf 3211569) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 34088216215574) (lf 1712209) (lf 132506789404901)) (node (node (lf 6644129827) (lf 14630821978) (lf 6644129827) (lf 6644129827)) (lf 139100906021037) (lf 8120901657) (lf 7584211047))))) (node (node (node (node (node (lf 548883) (lf 62129856897103) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 15435874309) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 16711885015)) (node (node (lf 1302673) (lf 138555109966004) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 16644186232) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 69825498701903)) (node (node (lf 963857191877664902) (lf 9482770506747171700960) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (lf 1044953874094915720) (lf 827491)) (node (node (lf 10805813397) (lf 3195197) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 12396716465226540220432) (lf 16175145191))) (node (node (node (lf 303109) (lf 140203907735727) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 11275395112) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 423388948615217178)) (node (node (lf 1319057) (lf 68726725247036) (lf 1319057) (lf 1319057)) (node (lf 95669055742114) (lf 138548666662936) (lf 95669055742114) (lf 95669055742114)) (lf 111063963566275) (lf 123710025162959)) (node (node (lf 101715094462601) (lf 3211529) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030849705) (lf 139653010145376) (lf 132503030849705) (lf 132503030849705)) (lf 5436448843) (lf 486445941139456036)) (node (node (lf 6375858207) (lf 3293511) (lf 6375858207) (lf 6375858207)) (lf 34638576115755) (lf 5839151123) (lf 7449976907))) (node (node (node (lf 9739988966106397196292) (lf 508966138500743216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628003266595) (lf 15436144742) (lf 56628003266595) (lf 56628003266595)) (lf 1144019871287689374) (lf 8389369947)) (node (node (lf 1220629) (lf 69826371108926) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 117659824472116) (lf 12684992683) (lf 12684992683)) (lf 12027664488512300269574) (lf 9371954918370892693662)) (node (node (lf 50029859659795) (lf 3227925) (lf 50029859659795) (lf 50029859659795)) (lf 417811) (lf 15906513101) (lf 56631493189671)) (node (node (lf 53330676293663) (lf 3342687) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026805) (lf 48934106587159) (lf 7584194637))) (node (node (node (lf 1286277) (lf 9445818464107210014928) (lf 1286277) (lf 1286277)) (node (lf 57727649128487) (lf 12483436602) (lf 57727649128487) (lf 57727649128487)) (lf 106115691389105) (lf 139103053766813)) (node (node (lf 1237015) (lf 141304358969585) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (lf 13356277897) (lf 141302345490653)) (node (node (lf 1286173) (lf 3227941) (lf 1286173) (lf 1286173)) (lf 12685058197) (lf 14027448523) (lf 62129454243941)) (node (node (lf 8264866511433774596240) (lf 11274616837) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95507501207548606221221916) (lf 999917878962077846) (lf 132507057823917)))) (node (node (node (node (lf 1335429) (lf 8523735143) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 16643981317) (lf 29140078338083) (lf 29140078338083)) (lf 9298023808193998979228) (lf 15101272217)) (node (node (lf 1433735) (lf 17249018041) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 17046839422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 52232909938719)) (node (node (lf 18143619768329) (lf 9482770504547611443392) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 123159932829786) (lf 35737416605737) (lf 35737416605737)) (lf 6107537483) (lf 6913024067)) (node (node (lf 14832345237) (lf 3211583) (lf 14832345237) (lf 14832345237)) (lf 136902151184537) (lf 132506252353743) (lf 15638257833))) (node (node (node (lf 1351813) (lf 1144046262788341934) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 12483354682) (lf 125906229502117) (lf 125906229502117)) (lf 8523341871) (lf 122610245001371)) (node (node (lf 1543675923) (lf 141304224653533) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 105564391079976) (lf 3288703019) (lf 3288703019)) (lf 6778560579) (lf 140202833862815)) (node (node (lf 119307817394325) (lf 3244301) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607917) (lf 138553766936676) (lf 132504104607917) (lf 132504104607917)) (lf 5436448837) (lf 15906709733)) (node (node (lf 14966595743) (lf 3244363) (lf 14966595743) (lf 14966595743)) (lf 279256166205636634) (lf 6241804357) (lf 7449894987))) (node (node (node (lf 237585) (lf 132507192107185) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 16644104312) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260913) (lf 6510321741)) (node (node (lf 3556941843) (lf 141304358756543) (lf 3556941843) (lf 3556941843)) (node (lf 15906250925) (lf 126455917625396) (lf 15906250925) (lf 15906250925)) (lf 14430036163) (lf 53332690051153)) (node (node (lf 10404368998033204142098) (lf 3227927) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834789) (lf 8707854109071898132676) (lf 495453140528185382)) (node (node (lf 53330676293657) (lf 3252619) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504365) (lf 47834326425623) (lf 7315693613))) (node (node (node (lf 1679517) (lf 9445818464106941382832) (lf 1679517) (lf 1679517)) (node (lf 468396903785332744) (lf 14362484822) (lf 468396903785332744) (lf 468396903785332744)) (lf 141300197744817) (lf 1008927827197264028)) (node (node (lf 47830836387863) (lf 141304358904001) (lf 47830836387863) (lf 47830836387863)) (node (lf 4058562945784431853606) (lf 119859653066816) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 15638143175) (lf 141302345490641)) (node (node (lf 6241361947) (lf 3227943) (lf 6241361947) (lf 6241361947)) (lf 4228276247) (lf 13893198023) (lf 62129454243881)) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 8120901719) (lf 139104127590573)))) (node (node (node (node (lf 1597575) (lf 8523735087) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 17046683653) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 1794139)) (node (node (lf 1695919) (lf 1153058409375531192) (lf 1695919) (lf 1695919)) (node (lf 3959791659) (lf 105563317338136) (lf 3959791659) (lf 3959791659)) (lf 5570617411) (lf 69825364418591)) (node (node (lf 396334361072549896) (lf 3195139) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 91880723694654925561987088) (lf 136354072559706) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 120410416455883) (lf 1876069)) (node (node (lf 2214846487) (lf 3350935) (lf 2214846487) (lf 2214846487)) (lf 1116998273120764056) (lf 16175079633) (lf 136904835899561))) (node (node (node (lf 188423) (lf 1974385) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 14362402902) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405471) (lf 999920078253801626)) (node (node (lf 3422740499) (lf 16980353213) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 15369543875) (lf 140202699612367)) (node (node (lf 7969822190145161576596) (lf 3162383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497320592) (lf 138553901154406) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315497029) (lf 130307497435301)) (node (node (lf 12819095703) (lf 3211601) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 5973254165) (lf 60480388087850))) (node (node (node (lf 368645) (lf 132507191877809) (lf 368645) (lf 368645)) (node (lf 783718705347707014) (lf 17046757502) (lf 783718705347707014) (lf 783718705347707014)) (lf 292768064666468384) (lf 68725987057693)) (node (node (lf 3557007381) (lf 140754602934462) (lf 3557007381) (lf 3557007381)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503909063) (lf 53332555735073)) (node (node (lf 120409073885339) (lf 3244315) (lf 120409073885339) (lf 120409073885339)) (lf 32988906012708) (lf 6376005711) (lf 131407143297191)) (node (node (lf 106113677910169) (lf 1105925) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 396364601467912214) (lf 62129722662989))) (node (node (node (lf 385041) (lf 679987) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 15033573472) (lf 101716168335525) (lf 101716168335525)) (lf 106115557105825) (lf 1826911)) (node (node (lf 5838659603) (lf 141304224751809) (lf 5838659603) (lf 5838659603)) (node (lf 16040468655) (lf 131954281152576) (lf 16040468655) (lf 16040468655)) (lf 14027366537) (lf 123709890896033)) (node (node (lf 4093878293) (lf 3244331) (lf 4093878293) (lf 4093878293)) (lf 4161159190) (lf 16040714439) (lf 66527500738601)) (node (node (lf 2886000675) (lf 14362001413) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 66526426882073) (lf 1135039063399170220)))) (node (node (node (node (lf 873787397950718084) (lf 140203907735783) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 1187975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523358271) (lf 51133398278171)) (node (node (lf 270353) (lf 8389492796) (lf 270353) (lf 270353)) (node (lf 10994520702001000833058) (lf 125354526933016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 3615931174303144902723) (lf 123710025195735)) (node (node (lf 119307280507029) (lf 3293443) (lf 119307280507029) (lf 119307280507029)) (node (lf 97318524526761) (lf 126458870415456) (lf 97318524526761) (lf 97318524526761)) (lf 119860593524939) (lf 55531981545509)) (node (node (lf 4228112411) (lf 3342661) (lf 4228112411) (lf 4228112411)) (lf 34638710399019) (lf 680003) (lf 16175145129))) (node (node (node (lf 1237127) (lf 508967238281003056) (lf 1237127) (lf 1237127)) (node (lf 3154452519) (lf 15033491552) (lf 3154452519) (lf 3154452519)) (lf 140200551866543) (lf 6510321755)) (node (node (lf 10134659219) (lf 69826438225983) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 138549740404776) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 9371954918371161194702)) (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 139654083887216) (lf 3557187619) (lf 3557187619)) (lf 14832738507) (lf 57731273482279)) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 48384015106068) (lf 60479716802602))) (node (node (node (lf 9887797121271134814212) (lf 141303419314385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 11275477032) (lf 1384489) (lf 1384489)) (lf 35738154827808) (lf 123709890977997)) (node (node (lf 99516339658901) (lf 141304359002361) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 123157785346106) (lf 4228259887) (lf 4228259887)) (lf 127008023109831) (lf 436900846807679008)) (node (node (lf 120409073868947) (lf 3244321) (lf 120409073868947) (lf 120409073868947)) (lf 32988905898004) (lf 7449731147) (lf 127558852591782)) (node (node (lf 123705863938201) (lf 1089553) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 122609976533143) (lf 68726792429645))) (node (node (node (lf 385055) (lf 2039989) (lf 385055) (lf 385055)) (node (lf 97318121824393) (lf 15436226662) (lf 97318121824393) (lf 97318121824393)) (lf 7121298999747529801888) (lf 53332690034719)) (node (node (lf 118207768879251) (lf 141303956250849) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (lf 15638143113) (lf 9445746397716005126304)) (node (node (lf 10805813403) (lf 3244337) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 62127843434573) (lf 136904835916005)) (node (node (lf 3615787041520735256611) (lf 15033171973) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100906021021) (lf 66526963769369) (lf 8523751535))))))
set_option maxRecDepth 524288 in
private def p2476674 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x334653b8ccf8ca22272375ccd10b36335c4428a63199e22343758cc70bd6183c66a8a5a99af335c3b28ccf111a2a1c3758cc7151602ac054806500c629ec3fc8773150623b44358a8f0ff62e7c460850d0d1a33663188a7299af333c44686eb198e2a2c2f589dd0136183c52d859b19aa298c4428a7b0e0e1f2c392872710f2227444f84b1057a07cc323865b14e6017c318892b0a1a24545cf87bd12e60e8c173829e99ab2a2c1a680d5110e16f42df8cd5113612a43e087c506be2a0c10487910e7533564428a63011602240328063113a227c32383c507ba0f4c5398a6b14ce18c447889050a3a2a3c541801d0ffe0a9c461841107752dce48a8b7299a710441e28484999f331c05580a70dfe19dc54580a900ca018c667864714e61a8c54788c10ff61ffc541886d10de1cbc3fc4ccf999e33463008a6e999f17ac667860f14b5333e2cd8ccd9992298c4428a7b19971f2c44e4cc7951617ac50d89dd01360194030863d0cea1bcc300860f14de296c2cd8cc71992298c4428a7b0e0e1f2c2dd85bd096212bc06980cb10f21c9c45281f3057a2dba664c0d50b79331e54580ab01521d9444e87c10f8a33164388a8299871dcc5414cc187ba228265fc0d506b132f614b829d0c4a188c0a2814b0a26143c5b749ab93a226aa65dc4a30a7a12f2624c59518912f5e2048bd6997309543af4cb7904609543ad4cb583c219ac37e4cb391a6235c21e8b9c990f137c6434cb18a9a01cc33587f8995f152425e4cad904621ba655c06300ca02ac3fc8870995318ec31885e90186199c0b04ca7835606dc2424b7f8cce2dfa652c5730ace21ba651c43b11b7209c46d4ca1904a16344374c9f8716078c09d4c9d8c1e1c0264dc4d50eb132664ee89d7105620a404c4c978f0e1d6a64ac41f1781324e43882f710cd32464fb8c8f99022fc2646c2211917093c1464c8989aa321e4108758985b30b462a4c85809604ea641c2390ec532062f78c0298ff19e436d4c7b897e1d8a616cc2d0bd631ea63ec4291875317e3e58a02985b220c5098c7f18fa039c6168c5e98ff2fc40738029004a17e42f789ff13ee30ac4fd859d0c8e170263dcc7b18fb300c4fb4c7b984218244f14c79883e230a63bc2390eb52fc65f88a0e98eb1a0c6374c73900a2302638c027004a0d7a637c41f118931b6116828c98d731ac5034c2181e23082635cbd1140531a649e89cd1325261e4e9898698cf0f34632c7c5113d31862088bc098432fb46104c2f8aae30ba610c0e7184227ac6308883142531864fb8bfb18c227fa5eec37f17b9318e26b85e8938327444e04c618c0230b262fcbfb13fd2f9e460860117cd25064e38923810a248c4a04c5d901e281a62dc411187531661e983ae98af1ffc4604c5597da27aa5fdc029004a2fea629c15f078530865f88c208fcb1f940394c5190322302627c3dd08b5313634388c698971fa44384c498fca21c2614c7e91851311e4028c458e0a1d22621c7050e993106386874a987f1c1440287670e9530f649c8817010930ee34188c498731aec61bc82911a530d626b875898670bfc04c4c318d0e1b7c617c559118130b65dd89fb18571a7c2f14c298fd601ca613c8051185309617e83c298471aa446b4c218bfa283a60fc80f0ea1254e4e88952983b06ec2244c1b89ae179260cc8770b7d305e40a88c2982b02140a7893912ab274c4aa4c138faa1d9c5d64c118d06303e40788c0981b174c2b188c09817202c4604c098d1a2312603c331090d30161fd83bc980700a40128c018b3616fa5ffc3cd11411fbe3f7807297fb133c2f24bfb8ca2170a5fcc7a117b52fde40f88d497eb15bc28e4bbb805200945dd4bf389ae179a5f8cbed10fe27aa5f7c67711892fb60138025175d2fae21c8b6497d319f44624be78cee178a5f2c60117c7165c3804be18c02178a5efc6b50bd12f76198848897b7181c44b4bd9871a0cc41474bd7880e01ca5eac37f045a0a225e8c70517a12f4e3ea8a0297a300a40138728979f1acc2f44bcd8c8222824b7c9cf12dd2f2e17588c297930cf45e3c027004a0d6a5e2c4c50ba615943a44bc389ae1d7a4d2c9cf13492f0640788c2977f168c34584c50ba52ef625f8748977716742df4bb98f021d7a5dbc81f10dd2ed647886010d521c025d9c78b0ebd2ec619e83d306ad2ebe19d835a975b1c143934bab8b3a21e25d4c2db053d2e9e24785290a2a12cc4d589d113312e762bb8b9c974b20ac2bb809897471c1c3e187b6974309443c6875e973f1c1c3e587b4973b0c0c04c4b9b91ce234a5ccc7070f7d2e5e3fe8b1e972b0a841df4b93904a2e4647088d2971f03e407b8b8a971b2a7406a8aca971709241258b5796ae002a5c4c4410d7a23725c3c15f0c692e1607883769707090c1ba4b81922e002a5b6c00b04362db25bfc66500e52df649c8b7b80be2de648c892c96ef1ff43a54b75922a033c5b9c91300152dc606b8b6f80162db602f891313a224aa5b5c7730e4d2d9e5b3893696d326ac5b3c9d113692d961f783bc96c710a44614b618faa2d7e1ee889e96bb135c2f04b5b899a2d6628d84a696af021448b89d312712d5649c808496a72b3c3b68ad096a32d3c5968b350ece2cea5a7cb4f16521db45954b4f8ed21dcc5994b4d960617cc58e4b4996922d2e2fc85ef16012d2658485ed16452d1e0b0800d00e5) (ReplayFast.packedGroup 6 0x207c3f18a7f0ed229ea083ca6f1aca2a1c2f781070b3619dc31e8d671a8e296a6b3c5ef014e029409a80c71a8935960838a6f0c7a029c052806113c221fc6b28a5b026a038c00d8d670156029403289e110fa12f42854d67815602940458a1f00ca27843ca84bd0f1613842814d6590fe298c66bc5f119ad358e20f837a9abf17b466b4d5d839e1b6a083c0e714de166c33b81071abe2a1a083c677020e039c537859b1aba296c2f885d49abb298c07380a7014a021c50f81090676006405f80c3027a0e3c535808900c60ddc20884131aaa299a083c0a7014a021c50f8d5d1ac62a1c08383890279358e0738a6f1ac3166c6afc5ef0ba935760438a1f017e04226adc4bf0a0535662f88d578b36351a6aac2a70785354e18a883e9aa31fec4354d4f8c7a1bfa6a6c59b0b75352e3fd88c09a931fec4694d4781e217526a2c59b0b7933fe3b287730ed233fa6a1ccbd1745350628e863a9a7f10645f44d3d815202943b287770522297a69dc51d0c7134e641a886e9a6f203c3a44d358ffe34ce34188c09a63166c32885bc9a5f0d0c1bb4d2d84c220fa695c411085212141fa8a669a53203c3a54d278ff61d2a692c37504c21162691c5a516e5348633b86309a3f03c468ec41306ed346e121874c9a33167c2d08b6e9a2f1c1c3e684b10e49331605580a90f821f0c6624cff94fe33fc5414d158f96227a689ca1b13ba026c06580d316dd34461a188789a1f12fc2824d0d883e0dd2375c37b06f2107c19d86ea9a171c1c3e187730e4934263e18a829703002c4b6891793a6245a48cc919095e2e025becb7d0109341e33b86da9a0b21dc1bc4d03897e175a680c0f10bad33fe05580a900ca018c40f8bb70ff221aa67ec2bd056e117a67dc0f106f133e620e80f919ef0cec1bb4cf58f3e0a2a679c7bf0f6e14b428a4ceb838e107422e4ce98f8233663cf8870998f03441ac4c0181aa3002375ca6306fe29aa371c5eb0dd621ec4418881150e298c53d8cc714d633646748a7f19d62a3c67986e314bd33ce3b48707015602a410c8bad0f821f0c54188e110da33c63fd8cef84861d2a48ac33d078e0d5a371cceb151e17ac3758cc714d633646748a7f015602a437187fb0ffa2a0c470879f10dd1b8e6788ceb151e17ac375888314c621ec5438cc714d6220453d8cd919d229fc3b487071436277405480a50136019403180610e961d2411c84bf19e60824145828719ea33bc33b88cf0f3e2a0c3fa87c3117620fc31e86e314ee19bc36d8ba30c5a1154149891507820cf45334cef8dd6220453d85eb198e29ac66c8ce914fe21ec54387691106298c25f8cef0e0e286c4ee809b0bd229bc2cd8bc509860cec5c7837699eb04ac1cb4cf38e0e02ac0528bad0e521f0c2548a830f3e1412678cceb151e17ac375887b150e331c535888114f633646748a7f0ed21c1c05580a9014a33c43a5823919e623843cf828b10e208243e08bac99e717ac3758cc714d633646748a7f1106298c43d8a87110229ec3b48ceb151e33c450d89dd01362a0c5d182930776299c19e83c7122933be6758a8f0bd61bac6638a6b19b233a453f841119de33c63fd87fd11aa23845414cef882217ac375888314c621ec5438cc714d6220453d8cd919d229fc3b487071436277404d874b0e920cec209841d10f2299c2d0859f07762e2c149855b0f7d33ae2f586eb198e29ac66c8ce9192a29fa674c87b150e220453d8ce90eca1dcc5418bb7151e220453d8707015602a467588a910d633b63fd8c7899d702ac054887110de1f043fd87b711860a4c208841919d52ede05580a911c22eda674c88114f6220c53180a9014a33a410482190676297c672808900c608e412882a706ea10442098ceb8776299a674c707015602a405287270e521f043e184a915061e1c438850511c223e425f84d7151e29dc5378ce78b361a0c2e94ce58f1e0a2a66cc6eb1106298c19d86eb10f62a1c4418a63110229ec1e288ad116a336450d89dd01362452670c78f0eb1331e375888114f6220c531887b150e286c4ee809b198e0f1445688b507ea299c19e8cd9122b1c1c43c835906ae16842cf85b301ae084c10d800b0e4a244c3e68915125724ac02f4cd9815602a43b287731989331e66386ea99ab19dc37f4cc7998e220453d888310f6298c05480a719aa336424488e511f62a3c66ec7ff150533663fd8707015602a42358cd9151e203c3ff8a7f15061e1c4374cd98872234c533833d175621e4539859b0d6629ba66ac4110e0e298c05480a711862a3c21c8a67067a21e42cd8a6f11ca2eac2448a730d66234c1bb80e70bd212fc66a8707015602a43e087c3150621c440f87650e9229fa66ac70714c6299c19e8bab14e621e42cd8a6f0152029404387b50a1a182452d80d506ea0d6c11c820907320a2c2778ca8998f220453d87070152029c24288ab11fa239447d8a77151e2a0c3e187ff0f6a230428686770cfa3362375c6eb14ee331c545865119aa22145318cc114d63374547888514c602ac054808b01120194031889d11421f043e283c507a62a0c533879110d61fec46188c1082219dc33e83bb14e60a9c318801d0a39337654586eb14ee194466a888514c6338466e8ce3878a2282670c43914ce337e1e988a099bb02a4053848511de2a0c66dc7c51139335e2cd8cc899ab2a2c53d87cb0dd6)) (q (ReplayFast.packedGroup 6 0x21274ac2c9054d3a4e32b8e9187ca2282747c89f113a0f941f1865500bd3a3617682eb06e93a2e2188e898d122312068c0d107ca0d62743c17906b124ce02f89c512653a163468e838b46174a740c8730e4939fe0c786fa9cfb21a42a3886e9cf706bc2434e7981ce0de273bc1e1090939d626b8ce0922f245c0054e7381ce12fc2f34e718c82336a5bcc31700be2de44be4e6f89ae17a40738e6f06f126764e7899c9cdf08e43af4e6d84a61d7a735c2df05ba0dd2734c2091c89399e1e283ba9ccb0f1406383589337274c4cd4e638f42184c44b4e5f8ff622fc72f4e61818206040714e5f8bb2397625f875c9cb7080c11a4e59809604ca72bc3bb05f20a9a72ac2c5054d394e10283ba9ca3012c309813a9c9f190444e4e4d81e2045a725c7fb11b9392611c83789c8f0924388874a9c8b1f0439d4c69900e20240428c690865390e2c38b6796ce0212720c67d118138fe3e1883e9c7b165c4384e3b8d66237271cc1a902fe079a71bc293174538b671687489c6b12a42be85029c6720fc1048307050d38c63d088969c5f1fec6204e2d90e6175a715c9050fe7165c43747e58fce1f923f8c7f100e21fca714c317010a24dc4bd4e2792f626864e889a09c4b1dd46a94e23868610a41d7444789aa1d7a222c44701261112710c657114205cc36d4e1f8862387634b88c49c370bf41534e198cd219ac0394e178d021b7c70ac5550ba5384e0378071081538462f68d4c9c1f1da43a64e0d8686382e2098374986701046194e09904e10fc46a4e07864e3816413886e9c07293c04c493793a224da700c4a30a3937fe46e88d3087224426fecdf5151629ec6fdc63d1995272e4e889ca9beb35fc6dc86610ea6166c2e28b490156029431e85bb1bea12a452d86150a0612fc6804df58ea636e42cd85c51afe19845a480ab014e029431e85bb095216f406386e30a0604d425f8df49bf308541ec833f06ad37de19e83569beb039c2eb4df391be234a6f8c33b170937be3e0889c9bab0c544234d99815602946ad4d898ece1c926bfc6e300c2019443d8d891afe23fc33a4d89820e02ac053806100ca37ba6bfc87b151636645414d2b8c7a22723a9c753150e21ec6958753150e29bc03080650c0619d2695c1070ea62a1c05580a700c2019433a870111fe23a44818dd4943f1c143b58d828ea729bc3a98a1f151e2a2c6958a830c7a35fc6c44def8e0219d26c4c0ab0152029c44e88a10f820f1443687fb1186104420f8d889aff041c03080651afe19d43798b5c9bbf10446d34d7f943e2a3c6958a8300c201946ef841f1afe29aa6f4c70d1bcb203c6774ddf9bbe039c083806100ca178c37986749bbf287c5458d2b150622240838089010e18f46f28a6b0892242c37985e317fe299c4508cc1078a298c6ef837b14fe02a405282390486297c1c2879f051d37966958a8300c201946bfc9050ce91d4e5378a1f151e041c3a985e10bd2039c6f28d7f11860dec6c9c7fb190535fe50f8a8f020e1d4c2f085e91bca29fc5e08a8e8ea7287c6958a830ea62a3c044808b106a29fc25f8d7f0eca364c3f1880f188a29ea6c9ca7f015602a443688fb192a29aa3a9c0ab015222ac459886d0ea621c250fcd2b150636e4083808b00ca37a44708d651ba2234c53f87fb1b261d2425f85e10bd2375c0438a1f0c1204126f6c0e70bd137a66f48d2b1506041c05580a711da37ae30087009bd3018403286749bcf17ac5ae4de5882202a40538429083e299c53583f508fe04ac6ef4d2b9a56041c05480a71bca17a407388ab116e220c531833b06ee104446b8485151e107c5354dab885236ac2098a8f11ca29aa6f2c4d7097e34ac53f876d020e22ac4408a7b0e0a311c3a48d49151d378e06a85c29a5734ac03080650c0219d26f0c01b09ba04142f44d2b9a5636645454ddd8822230a695cddd151e36fc20f8a6b115634aa6efc087143e041406183bc9bbb041c2f180e71bb60ddc20888ab11ad376e19d8dd99106298a6ebc01b018635026dcc1070156029c03080650dc619bc339870111f236e447e8dd595062a3c5358dd3883e36fa6e8c8e11b9f207c4694dcd8952142a6e5c80f14fd34ae05480a71a55372638288789b8f19f462b4dc584a21d6a6e1c41f19ed37063fd88c29b7f1ffc4614dbd910219ca6ddc4bf0ba536e647187009b6f23e43804db58832230a6d9c7c31b5d36c63c888709b5f1c1c3934dad86ee2e3c1ba493b927602126b2c0ab01521d946b24dab8152029c2088413090e29aa6d4c4d1094d369e07383769b4b1f543924da38036057c6a04da1854e0eea6cfc5a31a8d36763e2883e9b3718f44504d998c7a336a6cbc79b10dd365653f824306f1364e40f870d14fd36463ea889c9b1f1c1468d4d8d8f8a2a0a6c5c7fd0e1a1d226c4c48514d5361e3fe87489b0b0cec1ab4d818ff623525dbca7f0f0e2eda6bdc4510db535762ff8d5c9adb08645d6410780ca01840838d6d0d521acc3374d6d9ada19dc6bd8d811505360e10c87289b032a3c46087fb101e29fc3c38d7f815602a443788af10d535f605580a911e61e144374d7b951e35e633b8c569aef1f043924d7598e629fc6b9c0ab014a135c3c586070a1135c606a835a9adf17f46644d6d820e019403086750d3e19ca083c6e3020d35ae1e383ae9ad30cec43c4d678952140a6b2c86f10e2) (ReplayFast.packedGroup 6 0x19e455889f714da28d47a84f3b963a3cc6581867916213cb67988f2d0cf23d12539ca73002e004c00a89b09e5f3cbc5a48f4916923cec55889f714da28d457f8ac7160208642ce8f1e9e77166c7a18f4f1e762b227a9c9fb147229c45598f5184323c7a7a7c33d1e9b166c7914f439e4a2b2a797cf2f1e863d2658e8acd16062c4431f833d0b3621e42de85bb0c46127406785291e913d2e3868b289e93290450187151e8f12cc005899e9e6b12642aa85bd0b76033c2978f349e873d0c7a2c87b16313d0e793887b15a93d0643d8abe9e77174c2ea8bbb0c7e16f431185bb0db21b6c0b880af092a14a4051803b1e763cdc5558f3f867a21e279ec8c516353c46788814c82d3065c05a816902993cee79b88790692246c790892f1e731dac3e78a3a9e6f1c143858f209e6b12cc4cc89a116e61c442644f33929e24ea797cf2f1e6321ec5854f2f8bda3cb643d8b249e570744794c92112c13c9e2ce8f25867a3c8e38388789e4300ec2ad84c9001626a278fc33d10f20d6c6fb87090e16035c06783cf16e624ac78ec64f1e3712c42dd4f198e1a21e278bc91b135d3c565658f13959219e45634f1192aa2d52787c63f10f21ebc3114f0d8db630c43278b7c9e170f1c5234f099e123c2c587868d16013c2e33e868315fd3c265938b0d0cf22c6a783c34306e93c162b585750a113c0e20983cd08b13c062c1858116f93bfe68a89cc8bb303c42ec4efd894618e277dc1b502c53be6598877715813bde0d781e69deb0bf418082069de709543b14ef18f0e1d62777c043007e1792776c57509c134a63868d289dbb3b5476e4ee39dc63bae3e58b309dd32cfc59c8ee78ffa1ed2772c1b502c13b8e76c8b309dc31c1c3e587249dbf0f3468a4edd98de2b6276dc9cd1db31c1c3924ed78f8a1f2c5954ed5885223126c7cb311582363c59c46c381261b1a35fc6c3012a1afa769c091011a1b1a768c1b902113b3e3ba877916593b3658e85ff153d3b2e0788a9a9d9328742f98a269d8f26c43208a1c9d7f337c44e87d515993af65658ac70be62b4a72dc06f02c1311e02180410ec5295e382824314a721e43a68a4f8b9e0de2525c2191761291e19e8a4384320d5a51fc34308262e0a51dc217175928de19d8ebe945f1d9c6234a2b8ed22f4200fca0d003d289e4fc8a2e944727d45154a15942a289a50eca01144527f65088a1c93af28644eb49d393da274a4e8c9e513a1273e50489ce939b28144e649c593d227124dec9f1137926c64fe89b08133278404c49ad93be26b201ec02b007900ce4ec8032932f00844cb4a33805e396a4edc2f11d790136015804c808f02740234049813a0122023c035008d012601a80488133276c04c4017802e026200ac0150131004e0098098803f292c00f4a2f946e007a515ca33003d289e529801e944728fc00f4a1d949e007a4ebca57003d274e515801e93a3288c00f49cf948e007a4e6ca43003d2716513801e937b28bc00f49b19476007a4d6ca1d003d023e047801e811b023400f40438086007a020c041003d00f601e801e806700cc00f499793ae007a048c091003d00fe01f801e80bf265c02f400b932e002a4c1c997130502164e28084923f271448f49a7938a26c24c6c9c5134d24c64e6893092432734490491d939a247248dc9cf1235259e4e78966929f273c4a74947939e251a494c9cf125125d64e989bc92e7274c4d6496b93a625d24b2c9d312c925164e98944929727444c6493f93a225ca49ec9d112d524d64e8894a810b24fc0424931927a021202fc93500bd24be497805e924324c402f400b9242002a48fc91f0015247648e800a9237246c0054c69900a31a25c7c037171d2e2e01c8b8a9bc3005c6f04cb3808632ca489c0271225383e3828e0e995702a46554c1f8e1a307a731c3911cc539461c88e509adb1dac6b64d6591c23592651c8ef194532d647e8cb4974b010c5d240fb806e03ea18dc0a106350c660508318863b028418e41d1813e07420eac09f03a9074e04f81d2862f028418b421d804e087210fc027043d093601c824c898f00ec26344cb8076132a264c03b099112ce01484b2974f00a45d3458581461612023c023008d161e05185868093008c02440d9804a036272dc2c51cb53af60548ebc995f00c465744e1808613822ccc0ab0b31038601680e081c700b4071433581520cd2199c0a906650ce6054833883cb029c0f2404d807a01320f5c0a703d52ea61578ba883cf029c0f34b9d80862e72082c03f0209096e020825a84af010412b4109807e0422072c02d01c90cde0548336846f00bc11b41e9814e07a212cc04104b10976020825c897b00c425e4235805e08d2118c02f046108ce01782329c73029c71c4e61805a3982700c53d1c0132ee0188cba9d8b17dc078837b06ee08e443b8ec39a061d82489c7050e1e1c44005821f122627444b14ec18bee351a75fc875068a08743934ebd85860cda75dc1cf08b53ae60c886751d6f01c42074eb58ffe3772759c60d112d3ac60ee84889d5f15e42b5886e9d5b21a42b688709d57135c30085009d5318042f04ea784a2111a752c2fd07753a8e21788c29d43012c09e4e9f82ba0ef2747c3c518c924e60bf8482925b3a4c40a80851272274c4968e8f0fa61f4402f4e9d83520ef274dc1b507793a662ca86fe9d2f137c2bd4937926e))) (q (q (ReplayFast.packedGroup 6 0x2c927fbcd450a6a16fa7f4cb27156a220458e821914ea27fc51e833d0c2e291c1e8835b019e035421488c5118615947f48f33034a0dda7f4c5650b361a5c43c870b0e123fa27a8c7ff16410e7e787839f157e2d147a88aa71fee3fe45a050079f623324801c59f0b42245a7fec6070bc53fe67fc80d5067a0d6a7fdc93716aa24ec48d892b1f6212aa7fbc0d514262a24528833d0c2e3f147ba835b04163fea7d5c91b033a255c0a74f51957e185c7a88b411fee2bec7858faa9fef185c55f8f5116823fdc7fcc2191f553fde6fb8617157e3d445a0838f067a21f45978ff7085230ec585860b112e21e4382878b166d3fde30b8abf07a2284c5448a51067a167c2d0842906ea23144618e8b04761a1c7f44f51951229447a88afb08323f8661e89149ea3284c544844d14a2042c786842920093c367ba8fc5041630f47f0842d085622fc786439f9e1e0e7c7a84fe5878e3aea7d4c59b16193d465608f5110f62d0a7a8ca8d14aa285c7d78f529837182460d4f1f901e2cd2692c7ff16750e7e43d833d0c2e34942268f1f1ffa3d445e38fc51eea37dc1ad80cf01aa400c7fc8ff7200a10b4215839f1e1a1a1c45f89371f5224aa786c5f91fca07447865005867a17e41ad80d5019e3dd47e28bc7118623143448687200a3f7c49b8b55124a256c4bd892b12aa3ec40e8814f0dc20ecc2c181f7008e0c6c135500585c20b9c175826b0766053c4ab8929008d400e19e8bc70eee3ffc7d78035007209ba7ffc09d014209ca7a8c4291ffa0cf47a885ed118a230c34486871ffe2eba7a8cffd118630ec7a85001827e18d27ffca85149a033c06a8f329ea32c243fd833d1ea20d6a7e3c2e105d609b27a8cfc7150a29345078f5110e616cc39487650ed630d459a4ffd8c2e009c10c820b042a3f1c7e28ff91fee3fee7f08c3d085a10ac40a8fdf8bf23f7a7fbc881148130f62fc88c50d0e1a244618fc50416009c19e8ff7042a009c7d88c3c9ff3220453c4ff79fda3fa42cf8ff58b763fc624988789fd3247448d89591276053c7fa4fc791022cb278fc33d14ba297c4f389e9144a2af444085f9156e3f1c1ad8f1f01aa21cc2cd85b315222ac439487650ed21dcc55c8abb0c12135c778875f0bc2321c41186b5002a3ef27e3c5f911022adc51289e714ba0cf430b8fc704263f847f886770d121a1c45f8fe90c7a3ec431a8b55027e3fd617383b29fd3084c7e2833d1fda3fd41aa8fe89feb16f42e18f9b096224aa7f9c8bb0c6a0f1409f83ae9fe329744f38a250bf23f1c4408ab704263f847e2844d118a10b42158f0d1fca074406a88151fdf24dc5aa892b1f6212c42e14fe18bf23f1446088c30d121a1c2158fdf926e24ec5aa892b1f6212ac7f6891a9a4b21ec7ef8d2515f229a451889f31fc23ebe2fc833d04321ddc7d78f1e9fdb168406785bc8957167c25585ba9a4b0f1c6fb8fdf08320cf41e38d249fd70cf41ac80cf149a2a14799c3771d1a3ccc07d4fe9875e30541d64fe78c12178a7f2c95b12ba24dc7d88fe3985e1b627f0c88115e53f7e19e861714ba28945578419078e230c46286890d0e3f141ac83af075a033c60a4fdd819e16fa7edc05f133e12ca7ecc80515e93f5e62b8af69fab1ffc5954fd38ffe2bda7e8c19d06ed3f3e2b784a50a393f362cd85d49f970f1c7e4c1c708b53f1e10d8881156d3f1619e8fc387a23f0606b83589f7f06bc2424fbd802e004c0204fa99f761c4c7d44fbb8f6e14b43df4fb98fae160c41e4f578e0e205c7ab4fb784321cb260ac2e718293ed62b88e009e1f3c3c56b8acb1f262b22787cf0f164a3c9e5878f2711022c727d9c70f0e222d5a7d4c715122e3e8c5aa4f978ffe2d8a7cacb1f100a2c82787cf0f142e29545468ac1168a2c6c2ce887b168617e47a88f5391022cc278ac30710893c3e19e8f151f2a3ea4787867d0d121a1c4fd8a3914e22c647a985f916223e8c5aa893b126e256c4bd8f9710f23dd47d88cc90b7616f424980d7019e2dec48d852f03ea1b8448a81d09f63194c3278b7a9eeb0cf47ba4f97925217e45388a3913f60cf4439859f0b42246c105891506b637dc06b80d50b620f3c0e88b7b0dc215f42938583008e2c5418d879104d63ddc0fb87fb0f7d3c3e7ca88c11e1e3d4c58887fb18ae203c58a8f9716253d4e2fc833d04321ddc7a98faf86b63eb643985b30e513c3e460833d0b3a3c3a7d4cfa91f262c627d5c87d165d3ea676a867d1f4f21ec58b4fa5900a2d8a7d1c42b1f43205c4614f9f8416085468c4f9d87420d627cdc59f0b422dca7ccc7290b660d6a7cbc77d18693e565598f938cfa3b52664c5fb19913e4606a8a909f1f16ac48d4f8d8abe2df27c5c42d11893e263ff883c9f0f29f45228b7c9f0b203c5b14f838e263e062d488789eff090411e8b569efb0f1c1ac4f7b926e26627bcc1bf09093dde3f188669eeb0f3c7b9c21506ad3dc64d089989edf26ac4954f6d9182315c7b5c80f16653c567848f1511023da676a8b449ecf15f436c4f6598ae2c8265eccbd07593d8e2148f069ec3090c7834f5f862a11627aec94712ad3d6e21483769eb30c2c4224f578e4e2d543e68b7a9eab10b42158b7c9e93351c5544f4582962dba7a1c947125d3cee29c892a9e5f028c04f86de9e5b16746b44f159e5e3cec7968b491e2a3d0c5878aff0b363d4a7a1c59d1e86) (ReplayFast.packedGroup 6 0x16747914cb5996a198487a863503b605840618c2aa1fb029c0558700a1f708646d950f9807600dc2eb50f7924a011a48ccb3b167a282c524844d067a3dd44408b2b04321ddc1ad80d51f5a033c48c892712fa011c139826f05ba0c6a87ac6610d3e1bf2879c58521e3017c4dd50ef8c56188c0a581450c8a2dba815c33d07a240aa876c4b10fae3eda875c7c30e4943a632285baa1cf3e5c57b83c7148e220459550e581aa16fa871c60116b943863a488730ba5437e40688c2a1bb433c86c892b21b719543ed889ca1b3195c86bc3d7114143567d28acea1a71f74868c311108d433e1ea90cd8fba227a865cdc11e19432615f889ea18f0f5444f50c584e209bc15b831a821f043c13850139f5e404a7f0c1cf08b902d62fc834306ee3ccc2d080af016a3f842de50c38e2208f43a550c1862242fe3e4883ea17b230c81ec80f159d3aee20c8eba9f5f0e7c81e8faea17706fc36e4faf873e2d1443d8faea17324a44974faf873e2b045468a55142e2c9c5a190b91f5e2cc285cc39f216f22045a250b58b0614dc41e50b38b3a16ea858c713123542be0e681790db542b607b891aa15712a468550a9815e03ea853c7051671424e16f82708d9b109c5aa439f873e1b348498ab5214e24048548af0a0e341c40e950a99e1640d2853d0931f2e2c82852c5851085428e3ed883c9b77166c6dd5093a05a424a850c3d3213f0cf465f509d8b4a174a84dc3110fba20fa84cc3d318c9425e0518f00a1271b341cf887b14a22a248498afb08320f1c840867d0d0e3f1460a8b62a12b166c2e9509392023e5c59e50918f1630d2847c419210542364d184c6a117400c43c508989321322843c4191b7d42163038b5ca1070f1c7af50818832231283bc5690b312fd60378bf4a04741dc31846cd8d9a420451e89ff14ea408c55a5081a05a1b3283fc59d1e3141ee2cd8f188c87190c83d507d8e0e2cb2794c6db0db2065c0e885831e5141ee0a2862498f708e463d5079901e2cda83bc1b50c7141d60e8907192622582836c6df0a621b6a802c5510a3902e605c80b510f21ec41d94f65867a4012793c7ff1629379e07385e28d9b0e7c3668b251bce231420c8af111f63d926f3c39f1bce3c9a786c7811869379e53a8a3d0c2e3f1421488c3182e30541e38af111f63d4261ec70b0e1214e45b74c15867a0d641d783ad019e068460a46cd873e1b3476a867d0d121a1c4fd8a3914e22acc58c8b170bf230f47ba8fc51e1a10ac20c906712622bbc7d8896111f6074458a8f010dc11b361cf8de70d9a3b52802c3d11d0d1b3631e833d0cee1b3431a813f144a279c52e86870d1210a44618fe187660ebc15982e71f622d52366c6cd1fc13fae29c8b7a8d9b1b3436880d51fd6027408c4feb8d0e1a2430b8c3d1682283c526906d11863f9457c88fb167620345aa8f751f613f863418617067a3f8452c8a6d08520ddc78380e70486306c53e4fe18d061a1c3448fe11682283c526842916c63fac1e383cf15f23ec447d8b55101a2cea6f3c39f1daa0cf434486870d06379c52e89e7144a2af42fc842916c63fb47998f071d1a03546648b5506b607bc8014de79bce185c2fd906f187a2d04214907116c530f63438689200a10ac61e4de79bce028c04f8a850bf21b826f3c6830d0e1a2433b86171fc22d045078a4d161210a45b18feb078e0f441e78af911f62cec402880d166a24dc780895b03a2379c3704fe1867a10a4786803700720df2786cbc91fc23c32839c20b06b5331e19e83d1198d41c67f28af911f6349261ec0d50d0e1a2419e900500fa30f41ad506f8146027c370500581aa17ec19e8f7517920d6c105900b006e00d408a4f0d9e1a4012836c8bf16c541ae5538a9711f62a8a834c3d5113e0ad41d64f59901a3d62833c42d08562d5282cc42906862e1281bc6db0db207442998f28873f40dc1cf905915ad41963f08a3a9eb70d0c7ad5063918a10ac21688a1113a1b647f183d50a662df2830c7d3113d417e1e68ebaa0b310a482c88c4a0bb298c0098017002a274a82ccacb0ca222841eb83d5113a10a44618acb0d0e1a245308a2913d6205c82c505b8f962b3282ccb550fa22dea30dc3af0c36231282bc64719bd41563208cdea0a7067405a814ea0a3069c3408b54a09f1eb443c504d802a2712825c01513f941262c386dea08f02bc2d385d4a0832dec8208b54a08b0cbc4385043902a24da820c6871fc630bc32a8f2b0dbd308601280231842045281fc20b16dd40de1cf9037207b40b4593503b83321b6a81cc1d11c2d40de1cf902f885240ba81ac87d163940ce3d683aca063254c495502f867a0f4c44f83ad0f52230a816c65119bd40ae06b835ca0531e2c44b4c0d8d2a3032813c5630ba5409634a8c50a0470cf41e98cdf113e3dd46fb8fc506b214e410580cf204316c4497901f9236407638988789fc71a1c7f15009926e40245aa439f873e404e8098ad6a0372b444028acea033034c08c5013a0262b2a80bc5f9126e2d547d890030b7a16ec25884af1256033448b50158f0e30d2809caab085230ec56388c30ff60d0c1ba824304723fe45675011815e0dda807c8811599402e2fc893716aa3ec4805900da00616f2805c0d30196402649584ab122d3fe626b876292333fa443c8729069224627f4c70b0e12245a787c6831f990e7e787839f1fd2)) (q (ReplayFast.packedGroup 6 0x5744d88ec70c4944164ef89d900420f4c6fb887921ba082c882521383ae0cec0c9844d0022003c00686790d0226c490980e7037a057481689f0a427277c4ec80212276484c1bb52098022003c006920513fa0cec21e8193117a11344ef89d9004217dc078913b06ee482446b88f111ca23bc5008a15003e351c3409213926224dc4c990dd0865482633b8ec0a40b10f4008800f001a23ac46b86af0d721af40dc81af140227e490289d110f621fc50a89d31d8e357a902c02d00560e3c09951ff802247fa900c011001e00345a3843d2402235c477801f11ca2854478809523ff01ac28e87c523fe22728cbc093232d4806008800f001a1ae435e9208968f019c008800f00d600345a3809705fa10ec415851d24024814440859d0b36478c4d88a270c62450c33a5201968e209c17e843b1056004403580970a3a4804902d205002200340078f19139d48065028011001a003c00f920123c70044007800d0b3a166c8f15199878a227a5a3c099104a20a45a38011001e00344e787fb00d201ac8cc88810fed484621c920f87ea0eea8ccc031005e1cec3869198a41b21f450852058022003c0068343240a10e44de51998eca46643a5520b8872235a904c9b10b4627e2903c3431e312d1e04c8011001e0034412801f140a15cc2bc8b4724014816008800f001a0d0c19d89bd13da480e1f783baa4030044007800d11ae23c44728a151b2247fe008800f001a18f43188ec6968f0264035806910520044007800d139e15cc2bc89e100ce10e44f88b4706863c64008800f001a18ec2ce89b0a3fb0bdc19a4fcb882e3f2a8fdc42d1d1147e6008800f001a18f433091f7936216742de51f5901631328f9c02d0056078c3078134a3e317bc6a251ef88ba05cc22c51ed91c6234a8f5c52f0a6235328f4d1e708b605d40b88d44a3cf05ec0bb8d4499cb08e4034802b005e0b6411f824b066e27a46728a08a3cb202c34388c0a3c7289c35989b0a3c30c34746883ea3bf277c010859b01e2351c1bb913b2296175a8eec3250609476e35188d6a3b320ac04c51d787a6227a8ccc011001e00343c087992332273a8eac41313e1474e5bd91d196aa473e2178e8d1185473640f9014822306fc073802d005617ac08891cb826a27928e4c71b1139471e2d78878a38b1c7c2df51c38b720d6a6d7c7771b5d1c6e43c871b0b7547063b287691412405426b884d0a0946fe2c391bd83961b828ddc7cb140936be10c8daea35f00ac01791aea373165c28551b78eee086439351b58d5a2e4a8c0d17f230207a28d9c0e7037e04ca8d8c1bf08b546be1988290a35b3e6c4b1821ca3571d643af882304ad46a6033802d005604f409c810103d1469e384870b16e5469618a826ca33b467400f51a38e162dba8d0c78b1411467e502919da292273a8cdc5f11a8d41de018802b00d6141c83b850aa333090c4e25197812a20c28cac8eb1445464e21c88eb11ad46461768b7ca31f1f5400f518d9fda086c109918b81ae46262589187895e2dba8c2c6130269460e0d9844283d707ac0f286ed230306b446b517f835e07a28bec7e107be229a8bdc21b1b5d42b6121870f215a0de28bcc06f00da1fe28bbc79b0a1545d626184c516ad45ce2ce863f199145c62cd85f121c945be33b85d2a2db165c284516b894213828b4cafd08262baa8b3c3bd058e0f0a8b2cafd147e2b028b1c2e303ee0a7a8b0c3bd07820bec74a515f862a1de4422515d8eea3b628adc3772276107449b5159913e22741f083df0a6243ca8abc87506ad45560d781e4a2a729dc00a80131439454631a863b032214fc0394b6d84262db28a7c3e30fc2227a8a6c70b067e21e28a4c7050ece20148a48748a29700ec8a55149900a23042b0803b118645240d387670e0a1f54880883d126e248c4da89a90e4a1584246852f098e1a0c2c2514b96f644fa8a4c2e9187d451e43c837706ea1c3c07480ed171545161e98358a28723c461151418362041289fc561227b069c5aa513b86ee0ba41bc513981920d041ac51378f32012c2834b778e1a2dda89ac015002e00fa899c1e3027944c63488c50a25f1e1c433512d8d222302895c5970e0544a62cb8866a24f16743125125865e21b265ac69f1969448e26485d6a2431dcc55b511f83ea087a48cd02f1231447606a8114a2372dec61789b70b0944661668334a21b1f5441e510589322dca847c64b0c9a3d527a0c95320a5246648c8f411232404c886910510f6423a88acf331185441633b833d10f62cf4306887d165e08648828b0b0bc2445488bcd71154d445648181e3071e1c042758896a20b1a5c34a887d165e1dd45098a8914a244145aa906721bd444e8738b54a2231dd487d494192821a62887cd291665443648c910b98ae25d27cccf9910f1441e38a891a92eb21ec59e491992322aec4ba9087155d25d648c8abf202623f455d8abd067a1b2c1ce91070cee25d45588601196a2acc44090ff156d44264da858492eb28944f38a5d157e0cf434b86950d1a220455b859b0bde21e43f78b5512ea3fa40678fed0b7e12c438f902b0cb9441e62b8abaa20b3dd47e290ed16f5440e01a80391482086413751018146028442247ef8856437a3f6c7ed0fdd43f67ff821914f1439e7f48878820f43f405380ab020e1c0a48cc91921ce423e59e908f15f524667cb8918a1ff) (q (ReplayFast.packedGroup 6 0x2643fd898b89aa1d8a30dc0b500d200c4008800f001a00bc30d89c5131628144f88a15242e1d943bc87710e76283450487c1243a208c41082a7013210dc733889ea43b02d40de80670022003c035800d0eb21d6c78684d504ae0bcc28e8093086a0be471586c7078619d43188162a42f06f450c8011001e003430d89c5242e37a44e75217805e06f450c80b50022003c006861b138a262c502803113e2285490b87810e75366e1e28d9aa42f0cec90a89df13b200440078021001a1f0444e889f0c7a1964323865b07c624ac4d892171d1a410a90bc9df13b2004403588c3118210bc33b8937200b40143184b75985e16124f8c011001e00344e289f113170e74337898b130a08643bb833b089a0d6c1ab817707d20b048bd498b84321ddc19d89d900420d6c1ab898b16ea46da4c5c177089a277c4ec802105820fa44c589330a6e1ca45bac70b0e122dd290ac43106ee47e60d288c4a3bf1f7c7db91d38a6a2272337c66f19954706058814c8cdf086419d8357113636ba30dc1bd1432186c33791c0a33f0f8c8664e45886203b41bb466f8022003c00691d3003e47e48ef866f13a239143c78799233d3916018802b0022003c006802f0a16141c2be84bf242a289c26b89cf229220143b68a051c8a20f290ac59b242a17dc2eb466f871619ba90ac0e701e248528efc33b0022003c00685eb0c1e18044e889f9197e196432d83e323bd474e19d802b0022003c006802f06621e7c8d7828b071608e44e8837901e2289c8e991f98ca228028e9c0310056165c300850aa383186c0de8a19006200ac007802f23f20cc48e08a010f3e165c1458e2b0a0a0c043ab825ca38347e48e085ff13ca1e7c90e51c1a3f20cec4ef89d90042228444e8e931d163f8c1f187c1238228143ef91d2a3f30044007800d003e3644502889900d200c4035802f0f321fdc39d51c1806200bc3c9873a8c37097c19d80b5073a06f450c844d0022003c0068a1507ea186c4e891f9141a23ec2fe80d5242e470431e8661140232fc2de835b1d163f8c15e9221130a26d41f4805b244f05cc90fc5870dc1470606a85fd13be2764008800f0042003445d88810f82281438388790b36289c8e0917b0e4e345c1ac821320063e6c493921f12554706018802b2381485e008800f001a26c42ce88811e4628128fcc00d001e004450a83f506760e742268e5723f2485c5005225827e0ef290bc5ff0676277c01080d5197e0d6c15e9217244a194c32791f2a44b3a2c15e8fe3244224944c2922303960fa2911c049023148864ef89d900423e6c49b81ef03e210bc7358e8d05dd47e6006800f0022285422689df13b2008447e8881140a17f406a8cbf06b647e415e821311761f0490b88730b3e168480187251236249c258892f243f01240b98118a42f03542fe89df004235bc2df817b0a6a47ce1f4908b9242262272bc77313e32204502461b801e0e2c05a83f5067601a4016802b0c3604cc4f8846d064a36824f8c00f016a0fd4034802b005e0a1c11c83750822395a30dc38b016a0fd419d80690056003c01780e706ee0de4208823907760a1c17882a6816b06f44f8861b242e422c4f28a190022003c00689fd016a47cc500521d871646ba8f9c42906860ddc07391f2816b10a44ef89d9004230ec8fd88c3182e02d2845c011001e003450a8a19001e0034008888313a6220450280d508520d0c4ef89d900420d6c76a88c3182e0ddc1ba81ef034a3a340748b551fd2422a90bc00d001e004430d921390f62852899c38f0cdd186e30d89f09d9321fc508461b837a186c4f68a1908520d0c4ef89d9004241a44618ed5182e0ddc74681a5126e22145028d1507ae24ac3ef8c158cb2227230dca1907a610a41a189df13b2337c4618ed5182e186c7b28c148cdf00b40159132837b0044007800d0cde484c50a81bd082210e421d843d01321aec35b86ad13623b1c4fc85a3001a003c0088a1513e20d0c33b89df13b200847648a1110fe274c1e98cbc9d932804006800f002228544f883431d9240b44f68885242d06f6006800f0022484c50a81bd11aa23c44778a01206e007a90dc55f2433123c28a5215a3e62792909c66f0022003c00688831102274c502833b23c63c8a902d1750e2221e2337c1bd0cdd480623486fca0771a1481d4b4781f21752337c00f001a004433789d311ba234c21c88f111ca27c4500902d142919be016802f11ba234c232846b06d506f65a3843d240206f433789ed0022003c006920513fa10f450092151d92484c46b81b516ca27c41a18883110a28543289217a3922812909c9ed0022003c0069212a42b28044f6843d0022003c00686bd11ae484e47288ef142a007c904c885140a47fe3288d90a20b24844c483e6837b0044007800d168e10f404a81bd144e450c35e88d711ca23bc50a91ff003d06f65a39201037940de3288cda8cdf23c435788d6837b1714008800f001a48144fe833b087a064c2268067005a00ac035920913ca075c0de88d70cee1abc35c81b91d9204cc1c589c5206e28544408a050cde1c1c3bb82190e4e0d5c3e083c5117540de0068011001e28044ef80211d8e3884450889d058240da0dec1d70b8a0cec21e88bd005a00ac008800f001a23c447288ef119628047648a15003e484c2ea85d301ce03dc09981bd071604fc4e29105137a) (ReplayFast.packedGroup 6 0x237c20751a9806200b40158609026a177c2814453816a1c6403381e908a60f1470d923e9caf259c10f4453a36202d438c806703d228044e189e5067627d41a689d90022003c010800d247e104420d841d2456235c46e89fd11c21fec8ec801f139e395c1ab83591c8e18248d4839504be48c40678453107e211415f909688a717e44ef89d90042114c1898f011fbe244c36f92458ac21d2291fc33b06ee270c4f2802d0056039c3048134a36302d438c806703d2270c4f2834d00d2103c70d86091b4f270c4f2833b005a00ac6d3813493c31944660471980d2019c1a680b513c2103c91f8a19001a00440078719144e1aa470d91b0a3b320a48ec4e1b816a27d40348011001e00342088413137a386c1dd51b1867602d44fa800d001e00444f08a151386279438c8a271b4e0f74302802d005646c291fc0b513ea0034007801113c228541ee89c313ca1c645138605067600b4015841f06ee039c8d849e193c2286491f8677016a31bc4fa523f816a27d44f08a19083e0cec6d389c313ca0034008800f0e32289c30285e2a43b07ec4b7824c9da30c0c22449e1938627940068011001e1c6451386050d52238c46988d724520c0c76889e10246040490e870093c318144f0802d005604d42f381d917393b464e189e5001a00440078719144e181419d802d0056369c09c47198e3221ec7685229816a27d40338011001e0034208841311ae23544de86ad0d5e1a8c9144ed18e3248fc50c88e9069a02d403480670022003c0068a15081e3b44921c0b513ea019c008800f001a104420989bd11ae0ef477dc6a31df53b4605a89f507ba1c6491f8a1911d200344e189e50b8a1844016802b08b606fc09a8ed1198218f437e523f8022003c00689c313ca1c6430880b5069a01a4033923f142a103c4e189e5016a27d420f83dd233b00b4015919d236346c409a52418c8e330291fc87b0e3148f620d923b847e0dd291cc3dd08b11c664e189e50c1e1c6291bc0f906ed40fe10a903ea4630f6c7e051d5860e08e4015802f0eca099c14589e8a33b171419d80b513ea0044007800d01ce04240d88377036e104c1de89bc8e330044007800d0b8a270c4f2833b016a27d41a6806900ce00b40158719140a220450a840f07ba467409a80e7021206c41bb81b7077a47528cec9c313ca02d44fa806900ce0044007800d037e076422d84110826107c4de8a19077a0eec0b186a31c37386c46e4719869a02d44e189e50b8a46741ca8011001e00344fe8717110e48c438c51b98e12246a38cc5ef067602d44fa89df13b2008438c835706b60f641ed80cf187a12c4257892f12361c2c3938011001e00348dc87c3003d30f64ef89d9004235343968c3d0e5148c672b92308e331c649065231941a46e6018802b0f3e46e2906c33b23ef166c43c47198426086c05a89f50bde166c19d89df13b200c40158011001e0084006871f0e0a1c2438e87190b7e282406b80cf122e2dcc49591eb0f1e142c2838597097e007c2eb85d323c220f40d2856516a94676016802b001a04e409e81ab0211270e0068011001e02d44fa833b241a02d44fa8011001e00348ce89fd1386280483b80d50bfa47dc208841f08a2286408988e301e2308c51351f79102281419d80d5016a27d4008800f001a46744fe89c3140247dc1ad82130bfa41dc1ed83d913be2764010837701ce03c40748a27246226c42ce8645230e16fa91ac8c5182e2502919c917227d47de008800f001a46744fe80d50bfa47dc4e18a01001a003c00880b513ea0cec8ce89fd2342285433085fd01aa042c2de859b144e1a7c31a914124631804615522f91c6235290ec56d0131270e008800f001a46744fe834d016a042c1cb833b13ea00ac01785ff039e270c1ba845d04720c1c14389c504ca401606a8118938702d44fa841b13be276420e8011001e00348ce89fd200a35742ff81cf0dc2155c49889c3083e4874664859d0d394016006800f002202d44fa841f1432107420d833b13be2764010806b0c7a487465f863f0c9e194c51383d913622dec359900516a948b633c8ec0a45702d44fa80670022003c00684110826107c4de8a1911be235446b86b30d761af4914cefb184a026290ec0f10bea02d44fa9213839e0354089520d942a46861ee8cbea33b02d44fa800d001e004443d8a1522670f7483bc33b197d06f63ea88a6816b0044007800d016a28440de921293e31e2c8ce41bd837a281405a920c837b02d450881bd143227c44f2838f0022003c0068613226646bc00f9077229246828d7c9010f36225a4f8c00f001a004405a8a1110fe274c0de8a1913e228248d7861b138946be008800f001a0e343c691af003e1f5444e8651140237964818eb293e34524506861b13d20e343ce91ae8c37035410c8bae816b02d40de8a19005a0044007800d005e186c4f683ef06d622141bf8a05138a1ddc4f889cf0e0a37924f8c44d037a286405a839d0c360034007801113da220c50a802f005a0fbc1b58885140a0dfc4e29229141a48744f852298eee277c4ec8d910faa194432c865b113e48a410b82b921363f1c3938847101621d42c2921516cd48a64ef8021220948863ff8ba2a43b01a40078787054e208c17c875aa42f095c3b149f1837a2864007861b13da00bc01680b507de0dac1bf83bb082210d421b88c304ae))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc24f4c3d8022003c006806b13da21fc4fe8885140a04444418a15068a0d1c43a80b513ea277c4ec80211b221f543b98a110cb6196439283df230d2846006800f002201ac4f68883142a196432d80b513ea276c50c841f13be2764010889f1186305c462845b08b20b840cd82bb16f9276e006800f002201ac4f68883142a276c31e86510c8e28044d88c3d078a28446838a0d11da48a2683c00d001e004403589ed1106285461e83c5113e1f546724a1180d627b43518a1119cb22145024c3d801a003c008806b13da04444418a1513b618f43288a010c8e26c435186590cb60d141a38875016a27d44ef89d9004221fc44289fd140a386c50883df113624bc4b3891b095e1c94395877704392846006800f002201ac4f68883142a02d44fa889f08b61f540df8a0d11da1bf2504c9d113d303c41bd49db80d627b444e88852375270e0888345068e21dc03589ed016a27d44ef89d90022003c010800d114222741f083df10fe22144fe8a050bf21f7c497891b112b12bc2dd4111912a28040068011001e02d44fa8111082626f420f8a19082201ac4f68069110621fc4428a1513fa281432885f91386276c46e88271dfe0a9c73349db8022003c006806b13da21fc4fe8895140217e44418a150ca2221450280b513ea044420f8a1923c647224e1c00d001e004450a8a01082227d400f8911037a235c2288d06912b02d44fa8111083e28640068011001e01ac4f6889513fa270c47188ed142a007c4428a050faa1dcc68a8067801a004400780b513ea104c4de841f1432104403383c5089e0ef441f87fb1df623724e1c111016a27d420f92291431225605a89f5083e286447492288e3301ac43f89ec88a7191c450411180d627b4764837701ce01ac4f680b513ea019c016802b0022003c0068883110a28545028111140219442fc917d08a6289c2f1867722fe35748e5445380d602d44fa89df004203c407b91e91c2235142588f4301b1044603589ed110a2814006800f0022220c50a837701ce0dd405a89f513be27640168021005e044422d845d078a0f841ef91d506d6114c4d88c2b13f203c407b85ef13ca0e144e2823b04c2462461e44538022003c006859d0c8e21e48e487050bde17f45048a2718362792088c0e7005a00ac008800f001a06fc088813513a203c40868a27081630ac4d8440b8b3a191c2de406b88a627e438c8a0100d6286405a8c7513e901ae2298719138627941a680b5005a00ac008800f001a102c4de806b13b622542208ce4912b355405a834d0e320034008800f081626f403589db13862794016802b13d204d444a813293d33554049800d0022003c20589bd0362284244ac89513d2235a6aac0b5069a1c640068011001e102c4de806b13b6114c4e189e5005a00ac672c109230927a6034800f012606d46aa49db80d2019c0f481ad035246c48c0406b88a627e438c8a010022003c00689fd016a27d44e189e506760d34035825f072a276c91e80b513ea0cec22989f90e3228042f98099246233e40068011001e102c4de89df13b200845aa8fdf1f622dec002823b23d60dd41bc8e4b0db1276e2cd85f3005a00ac3408e172366358204cc3d91ee501ae229871913f22804008800f001a27f42f980b513ea102c4de833b13d2026420d8e6b06ea116411c824b19ca0f745048a1500d619dc6e8409993d202d44fa833b08a627e438c8a010022003c00689fd0be648c467c840b137a01a4015802f01320ddc1ba80f70472481491581ef04920d5c50483c507ba1e3c50a828b00d619dc6e889db066e1d8621f83ba80d71e3c2cd85d3097e01ac3b0844123b148ae2cd85f313be27640108fdf0d02174c8ba84c117032e04126520587b20d5c828c2b708b102662298719016a27d419d89f914020044007800d13fa17cc2cd8cf9081626f44ef89d90042104491f80f706e6392c2e984bf00d648144e7406b940200c40158011001e01ac006878f0a0a15f436c86510c7e28544d890510d721adc8ec809904a61d82828c8dd1ba220a42cc4e4b882217cc4ef89d900d20044007800d0cee19e42e89051136248ac6a68e4b141223748ec882b02ba3552725c9d90042392c3888493122d392e7258750a47f02d44fa833b08a627e438c8a010be648c42cd8cf913be276401083791f9a175c33c90510d02255449d8151134a46a49158d4d091a2e2c264522b93be00843688fb107b233f41ab51a9819e02f28cec3db1b4f073422d440b9b4e02d41a6806900ce0e7420589f5078e104c22989f9138646744f24da79386279430980b513ea0f1c6fb845313f2104c78381ef047233e419d92310e3228042f6859b13be27640158011001e0084006802f13fa116418382b71cd609847ef89e90d020a2c2e9878f098a273a229c9c313ca18242294a1180d2003c6aa4453816a270c4f2871908a60404033802b005a04d48bf85e288a702d44fa84531432107c38c8a0113860cec4ef89d90042369c5088e8b118a230c60b86d11d1a116c5aa83d91f61369e05a89f508a6286420f871900ce07a46d34a118b8a0cec4ef89d90bd63fb474588c3182e3cca229c0b50e32114c0068011001e1acc4d88a0113ea18fc8d48a1110f6330450a51a9816a1c64500800d0022003c22986b3136219dc03381e91386279431f85f90db215f48d451b1877a) (ReplayFast.packedGroup 6 0x4122945c089010e022c2cd85d31b3212a465d85bb0c7e4a263188a72a0771a0c50d809b13ba388444e8d33204a30ec3f087df103640ec5be52878e5221d41ad527fa4fe2a2c6fd80ab014e1bec942c677181d4a0e284916b0a1549fe93f8a6b0156029c6fa88f90df62a0c33b88052503107c463527f91fa24145459149150549f61988868a4f70fec1dd52798f861ed2527c877149d49de6f48aeaa4eb0fdc1fc8072a1bf0b7c86f5273913a22843ed83d7125549c61c38389009949be02685049f1f15340c880728b5316a47c7526d90421a9c2bd4e438cfa17e472085bb0962449c4628fe30db2067c1768e429e2318ac311819f02de3c42935c78924d3094c3ad526789a21d7a932c6bd24c710f446b526191ca497e415925d8876235292dc8fb24b30cc4438525791424956368845aa4a7230c60b802f05c22d52928cafb1c162ba2927c597120a1c0a926c029004e1cb2925c4d10085492661e83451235491e38e91569b2710a45b18d9306e9490e2f68f60a47f296c00a80170026274291ec33b1b9148ae19d83749ec3073432986da9acb2c147b08ada99873594661515186262df284ec48d213900360069150a26b003489a47ed801a1fb27dec00d1f79023e006808e9da70034769408d801a023201fc00d007d02460068090808300340204eef801a3bba021c00d0085311e0068c468fcb00343f24e19801a3862658c00d196130a60068c2897af00345eb4b7f801a2dfa039c00d00e5401e06a81cf1c36286408c90072453249c024518da31a3512904c78f0ebd478e0c18160a3b3151428251d58d1a23028e5c18b03cd44f62ab913ca3770ecc8d9c1f7049946c634b8423118d461e34186d8a30b0f744534b6d896212bc5b64fc78e0a3bec7648f731f8d46062eb85610ba93b265d68a3b1d913f1e7bf8b5504da0aec5bd4f7384823f1c3a54f3b81de17540cd8112936317544d881129dff06fc37f4efb842e3b261068b6e9c97166c2df82191c3612bc1ad835f10ea0d048f3872712360b044974e1b84260cfc1ad4e1781e2044a6aac60d235d343e3ce88969a0f15642c24cf591c22352672c7e107be227a66ac68d18ad28661ec821b06bd2846077868f1f992836187821704d9282608b826508b9280634988c493f3452400f49df8b46277a4fac57d060e21aa4f6c7c3108d279625f857d0a09277e34685d493b3163c4334719861a425a088c42316f902d647088d680d7168c33c85d480d319446a640678ca22282018c59b0bad00be0cc819b118900b62b9851c8057237442888d68043078c23f400f85d2003a008c1f903de0d5a007c2dd08b1003603589ed19ca0044007800d00d22834033806b13da02d44fa802b005e00b422c845b060e33d44fc80210f3e28641488239070a2822010c0b513ea019c008800f001a04442f5802d08b633d44fc8cd508b200c415d89df13b200844e283091422341c4f2860f1402071c38c893b125e1a0429985390db11c66008800f001a1c644fe81110bd602d44fa8067005a116c01884590576335467a89f9138a0c245088d070b361ddc03589d9004224a44a3804701b216fc39184af04de08ec48d4d078b36019c008800f001a1c644fe81110bd602d44fa89df13b2008407881c31d820dec2eb8561047624dc79d900899eb044405a89f50022003c00686090c0227440e78a0099ab019c008800f001a04441a3837701d203dc4f28609144d2846008800f001a04442f58067016a27d40e691e91422280261ec3470b4221e2018c02d00612866015802f19e9276e4b7897e80630044007800d00d627b444f89da805b277c05a89f5001a003c008806b13da0f144418a1507c200841ef80310fbe2dec4db892f128e226c38c89fd022217ac034802d140228144f2860913f2166c6a2871b068e0362502c1cf1aba115637085570b0d00c6006800f002201ac4f68883142a2274006800f002201ac4f683c5110628543288a01005b01ac4f6802d005e0034007801106d601a45068719022217ac05a803100561804307859713f227441cd859b01e21e7c68785d680d3019c008800f001a1c644fe81110bd601ac4f680b513ea277c01080691402286450a86010c1e27e44e8859b1d8203c41bb85d710ea15844428a050ee61f546c8889f22b21c9442385b908aa044a50cc06b110627b2508c601144d01a6008800f001a01ac4f6806913b7220c50a49c384720dea034c06b241227b2033c011001e003438c89fd00d627b405a89f513be2764010841b083a220c50a89c307c20f7c2278885140a01a400f87730faa019c4238f01140101a603589ed13860f140068011001e02d44fa8413137a107c50c84110776114408885eb1106285403489db1402194436d867711ba209c15349db93860f1405a89f5083e2864476924293870044007800d00d627b44418a15110a3bfa4d8c1bf19a904460888a01001a003c008806b13da220c50a86511385044605a89f513b6286420f800d001e004403589ed0222220c50a887f110a27f450288c50cee30f450689b1142222824d8c00d001e004403589ed110628541a2834710ee21d405a89f513be276401083e107be26c444d87df125e251c48d84af0b7617042fe80d89363277c4ec8031005600440078021001a227431e86470cb226c449785970a0618c448d84bf0a1a)) (q (ReplayFast.packedGroup 6 0x2a405380a51bbe082410c8a5f050e08e41ba83790822039c23f8e6502654b9e9708a87020e29dc3418d6118760dbc7a64ddf867602a405380a51b0a0d6c1e280c708fe377c09952e5a5c22a1c08385f914ed3e3696f92e1150e3374535871700c61d943bb8a5f07163e3469e52df820e29dc44192dea5c737d43e088bb11f63422970c10714ee21ec96fca8b25bb1f2c667516ba2ee45ac28452db85760b0422f52d98a7214cc37052d785720c627c6cf8d04694b56382874aa5a708dc10352d18c7e1b6a787c5ed1e1d39d63208cca99bb337463c4dcb8fb224aa6bec7050ed633ba66ec707101e29fc73a87fb1b9635f466e4dcb820e39d46fa8dcb14be107c22688bd0112021c0458a8725a22a0c487831508b20f1445d87c1110646dc82e52d19b96297c73a80ab01520224043808b110641748db87c10f0e21aa73aca8b0f9639d46e58a5f083e11349568a83118622f408380ab01521fec407886b10da29fc3c2890aa55b1ffc7124e758e2e018c03287f89b971c5c05580a900c6019473a8a8318f21fec6e58a870f3a21bc43588f30ff13e3605480a5052208041474dcb9cea2a0c63c87fb11123e346e552a58cfa31ba7c6c44d117a041c05580a90f1221bc43588a9121539d620f88c31f1a39d45374f8d820e31d453b4e758ff6201473a8a7e9b7320344224d9982ea116a6bfc3dd14130cec1ac47538c9a192c5bd4107820e282405580a70112021c045859b0b3a29bc3a98a730c0a1a7c37d41079412183c0834d13918a068c2ea4107a54a4b446bf8a6b1a262a3c5048db9151602ac05380a50112021c0458107120624145438a831b321d4c37d92ad0cee29cc32385bd018e3e3409e52a5a5a235fc5358db91516344c5478a090156029c0448087011617ac0838903120a2a1c5418d99254a29bc37d92ad0cee29cc323859d25a63e3650d809b0112021c4ee808b0702417419d92151142467c31188c120760f947c652d38156029c052813d0276031c2ef8d670b814b466dc8a8b0cb222746dc87d1151535fe504860f1afd4b3e1f092b58cb622826bfcd13151e35fc54380ab014e36643a992b49aff029c50486111a262a3c6bf80ab256b1bec94ec67718dd344e5048db9151602ac0538d130c7a4a748a8c60f0df5363618691509aeb1f74189883e9a274ad44768a831b72336c5454a099b722a2c5048d8d0cee02ac05386ff0c7a35d42cd8a5b0be216ec07885d7091a16f4069809b13ba228444e85370582017c689899f068a4b2e8e484b29b1b35d42cd919b14b5298e2088dc0941335d452d8a09150e23a44818a8f14d6333443f8a62999b0cec95b4a099b722a2c66686590c8e196c6ba859b14b617c43658a1b013627740788d470bae46046c6889b25960f7c02f892b125e271c8ad88752492130c504807f08361a6c5e5837a9413026c50d89dd1256456c1a2893312e22dec8a58b5506f6070c504824ca59703c48c086cb1436026c535890511e22a0c54792c125960ae4966893b124624c449489bb12c216140ea8847022e1de402452cd901a3a8a965ca1b0136277402f8b7b13762d542c2880d21be210a6c6c0f12302351c6dc8a8b0d96227c9658d8d14d54b2e04d89dd25960aec02f8b7b138e4b3434d81c3083a116a966ca1b0136107c929845a9b1b36e454589051b194b2e50d809b08b2106c20f841d2593248c4e3869aa19b0f7c86652c787be4182962c0d506bd4b0e15c8846a58303bc34b85d496eb017c5bd89bb16aa2dd486f8844a04f15948134ccd9aea166c52d85f11b72333454552978842206c4615191910a29ea6bac0ab014e29bc3a99191150e180c94b86fb11d223fc33b8a8f1aea2a0a95fc7d52535464652d85fd0ea629bc6dc8a8b143602ac053809b0112021c4ee808b0c021bec33b86a90d3e2a3c53986470b3a16f406985bb08a6227489386231182231429482c1033e157c8c852bd879a227a95dc3df08b14abe2ab8565107936e60538db901564ad447188f9255e19dc37186faa57347146b852b7883e2e1295ac6e3020d4ace4ad81d2a55b02ac05392ad0df536e63308db8a5631de46a952af951e315c54152ad8d3e36645374c19997e035460c52ab8496402a954c2bb08b1361e25f8d86a54f057c1e052a58bde1d4a951c7cb0e4d4a8631187a7118143c68788586a53f26dc2c3529d8112021c04586510c8e29dc3518a72a51319dc33c9288a537191c44e529982be18e294bc603020d4a567298256a51717bc0184d998bde3662839c33f20e540ee217880d118d37f63e0886a9b33366481d929514fe1e1c5418dfd2516315a94ad03b252702ac05280652523142428584a109794a2e05580a70cee1a0c37d8a76a4ff04ec09e80bf021140ee6cc8a7f015602943c085090a1612fc254859b0156029c2e986770d0629dc37d863d0b75366605580a51b3217bc81d859b0ba612fc284879118e62a0a81dc5ef14f64a2c93f863d1bea29dc81d8a8a9b3317146cc873d015602940458765250536663418a77010e0224045868d14e6029c33b80ab0df6166c2f78661151618f434a86971436026c4ee85bb095236642de889d114205dc29b82c116f62d5440d874f05d2230a945ca7b24fe29dc3418a7b24fe29dc2f985c5117a022c043928aa4ff49fc083528b8d8e4a2a947c05f16f626ec5aa928d805e) (ReplayFast.packedGroup 6 0x2a1a6c3c81f1e1934263e28bb699ff19f432086d899a3437c6dc4cc380360582655c6090a152ede0838cd0951f03647ae814c94ff2dec89e4a678d0e3142375c41f2455185615e82b904d90e563c0875a80c336cc43d8db300c23762031c203046101863758a8f00c236cc4708a8300c6297c5db90fa80c736cc6ec806304720e5430a8a5b014e029419d837901ce1b8c09d406394fe299c1ca871701520294044808701160a1c1048cc319561044031905d1466399c6c240639b6602240318221054e49ea661cddb1b6532ae05280a9072a0a1c1048db30c2a296c053837701ce04cc063835b1bb129fe3758a8f00c236cc4728a6b072a02a40528dab06860dd411c8287041224546ec43959b660e546ec43eba1160faa1cacbb70dd62a3c0308db311ca23845418717015602941a683950dc64a4c3c78a7f0e0a32ac39284a90ffa2ef65de850299571bac54780611b6623846844bb7950e1bac547871719fd018654386eb151e01843b28773198632aa030c0611b6501960738bce80c32a1c441806114be022c044808720ba2edc87d8a8280c3220c30a8a5b00c20e2c0458089010e41745db8a83067629ac6fa923100ca22ec1e283590f86361a032c71700c601943fa4d87820e29dc2fc8a1b013627740678d871cca12c42578b6d1b0a1c9c1ec91a29b0f033c0838a771436026c4ee864f0b721cb4392821b04261c245b740619106361c063808b0112021c82e80a9014a018419d835b04120a44143878f04ba373600c80e29b0f022c0448087020e29dc6fa861514b6029c0528e59027a039c2f5860914de3f34035867714e60424061863499bb104c6974bb78dd62a3c5db810714ee17e439e87070e2e37d405580a9014a0224043808b00ca220c371905d1b9a12fc66e84cf0e9212f43fd850b10da1e7c3e08d869b9b02ac05285090a061e7c2548d8314bd32ae6558a829a7b116c22f82df0631331621c88d48c2b36cc6fa8d3d150636cc30a8a7f0e0a21ec54387690156029466287250dc612a4285879f14be35b46ec4cc58dd62a3c4708089010e022c3e08cc511761e7c44183c514be417410c92c49b6736cc5454cab8e2e32aa6d9c10725ba29da6c3cd6d14bd34f630a8a7f0ece1c1405580a51a7a1f0c39284a91d0134f630a8a7f19f71d9c3828d8699bb29bc2cd84bf020e29dc0448087011629bc27085d3094a4a2230ac10714ee17ec6d986150f0e33ec26b8cdd14de21dc0788d3c99f72a1c6e68f0099bb337426b8cfb14dd3c0605580a51d031b8c2814e659d0216ea6e6d0ab150518566d98a870dd62a3c08587170156029430a881f15061b8c6e68d0a9c53007425e4ddf88220dea30ac107015602940328759186a134430a84bd0a1536ce38b80ab014a01943c586e3252135ce19d83789acf23942214d2d81da045a681c70b03de1c9a66eccdd0dd62a3c11c8c97150603c453784d71ae61d7c3b18a870eca1e3c3fd8a5f0f8634b46634cdd8dd62a3c11c8c971506041c53b80ab014a337443b8d03150e17fc69e86e31ace342a69ec4bf09ae175c5374d03820e29dc6b9878b14de1d7c2fa8d0299bb1bac5478239192e2a0c39e810714ee44ec2fd8d3d150e33743b98db314de135c3af87630f1e1fec52f82611c7d36ce0f7810714ee17ec50d809b13ba166c6b091810d0a24ec805896f042e093269ecd730f1629bc3af859b1a0533763758a8f192e2a0c663c7731b65325e40f8c968dd70224043808b25be41746638f8d14b60cec6b88cc71f1a296c9708a870ed229fc3bb8a5f0eca02ac05480a5041234f414582390dd603c453784d70dc61422663c08b0112021c96f905d1bbe296c6638a5f0432337443b8d7099bb022c044808725be41746638a5f25c22a1c66e8a8b1c5221d43e591b69c53277404d808b0112021c96f905d020e29dc6ef8a5b19ba2a2c8a78e93198e297c8ef892f229a086450d835b10f203248dc4cdd8116022404392df20ba331c52f82191bbe296c6b88cdd14d64b84543808b0112021c96f905d020e22f46638faf14ce0fd452f887525c646da663ce291f0a041c53b8e291cca377c52d808b0112021c96f905d198e47ec19e825f1436026c2148ed516c60ddc783867d1d1a2d5449d895512de414c8dd4e65820e29dc3438ed49c534b845438ddf14b6041c53b85ff14ce38a43438c51118229fc3fd856310162a0c3c485d9186a29ba714c08b0112021c96f905d020e29dc6ef8a5b1c522a2c8a78e930136277478087df16f639928e8c81b11860ba496a4e659436026c7324f01820e29dc7498a1b0136277444e865516f6399619d8e4523a138a612f808b0112021c96f905d1bbe296c66e8a6b0152029c1fa8e65090a23ec54180d50116022404392df20ba0cec9708a871bbe296c722810714ee17fc66e8a6b1436026c4ee835b06b2086c97191f51c5220fc4238e8d1e0224ec0b98929244538a650d809b1cd638a28fac581101620f2732c08b0112021c96f905d06764b845438e45020e29dc50d80a9014a026c4ee841106ea08e46b882090436084c145879f0f1e2a0c53f91f52555377e66e8a6b0116022404392df20ba4b94973833b0216041c53b8a1b013627747458ddf0716297c10c835b01ae033c7d688791fd225344ae80fb03a244ec6188b549bbf022c044808725be417466e8a6b0676))) (q (q (ReplayFast.packedGroup 6 0x4bec567914915a21e6c97a887f25f62b3c43d8ad510fa2b348a48ad111fe165c6cb930110ce1f04981930520b94c0e3509302a60b21fc43d8ad50f821a94981d29b15914c0643f887b15aa21f4566914915a20c9c55592ff901e35f297dd2f510fe4bec47f87850eb61d642ba92ff0d4a417417987f2a5ff21fc43d8ad510fa2b3456492fd8c8e332a97dc87f1af22b4297cc255040d4bd633b887f10f62b546a58ad70d464bd456492f795a2191c66d52f58af21abc413905ca5e701843cd85970c1a46bc37c838f071a0134978d1770a12128465752ef8f36183428052ed911a1402975c34315854ba62f686790db14b9e43f887b15aa194443e8acd0eb6135426b82ff01122b1c220859b0bda2b0c972c34323914b8e5728ae1155a3d7457152ab95c208645564cfb8c7618c40c281608a4721f443d887f0bc2178c7d7888b0a46477c9358cfb0ade129428592ab11ba06dc045913505f60bd497180ff00963bbc103823700e21472971c0610bc2178c7d7888f111621f443d887f020a013450d8019051218d411a853f25c301b433a52ab90f617842f18faf0a4633ec252856f11d621fc46692ab012620c296fcae50faa2b82955d13505fa147403780710a7e103c31a83bb2527030c0b04faf80c2235c7d788d28a4732f42f0887d0a463b5c94945238bc215bc2528522a0bf104c82f513580c2004c89a5293997a33ec944d13d113936263828d88a3772b443fe8acea27b19443238b0e9a8703fc071813c89cf139c276854e99f701842f1888b11d621f443d887f23be49ac31d86310362030c0c28eb902c2142c26984cf251244d265ec87b227a32f44738b371a862c94445888d167a33ec58c926b10fa477c59791bb0a014a4629f851ca37712fc8dd8b36a51300f421f9279854a0eea935d1f50c7618c40c292498a8a19d28fac5670a7616628efccbb0c7618c40c285490ce933ee43e887b165e18fc67d85e1161619e42f68e1109523d9c28051bb8ece362a6a1c87b10fe2b546a186b323222c628d1c4bf1b1546462ce8f9f86763c626a1c87b161621ec43e8b2f10fe464456a4cbd90f644f45928b3710fa2cbc3828a8914a221fc56a8d43197a235446b8579104e3e7c8778b0b0d7206d42f68b190c7e468c8dd8d451c223fb406b8b6d06ad46ee43d887f06762b528d1c59b078a0ef479f8ae8997b21ec43e8b2f10fe2b5465e913f23762bec21d90ef104a468c46951bba27e0cec38283c715d210fc877882511a61aec7fed1f7161532f643f887b15aa21f45978b25197a234c181882521de06dc8c88ffd161546e638291f6997b1c140dd8cbd21de468e35d8b0b2323166c91e4cbd8cee0cec2088a8914a2284c7048ae923ee2c2c3598b190c7e167465e515d898a450289fc43d08822bec1e38ae89f3f21ec46b8f9f0d7a43ba6a1c87d10f62cbc59b8b3d227a2c9443f8ad50f86350c46b8677227e2c2c6ac8aa71cc635b455f513f91ae1acc58c859d0c7e44fc6648aa69a8721f443d8b2f167a2cdc3fe913d164a2a245288a1310fe2b548ae8b0b0c0e45d48bd88d30cee1acc0dd8b1921de18fc2ce843f1a862ba28bdc303106145d635d9074a2bb10446f8913f154d45062618daca27f44447318abea27b21ec7de8b0b0b3643ee59b887d165e1c1443f8d6915a943be0308015002e004c50a50ed89c242ae28385090a8612f27dec8e91f7a308a845cfe5154d41d626985e0a0cb0bd41474fbd80c2180c35485e311a617847d7c1b717393e7e35d88d711ba22342bb85e09f1b012c1484f8780960a3a7bfc301011301840444a578ed6295a6c9c3431b253cd64398f349ebb1f546b6491984be24626fac7c322b920be45e8df4873f0d341cf482d8f9e45ea338c82d012e20ba336c66d00de19c279bc59d21dd3ca67978f289e4321d49244c198bfa306248cc8bd12313bee0138efa96db009c5b64f018ee233ba740c03b22e939e619e91449beb0d3448c4ddb804e3e7a1cfc8bd073d365601c8f7e9a6f027c83a4c33940e3e1a5dbc70724f12a2e3ba90ec94771dac51d4a87892a3c8253dc49d1e6d29de3868d3694df1dac8324a6b904649aa52fc0a32279296e01d913e9437030c8a049dd80c200540098017139d1b8e2ba878b0eb1041e03080150026005c51140ab9936026a054c06110522e94045875e813701840098017002a311a045c0611865022600a8fbc810f2d147878b0a80c3022c0438089020e29dc0308a7b1bb6417404d888113c22a2a04dc06114f6026c54340a58ca2332204dca6b00c229ec04d8a5f014a2772053c6771da902960838a770bf2018453d8799011602240438ddb20ba02a405380a5176e19443e0833b0156296c1c58291051e082411c835b018e39e472c40ab811602240438ddb20ba018453d80d51ae2170c10484a90e75026e0838a77143637d454585f9020e29dc5db87c10ca2022c04480871bb641740308a7b0156029c05286e30e7612a404d8e110b76031c06a8a6f10ee296c3048509026a135c0738d948dc7018453d80ab014a1ce4371850a9beb01844408a7a9a131de4541c70d19dd286e0308a7b0f222a0c68489dd91022a2a04dc08b0112021c6ed905d020e29dc50d809b13ba16fc2e188770c9e194c7cf835a9bb701848c84dd98ee237a26dcc59d240d36ce3288e109b57203c4634a8790fa) (ReplayFast.packedGroup 6 0x393c383900f15a9187e06685270d6e2b2435d8ac70b46339c56986ad1d7a2b2c04b81bb0cee2b14221839d0baa3b0407b80f91ec218fc2de8a8f224d187602582868a4f03340dd905d087e2b0c1a1861d0a4e2b5230ec0cd0376417421f8ac306864c6c5628411079a4af41d687ad261221e2293c881159a4c2479140cd99ce2b4c2938881159a187456787690c3e4c6c562893d11a6238c4708acb15a203348dd87c30b0220f249ecce715a61874567852711022b343b4861f0e0a104453089eb14521fec181874920ba12fc0db8441127a17a45618ac70686166c5e291408c3f18742938881159a339c56985511726187c56280cd95a22b3c53089eb145246ec066493d8bd617bc2f08ac6828324f44b140cd8f861c143b48f011a1612c42578bad107e391c3a482b7061a08744b18969134224dc7cd8b731266131c07c8141068e033405e461f8a4e2e4c568855111022b3430e8acf0e0a339c569876913d628a4472843911a62b0c3fd87c3068630f443c8d171a162edc3db859d0922486414e8f168c3b149c30e8ac511ca10f421d88d31052417230ec52711022b346738ad31ba22b443b9873d082227ac514861d0c3e1fec181905d08821c1c3e18d0b1586389441f84af1e0e0c3461e8d031701187e2938881159a3744568861d0e0e339c56988d311c62b2c2fc88ab0ee610445308a29198e345c68584af0c3e022c3ad87630f1e135c5558ac7187a47a477d461f8366110431a8ac315920d0c5d5461d8a4e374456884111052234c4718acb19ce2b4c4408acd0ee6154453089eb1452331c3e184d50eb21d8c3c7823915560c545068e25041a117440181c7202d149e30f85270c394cae12182490439262e66d8ad08c3b2b4456a8cdb159e2b4431e8647159218c428691bb0f8a1c343da45278a4e104430e843d087210ec82e8ac31e0e08e44c5461d8a4e234c673861f15a22b544888ac50d96319c5618441087e187482e532981f2175a98ac3df06261162981c3e11b32229a7a0c92b125e24dc4b38a3723c11876994855114c227ac26a87590f021e3c5668aab0faa45646ea45278c3e2b4456a87fb0606149c21e843920ba2b0c414857306862b3c38687c51e32336c3da861d0c7a4c0a502c1e30e01149e6738ad30c3e2b5456283030ff62b4453089eb18ce2b0c220905d10522b3c5a987c519b61c343a58d75113e20f43db87b502f6149c8b1893f1255187e56a841114c227ac5028303103e2094567905d087a11045628ac3079a0d0c78c8bff257a41a41d783770a7205bc495861f1e81281656a841111a623b44778acb158a28142209314940b2b5446988ed11de4cac502905ca6572b145658411087e4c565618343079a2ffc1d7863d0c8204fc98a53298eca326a502c55111a623bc56288ed159620dc56a88bd0822339c5698a6113d628a42fc865117fe4b3c450889d05821f44495892f16f6254c4d589cb136e4ca4502887310ee167c7cd83750a2a09140fb8249103a1efa502c9470bf216f49958007140a0362995cf2106ea0ddc43c80af03f62dca994c59d0816470428993278f563c8443c51c18c52188c0d091c0a64b209446953218096140a98fc32310d94c6e21e843b20b91ba646b86e909093fce0308ff326322b3c98d8677263e22ec61481e1101e120c20888c8a63f018470c86e9263b0cbc244531b9fe64c6c0308c291166078437f885d09114c6e0308ff31176198470c8ac9065e122498f84810dea1bdc208931b0ff62e742f08ac726271a344644ff380c24c6456783f5116e22d45eb8ac30b2a4c7423b886d264222045668705068610a443c8ff326254c863fd867726414c7603083f515862f5c2ca88b5116e4c6437f8677263a21b43fd93218852232298ec06117ae165445b86ff07ea2b0c4408acd159e1c14194931d26494c660308881159a4c64411882120ba1c1c0ed9321065e213c42b8e1911761bfc1fa931d15864c9656393238b363442990d3191046208482e81db0f0e165c43888b5116612140dd86fea63f01840ed8489090e22dc5eb81bb1d314c663c39318a63b1a9c355905ca637018445991251c314c660308ce715a64c5c61488b303c24054563859b0bde165c3ac84bf22de1bfa98bc06110d2219c19785951c322f5c45d516ba2d60184142804ca62b18d456453138b3a2b221bec42906860df2988c0fd01194c2e8a48ad0817702ec0a653098b36167456386b315914c16128828c8207040c0ad80c499cf21fc43d8ad510fa2b343e58ce725cf333c5654d978c061782673c87f19ce2b4447f8d9710f62b5443e8acd0b2e18346fd86f899cf365c43f887b15aa339c3fd887d260a2b32673c87d10fe2b3443d8ad519ce2b3c8a48ad71b2e4c244694d9790fe21ec56a887d159a365c9834ce790fe339c9858ad699cf4b9c43f878b0eb212fc8488ac71b2e2b2c2f68ce6a6174b9c98588d5261f1e2c986c1bb0eb61d642ba808aa61721f443f8acd10f62b54984c8e9260f4b7456552e790fe4c1c56b88d311ba23a44458acb25ce1d62983c87f10f62b5443e8acd0ffe4c165cf850d199621fc43d8ad50c7a191c981c63115914bd656887ff15ad477610091dd046d365e43f887b15aa4bd46cb8ad711d21ab435786a311aa4174564843f08764c063238ac325f72ffc5624d9790fe21ec56a887d159a)) (q (ReplayFast.packedGroup 6 0x3d163c1875a828b05147a2538989ae4e229e5c2ff04ad4f2665d8504a78b1af49e253c78f0e1d729e2c6bb01114f0e9b38b02a7831f0c58153bf8f8a2c2a9dec953029933d64138cf4a777260469e53b98f1e4d429dbc78f05114ed61928286a6a320a49a853b389ba010a9d8cf7f0ebd4ebe4d2892ea75b0f1c57553ab85ea21b29d4c013002e275a9d3c57903760c0c00a53a5a0a20c3c1395019839240629d1c3d716f14e8696e8b26a73f20844119134a73b21bc43382cf06654e6e4b3892ea733207c47788d8a72f137426f801300854e5630085e6a727005c0098015144d4e4648888d6a71f2ffc1d790018c7a40029c6c28f051a0b2c19b538b85960cd29c4c78f0eb94e1e414882b22694e1626985e6a7070dac099818903d14e06193886a828307bc17182b102814dfe1798334a087205c821537d887a23526bdc5f30d0619444508d7b18754dee3238628a473218442c82d68807100c2008072828309340a0821e8e8b107c3a288c29fd70f7491c845b16be330415d925302ea3faa9bcc8e31845455638191550df10aa616382a8a6ef1de441e537599d6425a847c3a30f6d1d4e3f78753211e4dce405912ca11f10b4867908f126e49ca3a9c7ef219e231460b8693126e2d543a99272a6e31eac311536f88c6234437f536d905623529b5c70d1e7d4da61f983f100e54d9e3c080aa87ff0ffc1fe8072a6cb03cc8ad52a985824aa2828c2bd20a134361a2823b1a194d8e15183baa6c34d8455b877116514d863b4877715713e3e5978777157d01860308f8ea4e30184938526f80c249ba006c06100191fb603087ec802b018400a401380c2004a00bc061002d1f9603087e49c33018470c4cb180c232c2614c061185132ce0308cb297af01845eb4b7f80c22dfa5d2c06117490136030804c973b01845ce407380c201ca9afc2c122094d769ad8b2f10f62cb29adc88110fa2d029accce715a6221459653578b3e16845c553558ed2086c5d682c106ad4d4e3c3882126a313543ae534f80c202240098017002a010c3ae534d903e325c3ac84d501154d2e38287690e49050e497814312754a8e38392a2a6930b4411a534791da308a825c061002e412a701c0610d6e1ae47014df9922e37e45bd5345967e107c57b534384862c7a9a0c0610d52308c4698441173a178293ac06124e94cfe16a82d306d54cf678786830b3617cc3288d33113a16ec2de86db1c4223144508537021a0bb41609040a6771a0c2cd85f30ca234cc74986db1ade3f8c462802f05da34da857c6d9215e43c299cc0610f161414280861300994cde2f085e90c120412826c061002e413299ac573266718ec5e786312663061462d532f817e0412996c43f07760bf446e4e9b83763a6a98cc30104ad4a4e00d8019097a01c411a526d9e4224ba8a0c6b7187e2d1285ec061002a004c00b89bca01f104c6d64d0f871a24046874ff9803a0a9a7c4c78d0eb52f0e3c78bc29c8720ac46e4c9b9c8218fc2ce88051c85316e0d892929387298c64d85710ade316c56385e901ce15cc0668ad708222f0456789c30ec5316e5318c9b0ade15cc62d8881159a15446738ad3019a2b5c2088a6113d628a42f78bc11186205c4628c3b159e1ffc34b8acb0ec61d645688b5511f24c6411c87650f122b1468b8aab23d228345bd4c9b98b6298c0668ad70822326c5648f890aea18c43308bc115962b3c61d84df158d3e260668ad708222f0446187ff159e1fec7788ad09937298c0668ad70822302446188c5158e19f45658bc10ffe2b3c56884df0b1e49b262dcce7019a2b5c20888c314c62f043ff8acf15a2316c5648c09158e321c3be888698b7033456b841115aa230c3ff8ad117822b3c46286770ff6298c62d8acd199618f4318856f1de1316e0668ad70822230c3ff8ad117822b3c3fd8a630efa326a5c0c7c515a10fb60dd83ec951f1df43ad4a63951e2e045638a6318b62b2c0668ad7082230245648ce715a642f47fc81b3011645045668887201e22a45f787c10df215f42cb8ad10ee63e22807c0cd15ae10448075141819a2b5c2088bc1072a2b3a7fccff90c6942f60308ce715a617bc0668ad7082230245648a6113d628a431e86630cc2197c6a6807315aa0ab4461889d182e231445085370d2e479c4958817126d3fe60668ad708222fba547ca8f14c703345318ad6951f033456b841117022b1c6048ac919ce3fe456a8887118a19dc85e87c1151e1cbc44e8acf0eb618f41f6808aa17b339c0668ad708223fe446286771186221c5c08ac718b62b2c6048ac917821ffc5678ad10f02165c3ad886701161bcc1f64ff997022b1c62d8acb019a2b5c2088ff9201f2f044618acf0ffe2b443c3859711f2219a7fcc061019a2b5c2088b81158e30245648c5b1596198445488c3118a1ffc33b8ad10c6a165c6148ebd82fe1bfa630c1570781316e0668c5b15ad2e065c0905d037606dc2f484d7151e2b3a5c0c0cd15ae104418182ff1ff242f2547c0cd18c22b5a49ec769159d1eb62f78ac68c3f1a9c83a45278f3e3e1a1f6c1b30c69033606685270d6e2b2435d8ac70b46339c3568ebd159619dc20889eb1452175430f844d08722b0c49e80f70686190c43c8f830e2a1eac3d6891d0c460eb44c4865105820fb249ec0cd0a4e1aec56386b71592168c3568acb0c3e10e4561834310f2) (q (ReplayFast.packedGroup 6 0x1f1459f4d6b867a35aa5e4cbc913dd52865e08af4a913025c22154839c02128c0485473a5562b0a8a2cad5161641ae6f88aa69da719dc20894ae99872b948a28ad08c6f2b845738d0b15c9118665d947319865284a4186312912233c23088f7089111866618cbb290618c4a4488cf11062264a5094730c6e12a4a5994ad089a118447e8471138618e40af8e611da6005c35893f7169241ac27c81369da73b4c27c8eeea95b18c4a4488cf28e6243c35094aca967330c65d94830c62522446794a128e623ec224544396621c1ca215489a91222eaa58c78d242d52be25487652901529e009801e93e328544eb89f11399520e31b94a1294e104425487652906501aa56c0170026412ca55c9cd2953342c00f54a7997651cc25487652892005c00990ef1db727343e58edaa94b090c5bb54a1998632eca3984110952025c21f86390c620ed433b94a1110622ec43d89c3292e139447c86c719ee039c27c85e4a94312a43b294829987330ca50446188d6118445d54a1997651cc2258cbb2892525631c9455802e004c72d84bc998713d42728cbb0c6e025c049830305fe0bd431c863109f213eca2a8cc32942528ca5286c710f65252a52c8fd1176118c38154958ec61e8ca4a888311764d242308286a92b11ac2389494a94723ec43654a1997618e4318945519861112a4bc8c52915330e049843b119e22ec4418e130306330c25e5455997618e43188677082212a43b29455292e5202a4fc209050d51ae060946aa92f0bfc18186a3292d52765748b371616526e1a1907aa92f12a43b2949729333d2ca2cd0eb1dae5162a17d42f1681525e2728762a8ab024c27d84f905ea0c0c04b84f509ca21b4467949728ea515423886c7292b179406194951435525e4678444a92b51ac09e54939dae227aa48d149167551c657983dd15994b4e18a8af28e6b3b5ca488b2e8c6f18dca3892d30e6a524c00a815d03763804319549385fe523e1528206a74f10fc2208014a5a751c431b801d082212a43b284bd197601c4272863103764e9c00a808b054a10fc779948f0f42520c44192d2a9231f0c59e548f8376005421f82a5011619dc2088765290a220c1038209046e1e7ca45948d9e961ca4a2588c6a917521c5a15489876a18e2a43cb311a162cfaa42c7650822520e33b9481918a513aa3fcb2d1bea2af2a3ed41d166151ee5e08b28a8f31ffc6be54718e6251c2a3bccbf152951c600e84bd197601bca38544d9e965132a3ac90510d95136394944d166151c6a389473837606cc31954718032058431c546f812a025c225546da8d2404c5758ae115c64524572546b83020582a34d01315d1519e19e8c588c6f1cc431b4187827204ec0c380e2a8cb2b9457b8ad116423f9455154638b362c1aa30cb41167a2afc59b945f8ffa34229a1d343156951765688c011545516e2cd8adaa28313e427285e08c6f450404b8095003a006425e8cbb00de058431b844aa8b31c94a2bd41f113918de35b8636a8ab11ac233886ca8a7025c04a8448a8a32f0459a544f9dc62d12a26cf4b11861ca4a25c80f1651511e47686f8a28345043c8914109521d9465d87870f3e511aa21d44315ad5106a208b36a87f50fc5a254498d6e18c2a23cf4b012e104431c8631077219dc35b825b040e082446294458e522cc26c1cab91b062ca2a21cac11b062cc2a20ca45163e2cd45678b05267735ec99d543f96862b045988eeb236e2b5aa1bc797286d50f65978b37157e287c56a543b968a2c2c3418b24a84350845815439963e1a0c582543195822cc459c941b9eba2b5aa04cb3f160e1a0c5905141a8361e54a0d9409003a12a425e8cbb00e2150c272878b0f424504a1550eb967a43ac5974f4b8e0e3d2a8a0c6a10d6219dc2088639077250e411b888328622cf45978b37157e090c8a05431918a50c2a1cc097286f096c1035435968a50ce6948b36a86350c4586541b8e62506aa17d42f167550c66d98b26a85f40dc591542d8ca216eaa15c6710af550a658486831645509e55d8b2b167636bc5684b4d969a2cb2a0dd409003a12a425e8cbb00de13e427d941aa84b2cf45a09423998e2cbaa10c6831639506e00c86310c721ac435083b51692506c44c88831176038c4e1890f08e211ac226813d20d741ac6009418a837506ca01541f8ca22c72a0ec7070e51500e59e94031681506e76b941b206e2c746858b22a837333c59054199612505e5818d0b160d41ae8358aa5282b342c54f5413a82617b42f88a9ca8272c042fd8a98a8131cc4a04541186762e0aa07c6b70c6215cc469540d96be502e44e865115e15006a008ad2a8131adca03ccbb0c61501659e94039a162cbaa00cad11a162b328a3c157031a0f027d9d14710f210bc7d953ff9a0203629fecb8b06e94fee1608b7c93f327e44e653f985fe11229fbc1b1018604229facb370c8e2c4a206c06f00e210329f9c90514094fc63b492d4a7df17e42f78b270d3e2c32366c4250d994fb6116837f06d54fae0e286db034a045a9f4c24110261d2a9f3c6ab0d4e4ea600a93a8a7cb150c2a48702a7c71f5439353e186621e2414753df9a9a16ec2ce8afea7bb12d428293db8a76129a9ecc221260932762cb8c9ca7af165c37f53d58b4619e42f985d2a7a70d2c43c53d18eb21d8c3c18256a79f08a41b553cd8bc2178c26f81012269) (ReplayFast.packedGroup 6 0x872aa3c41315ed05e62df81790b754b4e9698ab6a92b3d2c6884c4781363bcc6234c01995e300404a8e012045501e05f803e980332bca4a84a9280e19dc60086a32a75515633b84a92a753006aa38caf280e19dca4a84a918025154a9dd48b2a76525aa2ac4a90d66220ca2a545d9ab22a92a2ad2eb1e9647dca0c4c01980232bca0384bd1976139403784f90f1e18e40b08c5b0032179436380970af2485a600d547195e501ca4a86b70d66380431c951d095212f4a2a806f09f213ec3c7926118b607a409a8883280230045968abd22222cea600cb49283251746858c01153d55763288b1eaab72d8c5705559aa1a2014aabced515c9543676a8ae293f3004c4fc50a79662429ca8649f9a1de277400a89f9275155561ac8ad0aaa72c2c56a8c01154d55465728cdf15a1538e5968b41166a538c59d554f8faa475aaa0c7352a81551e6579546aa9b20acaa4c2530ec5551ea4a84e509f21d94aa39548aa973bd47795549895232eca8f8630aa8f541caa1554591ba54e431855438e6a12a465d86310d4655065a4942f29ba501476c941eaa7f242437f81a903c954f68a48af6aa7710a431b55398ae63802a8fc6772a3e522aa9bc41f15b154d60ed924eaa632bb46998af0aa3b18c4a988638a5d70cec9755495a92a12a43b2951d195e501c3c3879f1e9612f465d806f0c723b9409f80ad2a6a23e445d8883078a54cc711951aaa6b5474a4a879f09521d9444190132a3554ce5468a1714aa2cc45758b3915820d0c12188790e52167c6c792d506ea083448b85630d9954c60da946aaa5f078c927552d9dc254ae83c88c0aa3f5204a8f9524aa3b547433b9495095254863b287872a42513aa94c5bf0b362c0c7708b0aaa4f2c8c2fd8aa4aa435484a8f88c4aa4b10a4574551f8852547aa91c4f909ea1be2a90cae91f0a2cdaa8fcee115c154766579406aa372b84a39941caa332b8420c8af2aa0b2ba420c8afaa9e7086456a5495876a53cc657802b19ea32ec35c86b7292953ce27c84f52a0a1394a83879f076a12a43b294f311de00ac76d88272a270ca44364edb8d6e1ae476d550f80260582a82c6a311da32bc37c54f38f0e1d94a6884a91dc22cb4581941f29ad523610c941ca90b104c5794f6b999653521dad505096e0ed2230c7ff1ed50ed61da84610c7a12a43b2879b0f1621eca6f4ed38d4215ea1dad505096e0ed2222c2fb05ea0b5a1dcd45d160d0ed623084f909ea3b4ca8284a10946111431e84a9291a0ed433083b9290a19c4a7094f3086a005c358857aa9e72dfc1fe844905f6178431683c0a90b541ca7043b9a9c253cc2f043b5888a5414a4684610a9213ec27c84f51da61284251863d095252148ef866300e61d94a87844b0c760ed41dc801b082217840849513086a11a400b857b0ff6221ca8c83690272230ca8a551986d60b5c070846d0275544e208948b08920bd416b82092a25112e59687070895544e39a95130e5a3f52a89c8c3289d543e3b2843f2a0e005c2bd88291e961cd43928b0329ae2cb2a42d485289b10fc35b80169da73b4c222846116fe0ff43cf878709ea541425084a3003a12a4a46944d086a51f400b88830af208cc31d83b92a2551361fe950f0eca112420882fb05ea513416b5517965a2d0c55e92ff16693b4e23085490f0e1114a8284a3094213d4a87841109521d9476991df0c76198c0ae83b9076a01cca89944d84125132a8acb0d29ce3532a89d23905ae4eac42995118af6005a769c4452a0a128c25084f51da6543e21f8441002e1adc412857aaa1b2cc459f8da51689542e3838b02a91b06eca4655098d66541c5ce88d2aa0f1acc2f0550588c2540e3988caeaa0306dc89a54ff957a2cd4a528b3aa9fb1ff46a954fb95ae32fc55454f9a0262baaa7bc66300e553ce0dd86b10116005c1818762a95f53cca57889ca9eb166c58554f399be262aa78d03d16c553be56d80f1152953b620193eca9d70c0c46944458e621112a74d01328b616ea234c46908d61c02a73c5fd0bde2a62502c8f1140953961e983cd1589538e3828da4a9ab2b845ff8af2a7570c0c9d554d195d22bec59b8a3f157d3b6e8778017002a004c76d54a38ec63d2aa46c0950366380431d444b965a2d046d28b3a888b11842a484a91976139427a8caf00365344a6a863b29c606ec222844aa8fb0cbca51444596fe1d9433b830305fe1d8c17a82fb082211145eb82d704125234a3e54e38376198431e88cf11a21acc35b801705ea21b443d94e1969253766a69418a9ab118465784f509ca32ec25494d5290a5372a6fcf4b29a553762308cbb195e006ca68863aa9b71cd444e54d996162d04a6bc59b0bde16eaa6ac01b29a218f43b2863b0376233c46886b70116005c3b182f51e9621b4a69c735113a43aaa68c18503660582a67d431167d52465968b431682524459a44618e621182a66c4bb00e5520e5c394830c6115c600985712531532e59b8de9157d532619e907aa98f531ca618ac6a98f0cec41794c5a8b63c6457154c39586526c56754c18bd217843058a1aa96f2baca5b8b44a4ef2b8c93b8aaca97f2d2435094bd8bde4e4aa5dc833013548062359200a973316c319491995d22d1455f891915a952de59f909915ad35966b28ab0a96b2c8458f94a5156952ce5738ad3067a0eba4f1cc2113c552be3e28ae4a95b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a47da92992046275c35b89f124f200524f8c765142a1e6c00f8797139a1c1c6d24797803e1f1404787650efe1e5c4e78831138a1ff446a8d532329275e7da902309521d943cd89d11ca60eec15280150aea15e435087630f2a52624e8cfb5253227c494c89d70eca1dfc3cb89d098331e143ce92990eca275c4e8c9cf1bd227123aacedb0f3e274433b875518321cc41b084a90eca360ea218f4b118240f44078d8293a33b6c3aa8c19081a27443988f4b06c20ed425487652ba61e7c15183bb07fa0fc4a1f8c011dc250f276dc7550e62306420689d1076a12a476d86772a273db4a4554158d621a84aa04edb8952574c15183bb078a0ff44fe949098333064206957502ba27443988361076a1d9427a94150d6e3b6c67a80149db755d40ab84a91db60a941dd945d081e01c425e545d904e23bca895415876a551260cc40d2aea055c0ae89d100321cc41b083b509521d9427c84fb09ca541caa286770d6e1a8c00a82a507760f14aea921103d2038c1dccb4927ee500409a83b928ba2c221dcc3b918325052aead57502ba551435b8015054a0eec1e284a913fa52a65a08ee1165927f639a889f280927463aa840d290619dc7da9299139e274460789d693a3103439894831f6a4a641b089fd0c72055c047803d007e408c33b84a90eca1acc3518a271db6238445d83f501c635640f484f913a127f6a418fb5253227f44e684a92951574e31886350a7a055c03954ab82ba0f0a3aac7870ea9525ea0e8ed90f9653caa3fc5750af21d8a3aac781081a0d841da84a90eca12f465d84e500e21e3c94c90230c6208dc3aa94ab2ba219dc35886a10af255043b18e5307ea522ca4b9345083e51fc6858af2aba3523c12a80148eab1adca55948f0eaa311aae7c2a3040d523646b88d50d6e3bd441849d393a62734a4689c4ab8f09ec18254aba95627f2a79d4f3157d57165978abf1b5e2b52ae1c08f01220234a5d556fa33e2df2a96d0b11275548e59e87ff168951ee20f8af4a8af2bd4599942d87ba31924e8c13513a137d66328c4116653006579841f28f50d963e58af286c3540c27c887f0e62220c25483610f0e0d9439a876518021c1ca2c4c01a8ae2cba1b2c73106c21e1c25e8071081a220c1da8c0125321d94ae3942d06ca0fbc1dd8df5011e0a9a6fac3ef0776571c7298203291e1a8431843658f1e1e1c25489092a461a841b289c5139a37d400f4365802a0954152948f06ca0eeaa16d5972a850d863988883180212a43b283610c6219dca27952d289623021b0c731076a103460087650952220c94c84bd0a4a570cae2879f285a3d2c27d84e5289255bca838015054a0eec318938304120d829c1c7292b990d861f795cd0cee2d24084836706c24e0c7708b0b1aaf355c55355cd96922cbc581941f1a9950b64fe89c5139e023c4e68033135a2854048808d143a1c142fc8651285a1ca42cf85a11df6170c0bb88a0ab8b570c398888309521d94a4c55c38952103460088830e62570c3cf84f50eca511ca2792992b2e571477094caab9747445be55c9960a4bfc558545195f2107ca2855c59e96280c53c8b29156e2cc44e68b032a52512c0f688c123ee1a5c05993e91d0229daae1c40d1802571c398888309ca13d494c87a32b86563c11086711da65712ae3c15d0d4a18caae2d48f049e27e2ae1c6a30c6154a65968b030bde54a2ad4cc651665523ea478014a88f1a8ca234c018e6232ea206cc0110f61032361c0970d85563e0478091011a27e2a63d14915c151b64178acca837506c560440dab521034600879b0f421e2cae2946d2b8a3004ad4878b0f421e6c20684a90eca563ca63944ea1ab570c86a92e2ab8b21fc60055c395d22cdc7d28b3ca1ab20bc86a8ad0ab832b3cadfccef155556f656795bb955628fc562516595d6459459c54b9a972178a206c40d10f63002971d2e3158556e65948ab914962b3aadbca4b15a156d65948ab915ea3c2c56755b38faa4af2ad8cab7147e2bcaad7c41315e910361da8c0123b612a4ad484bd09ca01bc03884f90f361e84a8395af11d621fc46b88d5081a1ae48fe8481090a0e3c0f355afa3b656bcad6c87f2b5a2b7c7088adaab5b56b4acf8e11161556be8ed958510fe56b43288b2f157e2bec7858ad4ab5b2c9458e95ab956a292c56555a98f2a3002ad3d5651615569659e865116415576aae8b36a3b723a48ed4c018e623002ad1d4d715b55686a6b8aecab3f2284a728ac319822b62aced4e52ada2b0aacdd4d71615566644e87c515ca2ffc57b55978d3e18c2acac1a316a9564e0ba845e80d323044078b37160a01a458f5591918a203cac1557b9daa55eaac7c69f2281563659f8b431672517c560558b8cee2302ac4cae5105e2b42ac3c0c3007d5616574865115bd560e571841915e955fe0dc957ea85350a45a1558195d62d1457e94ad257955fe0d88632aafb5564460557b98ae2b92abcc32105ad55de56f868315b53f667ec8af6aaeb18d431c86b71c0155ce56f8b1f26d62b2a15dc845057620f2a73d4e7161217c4552557195b6559466f556f8d720ed4015556d87ba2b626fccbc713d524e66fc8b548307060c49c556baa8e5394632542da2a650b4877556996ee2c7aab3cf2f14e955963288b00aac71204242838b1c7152d603394b4a8ef51dc56155618e521c943ec955fa736) (ReplayFast.packedGroup 6 0x17845a494dd00d208cc22583fd0cc2139427c85e10c7a1e7c2548883169253a21fec731197601a42a484bd0466112c31d8b7f09ea13941da83fd02ba217c3d186710af6005c18f888a90bf1cc465d80690a9212f4119844b0c7605745bf83fd09f213d4272863d076a12a43b2879f10be220c2f083bb058621b446dc7fb11b6535ca1e48db966a2af45968a1f15a5217e4288ef70775112e034873108961e6c31e84a90eca537a225c73100d2152425e801b09f213d465d84e5046618f41da84a90eca477c31d86632282505c225816103521c0447688f129b250dca71444b876a01a42a48731097a08cc8ef84e52282505c3318cbb0c7613e427a863d09521d940ae885f0f46112c50294e729b9112e39a8f4b00e65374a73844b24ea08a41c2836b018e1c94a94444ba9b2112ca0095a107ba27f242fc85f11da236c00b514180d21cc431e84a90eca3d2ca69914100d21cc411991df09f213d431e84a90eca51449f994e729b23b84a54cd4d1605514603487310f3e450431e84a90eca513ca288c0129ae5722a4ccaf907ba2b4aa46ccc1159945061199140a90b10a48b4548395d62b8ca2acc9515b150f65588a83160950dead18bff2b41505e61186f32a0d1bde37b848490bf209446c885f0af5500e57d8c95166d3bde15095109db7010c01f85e693e30f345754233846619dc25487651db63bdc35987950f1621ec4f851e3a6d20efa77bc23310f63bdc1da823323b63b6c034862d0a9218f4254867500da062c0c884a30f42520c1de95ac9def08cc43d84a31db608cc33b84a90eca50f276dc79b04651b9e592836195be2ffc57842339db61acc1da80690c5a1b9c5bf836123c62e5411984a9096e50da772c2fd05f21d8a76dc0690dce19845a482330c7a12a425194dc84673b941da80690c5a1b9c5bf83611db6478c5ca83230cc2199c25085490c7a1d9425184f90f0e1e7c77b82332a2d4c7e59a8b2d25fe2af2119cf4b0cee12a411993ef0b761684a994ef791f62f5c24284811dee048c2f24b9587fa2e5276dcee500d21b9c3308b7f0c5a18f41da8eda9dcb01a43738b7f06c21adc35c88e109ea005c413931e9db72d24254879f22ce220ca7446e786c201a431e84a90dce12dc39a889d28052746a17959b19b63b6a373c0690a921b9c33a81910c5a0ed42548ee50d66128c1de89d09dcb01a437383610c7a12a43b284b729b23b84ae646e780d218f425487650d3e1b9c251844b29ae505a373c0690a92198c03986e50dce0d847da84a90eca0c8c43687fb09461a8c33b88c1289d128e25b8360877354545a14361aa0601a61b084a300d221ec31883b906c201a41da84a90eca51548ed84b71dc9520e475848523fa2352a2ac3b90cee0d8403484a90eca12dca1ec78b13e1478e35886b5002d408e2bc88329f6b1a8435280169dcb1e2ca4c4d8387760bc424049d7a6d2275c03944fb865212121dcc79b00d30d84251863106c2128c00d84a90cee01a47da86392046547477291e302fe22ec398888309f213ec6c1943d0d661a8c47283b9280218dc1e38af915e6342c57b543d8952360ca2a54378cee54ea6c1c6770eca23843c38d82a7070f14a494fb586c21d947da86b3270612dcaa153839f6a1a8c1b084a30d6601a400d86391dca059c24584a90eca12dc3c3879f1e964e0cae680271dc22ba45288a8916822afc5928b0b2b36085c106864f12562dcc1a591f6a2ff52145704fb586c201a425b8fb509521d94a8f4fb586c201a425b84a913a319dca904233ab222302034c361094618e40ab80691106006c0718731204619dc250801d076a12a47da86b70d661a8c00b8cf5286e20ac930954d0ec645fc11982f905e613e427d84b507722744039543799ea1e8c25a807307fa0c7c45d88cb11153ed61b084b506c2128c31c815700d21cc48118677094200741da84a900e60ff41dd82a1002e15e47da948b1eda1e3c90b4fb58f0e01a439888830cee12a43b28d838f3e360a034c3610eca01a435984b72a860d84251863902ae01a435986a320461adc00b87871f6950560788d729f6b12dc25487651e964e0c10484b500e60a8419182d724ea221a4e8c3c505ad01a61b084a30c72055c811806913a212d43b284a9096e505400b83b500e60a843c7944f1f6a49d41dd4fb5803a08cc33b8fb526c7315c59d4fb58cee46547da927987e2275a7dac0170d623ed28cac8c518ae4d127dac677002e1a8462b8edbab4a535c58349d7854255e24e8c0690cee12a4a8984b706c101a61b084a3204618e43c380688eab107c57c406982ae01a425b876509521d5425a93688eab19dc3aa4069876a12a43b284b7289e12dc254876529520eec25a8677095201cc15080170d621a84a5f806891170a84ae382d68f2f15ac2bc886c8eab513ca40840d9182203ca3d43b795a22c8458395a51abe2a8a1b0c755081a0d8425489d7078a1e5c31886352906574c70083b70f160ff4168879b012e50dc3d0949328791e5e3aa887b081a275c7da9023078a1d541b083b50f2e274435b80151832222a6d2ccef156d222e398878b1116523416887a1046d30664738e0893a31d543c5867709521d944e8879513e33db4a2749d18f361d523cbcfb52532024450a89d10f361e5ca4949d19f6a30644e849d78eaa10341da887b13ae520c9b195d293af)) (q (ReplayFast.packedGroup 6 0x1b6c36c802f126e26d42c384b10a661c92b02c9b50b0d580eab385f914e958068e98110abff083439185c30b7605dc68c4d9b9b361bfa445c4b10cb2222a8dfc9b5237d4aee8e891d3259e339495d893316f6305c4c08b550632066c22e52278d0e1a242fc8651126e410445089b5244d57f6343868916aa2dec32b83e1114157ee120881b25a957e625894d92bef14e43924d9987c2366445051d38fbe474c9a555f5807600e43a64f5581aa3d5295dc7052a7e47445e888bf034e4b543a480390ac257b44a0430f861e4aeaaf9ca4114f2280c2f795ed0cb2353495ac537113935de1f292b4876b1d942548d7707693f265bd83eb1f922d52031c2c500c557c62fc8ccf0ca23884831935f114104469678110abdf039c2f355ed8d2e17bc5aa8b7b2bd7196c8f388a0abc7002411e84c70e9954fe25887df0e493d562fe811287cf54fc39787652bc62ae459495eb2bda281c5228a7d069a4a8c7708ccb1a2a085c29a817b1242262449588c1118a20548218f5508460f9aaf5cb291e961d9430b95eb2bdb220c59b55eb8f9619dc5038a4514fa4a8c7708ccb1a2a0af4106863d0a6a05ec499805f125625e44d995e5173e1ef440b9043053e1a5c34483cd160a2c7c57a86010b2e241437c55e58aba4862af1d53f0eca203caf195e51182220c52e89e7157e57a69518ee11996345453b91d117820af429a817b2295579e7dd8495098e14544b989a2abcb203cad644978ac2172c24b84c6abc71cbc4078f4b0eca3692af0c9052baf078c64e55a387ea22eaad0c3db08b554fe39795a31e961d94a9f8ab9159e2ca48db87c10f9e1f3403495a111f65784af188c5082210a457183f51176575c1de55e38ff623ec5038a4514fa19dcaf18b1f0cc2165ca3a88bb08ee1bfaaf1c815102e08643448f57202e035c83955e19182230c33b841108522b8c1fa800d1176575e1dd815d02be2dfc15082a316b62772ad0cacf15722ca410c95b515c62bd45038a4514fa575c40a95a1118a108c7ab95df81ae0f6c1af55a1902a205c5038a4514fa185c45f95df1eae56842f791e8abbf00bc344845b163e0f1433088f91175575e57a88c1118619dc20881a70842575ca1c866111f2165c37c86ff001a577630795db835257660bf81e4abaf19dc30b85c52b421a1c58f866111f257262cb86010df156865038a4514fa25046199017067e48c2a9fc72f1e961d94a9f95c90c2e568452e8a2513ce575640795cf918229dc2b08d29105a345c5e081a705d2452c5aa80d71c36400c6b455a1901e23049f88a772b422f02ae4cde9156d568641682e90ac243f421491b704325682ae3d1630f7d568e39795a3166e2cbc55f90792b5b090c9f855a38e5e1d94ad18ab9159e2ca4ad4c2192545568e7a5880f118219dcacd8da4ab43296c39487cd12d625cc24691630a2a2e62acdcccb297e2e7aac8c4cf008556364078ae2a9d353a4318557596c62b92a41cb63290553a628687b48e5f1e6439794e8a9ff196c32c892aa72b1a7c9ca472f8f321cbc3c8876529fd1cbe39787910f3255d2abcc70f0e9155d62308d0908c22d8a684cae315ca3424556554d8bd213bc2f15545862e2112aa1c3d3067a0eb2849c241212554fe6f48aaaaa6723144609345100a51ea6fac46111851cbe3978df485930fc416483baaa531eec3db849d0e1a145453e8f6eaa43241c244551f92121be4307953e8eab1d545a1551d8a3a4a62a8bc157081d5456253808eaa2715c45c35449904e0ca41824a1f943e5122a08c9dd209a504482e55118d6e4c92a81c3bd0c5a00aaa7bc82510d953a63c8958c9beb22046fa4ee987860c140ae80149beb1e446fa8b45073a3ba4a71c88515ad3ba659c8b3f0ffa1c34a568a17151a1d9466d8c65233e3ba43db817b0a5624cc4bc916316ed37d64428df490bf057c42f8b86a9c3133c2534df58f3237d2a6fc6350c62055c28c8072a9a7362c59e54bf8c7a523e2868630a8a3057c5c39167077a18ec97081910a7e19d26fac7911bea510633b8f6c9beb1e44a0b8df528670574006d1670019505e2308ddc9beb1ccc3c887651bea53faa00c3f11ca6573a6fac46100d21d946ee8df5001a055c0399401282e523c11c8e5328c20f1469495a8a8571be423d86faa82f162428b854f28564b8425f84d3282d50062308ddd001a50cca00400d801a0ef2a19c15f02ae023c03985190c62129c97084bf099e505e53b9440a80350041538c529beb1d942308ddd0ce201a4a0b82a107760f141668305047250cc3b28df4a86f1bfc27e86fca82f11846ee916702be50041518207077608e41e28df5286550065ad89dd002e4134684801e96b72d6c048504b8026412a970c65f29ed450630293f289f710d427d4ef78fa62dba18dc93712f60c6a50fc51b012127f628d801691b701c4970485f8c7614fc93a8731877a0f0417d82a689f32cdc55f941115a9128e168840e80d30ed43c58068889750845984233802e057431d406980d2112c33083b5046618f425484a309ca13e43c385e129c1112e251806909ca0ed4119863d095213e43c385e129b653621fec5e10c0a37821dac44b10f61cc403482330896198427c84e50c7a0ed425483fd2a0e2d2442f94dc9117535c582485f89521d94470879f11b2220c46d43fd8e6201a4119844b0cc213e4272863d0952) (ReplayFast.packedGroup 6 0x15f42c8884500e60c1cb27431f87723db41dc914914162a043b295e882231cbc1dc949102220c7c6bacb3316522cdcaae8d90863f1d9418f8a0314f229045958b2f163a2bcca0f8805113a35d446188c10fb61084afe431f8eca0c7c57d8b3d1117201463c431fa2922a045058a4915ee2c84b098c51063d1bb66398b3c82231b2c1dc872f29221d9408886770d3e1bb45998b29166e2bd444595ec8ddb4e545958b2f15e62c0c40286eca72b1c146fd95f52c320c7e5e88705118223147ec880510362a0459e96412c0104461dc872f063e04445998b29166e2b3c5b08af482230c7c3978111140629e45208b2f15e62b3495dc41f1fd5044618f83b912121cbca4887652c3e50dc0df92bb1bf61c14b0c95f517a2166c43c8111167a2a2457d8ad5100a28bc8a683411186230426189170842296a088c7052bea2f448a491d323a259045408af715a2044462752bb8eca1cbc1dc961f0d962424a4887a304be185c30086f909d64e54073953325762bec6e18ad4ac3f1c14a48863d25c20ab4b1b8dfb0b36535c01484b1095e47c4afa87052c4621e45448ad5067e587ab1bc5c50e0a1b2c30b95f52c462cf45448805145e30fc46196391181588e8a488a115ee0f7456855ed8faa281c5228a7d160a166c2f78c0d19ca227c8ac883d108e203422795ed1189520e62d84cf1a810c7e18f9482abbf180437c84eb0bc14aee38295f517a2452454092bb15ed520e1dc84612905547e54a8a9717fe2a9a376c59b0bde30346ba88c111861084af9431f87721cbc3d186ed0c6218d40ab815d2a3e16442c580730fe258dc28e831f13f91bb631e87350dd951160ab80e0a88708a411092e129be2e1cac754038cbe164437c4dfb960e452458546ed913a500a1dcc79f07710f9e1fa84352ac60ef21dcc3e70e5e0ee43b288831bf62b5a1dcc79f07ce2d141dc872f16862b043768aeb28862c9c5758651288a2282a21cb310eca1a7c7758b3914aa285c5468fa90e0a21e4537953f26960d2caff84af114a0f5c76446ed87ce2d143768b270e5e0f9ca1fd2dd16611bb6a1f83e70e5e2d141dc86a10d4a24142cb93a906523bac5608b3116721bb46b68ad68ddb1a8435293a9086a2cc459c87050eca0fbc37684bf1b1d50fe39783e715822d141dc8b3116722d0c41b876515fa29bca1f8b270cee1c1450b8a8d27de54fc3288f610db22dec4db85870ab25822a1fcafd168a1a7c5868ac10cee2d0c3b293ef1f5235842e984c316621c14a9f8a55142e2a3477592cf10f202dc76443b98f3e0f9c1dc888315ae1cbc3b28dfb96622b0410c8b390e0a0cec7cc43b987ce50fc5758b450e5e0ee459386512bbd0ee66fd83e7287e2bac5a294430e5e1e7c4828b3116721c145a18a55142e2a343b28ac1286e165c0f186f9155218045868fa910f254fc53783492bfe0ee48f884af01a6585e9e9892aabff1c14a9f865b1256578c77055df91421e7ca22cb270eca2d0c86c8b3116721c14a9f8a17151a0f5449589a1113a17e452a8ac12bfe511425793d3047a0d248618c432392158c2cd84c6a7a73e6c9e98b72a87f577c1f3872f16622ce4382879f287d577ea21834d073a0f9c5a2844d0e5e2cc459c8705142e2a343b28eeb2a7e1c9c6658d15289f0af432d91049bf70f9c5a2872f1bf62cc2a21c3e70e5e2cc4aef944315d60f14a278ad7148e1e7c560544f9106513aaf1c4af0b5e21e41a5834916e5510eaef944f07ce1cbc59c83fb15fa510c59383ff0fd2588a90fc92b16f624dc4db81c7243d577ea278ebd07ce2c9c57e8b390e5e220ca21cad70eca2cc44168a17151a345caef8653125e1e7c56b8b3114aa285c5609443043212bc2dc907306b60d0448d55df968617e43b28b311a2e2b5c416870514aa285c54688371fda577a75ec8f91d79577e3cf8ac1288608649f484af2cb6577c382892b16f63f1c4d08b73136e585c34295e2acb720443a485612c4948e615182252471513e1f38b4515fa1cbc598944f1dbe2baaa27c72f07ce596c5a28eeb113e05ec57e83df1672596c5a2839d142e2a343b286170cb224ac49f89ab0f3e2cc43828ac127d22d1432c8eeb16621c14a2784af0b5e3c6439381f3053e1edc3de88110a29596e5a28eeb11393efe0dd8fbe9d7b198445d885b1d7a30a2b2ccc6102ae595e17d83bc9d7b198475e8634acab0a841dd46ed890a1bb40f1804d076a140a8a9c01722a5594e9b484350909594600c80e0ac9f0dfc114828687cf1e7c1f3564d927e458ab25d16319e559260e780d8ac8f0f1c22c564595b60cf4563564395be0cf45654d3d82ea34f2b20c7e10e4e58fe15e889eac7b0cc41bf8905080612023efc6550fbe2272b1dc7e1218d58de5c3807107ee08a416b82a3054258dab1cc2e90ac2069c4a056378c6a18c40ae89fd01221472b1ac89d23ae5612b19c90517b958c656f8cdf159558be1c581e3091158b6571962b97fe2bd2ae5ce932b9558a63288a1cac4f220c56956259ec24c7e36c8b7b0aaa26dcb0b43e78e5e0f9c98f56238cc223e42cb86ff11761be40c4860f0c6a05740f2562181a6044ab0fc34116e158767f5961b88420442b0cc819098a1d22b0bcb550b0e071c36e5615958646dc5565613a3a633948e895fcac230d2c740560f813e028422e560da0262b82b05c013209958262aa8748ac0f))) (q (q (ReplayFast.packedGroup 6 0x120271bce37077222e459d8b35100a303c33b9226a72b14345db4e37877222e459d8b350e5e1e8c05f83b5071619945bf8bd706561f0c0258765175a082416b8287177b0be4102825c91731cbc1dc87a3017e0ed45de846116660e2c7198d2116fe22e4457832b282e1202719ce331a432edc62b850d1a4138ce3328b7f17ae0cac66382091c6e0b5a5decbbd0e5e0ee43d183b50716012c3b28c3f04721f0c4028e33175943d60af8090977b0ee49478ad10eca29245058a810e0a575227ec38b0096198447e81e30c1e50dc87a86a524fd0ed61da8b350eaa2f021dac3b908c21d9408883b5078a13f45de8af5163e1f0c41e88c10daa51ec22d4bbd877213f40888461192a2bc43e193950c1234cc57643b5877211841da947b11850ed61dc872f0f4602fc9478f4b09fa243c1da87c102224e543048c9515e234d457643b5822222ec31e83b514fa291457a8b1f159e1f0c2fc8fed1a162dac5b680d7246221dc2de43b5822211840258bbd28861f0c1da4bbd8eca32545188a6913e62bc42fc87c3198e2ef47328609231a2bb25dec7c31779510e4e18e37077513f605f8661077211843978f4b02221f0c460867729d10ed60258bbd09fa201402583b516c6182456c8adf15b61a0c94053958e5e0ee43d1804b177b20143b2883d0afa0ed63b28705100a0ed45de528f910602fa913d48f176d471e28b851909c14036307838501be077c75041119666325457b40bf817e1cbc1dc8b31167e2d1408891ff164d04461dc80bf167e1cbc5988b450faa2ce43828765214e304c80680bf168a1cbc5988b3907722cfc6098765214e1f543828a55142e2a341a68111089a227429a828082230d3405f8111168a1cbc5988b3907722cfc60987050faa285c54687a304be1d9457e8fa92a7e46f644f92cf10f20f7c49781f312ce0872088c72f017e2cc459c8705168a0ee459f8c130eca429c3ea8111201b403456b4e678822399a806c89f113a402e1a791c682231cbc1dc80bf168a2cc459c8b3f18261c143b290a70faa295450b8a8d069a0444226953f0503227c44e82bd0cb64414af1892a82231cbc1dc869f017e2cc45a28b3f0faa242469595de817f02fc3978281163a04441dc87a320162b345978b2b165220145208a791406113412f8765233e3a4c46091e50d12403486f8d9ca01b021484b89812a89402e3978281165e0ee45958b29100a02fc58e811129221d944608689163a47941a68805148229e4501844d283e333c2fc88a1259a391c5b187db26be05dc8068b5485031cbc1dc8765292202fc140900b237a2cdca1d8c72a37b45246ba500b9502282c5248b3d16662c84a048b070e0a17cc8e98e212c8258648e8928e9ab72c942ff8aa68ddb2c7c2ff8aa085031cbc1dc87a32922044405f82810dda356c805911b98e62cda805d1492a65356e6ad8a5115122cdc5928ad50e0a2014343868906764fc4125893b134a28bc24b88789ab7452458f8acf0d0e1a246c886550cae453c9668c328ddb2c845688b33167a1d947b68a4914162a04343868923a6453cae5428185021bb46398d748ddb2cf4590844d166629245058a81069a474caf842818eca0a043768d5b166e2c7c3ea86870d12364436786550cae211c41e889f05c20ae46194d5b869a171412f8765100a45245098a5115122c9455386870d123ee45178c3f0e0a391c125900b127601644d29561095e131a376ca811416292459e8b3316422a8c38286870d1217fc8e9964123a224dc4da892b0b0e195c8de4281889a012c1408d74863f452459042818e0a182433b8281076a28bc9358d5a85031d945998b2123a22ccc3828b3d1492282c540810b0eca474cb209226817f0ee4397831f16562ca440288c1063e1cbc1dc87a3292204443768b03165e2ca459588050d961d941408acd017e2a7c8cf869514f2280caf98d7719ae437c32c911b108902fe597880516061d941c5860f0096078c09e813b017e2b348cf86950cee038caf9866321be1bec2be884485030c7c39783b90f46524408886ed16062ca459588050eca0a045948b2b29222c0c54f86970b362014461841114f2280caad80f11c8e4b341f783bd25163a0409f8347019602f2140c37f0eca078c307804b027a04ec2f7859b018e039c2df928b095212fc4618503272a10442c88281080611fa376cb291656201446085c5165e2ca45958805148229e450186cb04be1d9430b86ed159a510c54f919f0676034440288c3034e0cec72392cd1ae2250410f92af12d21f6c4995443959a18042e28a4114f21b2c30b838b03c6012c09e813b018e040419d8359078a230c96692150822250423f8551064a44d253fc5fd153d1bb65948b2b100a230c20886ed2ab60dfc34f83ef28860ef4a28944506d51bb646181a708220dfc30085c5148229e4365861703c6012c09d955b02024b341f783bd12821bb42a89134863f0ee418f8a7f2a67315c59952c38b0a4b0a53fcb3716661f545038a4514fa1d9444e889f08c205ec41f883d11860ae486f853114fd51ae2dc87248ddb0c940f1804b027a11fc21a946a863f0ee418f95330dd94ed612793b4aa670ee418f8b3d145e54cc61f49bf80be19764df865caa67158425f86771512284c3828ea91bf61a5c2619532a72b183c9ca5533987a2e2a9cac37f03c6012c09e850301be) (ReplayFast.packedGroup 6 0x2c2cafc8abf292e166c725882d178a16e48574a0d9c26507c531461580aa238442888ed10a63d2c41b87650f3e4c1ca068b49141a280c53c8a4116522adc5978af3163a2c0ca0f8da527d2090c2cd88a1113a409c30a92cf291b1f4490f4a0d80aa23b45a4879f11c21d941738a1314a22a2459b8afb164a2c2cafc8abf27d2090c3a68a0d098647dc61e83451e423a0449786851ec10b9e3b28ee1199600a429a8ccb0c7a34543b292a3057a05ec1e287cb073a566c318850d0f7a0a4c0f882e7053e0eec4bc84111266583c534540d971238ecaa6843f226a134c99b8019170e236c42f530780aa23844434e138f9650349834a63965e290ea468af290a70154af881eb10a61a8c3308e1290a70154af881eb2bfe1e7c42986770d661d947a588371106290cb018f4b15c227bc5168ae315b22b7c56d945b2baa2ab4561951b1ec2345c5e287cf27d2392c2dc921e948756d4add833d148647dc5814a43867a47dc19e8aed15620f1c521485380aa57c40f58d41286e384c5bf8883055a1e7c3b295ff1e96234c01587fb104e214c2088a6313de28b45718a6515b22b7c56d90bd28b62ab456191e903262f149f490c31fbd50deae5954d2a2200ac41395009a83025404b882508862362531ce1316fe220c3f587652a22234c01588270cce19945bf8d41036618ec975851d10f2007415588b705ae298c104891506b63eb45794d41aa1e005c6a04e13aa22234c0158849104e22ec4418e130c620fb44fe851c83d757c402a95e90f3e05fc31e8f6b29a105fe2cb86a3286e511c30781eb02fe18d2affc5eb1692541c3598faf0bc557f657992bd15c157ce35981b72a9957c602a88e111da57a6af495ed9ed65614a0f87cb257a4b7457855e98f3e5342af1c1e10dfd577e1c58486abab2b8457187052c29573ea72889ea89310eca2455cb8d66234aaa2c43d0d722362a99cb0b2b4e2bb45ff8ada8e5f21dc52b44fd937a2ffc51143b98b3643e4a0f955d0ca2561453a95fe817f03fc01f4055877201543978b390f46097c3b284fd164e02fc2268b3f0ffa2cc43e18b4314aa285c54685f9198e3994a45883f16ee12bc15b831703de25ec4be8b7312ca3ec47f6821ca9d3012c1c58609030d399640492d505ba20fa05fc05509fa2c9c3978b3116721c141dc8b3f168602fc3d1876515fa1f0c3fe888315ae342c5b5883d0952084c10d857d0b0220fc6c5830d097e3992a47ccf9126d399652a8a17151a097c2fc9017200e2aa402585030c1233e4586465d819e2db227ec72f00aa2cc459c83b9167e2d0c52a8a17151a02fc44c87a30eca185c365948f09fa220c5548e6515ae2c342fb8fa901aa335c79d8e1b0f861ff46c58b770cba20fc0bd82dd22723a02a47c72f00aa2cc459c83b9167e2d0ca4780be9e2f3c5c28a548f8ffa1f0c57e86cb14aa2a343b2888315ae342c41e84b1095e20fc6c5830d0aaa16144da89a1126e33e42635443832e074a732c69f1cc94ae634482e9124626a424b88b986da21e202ac7650e5e015459483b9017e22e458e8b2b11062b345208a79181e2f048f28689067610bc78c89231352125c53b48b996522cac4028a4114f21d9430b86cb11062b344608a7716ee2f042b081a705d225042e58f9e80ab015459a88b9181d4a3e90c90f3934e260245cc05507722cec3e18b35100a1c1452687650c2e4abc39284b1176e2e8c41f883d1186486416d88b89ccb198431a8a1b2a9938ce43b92309a431c145d68b6d0e491bb62cd8f3e80ab0ee439787650c2e1bb43e08055148a2ccc7a584610e4a20f441f8bb718ae230c2978c2f21be486445cc97314bd197606a85fd076a21cc43a92b8876b2dac392821b0cb901563b2872f07721e8c05f928f076a1bb473287c10c2e118445c90f31c661184382825f00aa20f469086cf181d38ce3b284611c6622e2879c76507721cbc05f928f076a1e8c3768e6508c222e43e0825f0d9638cc02ac70521e60164027805500b62eb49a5883f107a57d45178c3f04260b742aa8585091a26d44dd89a116e624dc4c184c706820c5c919c41d1b5938ce3828e32a1e720145e88bad2696440441e8a2f043614bc879465d89622db402f865d1fd943ce2aa90f29ccb1f0412f86170c7a19847a58d21291e2b3a690c4611a4248cc7194d2188c22b445308acb115e399468b8bb7107e28bc7b68bc123ca486486f897314b51bb6947872f07721d947a584610dda510c6908b32a887118445c8e3308c23482a0bc69f1d5138ce23095329173348456846ed877211843978f4b076a4a3c05f87a30eca18f43328661117229f45228b33159e2a843768d6f1c66331c7f68d0b10ee2bd49188b6c91731184a219417246622e2a21c46107fe510ca99923397a24404afa8a2f187e53a454e85f90f86342c5d18c0f17823fb468184af05c648caa99ca8114162924ae754e981aa35bc70d900318ae268c24b5443a8862b42a47caa1140e291453e863d16fe19841568b1f0dda03546b78e1b0b86400c7cd84b1124e24ac024944583960462a0bca81141629245688aa316422b942fe80d5067a21e47cc83590b3e1684109821b07a2246c5b6892f1c6f193c2e148b996c62b0a457cacb0bfe2a4a1dac0bf0e5e0ee43d183b5071622e459a8b3b100a3db433b8e3717822d8c2088ae707ea489c5bf88af0656)) (q (ReplayFast.packedGroup 6 0xa045958ae118ce2bca140c70517a243ccafa8280a91b06b40db813a85035234a1b87d518264d2c95e91d70a6a29a4140548da1e62b9456c8b610e0a2b9453292df1826227c429934aa44f5354879c89d11424b7c3ea83cd15ed0ee601587a304be1d9430b8911089a3d2c39a83b9167a2cdc5978ae90ffa3994a028d170f6a1edc41e883f0aa6486414b84ffa1e60c5a1dcc02b077213fc3fd9226a9074bac78c52278e6a227431e95a5244e507a8c7c013002a463c4e6545986fe08841b5544d857a4412a1bd4631a2113fe3d180550eca13fc46e5423aa9a520ca83540d887610f487753e3865611fa27fc911087610f4237846b002e004c4ee8089002a273401e801f0e0a527c9f143b99e960ee427f936f00560ee402a88f10e6a3d2ca0686310a1a504444f8af5079a2b8a990c5eb2642539aa08c7b50ffa2b9495e8af6a81b18f47b544ff89a63aa21dcc02b0e6a3d2c3b284ff16925164014936f113a227cac295a707aa0ee29b7cae926462c2a27fc02b12221cd404b80950f460154aa684d3266617842b9860909fe2374237846b266e286c00c863504ba18f4143889d04124c1ea118b3ca4db153431852399616335c56a402b8f2200aa90dc70d14a542be0d684429093145c03941eb8a7e18ea0bfc9151eea3f2c7e2820b1fbd00ae02a817f03d600ac4248e03209b10fc67a4f398c5a459a424c8e111ae10fc2208848805705fc02a81eb0056380c21f8b41166a2cb43828a850eca185c531402b80aa00ac0bf805503d610fc220904b2a2201540bf8b41165a23b475ed2dd16450fde1fb9238941b1c1499141eb82fe07ac596805511c228346a4cb350e0a2c242cd8a579a222b9a173c43d087621220f5c17f00aa07ac59a8b2d11de295c1738e0316e3209c46a42e78e0a0b9a52bc17f03d6015421e843b20960154477951085cf1d9446c87fb0e96090c1734849aa22412a173c79f157905fe02a87651e9605fc4778a0d05ce2ca4581859b16e23c6435183430f3e2b8421c921a85cf01540bf82e70d46295c42484390055295e35188ef1d7a19845eb91ed005616549b7484980aa05fc1738f4b0f3e23bc506876510922cdc5748b0b14a62afa424c6a3199618f4318850d1a922e7a173c05502fe23bc173843914ae0fd4a8188d5109222ea52bc17f00aa0b9c21c876511de57fc5068f4b0c2e3b843cf802b0cee580c5318a1314a22cdc5928abf0b363f3479c93e9178a03e452b8345202d0b9e3b2805502fe23bc5068f4b215e220ca88879f24da0b9c35c904d217a1bb482e504d887633d2173cca3005610f485e89dd00260b9c826526d95b62ac4563925d84320cf47cc50af80aa05fc47795ff141a3d2c77090af26462ba2857c7651dc21f2c9518ccb1a2a493415e83b896e32c0c53c8a0311de1d945a690af15c210e43cf8ab7243619dc5b8521b91b21fec6d250af8eca1e7c55b8a5384860d0c5294615904e49722b8c62f0a9d0b9e1a18a5682ff3d2c02a87650c2a28342b8888305ce42bc5018a7914822ca45798b03165e47dc967879f02fe2adc31e92e104862274156874d0fa2130c93650af80aa0b9c35186150ae2220c5068f4b0eca1e7c0bf863d25c20ab48578ccb237b17bc58550af9996284c5288a89166e2bec5858abf2bf2536467784af0ff6236452b84111e4247a449748538a6a0af40bd91050b5e46f2173c05510a618542b88883141a3d2c3b295ff0f3e0b9c33b9567215e280c5208b29156e2c0c6d295cd27d2166c7e68811213a3c6407c8f21127542be33b9567215e559c7708a1314a22cdc57d8b25157e57e42cd8fcd1ec24fa479c8bc501f22df2857c6b90d6e185c6658a630c7a10fca2693a72a2658a2173c79f0eca015430a95ff0ae20d344298f4b106e220c1738a0314f229045948ab715e62c746d28b2f27d2194440888a1113a4b3c160948c85cf01543b295ff141a0e741738ee1142629445448b3715f62c9455f95f90b364fa479c8cef178a1fec46c841123d23f22770cb0125ba2c2a5b8c24327d21d345278f190baa24e61a2834701f23a022b8c0550c2a28344298f4b0eca3b8433b86b70d721a8caff96030f3e2dc45948ab715e62c745818acd27d2166c7e68bc50ba6130c49c863d1c1215c47e3c015002e273249ccf611482280ca548fed0db61b640cb852f12712dc641b8f4b0d4657fc33b86b90d6e2dc431e8e090ae2417400a8017209a086419d91c313a52dc6b0190af19022dc45228acf15ea2c7c4ee882d1a2e166c16c96250ba52dc664096032bea345c2cd8fcd23e2535c5e29047095e3f1c565914d105a2dc27e3c6db0db205c40cb85871f8e26dc555882d16f542be5828b0113ee28d45768ab11a2e3d849f48f392cb6487a770c8530c2a1e7c02a802b082210fc22095111c27004ca084a0d8d6650da30ac853073a3d2c41b80550eca185c47088ed0c2a19dc35988cf141a0d345a496030f3e384c5098a51166e2cbc57d8b25161657e455f8f610b363f349f48bc51e722decaca8fc89c272d245318a0314822ca455b8af3163a5734581941f27d2166c96786d9114222745e2852f0582487a531cccb1dc234543e592a3005214d41e2817b057a0eec495829313561edc90d87bc941b015430a86b30cee23844768f4b106e1d945a496030f3e28345098a51166e2cbc57d8b2515aa) (q (ReplayFast.packedGroup 6 0x51e6a3c9588acc3404c5715613905e2cc2adccab522222b2a9bad3751ba9553606687952a9a584c59b8ae3019a1e84adc554d819a1e54aa655f9a26a004c0c355b7a0262b0aaa6d6132bf20334b3096670f42553430385e11f5e23aca68961525c6573cadb5667ac2657e406687a12cce59a659e8b2f157e444456a5667a5d6599c83d8b02accf033497596670faa1c143d091f7158e35b455856678e0a5996a1b8ae4acc7004c4e655cf8faa573aadbcae52b6e2aeab30c0cd0f42584cafc941aacbf580486a8b311582292c56b541bab122464b00965f28362cc2ac4d589167d597e8a4946cacbb2cf44028b44acb72cac4028b30ac732ba45a28b25154e2bec56a95051fc948e691c8aa6ac6f03545d75625a1aa2b5c86a8b4515d62cc45258ac0ac472cbca798bacac3f465c46e5615ab622b82aadd55b1661529e00a94a6ac2721fc0665601a98e2baa7e3c0131f8d531ea638ae4abff2cac58e8d35160557e63cd80ccabef080402055f38b362ac2af8c209254556ee4078b0caa8b40f456b54d9a8962cc2697c8d31a5e235aa6acb9320954cc68cb95449a5f4cd48bd40cd8056033459d8d2f16821f1459a8d492a9a53546ebc631266218ea6a4cb09166a526c5734d2f9102033459a802b2be603345968ae71a92375c59a870500aa2394697956a9a9303340158b3b165a1f0c59a95f1019a00ac59d8ae715f256ec333866500aa375c8cb8b2d29b235226ebc0cd005601546eb95f711ca234aafbcb352be72d045968b3b0ffa566a32ec0d70cb9375e01580cd16762cb43e18b351bae57c6a6a8630aad70d0ca4bd1f71611375e0668b2d00aa00ac59d8ae715f256ec3328667292e3524ab58dd6a92f03343b2802b16762cb43e18b350ffa362ca4b8ee6abd3522471d55bb965a1f0c95e8b40aa3703dc1bb4281887610f482540cd8056015414082ab11020332947cb3328c64dac568518d95721c3455886ed155531665628d71152d0aae8f6866111c60aaa5e8d2eb10f1033601587a3050201543b28bd118b223946978b49019a0aae318857322f6235a066c8e5089a097c31e8b7f29ba101c1958883055a465c3fd8f4b0c2e546c8c687c111ae45ec18180cd0ae633ec00c82ab05ae082479f9423198e166c581518d9e96508c3da87b7107e20f4294855305364a3c18b4c5980562f448cb876518b218d4318850d0ae657a45a495ba98b300ac5e891970f46097c14080550eca18f45bf86650cce0ab4a6c8b4929ba3164a6e918d2a35536699a8dd6a847518c80bcf3f15a12f46015828100aa1d9444188d311ba239445580cd07da18d4318813f0a1a5224af48b492846405c5e883c729b157a6aa68c5b018601bc99b84cf0a39575657b8cc715e557365708cc715c956ee80b8f4b264656d280bcf4b15c22b8c57287c31a16331c3fe901705621ee2adacb03160e2edcab0cb050ffa2c1a62cc34d1e96405ca1b83430052316443c859b16062c1451a8375198e09248d6501780523d2c5708a2d15c62b945328adf15b6516c3e184af0ffa391c7328b77178a405c5c786850ba9530e8fb8aeca8474baca118ac30c6e55842dc8358a8474baca61518da5d653747a595b5284600a48c65423878e508aa44c0952911463657b8af3146229a48c655b5a3ee2b1aa11cf4b06b216cc79f4dd7aa9a508c3048dd7020956562628d8aaad757cc71d556195c228b45718ae514ca2b7c5618ad90f8617e47f692311a4146368c68aecaa3700a45708a2d15ca29945618adb231b463466354d995e6536457a4e3f959a46ec71f8ad0a9b31ff45db54c398b20ebaa4fc5352bed40065668705159d316662c841322fe2bd48dc8aec9a13104c0834c5995c22b8c8dc8ada97a32bdc1e38ad0850300aca6c94610502527c01594d900aa22146848c5920021d9468487fb11e234bc5e8943d2132530a800d4af0c7a18d409f94e525d655ac1d74c5991a62374478841129ca31646328ad098b30cf4a57900118b153263028104a95323c4931549f850200ac02a8765293e1ccc44294d92ac220c40498ef52a3652a459b8ae91616532456a551baa9a540ca8d5561a66a52a4a3053358aee4cd2a54d56129523422ab0c63d2b4a557431887c529a9546e01f950f899e4cdaa81c0c31bae18ec29f8634a9b31e64140549f850200aca4f879928c153562868ee6a96b1c445b9549f80aa00ac14087650f32527c68454a999b62f465e88b32a93f221446e89c307a652d290dc4d32a0d34266848ae30ffa2b92773c70d1dcd2f46583921b15750ee65329104850301541dc8281166e2cbc3828bd11a5e4dba5e8cb2f0e0a572c9b7428180aa00ac1dc87a3293e52a4697825f0eca0a0446b8a0d860610f4506428185022f42506d0bd13ba005c00a9393002628344e654a98ae61cd444e863d0c6134be69788d6a93f0ee44698054a92f20f428684bf0afa15ea879c4c3171d34be18195f32a9a2e7499a9134877343cc59b8b2f0e0a01541dc88f115f62ba45448a51142600ac59e86cb0f46097c3b286171a5e2c2c8de95f90b362f141a18413292e403e1a1900ea92f47a400484af29ae55849aa89be9a5f2cdc3b286012a0e178c25f80e70e921fec46e84111a5d43ce1dc802b0e6a1d9402a802b0f4623c47a58bd104be5044acc850d0c7a565c1404bd196662bd46338ae28503) (ReplayFast.packedGroup 6 0x4ba2999c6b326654c5e4829316a69b1e1c9a651a98b4246a265ac8fd196952a635794a8ac9f0cacb27547d8fd651f2977c59725dd52161ce9484a5c71a7c97156998d4647b2af2c5292bc94f9e35493e6a43314a490c406185aa0182b4bcb7b12562d541238b729f1b0e2c7c656958b36332436c86e10d0a0742b49d0b509655a4615b82bf19fa1b5442356859f960cf43b683c706b2033c51a8a6d13ee5a1479f8d8b16ee167c2d88011122e268c5aa84970b021b62b47c0d70ca647c2b46c09f0142117ab45c6852d13071c36d42479012091c3a556859012003c3a55681900e2d52b3ecb3b166a2a145268b51165a1f0c690567b879a019ab3cc70d0ed23c749aa8bc5125624dcb3ac81304963102b2fc8811605590e0708b350e1a2b4ca4bc33d292d58966da86ed15d95856a099463160e2a8ca048d46abb315043fa546595ee1064a324a2f95522b5c5178afca9e72aa456b8fe515f9519eb3a8b1e81c321ec43e80e0a8372bf456b8b4515d659f45544d238b4e348a978c38d1d6545ae3088baea15f18441c488968c671bfcaec8632975f0e4444b4a2f878e427a506d48911b9038606680e1141a2cbc8578603145e240c900887f112e2a9c673838d01aa53cc5d74a2fa5c6365c25f86030bc62cbc59b80cd21aa2d145178b3ca1ab23fc2cb92f1112d42be5068b37165e1c149b74d3991fe183444b916b1a71283607080cd141a42bc30192e321aa240c43f8897071a589286ac0e1215e4b8c5068d970c06178ca0d90d51652519c57952e38c06178c9718d96a8372b8cb0092e391d23eba86aca0d2c86038450690d511d24b8c8a487d5257a2bf2971cb3f141629245408af72a8e3fac67350d5a15e038430185e3141a21fc6738fbd2836398c50d86350c7a337a857c0e1215e283497190d4a403240c308838f112d435648180cd0c1a480444b8b3907060e3486a52e381c242bc4818a0d019a183444b8383071a597c900c9030c1a225c1c7838d009a476c65994a90876480423485070b16005c65750af81c242bc581860d16522b845798a0d01c24b8c47494679662596c6da52e39652033444b8ae12c2a0d0c8bf8391170a2a7a857ca0d01c20334a338ae32c022b6c8ed88e911a60c0c30690af15c6580447488970dfa21fc673863d25c6335c1c88a94a8cf2834a339643966656cc57a4d1f8686347ab18d46322923ea2a33ca0d28ce2c1cad98aeca8cf1c1443f8be38b362f42506c0e111fe4bcc50680e111fe03345f186030bc6165c978d16b0e021be40c581ab03c948e67a5887897c703845069239019a2f8c8b5c8ff0b2e327437c813125e12f8e0668be31a7323fc2cb87010df2062c0f28095012645ac69c4be391fe476c5cd8827088606b45f152398c1a0382506c0e111fe033475940e181c232f4b219631141a0e0c1c692392b4a5574a0f86510faa2b2c6b68ab4a47348e49714a0dac62283496f8ccf15bd2836070964311d60334673889711ae10444699467027e18ec2b986071419590eb218cbd01c159be5748ad5164a104c7f2564390fe590ab36d1a11529590eb1891b9163a2c845788b61159558c60708b9b104e239ca8888d7197a554421e95ecaaa3004c00b8cfb005a01bc29f81610c6903860709551063f2c9458e8b1f063e2c9aaa8d55101c235d2aa8c0e12aa22ba45a2965d16c558ae3768b0aaaa321fc07096010ca248e675f95508dcf184c02591df24d6142a070c0e10dce2c944ff8a3d14ea2b7c5938af1083221fc7f58aca97eb2bf4b3d8ad68dcf48e437386070bc6178431a863118b612945fa55abaaba58aa91cc0e124722ba45a2943b21022bea91cc87f01c246e6328959e90cb2bf44f08ad681c31b9c43f80e1071a0e3cb308865164a2c74ad58ade90cb219430385e317b7286c31a4865acda1944b3740e190fe21940708b1d163e2c04b2191b881c321940668901112e17ac43f80e115c62cdc594955d159e2c1419e859b23912196066890117b50386066887f1112339c07095852b4e19449ae87050dd9038648088970c2648e467380e103032c3466b8aa881c303846088ada81c3337c67340c18182060407046e7ac62240431e88650dcd4bee6608ce690cb58c4432888d0bc2178c83a84cf2522375a6abc76b25452196b18890111b618f40668d5710fe223c8ef968925f6404c02591770a0e163443284e10522007411a4d57acf218f46ab567d867a468297dd68525f62b52b3dd1a1155158c6b408ce710fe59f406688970c7a58c4b3d9689ab3e2ba2b3dd013072259ecb43cb4519822bf2b3ec63d2c56181cb3e508b968a2beca82908aacfb339c43f863d2cfa5a1cb18d63116495a1e7319685ab3e2c2c6af8aa6ad03339c43f80cd2d020e341c7901325565a0eb1b8a94ad0321fc44b967306625984b3ec6072cfa2b6c575967f98222b7ab3ec87f202559ee214959f154e2becb3bcfe515a9355eb3b85eb0c26355ab3bd6771689355eb3d8b0b2876355ab3dcbff18fa2bb2b3cd67915b558ae571962b166d59e65758c7515b159de5ff8afcaceb2c7459392ff156959ceb3896730ce959c62a69670ace706440c58488ace31514438566dacda2c2ab37d01328b62b0c6648a94acdb4bac8dc8b2eacd72bcc8888aaeaccf2c0c5639111156156263e18accaa9b2b345558e2515890336066887b2a99))))) (q (q (q (ReplayFast.packedGroup 6 0x178c1c88ff9099e03fc89a8eef064e093c29351338ca244cc6658af2a2671944665913297fb3bbc0828bfcae17228444f87cb283d5306a60863aae130c9c147570786760f7443c96b71141290e96e8a42a2672a7c8998acc97eb2fd456b5705981e51ec46256f98472082414556f38bc2178cb7984d32df15bde4ff8a3d14ea2bc459292bb1595556617c82ff077551e628485070a861662486c90d2dae2434b7b887d10fe5834809966128f22ab2486d6f701c219dc43f890d2ab253cab81c3771eb654daa79caeb22d253cc593570195be2bc454e8acb078e32fab7fc963043d5566aac8ed52a6e231a486ce6310f62432b7ec7c317462eb414b91ad10f15bee044938cadef3044303887b10fa1cd418f96f7199e35f2b7cca1b252318ec9488634adef21ec4868c111cc621fc67396ef0cee10345a28bf586762fd2b77c5e320ea540cb7750078bf6401ab7ac7c31c495b76ac48ad0881b1034b6e56f38bc2178c2528a1b0c755bc61688236addf178c83a8ff902095b2e17b828e881f0b5420756c5960e5ae6ad38cdb161530466088b0110f62c2c43e92dd160558c624b8c1e982321fcb1896b910f6240441b888916e23044b1295112d8a5b0c87791530ca2357cb5796ca982321f443d8c112dd72c7c59492dd166d304643e859b2dd6166c7a58c111ad22b5ab5cc87f2d715bb618f85ed2aba3512b74cb312cb634cab5cc87d2c6222245b896b911d610e446b88d50d6e20c417e887b0b365ba458f96eb9f3e2b2ab74c735087232f41dd83c50ca2229ab73cd59154d5ae643e887b0e6a0c7c66796b9166d5b96a3286e6adc712bc7904d7d968a41e46be56e196522bcc55b94fd8ede53f2b6bd6d716715b7e6008b30adbb11844634d7d966e2cbc6be8abeadb70be414456d9a4ea01cc0ab8730adaf2cfca528ac0a1631a04342893b124626cc90c87bb0f6a07f485856d587b2425ab69d167054d5b4620d830d08b955e62619578ad9f24944958047042a09cab66c0f71ae55b2e5518c1911ce5444b61923ead93106c74056c782ae0f0ab62cad11832239ca88905d2d871ae4b60c44111ad58c643e9630ad7f194c0e586daad7b071c36f50fda1fa2972b5dc30d107d598e21f93a70882005cb3156b9acba2d14a1d88c0ad6712fc280567b8cba0d5ab18c87b19ce3d2cb18543f964e50fc5a25631ac6248345855631ac62569c6608aecac63166c0f4c33b247106260f481892cb13fe6049815d0c6a18ec29f8eb911b60f047fc851cac27122417a84829bf737ec5814ffdaa7a2bca5b8d61316e22d0c57394291da92dc6b1896131ffa2b4c4428883165a59ec173c8ef05ce5444701828116e159ee5a08b2323fe2cea173c8ef05ce235ab18d6131ffa58c4573564385220a34179825cac632be45918ad3110659ec5a056139ffa339a2e7c5cf0e9953ee8f58f46a92f5294557540b971e2dda978d2bd281544ae5db8d170a293ff64798b350e1a525c479d64311e63ff4895870d15c544ae35186a122561c3459c89030c1a55c44178e31871a38c2895c6a30cee1c3459c958311893ff67fe8b050dda2b8a5d7c79d175d3ff6b2188f30d461a8435286771ffa2bac85e912b2ae24bc2895caeb10f644ac978cc7315c944ae56c8ae919261f045af4ffd90f63ff284cc60d22553ff619e964311e63ff435086a30cee426448196b32c624bc4a7d8e630f2a584aa7dc7a129f54bc6481920125e253ee1e9833d069a20bca7d5631867a58c443c56b3a13255c6b57879b0c1a165c68794c5809a4a0a84cc6ed161a42045764c9391fe1e6c2cb8c9291e723cc43e8f4a9cf724041c683311d5e1b1c0dd8e7a91e723cc5718b1f205a21ec59b48f3ac8619dc4799571213253145868c73160d531637694c4a13355c484c8ae510f62ba4ac28cdaa13355c443d96b31642426459256b3a05a32f2ab8c87b2ae22b6c56f95851abe2a54b57c38f0c2646baab8c87b0dda55c45855625887628be4738b7091e723ccb57908a91e7590c479834d2d66404c51794658c26012c3d08f050d8e06e40d78e50945f0d345179465100a5892b5bc5b106b123ceb5788f3211553161a692eb2989422e43d8ae891e7590cb578677069a5acc809908b2d6e23cc73156b795f642045a2508b90f6422c59256b3997a5abe44c96b32d5d5ad67f68d20ad673cfc2cd9570ad63151c2cc56af95b2561466056ad8b4a21e2b55c8992bd95aa66b987470bad5a9e30781d90df95a962b285571085525ea4b8ae6a88f165c30794469897164c62556a381ae194c2de56a19e3a5a745bd8fb12d3f035c2de569d8fb2086c5d6564381c22b9c1a696429d931dac764492d902e24b2856c711215949ce8679272a55b1f0c95651dda3ba08d27f9c8fd1fe552963b794a4a6f716749bd51a9868246a29fec37701f203dc9fe4f41a49a3d02831cf2f20c53f26b078fc89c97300c7254f57902a3d5a764d24d1d9145660519158a67b35ec99e4a538ee2294a8cac8bd2329494e05092529e6b00ec79a43e7864a0f9a8eeca3323b93fce4418ff2946f493451b4e658ece39921dcc9ef07710c6e050831aa35b009c8d643fd89ba0ff26c1c4351b0527e600b89f88dd323c437452f392024bca291cfbd0a455a6e3b491d0848f1c44123518f802e463aafdc76b2bf54fa638693e8a42717ec90952e98c7e) (ReplayFast.packedGroup 6 0x477c769c4db16b1224e37380e11afa3ce43c580e110f6236c43e87350c7a34e4301875710660bdc77a82fd07760fbc11b8893113a3b4a79cc0e110f65144ae1878b09a234e2774c38d04a60c9414446e79afa03843738631012e15cc12785170ade1e349b492950ec53b4ea1d96e716151b9e6be887b170e038431886350a1a0574a5d8ed32b86147443f95d100e221f411b91dd0f1a1fec37396151dd22edc5984ee9976e57fa769d6e129be0fc41dd460b812a137c2f085e90c160412736c017002a54aa448d3b30bc2224469c44a3894657426becd7d012e025443e80e10f161354055856d1cda21eca288ed3003a2e8465793389da7477c5ad4e6d9afa03843c5824f0c6127f604b809513fa18c2709c33b159935f6070887b10fe51447fc878b1afa3ae41dd94bb1a720a949254d7d81c21e2c006815710f621fc7fc9451297634e4b7084d100860eec25192f89a731d7c3ac83011065311e3c68e6c98234ec462348f39ea22c9a301c75b04aa0814a55934e8a472c0c5989421212911a63af8f7f0eb1093e2b9856f0eb10386291824f25c623a435191db01c210fc2208ce710fe21f465e82852a223f1c4ee846922d61f2c6b6960a850b093c65e887d10fe339c43d85230d4603848ed88e911a6464c971860d050a162c2b986f90e0218ec31e815f27ee576cb11860315ea2abc5798f5d15ed180e1ee8602850b110421f913500260a14b1184688c071cd44534469888210fc208905d272637c491f4285888210fc2088e12849f148c4448ce7049e23cc34f80e0849f21f443f887b0a460a1434f86030bc611a4127890320ea4bcca019135086a34e2127c523050a1a7c30185e310fa093c3cd90d4849f0a1429186030d3e41d42f18469226a365c267887d10fe339c43d824f08224fe417a96f3299e224e3d083911f0d093e34f85e308d244d4a28952b0ce23d2c1528ee9049e30446be96d72e0e54f2234c15d036e0032142c87d10f6148c142890308d219dc35086a50c1a55c44fc9279298a224c6c193690cbe1c0c0f1946688d30a14291890310fa21fc43d860d1c624bcca018d39086e10d423489f89a734da40069451077605740ab86710fe23b4a142c87d10fe21ec291930b11fe34e435086a50c1a1e6c2cb889725065bdc14283930262426479c92e0850b1e6cb7b82849a734c2c43e85230f3634e28b5c8ff0f3a45aa985c87b10fa339c98596db967e2bf45988b6116894c2eb8e930b1be9588e02595178722061aa67cdf52dad3ba677483bb07860b34a8b44698b161be438084690c7a078c44b87650e6a533c8a354c5920618347189201298949e62c886f126d2595cb2c80729da728cc039940124f2563c76989f8a8cf5bbc6fd8d5928ce2a9aa67d623299e37ec66b9466ac47588c59b42858f36398c14296db10de21c417e840fa2f2103c1dd56f79da25bdc22457259d7e54f2b91c70d0f6d5c865a28b2f167a2bec9568abeae375c6c5a2571f802e00540098107285a007aa9ed53d15e95c7675f8afaae372bec20f91449da7162c26689fd1da5515ea2b8acead8f5b1c25157198b1e1a84437832f08da4b8437f571785260c12b8ac41f06c90cce19982c3059a0eeab89c2d304695c46b2a8072ae1f4b84a6f570d8126025c17e8f7f07860eec145815709455bde17a886eaddf2c346ac8aa8adc32e1c15282a129be023ab6dc10727264ea491f8ccd20b959865708ae315d62b948a48ae8acaf0c84b294dfb9bf62c12a33caa11546452454f530ba8f64d1420f930a9ffb3ff457a530ba2922bca8f1c02f08b53afe2308c7898231cd4b708b2a8a4730440c486b301c2464c43d887f0a462ff447386072a12235a291c6b30c0e148a5fec0951ff10626608818917fa038443f887d0c0e3afc687966129f2404c55692ff15c13afe43e887f10f619dc18f957d15d62cfc5a286511d7d46be10c8f98a28f2b3c56b8ad526162b325fec189182222248d7887b0c0e5b6c35886b510fe21f4a3389012d5e1e6c026914717fa0054152843506520eec9b483f123c639f28a3c6b50d62006c0af8013215639442ef9146a8cf519c39a8ccf2cad5b6e608860710f646bc0c488892de617842f196af020221f426984cf2a0644d439a958f086a0a941dd83c5113e595e59b8b4526ba4bfc55f560d9406290453c8b7c8fef15343fb552b808600fc2f451e3846e3bd28d7c87f1822062443d838d10fa478c35886b50c0e1e848d7867113f210d4192952b2c1a0a941278ee8ac1b2ff40af9167078608d4b6d552b80963e341478a3304024d241dd546998262cc28f1c87d1822062443d838d0c0e1e8483a91af0bc61b9c50d800d086e10d44fc5147818a0fcc072511795aa0cec88b8ad4a2670974147490d812a024c0ae808d04660a9c29f91e28313062443d8ce710fe21f4486946920265834b308ad90e0a5c1a486cc110312038433b887f10f644cc975887d0d6a1ac448683912bda2d14a8290ef06ea0c9c11c8526a2673b74a0d418990f621f443f81891afa519c521c65114853946b2b83c097eb21c443382f7066506264868c1110fe394443d8b452dde2fd435886b50311394643e8c11121a21fc43d96ef0cee1ac435a81892dee44cca9541898c0e21fc1c8804b2bf20c9c0c485271ca204f417c80ff228e038ab77c87b0c0e21fcb7790750bc2)) (q (ReplayFast.packedGroup 6 0x35462be8d50ae7f332c594573d91de235aa8ac6b70d725ce421f8e5102be0ef41dd862f2a2a0a9ab9dc32d05220b4c4355739802a0a949d383baae6f2bd46338b36ae6b2b3c1e98b368ae315c41de57338d662832b98c15b25215cbe04a96d2ae5b2cf43b98b2eae570cac23f827705ad5ca655e911115a55c9e59e8abf1aa62bea90bc09503664a4431d801d094a485ab8ec82b1c865c3e469843b122157f639a96fb173e57f2b7dcb3d176e2cbab7bc8ef24bd5bce3e1883cade32cb43e58b40adcf094c7a256d789a214026ebcdd70a3a4a440378c5aada723740d992910c765b2e2528758941b20a45064b9b903e2e6ab63c6b70d72005ab3bc013002e00f2b33c013002e007a684cd092179594eb7d8f7f2d954196a44844301164192b11c41315d22bec5929677154d570e35b8c36a6171e14985557191d61ae4931553d849e1294234519b95b6516c8cd8a94aa3b010c020808f10661d72a6fcf0715c9368e11b8da3299f1ae4a62c441286552ee0ae94b1888234ea985c81f269d368e070878b046e368c35b80e10c064c2c009843f28cd180e00a93a71056180aa55c43f26d94c2e11b8da30d6e038492580171121492e415808f232713443ac4da39d7208dc07091dd1b461e2c8c94da381c208dc8ee801902be2e1c009863b1052145c6f98da2a3bb10fc721519381c2464c11b8015105202aa8c9c23701c243d644890f51afa390c00b50f59052136c3ac4eb981c21e2c11b91db01c21a8c4748c37087e4e9c00b91dc89473adc75c951c881f2dfc75c425585f2314a11bc0e1081e095425182370d6a05740dd8785267219dc69d86030ff65abc46096ee9a77024c93c44e7996e0052251c40f01c209543c28901046e4ce423484a309ae1b1a251d3390946005492544a390460ca46568e7d0de2594a12ac23704aa06ec070919301260254419930a84ab21ec070878b01c208dc99c8d7d29763d447ea8469081e21fc25195d104aa0f0c1dd887d0c5a18bc9b487f12de20e34273828e8947038411b933921e9103e11b80e109461e1443d9339081e007465b80150d4a057474d887f1d723adc69d52e3883e2bea207c0e1046e128c207809325c5103e3c2887f267221ec6be840f1122004ca33cf5118a5103e3c293391afa006c00b92f910463d447ea88ff10fa103c43453398aea15e43ac44a390f6128a985c78b0c051b8e58394630ba5128e371823701c221fc8c9878b0946024c0dd88330c05128e6be80152ba20a94b6384a2a32703843c59192a5f31b1c9d98468a327464c371823701c234e497c80930d863d446be8c5327654be607086e3046e52ec971c15d037649e6b6983c2a4971a947da91dd802622428c9c0e10dc608dc35290f59afa11a4a5d8f5118a6492a7eac2f705e61d6a7a8c2f905fa1d6a371c0e1046e15e437143f1811e0234419878b269d0b366a9960a846f0fc40708237059a1e1447f88210b1e093c4378867059e4b843184f39961a2b5c6f88aa89deb599c5834ed382620132166c0e10f1603841f88237059a21f400e8447049e09443188caf0b163ce2166c0e107e208dc04b887b059a3d443bf87f100d23b4cae1815f0c7615cc77a4f5181c2093c31d815f0122136c3ac856d1b2f4804481860d0a1238c402642cd859a1e2c07042cd87e221ec070823710fe025c04a8447049e18c431d815f0122365c26d87590ada095c31e810919ce21f430685092c460b34b8d83dd28e22bb45fec70724190b3602588a12e3508de07082370f0a0b3400e8cb7002a1b9e0ae9290859b0fc407082370f0a07ac448970f059a1b9c1198e01094a4bba373c78501260a846be83ba859b038411b878507e207ac37388912e1e23fc16680611c79128e10082030eb632241dd423797fa0fc4070878b003a4a440ae801504aa0a94ae8887d10fe21ec69c8d7d0c060bdc1dd84a305a2240c11b838d051e13c444b44a3803a3adc28e86310c76198c0ae84a29b2f4ecc6cb4bfd81c21e2c0708d3903d6492a449cfd5166107ae0af81eb170d0fc60708bfd0f0a3d4465b83f1012a224a86ac75710d53ade0378eb69ff32c942f68b0a9ea303845fe878507e2208412787590c76136c87a43f197fa21ec1f880e10f0a3d426d1c8db0cea0a9c0c892a697fb21ec6d18bfd01c221f43c591df24d6038422382511e713e1e15183c09b472ff404b80e11b4615cc1278ef58ade52c26d1cbfd01c221ec318863b11b6055c0af807301223bd425c84db094d07ae0f58da29ea335f421b887f1ff12ff61f880e117fa10dc21a94ba97fb03843c5887b07e203846be887f17f935f6234808b173a1d6a644c3031065182e3ff8bb687e30fc407087851912182a449c8210155182e07087850c16224c43d945101c21e1444886e711b6243426884688c1703843c2860b112732dca1980148c1721eca2880e10f0a2244373860b094a08cc31d882302ae1d6c33a82f30a9a151443548918082010c3af46e78c6218d40ae8469094a010a305c87b11b603843c2875f0eb2208c7bf82a702ba21fc75c83be87e3038443d94510dce182c0708d7d0dce21fc43e8891001a0574a5d95d1054a09541dd83f1178608da448c0e110f61b9ca2888908dcf03846be887b28a21b9c449887d1dea3d443c584469ea300746578e5304a24da42a28f3989aa4ce277ac0e12b86) (q (ReplayFast.packedGroup 6 0x2c144fb8b01160e55845768b0328323d846c596f31f721f0c2578581107e131c18993aea817130c07c80f72d2e3a043ec821184221c9a725c17f1c962c8459592dd11062cf2725c20f16a21acc5a486771ac24254601859b2c063d2c7258b291cbb2f14261940a9c97083c5a886b3169219dc6b08c030b36580c7a58d0b095e392c6888c8399062b8a725c20f1e962d44359817f1692185c21f8a6311062cdc641cbc52815083e0bf888519061acc0bf820f15ce2cb4383956a990705fc3598b491906392c5838773110a2c0a725c6771c9639744428b2a9cbb20ac3bb8e5d1575392e3b287790ee622144158e4a99071acc5a4817f041e20ac33b9573160e2b9484a84bf2a8e0d0c6418374aae705fc10786b3169219dcb01957316022b6c5768f61110a28d41a68b032a1650643e18cc71a2e12bc8d6c343082630f443c837520a23bec68191acaae705fc10786770d662d2435c86b70b36425425f957315b20d0c43c870708d21e04579557382fe083c3598b490cee580c4428d61212a12fc2cd90f9180620aca6e8f612a2a4a3c1a1917f23ee55a61ba82392945545616c8ae12b9a1f0c6858d17095e55245568efb1baa085c07a9096a9bb2c7456f928f8e0e3442107c82b087e2354441891082ff1acc5a4817f041e2cec5918ad315f22dc4947942d26b62d42947c39d167619dc3598b092486166c16c86170ba60a54a16888116813f7626184c50b36456c1248cf913323a04b498fdc852b2cec59687c3166a1ff45428a0f2cfa20b468b800500be24cc4d98979053e5d4a107c17f251e2b44599833b041d07fe0ff8e8116aa0a54a6e420f8d661c34a31887883ff13149218cf901ee3a045aa81ff041e53767d88b7b23d61b62a47c70d2d094a3e30b86770d6605fc376948f0eda515c947548f8d6605fc5a486772c06523c4f591bb159e2b1cabc90e1188213145c78d60a91f19dc359861702fe1bb4a478aed285a2204585548f8d662d240bf86170cee1bb4b018c03212a3584a479309a6122bd2a47c6b3169219dc6b090951806580c984942d251f220459b50f3963e43ccab44f7d971e175271fc3072e2d1bb65a48b5128ce1bb49478ae48ddb580c7a586ed145227ac56591bb2b122b145618acf159a2b1c71f874b1f7255e47b083131a06585a376d6031e963df458186ed15c13df66638d0b291e28d456d8aed0cba0cf47be548f8b3643e46b095732d4603dc5b65467ac063d2c16c931f1492282c5909463160e2bdc5688b2b16665a3c78e8bc5105a523c495531fac063d2c98f8a2913d62b2c8dd9589158a2b3c5668ac71c7e1d2c7dc957921c23d842628d6106263634681892b01ea2dca98fd6031e9649a45018b03165242546b0930996ee43ce26290f2a4d31f0c685882d1a2e49342578b69160a2c04ab08aed1b165bcc7b08581125626842634b69998e084c3e1924d1a2e20b4685839d0b3643e484a8d610cba15c4b478b6d125603d449f89ab1fde0a7c40097528ae3166c68584af1a2e2c7c5cb8bc522565bcc5b4858482ff1acc415857102fe2b4c5738af9067a49a459683950472104c91552699e9a2c220bfc57110561acc35c86b702fe0e54045936d11022442725d269156d05fe0bf946315a22cac7928ae482ff19dc5a49603105659640bf8acd2612274e3838bd082ff0b64ba789d3140629045818ae115e62adc9218fcb1eea05fc84b8b959002457a4e9c707198e444495595f31e7d15c6415843f11aa2444440857116762b4c596911110565d3c55e4571887e1ae435b85710eca519a2b8c82b0d662d2416c86772c0615c45248a0b1642518c5838af715a22cac3718f1d2d4620b425f931f0c06552455d46038432392c2dc941c8ae319dc3598b492c0610fc41588d512222e54b2c86770d66194c21f882b0d721adc2b88603249602b462982f90eba12fc4e990952831274e2d785d329b915c633b86b30ca6193c415878f0ae250646858c810b363f342e98a41159a2adc96985bf01ce12fc8b896cf018e033c4e9815f0189274e77989d30ec6122c11c8b73041609b22b8c43f10562354254843f115a15c4b2a84eb2a29596658095b91cbb166c3c782531cba174a5cac43f0d721adc5ca94678c06519c92554dd946a2b1c5818b6d198d2e56415843f11aa24443598b4929ba12a433b878f2b721b642be8571972a22a445685712cb15dce2578efaab7356e458e57538f765d4c76c4b9596fe18b45ca565987fe5962bb8d2eb06ed5dbe08b8a58a397472c242576d91de234a2b7c56f0c755dae22088dcaed3094cbb3c04b05155d963c3802aa78f207c9e350fda1fa2982bb1c77715755d865978c45166d50565858aa7282a2b52b87d70f11b95d7e1cb828884f309e412b575d967a3b9c59b456f8ade129494856fb8e6a2274b7d575ba32e06cc46e4c85871632120b0c06f0a3202340b05655887e59523b0d6e10ec15d666c28ad4aeaf384c5948dad0ffa55e2b8fd0ef2e3e4172baacb3d15a20f4c5725735ae6a2b8a0e2c1c5212d5d4e2ad9218a80b1cd444e9404aea314d429786d8ae9f1e3c934574d95d23cfc56a574b8e0e2cbaba4c2930f795d1e568877315995c4659e8b37165e1ff4b795659acb25c42ba2c7fd16ee20fc15b932aae6f2cccb9b8ae2ad5b1c3cb565743883a2e2aba0c9111a5d0a4619682290521) (ReplayFast.packedGroup 6 0x36429783df1e851dd635c86b70eea42f41a186b90d6e1acc9c98f79a3ee1c1c72ec8811f8d1dd635c86b72d8e004c00a80431c0600f472e801f0eea041c4728881110610e47e3905d11aa1dcc3e187070ff620f48db8d0b1def15f4b0584a90f1e141272ec089002a004c02193c68eeb1ae435b86b3272619dc2f68d6101f23d84b638013002a010c4d680330eea1fec4408fc70ee61f0c68b96f31c4a20fc2c083131e811dd66b080f7002a4d3c9e887651f8e331c68b8d0b213a1e3c77d960a821b19442cd8e211a8a42546b090f90db21b6c2aa810c86c300ec58f84c50986403a0bfcaad28e64692034c17f00d20384475925e80d305fc35980690eea2dc41b0893985ce50ba3bac0690d662d240bf843b0cee1dd4580893919ea209c477832900562c2c434886f0f8215f472e49398d661dd45808069160a05fc22682d90c2e2c1cab0876d2d722ddc4408b0328321f0c66396f3095e20fcb9182610562160427f912a8eeb1acc0348b4902fe10ec16c86770eea33d441388ef065200ac434886f0f8215f42cd844d1806358487c90952c063bdc72e8b1f12723c6277bc59b166e2c9426286d90dbe351c07c86531a6d397644f86df078a3de23bac6b300d22d240bf844d05b219dc3ba8e5d14922c84ad28b3d16661c3477b8b510ee22aec7c4c59b1e32351445080c7078a0d449f68b529def166c7108d45178a358408686da9cbb314c65bc76d16ce2c7a629cd61212a580c5314b67a06e2cda531cc030b3643cc81b8b370e1a28be72e8b368eeb05fc359806911023d2c1b096650cee1acc5a48d612c0642542cd8c0302fe01a41b088811e962d443598b490947344457184c319050d86472843b07ea0eec17e88d480d31acc0bf96f724c201a4b624327895e1dd477d92a285f30dfc1928253276d01a603486b3169205fcb7b86b90d6e1acc33b9095097e11a42cd92610f021cd412a889d2b0a4a3ca0f4255ae964dba034c17f24c25bdca17817f24c220acb7b86b3169210ec33b90952c0612fc7798069249609543ae40698cee425425f954918060e7422687650f021fc439a806905f25714667832685f33bcc5b2815f05f10c9e5908b25163a2ad466d8c65198e444468b944e83ff331c888944c82ff05fc41381ff01c228bc3c2930c83ff05fc35984a3005607fc1b0953315b62bb45828883158e4bac1e38413197e2e0c54c918d0096245491583272df10d8625186b303fe2dc45a4867714c6405cad58d612c06130c2628c030076166c16c870d10f202dc1b0936f0ca236cc36d88a12ea22d9c7108d45021b065c0868d3696cf19447b0968b126e0f7c495436195e22b7c592836125e20d2496786591ded298e33b817f0d662d2425181ff16e2220c2cd88372c0618bc38689e116ce22045314b6795b23cfc5624a63a12a130c262859b21f2300c16c8a63201e2b0a531cf610e1a3cfc6298ae093c32b2c79f8ade8c5f2b3c571833d110248e20ffc17f209a07fc108cb2315f22d044f08ad3110a4b7459641ff82fe413421f84a30d66185c0ff8b0514da2bb4ad38b0b0e1a330456388850c5e2c0a0ffc17f209a1acc2518b490cee185c0ff8885087e166c7a582d9180642546b090f92c06084453184c52c0618bc5798b1d283e4b3c6d988a12d165d441ef960c94c75574b9f42119e960b6457d8b37164a2cbc7b087691a2e1da426280f701f22d547408b7b0f9e0842317c76914c507fe33b817f106e1acc5a484a3209a166c16c8c03212a358487c96030c5e07fc3288db30db21b6cba885550b0e065c5b341ff89461acc0bf904d0cee20dc5a48c03212a166c87c96030c5e358416c8ad515f62cdc3869243098a130c65b80f701f22e3c0ff4cb7898613141a0833f1d022dccb4581c7136a193c8244c538ed2345c416805f16f626ec5aa85872d7918be2cd8b1f15962bc459284c316be3c646bb87d30fa20d0419f8b6e89471acc5a4817f0d721adc33b862f0efa32dc6be846919ea12fc442924b0946405a317c6b302fe19dc7c488832eca32dc925862f18a64a66af68b2e98a72d244138c52a02f4254a994c5398a612fc7784c53a12a2bb456d8edf161518be413843f02be314c1de82f124ea164c43580610a824a6217cc08f0ec6129c17c862f07853e260bf86b90d6e1accbb28cb72496128c7c492eb202e55cc5668b1d205a2cbc9a68cf4aae755cc7a68aecaae73d34b2c8ac6a02f4bac56d8f4d15c13e2665b832704a63e24bb48397276d3e264138a33046a0c1416988cf10d1128e00d843f02be33d42518e5082ff1acc0bf8da310fa3e2480b54238e0e508c5724f898d6605fc070887d2c2e368c43f96850eca55cc4158f88ad0b2b84ab987751559585e0bf887d1b461accb0b9017a8c62b9443f8b2b0e0e405ab0bc17f1b460384359887f2c2d59f615e83eaacb33c2c558561790561e2cb0b95731f134bac7c484132cb22b1c8418ab0acb3104c2cd88790e0e1d6c56682392455585e5618ae10e0e1f0cab992ab0e4d55ce415820e9f1359ac562420f84a63e220bfc20f02fe22145918b2d25ba220c5a0556b8b42167c801891b1346131c2c086d90576193c497420f841e22140bf40ef89861ff42cd90f9180621e41a5834916e63a044a1899901de0364b4985be9c97169c43b974327f9083e359820f169219dc5a896031c96)))) (q (q (ReplayFast.packedGroup 6 0x1dc459e95a515764f247c48af6a793185c03480ef094641245318b670eda2cf4ad293b799824e964428ad0a6132c7c3b68b2094c7185c03480ef094610fc82487170b8a2d2416c8b672612492c5b38c030b360e745318a81167a569478c930b9142351444e91e706a21f449af4a638b361c345e287fd1b1655e4531524b964a2c843e28b9724965c8c1e2829307754c260778069087e11349c84a638b3643e46019101234a298c2ea524b964a31945904b67963e2d9c59950498b8a2d2416c8b512dd6490c824844d0ddb1bb459e92dd16551bb660187fd16ee40dc3768b2ea09310fc9c8500f904e23725a3c5d706e21d3235cc685168d128e07785c500d2390c8ee882b08760bfc1ca83ababda0952077c8810756171480780691ef60d842e28b490756403c0348f7b16a203bc7a5859b0b8a2dc487c8c0305b2412435c8bc50ffa362c5bb91012af21bb48d284a30ba941266888adea01f01a41d58f7b01de166c2e28b4905b2185c1fd8f7d15ea2bc45348a3113e62be457b900f0eda1c343fe8717178a362cabc9309234a3582807c5c516922d442b84f7d887e320e47288d68ae33d2c2cd8295178a15c42cd90f918061ff45bb957922021bb48d285d51c260dcc9fe46eda202331c3e18d1703de20fc13082b7062e2de44be968f12ca08722b8cf4b0ae10a562cd90f918063d2c53e8b29159e403c5b440ef8b8a0eac14a80ef06c32b94599870d286d03be2e28b4907560a545b886ed06c21c5c16c8f7d1906166c87c8c030eda1c343fe936b1b162f14abc9101234a17547b080ee990717145a483ab0b362dc487c8c030eda1c5c16c8a650e1a1ff45e29579234a320c2ea4f7d8b360b645038a7d148a2b8c5cac4130686382c1bb887901ee03e43898715122e25b45aa824d0b022e521b0cb1f0b8a2dc4590876d15be29d44ff83611b152dfe601904916a91bb62e283ab052a3d2cb32859b0b8a2d241d5829516e22d447a58617089a3df45e290f918060b646c587fd2202492c376834d24f61a14042892312d226cc5bf8ae12b9a1f0cba2527b8ffa44046c58b7718061aca376c5c516922d443fe91010b363d2c5e290f918060b64376868512462d544d98b7f15c25a84561524b86c22b7a7bec59b0d7352545714295875617145a482d900d2185c7be8b2307f62b4c4408b3516762a145268a0f0b362d4459682950d0a1a04b508b54852b0e742cd82950ba50fee1fd86b8852b2d44b518294a34b1a144918b55133e5a4ca6b86cf05763ec27bec881087e11342e283ab16920b6430b8b51234a1fec17e927b1efa41367a58c030b3643e4807874b2af21d245e292430d0a492c5408b2b15a224ec790904ca4971a142cd90f9220202145aa893b12d244042e895790b3643e460194a51c8e3c849258fdd1599492e66396a12d220872921cf4b164215c62b88b1ca01f29f45948d17201d469621f806911b94136b479678a01f2c7c5948acf0d0a1a04416968f16f93df62e294669ef7209c5c84e4baaf2403a5bfc7fd1b1655e42e58cf310f20a74b08477fa3ea4f2235cc7612caa2dfa359c4c3098a392c7be43ab8b8a2d2416c80691c864774415926105fe166c1ca83ab15e62bc45348a3113e62b6457c83430d6612fc2e9928b0d0a1a0407b91128757171441580691c860bfc04991dd1c0637445a486b90efe0eac5738b3b0d021a1416c8a4d150a2d5441582ff072a2cb42088a4d141e166c78e904887571a04342882b05fe0e5420882d90c2e3dec05683aaa09347a482643ab8d021a142cd8c0321f247a4b07893116aa24dc4ac814f20920d0c78382af1a3e463449542af8792116415783aaa31b24c44a4805d0c9e16f480480d903de2452826d60f1b1a2dec1e48458a0932b9457087731e3a3fa45bd96910fb21c9a7bdc09710560bfc1ca84110e7a0b64049808f0ec635f40f684bf0eca5d3c9458c2d006e166c07b80f123d2583c0428b55127625c449480471ef63c1c12693a51f6240227bdd60f15c22ab478e93a516f5380e00d86b70ec51dfe35c80691c860bfc6e8882b23ba0e543bf8e4323ba2b9c1a1882b05fe0e547a68b2c8eff17145a4882b0b8a300c84a9567097e1d74a5187652cca425425f8d611ec2166c87c93232a291ae62cd806923ba390c17f882b072a537235bc4a519f51acea51887880d31adc35c80692d8e004c00a86b301c24c2c00f877f21de58a466d477f90f61aca3bac77f08d11ace35c86b700d20054b63801322a61acc9c986771c061dd482690ef2c52277400a8013008626b44cb8033007a3dec823801f00564122879c3452ea23d1a824c5ed0b3616ec2548f670a09411e2f6859b0eda16ec84e97511a8a358484a8d47208e1b6c07c84c502e234dc82482471e8d3dee4ee85ed002a004c02189ad132e00cc2cd803d0b7a36cc6b09095208e3d8436c968b09524274ba884c50afa14143b2802b003e41247a384b3048e3dea826c0690d6e1ae43ba89dd1c06454c35b86b90d664e4c2f680152d8e004c4d689970066166c33b888320ba0cecb518d6101f22204b3c8fc6a09303dc26284c301f22e2c3b685ed0b361c1478e940b10124b523bac0690d6e1ae48a980152d8e004c02180890eea43bcb148bb9278e007a5dcc013002a010c0448d9117723f1a7a1c5ed0b36357466085bd1c4236cc45090470db2) (ReplayFast.packedGroup 6 0x7c3e18d0b1c4a1dcc77b883c81df025c07780e100d2390c049878b1af913de6678afa82531adc56f40ef82522c8c0778b4109ee0b9c2d9d037167513de0948af901de2c8c5a0865100d213dc21f8bff15cd13de46b88dd104e2442077c06901de10ec64140ef825213dc5738af9082601a47bd80ef16122c8c04980970b66298c6eb85e30c122a947f2888515a516ce59d8093012e16cc59a8b5114c6375c8d18bce94c7006ca8745b38126025c80744f780d2477409480ef166a2c247bd8c5287470d0c78b412b8bf22b7a094c5b3074601a453180cd104e03bc094812b1c760bd46518097231a104416c95ab1c060bfc6548e5b25e21f04435834317063c5c5788aaf0ca2567c116873b09ee0a2a78bc3cd271d396e06694d106860ddc0738bcf0bc613c4304828f051608b41cb4e0395be27bc5168a6515d2561456c92cf113a1c3461e87c10fa21f4c4358921126624ac2be895112f21b8436c81c7039e24dc07d88110aba571c1bd4ca980d232a47a595ab2bda2a245098b2f06861da443c925106ee039c5e785e3097e18243a48aa7102203b49ab4ca9abda2ba2531c06901de0e8c094812b0b66209c71d82ff012e024c70146b7964a2bc476f8b1c8b670e8c09480692e3a0fec077812b2e1e0bdc04b80931efe1fecba080cd0b662c8459e8b3314c61c348168ad117aa3c0455d45b3874604a4034971d07f603bc0959741089a5c3c04b87fb231a0b645b3876d220216cc35b80ad2a062f3c25f94d30e9e1d245fd90dd00721c3ca5a46b7825201a404b83a301de04ac049970f19f61adc9488e5b00591ade034950e8b6744044ff8b25219e319466d8d9d294a0f5c85843fb95be2ba481b8ae482575b146519532825301a47bd8069012e0e8c1fd90191a5e239416c8093025229245058b2116662b9457b95470e1a0d0c5c1887929be0ddc12480e71f362f3c2f1897b02564a4409f8609055e2a8c18c8fe082530e8c1fd90190252050e4408b5082532204094412b80361ada094c0691a5e239404b80cd05b2024c30b8f4b24f64d9471d841105fe0bd40a187fd1b1612fc6548bcf0bc21434a818105176e04a4095828f2b61050e5038a7d148a2c7c57a8b291e2e0d0c61e8cc71a16345c400887906ea41440f784af0b6616bc7cd891b1256050c0e683cb02f94d960348d2f11ca025c93d8f4b019a024c30b87fb26ca3c5c6c584bf19522f3c2f0850d2a0604145db81290256594cad84f17940e291458f8b29068630f466396f31a16345c5db837503de16042578f16a6cb56bc6c584bf195214345db917ea4f7024c04b8ae31b1612fc5e79503266d49a656f841315e146362f595070bc6133c6eb40659b160ddc25f8064a0330fec1d18093012e01a4807ce4310560bfc701ce030947375c26b8bce87f70e8c0778069160e2b6c1fd8b05160e1db43869561146a27dc30b83431c8e30f443c859f123626bc44084a29efb27dc51a9003134629b4144828b070a011454c9019092e55aa251cb07160a1db4ab08b032b6a5bcc2a9912a87f72b6c51a8a6d13ee024c04b8e431056498420882ff15da380c1a183952a162c0c3b987c3198e342c82884b1095e3c1c9488d03027e4f4c1d783cb12550e8e034843f201e10fc07783a32d8a01a4a288093012e0fec59e95a511420f14b9c84a294c7566c59543fb9efa0e8c034843f01de0fecb6288d7122238ec17b809701263dfc3fd945123ba298c3b69451206e362ca3084bf110a2f3c2f0810502520e2c092828708fe08241e2975894c71db47a58a629efb0fec21f80690746477416c89ff14ea2c945909309172e1c3446b8f01122211347be88851596336c6bb919f1b3a42c632c8b789efb2c94acd8b1c87f710fc03483a323ba03bc5828e3b104e2d9a1d1c3a300d23dec1fd8c53910210fc71d87fb012e01a40f591dd01263d2c5a88a6287f701a41fd8f7d01de47747bd83a318a60b6430b8a6d146a2b1c5768b072ac20cec918965f211f1db438685f90f865bcc69092690d9e3fb2629c06923ba024c04b8b0116424c245cb870d03d6298e3a484bf266d0e8e03483fb23ba3dec7be843f01de2c1458f8af5159e38ec3fd82d9067648c444083a28947543c04743a386762ccc5228a7d140e2d445948cc71a1620b4b798fb916da24ac2c09365212d03be03485c501de128c1d18b71087e403ca1743a38b8a128c0778b4900d2185c531859b0746328cad58c53202e481c65195ab106e0b644f78a2d14ca2b64328870d2791405e2cd920715bd314e2cd85c505b22a245098a51164a2ba457d83430826347c70583770d7247a412480f71d02405c3408937126246344ac892b20a60aba1d1c06901de128c53183a30b8a2d245b3871705b25c3c3fd8c5306c2166c38690370f8a3c64632908f15bd314e59e8a8914262944592876d18a61a04abc91a48ddb1c349b743a380d2298c2e280ef0746328c1d543a38946298c2e280ef1692185c5a88d750b363d2c39a88790dda524c44e95a52b0a507c3fe83a317451bb62cd8f4b10f21cd487c8c0305b22cf45448b2515d243ac37687fd069642c493d4a6380d210fc8078a62a7933d0c8fb86810d0a0d1c1a28b55122e228496784ab07be487a824cd17105a5a3c5bd4f899806479c49582c1057a1c9a531c0ef00d217142518b490c2e41245318b670eda)) (q (ReplayFast.packedGroup 6 0x268c4d984c9225642544018685127518be47096c329a9050e18481432c4e2cd42b88b08852b20c4bb5904a82870a5418480ef00d2050c4fb8a6d146a2c1c5768b0511061c34563833b246218bc56d88810826382c79f8b03240a09243b48d171a3118be47096c317264e4a0a1c309028618bc386888317c518be2cd88830c5d054680b8b1e828701a40778309052a3bd45a48ecf006205443b48143110202d45c9966297231d441ba84c31e410546458859b0d72300cb3a815114d2220c4408b55158a412457941519162166c35c8c0317223104abc8151110602d420889c32c1e0cec9fe4151873a185c5408b55171e2e2c4aa81511efb220c5684151ad1e05448d44b918ff62e442cd86b918061c34540907b068e0d147408b469deb2ccc47096c317262772767c8830e3122c626288b0852b20dc1848b4900d2185c14a80cd1d9e27dc51a8b0115b62bb4ab08b05291e0d0c209876d0e1a2b1c5c1943d1e32167c7238d8b16ee5bf480182391606268c1168f7d060e21142c084c69d9f20dc2cd8ef50eda4c245038a7d148a2b8c57a95af1d9d3bd67018c531dea3f2e3fe91010b361c345e2957916ee300c35c824b171e2d546b08965234a1f0c66396a12e893bd66018e030b3629f45718af5172a56bc1a180831dea48e47d5c885159d314e58f870d18a50a5641b8309169203bc0348295160a1db45bb823904963f2c2a88fab11062b1a7eec76d1b1620dc58194190f86331c2579745098e26364c689689f572bb441b9561160a1db45808df91c8e1c347808ab1146a29b44fb80ef00d2185c19d9231211e3f7c7d58b029f9720c4bb593929f57064c0e3841d19d64e4c67b830701da069454c86db0c7a1e64bb38b870446287a6fcc313217d0a56441888105292da63d291f68e332c7c56585718e1a483214acb49106e0c2430b8b51052a2bd42b88f7915e50a560188617106e490c640889901de01a438c855116d20a548808df91652384c5668d8b2af22ddc20d8b8f1fb937e641b87c3107e0c34826931e852b0bb43fe829496d33d2cb0797572c1e47a41ce8cc71a2e37e4828807f0d0a2da47e44719906e20c4bb5859b1f8e277482e86b9105a1ff4b4787189ef31ff412592d4861303bc034830911ca235c61b8439087a3d3e9c990bd06863de27a6c6851ac2065c36f4ef790524d9a018c03b006e00c451a4ef5ac1e0cf41e38fcb1ad6591c79f835901620c34389871516ad2dfe49b8b7301ee4602301c013002a1e0487a430991020c220a0c3c7122a420c0a083ac86130c240348dd10c0621265838ae5115a2caa301c30900d2283439e8b4901de180c5078a4d150a2c8c8258b0915f22cb457381930b361c1c3e18f1d0686104c1bb884901ee1edc3da829b053a2a1c5bf88b18d024252301c30900d2374430148498686104c2cd8e8d204e2dfa301c60315da2bcc4568ad88c0703bc0348a0d1162064c424834d0e7a2d2430b86030ff63bdc5818ae114f2290458e8a0322fe3bd277bc7730e0e1f0c6638d0b2de644047018c53107e38942c082b7061a24ec49189671366087490c81f10f75180e0778069141a22c430188dc9deb166c767d1e906860ddc1ba8b9523ee03dc14d82450e263eac1d9460381de01a43014df9998e41443b987c3249a345cb07859b23d21c645bd8803204e2d52629cb0126462b7a458d393217a3f1c456c3431e9921260348a0d0e7a03bc9758df9115a1fec45881931092314c77a8aec98a748c462992052c1e3b3a424d2eb1bf22b1c5658ac5158656245148a612e8e166c4244ef595e63d3c56c4ecf9d9e3bdc3b98b0315c2290477a4ef79c061c645818ae11deb166cb23830d17291c663e196f30e3220fa767cb0115be3d3c58e4c53a4d245fc3b98c531c0700ec01b8c61a51628d2629c7c32de620b441f82df212d22c69c990bd1f8e3d3c82e48ad81de01a446e84430c07180c90b4849a3c22e52301c78f2e5d0c264408c53088201a46e880ef061220a419cc0130d6d0c2607780691ba2314c2088441073a22645a48e0306722a045248a0b16422c1c59d8af716562aec45887070eee154468b91e906121ddc68b882d2456180c11f921e8673220c0348dd118a61104701884908223bd419c8b2d14822c745018af3156e384c566919d0132457c9158cf911590ce662984411c065ca40348c530882380c0778338915b08fc84b484980d2374462984411c0610441ce8899169221245408a4914162c845838b3b15ee518c5958abb0e0e1ddc68b91e9204e22b41a6830986122d6e3e790510e4d0c267e483eb06121162458c441274e599a456cb2b16762aec3bb8d1714922a0456894270676180c38d484998a611047018411190621245918af9165a200c3e18883157a0c545268a0f15a63d7c1ec83db26e92126441884891530a7c3de484980d2314c2208e0319062d24077841121fa56e419c8fc7160629045018af3156e384c566855123d233e4401809906ea08ec7ef43399d9e374419c88d30f86331c6858209095221243838b8702be22c431d83c10a1a5d22424c4d516b61d8c10288d3115222ac45682d70c6231844244ecf8882417472dd1112c15380e077878f015532a66418b3b2ec62caa641cecf22422af2629c88100d2237441481eb1ba203bca1986b790521fec8258107174a005c00a8fc72cee) (q (ReplayFast.packedGroup 6 0x33bc5564309a19e53fc93942af95be2ba457091ff15c90846121827080570d0c1bb80f7123a0ec44ac814f055d002e108802b001624e214bcb3d0eda3102108c00b052e08445808b0b15b640b456388851dc22c0a108c211052e002c0158b490c2e0fec34283088f733e34100825c8d0b166c41b844d18a6300c6d9865120de00c48f8889d11421f443e9817716f6017c4db89b30d0a1c3478c88b117c60cec90c8b5526be0a6c40987be8d0b19442cd894515c50c261848b3687f72d241fd859b293a1a14ad28a8113a22c82342d49d206e314a14bc02b001601a421c82972e7a5b1214bc0691692002c015821108720a5c3dc89f52e7a19443428b67910a536a4fac43900d25cf459047b99692002c0158211052e10e481b883724962c7a14bc43900d229445928b37052e5cf459e42978eda3f2a108c21100d200ac0a8800b16920a5c3dc8b072b4a518c5408b2115ca27465248a0b128b0d0c8fb87130e2a228444e90d90d720f543e883b08f732d241088297206e27fc51e8a7516022b7c38cc7c50686166c8fb889f0e261c541eb83d519b619641d88427246d0a5e1088069005605440058b4901de10e46ff945110520a5c1f7871922a6005c00a86510d3a007a14bc06902a20a5c5809037160d0a5e034843902a21a1414b469d802e2ee2342c6510b3616f4012898b113a00c4837833b1fda035c3e887d323ee17464978713220d0a5e07780692866454a108cb49001600ac585859b04220a5c5748343110a0eaa1d8c92f1256246c5bf80f722750eaeba58878852f01a40a880ef1bfe0fbc414871921dd08462cd8b2514a2284c544844d0c2e2b5419d968f0d720844574974d0e0e1c4c38a83ab0c9e0a5c07b80cf017a3e7467b429796e6246c4958957052e0f3c0a783b087575a3c7f68d4d16e6256ca7d9694842301a40a880ef087237fc414943321dd054640f976c8057002c01582108287237446b881f122100ae0058617028600aca998b49075656ac184870d02a22b641a194c282a3166c0a887b9240e28b2184d49b15d100ae0a18b4900160c24342802b01de22f430b85d113ee29b451a8b012b4e2c2c5768b050e1a30f445092cf113a0f141ef87c10fa224bc02f892b129e271c38c93930aa220944a289370d3a106c1258d5d01f60dea4a2c1c719d627d4370471982ba11041de45d19692002c1848143073a174457a8af115f61c343288a6913e64c2ca6145d193a21a1430b80310ba21c643dcc65120de166c2de86b91b66300c45092cf198222741ef87d11e8624bc02f8b7b0d02251c4d98b552432106c5b38b690e1a3eaa38cc8850e3117460188717073a01a430b8a89164a2cdc7058f89196e10442e8863d170e287c0f687b9049648ac4428ad48f731c5c0188a89164a1744386859b0d7222c46018b55128a25ac4b98fb10b7e48649548ba9110a1ee456a8741245517463868c030b3616f46a689450496204c3a8837b06ea130c2e880f721e525168f4859b0d7222c45aa89451de93e26386859b164a1ae44588a890062300c1ce80690c2e59d45aa896b12e632dc2088f8923e216fc31e8fb124322e1c50f92a903da1ef45d4cba9056611627c4d1e91162166c35c967516aa25143868ef59806166c8fb8c3d068a0cec74093fe93a327445cacaf115f64b7457949d1add63d2c60180311dea27443b48b1d14f2507c45093c9259e22741ef8b949e9b598c74f8fc693a3300c2cd8bc513a21ae43288f192cea4b744508c3d259e0d1453c83df20113bd60188c032dd63d2c2cd839d0d0a01a45448b25165e22c435c87691a2e59d45aa893720923e24705882511ba10448f484591f920adc3e787269c1703bc03490ef1a3352ec0ae801d252132de41288dc8d0b2a045248a0b16422c1c57b8b33167a56943868f4323ee1a043428347068a019c967889d07be3fec5cac7d1125e092c20d88131721050e184800b01de01a40a18a0d2a662e5440f88dd08860eac3be96d2972b2a045058b2115ee2cf4ad28ae508260f3492b8f428287050c034881f11ba11049a64b69987a1efc06c82db1fc12d9e5b482e1068e592422e49d1873a29d45928b1d259e1f2c6658d1525461c1c68b8ed916be214c61e97728c07207c9b3430980160c2465b800b2d722d240058309106e2d9c7018c030ffa362c7e584c5164a2bc419cc7c522b220f2184c00b106e2444034873d11a6235c3fd81432a660eac19c87650ef20c243018afb15b240b44428ac48c070c2438b80ef08221cf43018837206e2afc68f8343154e382c025823902824e341c28ad48c0740dc5744339969254cc60191010612380c1d587170b3620dc81b8ae915f64dbc5ca83430e261c5418696d123c244ec42286d70f8e03dc7a389d086132c9456f8c6715e1050e005891100d2234c61b80ef2d86180c19c400b81de01a4184814311ca2204767800b1a32234c46b843d1726554268ccf4b2cc9002e184806902863b3c5b888811e9623945a480ef106e4cc45a88d190aa2002c5368a35160a2c0ca0c8adb1fba331c7e28c3d16d9002e0778b49061201a40a188811e96239441b933116a23b3c5b88d190aa2185c0058f4b2bea3f2c629400b963e002c5714ecf91ca482a68cd39313ba454cafa8fca97c7161c7a6400b8b36291453e8a07165248e4685834b069212bc48b800b1236) (ReplayFast.packedGroup 6 0x23c4476862f00ca224445883a395ca551c1d148b18f8a5cdc386800b28225664286863d2b2d0e8e00586a315ca0e8c57b48aba9ca2b0a032cae915f62cf41a1841311222cdc3b680649123002c35190e28c5f002c47688f111c61a8c8ee8093028610fca2887f7097e223c71d87fb0c5e2ccc38687490eca2d443b88abb110a2bdc21f8e3b05ee2b441ee833b197e2a8c025970c8c5f002c47688e30d4647740498143087e51443fb84bf0c5e223e59b8b3d0eda362a3fbc00b0d462f3ca6485e08287002c47188f111da050c5a08b3b15f21f143fb888da57a2b9a3fbc1430b67002c4768b3b11c618bc5a041438286002c47188f111da1b2c2d982e785ce5274b9b859b0bde32043868f192cca0d0c3e2876d0ffa2b6441e8bc522b116ce00588e311da16cc583862f161516ce00586cb11da23c447181430fee1a8c3fd888d110a223ca2b859b1e3216cc19d8b80911f002c47186a30c2e1b2c47688f102861fdc3fd888d0bde0b6445e8a891426294459b8afb167a1db43868749098a221456a829719f24b24359488d96a2380c4469383265922362f78c811e96166c5448b3715f62cf459797112ec255e45e28d17145e16144da89b910bf3c848ad47f7887e002c35188dc8ec3166c2f791f70e1e1c441d88081246516ce00586a3113e16cc44e462f80161a8c66d8c650b6718f41e2876089ef20f4aca91588287002c47188f111da1a8c8ee882b1c86104417f83950e6a050c5738b41257a2be2235cadb160e319c576414382860b9e56d8b0715da319c58541438b36050c1a68735052a0b9c1a38343068a27bc5168a6515b22b8457295cd1b32364486686370cb25dccaaf42e785ce227a232c70715e50b9e17383cd1e462bca173cf2315c10a5657483430755050e39a92eb0756227ca72975528e22b645b08ac28253166c9aa968f1e3a22c435c8b7c81df075caef4069acda2b0a005c00b10fa002c0708da3028603bcab880690252235c469881f0ff606cc0d4c63b0a1a57f2094c00b11ce01a40a1926b23be1cd40779571012a368c07082e71bae4a440d4815b10fe223c4468e61026e04a414a92bd2c450b9e3c584d125d90a566678ae882b713dc57840ef82b6002c6d180e101de01a461b8161802e00540b0415b82b6002c6d180ef11d6110a0b0c013252233ec00981610a39056e00580e101de01a446e88290026005c00a878b1121050e43d800b82b62c8c2328b41052a002c0348143206e2cec1738b688287002c03480ef02b6412c4e88e3b164611945a08651052a2b9c2358b231682050c0a885b288d720c41738bff15f1119614a800b00d2119499a88d311ca2da2232c15b00d2002c077904b13a238ec05a883116761fec44c829526ba135c9ca9332852b11ac38b815b16460a545a0865108ca0b9c57c84a399824d62232c295001601a46ff84a3012a15cc2bb8464894701a46ff80ef121a20c2235c15b165a056c14a8ebd16810a560ad8b23001603bc034862f0529119631d815f266d0a5614a8bcf0bc211948258609115511960738ecf15f211040ae8101180a2a949098ad2852b1194269829488cb137c26e86e72095103e3f3886a82b71194034800b02b6103c99a88d316d223bc4fa8b7f179e17842f5846b019a182450d86350c7a236c3fb8885295e128a235c00b00d2103c232815b266a3c32232c0690016056c207933511a62da447789f50e6a2dfc999850d08ca35d4bae94db1dce5692232c15b0016103c034933511a62da45bf85e1179e039c71d846508d610444fa80950c124cdc50d932f003218d446d977106d63384118440f93ea056c04a800b00d22dfc42f800b00d2103c5bf8bcf01ce27d40ad8b871c76235c4128910970f10444428cf713852d663be8758881f27d40ad8095001601a45bf840f10bf10e4a289336881f002c0348b7f13ea477c0ad809516b2103c00c9336881f03bc0348091170e236c153885f081e4a9a5bfc00b09a6056a5b4d3352bd127d64fa815b001601a45c9809501de2da499a8d2f1ace38ea5b4c15b012a002c0348b6909a62f3c455d33714362e1c31d88ab0ae6572a5b4c15b0016182490d49f5801601a40ad84df179e570c4728095141a27d408288ab170d27d626f884b8c121782251caa7222e2b5410480d50e7612a42e142798bfa17e454e41eb82023f9a0adc00b00d203bc4a289d11c76235c13c883110aa212c47781eb019a128c8c6815b26662f7ca9c80e7020206c431a85050c7a0114a8f811713ea1cec44282092b3e445a4facb951ed6073c592415b80d2002c077894513a2128c46b8e3b04f220c447781eb109603343fd84bf13ea133c6eb92910bc6056c271860900861cec442822325d65344acf86512e0127d6ad58f4b0e921da494c4279801601a4077894513a2128c0a1939924d638ec0f589f516d24ccc5ef95390362375c31a801d0f02236c3fb875f0a0a09e439d4b6989ae002a4fac1eb00d2002c077894513a2128c0a193991c761fec26b933317be14340d886350c7a5bea4e8c1b7036615bc5e744a381de002c71d8069016a20c446b81eb128a128c26e8bdf036222ac31a4945802639b20f5c00b01de01a40f58d191cd92436005806901de07ac4e88e3b028625140ae92910c6a007446d890c93a311049d380172a55251689a8ba5179d24e6b3d85ba8d0b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0c32c90cd125e1adcb318d7d0eca1e0c166402b8056002c47888ed001a01943b083a315ee22444fa8af4874716cc00588ed0d460e8cbad89450c02486a1d1c5b3001623c447688990d465ccc4a289d1036238ec61587fb0de6565c28683a30f8a227cafe83dd110a22aa3b0c02b0b66002c03286a302be05744a2846b89a61fda015c02b001623c4476800d0ec211aa447cc67160d1d86006802b0ec2002c47885ef11da214e57b89f314622b6453487188ec300340158761001623b457283cd11e2227c57296652a8e0d0c81947618056002c47888ed001a226403286cb05ce1d8400588f10d4628323b0c00b11e21b2c2f783398f8a227c86683e1079a0f744f78a2d14ca42f4a2d88ab032607fc495833910021b8c3b9888515c11b8e9578e1510790ce63e28d8d126e200c8ac884283ff1f6c60a4141a59e17bc2cd892f0ec23c8443a84c3168d00ae0ff802b0aa2002c47888ed001a1b2c0a085ef0671050600681ff0056154400588f111da1b2c0a0833993ee2c14ab08aed160e1db419c4141801a07fc0158551001623c4476861702822bdc57a8a6913e61f14386876d0ffa1d242618cdb18ca3b9cb91865b0cb214541598f6e828307fc0a088528d371a6c3714853801623b4599870d001a47dc19d8ad1187a4b3c1ce888f110a214a34dd3290d35214e32c8a0b14922a0459988990e6a2d44595949326962eb42578ec910a5223e44c93b729b5050600687c5005615440ff8617219a227c1e283e11902336c32c81410ff623341dd82932a51050600586a30282104446e414180ca00ac04a800d19b618f4a898a1f03da1f1444f83dd00161b2c476855103fe19640188c8107c243341ce86172c1e2e54497896f02824564447888516a5223e41e88471baa1ff44018d8d049a03e41bd414199022ca45a887fd0282362a0ffc02b001a01940ff8829012a002c47685ef160e4d9c5818d0b0b6a36420ffc00b005620a42a88095073a23c4476800d00ca1b2c0ff89f714da2bb45838b95278507fe006800b11e223b40ff863d1132336c44e88a115ee1cd41ee93a483ff019401580952a26287c0f6800d0b3620a400586a311ba104447888ed190200c40ff8af7111e366407880f726ce2a0444c873529262cac44e8b5f07be196449789471236036425785be83ff01940068c81012a20a4005839d11e2319466d91e70cb22e1c9b38a6915e607fc055878f155d2e1e66d865918ca479c640859b1052002c35188dd0822154436590cd2c1e2dec4ae8b86972b50b466d8c650f8a1c1c3b98cc71db2214c5c9d1591ba92e1eb07888f01f203c46c68b7f83a61172447c5d718f60dea35bc7731db25b8c791402b801623c4476800d00ca1a8c30b802b10625dac14ac39d2726004c00b8015020e277400f899700661c343b687fd0e9243340a0402b8016003403286a3298a002c47888ed1132004c00b8015003e1f1444f83c52e3e026c3fd88cd07760a4c5d188851e990036032800b0d4600340158c2311a627440a1c945173a15cca848bcf0c76181450d402b80ca003414a802b293a0194006829502865b0ca8890ee828700ac00586a32416050a015d1bd1616002c35186172b86234c46b90ef103e5034220802a852b019400586a32d32198446b83ed173a0a545e795970ae644d214ac3ed00ca002c35182950d6e0aac8da8f4e8d6f0a541f6800b0d46235c20896990ff6198403288812a263d2c35b89dd2726005c00a8fc7110626b44cb80330ed241743a4833b22b91ade00586a30cc25a642b986308c6715cc2b686330c1e1be214ac3ed00165a6403286a32b860a54aa843ed80161a8c46b866107d90a5600586a31ba21984b4c80652d863b3c44095130d6d0036032800b0d4623b447888e3001a050c2d9975b21de2da400586a32eb6057c44784bf0fed050e59e8b370ffa1db43868a5114262a2457d8b0b0e9213140a18e4b15d1050e59e8b370ffa1c343b68afb1bf22c2c3a48a511426185c1ce81418e1a1d2c26184c50b3621e47908977135e592a006c00b00ca1a8c00690e30016238c47688f10d46185c58591bd0057166c574873d167a29445098a8915f6283414a8343082643bc38b91f703261c4c38a8d1f1a3a49448f480f7028200ac5b9894301b23fda006c00b11c6019400685b302ba057c87784df0fed003600588e300ca050c466882921de05740064a2fa4620ed2006c00b0d4600321d5c315047e41c422e414380ca002c35188dd0882050c055436198ee0dd20a1c00b11c61a8c46e8b0b11e22bec8de841123d20e744768b3d14262a243b2814315aa1e3c55f8f5f110a2cbc9838d172cf9050e2cd833b24560eac11c839480cb002c3518065116218bc0a183611a911fce21d84808c5f53ac611436180161a8c032862f028622c40668a2f0fe6328c1b047f391321b2c173882711b20bd43f94a2f80ca002c35186cb116218bc44c8143106e0b9c21d88d693eb1f1400586a319b652fc773490da5d63c64632859b28b60f4c56346ed8bde1c62317c00b0d46019445881430c5e2cdc48688272b961bb2486cb3700161a8c69786ec916320ac469462f80161a8cb4c8f7b10560aaa0a1c06500161a8c21f88d680cb002c47688f111c601945a08b3b15f21f140a1888c8b67002c35186350ade1bcc2f041438b6601960a1800b11c6) (ReplayFast.packedGroup 6 0x4d8c5a140ad8cee002c0568b4518ae2cf2056c0ad0cee002c1da8371074619dc00582ab089a19dc62b8b511e96002c59c8a55164e4fbc3fe8f010f861d247e58cc72de61604732948b107e12bc15b83171c4e131a1dac69f11060ed45958b0708d72ff456843b591061a7c365867718ae002c30b8a1714aa2a3459893ef161a2b5ca4587070f861dcc66383b5067619748f3835886e302b433b800b06e22cfc5958b2108d61ddc55d85b30d6a1ac426b80651a9655222d9cb2b0e0e2c1c9068f7c88d717e40058b3f1416292454086771efa230440a8e8b102e2d54383882d1f62581a1b8c67700160dc43b982aa86e335e400583710d621ad433b8b31164e4fbc9d48cc70412135c1738d1705b21f0c5468a17089a20b48888ac10f1e0c94aa48f8d0ff62aa441f96bf16f10dc633b960318ae2d2452a8b31164e2c34a458cc71f9a03dc173968f16d902b61b8800b015a19dc44083ed9eda2d121b8c0ad0cee002c1b8840d16850dc6056867700160dc41d1cf6d167d0dc65a88f4b0cee002c1b8869f0556103433b800b1672285c5468afd27de2c343fe87490d664fc21b8cb510cee002c1b885c5081a3d2c33b800b1672285c5468afd16622c9ca4393ef0ffa1d24b7984b1095e16042638df91ec24eba1b8cb49081a2ce452a8b271f962c3219cc881167902b633b800b015a46545a241a98aa61ed20b0c6b109ae34e20a1c5ef15d902b64408677001602b459f8c6f15ed02b633b800b001a19dc00582ab015a1dcc0b040ad8cee002c0d486770016058405686cb0cee315c0058617142e29545468afd27de050c173c88315ad050e3e18707067628ba056c677001602b40a182e7064f224caad42e78ee60c9a0a1c00b0cee06a4005867702860d341738327aaf62d0a173c67718ae1f0c383800b0cee29545468afd164e521c57593ef096212bc6638f612359050e0d481610f86342c0a1957b15fa4eb456b40ad910619dc00581a90cee002c0b087c30e0e19dc0058d0b16d6050c10483c518ae580c74d8a5515fa2c9c56b93ef1ec246dc5b68ac1015a1e3c99c95d125f10aae62b8b308287050c0d4cb31112623020a1c14302c3315c5a141438e0e2dac62b960314aa2b5c32e8a08801b315c5a2400b8286003400586a311d20384ae188b11b4655c40b04143801a21f4005800d1b461a8c070887b23b623a4458918311a61fec5cd81a882830b3c16a848480cb005ca53402ba19a0502006c00d005601940a195111675050e006802b00ca20dc1558b412b86050a155d5c300161a8c155406580ca16cc00588f1005602543518b6902be11aa14ac979053d0196006800b11da2cec4718b4100ca050e4fa8b3480cb00ac414809500ca02ac0068b09052a0d1c1a28142859b1f1468b83271db1050e006800b11e22be44768b3b11c62d045428a4d141e31940ff92cf07be24bc48d81430eca1f142578ed8852b00348fb870702871e04596402b801a019400586a3209600ac0a189d11845050e0068065209600acb618ae706862c242cd81431e322cd20a1c00d00ca412c01596c315ce0fb45a0800b0d46234ca54881f15f2319c59d402b801a002c4718b4111da2cec3e288f115f222340068065299e412a006c00b0d4600ac0a18295001a4cd4469400d8286002c351802b052a570c06682cd06720b9c01582952b862c140a1800d160e24341b8940e85cf050c00586a300560a54ae180cd059a0b9c19cc8252e322362173c00d0056050c14a95c306720b9a1b8c8990c7a2d9a19cc70d13ea5992173ca0714fa291457186ed16650b360a1800b0d4600ac14a95c3001a1b2c44c8d4105cd0a56015806500161a8c14a8c2313a2251214ac06500160a5419c8143059a019414a83710015058600586a302c10dc61b894a9217a526c4ee437195b2526c57a42cd80ca0a5400582cd06734e4ca548aec859b002c03286a300560034469881f028617bc16694a9217a005c0098015193226b40198719003d0b362f78852852b00340a1802b00ca0a541668adb0686104c00586a31e2d0b3600586a311ae113420891830bde166c2268c8121f2583c35b800b0d464a4431a848b0c7a3c8478c962c852b00340a1802b00161a8c469881f052a223c56d429580ca0034015814300161a8c46b841111a6207c2f786cb089a0ce45729437079a0d0c81992bc828700ac032800b0d465b0c14a8c230286234a0a0c76d03fe050214ac29500ca003401583a300161a8c166951124162bda166c02b00161a8c14a80652d86482c083429580ca003401583a3059a002cb6186cb117a185c14a85512a222a045248a0b160e518c59985ef1e321c3435b8f2109861a6c2eb89c701f20dbc491881306e10a56226800b0c2e27749c980170026005414a870d0b3617bc4d68997006647dc19d8347259e1adc4a38f210986175c078923f01b2351431e94468d6f4b3c319889f113a0f7c32c892e8c671f443e9892e86e317bc2cd8f211722130c1b885d687470b3400586a3073a0e8c90587c514d22bb44f98af50b361ff478c8cdb18ca07fcb91833b02f60acc88243a38c2e002c35196c3059a0e8c22696c300161a8c66d863d11a6002c3518632874720dc418829508722362166d6c300161a8cae188d311ae4e4c00b8013002a1fec40f8c99082210e42cd89ad0066007c51187c50d3a)) (q (ReplayFast.packedGroup 6 0x1b1a01fc883024a047c27187a101fa03343cc810101fe01543cf87650716012c3f8825d007e153c11084a909ea139465d93b5226a45d47a594910ce215ec3539405227a43aa12ec11f09d6033407e84e30f420154025801d099e129c28184b5080601cc114964f088a0972275c38b01be077475044a789ea129c29d85670a3d0496066810101fe047c1c5804b09d6153c267850327b6047c1c581251d4207744fa41258716037c08d81248a9f00fc11093b5226a134c281856b20e913ae066810101fe03f4271879f0f321d9408f838b009613ac08d81dd0a9e44d44fa84b5007e08849da454f8952025c2a7801d096a0974b2780728a9f00fca2c83ef22ea41d485386772af913ae06684e30f32139425487a101fa040402a879f023e0e2c0258ea1018e037c09284b5280e07b411093b5226a45d4a4884eb120e0c7c24185f907de16fc15788730b3a167c58c8a3914e227ec58a93d321b913ae3538a08819b03f427187a100aa1e7c3cc811f01ce0e2c02580cd24fe06fc0f188831692287c5a38bb9179e13ac8ff8b0a89d74a2c03584bf163244f46d98e350dc101560058054819b138c3d0879927ee1e7c07e811f01ce0e2c0258095012606dc0eb81b91d42031c06f812500e2279425f84e509d61384252854f019a386450289da819b03341198c050cd903365a4863d019a28bc2de454f836e04942a788830fe127960db8125018e1e843cf879913ca501c25a85030b22151429d957f11062f8e5a48be293cb06dc09281b90f421e643cf801d110628245a489e50a0647d42a2957f17c7287c511ca2f144616f25a3cb1700d62c224f2c01d037206dc0738cbb195e55fc441961f13c928be2ce859b15fd287e5908b25163a44f46c84a098b22140c65786fa93cb2d244838483078a2d1a271c0fd023e012c2718095020222144f2801d21d9279608f838b09c6075c75080fd009624361b4964289c703f408f80e70716012c2718ea1141222140f1887f121a44d42698f050aee042400c88832c860974104828f066211f423688d9169228ba486c11f141203f41c5804b064a3e341478221121a03fc26785df2a55138e07e811f0716012c06e80df0236251ca0384e30a0e133c0844947803a08844428c8b002a042426990aa89c7501c25a840300e60cac50f40fd823e0e2c025878f185603f489a84d51412142406e856d186a042207ec78f0716012c9ec811f01fa06dc0eb808d1d42134406f85090a0e150c092c40327c601ca08fc38b0096251c3c793d9023e02545f18c150805047e025838b128e1e3c61589e5023e0494304860f0c2644d426a84e30806314c5d4836a98a7100c3c78c2b226a135444281090036220c25e84890a0a163448344e3928e1e3c02584e3172130ae1298325051d305607e808d09a24f725f1c11f128e1e3c1c5804b27b204941b58a0d226a03f40db808d08fe13445d4c2750ebd2e4626a8b678b121412271c11f128e22144f2878f0716012c9ec81250c12183c30984b509c6152401f888f0186220c5b3836b141a44d4223875904ea2084a904b67997617ac1e280e70c722d1a4f2c609023e183c2f580e70716002c4f2836b078a10145a349e58c26251c3c7838b00964f643078209045a2e441e2840508062794192827516cd2796005878f051e094c5d4843d03724e644f24bcf962a2c840358b0697732c4458e806b16052ea60059135270e13542c485050a9621ac4f2d42f13ca4c1a5c8c9470f1e0e2c02593d9024a28345b38275091211fc466843d01552d9e9a8913501fa499c0464947928e0e2c309860f023e04944428b6717212e9633c9046972b2d045858b25163218fc446c67911192e465b4836b0412002c4418b87a84a44f4a6d4b6991de2f725b3c405078a251c00586090c1e17ac0738b4793ca2c2c592806b1631279689e88a0928f0e2c08f88850c12183c073894713ca0dac1e28405063e019c04349e581ce17ac3078609128e08241168883145d251e092838b00960cc43cf85271f1a080450f8403045a0824304860f0c2617ac073838b0096220c517879f0b2627944a34a2f93a20c7c2cd85d5010e3c3ca0494691671251e110822d0a0a12a42a58883128e0cc4435828f06020972511d13d0c7e2c6250fd133141b025c0498325051e022c23f4a098716012c75085090a0e07742a189f588064f3c03949e58716012c4f280ff09a6133c080803f191a44d24f2c38b009627941478f8d0402243612e8097012624324f2c4bf01ce21fc1988883110a276ea48928b13a337ec586494796a25502486c4e100360422455cd91167d22465a28c13167d223e07e81d71cb103261a080c906b522362f78e1127aa1b6425489e490a715b42bc87008fef02cc0bb8b6e8ec3167458d47198d6e225c43e887b19ce2cc45a286f3120623fc57e8b61167d1bce43d887d287d1ade1c8838d070e1adc11b94f3071a1adc11b9169070e2b5c1c88aa91be22c34376c0e10d3e438a35bc38715ae0e3457e8b1b10f649045a246a390f62d12340c1ef05ba0adc12689db062d1306126896d12e2245c04285a50d0213042e9469b80162b721dac64719ad0e8e2d1922c867308e43ae40ad80161ac42ee8d38801b003419c80ac801b19dc005800d110202b20b0c00b02c10dc67d486b916190aae0cc819706ed02b633b800b015a) (ReplayFast.packedGroup 6 0x35fc5a244f596c654dc46144ef9596370c57844eb81e217d403544e98fae372a272cb39048635ca270c48d098d129e5d6883f1a060adc130955e894b44f458c863f1649118e19f83fb8e2a21e2168c4a504bb093c28e41899f5216fa07ec4d1096e141206dc04b071630ac01f833127c23e3404481d701b601b416982c505a208acb958489291a06dc09980e3252603f43ab84e92e7503f628288551de1036e025803f06620e2c9f08f8d04a203f40eb8c2b00e608d406d95f709a212dc282818901de12240db818d0265062642a93d081b70e2c06d888e81fb01bc0388593046a12ec3f290d50a0900fe1c5804b007e129c1fd878f18564f64231807301fa0cc49f08f8d04ba02240eb813301ba062426895f684bb164c5c888210a9621aa07ec4a708c601cc02583fb0f1e0e2c61584e101ba223c0098b910a92097410480fd0c1e1354442877f0c26220c99c8631170d138644184a708c601cc1fd838b00961e3c9ec8c2b01fa182430784eb110a2e4427084d109c913ae3c784bb096a024427244e19106129c231807307f60e2c025878f27b230ac07e86090c1e22145c884e109cb28740468a2704ea4d3c00587fb09c734cc9d444e181fa012c1fd878f0c1e22143bf8da888c70fec3c784e287f7220c020411f91ca10f4241404181fa184c30484a70c1e17ac01f838b0096047c063888513ea39640df81d7008213ac12e820909ca0cc4293823907f6118c06284ef09c20594aac812489c3164c00d815f16e213d433b91df0a0a13848e3857724da21aa27ac4f50a3e1da428b44f58a2e13d428fcb1d283e1b6a28bd55d0db62c7a27ad2d5175a1fec6fe44ef966e2cbc5a087692869139608f80c7071600fc07e85eb0c26183c304804b110a39640df84eb04ba08245a884e5166e2cbc5928b950e0a002c394943b0b721b6a272c38b023e031c44280fd0c1e00fc72c81bf0c1217ac272800b13a20c7c328889d1aea5ba436d87d5281113961c5811f018e221407e860f007e17ac3048e59037e139450f4041807e0e2c08f80c71cb206fc44280fd0c26182430785eb008213ae3cf8055143e13945858b190c7e31fa272d13d0db6332c79844cd8faa393a13aca15139a007c7638d90808300fc1c5811f018e39640eb84a713ea012c44280fd0c260974104822100820a3c198832516a209d450a89cf139a02448c78bac84eb12d42668016808300fc1c5811f018e39640eb84a713ea012c02084b504ea022c266c4cd16cd09d602080fd0c26183c01f838b023e031c72c81d704ba09d41fd8463094e27d402586090902049448383010d8606242c9886b094a1f042a6863125122e52231c0fd0c12183c092809706020bfc06688dc87f7047c063825d04ea082401f838b1cb2075c25389f5110a03f4304860f07de118c23d8125012e0c040668e7d11b2274418f8d75055e31f44488b3084bb00fc1c58e5906d611dc7c6411f81fa182430786130bd60e2c08f84bf09de13a4442825d0662149c11c83fb11de381c09243fb87f62c245828e0f16050fee1fd8b411a622c8a1fdc59b07f616f429187692ab90fee2de85231886557212ecbe30016274418f859b0b7a4254328943a823f129c1fd811f012e03f4304860f0c2617ac025888504b9129e01f838b01be077472c43fb910a012c04980fd0c12183c30985eb04bb0974092825d060e0cc45f18b510016274418f859b2dda16fc25485bd0a0a5694328857d2cba2112092c38b00961ee4147411f81fa182430786130716012c08f80dd002622144fa8325024a09763cf805517c50496066828f01163dfc092859310d6152c282412597c6002ca2883fb13a1047e025838b023e03f4309825d024a002c02a8189094e022463689f8894f00fc025838b02660c9450683631f19049607e86090c1e184c092804b0716047c07e86090c1e184c25381898716012c148818900e50976025838b023e03f4304860f0c2604bc44289f504ba2f8c3cf818884bb183c30480cd0c26012c005805503121dfcac784b523b218c20c4c38b00960cc42c985270a0a12d402040fd807e0e2c0258139193e13ac64280c701ba075c44180fd04ba047c27284f50a86147c005818900aa145a2a1c4f504ba00fc64281d700960e2c3c788851856005c855451f8a3e145e941850728f2150c148807289eb00fc025838b0272037407e8c8503ae097408f84e51106031c2758c9f0086134425284f50a2e147e3d081248a2f00fc642804b071604e406e825d03ae047c02184d1121913d6005818900aa18c4924928289cb179c2678eda84bb03f401f938509ca03f4025803f09d6327c12e800b0312015427a832b00e6162428b850b0a9218c227ac4e5007e012c64f838b0272002c0c4805501ba13ac1478f8d0402010411484cd27ba01ca272c4eb00961e3c26a85090b1201cc271c22906563e3212ec87f110600fc025838b027203740638c9f024a0974253c88517c509761c5804b066216341478f8d0a1208042668040824b1e643cf8be281fb220c01f804b071604e40638c9f01fa3c142ba856b0f321e7c3c787a100aa140c25481250d762f8a092d491063e17e42df859d16362c645898b1122922c5207ec03f190a075c025838b0272037464f80cd023e5644025803f190a075c64f80fc823f08849da801481fb1794066c6c10016))) (q (q (ReplayFast.packedGroup 6 0xa1c91f917320ba220c877888508a609d41e28b68850f44d40058a73045a454c0c3904b002e0054009803d190a0e2c0998609018e4e4c31f91f0825f02240058a73045a454c12f8187209617c400b8015002626b401e8997006606fc1d1923f007e0e2c82e833b0c22031c097835b06b23bbc10482bd2726033414393d500d62efc236847d098603dc5c788d91226349a308c017002a004c01f905d067644d41169153030e412c2f889ad132e00cc39b89cd0c2253a43cf939302523de400f43a3801629cc8a98187209617c400a80170026010c1d19393266e19dc9684737801629cc11691530f32184491f81e700de53b48b9905c8c231cf489a800b14e608b48a9844d030e412c00b8015002626b44cb8033007e0494a7483312726007c31f8ba4845b08b41c8d393051b005400b8013008600f489a80890c02179c33b93e7178627741458c73003d0a2e2cb879f0a1108b60c3904b0be2005c00a8013135a00f44cb913507224ea40058a730b460a2c116905d067621e42e589dd0e220a341048611247e03c476080c90bae44ec3478e808c23183c64f428d87224ea400b801500260a2c116905d0676002c53985a310f20a3438289cc8b97005400b8013008602243af87830e0e2732271c1872096005400b8013008602243b2876d0ebe2772146c39127520a2c116905d0676002c53985a310f217c42d18017002a004c01e80890f320a341c5923f01e25aa2116c0150026005c00f800b14e6022401e888306fe08b4146879921de00540098017003e4afc4e6422d830e412c00a8017002608241168cc713990a2e3cf833107224ea404488f1002a005c0098043007a0a3c145837f0b2e141443887372e250e4600a80170026010c01e8089072248242714391866224142cb879f0516141443887390721138e4ee8017002a004c00f818720961db43868c571a5229dc5e085cb11710fc6198879f1c550e462a584bc830f3264271810718fe4e4c3ba93a9083e061c6048a72830f004c00a801717b20fc48a981870eea4ea475c882f1379061e1a683f122a600540098017007a44d4418923f072218440c348318eea4ea42718107083e31fc6f893928eeb0fc48a9860d002e00540098775138a339c00b8015002600f489a834d1062545c91f4831801629cc63f939310f60ed48774775802a004c00b8bd9003e1dd44ee876f18fe4e4c271810707e2454c47489ad132e090c41880f701f221fc82e922b0822106c46a87fb0e9e430c74048318eea277412184e3020e0054009801718fe4e4c0058a730b4617c44d689970bae1754347837906f60d1c1a296c88eeb1dd467344e387e2454c27188310f2a21fc82e80150026005c5ec801f139a2d1c72d4831802a005c0098043007a31ea271c3f10c1a454a1f8c015002e004c021808907e22ecc4ee43f198fe4e4c1f8800b14e61b2c5ec8015002e004c021803d09c651e4309923f0c7e21fc6af905c89c7005c00a80130f2a1cf41f8800b18fe1b2c0668bd909c628544188df289c7005c00a80131d8e463c44e43f1802a004c00b8bd9003e4ea41f889dd100a31fc27193928eeb005c00a801300861dd44e68bd92222007a63fc607002e31fa5eccc8d2726005400b8013008600f46368bd9020e454c2f8859b196e184c91f8c752752002c6568a72996f005400b8013008600f43cd8c7a991b1e6c00a80170026010c01e8c8c995b19e46a34bd9802a005c0098043007a1e6c5ec9393191b181c63d4bd997b221fc82e800b14e6005400b8013008600f463696af22a648fc31f8d5e97b3022400b8015002600f45ec8c8d193321fc82e4bd98f3a2f62646cc8d046e29cc00a80170026010c01e8c6d2d5e454c362923f0c7e335c9c986071db5323600b8013002a26f4b05887d10f6273452590ee98db183464c45f198ee17ac00a8017002600f464693930be248fc636887f2bf131b600a8013002e00f402185eb18ee32349c985ed22a6326400f85f1247e31b41c783890722041c82e960b062a32b43ca878b139a277410c824304d932b663b8015002e004c01e80430bd631ea64cc79b22d9323600b85eb18ff004c00a8eee98ef005400980170bd63bbca5e904a98db17ac00a80170026010c01e876518ee277463f904b0eda31b263fc5eb002a005c0098043007a1d9463dc87d215531de0098089002a005c02187650ebd31b603285090b2e17e48a94c538d1a31ca621c0f706de439a2d2c5a5203930ae67596d12daa117a5f9c60117e5251e0c8867281ff18240258385020203fc4a38042982b19445a24c058bbe06e42344be38c0e135c3c58bcf8bc24ce423481b90bc92ee606985bc972b4c643af4b8798364054080939e83171be4380818b03c92dc606385bc96cf144440887b4968f240c3068e30944f29c40058a8c943f1674229889d0b760b040bb85371256248402f8949133e289c06c8351203a287a513c00701664b2a50fcfed08c62dca50ec7b900161e82504c29b075927e65a2867d163127c64f88afc93cb12848d549db8b362c024e7cfa9001628ba486c64715b922461e083bb03663b42447c411077621568b494852a6d1f5e78394ef06f51ee67758b448f432c443e58b188d873b2c57f46c1883e2bba338c64715f519b6a428f068a9f3f5465645438d521be228fce792ada0d6228bcafd15ae) (ReplayFast.packedGroup 6 0x752047c091011e004a3a9ca3514da27dc5858b0d15b62c1c3a98afe971f0d148c44b69a6d210dc2424a7383c6183c6424a538c8e2c6a411c8231042004a50ac68d163127761218e0e939b135477842b58a6237520fec3af075a188c45281fd093a14b415a8144938b165c70349bd91e2497a4d6c6bb0d7a135caa48012932f5d9cbaf42c385860cd249ccb332b5a2aea418c5f71b3d1fde1a18ada8eeb23b435488d88e733b542e68f5a86c31fec1b0428b8c1e012c14547378d52438a07fc4cf01fd1b3657e800b15dd1a7648b9003091a16fa317d3711139184601b80391ae517c646082ed1189172e1c58c0689fb17cc36d44e38706240c44b41879076117a032d48911aa15e446b4043878239441018e54802f3c14a3c40158d5218ba009c0651f8e00cc4ee80170026005402187811821019603293a9001629cc0c392fd21dd11f63e983e3113d109e32c84258fa222721fcc1ff16f501961fc88bd0026005400b803313ba019402188330f0e46aa1fcc033013627721d1c35b06ae05dc16091f2830f0194b0581872096220c82e828d8eee1c1c146439184860cde62888190ac21d3a147c875067e0d0448d8d951276206c3a5428790ee21cc3b88cef117e2e0a019c03327520194b0581871bb2412a019c00b14e6167400b80150026061c8258287139a1c140058a73051e43bc43c80652c1629bc3b885f1135a265c0198647081654fc2dd84af066e083439187f711490cde00b801500260a1c4e680651aae582a147c017002a004c14389cd0e0a061c82580652c161dc4441905d051b0cec8d74287802e0054009828711022852143c5f100ca582c00a80170026002c539859d135a265c01986470816114c44e85bb02ee0b0429b8b7b050e26f41218f0707421b349bd855d0c490a1e00a80170026002c53985f108a6102c0bb8647113a0b044cb89ad0b3a16ec29b892b12a624bc4ce8717073a470424784b2845b090c7838425084e0d0c5df8a53215a24ea0cec2430ee21d2c43a837906ea068c387874f218603c407b8e8116e643dc84941078f061d7a057c2cf066d0226288862280cb02249d48015002e004c0058a73015e191c50a83a30be2007c08380892752002c53980af0c7e454c32486450b3a019412f8017002a004c4d6899700660cec9158cf7240a24bc4b3819d06b616fc0f7821f16da03dc1c8419d81124ea40058a73015e192400b80150026265c4d6864500ca007c083833b240a2dec4be895d19ee191c50a863f22a6238c31e825f01aa16e4a21845b08ba0f141aa8e6b11760c6444087c109c61cb44e640af802e004c00a80af137a0d0c11640af803e041c05780892752002c539859d04be17c400b80150026265c019839d045a0cec1a383450b7a16ec312862302d6123c790891d16e6255c4a48925029a036402481c3033a045a13ac59d239108b604493a9001629cc2ce828701124ea4005907f14e502be00a8017002608b450a80892752002c539859d00ca007c08385f1135a265c2de85bb04ea26f42218cdd06863c1c0d280af10f2172c24989dd17161a2c33d939326f2454a13ac5f1003e041c04493a9001629cc2ce85bd002a005c009822d142a01941ce827508b611640b8819b051a41446c283a2851b02249d4800b14e616742f885bb00ca005c00a8013135a265c019828d051e24ac4978953126e4704735848f1e410a3604493a900160a345394275873a005400b8013045a28541fc85f101124ea40058a730b3a16f40bb822d00ca005c00a8013135a265c0198275051e0a36345867b27260a348a943f9803e041c1ec83a391064172147c59d0b7612ac2948629238202c40d0895712aa246c5aa8f21048a0dd213ac5bd02ee16ec4d6899700660fac495833b24563fb443c81fb09262dca116c0892752002c539859d003e041c2f88017002a004c4d689970066102c2dd92cf17fe227445082c10a6e24ac49789532382123c993406581124ea40058a73003e041c2f88017002a004c4d689970066104403290ef0b3a191c22992cf09fa22742dd83c507be14dc1de892b0836107409f8937224e15749bd4065803e041c04493a9051e09d49c9841126f217c4005822d002e0054009833b22a629cc4cb8033246218fc1d18451089e1b6c3708677185602d403243a381124ea40058a730b3a0a3c13a939308224de42f8822d22a618fc2de8017002a004c19d89ad006624e472e428f803e342213ac41101124ea4005801f04ea08b46844275803e041c20d841d01124ea419d800b14e6168c13a828793ba172c43c427581124ea400b801500260cec0058a730b4617c44d68997006621e43878711177e2d5448b80f72d5108b600a801320ba49e40b1806d07f23682097c53912560afc9624089803e041c20f812f003e041c20f80890f1e22f400a801700265472044c015002e004c02180890f1237043ae401f84ea08b48a9801f2752230433b8683128a4e4a13ac01f2752005400b8013008602243fd880f0ffe277403287890eb904be5e089dc807b3f8c69b86da803f08b48a98015002e004c01e8089001629cc00f876509c60194198828f06fe0e2c82e9173247d007e044800b14e608b48a98015002e004c021812f13ba172c9e3801f04ea28544418f2d20b909d6320869c825f04bc0058a73045a454c00a80170026)) (q (ReplayFast.packedGroup 6 0x7442aa895b0a3f2684264444785ea4e2a086c5f30be204321c4c17302f613f2142cb3f04fb002c58a420f841e09f458a420f841e2ccc673833b10fa2cac13fc705175509f61078284846f1894311816b091e2dba107cbe3160e08dc107824f167a23d413e424f84fe339c1a6824e84ff083c11b8be3160e240c13ec5ed1641093e57b8ad116be21f476b420f99ce08dc12788f7167a2f8c107890328122c841c78b3f160e56946d98d450952031c309878b1e1e425407384bf026e1d6428081d70ada11a2127caf7041e2cfc5408a49141621ec95d8b3c846f083c59f8a811492282c13e8af7268a08dc1c48ad11fd625d2107c9751132083c43f887d0e6a2b441278b5f15ed093e3c59200841f083c1278af704fb0e3c11b42558872120a127cb2100162c54320824f07123304568424f841e08de3099028846b2c5459e8b210c822a045248a0b143e288a107c00b162a237c59e88eb15ee23a4590864125f506be0dd8d7c82c321f4016415b963e203c5934103958a107c56b406995fa2b5c3dc8b5e805b038401680690ff6083c081406981c21e34016800b0c261c64034823709e9040e3c680e5001602ac3ad875904a2134404681af0d4a5192034c0e10f1a01a4072ce43186901a6070878d005a480443d800b2d5e5b92016c0e10f1a21ec005802d00d20e34480833114d602b45a38e7b2ce618d43188e39194a121c0d98012815b181c687406990f621fc034802d01c21e340058237015a183447f8597112e03943fd84f481cb1d6c13e886e815b57b4b1c4069801608dca0d402d90fe002c11b887b005a01a4072825525d602b406a851e81cb2a8c5548bcf152a36d454b40ad958a4bd456b8db5158501a65f180e0805b00b4070878d00d22d1c0b080ad01ca3ba400986b5210903961c6801910fe03843c69349046a01b407281031afa079c23f40ad81c21ac48424069864a01a4481802d10fe03843c6800b046e21ec0ad8019015a004c9cb9339049d02b635a81ae80d30c941c6802d01c21e34005823710f6225c5a380ad1ef60f1403491df24d606bc00984d5088e09fc28240ad803202b40d78013272e093e12794c0835f006c04a973080d34ce436381bb035e120a016c0e100d21e348c9800b01c201a45d08161005a1344623402d81c21e34016800b046e3ed4419809519f52e8600e878d27663d3c6238de10ebd058643d800b10fe08dc0adcf7b02b65d2c574962b15a9056e39a815b07a64b9a0adca9515be2b0cac2945b199101a6070887b0e6a21fc3c6800b046e0234753825117421d6c41982f7191205847c084d71ef60f14034838d08fe38e49484069a5d6056cb1c94e500d13e06070878d011a09443ad87fb001608dc5a3860d0e3221544614161811a002c33b81610d3e2d1c8ca96ee82c303843c68ea7001609443ad883301260584363402d801614640164f7b8e6a3dec7bfcb27168a305444e4f7b8e6a55ec44f943a9edf2b5c59f8b3122222b02016c02d2d9609727a7c4dd0eb100b62b98833005a024ca9e48b191ae30dc4588f4d8882004a7a1cf9f1589096e17f825a9e631aa44694f17964e2c6c8b98aa8858f0cbc1638fbe9e273ff457d4f0b8d764c9277acafb2cde2a9a777cb1d0f862c82775c1f719e53b6e1288bc29bc33b6c41980951bc13b8656e8a9522e62b0a76dd3c520453b3e57d91b915e13696a6c8da49d931bd46fd4ec78cd22f5a75ec59d16253ae62ce8b109cf316745594e6d95ae2cc45758afd1e162b02735c095012620d2730cc09158d0316062808c99eb33d435680b49cbb1c1c5664e5b91aa06ec4694e59887a121272ac1850779392e575833d15ad36ae2148daa9c87181c3c584d7210a30162bc8c049c7723ac66249a78aba0a7c4bc89a7010a1a4caf24e3591ae10f40094e2783c624142444e15865210ec2434e0b90d611e44334dff8f962ada6fdcdfb1c3137f6307952e9bf7101c98e4df383c6183c3814dcb8e2221e40fc874c972b2e543ac41c58db6071436c4dc3880a370647e88ba9b5308ec48b4d95958e3c4c341800b15ad1ab63568d949b4315e40664d9f8906122417a83349b2b1abc0094d8d8aea06e40094d6794320d6c70d835f06820f6c8c448078ece201cb04883c87f34c5496783f89aaf245c2568b7a932f1e7c4cb4d4991a6235470481bb002535061ee92c49a7318fc58d44a78ece5a743ec84a69a631fec848444987820eec0d9844882d340c40b44d2f888210fc0094d278d7a004a68ec81b0856230a68cced515bd342648295e299c31c3c7c04033887a10ec0194cb789ba32662f086a7180b179460285e0979f1ffc55442798bfa2a8a061c25729ce32642f585e50bc206e435480c30209095e13c952681872f3c3c794e70bd632642f285e1037232dc0618019195a19dc670888304ae394468442578026095ca3f4d098e6a55eca9d85b5185533862f085e5037232b41e2888319c20fbc675d4932e41338633b957b29262d125e7c5eb19322f3ca734cb78f0e327a656c781193f4ce42344c9989ae539a646d575167d2efe5df8b1098f74ecc26f801307de10dc0ac83bc985722745a24c11a49a280a5d4c1b924fd0a0e1418ba8980f10dc1dd427b8eb209ec3b14bd9886e004a5dfc77316292ece3838326974b2c446638b14811f1e241988288811b0234047409192b6) (q (ReplayFast.packedGroup 6 0x3de21b0cc4320c22bac1b08adb21162b9c4f78a65145a387c814888511022b0c57485ef174235dc80c90bf15ca2f2c85850bfa59a55ba814cadb21162b9c2f78ae118861b2c8308361089a2b6c8148fe511064baca2d8f22a0931c7c8e1503ba3e216ec7f6918a9fcb422c5738ae115ca1dcc5758e1f13de29945168ae925be4b347f2889f02f6221c0ff8ba1069a248c88289bb258540e62c28846a053310c8308aeb06c22b6c858902917972ba42cb8905211627bc5328a2d1796042caeb8df30d4a18f47ee8adc988741845758361089a2b6c8458ae715be17cc341903915c2310c5729095097e352c77850398d06422c5738881021a2ba2621caeb15b62b7c8458ae71d1641248458ae715b61a0c81d85f31d16299451688831586516cb518d611ab2310c4ae903916a941861b08adb217e2b948308adf00162b742d18b8f099a2ba444189d2a0c323c44de9060a17f23bcb7b881f26fa02aa5c7c5a321162b9c4f78a65145a2b84442888115862ba42f786470b7a03547ee436195b22e3c570888511022b0c9758ae91982191c56e800b06c12e3e56d945b171e2ba4814c88317fa2b0a1b0caeb10aa0d8427a4b8fa1162b9c56d8ad913de29945168899259e2e3c0058aeb10aa2f2c6bd90291c3e13d476e9019021624844958961208e2dfa5c7d08b15ce2b6c2f792cf13de29945168add0c8e102c8e493df22fa3f740658b8ea163165c482854f104602aa853c00b11da2b743239226a117429c3c5887f21162a5486a8adb2162335c561508b99ce422c3038ae510fa2b8485f8b6115b143565f190a6a17f181c43e92df24022264b1a46078c0e42fc56c46078c0e429c3c2887f1202343c561889710fa51cc1c796828c0f42c430686130c0e2b7c54a945b10fe332456150bf90f62ba4858844d10fe567a858d0b10d9621ecac250b190fe429c3c58adf158642c456c9201168e2a5443e94732c6d42c643d90b115d1302e34a8c0aa17b135c34f85e0a163191c56e800b15d6113456189ef14ca28b442a8feaa14f21f485350ad90aa48aa853c0e115ba429c570438387063552853c87b25fa2ba2819d03315d1424e43a874706f142461098fb72299423e9068adaa0e300cc46b50618d5a30dca5490bca0bb1e7c703504d8e0e35a2825c5ef15b5310e51689ef188630ea824caeb13de2994516933d15d11a6e343867b0d362baa823c56505c224da819c9ef0b3a18fc2de88a102ee16ec44e853714ca0b0449589530c4a02c40a681950db5007e19885970f3e0fc443887e30fd630a46588d0903c215e47df84850606007a818c6ab02022fca6d4c88325d6002c56e888121fe2b8242fcadd0c8e17bc2cd89ef14ca28b46b085d7204616f4a6b868b01aa1234229889d058214dc495892f10be0ee25e5cae915ce1714a778a65145a358434b869512be2d542178bcb0fad257e2e294ef15ce2a542cd85ef2046175c80c89ef14ca28b44cd8b7b12be2b848148da90b7e12342595029883e0f7c954889e9b532a5406a80cb018e29942cd8ae70bde408c4f78b7b0b8a53bc2eb906115b22b0c53289ef16f628b41e2935f05664fb4556902910ea12646d48378a05327bc51691f7068a245c24a87bc92bf166c2f7902320322dec6b086950d2e1a0c3f08ce5113a227c15e895f019616e47f4872a92bf17bc2cd85bf1c2e12bc0ea895b12be24dc790913aa047196c5dc50198cb24ad4a6b5017a59e109c495961b2086230a097d0171586220457589ef14ca28b45748cc11fd62d7c96790251c3a1084097501795d627bc5328a2d110622145748ae1204a403e67292cf1c3a2df68e9969b16f91f663ec83d90436455c5b54e1d884638727fbc80d1fcf10844614fe5a5be22727f0c689005e1b6a734c10b0bf2194444488991586221c06a85bd10ee3b842e1889d1ae201542548e689fbb287c2054fcb99962b827e4c341019e0d6a7dbc87310ee3e62641c6ad11ad05fe574888315860cec43d8ae704be2204641947315c227bc5328a2d1f922a2c1ad963702ee033c0bf8b6b1f6e1c2c8d3918905725b3a0bfcae911062b0c12f888128e621ec19d835b019e320c7e4817715c22a2c4f78a65145a0e8c3ec84e902fe469c11d91890e513f26440888328e6361456149c59ba21e244e286ac9aaf3fa439387250426355a7e3c7bb0f7a200c400952c9f6b12cc2e04fab91e237ca7bcc601193108de0128236825317bc09444a780ba129a2fac5f50dbd201e382880693cb00744f24d3b8ee65bca5b3c33b2a351d9e3868b66811b023469d45fb8bf65afa0afc7672d3905663b38f78811b056404640dd81ba0232071c15f0119006e00d80e282c7006c0b140198032058a082c0190209042600c81089f5319c45774f9d8eda2dda7c6c5fd21c93e2631f96889f031674322852f0b753df63478f7b81f235824fccb19164a19e458543ed93f20fb2787c20f15453ba6063840a9d4f4b8c5a24e7b8b3a2bba71ccb2515f6073c55344478912111c2414de18822120a6d9cc15164d33ee5a2965d1185311e2aa874e979f166c2f785d29743166c2f78c0c825f19641ee961d126e4b6c4ad812f03a52dbe25b96d69447078c8a848f790ee237e2fc85bc8e330cec7be46c790e622742d7872484fb1714365867904fa50222b6c42f1d1a231a0e8c5f3212a384427e86d9213a) (ReplayFast.packedGroup 6 0x4a522a2c013019a0ca415096e110d6151403950e790463d3c0718c8709cd43963c38ed6a1bb05745b247a78c9a22840b687a70c4d429e3e88e8b214d435660b88c50fa21a246eb90d9217f1f2c57050ad8cee226400986bb118a1ee2853c5f11bad423e237886aa11b3b5c19887c10f3e21aa830c8ef29ed415635a86b1002535564348ead10692f3644c83d3179a35541a686cb0016404a814c7cb1651355644c9055005a1e825e6cbcd0f410e0e76b87c107061e146aa89d887073d2c0708eb90706384c43c438387063b5a807c76524b24d827f2c87f20b53ebeb8a922a9ef3002c43f8da3005a404c84549d9920a208c4ec8f549aab3b5c48287c110fe480482d8c4325e635542cb90a110e2181c2398e9a9ee710f49cc4f5d920a1a9c3558f559046004c194886887f70d141fd408f8442023a743c5e50bc2040464f4e69866221aa72cc7cb1639375e3e987cb2c19344e2e287cb2841331634b8d12996b1f2c5814c438f962a7a5c7c9050806120c24081e116eb0cbc0394a1f8d5a23624afc7c110bd2436477881f10ce15ac0a8485f8f0e1634433474d91de207c66247458e8a06c400c4745ab0e06c40b1474383b6396234dd3f30d0b51743564563865a33621dccc511032491213ac02f03a909b619d921482ff0f9474388a0825f04bc1368ae30f0e2b943c08ae104ea135c0bf8ac311062ba41578d91282e24320bfc12f04da2b8c3c38ae50f1e2ab43c0908b069a221c44c817e84eb04bc1368ae30f0e2b943c78aad0f022b84888908b15ce2b6c097826d15c61e1c572878f155a1e043b289ef1586220c57482af25be1b2c3a68aeb17422e4c7f2426da11604bc39e805515ba09b4561888315d2221497e8ae084db04bc1368aad0f3e2b943cc8ae121161cf402a8add0ac62bac13a83b915b62ba42d192df10bd158e097879f0f32422c39e805515ba531c34d8ae889171a4c21188c484db04bc3b2908b04be0d3439e805515ba4bac1218b831ae6068c1368ae50f4605fc7ae848b171e32d456d827515d509b68458ae70eca0d349758b83048635cc0d1825f145a20dc3c88ae128e61c149aa93f11c1e0d5c7b9826d0ac6113c18d43b9a11604bc39e805515ba16744408ae10e0a220c50f43618b2e496c00fc8b5003d04be3428adb06c22b8c8458ae713de29945168c4315d604bc561888511062b845749025201e04bc561888518861d141dc8ad8825f04bc574868506c22b8c4408ae10e0a423a097d08b069a2264443836115c61a146218adb28b62bac097908b15ce17bc46085d30e864832097c36115c61a1456d874518862bac3658b75103604bc56c8905211640945328a2d0cee1a5c5aa95d712bd04be845812f15cd206e40d8ea296eb2bac56d908b15ce27bc5328a2d15ca1db4402902518e61a5c8cf8d7703fe2dd2621c68515b6002c56e8b8f0d0a2b6c0058add0b460d8457187050e9a287e6b48ac290bf1c1443c8c13069e227a3a6c00b15ba2b6c8458ae713de2994516888315d2191c2f78fdd021653bc42f47458d0a2b6c1b08ae321162b9c56f85f32cfe2bac0058add0cf21a6c819468586c22b8c8458ae713de299451685c504ea2bac3428adf0e8a113450f8ae10ed2310c4418ac325d61c147458a6710f242442cf9357200642343a64c43a1162b9c56f89ef14ca28b4574914923a65a6c7458a6716aa248c4dd858718862dec32b88a102e604ac3704c4395d21f846674a1fa1162b9c56f89ef14ca28b4442888102562b0c9758ae92b0a333c7348fed1aee22847458fe307c6445421790411a6e4b623a2c36115c609d4a2a8aea8d0b0d84571827515d6422c57389ef14ca28b4300868515b221543a28ae10e0a1da476e86770bc2178c25f80e71c1e5c0c67b824304924bac1a3888315d233946cc91d32312557c394474595d62b64442888115862ba485687452e0d1a16300836115c609d4575844d0d0a22144408ac325d62ba450f9215196a24146214cb59aee2b8c4f78a65145a2b94abe8805259a467c0ff88c316f642fc52f8337108a090c5bc4c4386c22b8c13a8aeb0d0a422c5738601110a2b0c2cb92850bc6575c38080e7152a06fc7aa4a1fa1162b9c3b6877115ca2ab44828597066221c43e087e5113a078431e924e8b97078c48285ca8d0b18041b08ae304ea2b8438283b925d61a145748cb517562b72342c36115c609d41dc908b1132221a1dcc36115c6422c5738ae10ed21c14226834d11062ba4b0089050b2e474c1dc87c110ce21c43fd83310d090ee68458ae70ed22eb444e889f057a196c1dc448b910a2204561924115d109d624582750d5217842f18faf11c62ba4478800b15ba429c22988852b3909d60058add0d36422c573812b15be09d42ce8ae90c8227bc5328a2d143e16f234dc88325d641fa245c00b15ba17ac300860915be2a5413ac63f0b3a27bc5328a2d0b7a03540698ac3110a220c2dd8ae115d23c74257889d04ea3c843f0892e86c30d845e58adf09162b9460286090d362bac0058add0c7e336c770888315d1301661a84d7180a2d7234dc48b06c22f2c61a84d70ebe08e43fd88c10cee318c0738d731586221444182ae89170d845e58adf09ae1d7c11c8c350ff627bc5328a2d239a321c4118aeb0326230c460842f0cee1a6c33e893b18c62b740738dd706f2122c7904bcb89ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0433e86890082310c76684fd05d20b9460f95e70f7d13f63e88ed7106e375c49b8657237d01060cf8e59113200cc3dc890d074a1da4607868914ce026c9b087d10082416c7098e93239e375a1d2c03311321ee40cf8e59121a026c7a595f514ce1f2c53c8c0f1a522f0495c8a76871300cc44c87b9033e3964486809b1e96317c3e88ed7106e17cc68983891c4258642f88d331e5e375ca25802f0fc243c436f4389833e226401987b91cb2243404d876929b234ca019c19f1cb2026c7a58c5f0fa2226400587a1006632d405bc6790c8202da019ced711de00cc7858ed711de41c44864033833e396444c800b0f42190476b88ef121a19dc1c4857d0ad600cc1d28cb5032e0ca445083c5217612121d2c6770be61b621c4c677033e396444c800b0f42190476b809b1e96317c3e887c128ba065c65a80b791420b0405b41978d76349a05bc5f30b4617541c484fd20de21e43128197016e24ac1d293bc833f3b5c3e0855f0b2e1a143e08ed7013624142cb88990abe19dc444819f0f71157e44c87a700161e842af8c431dae2414226890d01363d2c62f87d10f82165c8078a431bfe2f7c183832f0bfa114c323859d179a35bc43c8243068609c404e935e97bf328c48285530026076c6cd8742948724141988a428f4f3b5c482890d01363d2c3e087a71bfe4d842cb8bdf19e244925efced70f4e165c04d936111323d2c3dc890d077237fc2af8c43120a22243e085fd179a2f7c63f819f9182067c6184c7f91121f040d38693118630c63d087fb00aa219a616c7d3181e2f048a58a7697bf24343e893e91bad2f3644c816700e6034c811859b081632d43d086012805290e2cb8cd88f4f3b5c2cb87a6943b1934748490d813640a23d3ced706622414674455f921a19dc76b87c1113228743d085970c1e1a6c3dc819f8b3a191c3e888c1118a17c48938623033e157c3d38dd6943b19dc76b89051112026c3e088990016015435286a10f72004c1948d4b10d12436af08ed68aa7163c83043838f960e0a0b4d6251e16499463f409b8aa6226476b8169103e1ee43fd809b2de22d8c6d1908a8aa7226476b8169103e1ee441181930ff6026cb7887d10f4221fc82d88c111861a442178d771bad05a644c809b2de23b5c0b488ff1cb2240443f8a4282d322640b487b91dae026cb7887850aa6243443f905b0eb608e450e8897071e3eba50ec8990136184cb78490d9132026cb788fe51886396444c809b2de22f8c65a8f79094a357a2a9c89901365bc476b87850f8244a20b4ced71132026cb7887850f82239c43381691cb224342a98606921b239c458856b1a91154e44c809b2de215165e68fe482d33b5c44c809b2de21e143e088e710d23f542a9409b8a8a3b5c04d889902d21ee440f8ed71cb2226400587a10af6189e3238f6a8af723b470485538d5a234a0b4c54506ca5c546cc816889bf0c6422e41698a8a5c5446188170a8a0d9463786772e2a305c04d8e590fa2375c70e90e31969026e2a2836511321f4450e890d01361ee4b8a8c751d1631bc6cc88c3182e32d433b8dd705b20bac009837b09be37b204dca1d073a22642a283650bf21f4400587a10c82228483782c107c2026c65a86790b4601ac36d8625185a05a204dc89900161e842a9864111423b5c50e890d10460f1433b932d0136137c7784553943a2264005854506ca17e43d0864111420f841e28ed7121a208c3e886d90db615f40e384510aa6004c856855109be15ec6eb87590a1a1e243118dff10ee48ea2a9c7d105b239446eb813f0aa6189a50ec8990a8a1b2c7b5908f0c822872486c8990a8a17e467f8cb51862310c080809506ca3b5c7aa87b9121a31bc3d0867717be13743734c31913215142fc8cff196a064c1b287d11dae417c0e790bf1eaa1ee4b8a8c311b32117446182e11bad3d5640f8b8899ff0d9444c8c750f72002c3d086410cf2168c7b588a10c4a11041e292248a8b3d5472c85f91eaa396444c8ed719fe207c3dc87fb0a8a064c3e88899121a1e845b188c1118642fc3438411085e43746eb8e9320b53d5644c90e50a8a33fc76b881f0f72076c76b89050ff6064c3e887c111322d8c46088c3217e19dc21788570dfe1c04438863d0bd60cbc45092e10f42102c34881771bad215e0ed890510ae16545b44cffa1ca3b5c3e08cff1cb224148944e9f8d5e3dca67fc54521ca3b5c3e088991eaa33fc3dc800b11de3dcc3d088670cee19047b34cff8ca2226467f87a10d961514450908f078a39a621b8e9e99ff3d54486c67d0c8238847f190a68a8b439476b87c11132208c4ec890d0f723e4c85f8545002633fc65a8e6920b60fbc2c6885f26a621ac846846f252933fe2a280131dae439464345459dae208c3e090e513b239647aa8899121a1ee42a287a1065221ac2be8cfe9eab3b5c2f9901519692436477890d1ea93e4e44c87c11dae43944ec8e590a8a3e4c3d0508fa17e0d0c2148e59239e43522a2c7c11dae43944ec800b0a8a42fc8478cb510464052873c58d0025423e44c87b91a263b522a2c7c11dae43944118545086a004c2c6908f10bd151600587c11dae43944ec88230a8a416c7348cb521ce0ef49b485931c1539a644c87b91cb2344c2f98d3317da3a2c3088f2f125915163e08ed721ca276441183ef16ca0eec0ab90e70a8a025c9a9858d1cd2) (ReplayFast.packedGroup 6 0x21fc5a3887d1edd1e563ca89751a263524a568d9b1c9e058458d47959a26330c6fa8795172e1fec0058d131b3625d46ff8dec9b37344c5cb8cc30f2a23cc3fd8d9b15e237d6a168ce69a93344c5cb87950ff635246ff8df511e6366c5784dff8f8a330a4cdc99b096537d64ba8df50016368c43f94f89beb344c6a48b9712ea1e543fd8ded9c9e2c6c5778d9b91d634c26a4cd13198621fc6a48acb16c240d26a4cd1319861f146898cc31bda344c6a4800b10fa366a6f6cb6119cd366e7278b109a93344c226889912ea349a689c9751a2621ec43e8ce7139e5d2c6b44d3191aa4c344694d2790fa5b6c6734d139a622e5e4ba8cc319fe32f466187c512ea33fc0fe800b113a2e5c32087fd1625330e4ba8b3f10fe1fec43d8b3d15a23c3c19d8cc323422bda661cf0f1c76428484549758ffe25d43ff8f0f117a21fc97a84611986368c793864719ae2f8c5834cc39e1e0cec06a8cc28f2b21ec3ca4cff8ffa2ce23cac78b0f2a1184646873519fe2cfc00581fd162a393c5904cff8f2a1e2c64684610ffa2ce4594800b03fa2c4c2668b96991b2cdc3fe8b3c969f597459b4159969e5984aad8c8d22022d8c50b8b451672319c6c890cf0faa1c140ac949f107e227c67793a299d32c9c4798b6299b30f8c8649156997323c492f8c82996b122c49b9043225932ce41e8847056e0b845bc46cd8cf21a0c3664c8b8d161a3c49d4c7f8b3a3cfa63bc4d71e1a1e04721875f172a08146218c7721c617a450d8105036e31fc8e68881272131fe80983c3025d31de62187810ebe2e541028cb9032e4ce46569055035e1aac0da901307863b8456f4c43983618246214c5f9836182426b8c439e1a1e0408085e10af24ec2618c8d311aa10fc0cb4b9ba07a2e6a2afc8e30abd3066356836497bf24045f94bcda5ea2e6a5d7c7fb20292e6e45e8a3f8206230a486d221167922964528b3e91d337d4a3d841f292d22965a28afd2b662cc2404cea709f1181e8459165105e56f20fec87d03f90ed6404968083fb07f41da86ad10560bf441388d110f6339c65e8735113e0f141e983bb21150ed60fe83b511d21834718800b10f6235ca548cb30606004c2c588530df228140f0804d0ce6152428143b59f7a07f41da860d11d222f4486830310fe339c4e788a50c0e110465e80130b1620940c5820f16c23d0c57a48a583fa243418184110c1a23a451f881f1052004c0d686fd0c7a21ec39a8fbd10fe23a45cd959d11492e6e673887b10fe2c2c8358e632cd128fe673908b067a22f47de89cf2471243647488d692030c0ca8041fd90fe07f23f0c5a310f107f6474888d21160ed400588bd0fc2240443d8ce71f7a32f446a88d3139e0f4c2088677121a1c145228a0714fa2c4c9fa81fc921b22f44e78878920323a4458d2eb111b2354469843f0d591f8647488d5261e234a1dac3b510fe22343f08e1324711e9e0ed8012876b0ed443f8acd0c1a23a4208843b087a1ab400987a710a615dc0f185e1153e37c458147a7876a10ec35688e911a50ed645883b50f4e15ec4129662876b22c443d8b2f10fe002c5888acd0c1a23a47de806516060ed454f8baf12021e145fb81af1735240655b908b15e628fc59448b1916222249ae48b190fe51c4a49488d80163ae23f0c8e90d091ee606a8a9a8f4f23a460c8c828d0b4db4641460791d2157e45894ab0d590e96745892c86cb3d3446b409b913201f4b78809b01c21e84323816906ca330444c807d19ce5bc203ec16906ca317c3e88899074a1ee400587a10abe1a1403e86470b3a17f42298bff0b7616f4160892b00be254c4cf91c1091e1f2c259407d8abe1a1404d8f4b121a01f49b088992bea0e943dc800b0f42317c30386df8c8e3f72342c7d100ea01dc03c8dd68c0f22641d287b91dae17e42f78e59196a23b435480151e16181c009407d8d0a39642fc8899074a1ee400587a10d0a3964320855f18be1f4436f87a70fc219fc33d8dd700ee01f47ee47a782d20d9444c83a50f72002c3d086851cb21904660905b0dbe310c1c287a70096523476b879f01363d2c62f87d120ca10fc05b8013196a163426985088fc305a444c83a50f72002c3d086851cb219044508f6b078a0ef409f91268f4f1a1472c86df0f4e310a36fc899074a1ee400587a10c8205a41b28d5d0cfe1b7a3d3c899074a1ee400587a10d0a39643208ed70f3e012c304888d19691b7e44c83a50f72002c3d086410abe05a41b28c5f0fa23b5c41b81cf1aba19ec6eb80770dc24b6c87846859dae1e7c44c83a50f72002c3d081690f82165c4768e0710ce1ab441280130c8e5b047b5460791320e943dc8ed711da165c2f585fd0e020764621455f91320e943dc800b0f4205a41b283e10a8b193445044fd88463a2226fc02f09bd0e960b48365192a243207fc4cf09a6012c2f580ff027204ec06e81d90442322c63b43898846478a1c1c06f0b2a15248aa4169913200ccb78887f113200ccb788383113200ccb7883890f72416c04d80e10f42191c76b890102d232d46af96af18850e264868c0f00833b5c44c80332de2026c33b83890f7203843d0867d00810e0e1c18e58871319dc76b889900665bc4480920b0c0e0e242a28e588713226401983832de101069798e588067067c72c890d01363d2c44c80330f720e241d28769148229e4a6c8a67181e)) (q (ReplayFast.packedGroup 6 0x3c64619424f8f1a45ac90095cf049d1c7638e911e9123191c51391d707a60cf421483592a8616c4827449189223fc240ec329120a078c713848700c24eaa3f3cb450c8e2a3450b8a551fb9156e038806d0ce513262498623212a14a453d855b09663dc4264452d96f614b429b91c10b811c6e5a2863d19c618f438d8b0d0c36063c06e80730a9214fca70471b80d22d0c8f880c70c370dac2e8c885046114662fc8fed0b765a8c8c44055801618f402a8881110a5a1c56b4055910a0152122c4d717290156005863d11022d142e8800b10fa2b5c31e80550a32220412245d199b62cfa28cd2e1120a0cbc3f38e3c848b002c5a28b27205a2bac671824480ab1df402a424580162d1441b8d7700162d146d18b43182a228412284b986a223da122c00b1b462d0c5a28c15113a1f4c50b8617144e1f4449589cb135624fc2fc8cc115fa05a47f686cb14aa174443989cf0b3e3e6c0f682451ca210d40ab80e307760a8403984b90a325382122c1ed1cd20e7430b90550026154430d841106ea09148b18249103a33ca30dc3bd0776038c15388db13f917462dd88790a6e17422c0cfed0eee08648a7889d1f6e186c38d44ad8b0219ec36c440584760de20e0cb43167e1dcc351800f164e2dac39284ad038215f4329840505cd1b5e0738c62880b12a45a18b27151a285c52a821904262b04257968f0cba16f47f68917161a1d844938049288a2aa4025888e83832d0c59f86530ee620f442382e100b22dac104844d151a285c52a86e10db2072c0e092af155202145aa8981062e46dc1068ad7080a0e041b5900316e112b659f8b430ee62dac392800f089a2c9c5468a1714aa1b5c02e8535095a14bc7dc97510dc2211c957819b05c234dc49d808513020c5c106826112360d1c404c0e906f11b5e5a18b3f0ee61c942548b6b001e11345938a8d142e295440482190426086c5608cb3125624bc2be8581134224a402484af0cba2db47cd85bd0d9e1b5c4488b0d098e362c59c878f09ae14140258119155122462e985d501ea13247328fee911f1824281850b09ae0152404c2e70d45195e1f28657114d1a8e5a294ad1efd003e57e800f0d4620245988b4516be538a404cb3f001e2d146d98d908f3717e459346a3801e52b45a2400f9106003a336c67f1f1113363858415869221e2186c58105df200469d400f899a2b5ca7c8e4b04be2bac57e83c716862cfc50b8a55122a0d6406786a3001e2ce43b682ef19fe4dac6fc8f9b2dfd0bbe0f78b76801f2bac57e83c706b2033c00782ef03de19b2177ca1714aa20243cd400f861a003c20a880305360bba404c917200640723cdc73d04be25b4126866c8d472bf45758fc5122a2a3452a871716da522a30dc877067e46242dd44cd964e2d0c7a98afd167e0b9c19d8707073a2a3450b8a5510f2168468587070ee621e424887c316d6084c10d891f12f213349188606899b42d429484cc8c0f1c1c499892f12f2246c2478bb7099b1ef4401829e8977248449789591236123c8e0440d82e605dc08c43938fa230b21c1d1490faa4fd444e41318b2212ec285406990fa01a40988b3110fe2b5c3518b2701c234e458d8cc115fa133459f96af1e2d01a643f838310f601a45a2438397c60e0c43f8ad702622c9c554887b168a273c0524383ad5e25d20c2c2f308fd04c61c181310f3625d2098c60d0262138c900818515ad0e0e47f8974841f1e2c30681270b2e5abc43e8d97009a42c4268850b195e54d20c2caa9158221f430d8b308263183444b887f0726049c0fe887b19ce21f443f820f02622024b6d8f13083e2d84461965b165104c609381fd10f621f409883c519d504c60fe81270c1a0e0c6d1887b0262162c2c882ff081a3d4400981d92d4e19cc0c78185077a06dc09a84ed0ebe08145ca438390f6339c43e88a485ff0eec448844905fe1d6a098c60d112e0e0c09887011da6223a098c3830c1a225c09381fd118e013493881310e06181c43e887b19ce23a46d188a5a11620bc45248e9a672251c206460790f6049c0fe88090c0e1a8443e914706765b6c5cb8ffc8c0f181c07089470ce63a6c0c28e510025231e306888f8a1614242508cc28707183444b812703fa0e0c2858501009a49c4098820f0e061c04334865f0aea3adc206880911d221f4a18440d83fa049c3068c051a4e339c364882f1d36422a1c1c06f0c1a225c09381fd0a924f9437c91550262076433b8f05215e004c43d8eb712ea10347a8888f1189049e3cd88ff0b2e352409380710a962fd2093cd49070618343cd88ff112e165c09390990df204c40ec81df1e0a31b400984a119261f9425e41279a9218343cd88ff112e0e0c857859710f607f443e8caf13ca12840708c6d128e049c09885e50e02231c04b8853273935261c1860d0f3623fc44b859710f64bbc8bb81310e061c042ba887d1a9237b42a780130d4a366a6f6c79b11fe165c3068897070645dc09887031a9221f443d80e11b3719cc036917917e9231e33b86c901263a6c9ce8e6d0ff6231a6a4c0710a9a2fd2463c855118d344e04b80930d910e0e2cb88ff0f3618340268c6d0a1612841c18cc390fa12f25cbcb9724822c4a5cbcb9724822aca5cbc41f170525d63518b3f0f8a226444e86471636368c43f94b68f2b25d43ca81fd1986344c5cb8df515f92e5e4ba879503fa) (q (ReplayFast.packedGroup 6 0x210c3e288a591022a221cac03314fa028403c807700ea014c02780a300a20e54b06877313d91d0e1088a5d006629f43c7874310461d6a3a1c03314fa325c5468743120a2dc45344743842229740198a7d192e2a342cb809d013e1d0c3fd8b7114d20d840ed8a59114a230452581170cee29b40738bf2914b17ac2fb87010d5629b23a1c21114ba00cc53e8c97151a165c9a9878f072a0fc44378867271229a41678a6d083e32c47628b6114b217ac0ec870284d71e7c2cb8e070d5a0fc45218331104a004c0ed874300c21bfa019c03314d209ac53a8b71144e027c05185f9114909ae534826b171f2a345b8c41f2c1d09ae534826b0dba2a2467a84112c1d2d5e31e8bfe8af723b42bd8e09104a306236ec0a1013e11747818411083e299454688ed1c12320a135cb97150100ce050809f014600cc532826b15021db442287fb100a2a34513843911aa237447288f10cee2a2453a86410db909ae1088a5d013a027c1b08a5904d62a242fe811901aa220c530426b842229741b08a5900662994444809d013e2d5c073826b022d2d5e1088a5d06c2027c0518b5714ea2e3c32886e096af29641088a5d111224141f887fb04d629645258a6d0c024d045f38a8c86c30cc45b84033842229741b08a89172e2a043cf821114ba0cc403c807700ea014c027805107a629841bf8bd505125834104876900662eb21b0c0a100f201dc03a8053009e028c0288b57110258343b48361150221143fd8805151a234c1ae86772c050d865ab821114ba027c051879f06c229d42fc86e10c7e3e145134b5791f623945408b5715192e5e3b687fd2201007e00f8a42971f084452e83310bfe29645b8c38b0a4d2d5e05080a316ad2d861088a5d0f1e028404f8a4b08ba296406d8a6896af20143b688449497027404f8e4c941f272c79749fd81ce5dba4e5c6790d06289a4bac9050662230c4608411171e12041e2889f0082231e3c98c488e6719dcaf0426b8bfa2a12108c07500ee014403c804f00a609ac6198733150a1dc410848a58c7e1b82448d14913951cce03a807700a201e4027805304d630cc12f887d10fe58343b590fc8dcf235474d8da08423028404e82108b6b0f74b46426b84d6231c54285b504120144029807500ee01e402789fd2c1915be4ba8a6c84d716d410480a1013a21f444088850e662a145448a6114962a0413582390ade1d7a2dac5b514c2231c5428a0f1512292c540866f14f21df44488a650ade3bc43fd8823103e2a3446188c1082219dc373943314e11b9e33b868d0cfa29b48718a748adf224453284bf09aa134426b8a6d0bde425433b856f114a29c22b7c6e70ade139c07148a5a12a166c229864708163a1433c83dd113a0d445468a7514d21f044524a7b90463c32055c54f0155292e05080a30ef21f144234a0f8b6a29844638a8500a201e40298077009e01d4440960d043227f63bb8ffe918f231c4f2c87b1511231e5f18a6d118e25d453a48c7918e097c05080a3041e2a043ca8842939721f453c49758bda251e328906e918f01e403b807500a6013c43e8dd68b6b16d443f8a848b6b0144029807500ee01e402788852c1a1ddc4418a89128e031c2da8889014202744638a8108164b745388a752eca25d43ad823904e125d63fd88230d4a566a4a3c94712ea29642da805100f2014c03b804f00ea027404f8119110a583404d88e90eee1c1ca35497580a201e40298077009e01d44e5897514d1272e4a3960f110a23a4323841f144d25d61c0888306d62a2444283c51a2a58322dac5b50eee221453c45b58b6a251e4418a888b6b014403c805300ee013c03a88852c1a026c76c85b5199523a604d889c918f028405188c688af028404f841308ad22ae86f8316912f230488092af107e437c15b8b7b16f244148818b5488ab115436d46f38702389a1c7c055166218f445540698de618344ba86f300d223fc1c743d39f8a0f4a231c0271256082c7cd80cf10f21c4c81f43d388c640bc47483d3067a0d645d88ac104163dd452a88911142033c44b48e984be23a41e98f651141240e3e08a4291d30cf44488bb1004e0f4c45091d70a72093cb5b887891b7533439d4897804a19648104463801622441e9833d23ae22845e383591eca18cc231889708a628e244bc33d0b62033c80f44638b62118a3c2ce150d591c763828b028d6f29345078b5686bb2354469843b0d59093e15f939b0e3900b6016824f07a60d742298b1a871f1e7435b889686bb00b444c81fd128d00b643e824f001600b403441afa67206ba127c24f06ba40b481a435d8e2e093c1e9970a849f093c481835d01c20f4c19e838f11d2553c759878511b523a6127835d01c20e3c43e834d1bca1e143c6946c871f0f4c19e838d071e0d644f280d510fa2a7a127c35d01c223a41e98899067a0d341ce8ecf13960d6452580d5155e093c54b49cb90fa2bca1aec8e911320d747d48cde86bb0d744e549e587a60cf41ac8a4b1f210d761ae905713ca480443e87851622553c58a435d86ba415c43e8b1093cb428454d49cb9132251e2528cde86bb0f4c1ae845316250d7647483d3067a45243828879145e39ec2ce8b1506ba02b473c435d84321dac7d6835c91d32d7c43e809a91b732fc78748c78faa211a453c78924f922464488cde914b01e403b807500a6013c02894a913b2) (ReplayFast.packedGroup 6 0xec5c38c6084df0e547018a4c80430e5452680211c0501ee1ca8a4d006a00dc2fe911c804300d401c826f04e20c1c12f803114aa0e54526838d148a00dc1be8d7306f20dec5168a2910ee104420f8a3107de01ec2fc80c3147a0e04010407b871a29145168a3109ae221452083ef0062295403d89d511060eec5288ee500a24a543b1875f0ff61e1c5248d910faa196c44b889e806300c451a838d148a14b430884e3145114b639b8a3c89c72214520800b1472220c73a8a5088af1e3c26b86091d0d00c62e28395006229321c6c38d072b1844673438d949a00ec01c8e0f148200dc6b9888514510e1e35596a6858f190466040318bde00c2119c7811809084601986910d264a6c22982c10c8e167449d8b55133a084402d817702da1704314848f199612ca108c03312aa167429641198f0e153a056c0331ac203dc5d088c50be20dbc88940a396822c2c5a28075179d027e574845315b902766ca8aca80f3024c22440778f3e49f203aca151615014e0cb93cc80a3196478d404f8066008c85c8048806700cc542809d009e0384538404f809e02b4536809f014608cc0198a850c1a0464544864700662a140fe8a8d00a200cc542821114ba1e741c34051809e02b45368033150a07f45468cd71812298420f84e314d1013e08c8a8900ea01dc0288079009e014c04e8c3300662a141088a5d14b20b1c546838d14ea45ac4488a80871b02b45368033150a02740708a7101464ba2163c033150a02740708a71015a29b405181fd058d0e1e54080ad14da01d403b805100f2013c029809d18a630ca119ca75139617d2056c033150a27941088a5d00662a14119838714c202b42da8a68846700cc542809d01c229c41198a750c7e02b4534887b19ce33045444233846600cc542807500ee014403c804f00a6027461981fd11ea23fc5468a89150221f48a4960c846700cc542821117f22972056c033150a084452e838d015a2a344758bf8815b0464544821114ba00cc5428233015a2a02119c033150a01d403b805100f2013c029809d112230ca04ec033150a027443f8a60813b04645448033150a02745388da3005a299204ec23314da027453481191512084452e8033150a1e34051864719ae296490082c7a5d229d204ec09d02322a2404f841f189d08ce0198a85042229743c680e4823300cc43d8a84813b00cc54289e5151a00cc542821114ba1e3404e88e70143207c698409d950200cc5428a8d03fa29d41088a5d0f1a027461a856e813b028405187fb0f8a210a019c03314ea0144029807500ee01e402781192c1a08cc3b48a7d013a027c3a18a6d09ae17e479786770bc217a430489fc80670144029807500ee01e402781192c1a08cc3b98a810ed229f41088a5d00662a241638a690662241413583f114862a343fd88230f82076c52542c780662a24028805300ea01dc03c804f0232583411987730dba2a02019c05100a601d403b8079009e0464b0682330ee62a042cb8033042229743b48a7d04a2094c3b288f9003e29a41ca88670fd23a5416384571a620bfa22bc05100a601d403b8079009e0464b0682330ee62a0447c821114ba007c53480330472383453242c7878a0ffc163439580a2014c03a807700f2013c08c960d04661dcc540876914fa207c5c742c788ae2992119c0330422297411c88a51a5229f41288253128e2a045b88a69066227b4119841106ea0dec462833b01ce19dc53083ef058e29b43a180f114ea1bcc52c42c798f617a2119c21114ba251c540803304720144029807500ee01e402781192c1a22946948a7d0f1209441298b7114d227b43838233151223ec1fa888314c248346b98a6d01ce321c1dd8c6300260b1c15342338066084452e823900a2014c03a807700f2013c08c960d114a34a453e825104a62dc45348947150227b466583950ff6208441188c1173e023433b850d0c3208cc538439580a2014c03a807700f2013c08c960d199618f468a83c5042229743c4803304a2094c1988a0f14e20e5453a874314da3d3c82a80e30c690e56482848510de076c1ca4a0f80a2014c03a807700f2013c08c960d0422297473a83f114e92296028805300ea01dc03c804f023258344a38a8113da2a345138a0f14d2583c2088b610af629d473a881f114a2a225b0c0332d1a0f145de83ba941f2a34028805300ea01dc03c804f02325834019823911de1d3421c8c331b024fc24f6c05100a601d403b8079009e0464b068707006608e453283431ec621e42ce8a26928f0144029807500ee01e402781192c1a028405189ec914b00cc1088a5d04a608e4050809f114a104422e8f0714d210e453248a58066235446e88e3278a283c53a4119928e2a0403a807700a201e4027805316c22214530809d013e04641088a5d110a298419d80330472317c536874314ea0de40738a7314d216d44524b61972e30ca53cc76d0ffa20f2525c89f19a6230a4a3c947042229743c980330472027404f8a4b14d20cc44828c4914f23d8c532888526d22984b17811994b203542fe811894f3251c1088a5d149629a4482826b1519292e01982391c1a2dc4532857b1519251e53a8881151217e44a343958b1e004a019c39514ea00cc53e821114ba2f0c507ca6d0e8717cc50743958142028c3a18a81072a1fec5b08a4b14f12d863b991009497)))) (q (q (ReplayFast.packedGroup 6 0x28bc05181b9913a433c1eb87db03a227dc0dc41d1990200cc3ed81b980be267c0e8419f894a027c45089f9014700cc01084a511122d245178b19157e2c2c50980a31649052e0198021001628bc01f838103c6183c478838700c6067c1e284030b22027c5028fab068619dc31e887911422c6455f8b0b142646f4116862529ae052c264419f8016367c223837d0906156c22286ad0df9018e1f78254808317bc583400d801a00fc1c0810b11122d240cf88830082569c03185a5006600848e78e1f23ee2e842cd8c810e2a1c34491893b13520b3448d4063ab4e22245a48877181a06e40318b24837321dc3418c3b06de1752031c03300420d1c1a288771c3e22245a4810b069a320432d8063085e0dbc49b8b550bae250c06c869c80c700cc010834710ee22245a4810b069a230c40b90431286221406c83350b7d01064448b49037221dc1a185bd018e10141b58885025e018c1dd8411118a50ec020889c880b0f141f788a115d10cd60198021068e0d1449d8b551e421a742578522859b03dc89141b9804200cc90a91cf03722c0459289ff17424064450889d2bd64fea0dcc0330042473c90a8fe3126e24ec5aa8999129e06e44fb8ab11616333c0e885a1200603ec20241d18b7647242488537096506e60198021239e48547f18937133247dc8c3859b19023534341849323d602b4259419f8216220c0198b0d164e285c4448b49089a1a8c6d98b4529ae20dc4508c2b2bd60dc4160853716f63cac4db8454807b00842f88e210079042656e903315bd028e32186b9045a0742006c03f03c6183c006888309c601c42928591021224140518a230cee344c19a8381069a11340cf839d07de0b3423f81b90822231452942cd96322c2c5a28cd51679028e08489051106138c2c88525001a183c0f186cb007e0e041a6844d111218f42a4819f073a0b3428084bf0372028a1b1cab10ef22c1a154c0330bde320429641b9855206e2166c39d089a06e41548075161623041668781169d0aa644e80330042228414189f715fe2c1c9af92cd02da084489342838bde15ba0dcc033142e2d145868c2b114217bc29641099106138c038800d0c1e078c01f83810212367c1f7819e82130e04006888309c6164439b82830b6a37cc2a6860f03c64f9438081091c1614044298d8d0d9204dc1b182a91cd613443ab820701b9042639b83811106138c2c88df303c6183c38086770c7a01c401f87870bea031c09b80e70372042438d8f5b025d1cde1c085b51106138c2c881e30c1e1c0433b8df30a9a18f401f83ef090610dc009857910be219c3c88737018e17d68f88b0d181e2c12271c60f080600340f186cb007e0e042718597249e0a0c339888501be1cda271c381110a0e3c1668aff160e2c2c95f8b02871f2c6c5a28b3f257e2cc2166c021006628bc70f85ef19022e841668ab316322c545888bbf203257ac96687d5126e26d4495858521a10b360108c810bde387c34689df015a039c5978ee9026d067e3a982cd033e039c09b80c70bde32045d0838f15ba102c574438f804200cc70f83431daa473c3468075126e0c2458a42cd8066285c58d8b45167e2bac323845303fe535c8678d9106860f5c2488fda833f3d6c56e85ef13bd003630781e3001a0e3444195e10d9600fc16685f50026162c37d819f09c60e3c70f87f72429067e0f1800d0c1e0b3401f86cb071a578420188830bea004c2c586fb0c7a0e044428737018e067c39cd1f116151cde1b5813700c64fdc1e0419f8c7a067c44e45f58806064c73484e3804200cc2fa8ae915d62b6c4f78aad15ca4b345d085ef20321de44918b5513761614af584e28beb00cc0108617068617d47ad91cf08521ce45b145f5806600841a18a17168a2c344e78b3f295a17bc0ff91f7219e227444f85a50e2a05ec1d8438f871e2d12166c60f03c600344418381012649fc022838103c6183c1c684030c225784365803f059a273c575928f0be90b3601980210702100c30882d90c2e0b3439b83431eb610a45b192150e73305c91a89310e72256443c87b10e870eb41d9816d20a51cde019802105b22ba456d8aad15ca387c5d090190ef2248c4dd85851b7e1b7620888bf1e2a11fa166ced50dba2312006c38111121a8435280130b6a00341c086a10d4a004c2da860f03c649fc0228677007e0b3476a88c50dba0fbcabd46dd8822184423f8adb155a2b941838d610ef20dcc1384611886a0eec178847e859b00cc01083810d421a9400985b50cee00fc5608b0d167e52b46b08779113e227407b817b059a17d64428b308b6b183c0f18597103a493a2b7c03319024064296d1e726bd138e8698b7a872b167431f88de871b164432f86fa870f23c40f187852bad0df624482cf1b3d0a0e30781e3120a493c9f9881d090600e4356946f03761b22137c55b1b3d01ee0f183810dfa0e1c6f986a70b22004c2019612807723c435486fc8073165c9f9881d006f1a9c3558012806b135c64c40319946004a010c03114aa00845188039006e358a010c395149a00ec51085fd004228940188a55071a291401c8035006e380c26b837d0c220dec08a8117145a28a420880c7037e0fbc1bf836b050611fa01dc021144a0e34522845704dd008601d8a21072a293401087771482221403d8a28807700841ca8a4d0ef229241c68a45006e) (ReplayFast.packedGroup 6 0x5124097834302ca177c00b93870ec5005e444860926c21e8c117801708fe01141838d7504e62aec55f8c13156d0596a248609183617949b084bf1aea058e91c88731a3639e209bc1d7020204da05cc203044e018c037805b001a18242e2803f021617840f5907516ba12fc00c80130782042425f843b017223744398e791d7a1fec78040b9a92a02e2018c8ef1e1600c206fc0190782037a08dd4db28c1037e362947f0305018e02d800d0c12018c0b280df0236067c0eb86c502c63c120cfc0df001a18242f2811b01be003402d806302ca182401f838102021b14782856b023a14041b581b907020dac02d806d05960b143a2847f078251ba08dc0df1096003206fc00d00b6018c0b288830c1200fc1c08889097e135c26784d301be067c0ee80730bc6046c05f822506d5067e44485c50702042c44281090bc604040098435090611fc194890681bf0e0436285df03ae06ec09b848308fe037c5ba890682cb18241c0819f0d76065c35e843b03a207740398321090223bc2cc822f099e177cb2a8165046204b42858885097908c61b58225018908be30485e50242005a0e8c19708761aec304803f0702120c23f88ef0642166403980df026e0dac2ef8501037322147148230833f182401f83810bc207ac53185e309a6004c4428ca3087612f42cc850b024211fc19091fd11b9018e02d800d0c1200fc444806303ba075c03981b9033e17840e884d30061067e0ee8073007e0e0444486bb032e0c8421d848111de232c2cc819f06420e040ee86091112052c2f282c5045e039c0908745060a140c5b2823909520de41a186368373075c02d8883001a182401f8381111206e4351890703a219dc36288c509a610440a582cb09010746425819f89ae067a0dcc1d700b600342e2803f0702042c3c38791065e06e424081d10d8a004c4258435045b12fc08441d18c12134c425814b05a61e5a0dcc32f0f221e1c006876500b6075c304803f0702042c23881b9109619dc0a582c51e9607441dd927683a30d0c76a876110f1052e0a5836a837321443c887870b8a12fc269810900260fdc15082590609018e441800d0c120e044448063099e134c2798173027604f408080df002601cc190822508fe1224222843b10b2241a031c05b11060034304803f0bc20e0408588890cee018c0cb843b090611fc0ac88cb06424dfc3b1819f910a1e8a031c06302b210444628b1b164e17e43f341598906218423f406391121a8c4838de11189016e1c0805b02b2100c00686091106028c0cf81b90026178433b8063065211fc208800b110a2314a1f41b98c121ac42f0419f82021ad42f34183a6c249dc053943e8147002c00685c5007e042c25f84d7110a042473480a282b3016c44188890016003430485c5007e0e04085807102b2241c0318d9f07de178425f84d7030505ce06e80bf026d0566038800d0c120e0444497650b2605641f78e690c22028c82a85010a92574a0acc00d170e164c44497650016003430485c5007e0e040858159026e05cc28084bf03072214084417380de316c29e85490c7105662c988892eca002c30485c50216221408484bf0a1204742f24109a6c2363c05380b995c62b844ee8aac814f00cc010834316c63b542148f5b242a159405c8f3280b7220c444800b001a182401f805b2eca04240ac84bf09ae05cc08d888526c2363c2f180a7025d05ce0eb800d09a6004c19484cf09ae12fc4449765021207740058609007e0e040b9840300e60dac99f8225045e04bc05f9361027213b443587fb16c6363a0b9c00d09ae12fc444976502120774304803f0b2605cc33b85e30242223c29e8549297105ce0058885025e4d8476a8d8e82b35d94084860902b2164c2848163824217920acc1dd0c120e04201867500e605641b582250bca048462d80bf1dfa141a0acc6090297046c2f2410983ae028c0849055109504261f7803f070210d472883bb05420a94b6c861b01c604b49ee40a387de133c2698013086a39441dd82a501c5016e0eb800d0016220c1c08889120e018c42584d30146016c00940a3801a220c0eb800b037e042c22684d709a6004c16c888500660084351957d063e59840ac85f90d120d0c2148b4f199e4b645fd90d920d24102031c00d20aa19dc00588831112241c1c0806300b6002c351957d18863b5415740639106222448386a3001a0e0426b957d00b70fbc6c1400d91060034005803f0702042c1a6844d1112052c5a484a50372018c0cf80a3082210ec21e801300b62b7456f8adb0cf2042202dc0210066154441b8889169228bc1a18f0706ee08e49a993431aca1ae407b8163126e26d40c1805b02e611520c1c033004224dc4a180d90b79058e11f824b1571028e0198021089a042c005819f078a23bc25288891692120c24081bf03ae0ca4009882511b219dc08480a30db62c3c4ff8fdc80c723bc005838107de2fac21c8063030612040eb832f02c6006406e861a837322245a4800b094a113411a81b903a204241f78beb087204fc1dd822d08fe06fc36d9127161d08b617882c283a300cc4448b4900161294517834d089a27e40e889f715fe2c042de8453199e05dc0ff935e83a3002c252834d089a228444e81ff055106e601984a511122d24517839d0686067c0e881b913f10746019839d033e0d0c25288891692)) (q (ReplayFast.packedGroup 6 0x69c0ac89b302e620147739723113e22740bd82b30a56186409380030a291b7640290df107d1b363ca8d248d7b08541f18d848d77317450b46b79b4a2ca2359cea7118a2d1234ec7cd074519765a18b3127e22ce2319c7d30fa2048230dcb23161250a433c800b162d184621e959d227d181e0c281648beb06e44ac45e78e3a2c122efc24301e227a41bc8431085e0d141a382550bad17460c181208b6b058c09045a993ee2c2c2028ac688c70c1c9b484808043008479040ad804202b2019c0210066118a2ccc0330d6d093e019824e8a33008401985188b03008401985808b2700cc01086068977008401984ba8b1300840198c8a8adf008401986de872700cc1c9456b804200cc91a4565804200cc65a455b8066008481d43b5804200cc1da43a5804200cc1d2454d806600847e34549806600846ab453d80660084823452d806600845be4237804200cc11b4507804200cc80b44f3804200cc4d344a78066129a274c03309d1138e01080332d69071601081c487f300cc1fc44cf8066008481f44c9806600846b3419d804200cc0ce428f8066008414744c1804200cc8c444bd804200cc26043a380660e8a25ac0332abd124e01986b28763008401983b0891300840198ffa88ff008401992c8875700cc01083aa825300840198128861300cc184447b806618ca015c033004200aa23cc0211a4511c60108f46888f00cc5bc444580665b3a202c03300424aea1fbc02127a50fae01980210cb90f0601989be874300cc0108d20871f00cc882438d804200cc8034387804200cc6d6431b80420c6a1bec021006658721b7c033004225021b4c0210066586a0a2c021006605121b3c03300423faa19ac021234d0c86010803320850c7e01080331f650c16019935e85f700cc0108f4085e300cc9ab42d380660faa166c02126750b2e019802119350b1601080331e210b0e01085a88553008492942a5804200cc77d427f804200cc5b6426f8042297a12dc03314b5096601080331e6d09560198e80847f00cc8a542358042400a119c0211f3508c60198fb0845f00cc0108f56845b00847f44227804200cc7ef4225806600847f74211804200cc8334207804200cc6ed4203804200cc8204201804200cc80441eb8042425a0eec02120c5074601080331e650706010891e8373008448e419f8042245a0c2c0211235060e0108b7282e700840198b5482cb0084019893a82c700cc010893682b300840198922829700840198930810b00840198084827300cc4904137806624ca02fc03300bd04b6019892e824f00cc5bd4121806624aa08ec0211225046e010803318d1042601980211259037e0198b8a81732bc43668aec814745acb578126813f183c937407b86862b9a037d50d1671016e59c8b310e0a070200bcae7179e2b6a006c00d0c12005c02d84d700c61aa42f04063801a005c304805b217a40c41c080391106018c1e2840307de16440378bf32856039c31e8233071e22847ad8ae880df42f426b8cad071e364c04f4063801a005c304805b217a220c26b9031070200e403186770d4e32b4009838f00b600341c0803f002e078c26b88c10ff61d8c77993cb0309018e26b884a80b7003400b81e30c12016c34f838d0806028ca0b405b8702003400b8039110600fc02d863d110a222408d405b802e220c00683810072016c1f7807b11e20e740f1803f110a0e3ca208a230afa3db403188c3169e01bc6138383165101be0108a0b15762c545998b2b2bf60842031d3610dba22fc49c8b2a8073078c3048039249d016e0068017110618242e2803f0216016c201806300de221403d88f1071e59840848e731eb501ee44181e30c1200fc1c0826f00f501be30486e50dde01ea031c00d002e220c0f18bb50b8a042c442812f014e0e3a02dc017110600340f18609007e16445da805b00c61bec33b806f114255f4529406faafa2b0458d8aeb16721d84529862506860e845c14063801a005c0f18591176a222430485c5007e042c2a488850f465acc084405b967a2ba459b8fa51689005e00b83ef08060f14006888300b61294304803f070222141b3812f026e0d0c0378b8700c604e407388a106f22afc1218b3680df04bc1a183c5094a02e426b85e50bc2039c03780130d8a497c772882b087611e47248304817312946ba88a1163209fc5974063878a18240858593170e01bc00980630652048423d85e50bc613cc70286c480df04bc8ba90750cee22847b440638b8a004c0ac814b045a178200bc05b1106003430485c5007e0e040858063002e0dac05c84bf09ae133c26980dd110a01bc096811d0bc6037c0ac8e9b0d7a04220acc0130d8a052e4778e1481bf4d8403888891b3e241c35e814a80df4d8425f806f01be052c0eb81010275052e0378019002639440978d750686058a06fc0df0bc604ec0eb86c5002623bc19487f281bf12fc2e2810b0202177c3a280131946394408440b98702005c1b5806300e200344418609007e22240a585e10bca19dc080811d017205cc44290ab0eca037c28184a902ca1e1c0ac841104b6081c17d8197290105966cf87a3120e232c779819681bf16242c980132a961e8a05cc4b527b6140a00bc06300e200fc2e88209044e080c10080b906d2018c037805b1106003430485c5007e0e0408581370032037c1e081970876) (q (ReplayFast.packedGroup 6 0x27ec220c397219a1dcc09b82fb12d228dc09941bd8cb6479c0de4397a04e1b8a13bc8851591098e00588bd15ba10e48a18aff197206bc478920b11aa1ab417e920303fb15c456441b7a16e002c0d9c881163106be59c800b162504d6588800b166104ce07c8377020f069c6b040c5981a40642da40af86e607ec4628c1702c6089c090901906dd02a619d80d52c6e16f408a8263126101560548055139e02ba02ac0550f023c3426b875f060241545ed85e8815f185c4408b4515522c340788ad71e72247419d8aa900d22d0c8d080f10bfa3d248c081a7029611fc4c9902d086502a64408ad70ec201a45a18aa90bfa03545a28a530b7901d64428781035e031405481b718c6110421e81ad119a0c0c40f8411015e01d40fe83970fae08e4083938d09e213b438040758016220403a8ef4815f1e0406280a908824bac21e81ad036e20a44668303103e06bc00588bd10fa115c02589cf026a2d2413b81330366220425285bb09521cec05796b12ece1d5c28242778882031c4408610826b1e04b53860f026204d40c78dbc8367082413b8107097e26640d9809d122a02e24ccc99915b506ce00b85d3158e245457640c5910a3d143c087592dce4d9c0db88810366134406280c708824bac308c9c30c220d62062c2510189266600b8adf0cf22b7203ad2eb2b3a51dc1e98453159100b6016807492ef208c54749499ea20a9a111c2230f064c1201ecfe10079251e198848117ba49f40d688229283409c4018172816f19047279371016d077671086d9113a22840ee8533060924ee3f291249273207c3be8f76926f135c9e347379566002c5604001800e000439b49338496106c1ba483b8c8e27ec32c812688bf1074155845a833320ec1da84590332117a127c65b0cb227ec43c824f113d24c632d86590b7e0d6c1ac904903ea0f8c497ce5702590d3eb1b860d162e17f406a89fb0b7e24bc248834f18c924be06a85fd0b7a196c32c919f025a2674090892f06b244e40f98182925f17f406a85bd0cb216fc1a78879209212ca44dc0d51ae203241af833f03060f8c09042ed86d2048409388c30a7a25745bf42b584860dea139c6510ef20c54011827305da0ad422c93151136049c6a98dd5136e341a15ac3150ef20bb415a8d9c85db0f84ac942b58ef209cc18a80230ca20bb4040819908be226c5c942738fb60ad2011c023004e09ca176c2ed1002058c8668120907320e42ac889f125b058c1ef8120807718140f1803a92572a6c56e905908520d0c722856a9247107c92a8c6e924323b4194884f143d247e21d843d002623b4412835c923b0cec89d491b810a260248bc50f0c8a188a489c38b1d6123fe2cb924f11eb51f470c48eb866258ba473c769255241445d648df981e2ae2212c6550849232e2d380de817f06144d7401b803602fa452c68d181a22443128955029900b643e88a5211600b467348a59b46183444bc64711d106e606c81b9129121fe01480250b810d967048f0b032e0d9239bc73709651bb62f6909518063cd4974416b816205ac0a645f581aa15ba1f6c65111d1083e3d288c082c335a456540e58bea0532070c18512ed028e2c5801280eb039403a80e110fe058410780a317c65c6a107c20f01c2039433b90852875083e0b080e50d650586072807501c25abc5538be316160584a1d8d5882c32d1c10740e181c218342ce90fa80eb01d45f180e502c22c9407083ec82c301d4376860d0b3a21f4597887f15aa0cec5f18dc9166d01d603a8da301ca058443f891880eb03945a2807522152246245888f8be205ca3c5c78b03a5222619081208fc330bc3f04335866a1ca23f0c1632c091e2e0a589608c27161402f89ba81cb32f43c5800b0c1a039443f861315aa21f4ba5833b180a1f8458540e590fe2a9c56a878b03fa2c9400580e5094a357c585478b8f1632f2430d119090521664b5817284fb09f459047f38306258a2c6c0cf01ae174226ad67504a903be21e80ee870f33841c3444ba85250243b9844a861f04dc4c0426789aa163428442658fe62c6c211802f04ca2314461845d08b6226c0d287fb06f60ddc11c82670486098443a8b130e4e2a3c588426588460c3c4fd92cf06ce23140d2802f084e04e44a4812108ba34341bd8377046609941a385bd022e03623f9c6cb16362bfc3f9836f252e1084589884b975e230a3f9cb1b118a109c58d89fb258e0da23d1c3df25b6227a3cace1d0a0d1dae3c3881f02324e72306c84b10fa2c443d18b190c1a2acc3ca8b0f0fe62c543b595a890a337a4589476b8c1a2acc43e8b110ed6083c58947f390fa2c44306911115651f9e40581728f2b22247d3887d16221b2c58c84a50f2a364458a47958f2a2bfc3658b19094a21fc5648cc11abe2bbcb578a9a8f2b1834559887d1622339c19d821917c62c4c382876b1f31183643d87f3094a2d1c3f984a503fa18343ca80688c1b1fcc252860d10fe2b243f984a503fa01a458c8d0f0fce2bba425c87f15911e56360879511851fce43d8b1910fa23a23f3c9fb08091e8e4448fa68f3b025c04980cc8f2f076498881348f1b14f4090478597ae37023a9c9a502c91cde02f899e8e3b26ac090471b8f862bca16ec2dd088d09f613e8b068dcb25cc0b946df82c6442207ac0f50305000e3b680030c33201495788c08007315c3b686dd184e) (ReplayFast.packedGroup 6 0x30a21aec60d162e0a0c564883708ce2c6447e86f3073a22041ae8b1116361c1c3e18f2716d6342c4608213043636fc5db8ba305ca13ca397c38315651c764408bbe8de71bcc2338b1911fa2142379cf9715b914ae3068b1713f623044618659024e14ac4db808321be4292233c60d162e20dc1418ac9089a27ec3e284671e4e467c6328cdb1b7e315c1f2846f05ca1964295c1a70242049c0b1897d04de5a949bb88aa88df1edc3dd87130a56157438e851488cf028c58d88f111a90e0e44091111621028e05189970de5028e397846708de2c6c051838316291cbe2338b1b082224143974383963210441418ac90d96230c60b880d0676485467b856b1d96078c1c140a388ce2c6c2378b19014610441418ac90d9651d43e0889d0c7a230c46286770dfe0cec90a8cf71d1a078c765856a88df119c58d80a3082211bc4cb8b1528ea23d46148bef1a11265e2338eb5163511be233846f163525d62c88bd688df11bc379c597162910d621a8bd888df183458b857d0ffe34ec308446788761ab447888d281470bd4233846f087a028a237cb1b08de220423382f505062b2458c858b002610dc379446f88ce15f42cb83070c1a2c5c58a8bbf1e4e2112233c46f0822119c397885186ba2c6a397cdbf16290e0e19d860d162e27ec96688c50cee1c042f5919f1aee33dc90a838288cf119c17a85818d5a19dc2088f3c88cf0cc4559846d08ce11bc3068b1705062b2422689fb0e021bfc2f58ec90c7a2c64397889d1aee1f042c0886716221df4048472f88721bce1e98adc8dc72bfc306899d162d0a0e3718b15120a23343068b1705062c6c4288ab312ea2c4c3b88243132e266433b86a90d5a2bfc41383290e5e1bcc4ceca9b0d86341476049999c5e23624cbc41108723c1c56e49758506215e4958b1a90a31b8c58a8905050609ac58d47578c1a2c5c4fd8aff145e4b04af580c48bbf2c443b48b1285071b8c58a89050bbe1fec4618b6308222b741f7887d0eae1b8c58a8905119a177c3fd88c308222d8c56e83ef10fa2acc46086770506214444e81db10ae353a43ec33106fe12023abc60d132e2c5a141c5df119a1b8c58a875705062aca3abc37f0ead0a0e3068b17119a1b8c58a85df0ff6230433b8b63120a0d34226859710a2076c37f87010c7a1804450828315fd214641188508bbf1b8c58a85df0b2e23344ba86e3162a1b2c39786f310fa0e74482844d10de51d43e0889d113e24540bd834d13f6266415e8659071d26665d6878716251cbe1e28403113e16543e094748bbf1b8c58a8331156625d42ef901510a1177e3068b1712ea1b8c58a86cb001a21f41ce8a9b0b2e0cc4559890513f62bfc2fb899910ce1e1c3c88b1316221cbc2ef49998c1a2c5c0068a9b15fe17dc3718b1506622acc19788cd069a11344fd87c1113a227c31e817b133201cc3f2852516220e3c10b92a29333165c6848677145e351a4bac6e3162a183458b89750662265e5598777122925d63b286e31c562c52498d2af06dd075615581d4925723c44de94a906ba20a400946e38dc624564428b108dc723341a6844d0c1a2c5c3b989fb18ca342c38392a3199605ec15e949f02421b8c1c784af06920fda466c883163121f656e8fa3125520e609c89608faf16446f94761888e20fa184c7ef02c60c223abc7fb12e915fe58d88ed06c9113e20e817284e7183458b87730faa15fc41f844f221a36442988272889f1d042278d148aff20043ab427393f6183458b87730faa2d7c44f83df1b2205ec2bf91e1024e25b41398bad0ec209341ba844f083a20fc41c88468ec3183458b87730faa38946ea85590ead15fe3068b170ee61f5443a8d91113e1c9c0bd857e8eaf183458b877313f6319c68a83e107be1cfa3a0cd03068a0dd239fc7d519b64a8c76c8707100614d4090893f135648643de81f1053d09ce13984b48e3f340c12646e38faa183458b87730e0e172e36388788aff183458b82bd0faa1dcc4fd887503e60d1c177c4c10e4906560bb838e82e320fc85a8446829f104c1e3860d162e116c19e835902e2172c8418459240a24544fd83ad1ad607c40ca80b105b6053c4ab895912ce04e40a5821f0afe0bba2e5c5cb162918464408b108b9718341e3834d0826113448a8e0d08b2082411c8261060e265c55940c78e2e22643d040af8e220612048cb130676031c04880a987c643241ab409196360cec8e7826d1aee27ec3088249012205cc41d8fed040102465778611012227ec3068b1716363764559833b239e09b46bb88190772299c6178c1710e602bc587841101522a6c2e58b1503fe111c4224091849208e44fd860d162e2c6c6ec8ab304da0cec5778d770eda1d0439f8b15118621e41b0837305e208cc3dc8a9b0226299c048461193f6183458b8b1b0676473c1368d771ae60e0c6288561183d0e0e0b181730296048441d8951203222747f685371bc603ea063c60d162e2c6c19d91cf04da2bbc5898d7713f617f40638ab30ee21af4121833702c624944bd8121008e07fc86240c78c1a2c5c58d889904da0cec8e785ef0bf215ac20885fd15362c3c0f185eb162635dc4fd825f071629cc2e58ea101ce2c540638d7303fe0e0c8cf835b049224ba282c65929ae14dc8c244f1895e1c7c010887889db09cc66d41bd8c1a2c5c3b985ef037a1f54363805104be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c0908127138225f434c807f09bd0a0e22d889f08b22284954883b0551093e58d8883163223b40518aef0226165c18b83cd17fe104c22d863d1dfd06f63068b1701462bbc2f585ef15fe165c4418b19037a2c6c2bf88ed0a862d5c56e41bd8c1a2c5c2f78aff01462bbc2fe8a9b0d96107c4618c6f0ff6405458992970ad600bc0d2845d056a0dec1838ab304720e142934033962a00cc58c80a315de053c56e857b1636107c4408b1111f20cec3068b17022627ec2cb81bd19ee48140738be115fe28bc361860f0df218f470c88b30ab6158c6868ab2837b165c47c81130c1a2c5c2f585ef0bfa36dc37c8aff1536077c0ec88b70c3e178c4a287451ca100ce0518aef07ba0cec660889f0cb619646bf8d850b620afc019824e836f165c476876a82bf183458b8aff13f628bc2f792cf0189044e0af811315920cec3068b17037a23b4356828315fe165c82e811915662c4c12187711ae61c342e788788227028c57786ad036e044c4418b1905be06f418bc57b15b90b7e20982de837b0c5c2498b190c1a2c5c58a80a315de2c6c0898c6715ba0a0c57f86771ab22f3c54d84bf111a1bbc0de84ed156506f630780a315de06f40258b110f321422249c317163606dc089922e887f09443c7875a862f35e458a42df86860f347068f03075a08e471f428381462bbc354929d163506de33b80a315de06dc1418b1b1e4e4a02141c1b7162a1604354843f15ba0b7c1418b1085bf028c577888118ce2c62141cadd068628bc79141b78b0210440af88cf087e2b741a1859720ba04645598b831625057e33b80a315de31bc58d41138ff619dc0518aef0d96183458b89fb0de62c6c35486ad15fe209c4158b1516261db40898b190f8a13da089cb150c1a2c5c3b6870d01462bbc57f89fb11022c443e18e251566342c69d93f10e9212a42be84bf2642124a075c8831591028e0518b1b022619dc42740a3822619dc0758b1501461fec3068b1705062b2436588bd11a21aa43568aff05b220ac17e8b130eda1c3416f8a9b0bee4384262815f077628bc79f8adc82bf183458b844d078a31940db8b112222057a16fc0a302261ab44158b130e1a183458b82f711a223c43fd81e3090e0e2c7808ab282bf1f0c3b6815f1a163b9c90c8529136626ac4c189b5062e1614420411381d62c543068b1705be2c4c05187fb05062b24226811316221c1c13144ff8b4e21e2131c15f0eda44443e18d0b0f6a20fc4038e6509fe4862089c2831592044c58d888116320f4c131452b932a10ca203c7db255d0b7e42b811381d62c540898b190f8a14aa089c2df05062b2447e840703c62a6c08988bb078a0fd43ab41138c1a2c5c1418ac9080e078c54d81bf0c7a1bd43dc85fd0b7a28bc6f38112880f03ac58a828315921cbc47e80a30ff6177c70c84070656377424245df91fa0b7c3c285910dfd0b7e3e0852b163203ac58a860d162e028c3fd8283159211342ef81e10fda2c445df911118ae36fc416883f255e069c16f891b1155177e3e0852b163223f40758b150c1a2c5c05187fb0bbe1bfc2be871d1079177e47e80eb162a386475a81408a5703ac58a80a30ff60a0c564844d0d9622748cf889f07ca14aa075c0a30c1a2c5c1418ac9120a03ac3e0884d0cd62c64428863d10c61bfc68481db0bbe1f944118b111e96227c3938b1320164d2a431c0a30cee213c58d88270d59213e6a580a28cd7213442789050fd230a45eb866b03c2121437f8303037621762bc801290a337bc07545df81d6028c3068b1703c2076c3f288230bbd1bce3fd958a81d703ac31e8a4305062b24379859701461fecaf0860f0d3619dc4608b1a8de7183458b8ab30b2e2a6c02687b91ade17f42e18877145e12a46b886010a1608643c88b1081d72144589885d0b2e24146f986f31632290c559828315920f4c56e886315360a0c56487b901d5218e2cb890501461fec300857f2b161be2075c60d162e17f41418ac901461fec4fd8aff145e55e48f889b10cb2196c07584cf113521462cb890501461fec428485d8b2e24145218ab301461fec3068b170ee22c4c428c81f10462c6c0ed958b0dfd1bce1418ac90b2e241437988bb1be60f141fa8a9b0eaf427c56e46f394862acc2cb89051c320cbc43887650f221e1c5888b130e0a33c405146f1920a3a643c246698662231a23bcf5b1c8a03a406f435d8676473a051c35d162a19a448280a308cf165c3c888668147119c58c80a306ba2c5448284770cd21f940f0848512422c6c42e83290f820a0c564889d0c7a1c0c37f847d0bd619dc01b85f11be61d5c54d4669962219a41ae8b1508ce2c641418ac907e256a4559466986ba2c543068b170eee1bc223bc35d162a165c1e284770f8219a2378c3f1156519a6233889f163111de1e2835d162a119c58c890505062b24433886d0eca0cc455988a1113e1e445888219248e0d7c2dc872888cf0d7458a846716221f8c3c8931688cf028c1ae8b1508ce241423b86690de61bc442e84848cd311dc1ae8b15120a028c3068b1705062b2447a88bb0f8230a40f08707090a0cc48db8ab288ef0d7458a890505062b241e283f517ae2b742ca87e910da0cc45238ab288cf24142338bd70cd216543f486ff08ee21b2233c90508ce1bcc614885d1ced1bce2ca8905262e1e1443186f688cf241447a88bb1a12) (ReplayFast.packedGroup 6 0x14c0c98677163209cc5648b0f13f601f608488c080a700cc0088b19161e014c0b48cce80a700cc02986c50af20244589809726cd014e0488b1300fa065c4158f0d00222c641398ac907a62c440488b1300fa065c16c860d0066004458c8b1704e62b242268b0f13f62b743a68b15177e1f5432b80530cde20b40b888010e7d01f633b860d0066004458c809116262c5c1398ac915fe2d2c35f879d1b4203342a883d315ba1d3421c8b15023e01f4051411f8aea004458c809116264f44a3f8e8f1ca500464408091162608f40088aff01de183458b8273159200cc588811f162a23ec38381d70d8a208c1208ab312be46da120c3310f123aba0ebc8fb01222c4c11e801115fe03bc58d824103ae0cc47df83f51daa2b720ebc091162608f40088aff01de09cc019901315ba0fd474d411f906e0244589823d00222bfc0778b1b1e4e0244589823d00222bfc0778b1b04822302077d261032d004611e824101222c4c3068b170066171435f88e5002210445fb88d5162a1fec6d0811f11022c445d287c301de2efc41f40ef9566024422683070d0203bc371411f806608f42e286bf11ca0244589801108222fdc58a827307062b22008c273159200cc0488b13047a171435f833b06ea08e4008843d28fe0332008c01104e62b240198091162608f42e286bf11ca2fdc1c18b1480230244019823d0b8a1afc1398ac90c1a2c5c58785f319ee1b0c07b80f906760dd447289fb15660e2c1a788d51b42075c08f83c507ea004456e8a0909790d3e0488b130066171435f827315920cec1ba8239087a4ee4066423d81222c4c0fe8b1b047a2bfc0198b0f0c1a2c5c745824113f628bc44080ad162108f60488b1303fa2c6c05f824104e62b24460826d102a08f4308425ba3661d0a120c091162619dc01981fd1e122c6c3068b1704e62b2405f8033161e1a1c34489fb0676473c0b98165129e090443987150e265a8c113819f019e3f2415e8358848325cc1398ac9067600cc58786870d121a0c33b89fb187a21e42cf82350482042c07d83771ae622fc775424181222c4c1398ac91536318cb1b80e703de35ca11ec60d162e09cc5648091162600cc58789fb0e0e08f4559833b239e21e40b982351c36115c3dc423d8e0e08643bb8fb70e523f24848882d2d4613020fec8e524c230dc71a40bf80662c3c30685f9162d024605f8091082210e45e08b1a8123024458c81fd0c1a2c5c0198b0f017e09cc56489fb047a2c543b6870d0ffa31041208b1b18ae299c344833b05e221e2120c8e511aa482c0cb82fd242108f60488b1903fa02fc1fa860d162e00c411e888107762c4414987690e0a2c6c0198b0f0d0e203c4618fbb0f7e29dc62082e9092a14544b9825a847b07f40188c0f163507f657f827303f902d647d83f508721b9c05a41b38e961d3c38784c6817f06cc588870504e62b2456e833d10f2183458b8033161e06cc588876904e62b2456e833d13f628bc2cf85a1047a2c6c0188b15174a1ff41868213017e44aa0d9c091036508f6407870d10f21d246078d1d23f6299c3a98496812309cc5648033161e02448168adc81230d543068b1700662c3c1398ac90ca209042fc823d162a27ec45083e3069e024451743558c1a2c5c0198b0f0ca217e411e8b15113a14dc9ef809180621cf41398ac9089a02421a7c8790b7a1c44387858c848312e4450423d847a097c12042dd8b06428a120c60d162e09cc56480330eda113458789fb16ee1ff42128d9d233e3a4c16e423d8c1a2c5c1398ac900661db41ce8b0f13f62acc1a7823d04821ff421287c521825c8c749813705290d3e3068f9d162d0c5e3e9963e85bf1f4c863427786422d8a018c8ef006218540cb403191de498c018427391062c640198885094a23a2089c29b08dd028e588870700662c3c4fd8b190f42227c1e28e210776332c14982a70caa1ef415681211356145424d84950ba501f63068b1716221e8438391b7087e2aca029c60d162e2c4403e8ed88067028c57782731592053c56e82df022600cc8ee8277062e2a6c30280528067028c577803304e62b2416f8277106e044c18b8a9b0c0a0d3ca168b18869f4de48f6919708222e74af78cf6862f09cc564833b01462bbc0a78add05be09dc8d08b1905db238c300934085bf2c6c0518aef006620dc7938c78850700bc22e42739106028c577803304e62c6213bc27715920a0c46642778c1a2c5c019827705062c6441b888116222efc68b42778c1a2c5c0518aef00662bfc13b833b240a37c467c85ef23d20a0c58c88370d9627ec09383c112ba47c40e9845b06aa22045d2428384ee183458b8aff0bde28bc0518aef00661b2c4fd91e9262a0a0c5648cf70a0a0d3c627883928850a0e01980a315de09ce139891484ef00cc0518aef05062c6413b8273162109de01980a305062c64577942d04ed041e0d181068507028c16f88e3050505e60bc80d70e46132216fc4110226235c05182838d822c6a132d2c70a0d093e672818b97421e520afc5ef23e228642df8535095e04840c28341246101fe2cb8601031500ce0198ac9119a028c5778b1500662b24127841f0c1a2c5c36589fb259e230c6378c1705060f7c03f85c51c3e40640af82ed037b0bac4f4407f81462bbc58a8033159206f4127841f259e0a0c1ef8c1718de22f436589fb04ca)) (q (ReplayFast.packedGroup 6 0x13ac03580b715a21ee456a846f1c9e388445082c11e5102de5638325159612945a5800b00d603dc27585a3013a27ac05b83fb15aa02d456192eb0c7e35143218f83037102de56584a513d62b1c04e80b6864b0c941c3826b15550e1e252843b064a0e1c4788771159e165c08c86ad273110ee21d843d26360e1c236865d1dee1b9a236c76508761ab498d843d11e21294412858f10de219c2368331065e1bfc5558cb10ee2180c5674387870e0c9641c8324870f09ac1c3857b25d50e1e0058aab11e20e1c2088487158e168c43c8f191cba2b3c3be80a0890f1aa43ba93990ff62a0c567438780160dd45c18239159e1bbc243432580162b1c47889eb15a21ee41928ad5082210ec21c931b0d5a2b0c97585511e0e2e141c3823915262b3c0f188290ec6262c2b48d4e90732b44192931b0c0245d23f6cad508de262a3dcc8810f4223944e192eb241e0fd41de88d511ae0bf40da885c8f43002c243ce5d17550c9641b87a126f22204243892b158e1b9c8008325159e46ecadf47a1906e1dae56a92f70015121e47888d6864b1ab400585a30cee1294192848707161daa243c6ad087623c400585a30cee129424381e30ed73b0454940b78b4602dc3e88e4e8ddb137c0eb86110b463442364c08b12ed14ce2ab91eb1f020dba253c83f0a66211218ec679094d0166455831c80af016402b4129867604a205dc87701751ad63c487a0821b1a0c08646738d8a1daa001c7c5000502d601880b48c2f185c36446398c2e19ca00cc6170031148630b8520802318e400846318c62004231ac6350021038e07180108a37146c00846678cce00420aac155002118b6316801082af055c008415d82ba0042332c66500211ac635a80108d4b1a9400846a18d42004234fc69f0021198e33180108cc31984008465f8cbe004225dc6b10021007600e84dd1729129e31f86ec888b009425d405780ae129a011c023088903fe1c280fe8f430dfc4a34795885e48ea2a4d24d0a91177e47689c4899300a426445238bbe148a3b5d74b21d51ce639c84ec8323064472a4297852e13b23abd30709d91d562ce89168b1b00942c64079980e01e204fc09f0a01133e01384ce8ea723f46fd40db8f1e036a260c029098112d601384b488e300a423840b58af602d23a2c8e11271099e3c3826684d723bc13547439042217a39fc78116dd007e47e801e8e5f20844e6472386fe27d207ec78101f91c7603896568e13356c276461f8c02187a377c81f151d0d8e1b184de84f309e428c46e7ae8e1292371d3090a85050e0a18528825704ac0eb46c5ae5a13b2361d1bd09d91b0645784a48d7f3e3c27646819df201a2337ca2b17e119765a984a4896f12dc89b463b8c76004232bc76d0e9518de88d8b3c89ff21ac433832909fd00b60168f1e889700b42254629805a32a230dc02d0cb91856016861a801f00b4007407b805a01ea2ccc02d0b31005e016801680b700b402d4611805a41f207fc02d01fd030e01680c284af00b412b460d805a509a2f9c02d2de10a0601682808bcf00b43aa45e3805a52622efc02d1699174e01694908ba300b4a5945cf805a522a2c1c02d0c6d160601694e6873700b41cd457f805a24222b1c02d1579150e0168b228a5300b457c4527805a243a1ccc02d073114660168b3a8a0b00b448344ff805a242a27bc02d110d13b60168b4089d300b448844df805a2c2225ec02d169112960168ad2893b00b4552449b805a2cd224bc02d1659124e0168b50834313f42f881628177188c31481a1017511be56a8641159510fe0168a56874b1cf419d83870bce21e21c1c1a302350d562fe85bb0b7a034c260426184c21a021a7c861090d03be07781fc8017002c00842efa3de117460b848b0f1500b643d802c85d70e9469942d990b20a7a139d64d183d095624e8184848316a4576423d8416067a0f5c1c70846116a0ebd08b15cd01a60348b4282e3144c28785d082d3200cb5d4053824e4a7a019c255068213fa008c01100a600cc36088c28067014c019880f162500ce02980110d8200ca0a8c6d7242500ce0298033161e09cc56488c50cee30ec57f814f8dae33da08fce2120da0482063c0c7128603ac06c81771b4d03ae0599010818f24d40b190a905d60dea04bc5f90b7a23dc2d081d080a7014c5648097122902fe4cd8172814721cc8e2409780a6025c0758b18812f00cc89e80c71139014e58d80531632028c0088aef029e2b7419d80970c1a2c5c38b8bbf00222bbc58a8033161e27ec19d92310fb2047c84880bf046613a204bc707012d047e91887730fb2424405f88730b420bba05fd0910bf221e478e85190e1241242c685be8147014c3088b18812f23841b291f715fd02461a0818480a72264019801115de1294660401180662c3c0488b1300222c6402980971636054481b8b14812f09cc564835d00662c3c0088b19017e09cc5648e9313f6109423e805f137622f404b812701460204344928c814701f43438172812f004458c8033161e436c0198097161e2c6c3448011163209cc564919f23ca3a4c4fd8127259a05ca04bc033161e2c6c745803300222c6405f8b1b0be209cc564919f161e3a4c4fd809703d6049c32a86d8812f00cc5878b1b23ca223a029c0531636024458982731592004458c803307a62b743a68b15206e2c3a029c0330022) (ReplayFast.packedGroup 6 0x126c44284a50a8613b43e887d317e235dc0938bc114ce3a2c21781728e8741fc24d4067892e22149ae85e300cd1c6e2148b8285b30b9416c468586d22f022eac6670ba9190e07183c2834330340d0462d81660cec9ac45698eca1df42b441c78a1a18c2059c0b306761c5c0e385f28bdb19dc63144d99186205c26c45d58cca01ca2b4cde90935136627e829b982e05ca0f3c65301ae13242e040b38e2e17cc14d81d701660a543e08569093641fc2ea859b09be17b420885e7024723ec44183f5091a483c1de86670cca28cc0ae862d00e6275ca00832f0026038c240848509b2079c09185e88bdb175405980690ad200b424d8543189a17b2301c8fb06620f9c6aa45ed8a8617b434488c88bdb41fc5f882f10b36167c3e68c1f098e268c4d48973046a056428a8299173117562b48f19093515a687f87070ad216ae8fb84de8ad31c5c2f9829b03ae02cc14a88830b561f042b485e68b571c5c14a85f30536075c05980690f9e1f342a187c10ad214a42528bf11186305c2c4881703765684090458989fa0c84461456991f60fd480a8743104610d425dc15d0779123647d95a288df2e1c12b446d8a86054424e445181ce484a14dc717016601a42f987cf0f9a1c1c2a1845108da19dc33e86890d0e220c21484a517e20a6c1d6846f07a2222214dc4a517e20a6c0b98fc3024d11be1d987bf027e143431d446d8e2e17cc14a80b308a211bc23644878d6212ec009446f80d21f3c3e687c10852220c23787a9119111be252842917e2121c46487fb102a205c2378563043240ac09381731fa20eca243c39d1db911be47d88a688db02cc0348dab093511461ce807a846f194c5dc41c7910612920ddc1cd038e16d2059c00b0e2e16742f9829511c21c1c0dd80b309be0d9421f41bb91c206ec33b88d283db022c49b41bb8a86002c31f859d11c21f3c3e6870717e206ec26f8c3108a2075a0ddc7c10b8a220c25281bb08da126a059c543001618fc2f68717052a1f3c3e687070b8a185441388250026002c2d18bf110f211446a285bb224e075c0598237027e07b4a58446d8016168c91e41bb91c237440fc879d03761d0c009445188a2144c311445190f2449c1a48144882f032c260434b9546073c59043258e362bda18bd3bf160d0b8e4768a1e852b14643e18496848f238c34241f991c22fda07ac7c50a3103ce5858bcf09d902de0298089159602dc568857b158623b440f806b158a06dc3c385970bbe21bc56a83071e0502de41b876b01e602dc56680891596014c47180750d0903ce07980b7159a20dc4408b8115a903ce05b8acd094a2aac3bc806b00a62b140448acb00161e042ce8d531baa1fec2ac8f0d0eb203cc56384bf23da17bc8b740f393d6456456a40b7816e03cc3d684a481e7171407940b7816e03ce0448acb158e1aa48718052816f02dc00585a3094a01ac56287730e2e20dc0448acb13d65b746858cc71e460e5c0b481f301e6087418b90511bf22b5420887fb245d03ce2d1896312ce058c2c485d5213a03d205bc00b0b4601ac562808915965bd479180b70ff6238c45840b7a57e2b52044c0b701121e8205bc00b094a1b2c31f80f30b3a0c942dd9751072a1c5c0448f8307f602dc31240f380a61e0404486771cde3652044c6cb01e6002c3f680f3011201ac562800b11022b4456686e72b1218fc252816910ea1c9c0f98d0b13d607e405988f683f317e4257866d0c0d03ce43b806b094a2b1402989eb00160e542fc863f016619b40798dd10cee357431186251ec21b6406c85130afa250c3a2895303062b34266814c81e7002c31f806b158a1b2c43a8ad51c9e2ffc3e887d30ad10226044863f00150226005867b10ee022205ec4c7134626a40cf824702b1014e14a8acd00d62b1400580bd00a62b54228809b08d9014e005859d01e612945678295159a1da4005806b158a02f480089eb1e32014c408881302e6058c0b289b503f23b64278872683f31f343e792eb13d6049c470883700d62b1425283650af62b2c5a58231039a1152029c4a5159e0a54566876900163c64079806b158a02f44708837200227ac9f88c4503f21f343e782e315860d942bd8ac715962d2c04e8f6125d2131402942e3873a4baa0fcc1f91db21c9c3b387b7091a0b8c158817312d6067c1a5829e81e7129414a800b00d62b1405e88e108de0d942bd8acb169619b205ec4a5159e2b343b4900113d62b448dd96dd27e22dac0f78e6500ae2edc5d187671aa608742898963127e058c0c1829f0292105c2d5834701d603cc05e446f80161674a418ace88a32b54ace8d14852b0a54440806b15aa1076ace845300150a56567829500d62b144f5800b073a220456a84870fa21f4c2bd8acb08de0c9445083e10c6611ec0938953017621dc161893304920dd420e845102e619ec36d40bb87f63c641a38171017515a6323859d094a2b2c1928395187a0fec2dd92cf0889121e0058ad5113a191c56a446d913a15ec2374295959e01ac56284a513d62b4432e91bb11022b542438b810e1a11b453c889d07c20f7c29881370f6e05a47238294890f220456a806b15a25394236cc6515a910ee07b819e870f1c543898d451a9a1d5489380b7816211c2035c06b006202da192cacb0bf2129205bc32500161ee43f6406b864a2b2c22684a513d6002c5638b4b013a))) (q (q (ReplayFast.packedGroup 6 0x19c3308e191d8e23d419787eb1cd621c44408765092e1d4c37a8503106a0bf416b82091759140e24b80670aee140c2548ed88ea7165c24284112756004c42986010d5f4c4c26f42818e1a37f40f186610ea616741c08280875f59141d78ada84c309841ba45218a7e1482122c781048916462768395164914563de87b7102a1452144c79f0511063e644883305fa480a01dc00b0096078c30788f11d4200ec09d927f031e18e43578591140900ee30781e31d4200ec0c787448edf16746708fb48e8b18240258d430e891cb647e832b1d8e25d46f9470b8ca6193c1f4813913111ba696688c104de230a2e8c80d0fcd04060f1860f02010cae47e962f11760cac70c40db81b601da2a3c8fd0cc222ea25bcba11c3e05ca00dc6e9003510264608d510db10b56392872d0e160af425a4223885e10c4101418d866230a447d8408827b078c3f888fd05aa1fd42a385d08203012c7508c850446501c26884b6803718240258745020204f4009801b031a2832080c1010e8b182464246f780961e6465542d586560b54b1746e980961e642c5860f1d423c1473f44098812244a334c6a10c6118b63448687117e211415d90df0c2b246c02c45f38cfa190401e43618cee55ea09dc13b17521bf2092c0370df902f6402876d0e9221e4639859f0b3616842b086890179006e6e6801a81b70d843cf83310602049441080da8ba323f470c87028023055c008458f8ede1db42b1457996661f1459b45739bb22aea2b4ccff167d154621a83bc89ff1984318441581c618d2038c41507ed01b6038806d0c71119e2f8856485ef197c3318072852b14242bb92828293076c41140bb8b1e15e443340b39cd6119a050c9050cd1019e03387c1029202ec0598295110213b407a80a107de1e4417b84818cbe198c5ba84fe85ef1e4448284bb0b2e119c43882f700261a842b98630814302cc033814901760a5444084ed01ea24143e084a50676120432f866326d201cc19784ff0efa1e4c24d8563048602841ba44ff920a3ab443884350ded120625280b300ce0a5444084ed01ea120427f44bb920a1a940ed93d68947163c35086fe890302ec0058069094610c42178411094a02cc0338149052a220427680f5120a2fc43e083c507ca18cc0b185510902078c27d84bb00251206482848100260eb40ed839909051206005832909020e645358766894702cc14a80bb110213b400580690946230a27fd0771bfa1272246c71309fd038643985a10b3e18c428687bf22c607dc0704295816602ec0a480670f8217cc14a8661091902ce05d80670f8214a405984a5067615a42f984970c220a5433087cd0f9e23e445d83c524620cec5f881210ba208cc43c4569816602ec00585e700d24d6c252852917e20d9a05dc0bb09da1674440855391060e7e30882819ad212920b6c4fb002502ee2ce8149073a019c5f887c1013603d43e9864702da01a41408563073e154c31989530ad218540ed89d9017518560a4839d0b3a026c07a87d30c8e05b403482810ac6154c5f8863312a615a41cf87cb00ce1f0430a89d9032618b424e86e909be1a343128623029a1eac61e46e993b222647ae8437120a450430285950dfa064431c4643885e058a316c64726b22f2c66b84de8c2b0e742ce864717e202ee05d849a8bc7165c6d845538f9635dc9ac44a381ea019c482809b17e21f043fd802d0efa2764434886703260cbc2ca832100e6059c319439f8c8e1f2c2518528850305b403480f5013605240338bf10f260a0426f839f005a22145358c87094a004c2028529075b1e4c482833103b631245b4439f81ea05b403387c114860bae3b580688503026c0b680690d1a191c2ce8885094a0cec31187ab10f109de3fd846682db052407a857b00cd05260a485f30e2e13b40eb83d326b105261758067073e241403d81d70f82185424b86110292198445d840910f2166c26f869f0c6a316c5f04149829210442148cf500d105263e787cd17e21f042f183b3075a05b40a483c502420a0413b80688503241445d8e19065e154c14086e88bc71f042f18069110600c425284df1be212742cb860f0d35185644c935a8bc71ea45b144ff8e2a16321cfc29501ea4d6a175c0b3094a075c17583d309d90bae0eb8529016612941e3807b11320bac9ae87cd0f9e0e7c27f45d18426361227fc35909490e7e0eb84a5078e104c5f880d70242254c66e90530ba10bae05984a5110216743088d688167221444185f281431044242848103c60e62033c06700d218b405080b28363490429440b38e86002a052c5e308a502860338069001602cc24b854326ba4d6407a86410efa02844778cc10a51019e059806726b1023612b8c5f0979019e05981b10e8a02cc24b877d0c5a023417581d7073e321c2a180a50b3a0074033843509ce0574358825d8c7618d429f825c89cf004c2738f510c85137633b86b1090e1b64411857d09fd029624b839f0a864d740528c5f09390e7e26f86150b36083e107887885d70e7c046c0b3011a06c607a935c811b02cc24b8745110a12942a18bf10f42023426f82eb26b902362088a6b0f06321c009842903ae2f0c128808d24f213740d881b50bd11e863d0861511891e8686584968f3b121c31a477584721baa3b5c5e711851d9e3c98d5510d20c0c75247458166125c44080b3092e) (ReplayFast.packedGroup 6 0x1da458244f5905a0482264c59d0c925a7a0f2c7c118521c9c392816704fd05e63b48a76822315543308c29116a055c72881790c69040e03d91f68033040c08880190992079427a8aeb1b722ce227ac8810992044408181e500323d2c27a859d1a22563200cc1030222220c00c8ad7067613240f2907f1671132608883af0205006608888831102040c00c81e51e9613247968ac489933d2c20f84c88a9f24f456644c9918616746b4954483cb23e4330869f2b91006608888831102040c0f28018875f1e1c5e541e583ca2bcc56283a58b3a41320f2c41f1095006608888f90cc21a7c2aa863507fa055c07180190b2a1be437f860503c9040e440810305a32cc4586870705a10bfe9918aea85a3220c9068ad68207220c26482d102061984088859711f20bfc33b970482075c14081868d0d2227dc582859d083e0e9217fc6f90dfe577431a42d185fe04443c388830b2e23e41d7866109ea3b743fd86771de2219c31887e905a10ebe1d78edc85ff04443c388830992165c47c854f05fe33b49ce42ff8222165c3c38883099233b408888f90a9e219c6e288b51d2a0bfa2aac6610a1f05743528634875f0ebc08144c995e62bb45fe8ac488371a3476a43f7959e32fc55040358c021e0401a42dba3d6184a072c2db0a221a2c8c0862b01ee039216dc41b07ee113a100c33b24620fec7be85ef19ee1fc490280f70f8e143c3aa864523d61eec345820105b6210a258c803204e25041fbc165033e269407b90890bad0446440811087d71a7c2f0434988ba4b5c22d43138aaa155c5e7426f894e213a0d4c5370a7235320bcc6a100250446088817900ae09bc034405783522bf459f8b3115d61f0c383831300ae392c56b83c7290e2dac1f5835880af2bf41a68b31167e1714a4380571a7612a42be8eab2dea1e3c5604313967e2bf436587fb19fe20041318ac116622cfc3b987070f86285ca438b6b095e12c410683131ba9098e26b8262862716141fb89b484c7552401b90e2835306a47e984f4835306a40f7c7ff09e906a663c846115ca1d4c33b90e282f304440bc81a91662273c7258f228353098c0f7942282f30444365834d02f201a450b8afd167e2cc44e78aeb0f861dcc3838cc71e460d242e78d17095e0fdc4b189b50626161440081a88627211c6ea8313043909be29486cd1b6a075a0bcc11103de05e2131caf3112636d457041ef83de54646df41ef8ffe1c1c63c885929862b641d38ba282f32124088c6cb02f217140888069167e2cc43b987c30e0e220c56b91b7290e2b0425882fd19fe2ce441e8749100e217a02bcb39167e33fc59887070f8601a43b98b6b290e186c0f780572dea1d24403821d131a1382088c179110613240888ebf064904460bc888309920e74088826308c21daa131c46109263d2c1318af3165220f44608c270dba09bc4b587b71bf2458c3a5426388c21b7c57a8ac504c6167423546df8d9611844618ff7084620f46858c2f09621b7a264c39d0d960bf43148861064a5b7426487ff0f861f1c6df8ff725a6108c4228c2f0dbd13263148b2b15761f3c383821921223f2439484c101ae1322430c6290c1a1ffcaa6883f2cd60c4c96983c3a1221f8a17ec4d70c02438c76d878f0d5600dc65b85e52a92561c17e8ed10785217e2708585134a26e22adc70716d505e6441815f06be05e459f87c316610d7e9e08b0682f3220c44c86cb02be5b7419281790f86019c2f788930f921f1c8d88ba11fee58340b9816323ce48c406b8965136a0d7c19f858522be087a0bcc067191e166c2f78b2b0f9e1f348a6855b02f2119e09083c10d1a119a0afc39d02be01a4413c5190bce36fa235d14d105a1f8a0afc15f142e2bf459f8b31139e2c3456b87070bde1dcca438b6b072e086c10981691e4612bc2f78341012213040b2810723d1057e0af8b071606542c5638773104d057e235815f15e62b142cd8f232baa1dcc19f821b0fc5057e23584950ee6057c2cd883f062615263b98cc71e4607cc3f1415f991e4bd43b987d90b36203440590911c3a17440b2816302be035c067854888d711ac595485d8cee36ea42ccfd31185215e2cd80ac90a31a94009484f8c262112426c6cb0ad521062ce84b121d120ee34b8f7a907308b443c483587ee0482419d07f1dce143427f48298c922ee227fc69f09fd209e5b588258436084c3f14811967e282c57b934511860cec1909205246204823f8c33b1efa0fec7c1920507611f8e62b8dbf0ffe4abc0d387e28fdb59440609160892b2bcc5988dd316550b16571945f1559024619f809083db23845fb881f1872396c0f64007800e1254162462198de2bb21d7c68d15da2b6ca8583c708323cfc31083ae8fcf2b34b6e86e71db10a8e5638ad719aa2b4200cc07307fe0a8c00c83bb0d3e514c28e86308207040c73047e385b22e8a3e5cb3f08322b923dcd10f167d1eb657e8aa915d6347c58640798ed22cc200cc2a31f0e01e400c47ab964e2bc43d4c15b18f119e633c867d16191e8656f88f31b691d4e8408fd68deb421c56d46698a3619a2312cbe918122c022bbcb3126962ce2281c67f02e5113e20d844e87532bcc192872485af21dc1d486248503126c140806705ae1f8c24b801f0ac6220c6b684a485af007c2b18dc3110212946b684968503126c140801f009a165c47c880f117a)) (q (ReplayFast.packedGroup 6 0x167462a833b10f211942ce90ff163a2cac31f839522e619b47c183fb095a3fb40c2819f02ca2534854891c848f220c00a8005016e002c45e8065939e35a4a858707063a2c7200ac0050016005444180b7067601943a141e984360f646c24065802a001400588e3048e157c03282eb0dd90056173800511c607a435493791e6200541768065088645ec0d68be485db001417681e985ce220c00280b7117a273c0f442f1aa1621e2173c0050abe091ca4488e305ce0bae3548bdf1e610b9e002855f1b52220c123841105ce177c0db42e78016167405b82e71e4a2bca173c00b0b3a4bac05b83c705ce280c5818b2b04022d9c22f920d0f5e1ec438a87a50a990b9e00582d98b3a274a168c67b0a050a7611b841684d31c143b48a67212221e40fbc23502e507ae43b8895004105ae2ce816a803325ec1a44005910200140348019039f00b4175413f88de12f200cc005027e00640e78883094a01a42f388c50b36137c2948677170e11b20e7c0050aa5009e3e78cfd0e4d00160028019164e17e45988afd142e009c7b0888315ae073c59c8769039b07344168707212209a20e7c00511062b5c00c8afd164e009c598813f03d607dc2fc8f61142e21dc5c38aa9039e35c41c6906d040d07de598870703ee21e2113c23108a9009e0028b31044e2ce43b48019164e17e43838afd142e220c56b9091004e20b40e68269846621e41a084c10b7e0d4ca0e422f85a604dc9dd40b98e0e1f3c05c42278cee001400c8b2715fa04fc0f5888315ae135c5c385e908a22aa20fbc33b05cd07ae00282d082d716f40b59126829f1b647f087e0800b053c00297048343303c58f414f829e2bcc002870700322bc44f988c10be23a2c40a885702e618844418ac5067621e411a909104261ddc62c8457155d053e0028c6e8173085c39340058032001433e87ab000a19f400c8af118f219f458e868d0d261a4440b815902ca26a439e89ff0b3a1c1c43c8021095e144c265849e800b07ac3438689000a3d2c05c89f315e62bd440787691882528406cc2f1117102e600281eb027e20dc63c8f4b0d76536445f85f90d121a1c3418817064205cc4a1897b01b1001605c81eb0d121a1c341800513e62bcc4418ac5029e230c383842f0676052c0ac817310f225444d9859f046a33cc1098e1b03ee58dc8548378829f2b1433b88bf029d001605c81eb0342220c63c8acd0d121a1c3418677117e205c0a885f9159a009c5018e13240a074400282268343068463c41cd9a2e13d20d0c1eb027e220c45f86890d0e1a0c40b832109b225ec4a187070bf220dc62a80d983421ddc1a481cd039e1b4461e80d9067607420f7c6d71eb502e60f586832a161a0c5818019017204fc0f78c790172027434189f716961a243438837102e22fc190814b02e625ec4a881a10eee0e341a486d11fda03ec67b41ef8d062c0c00c80b918f21a1c3448817064225ec4a18173117e0d3434189f7003202e45a5813f106e06843bb8349039a073c36880d9987a036404b41a1936a345c5ad8587034107ae0f5801911062bc463c85c5102a205c1b781a509dd07ae00c8af10f52006458e81eb003231e457841eb80322c0434b8695102e0c8445f808512e200645808b4b15e204fc41b91e912f6256c39e8b010e0e2bc44ff81eb0eee47dc1a4834503a609344f441eb8e0e345c5ad8120837730fc38288c306da02f2013ce332d4500960148025004e4a1c4f541a1837608c4370413f827e0064413800e827f220409f41538bf22bc209fc13f1e96124c00c800f08c2054c57b8af3064a2bd41d481a11eda2e8c5db95d50dba195c1ce81f7056213ca0afc15f1a15054e00c800f1d7e04fe440813f0032003c0a981a193e62bc47e98af715e62b641868ba323f61fbc46183a7053a05cc11a8f2282fb115c54f4153803204fc0a981ef001d057e90c860a82a7003c0a98b210f962b942fc84fd118a230c2c4867712f6205c5958a0b1642135c2f085e90c12039c551834b1d7611741a4811707960f243bb8269045d054e36f800f0f42054c69a86f482a709f43a98ae4827f22040af839d0032003c44181a11dde0c94b6e85f9027e18f47f681eb14062cac3e48c570f8e3fdc27e91e50cfa052c0dd960d12b20f6c06b815302f907ae3e183250f9a13f4408413f8032057c29382d911060684192800f1dde5b7445d83c507fe07ac63885250a3e2cac3e48c571fee479433b867d0376583431a865301ae04fc0be451f864a07ac3e1881085b3057c00c87c1110606861ce800f10c20e7424a800f03420b6457b95d50ee6209216cc2d90fb21dcc1e1435f82e60c4e11382352d450b6612f8b211416115c1c68aa28343003c3738e5d15a22b1456592f50e4e1edc8f28dbf09fa37e40f882d882bf2204189859d0032003c5a5839d034218f4441861b1fda16f431286df01ae108c452835f02bd0c4e4408019001e068431e86670cca01cc15688832bfe2d2c007861b0e7a057c777835f035238448c38c8f2d1e1a0c25783130242147c5e741a18032149c00786ff110622ec1e283ff0a4a57fc5a586df001e186c638815f1dde0d7c2cd968f0d061f3c0d081208dff1f04441815e8dbf003c7e995308c374bd404e88c08c27345c4168fc5046604822e7c2190b3a1c1c791833f068220b439484c90981155e2f785559606) (q (ReplayFast.packedGroup 6 0x38458e8893140601140858e13159a057c3148ab711821e5434186890d0e05cc0b290c1129e17e41188fed01f635cc11d831282bf038458e810b18ae5084501817d1e960d820a7c045000a018c070839d02be06ec8f292cd1d16053a0ddcdc702bf1dcc4798eef159620b45d1855b03e21f8a0a0c1bb155504f619d9091046a5a8c43c83a9045901160708045064e04f4572825903de050209ec0e1008a04f4abd86890cfa4794966814f82b226cc0af404591060e740228005089a22640a78a0b16562aec568860d0e32086434e414f808a038431495b9073a095c62a8c570d121a1c0a78893153e2b3455b88c301aa4304217907306bd053e314814f25ea5b743f38aab1cba4b343da8b6b0f6e02e410684f2815b166c74580ac8377406c7808ace81473e947b18f5b068610a412d40459106038462a80a32af604f419a86770d121a1c33e81f7037601147cb82e6837711845b181ba8147038412b8c55073a0bc418e86890d0e07dc051861b2842112c0a741f796562b4455187070676035443c835d1c3607da051c0e104ae0e74178831d0d0e028c1b692f5159a34ec0af89730dd10db60708257073a0bc418e86770146315402284931e96053c7098361817a2ca20a7c7c3029d011612b878f09ae318c0738a1b0c7614343bf80450c16447454f431d98aa315c5958ad115460cec2b680d5197e39146b885fb11820af440a822485e32c745908eef15961dcc0a7c82d0785028e12b80a30cfa18fc62b85f10eaa053a134cc5516562b44599835d04d106ee5708ae515c620140dd40a384ae167458e8a9d15962e3419d8d71014621e2173d57723350b2658e8b2105ce2b7a0f7ced50cee07ba151caa30bfe2c820a0c27d2aad04f66748ade81c3220409e80e10bd617f45548141158200140068ad716622cfc3e18dae82830c74002413d9102050424980e10bd6001447e8461027a0a8c16481e311820bc433b8ec70df90b267a585fd15423c0454842a396562ccc97f8aba827b03842f58005063a220c07082c9027a0a8a164c5eb000a0c7413c42a38bfa3e5c54a414186da18a4070814111060a8c1648f9707190b262f5800511fa0e741fa832b0bfa167416481e305e31ffc62b8dbf0cee104438084850afa3c52164ca9f05922a4a151c5eb16562b44383833b09ae2eac1f5414181c217ac00288fd0b02078c00682a30cc205041b086fc8547167415185ef06760bc20a0c00507ea078c47e86610a8e1f5c6f987f50b1610d40a0436d81c20db41a988830bd604f4975832b0b3a2ecc43c438d95c22b0c2c187730b5a0b22195c00511fa198427f869f07d61be429d8fce827b0db42f58005073a0fd42fe838d0b3a04f454f8a930ee60b2209ec005027a0caa1c6c00509fe0fac2a385411f9d0db62f58005063a16021a9c04108ae09e2070c88101c10cd61008ad084b33e14599424788524c4a108c16502e6061409386451fd904061c5810084033e5c5614145867a1a3479f85a509923dd43aa871504b2049c0a285110f6608441d940e1848e038459f8b310f86080459c888315ae0c9619d8832840303845988b3f048e220c56b9111158218043c78c0481c308042498f4b08c20384635832516522f04607874916ee069c2b080d8864b0384192888304023d2c5e8820109260384441836c81c308042308f4b0926091c5058b2b11062b4419d8f99066a30f4848821b0b3a167c68b81830f72163409086610d3e03841e8955484030d4c4418c55071a2b347098893064e2d8c4618c57085e10c41008691099205cc4c383a90b3a3e0c1fd819e875300142268899019e3f241ac82bd07d1080600283f50cc208042a3438d86a60e34192c59d06490e3644189d311060d4c3b9836d873a0b243b992f52dba331c41f82b70a910d4e123888315a20cec19a859d06971a7c87143359e462caa192c66105d90c7609e872c861b483458142ed98ae182c33b81c685a3166c56342c98f8611aa123c88305a218f43308e190b3a0ab41648b0d16622b5c8f894d701ae033c12342c985a2198444182c91656335458142c98b3a0b2462a859d26e64b34155833b04da21e40b982ed04590aae563883b05550bb606780a31f910b9e3f7921508523b545b18f5b0ad6174407b85cd10710b462d98883000a23f416889cf1662413456b42d1800a0b9c4498b03064e475416842e785ce0e9415142e785ce4bac7918f9728b50b9e00282d187ea080445d42c9a09a2b42155cac70d1a02b2100cc571b7e19dc2088631059257620f6c82f15c24aac6634005910200120b8c59d0b7a16ec7f68171095611120b8c59d1fda16f40c2817112ae4702072c711033e03920f4c33b03cf0c748fb416b8cfe0aac36d40e5929a05cc07d891c81330b440b540158b3a0fec19d8f8310f22eec26484b10402104c0724005800a220c05b800b002a07b40f48257097a02645c382e68133150c25e8257016e0bac28c800b0b3a125c2948bf108ae158c314833b04322a2c0f3809906b63f2409085b706690bae05b800b05cf464424d41e9800a00540f68883016e002c2a1863f0b3a14a42648fed0b76125c005859d03d2091e8a684c0815f3384057887883db0014005859d000a220c05b833b2472220c00a8005016e002c0f6833b0b3a17e47918b1c83db001400582470b8a220c00a80b703da) (ReplayFast.packedGroup 6 0x276002801f00220e641d28ff280ef0cf406a85fd0b3a35bc32486451f0616fc7ba835b0002133a00fc883003d016e0318256803f220402d800b0b3a007c1cf405b803e01a424b84a5067600442b1861125fe126c02d85ab04322e1cb1b849c80b7158c24b91110a310096a788ac2803f22040128b4b003e002c0088005089a226402d80771662285c56b8ac10d02273c19d8219251e3c7438380e080ef00945a58011003e002c02d8c5500ee2c0c56685232842166c7e686b9061a0d7424c83fb01ee2e843034077802201dc3bb8aab17fa2ac203bcb4b18aa004403b8ac7013a02b203bc0df2be608647db4025804a007c00580770f36095c5c380110bf22c7455a92ff163d01de00f800b00220014226889900ee2cc450b8ad715821a0419d82190e0e3edc79f8d1701c30e8c39340778022007c005805b0b8a00940029013025e01dc070872f0869038600283f502460ef40ab8c2881b71a1c40a88c080ef315400893611e96033406d807701bf5a8c0e640dbaa8a5702066cf4b0d6d01de2cf85a121223edc0e6819f0432194c4d18ab91fc6131c53b405b963a2ad41468aca803f009400280770b3a007c05a92eb247207f40fc881f082210f406685752ad221e200fc01f0022016c00f80771696036a03bc02500ee11bc00f802503ee004406f805b8d02016a06fc01f01b73154058c67d118220542f8863f0b3a0e5489386231fc20fec05885130c0d01de00f802503ee00449b0807700b72cc456b805b158101de00893610cfa390446f94d900b6551200fcb1d074a2b2a008c88101c2001400f8011000a038447d80771106037c5868b01158e002c8b980db1531037e07080df000a03bc05a92eb0b460cc447d879f189632845eb923924c207f47df801281df01dc0778b4b01c2004406f85a3000a23ec593867901b63d22077c0e10022037c2d1800500d2184405a843e81bf004400280e1066223ec03b800b110604d40348a17164e2b5c4e780df07ce0454077872f167103be09487692ce9037e3838f3f15d500460708005003e0042051c00507ea04442a340458d4a03ba008c0e11106004406f8005066223ec03b804507ce028c582872f022b00141fa8155086a3a7400940a381c2037c441801101461e242cd8115163a1c1c4418160822b1a0c5e784bf1a961d62051cf4b241a2b3a022d2eb025e01144e980a2808b2d2c4ed82d1022a27dc5818ed50d121a1c8e78045014d0046008873d1e96037c45e80e10b3a21e470987690f3e0802008c73d1e9601dc45e80e11106057c3cf800507ea0cc447d8603185222cc0088157194a15420afc8bd25d604bc43c81152b762d8a08acc7d13b50386440806501bf220c25280770c22483426f407791062204070800511f601dc06dc18d01b501de0af81bb01c207dc002844d1132095c7a580770f8230a40b380df164e01a450b8ad716622aa459c80d50ed2138c109934b105a0d642d78f3f0e15037e07081f70376057c03b8c2902ce1fac002879f11f6095c0be85d5044a04bc06f811528962d8a08ad2eb1852059c3e08f4b022a315443c85a129e207943b4821b154104565658b1f13c21da42d083a081bf3d2c12b8497093a12942a18bf104be045410d80de844b00140ab83e70f39086e19d80d520ee0d6c70d82bd0e4208cc71b812080ef0014198879f11f6312c5eb80771aaa22ec73583032395037e12f8543022a168424d800517e2037c0eb81e50c05037e2cf85a1067610a41ba837701da037c3438daa82fb03843cf815f04ae05f40dd815f01c207dc2ce825f0402153c10d8b1d22e62a7a10dc769163e045455042018b3a3d2c00288791c264bac301821304022b2a109c34103c905f60af817c84030b2c56741f7806200120f6c281000906ee0708789000a0cc447d84d718962f5c0dd882310de552487341bb994e3efc631417d894a150c8b9849c822b0354664864f0ca616fcb1b821b04fe013c074811482bf038400f800482ab00141fa814f886a121209ec59d1ade1924322963720ee0af449740ef800a076c33086350de2055461440e19106220409e806501c21844300845709ae03bc87182630bca167401b86a714362404612843e827b019424d80e100ce1294192851881df1a7c75440e180ca001407080ef05d503ee79684a481c322040328519092e01a42a1861100ce1294070849b0926206c30c8d690b42167c62b90910d121662070c065092e01a42a1851908ae1e3c26b849d22e603843588c9e81c3318c50d863b0a1a182a032c883004b2204012405b8bf2173a012c05b004a3d2c05b8f2d0015016e0128005016e002c45e892b01de0192012c8831102009459f8b310ee62b5c0708b27142e1f0c8888ac101f61e6c0e6805b2d1e115c58640fb804a2b5c5988b3f0ee603843e1855b042644445938a17155217fc83b81cd2d46103411a9228804b22040124045867a3f1406a8cbf079e0892012c005008a018c0a780fb004a0c9a051d4211da90096022800500c61dcc07d804502160384975802502be55ec33e820103da097c3b9802523ca4b3490a816302e605944c2895512de028c561812b0279057e56f815f0b8a029a0afcd1916021a3416440fb808a001403180fb029f2cac38380e116420114568833b23ee2c1c745826908ae18a48d78aba81f700140228063029e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c66f88a1113a35dc1f184b915d61f043e88a6b06e208348b9806486e3285c4e78b0d06e20fec2d283b0841b11bc0c8415780ee0234198844d0efa055c23d8c550ca2333c08687c114d6102433b819100da2b1a0c8cc87086a004c0ae863b0c6a064429f820c88f7138c56190d908f5138e5e4806c89b3317c12b447b98aa01b456191fb16c60b7c2128888866b0f6419a43cf9bb22aaa095c12b0533150c1318067199d08ce8b9856e825704ac59c8219164e285c1db8ad70f3640b47f68cc11aee0f3c45084b90e1a18cc23d8f19129626ac11980af0b3e09241ba8d73034610cc0418813053233ca095c12b09b2138c565416193fe0582271caf113fe101410d44d9825617e426c822507b22f0226cc651199e2fec7f0815b91423f8c16084d90a0e2b12095c12b02b62c7c5658571160112ae6628d771036483466c80c48343191c66b856e82b704ac22684ab02b304342718ac6825704ac0ac815b13fe086c5658b1f0342230c6bb84e1884e11f4090833b10363c6411f82330492307a0acc5c509c20a0412c822514ce1c346078bc10d120cec8e780d910f2056460f859f1352131a270c5f90b8a0e742268ccf0ca22fec7f088a11fc60b042718acf0e1a2f04212881b01b20e3c0ac8c1f02ee26a427085c289c717e426ccbfb00d904ae09584d889bb043456344d99596086c265c3d315bd04ae012812b205a12c6112849f85d62f02095c30d03f204ac4f78ae31fc21c3403e8687093e22845e089a102c612e4174963110f1127e7498425093d01b6749847d084a01b2255c2250656303a24fc47d0241126640685d10e3e10c41ba406d80da0482084c3211d46058a036ce8b0212230446186870c850016002806c890700142bc4475800a1642237c00509b900ee002803a88db001431c40f3800a03ca18bc005062d11ae002863688cb0014b304451800a1c22120c0050481112e00286b2888b00142d4443d800a1a8a211c0050e71105e002890c88270014a91440d800a2d3a1ffc00519190fd60028db287d7001467d43e7800a445a1edc0051c710f660028ea687a3001478943cf800a30aa1e5c0050ce10f26002851687870014a7a43b7800a30521d9c00513a10ea600294d2852f001414b43a5800a3fe21d1c0052e690e86002974a873f0014a0a42af800a0aba1c6c0050ead0dde002972686db00143624361800a1b0a1afc005076d0cd600284f886570014a1d4325800a569218ec00520f10c6600285d286270014a65430f800a19ca186c0052b090bc6002958085d70014a9242e7800a557216dc00522890b66002955285970014a8242c9800a2462155c0050d7d021e0028086851b00148bc4281800a284a13fc0050afd09a6002850484c70014276425b800a2bea12cc00515a908d600284e884630014553422d800a2cf2112c005166d086e0028b24843300145a24213800a2c2a106c0050ce9081e00287f88403001459741fd800a2afa0fcc00515d107de0018b3082af19f40ab41ed949e383a0f2c76923a2474c382964103ca00bc2118d99061e0d220f2c7690e0a0ee48e880ad010a0f844c08d3d114107360e683d70a890736b1d87690e0a0ee42968429140106ee0028734831b001459788370ce624343058c571b7e0b942ae95e5034e1b920bec7db0c9622720b3c68d106105862028af082bf001457d8ae92a0a0cf41e38db52102591c1c482e10a7a25ec902831882af393c32087c1081105562d1868d2541053e24583211fce1592094c4111ced04960f080448247165c89740af8b3a02ba08ac59b17420b6c7ac80aa82234b3444f883b174202ac07dc163057226d481c40ef800a2c945a28e8b142650ec42b8b0a81c3241452187c12536227434f863d2b9102d634f86010b2e572437d8635120a576a056c705077214b2055ccc50189028e2cd809da0322e84662812706ba05ca03bc00509ed019662a856e808b0fcc0a7401f950e1ef2008c15d0976459c17b40059102220c0028065092e12940328519002244442b14005800a129430880fb003e0114005806903da208c05181d71e7e166c80a84de800b001400f88fd002201dc051812f008a02ac04e8ab713ce03bc555409d803e01dc05a800b000a02b409a809d142e36bc07087c10a8d02ae3b293611046165c05540ef8e0e42443098f3e815b007c03b8045016a028c0978661000a23f40568a03159a03842a3866b185207847c284a31652004c19484851afa022c42d87631a121c0c25f85dd0cee425458140e1803e028c09786cb000a22641e28bd70a4a0cf47ba8fc506ae0d6410583c10b1a081c7fa40b58cc200142f5832b1bfa1602056c7070eee007c051812f24ba1c1c3bb801f014604bc00289eb1fe602e468b80ad0f8230a476c872702ce12bc1068834815b198400285470f0a11cc23a859528ea1bcc3784077815a01dc00f80051662167405a892b25d648e2056c077074a027605b8ad680ef004403b8ab7074a2aaa03bc01f013a2b34709859d00ee2b8407080ad2471038600f800507ea384c47e80110732360c91c872f01bf10d400981db090501de00f8f85165201dc056c60f015901de03b8a9e813b001400f88fd013a078c16c83f509f60e9400281e311fa27ac4e1859d090a0cbc1558e190c0a0492056c00503c623f46fe85970f0e23fc70c866b2089) (ReplayFast.packedGroup 6 0x9cc0b0804502ae064c11581f884e7058400e80451bfa091c56b8ac72a8a4752123c2470432094e57590a11551091e12983d304260c74123425395b656348ea4161803a01dc022808702c24c0412c423d958a191c5ff416182c2055e0ab821882c301dc00e8087008a03f40b0822b867a05b683f822482c3007403b808707a603f60fc89ef080a2b62043c6010b2e241492786f903c200dc3f283290bc5011600e8077008a021c252806901fa0d2c0b6823d09be14a4666849c81fb021c09f409587a6075a043c077008a0074043823d02c20574352809500ee165c287865f0cc60bdc3f2863b0456013407e851c84571df41158e010e75058611e81608467094cb844161904605b43be859702c20bdc2078323065a0ccc39786c882c3165c119804d01fa0582119c23326a61a843348251082908f611e81d902ba1a9404a85970c1e1cfc37d865f0a3a18ea11ec5970c1e1cfc0b0c72f02c108ce535801282db05b4008c437002105b6482877d104605b40f0823282db24143be882302da08ce3f2886710d216545ba416d920a198c1f984a302d9071e48280a126d223aa0b0c77d0d92139a043c159008a00740438ac30696057e56385ef04b20b7c56389eb05a257ac6628fa30189021e022801d106e021c0b081c70502096c10981f90596057c1e390811b6a387419e964708b614f4154895b046608c42d28df7227208f2119c6cb021648c40e941c782c200740228087032756741e989ef15b609cc56c4161803a0d2c022408780ee0d2c043821302c208c41758df082c3165c48295e11bfa1a9433182f7104624ea043c34b00ee1c5c1e98c911aee516c56d842708fa17bc02f80ab133e020c40b88c311820b9433b95e103262a52022c04504c6021c0adc529094a04be0338b5e810f011424d8069094a04bc00e8077005a021c26f80670e2e056c24e859b0e1a3c648b88cd70f6a0cfc1a08535091e11c206bc89d0f6a18f40e34045825e007403b80d716722b5c022821915ae2bf46608ad707920cec2d88f18808b2ce438b80450e1a2b043b88087161a273c2f78f19067e0d049f48bc5139e2c3410c86cb02b62aa40c080d522e2196479d847108fe427206bc12f003a01dc0b089eb04b22b3c06b8ac705a217bcaf58cc504662b1494b92c7018908ce5678045079d035e0b080d703a340f451f416182c207441198a07044a2bd458283dd04e7406444f87d317420df2119c2330ae2084a119c23319221012119c57115d907460b081d115ea08361128a07080907460b081d1192a096a0e8c01d025e05842e2839d0d9635dcb8281d107ba2d7c94b838918e215ac1b788bf0aba1584386847d0c6609cc3df41d1ae0a35dc4f984e129410586097801d00ee1c5c0b08a07044a021c582859b203217bc5d08d7708fa3314090805f018a0c844cf88c305ca056c5508193a2e22e9c25987130f7d05860978077003a011406b871702b616040b0823104260f0c0fe831d01aa1dc4386842310f20b6483983412af214d4238416180ee0074097804502b6035c2c08dd919222ac4af984aa82b72414af081e31bfa1a8435282f70e3a004a022c0a10f2601149b486630fca1202097c12f02b3086456b815787a62baa097c12f027f12940eb83d304c504be097813f02ab09640a8c22507864dac0fc413f827e27ac5678ac3158e0b442f795eb198a347416f80c4827f0f4ca2d8ae313de2b6c2f784aa825f20dc06b812f04b2057c12f8334825f035c0978acf158a2b0c20c8bc0825f0f4c09740d7803a021c03b409d87a62b8c6ec8aac810f241434f95c9010e198c3f24087920a1a7cae485e3065e0bda022c331014224149b487670fca0784251804480fb150c13180671c9d007614c807d04362b2c00e8161164d01f600e812b00ee021c09f867d00fa096412d85f9072a18fc7f080d7019e449c69f8fe3029a2554448407d8cfa190403e84d902b233046ae89eb0add01f63208b4b00fa393c6608155158d021e00e813f0256021c00e8077013a31dc0a8409d8256021c00e807718ee0272086c10d15d9021e00e8087027f219410c4087803a04ac043813f02a30cac225413f825600740438259106e097c0af813f04b613f403b877d0b8a321c5358013090e057431a83d90c7a305c461833b1fda05440e8408780ee1df48dc8087013b024c5628d7b158d021e09f8c8714d6121c009819302ba315431a863d02b6227200ec08715962c9c00e821b13fe4a6c50e863306ba09b4190912d02c50236323859d0bea16f200ec087164e27fc10d8acb00ee04ac3be813f07a635dc56f809d003a023204ec21b027e0f4c56f8d7713fe1df40c8808d88fa2c044ed809c810f02341408219010e17e40584087811a096410c828100ee04ac3be813f02ae404c0fc801d04260cac1e18087174217c4662816506760fec07b85a50309055e10c82810efa055c0fc835d0676064410983c3010e169425b81dd87f610ea0c8ca6b090e06420abc1ef18fa084a046c44d025601dc0ab808d02b301f450b823315ad055e03b812b02ae07743be813f003a05641db8ad7139e16f4450889d0fa20d44160848d10f10566226815881273154036401d990e007421a84e701261ac40c841dd82ae404ca7c95b713de01b203ec6410cfa17cc7f08c2100fa07720abc07702561df40468157076e)) (q (ReplayFast.packedGroup 6 0xcec0bf800b02fa27fc8cf805f133e04b438b86470ede033c0574065804a002c08585f900c9009612f8005089a10f40128281081a096410d8225045a1db4613833b086210bc460868702e618b472386cf0da63fb405e870f033d0096226810b004a0e74002843d00ee097c03e89eb203619745658acf15a234cc46085f9184e2b1c16e862d0afa1b3c37b889d114212a418281770b8501f6226810b004a0014134843d0716097c01b89ff1f2a2c7c59086e3184e0cec217841102fe467c03a852508c6129a03ac127088e1ba44224037800a024c21e4025800a10f4012803705d601861128c27045900de26592eb000a10f42fc83d318aa2b8c572876d100a309c0bf82dd233e088a00ecc910119001e86c91fb01590016003800b003a029400e800700ee00dc0028045903e23b40db859700ea046450f4005800a001c05b8045000e00dc2bd8007003a1072002c007006e23b43548dcf000e02dc002803711da0d940fc822b001500e63868c7e800b001c01b88ed0d520074002859700fe02ec0d69346800b001c01b88ed06ca0074ace86a9016e002c03b92eb0f22572464e800503be0d5c1048038806f007400380b7001601dc01b881f0dde2d6411c84bf00c201f410993d5043501f65a5800b06760dd420888dd0cee3a0c58082c715d9018603b80071b0e00da022c00b0426021c1124037800e02dc00580372322089201bc01d000e02dc005804502a600da022c007016e490400540398fca236a00ec007016e007413180390af6025201cc07d0015007600e8007016e01dc01c80610426027411286ef047201141cf409d8016021e2d18f9e80c300e4003892b00c1011674f934d0089018601c8007016e002c2ce8061232202cc5504061923e01160f188ef0b2e183c6fe869b00c224842424039803a001c05b800b00ee00e4109821b06760114112881f16b212fc9ea4045a0f6084a01cc007001602dc00e8038806f167401b40398b3a2d2c01bc6471ade019200ec031000f011400e80070432021c56b4007803a0114052801d013a0e7401c8045013e00dc003409f84260f646044037821601940a185ef0889007601b8077013e015404f8ad7008a00e42ce8b0d013a0e7400e873304320cec03485ef02fe285c323833b10f24dc407e409f813a0e7401c8045013e001e2c0859d017e31543468c0d198a30242f889df1d0a001c0ee8172813f011401c801d013e019c07040fd8c8e0fec0b883e31145038694d8262813f01dc38b809f04b2084c1b0868d067637f431e838723ed027e085806503c616742f5924f2bc218f433b85ef158e0cec3178878813b00e4022809d0216038442a8159013e02960528262813f028407e868d0481027604f92eb0b3a02fc346820f25360272070c01d008a00e407081590216578433b813f0b3a03f4140825903f2084c1b0814503f903f603285ef1daa2b6a070c077003a040401b40bf8b3a137c1098ac7153202ce3238d6e81433024109409f8432094c56b409d84320bac16d4039806e007401c86ab21c500e653d8076806f00e425280370a5204bc131403780720274022801d00ee00dc25280a1093a160406a809e81431e442cb8905093601a42528dfd2bc2028421b81b500ce00b4735870d10ce018405940a1abc2183c3c8859709be168c24d861700ce15d428084a9014102ce1df82930f6d0286131864720fe17041a888a2813f102c1314087a4822bf201cc039010e086456b8afd24820112043c08700722e6a043c039008a4644112924115e900e604e8045003a01dc01c8ad7006e2c3404383ad0b4608642cb87910c8e17bca6b8d6f09522aa404f885d2bc1021e10c86470302086432387910b2e2c34af081c70c2e15d404f84a929ad00de04e8037008900e604e8045003a01dc0438259159e02cc01c4037803a00dc03b4087803a0274022808700ee00dc109868d06c216741128281063a02840fe87711e323a1426284c3051e041c46440a1920a028452181c706624da43f281e1090a104416d403782aa00da043c01d00ee027402280870167007403b890525361f040594087806e00e450380bf160900e601b890500724a6c3e0827723aa37645584039920a0284521833107e24da43f287fb0252230a01bc791120a021c07080fd009a00e401b936908e659c207ec0870c021e442cb89050a1204c4269846d00260ca40924037920a57840f184fb006d03860438601120a028419883f108da07844298124813b04fc0ac815104b203f404e825b078e0b2c1128281008a1164070845a82a303f404e8045047a0f4c07ec09d01fa2b0a04ec159013a011400e81511586106c563815583b624142cb80ba82a3027400e804502aa0f4c48281db0b2e02ec0a8415583b624140fc89ef0b2e02ec56d80bf8bde068205dc6ab1bd5027604e81d7008a129419e8742813b02740aa804500ee02740af863d0e2e02ec56b8acf15862b1c34690191812535c5e7842b085a409426180be8177055c04e801d00ee057c31e804503261e4448282472bc2185c6f780ba813b011404e821915ae415c575409d813a12c2070c59d067a0d640678f3f19c21c440cf82a8813b00740af863d013a2b3cacf8ac313d618f40b0877101c22aaa0b0c89d11420f5c68e8392813b0f4c07e809d1bde290a0afc16104e62b5c0af8ac284e7) (q (ReplayFast.packedGroup 6 0x6ba001c001000602248cf876d02fa28745f6812d0676391c03240898ffa000203fc173061609ba001c00b0006285c00d8b0d00fe2b04000919f0eda01dc38b8d7703fe17bc02f899f0ffa430cabc858d09660622001c003000101fe005800100ee006c0018a17161a097c8cf876d0e2e07fc2f787fd2af257ac09b812d12d202448fb87110b1a087c1ad401b806e0004012809f014a006c59c833b02fa4dcc0bf919f259a09b4619401b804a00dc052809f0b8a0e74000844d0eda05f48cf8a1d003601fc56084e5142e090c093833b06ea263c4d181a30866046c04181b280ff28748cf817d100a4dcc46086930676206c5e385b4803728748cf817d014a01dc38b825f0006285c19d8ce100fe006c554407f8676049c3b6807f0111029621c9142813b467c04e409f8b8a000401286cb000a002c04f8b390676029455c87790f2a09b40058b3918ae120c49840a5813e0cec0058b39140e000401286cb089a097c0498aa107ee17f406a83e5011a249c4ae82752445027e012869f0002000c04f4075984e1db440288c1034e467c0ff8d77067610bc5e3836f072201d204fc00b000a15a4a56870d01ad027619d8bc700e902562ce80b2811b467c0ff8d77024d00de01b800100fb2b3c029800315ad00de000844d011a00dc1e98bc915c62ab456d92eb04862e0c0ce83831ae500de01b80050c8e52ba01bc25f00020094365844d00fa4bac005876d006e05fc1e9919f17922bac812921500ea20149668615094d0236000808d07a60b12046c0770002009412f808d25d602541d1801b07ed0256975844d0eda05f40bf919f179259d43e287fd0ec101d63b68805259a01d2046c25f0b8a000401286cb089a00dc03ec3d315c500de975800b000a1db40bf83d3233e2f2457592cd2afa09b4402836f080e01d2000c00516662b440008abb006e282c046800b00f9000612f8037000a2ccc01286cb089a02540028ad1141602340058b3f154601dc38b833b015258dc136881b067635dc06a809d18a220642b0800110e616842cf875104921fcc10f40019aee03546b785bf10f21964000811c813b052c0b28961125207549114095800a2b44599833b1e32518c049c025003601da03ecdd9167d00de0028b3315a200dc03e839d15761dc45058025089a024c59f800b11e210e4611833b04862e0c5838ce11ae606742e480f70b8e068c7468dcb030a26442194093800a2ccc01b8572808f1a5c7c54037804a001403b8041000a09e400dc38b03c61e6400d8744804b001401b8225045a0094a5281fc804b00dc12c802508a208c410d844d04be011c8b9800a811304dc09689690129011e0028225045a1db410d843d081a0fac6398431085e299c316868302ca1b5449489a50092011c0d9406585863c6201bc025000a113401b8065159627fc58f8b210dc62ad49a18a9d06760f4c35e8b8302fe0de407680e9023633bc723870f030a04b43ed889d0a624dda032c037004a001403289eb01122b3c5498ad115ae2aac639814104861a24343887310ea202418f4065889a009401b80930016190466d806481270194002843d0126163c4028c73184e315419d86890d0e10bc0bf8173233e0b740934065800a2ccc5058abb15460a8c3b8833b04862e0c1e986bd02fe0de40768065084a04dcb3a852a80cb090c1bc80e901da2e0c3b88337085e0c7c0b1831b050e043c08f4037804a01dc38b800504be00dc005806b00ca27fc58f8b210dc62a740be833b19c205fc8cf8137025a049c4b4807f012b087c064818480ff0924723837901da0ed2032c065006e39c40054065806e002c0358005141617e4046403784be0094002844d087a00dc80d865d15962b3c3608a9315a234cc4608c27086210bc343816302ca24944d2862d009206cc36a804786e6045a01bc005087a097c012844d006e504c62a80471f2a2c7c59086e3153a2c04723833b01e24b3472283791c5a1d1c0194047a82631547498065233e47940238aa128724b3474581c50caa30ca032c005282631545998aa304fa2c1c533833b01e23a2c6a396ad11960de201bc005087a097c22685c5006e27fc7ca8b1f16421b8c4608c270676069c217817f233e01d43ed817d1261011e3b68805184e0b742178074804b011c01281fd000a0894a52822c808f00940858005089a011c45e800b00d601944ff8b1f16421b8c55a934302fa1af419d8b8307a605fc670813700be0de44ca89a90346046c219819d0e9e020c2634065804a113408580470016190466d810b008e0014505800b021617e42b74047800a10f40238acb13fe3e5458f8b210dc62ad49a188c1184e0cec35e819d034e10bc0bf874f066e08fc0be836e808f0014023901b0cba2b3c5688aab1a66230461382430d121a1c217807f02c9011e0238093100a34cc032409395720cec3ca817f0d7a3a2c8f290db186501962c78805184e230434486871d26467c16e809318aa080c02f82e900c9024e3438689100a1b4c668862d02ca090c03fc9a50365011e0028b3315761dc419d824317061af4218842f066e059418d8929008e09c203ec3d315c900f6002832504fa00f2032c9a903650096085800500ee1c5c012800b00d60194140821b044a08b419d8ce10bf2167431f8fed10f212b40b581e901c90196012806b00ee00140328b1f1642) (ReplayFast.packedGroup 6 0x2cfc50b8afd0eda0f7419d845f114236140bf919f16be24cc3ed8037025a049c723896702e6087c1218c4722bd006e000812b0d9600140118025003600ec57a89f31fb200e40ce90191aee027201dc01b0046222c106403980022bd401e80748037009401180051416006a01bc187033205d409340358f460afc0b18d4125650096000800507b20182011c00103a1006e0008005268a0d9c57b400180460004495801a8003000424d80230016129400d8025010e137a012c00b00021294052803903ad008e002800100d21464012802319aa137a011c077004600d400d40258002009400280690a32129426f8c570d2e1a545f88263259a0162012c01b0696008e00084a50046126c2b884de8047000400285190936006c252826301ea1c34034880504c6008c34f80d6804701a45f882630676008c348869300b2092c2178374804731cc034401d8cee035a00dc0050002150c13180f5199d0006000801d1256006a00ec03b04320014116825900361b2c000844d00ca07f4417801d06c20f0c109920d181609b49668165134a1cf48448d010ef2084c19d8037181609b49668165134a05cc4c3816305021cf4012802300ba06a429983e9107a211c6c288bf04c100de8f38fc08047008c1888126803b001401d822d00ca07f410c825905020cec13692cd003a4dcc2ce803704620f9c2fe8f8d042a082c264849104210196000803b04320014116825905021cf412f833b00fa084c8fb883b17424b340b9808512e20cec2d28715033e0934b66403b807601f40328ad7000a2b445558779158e27ac00d86cb05a217bc80c95eb022a1f74088406580ca001459f803b15821de46bb833b233e01f45868a1700361b2c0468133010605cc746807e810701f458685ef139e001459f803b15821de4a56839680cb020c01d807d17da09b49668065000a09b41b1808d0ba21ba418b883c810701f4020c33b000a2c1c505804128c605fc906883b19b2473c062403b80fa020c01d8ad7158e2a4c2fb825f00361b2c226800515a24b346058e1f02c6256c49280f10092045caf582748077020c000807700aa020c03e801b0112097c365844d0b0231548cf808d03fe35dc4ae804f04ea401401d8a988113000403b878304be1cf40028a0b00822c1c55183d3067603c41368df106ba03440548d730472397c460869502ca02140b9896f12f2049c126916303f63eea041c00100ee040400d4081abd602aa03ec00100ee00d400d406b805e34b201ec6470b3a4dcc43f808d259a09b40b9401d80020d2c00dc01d04b2086c03b833b0e2e006c005803d03ce084a01ec01b0016007412c821b006e45cc118401b80020074002822d0436096421e801b06563a2c8f292cd02ca2694012c2130e7a03cc844920c803700740008037000a08c421e807704b20cec3c08f0d09ae006c3fd8b950ebe0b2465f88c3040a399a00ec001004a01ac00e807700160014019835f1ce2025454e40338f023c3426b882b0ebe065c11c86d71ae50076012806b0016000403b8c5f16960072012c033000a10f4226802509ba2b2a012c0331696001421e803d13c601f45a589e3000a10f40129614807b00cc002843d089a042c5f6803d00fb2c8458092cd04da01966058059811a05ca01ecbed1696009401e403ba59a12da012d2cd04da0092019c037000201dc019800504d210f43c08f0d09ae1fec3af88c311820c042088677073209141a78c630356041201bc00118be01da019c001000a10f403b803315962b4422b91e5259a2b2c0028e8b15261b0456889eb003621dc1a28347199e08dc3ee84888067001421e800100ee0cec00d4025a33e3a4c8f2817321b6049a00dcbc31e1a08e43fd83791182039c2f64003a6e605f42da400180020894012801b000607f401b8033014a090c1cf40338002000c0fe8005045a089412c801b04621db4140840d0432230446181a70676090c14383371ae603a418f4003800a0004116822504b2006c118876d089a00dc1ce8003042617dc019800b0b46284419d82db10f2046c07890931c5900ce000801b0462000c10985f7000a08b411282590eda0a04206821907d623040d380f106ba391c71690930065000e01b825f000a0004116822504b2006c3b680250d9611342e280a5081a08641ae8e471186096411888c1034e01dc38b8005045a0a041f39077027a0af41b7821f185e259c4bf8002806f000412c81f9067a00dc005800102d900de0008005081a086417588c280370014000822d003607f4a5282248037009401d8005000208b4112876d04b20a0420682190126084c61388c10676069c217869502ca55e472381850b4e3c62001c2bb00b22112000c00100fa00dc1ce8001004a1b2c226801b0006281c58280650b46022459c88f108720cec0488ab90ef21af443c817d02fe017c09389a9013e0204041868b00fd020e503805f1352020409c899312b204b455c833b0b4602bc041843319ee0dd407b823b029a095431540af940e049c55c877900fd02062d180810d1e03e484485da813f281c09087fb1d1a236433b88010e2a1c4c3d78c330306051c3154091800600940448b3900ca0254550803b871600ea044c0650036000c582868d1182001423040658002000c6bb81af00362c14002806511821a5c34a92cd2032467c619406588c2)))) (q (q (ReplayFast.packedGroup 6 0x565e98c10801b0004442809b0046003400a809b002e489c17880710c8e018200bc015001a015cb554015800e00940008055000200544428001000a030c00689e3064e00ec00b86cb006600e4586870705fd00ee002834b00a500e601e80470072302c1844039a0b22a8a019c00d15d62b9496f8adb15c2516c80c95eb0ee6044200bc001000a030c4f182af007600e2006c0050f0e00cc2cb800d002e207c47680450232048c43786ad05c60b3c22181ad19624f5a00bc0170f82019400b87c1253600040068005002e2e1c3e0888500de01c60a192bd2095005e000800d002e22143134017800200340028017018600cc1a5888500dd005e0028033001a165c3c38b870c1e001c313806f0286005c5ab904a80df026c44f889d00c227c200bc0050286005c37d81d9104621ac1838f032095005e33b86a50d42208c009886b05e60c1c3ae8f03097e005a032c89d000e0192036c0010b2e183c442838500960a44285854b040d01963238001001a00140618033069601843d640638002165c3c3860f070a012c14593d904ce134403180dd0f2d018e41193810025018644f817b1922018495e83d515da011c2cd80c50be2205c089406195b22b6c1278ae0801b00044428001000a00cc006809b11d2227c31e83c500b6013402e8647097501763c3882313b238ac1468329065e01cc009854b1721016e00083f1029258ca019c0010066002c02ad29b110a026a019c033000e5aaa019c001000a1e1c006805b13c601540198039110a00ee01d9059164e2cc41db89cf25c90156000888500a7001447483f503de0c32020cccf153900ee5868b0116061fdcb1d91fb0fbe436421491cf024e0a6a01ccaa9153a31f454c403395d62a54abb8adb1182351c2ec87fb097e0ce45274005806600140fc82251b72002a019c001110a00ca01bc00d000100ce00280258136008e94d800a803717f4550401580c60002002c005000f22140004005802a00140fc8219006e096a002c015000a2bac0198b30800b00540028b292a322f02002c015000a281c5718af52b06014a002c015000a1c143b48c6b2c825a6c01181cd000e006c023803b0159008e56d8ad928b64b3c70e85ef0189006e5768b01079a10641c4884c802b00940008005002a2cc45708b0320b2010200ac003000a005459c8a17161a2bac3828769068621e4b2081ed049211e44b1932b25450056002801500362b8c20d8b048037005400287050ed231acb20969b039a008a00ac005002a2b8c4568b04802b0014382876918d65904b4d83b900361b2c011803d008e14b41eb80151141008e56d802328b6020200dc7692d361c14b208c6b000a00e4003801a8077196c86b401b960212f44ed8080800b009400d8855000a2ca45e08b30800b009400d800515d600ce76f8afc800b009400d8855000a00cc503805315e900ce012801b000a17143b48c6b2c7600cc003803c800b215457189ef15b21da40028a6f056a36648fc80ac8037171400d86cb00762ca45988ae1140600cc01e404180c62a7a01ec4290686015476a403b807a006c36585c50076281c571806100ba58ec020856e80c300042fe8063154101765718429068601bc02ad1cf182e015201dd1d300ba1da4635803a80bb000c38287692c8231ac226809b113a227c32d838e80b3000c22981950815008e00085fd00c62a5200dc00100b6006c5948b31101e556a00dd3a100462b8c58f963b0ca2436474587df1fc60d0c00d40238b8a1c143b4866f2d3659041dc80390046001c68c834300ab48541b7403d9672285c01e4053879a2ffc6cc86592c7642046da83890f1a1162020c5fd0b3a191c20584cd01960d5201ecaeb0077026c38287692a7e1da43829641113e4d2c1eb84af02421b1c0384039861a3f2a01bc31d1b6900d603c8b38806744c41a18f63014e338423b4025844a127c10c4023839a2c7c33e806e8037473c619401582de388a002c46515c627bc5758ae1106e0792001c34d0003000c131800102b5000e0028003016e2b5c0008bcc8007000c00080050046084c116825b0676483467c9231002a302c20f92b718ea1bac1d58024802b0004001825b000a008c1098cf906c208b400d873d04320054005402599f2006c39e8c0b1fee1bac90e816480470004001825b067648c401182190016167443c801b050201dc38b878109ae317c3af823107ce08e46b781f50e2635cc322813d01d2133a011c0030002096c20f801b219601da001c0050046000ca1692410509000e019804100060092019c03500ee006c62f803300a900d600d802300ee1e0426b87750ebd000e01183dd114219348cf8c7107123fdc00140258016008ca16800500460f744508b5f0a7231c459f8b07059a2e841b383890cb60df42108034804700040028af7004600140008af71aee27cc0058afd004a2bb40a1919f01450096000800b15fa006c4f9834b00da2bc2011c3cb19b5006e000801b0016014c01181b104c5008e00d8023044a0014116876d0016167401240238046000412d8af5000a2bdc3b6801b00a60f4c8cf89f3067605fc005817d024224fc3fe87c52e4659d4723829e804b089400d8053000a0ffc1d482970e8e35a2011c01b00164904029401b800a000400d8263094a14a4a1685188037001400080770e2e006c10c8ad71672) (ReplayFast.packedGroup 6 0x8941fe85211d2d00ae022800f045a28ec6c4852f0055012e12d821907b23fdc95282ee805f096c005821907b23fdc637845d005e1b541b7402b806e003c12d8045045a0c541408005073a3d7c8f78094804300dc022800f045a096c01080b30056084c2d183611efa0e5c019c201045a0a041c6830f02d213c40b2402b8166008412f8037008a003c100822d04b60a042ce802b08ae0892015c705100e2eb46c48879187a12bc1a281c1033e25a42279051011d0086022800f045a002c019400f80e64a6c0228021001e001c314400f8042003c005806f0d9600dc0858c910176012c44e889f02f607fc0158afd0e6e2c344e783df25620c542f78139024e409c4b0844f08ba074ca21819b1ac100ae0028037008a0084025889d00de227c05d8c9103fe05ec03f8ff707be049c02b92b1062a202c01585d080ff0e7455780991fa6426a025c045001652b403780bb0fba324402585ef2bd64b3400b404b808a01bc18b402b86d20a0a010c00b006e0114003802100561dcc24a402b808a00ac03f8007009600dc005827f001e01bc30781bb113a18f409d81bf0cb6227c6488b3f15ee4d14583835307be117446182e1002d0086003825f001601bc01b80730176008409a8afd161a285c4e7889d0bde196432d84408043008464785ef0b36227c5d091e703fe331405b80210bde166c66281ff113e479c5d0800f0d9600141ce8099259a03ea010c02b0e7a01bc01b8b0315da27dc20f889d1b3219641fc889f19ca230c4b680af025a008424c40bb80e6002c0378037008a2cfc57b8a0b268a2c1c41d88c5113e1a54049c3df0a0d00862578020805701cc94d800700de00dc022800b01260ecc64780bb15fa00ac0d740bb806e01140ff80730bde227c8f3859b1ffa2e8466280b79fee24b2056c1f30141024e049807300de00dc0228b3f15ee282c5998b07113e0f7c1f080071c3a02b45954093808a001c2494073800e02ca037c007016e003c34f90e3008a06ec44e8045001e002c249803704fe1a7c00286050c7a196c037850f0dfa1be40ef853b0ace024c039801305420eec9fc82f501760334b9280770e6d02ee03f80850c39003e003800f016f191c059889c801f001c059889d283e0114192863d006e002c176800e816701140dd4003800608ba057c00305a900060c78000815721f400040a98d6a0002053d20300010296061800081471c8c00040a1800612d204fc2f900010276a2c80008133000c1c74097ac66000204ac00305a5024e93a800081232d94000408f80060872046c36b000102261f78000810f1004000408584520002041c221000102061bf800080ff0e14000407d87020002022c001110a0114002857b008a002c03e828104020e8410d807f074a084c2d1887907f60d1c9ea86b9097e0204112881f1de102063b484d480ff01f410d804507420804005807f170e089203fc03704b60a04002839d0ed259d42ce863f187a17e42dd887907f619b425781eb033e255c04c407d804a011203acb050b3630341324045800e01d401b8201008a0864155807d07b2000c01b81fd04b63434140810b06262e1c1b0821323d201fc2118d4d01d612bc0dc407f8d960a0468b80b908cd01f60018075006e080410c825b0502042c002839d043613f41ec8c3b182e230c07780c7012e2e1c32989230c9e0b9c47382d280eb225c022803700ea1a045608afd259e01de598809b1dc61b1c38380b907f630f42604075806e01c45c380371922026c44f807700ea01e63bb8aaf049e2ac203bc09b006e019403acaf316060f7c0c5407191d24d846358c0101363d2c363949f0e4e1c94b20865b09e204b2036c3b90d0901960018707113a05ec002839d249a3b64a4f964100be04dc1c789b312f2107c6378c792bca1d0440b88a8807b00f45584055821a2bc2022c055008a01dc1004055808a086c10c8071006e0f645f4404580ca01c4085804b0f3e183c2cb850b095201b402a8a170c8e15bca6b8045161901b63cf85970c1e012c28584a900da191c85940558f3e165c307804b0a160a2c2508caf00aa042c03a8c6b0add01d6000879f070a012c148900d00e6165c307850b0a960a2c2508055006e01140a18eed052a1bec20f886b037e0c1c22e407180e2080403a8077843201541458225097e05e203ac219006e0f6407788c308ae0c72038c00100ca0e14025879f00aa183c2cb828b0522142c25082f7197601bc776863080df1a7c318406d80aa01142ab406580ca0fd4474406580021e7c1c2804b052200dc00280650136018c11993d9054e4664224406380c623a2032c003006e097c04d88e9199e507c32d865915e2339420f8741096a4a8a031d41f0ed20b9a00ac01514150186000833107de2fac21c88ef2ac5015e25b8ab080ab1e24036806280a7208c3ac404780020944047404580020a2c3cf80fe807f17f454b403d955e35ec55a403b8d42214201cc001080658f4b19946f06061e9a006c03f000100160008885000a002c006859d03f20d0c1d08878800b001c01c800d000a08640fc859d040208b41d084171b7e0e9c43c4039801a00141168033831a0862002c007001a08640fc8005006600e417583af014100e62ce8201043619f431f8be90e0e0b5c43c403380660d2c1d09323042500ce100821903de03ba00bc59b0155)) (q (ReplayFast.packedGroup 6 0x387407883df13b64604283401b802a000c3b2800509ae006c0ae80528027225c00280150e5e29ac21a801302ba024200dce51077a307431a4015800e0054012801b0062000c00a8493001e009c4f18021013623a494d889f0c7a02d42aa859b1742331401a876901262bca01ac01b002a00c401380030042124c474863d001e026c94d80b50aaa166c66289e300ea2bd200dc003006e1da400d403180064d842498005006209ac030403180064d842498331000a02243b28021120a38ac05587fb0822230c013c035000500860018063002b000c10087690449000e003800280131fec11c8ec28007000c00580090402003c11885fd10820054116859d050200141ce802103760e341878f2303e612bc27883470b26060c15289b9056e2494024883f108e2004401858502ca18fc9f540218b3a17f441440158012008400a82128043003c0048231000a000c00584eb0af6086a00ac00f001208c42fe80050006002c2ce83fb07420804018857b04b6086c1ed84750c7e009c14e90b2800700241008005073a086400a825b008a000c116838d08260c3c20b860b18ae37e401040038012080400782311a2e17f41408837000607f405c80470242034c01f859d0079011e41b804b0012086400a832107b2230a01fc00f106e002401f80470462005412d85fd0696084c1ec91e88097002401f8047002a096c10c848b1c3a0d2c10940038012086400a825b001e08c402282011a2e0e842fe8281000a0e7412f83d9182e23145ad800302c625ec09081c90691000e14081c3034a588400140478012086400a825b192a089201fc0090432005412d800f046201141008d17074217f4140821b07b613f406d8027007d01162108fa0807f058c0b989b5044d00f632485bc802b002410c8201000a0e7400a822d071a0c3c20b860b18ae36fc17282b1004307c427940158012008410c803d002a0024007823102ce0ebc1094015920a1b2c00483a1040200540fe8c3d1a2e02e41a5800f046217f4140821307860fec1aa83c102ea034c70b403d8012086400782310bfa0a0410d80b10012080468b821b106e008410c800f046217f4140800501de3a2c06d8109136a00bc0fe80b90242194c0e58454805f1e240c84021801208940108219063a00bc10092d5062608e40408331051208244818bac805f0024100870504320a0410d83b925aa303c5e0868901b100860048201044a1c1410c8281045a11ac20683eb0e92069c2b080d9187d00260128008803b004402e4015800a0224007878901520204198828d0fda360c06f80a3104239f2004c8e90c8e003c00e88e90c7a0084a4983c5001200140178015007a0e6c24a8033018257c4046403d887a1b7c01e95ff255a0c92019ce51007618d2017c34b005318f421e832505da507a004c897001e00740528021292623a40bd80150012125404d825f0cb21b1c05785b900522aa45868b3f15fa3cec1cb83df05f500a604d8065292500560108015000a0e74226949311d205ec32c809905720af495188931b3a2caa004c25f11d2191c00e88e90042524c1a58008804323a4323803301363044474889f0cb205ec002839d005200bc010803f00ee2b0201fc09b113e0f7c608803f03162c0a01fc065113d00ce00e834b006500be007801d014a23a404d889f04be002432c817b069600bc1ef804f008a2cc4383803e808b026c44f88e902f6304432c83df0242003c20f8c1700ca2a7c0358108801305ec04d8c1107ea507c9518707057a527c09080a1135600240f8851480432abc0108af2805f00a404d8afd00ca2bca014c01d001e11340528029001e00bc026801d11d218f401984bb00b900ce04d889f11d20fd4032941e805f003c00e80a50136227c474817b18220014044844d073a1e2404080470052196404c82ad0e62057407188230eb225243ad84db0116029a010c0b9013100760128033000a0e7404d8f4b003a0084a49889d02f631acb208725293e026409089ab005e11847b6814f2bca2e7a017cac1167253f459f401d912e3d2c04d8033001e01440178045113a227c1ef817b18d600740258ac116722aa42bb89cf161a19649f485b9178a049c79d8172809700bc0198070803b026c017889d1e960074a4f804b00ae0fd2025c09b001e012a02bcc6b0136227c02283df113a3d2c03682e680a3003c12b8581009734ac05a401d9e96026c5948b3128960074607404595e631ac7a5809b000a0e7444e889f2c82527c0bd80988037003c00d4037801e29fa019c02504be00bc04d8f4b006620dc0108037292622745b583e107be196405081f30b9500fe4e7803f166100ce7a5809b005e097c44e8c6b113e5b7c019817b0d8e0144b20803f8e4e02b443c403787a22bf2019c00f007e17f45548a9f03ca2a82014c64700522272017c44d1e96026c002839d113a196c32c8c6b113e0264b2082b316522cc4a259722805316743238005073a22842dd82c1005214dc02c4021965607dc594400f808a003c010802b800e0db2010c007001e00dc022822d04b6042c01081fd062a02cc1bb8dd50ff615640158213005e002c2d18f7d006500be12d821907b23fdc70e8c7523de1e2c22e402b8afa00dc007825b008a08b418a8201021600142e2802f00962e2461882350c0a1aa446e84111a5e11740df86fb0056) (q (ReplayFast.packedGroup 5 0x23401d80c10c76024412e851b0869004e00980031f2e01a200ac007001e000c0028013092e0c643ea80228027003c0018518801f001c00740118006019a007c00500060064001800f002a0d2c009400f8022125c0078003000a137c00586590cb6000c00480050a52006c67281208037000c2948069004e1daa008c003003a006c26f859b00260054308801f009a0174008843e803f004c00a805b07e2290c0438823196212ea00ec01300fa165caf08dfd103a00ea00dc013075e005600a80050006002c00cc64700ce22740024017999e001200ac007000600540e78068802b000c00a80170036007403480030936006424b401d800602244828069015600b420884350c3e1aba00dc003002a126c001859d092e1c1421f4017800a000c00a84971cea150a00ac0030936125c0348013002a005c00cd2ff0ac5005e044890501020cc404b88eb0156360c0f0843500761e7c5218ca50fda18c432f80a2802b000c03481d700f600542b180030e36126a00ac0030936125c38280150206137a00ac0130d3e24141f895c90cbe00e2009c003000a0fb42a1400f91d20012004c00317e1001613180038006004c01580070026001400480150af6086c007881f001608c400182ab09d6084c49b89ad18c608e446e80e71bbd002600380130432005c00a8003000a0aac1ec80190012302417e8212801300640098017002a000c1ec8219001e08c43b2834b014a084c1e180f1118600241bd4019802e004c00182ab07b2097c10c800f04b620dc1ed821b0b12011400c4017800e005c0098005002a1d3410c8089001e0a0400182ab014a016c058821a802f001c00280150e9a022400980030556080402d802f01dd004e00380250026000c00a800f0d02026c052801d199e227c474801b02f6191c1a58c91003e01e41ef8b03008a005a00ec0130006003c00a809b0c5201340028ccf11d2191c00e801b80062c743bb8ab48027001c012800700260054001800f0136029400d889f11d2225c0bd8651092a278c3b98b3f15ee2c841ef80450696005c583401b8026000c00780150eca001404488e90c7a191c014850f0066030404e80e309a219a42344013800e009444b809b0026003c00a80a5106e097c39e800311d2227c31e83c502f6278c00d80210d96196400f83df00be048402789c713921dec01889cf0e0e0fec61e80a109821caa018c00f083e31bc4618c17006201ac34c81bd02c500c654c80279c3a0c8200fc00f11d219644f1809b113e05ec00a873d000a0e745798a9715da0264078859b0e0e0acc1fd85d7187a007a010c00f002a02944f1889f07ea0104ab2805518ea) (ReplayFast.packedGroup 2 0x38005112e002c00880052536001c001800f00d21b343b58003001e001400880130c22125c22680010ac618a4a9f8727042e000c00780050012125c66594930cb60262000c0110006004c0eb80170a8600540078089001a0214041804305ee038c33484d1000209ea006c015010200343c78089013e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476674 : (runProg 6 (evenMask 217) (s2476674,get4 s2476674 0) p2476674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h27 h28 h42 h53 h58 h59 h61 h64 h91 h100 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2476674 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u53 Z2809 53),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3924,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,(R u100 Z2254 100)⟩,⟨⟨(R u7 Z296 7),(R u122 (R u121 Z2977 121) 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z984,Z4007,Z984,Z984⟩,Z1635,Z2387⟩,⟨⟨Z507,Z3308,Z507,Z507⟩,⟨(R u71 Z1155 71),Z4124,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1846 100),Z2486⟩,⟨⟨(R u70 Z664 70),Z3550,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,Z2019,(R u100 Z2676 100)⟩⟩,⟨⟨⟨Z35,Z2838,Z35,Z35⟩,⟨Z873,Z3943,Z873,Z873⟩,Z1543,Z2289⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4026,Z1032,Z1032⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨Z558,Z3327,Z558,Z558⟩,⟨Z1191,Z4143,Z1191,Z1191⟩,(R (R Z1903 u69 69) u117 117),Z2557⟩,⟨⟨(R u7 Z701 7),Z3642,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,(R u57 (R u42 Z2074 42) 57),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2882 u184 184),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3965,Z905,Z905⟩,Z1576,Z2332⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4047,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1757,Z2430⟩,⟨⟨Z581,Z3390,Z581,Z581⟩,⟨(R u57 Z1226 57),Z4165,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1941 70),Z2601⟩,⟨⟨Z743,Z3750,Z743,Z743⟩,(R (R Z1479 u89 89) u125 125),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2753⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2903,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3983,Z952,Z952⟩,Z1614,Z2358⟩,⟨⟨(R Z469 u106 106),Z3292,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1120 7),Z4083,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1798,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3472,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u122 Z1308 122),(R u7 Z1976 7),(R Z2645 u123 123)⟩,⟨⟨Z781,Z3902,Z781,Z781⟩,Z1497,(R (R Z2217 u105 105) u123 123),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2813,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3928,Z845,Z845⟩,Z1523,(R u100 Z2258 100)⟩,⟨⟨(R u71 Z302 71),Z3052,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z4011,Z999,Z999⟩,Z1639,Z2392⟩,⟨⟨(R Z526 u91 91),Z3312,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1168,Z4129,Z1168,Z1168⟩,(R u100 Z1850 100),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z673 70),Z3602,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,(R u100 Z2038 100),Z2680⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2849,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3947,Z882,Z882⟩,(R u27 Z1547 27),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 Z3195 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4031,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1693,Z2414⟩,⟨⟨Z562,Z3353,Z562,Z562⟩,⟨Z1198,Z4147,Z1198,Z1198⟩,(R u6 Z1912 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z3651,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1440,(R u57 Z2081 57),(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2886,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u27 Z913 27),Z3971,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1585 u91 91),(R u42 Z2336 42)⟩,⟨⟨Z424,(R (R (R Z3237 u59 59) u61 61) u191 191),Z424,Z424⟩,⟨(R u70 Z1093 70),Z4054,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1769 u36 36),Z2434⟩,⟨⟨Z596,Z3417,Z596,Z596⟩,(R u57 Z1234 57),(R u70 Z1949 70),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z751,Z3800,Z751,Z751⟩,Z1483,Z2179,(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2907,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z3989,Z963,Z963⟩,Z1619,Z2369⟩,⟨⟨(R u27 Z477 27),Z3296,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1127 7),Z4088,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1830 100),Z2465⟩,⟨⟨(R u6 Z635 6),Z3495,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u122 Z1315 122),(R u71 Z1991 71),Z2649⟩,⟨⟨Z789,Z3906,Z789,Z789⟩,Z1505,(R (R Z2222 u105 105) u123 123),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u53 Z2818 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z852,Z3934,Z852,Z852⟩,Z1534,Z2268⟩,⟨⟨(R u71 Z310 71),(R u122 Z3092 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z4015,Z1003,Z1003⟩,(R u1 Z1649 1),Z2396⟩,⟨⟨Z534,Z3316,Z534,Z534⟩,⟨Z1176,Z4133,Z1176,Z1176⟩,(R u53 Z1866 53),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z679 70),Z3609,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,(R u100 Z2048 100),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2855 u117 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3953,Z894,Z894⟩,(R u27 Z1553 27),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3200,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4038,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u42 Z1710 42),Z2419⟩,⟨⟨Z570,Z3376,Z570,Z570⟩,⟨Z1207,Z4152,Z1207,Z1207⟩,(R u6 Z1920 6),(R u122 Z2581 122)⟩,⟨⟨(R u71 Z723 71),Z3668,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1453 u61 61) u157 157),(R u42 Z2124 42),(R u53 Z2713 53)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2890,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z3975,Z928,Z928⟩,Z1590,(R u42 Z2341 42)⟩,⟨⟨Z433,Z3257,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4059,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1775 100),Z2439⟩,⟨⟨(R Z604 u5 5),Z3427,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1275,Z1958,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z760,Z3866,Z760,Z760⟩,Z1487,Z2188,(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2911,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z976 u28 28) u148 148),Z3997,(R (R Z976 u28 28) u148 148),(R (R Z976 u28 28) u148 148)⟩,Z1623,(R Z2378 u106 106)⟩,⟨⟨(R u27 Z484 27),Z3300,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1139 71),Z4094,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1834 100),Z2470⟩,⟨⟨(R u6 Z644 6),Z3505,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1336 27),(R u71 Z1999 71),Z2656⟩,⟨⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,(R u42 Z2227 42),(R Z2800 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3938,Z860,Z860⟩,Z1538,Z2278⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3158,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u53 Z1017 53),Z4022,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u1 Z1656 1),Z2404⟩,⟨⟨(R (R Z553 u28 28) u140 140),Z3320,(R (R Z553 u28 28) u140 140),(R (R Z553 u28 28) u140 140)⟩,⟨Z1186,Z4138,Z1186,Z1186⟩,Z1883,Z2545⟩,⟨⟨(R u7 Z694 7),Z3632,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1425 u91 91),Z2061,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3961,Z898,Z898⟩,Z1564,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z383 1),Z3204,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1725,Z2424⟩,⟨⟨Z577,Z3384,Z577,Z577⟩,⟨Z1214,Z4157,Z1214,Z1214⟩,(R u6 Z1925 6),(R u122 Z2587 122)⟩,⟨⟨(R u71 Z730 71),Z3691,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R u42 Z2135 42),(R (R u53 Z2723 53) u181 181)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2896,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z948 u91 91),Z3979,(R Z948 u91 91),(R Z948 u91 91)⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),(R u42 Z2346 42)⟩,⟨⟨Z442,(R Z3261 u125 125),Z442,Z442⟩,⟨Z1110,Z4077,Z1110,Z1110⟩,Z1783,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z618,Z3446,Z618,Z618⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u7 Z1968 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z772,Z3897,Z772,Z772⟩,Z1492,(R (R Z2195 u59 59) u171 171),Z2766⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z4001,Z980,Z980⟩,Z1628,Z2383⟩,⟨⟨(R u27 Z493 27),Z3304,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1148 71),Z4099,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1839 100),Z2482⟩,⟨⟨(R u6 Z651 6),Z3524,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u71 Z2004 71),Z2665⟩,⟨⟨(R u1 Z806 1),Z3920,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,(R u42 Z2235 42),(R Z2804 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u53 Z2810 53),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),Z3925,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,Z2255⟩,⟨⟨(R u7 Z297 7),(R u122 (R u121 Z2979 121) 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z4008,Z990,Z990⟩,Z1636,Z2388⟩,⟨⟨Z513,Z3309,Z513,Z513⟩,⟨(R u71 Z1156 71),Z4125,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1847 100),Z2487⟩,⟨⟨(R u70 Z667 70),Z3551,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,Z2025,Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2839,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3944,Z875,Z875⟩,Z1544,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4028,Z1035,Z1035⟩,(R u65 Z1673 65),Z2411⟩,⟨⟨Z559,Z3328,Z559,Z559⟩,⟨Z1193,Z4144,Z1193,Z1193⟩,(R (R Z1904 u69 69) u117 117),Z2560⟩,⟨⟨(R u7 Z703 7),Z3644,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1433,(R u57 Z2076 57),Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2883 u64 64) u184 184),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z907 27),Z3966,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1581 u91 91),Z2333⟩,⟨⟨(R u65 Z405 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2431⟩,⟨⟨Z583,Z3412,Z583,Z583⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4166,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1944 70),Z2606⟩,⟨⟨Z745,Z3754,Z745,Z745⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u42 Z2143 42) u58 58) u170 170),(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2904,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z3984,Z954,Z954⟩,Z1616,Z2359⟩,⟨⟨(R Z472 u106 106),Z3293,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1827 100),Z2462⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1312,(R u7 Z1977 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z784,Z3903,Z784,Z784⟩,Z1499,(R (R Z2219 u105 105) u123 123),Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2814,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3931,Z847,Z847⟩,Z1528,Z2259⟩,⟨⟨(R u71 Z303 71),(R u122 Z3089 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z4012,Z1000,Z1000⟩,Z1640,Z2393⟩,⟨⟨Z527,Z3313,Z527,Z527⟩,⟨Z1170,Z4130,Z1170,Z1170⟩,(R u100 Z1851 100),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z674 70),Z3603,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,(R u100 Z2042 100),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2850,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3948,Z884,Z884⟩,Z1549,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 Z3196 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4032,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u42 Z1698 42),Z2415⟩,⟨⟨Z563,Z3372,Z563,Z563⟩,⟨Z1200,Z4149,Z1200,Z1200⟩,(R u6 Z1914 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3661,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1449 u157 157),(R u57 Z2083 57),(R u53 Z2706 53)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2887,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u27 Z916 27),Z3972,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1586 u91 91),Z2337⟩,⟨⟨(R u42 Z425 42),Z3245,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1095 70),Z4055,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1771 u36 36),Z2435⟩,⟨⟨Z599,Z3422,Z599,Z599⟩,(R u57 Z1235 57),(R u70 Z1950 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z752,Z3818,Z752,Z752⟩,Z1484,Z2181,(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2908,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z972 u28 28) u148 148),Z3990,(R (R Z972 u28 28) u148 148),(R (R Z972 u28 28) u148 148)⟩,Z1620,Z2371⟩,⟨⟨Z478,Z3297,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4089,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1831 100),Z2467⟩,⟨⟨(R u6 Z638 6),Z3498,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1316 u89 89),(R u71 Z1993 71),Z2651⟩,⟨⟨Z791,Z3907,Z791,Z791⟩,Z1506,Z2223,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u53 Z2819 53),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3935,Z854,Z854⟩,(R u27 Z1535 27),(R u100 Z2269 100)⟩,⟨⟨(R u71 Z311 71),(R u122 Z3093 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,(R u1 Z1650 1),Z2398⟩,⟨⟨(R (R Z550 u28 28) u140 140),Z3317,(R (R Z550 u28 28) u140 140),(R (R Z550 u28 28) u140 140)⟩,⟨Z1178,Z4134,Z1178,Z1178⟩,(R u53 Z1869 53),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z686,Z3610,Z686,Z686⟩,(R Z1422 u91 91),(R u100 Z2049 100),Z2686⟩⟩,⟨⟨⟨Z88,(R Z2856 u117 117),Z88,Z88⟩,⟨Z895,Z3954,Z895,Z895⟩,Z1558,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z376 1),(R u122 Z3201 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z4039,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1716 u36 36),Z2420⟩,⟨⟨Z574,Z3378,Z574,Z574⟩,⟨Z1210,Z4154,Z1210,Z1210⟩,(R u6 Z1921 6),(R u122 Z2582 122)⟩,⟨⟨(R u71 Z726 71),Z3670,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1454 u61 61) u157 157),(R u42 Z2126 42),(R u53 Z2719 53)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2892,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3976,Z931,Z931⟩,Z1595,(R u42 Z2342 42)⟩,⟨⟨(R u42 Z434 42),(R (R Z3258 u123 123) u125 125),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1102 70),Z4060,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1777 100),Z2440⟩,⟨⟨(R Z606 u5 5),Z3441,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1277,(R u7 Z1962 7),Z2626⟩,⟨⟨Z761,Z3868,Z761,Z761⟩,Z1488,(R (R Z2191 u59 59) u171 171),(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2926 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z977 u28 28) u148 148),Z3998,(R (R Z977 u28 28) u148 148),(R (R Z977 u28 28) u148 148)⟩,Z1624,(R Z2380 u106 106)⟩,⟨⟨(R u27 Z486 27),Z3301,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1835 100),Z2473⟩,⟨⟨(R u6 Z647 6),Z3517,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1339 27),(R u71 Z2000 71),Z2658⟩,⟨⟨(R u1 Z800 1),Z3913,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1510,Z2229,(R Z2801 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3940,Z863,Z863⟩,(R u27 Z1539 27),Z2280⟩,⟨⟨Z315,Z3178,Z315,Z315⟩,⟨(R u53 Z1019 53),Z4023,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u1 Z1658 1),Z2406⟩,⟨⟨Z554,Z3321,Z554,Z554⟩,⟨Z1187,Z4139,Z1187,Z1187⟩,Z1889,Z2547⟩,⟨⟨(R u7 Z695 7),Z3633,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1426 u91 91),(R u57 (R u42 Z2067 42) 57),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z900 27),Z3962,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1569,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),(R Z3208 u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z4044,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1731 100),Z2425⟩,⟨⟨Z578,Z3385,Z578,Z578⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4162,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1935 70),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z732 71),Z3696,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u42 Z2138 42) u58 58) u170 170),(R (R (R u53 Z2724 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2897,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u91 91),Z3980,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),(R u42 Z2348 42)⟩,⟨⟨Z448,(R Z3262 u123 123),Z448,Z448⟩,⟨(R u7 Z1113 7),Z4080,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1784,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z619,Z3469,Z619,Z619⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u7 Z1971 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z775,Z3898,Z775,Z775⟩,Z1493,(R (R Z2196 u59 59) u171 171),Z2767⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u122 (R u121 Z2973 121) 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,Z4002,Z981,Z981⟩,Z1629,Z2384⟩,⟨⟨Z496,Z3305,Z496,Z496⟩,⟨(R u71 Z1150 71),Z4100,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1841 100),Z2483⟩,⟨⟨(R u6 Z653 6),Z3545,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),Z2005,(R Z2670 u36 36)⟩,⟨⟨(R u1 Z808 1),Z3921,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1514,(R u42 Z2236 42),Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3926,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,Z2256⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u122 (R u121 Z2981 121) 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z994,Z4009,Z994,Z994⟩,Z1637,Z2389⟩,⟨⟨(R Z521 u91 91),Z3310,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1158,Z4126,Z1158,Z1158⟩,(R u100 Z1848 100),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z668 70),Z3598,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R Z2033 u36 36),Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2840,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3945,Z876,Z876⟩,(R u27 Z1545 27),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4029,Z1041,Z1041⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨Z560,Z3351,Z560,Z560⟩,⟨Z1194,Z4145,Z1194,Z1194⟩,Z1905,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3645,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1434,(R u57 Z2078 57),(R u53 Z2701 53)⟩⟩,⟨⟨⟨Z141,(R (R Z2884 u64 64) u184 184),Z141,Z141⟩,⟨(R u27 Z909 27),Z3967,(R u27 Z909 27),(R u27 Z909 27)⟩,(R Z1582 u91 91),(R u42 Z2334 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z4050,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2432⟩,⟨⟨Z590,Z3413,Z590,Z590⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4167,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1946 70),Z2607⟩,⟨⟨Z746,Z3756,Z746,Z746⟩,Z1481,Z2170,(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2905,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z3987,Z957,Z957⟩,Z1617,Z2363⟩,⟨⟨(R Z473 u106 106),Z3294,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1124 7),Z4086,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1828 100),Z2463⟩,⟨⟨(R Z630 u69 69),Z3489,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u122 Z1313 122),(R u7 Z1978 7),Z2647⟩,⟨⟨Z786,Z3904,Z786,Z786⟩,Z1500,(R (R Z2220 u105 105) u123 123),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2815,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3932,Z849,Z849⟩,Z1532,(R u100 Z2266 100)⟩,⟨⟨(R u71 Z308 71),(R u122 Z3090 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z4013,Z1001,Z1001⟩,(R u1 Z1644 1),Z2394⟩,⟨⟨Z528,Z3314,Z528,Z528⟩,⟨Z1172,Z4131,Z1172,Z1172⟩,Z1852,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u70 Z676 70),Z3606,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,(R u100 Z2043 100),Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2853 u117 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3951,Z886,Z886⟩,Z1550,Z2306⟩,⟨⟨Z368,(R u122 Z3197 122),Z368,Z368⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,Z1699,Z2416⟩,⟨⟨Z564,Z3373,Z564,Z564⟩,⟨Z1202,Z4150,Z1202,Z1202⟩,(R u6 Z1915 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3663,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1450 u61 61) u157 157),(R u42 Z2119 42),(R u53 Z2707 53)⟩⟩,⟨⟨⟨Z188,Z2888,Z188,Z188⟩,⟨Z921,Z3973,Z921,Z921⟩,Z1587,Z2339⟩,⟨⟨(R u42 Z428 42),Z3246,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1097 70),Z4056,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1773 100),Z2436⟩,⟨⟨(R Z601 u5 5),Z3424,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1269,(R u70 Z1951 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z755,Z3823,Z755,Z755⟩,Z1485,Z2183,(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2909,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z973 u28 28) u148 148),Z3995,(R (R Z973 u28 28) u148 148),(R (R Z973 u28 28) u148 148)⟩,Z1621,(R Z2376 u106 106)⟩,⟨⟨(R u27 Z480 27),Z3298,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1130 7),Z4092,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1832 100),Z2468⟩,⟨⟨(R u6 Z641 6),Z3500,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1333 27),(R u71 Z1994 71),Z2652⟩,⟨⟨Z792,Z3908,Z792,Z792⟩,Z1507,(R u42 Z2224 42),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u53 Z2820 53),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3936,Z856,Z856⟩,Z1536,(R Z2272 u106 106)⟩,⟨⟨(R u71 Z312 71),Z3097,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u53 Z1011 53),Z4018,(R u53 Z1011 53),(R u53 Z1011 53)⟩,(R u1 Z1653 1),Z2399⟩,⟨⟨(R (R Z551 u28 28) u140 140),Z3318,(R (R Z551 u28 28) u140 140),(R (R Z551 u28 28) u140 140)⟩,⟨Z1181,Z4136,Z1181,Z1181⟩,(R Z1874 u5 5),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u7 Z688 7),Z3611,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1423 u91 91),Z2051,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2858 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3959,Z896,Z896⟩,Z1562,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),(R u122 Z3202 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z4040,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1720 100),Z2421⟩,⟨⟨Z575,Z3380,Z575,Z575⟩,⟨Z1212,Z4155,Z1212,Z1212⟩,(R u6 Z1923 6),Z2583⟩,⟨⟨(R u71 Z727 71),Z3689,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R u42 Z2128 42),(R (R (R u53 Z2721 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2893,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3977,Z937,Z937⟩,Z1601,Z2343⟩,⟨⟨(R u42 Z437 42),(R (R Z3259 u123 123) u125 125),(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u70 Z1103 70),Z4061,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1778 100),Z2444⟩,⟨⟨Z610,Z3443,Z610,Z610⟩,Z1286,(R u7 Z1965 7),Z2627⟩,⟨⟨Z763,Z3895,Z763,Z763⟩,Z1490,(R (R Z2193 u59 59) u171 171),Z2764⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2927 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z3999,Z978,Z978⟩,Z1625,(R Z2381 u106 106)⟩,⟨⟨Z487,Z3302,Z487,Z487⟩,⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1837 100),Z2474⟩,⟨⟨(R u6 Z648 6),Z3519,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),(R u71 Z2002 71),Z2660⟩,⟨⟨(R u1 Z802 1),Z3914,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1511,Z2230,(R Z2802 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2831,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3941,Z866,Z866⟩,(R u27 Z1540 27),Z2281⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u53 Z1022 53),Z4024,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u1 Z1659 1),Z2408⟩,⟨⟨Z555,Z3323,Z555,Z555⟩,⟨Z1189,Z4140,Z1189,Z1189⟩,(R (R Z1901 u69 69) u117 117),Z2548⟩,⟨⟨(R u7 Z697 7),Z3635,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R u57 (R u42 Z2070 42) 57),Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2880 u64 64) u184 184),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3963,Z902,Z902⟩,Z1570,Z2329⟩,⟨⟨(R Z391 u137 137),Z3211,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1074 6),Z4045,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1744 u106 106),Z2427⟩,⟨⟨Z579,Z3386,Z579,Z579⟩,⟨(R u57 Z1223 57),Z4163,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),Z2594⟩,⟨⟨Z735,Z3743,Z735,Z735⟩,(R (R Z1477 u89 89) u125 125),(R (R (R u42 Z2140 42) u58 58) u170 170),(R (R (R u53 Z2725 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2901,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z950 u91 91),Z3981,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2353⟩,⟨⟨Z450,(R (R Z3263 u123 123) u125 125),Z450,Z450⟩,⟨(R u7 Z1116 7),Z4081,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z622,Z3470,Z622,Z622⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1973 7),(R Z2643 u113 113)⟩,⟨⟨Z777,Z3900,Z777,Z777⟩,Z1494,Z2201,Z2768⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u122 (R u121 Z2974 121) 122),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z982,Z4003,Z982,Z982⟩,Z1633,Z2385⟩,⟨⟨Z501,Z3306,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4101,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1842 100),Z2484⟩,⟨⟨(R Z656 u142 142),Z3546,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2011,Z2674⟩,⟨⟨(R u1 Z811 1),Z3922,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1516,(R u42 Z2239 42),(R u53 Z2807 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2812,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3927,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,(R u100 Z2257 100)⟩,⟨⟨(R u71 Z301 71),(R u122 (R Z2998 u106 106) 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z4010,Z998,Z998⟩,Z1638,Z2390⟩,⟨⟨(R Z525 u91 91),Z3311,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1163,Z4128,Z1163,Z1163⟩,(R u100 Z1849 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u70 Z670 70),Z3599,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R Z2034 u36 36),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2841,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3946,Z880,Z880⟩,(R u27 Z1546 27),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4030,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R (R Z1687 u105 105) u113 113),Z2413⟩,⟨⟨Z561,Z3352,Z561,Z561⟩,⟨Z1196,Z4146,Z1196,Z1196⟩,(R u6 Z1909 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3649,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1439,(R u57 Z2080 57),(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z2885 u64 64) u184 184),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z911,Z3968,Z911,Z911⟩,(R Z1583 u91 91),(R u42 Z2335 42)⟩,⟨⟨Z421,(R (R (R Z3236 u59 59) u64 64) u191 191),Z421,Z421⟩,⟨(R u70 Z1091 70),Z4053,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1768 u36 36),Z2433⟩,⟨⟨Z593,Z3415,Z593,Z593⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1947 70),Z2610⟩,⟨⟨Z749,Z3757,Z749,Z749⟩,Z1482,Z2174,(R u53 Z2756 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2906,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z958,Z3988,Z958,Z958⟩,Z1618,Z2365⟩,⟨⟨Z474,Z3295,Z474,Z474⟩,⟨(R u7 Z1126 7),Z4087,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1829 100),Z2464⟩,⟨⟨Z633,Z3491,Z633,Z633⟩,(R u122 Z1314 122),(R u71 Z1988 71),Z2648⟩,⟨⟨Z787,Z3905,Z787,Z787⟩,Z1502,(R Z2221 u123 123),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u53 Z2817 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3933,Z850,Z850⟩,Z1533,(R u100 Z2267 100)⟩,⟨⟨(R u71 Z309 71),(R u122 Z3091 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z4014,Z1002,Z1002⟩,(R u1 Z1647 1),Z2395⟩,⟨⟨Z532,Z3315,Z532,Z532⟩,⟨Z1174,Z4132,Z1174,Z1174⟩,(R u53 Z1860 53),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z677 70),Z3608,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1420,Z2045,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2854 u117 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3952,Z889,Z889⟩,(R u27 Z1552 27),Z2317⟩,⟨⟨(R u1 Z370 1),Z3198,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z4035,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u42 Z1701 42),Z2418⟩,⟨⟨Z566,Z3375,Z566,Z566⟩,⟨Z1204,Z4151,Z1204,Z1204⟩,(R u6 Z1918 6),(R u122 Z2578 122)⟩,⟨⟨(R u71 Z721 71),Z3665,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1451 u61 61) u157 157),(R u42 Z2122 42),(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2889,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3974,Z925,Z925⟩,Z1589,(R u42 Z2340 42)⟩,⟨⟨(R u42 Z431 42),Z3247,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1099 70),Z4057,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1774 100),Z2437⟩,⟨⟨(R Z602 u5 5),Z3425,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1274,Z1952,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z758,Z3854,Z758,Z758⟩,Z1486,Z2185,(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2910,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z975 u28 28) u148 148),Z3996,(R (R Z975 u28 28) u148 148),(R (R Z975 u28 28) u148 148)⟩,Z1622,(R Z2377 u106 106)⟩,⟨⟨Z481,Z3299,Z481,Z481⟩,⟨(R Z1132 u151 151),Z4093,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u100 Z1833 100),Z2469⟩,⟨⟨(R u6 Z642 6),Z3501,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1334 27),(R u71 Z1997 71),Z2654⟩,⟨⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,(R u42 Z2226 42),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u53 Z2821 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3937,Z858,Z858⟩,Z1537,Z2276⟩,⟨⟨(R u71 Z313 71),(R Z3103 u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u53 Z1013 53),Z4019,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1655 1),Z2401⟩,⟨⟨(R (R Z552 u28 28) u140 140),Z3319,(R (R Z552 u28 28) u140 140),(R (R Z552 u28 28) u140 140)⟩,⟨Z1184,Z4137,Z1184,Z1184⟩,Z1880,Z2541⟩,⟨⟨(R u7 Z691 7),Z3613,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1424 u91 91),(R u100 Z2054 100),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3960,Z897,Z897⟩,Z1563,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z382 1),(R u122 Z3203 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1722 100),Z2422⟩,⟨⟨Z576,Z3382,Z576,Z576⟩,⟨Z1213,Z4156,Z1213,Z1213⟩,(R u6 Z1924 6),Z2586⟩,⟨⟨(R u71 Z729 71),Z3690,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R u42 Z2132 42),(R (R (R u53 Z2722 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2895,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z945 u91 91),Z3978,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1608 u28 28) u160 160),Z2345⟩,⟨⟨(R u42 Z440 42),(R (R Z3260 u123 123) u125 125),(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1105,Z4062,Z1105,Z1105⟩,(R u100 Z1780 100),Z2450⟩,⟨⟨Z616,Z3445,Z616,Z616⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u7 Z1967 7),Z2639⟩,⟨⟨Z771,Z3896,Z771,Z771⟩,Z1491,(R (R Z2194 u59 59) u171 171),Z2765⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2928 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z4000,Z979,Z979⟩,Z1627,Z2382⟩,⟨⟨(R u27 Z490 27),Z3303,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1146 71),Z4098,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1838 100),Z2476⟩,⟨⟨(R u6 Z650 6),Z3521,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),(R u71 Z2003 71),Z2662⟩,⟨⟨(R u1 Z804 1),Z3919,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,Z2233,(R Z2803 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2837,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3942,Z868,Z868⟩,(R u27 Z1541 27),Z2283⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1025 u5 5),Z4025,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1661 u161 161),Z2409⟩,⟨⟨Z557,Z3325,Z557,Z557⟩,⟨Z1190,Z4141,Z1190,Z1190⟩,(R (R Z1902 u69 69) u117 117),Z2551⟩,⟨⟨(R u7 Z700 7),Z3641,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1430,(R u57 (R u42 Z2072 42) 57),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z903 27),Z3964,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1575,(R u42 Z2330 42)⟩,⟨⟨(R u65 Z396 65),Z3231,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4046,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2429⟩,⟨⟨Z580,Z3388,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4164,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1940 70),Z2598⟩,⟨⟨Z739,Z3749,Z739,Z739⟩,(R Z1478 u125 125),(R (R (R u42 Z2141 42) u58 58) u170 170),(R (R (R u53 Z2726 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2902,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3982,Z951,Z951⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2357⟩,⟨⟨Z459,Z3291,Z459,Z459⟩,⟨(R u7 Z1118 7),Z4082,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1789,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z625,Z3471,Z625,Z625⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u7 Z1974 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z778,Z3901,Z778,Z778⟩,Z1496,Z2214,Z2770⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u122 (R u121 Z2976 121) 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z983,Z4004,Z983,Z983⟩,Z1634,Z2386⟩,⟨⟨Z504,Z3307,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4123,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1845 100),Z2485⟩,⟨⟨(R u70 Z661 70),Z3547,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,Z2014,Z2675⟩,⟨⟨(R Z814 u145 145),Z3923,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1517,Z2242,(R u53 Z2808 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476674 ok2476674)
