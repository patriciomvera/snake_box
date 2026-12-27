import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 210015244632158) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 14630469637) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 68725987057755)) (node (node (lf 918828892453732484) (lf 3211553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 14630469649) (lf 128105521160357) (lf 128105521160357)) (lf 8412670172895966150788) (lf 53332690051153)) (node (node (lf 6641530511650192507012) (lf 3211591) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 138550948364346) (lf 11879702699) (lf 11879702699)) (lf 5167996997) (lf 13208364209916567371814)) (node (node (lf 6241361947) (lf 3441003) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 6107586627) (lf 16980484301))) (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 139271) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 105181121517887267174711324)) (node (node (lf 1695919) (lf 3244331) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 92369177608216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 109964519030918) (lf 141302345490593)) (node (node (lf 18143619768329) (lf 3227987) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702697) (lf 14227914836) (lf 11879702697) (lf 11879702697)) (lf 15906480325) (lf 15638241481)) (node (node (lf 14832345237) (lf 3473779) (lf 14832345237) (lf 14832345237)) (lf 33539064487963) (lf 121510330671253) (lf 16040943791))) (node (node (node (lf 581639) (lf 3326221) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 704519) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6644392003) (lf 139103053717709)) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 109962437656616) (lf 3288703019) (lf 3288703019)) (lf 128106595131529) (lf 6913024035)) (node (node (lf 7969714099905612644488) (lf 3490139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538930286629) (lf 128657491050586) (lf 33538930286629) (lf 33538930286629)) (lf 14966989007) (lf 13355929156955920744490)) (node (node (lf 10805829783) (lf 3441021) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 119311307448473) (lf 1153052362330144944))) (node (node (node (lf 630801) (lf 3277079) (lf 630801) (lf 630801)) (node (lf 31338833174565) (lf 1032199) (lf 31338833174565) (lf 31338833174565)) (lf 97926090784102505085681668) (lf 52232909938767)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 123157382692916) (lf 15906250925) (lf 15906250925)) (lf 113813212455107) (lf 13134568224772871192612)) (node (node (lf 120407194837147) (lf 3260771) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 983142) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709085573321) (lf 68726792429613)) (node (node (lf 6509830173) (lf 1089553) (lf 6509830173) (lf 6509830173)) (lf 8389107741) (lf 12765570287955625000986) (lf 68726792364093)))) (node (node (node (node (lf 548871) (lf 1720444884026638398) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (lf 8523341871) (lf 51133398294557)) (node (node (lf 385055) (lf 3391779) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 15301640209) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47833655337027) (lf 1585320401457348640)) (node (node (lf 47830433718291) (lf 3408201) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 1908841)) (node (node (lf 4093878293) (lf 3244397) (lf 4093878293) (lf 4093878293)) (lf 8120639513) (lf 51132995625029) (lf 9298226494919463764140))) (node (node (node (lf 73733) (lf 3482023) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 10200743943) (lf 95119098552483) (lf 95119098552483)) (lf 1441185969646010400) (lf 139103322218715)) (node (node (lf 270353) (lf 3522861) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 116558433779736) (lf 102815948431523) (lf 102815948431523)) (lf 44535120453701) (lf 9445746397716005191888)) (node (node (lf 10330428900450345598996) (lf 3424597) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187619) (lf 14228111444) (lf 3557187619) (lf 3557187619)) (lf 5436465227) (lf 128108407095464)) (node (node (lf 2214846491) (lf 3375481) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 118761551593620) (lf 16040927441))) (node (node (node (lf 1630343) (lf 3260687) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 15033171975) (lf 56627600613411) (lf 56627600613411)) (lf 13624729795) (lf 9298154428528259072156)) (node (node (lf 5570256915) (lf 3522869) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 123156577386536) (lf 4094042157) (lf 4094042157)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 3244381) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782356) (lf 125359358771296) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714443) (lf 130857723322570)) (node (node (lf 12819095707) (lf 3359103) (lf 12819095707) (lf 12819095707)) (lf 4094124077) (lf 119311240331416) (lf 1153051262549885104))) (node (node (node (lf 630813) (lf 3490073) (lf 630813) (lf 630813)) (node (lf 57728185999399) (lf 11274616849) (lf 57728185999399) (lf 57728185999399)) (lf 117111478853827) (lf 69825364451359)) (node (node (lf 83418980732527781374738436) (lf 3522881) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 12080578612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206375243971) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 3424613) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 138554169589866) (lf 1515687) (lf 1515687)) (lf 14027432137) (lf 15906726117)) (node (node (lf 123705863954585) (lf 11274616837) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665325) (lf 122610379350219) (lf 1711436585126035516)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 15704342533) (lf 1351717) (lf 1351717)) (lf 11732696719070832476190) (lf 68725987057749)) (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 15704342545) (lf 1400875) (lf 1400875)) (lf 56630687899719) (lf 123710025212121)) (node (node (lf 10256777031044682629126) (lf 3195211) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 66527500755017)) (node (node (lf 10805813403) (lf 3211631) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 1531274456545771588) (lf 61030076833839))) (node (node (node (lf 1122437) (lf 3178761) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 12080021511) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 121510733455517)) (node (node (lf 1319057) (lf 3260721) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 125354526933016) (lf 129204361715875) (lf 129204361715875)) (lf 12101532530700077023300) (lf 9445746397715736690848)) (node (node (lf 119307280507029) (lf 3359063) (lf 119307280507029) (lf 119307280507029)) (node (lf 11289668610479358230546) (lf 835670) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 5302214727) (lf 59930565173323)) (node (node (lf 2080595991) (lf 3473785) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 52232641372183) (lf 15906709713))) (node (node (node (lf 79791760533807327459983364) (lf 3195157) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 835591) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55530236715075) (lf 53332690034767)) (node (node (lf 84672462880915) (lf 3440955) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 11275272232) (lf 7315365933) (lf 7315365933)) (lf 50032947060803) (lf 55531981545509)) (node (node (lf 50031738740763) (lf 3277151) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (lf 8781650092566125297862) (lf 130857655943338)) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 52233044189211) (lf 203416228479026))) (node (node (node (lf 1417361) (lf 3244315) (lf 1417361) (lf 1417361)) (node (lf 89464347826474012186542088) (lf 12482723857) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377182403) (lf 105785658228184424664121374)) (node (node (lf 117108257235091) (lf 3424579) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (lf 129207314800843) (lf 127558718357668)) (node (node (lf 837756402579759250) (lf 3359079) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564823) (lf 16912466044) (lf 1564823) (lf 1564823)) (lf 5839167571) (lf 139104127639781)) (node (node (lf 1008894837821472912) (lf 12482723845) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 139100906021021) (lf 122060556427466) (lf 141304224522429)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 16912449541) (lf 55528894275619) (lf 55528894275619)) (lf 4228358201) (lf 68725718556749)) (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (node (lf 58827026554915) (lf 16912449553) (lf 58827026554915) (lf 58827026554915)) (lf 56630687948871) (lf 141302345490649)) (node (node (lf 10671546515) (lf 3342667) (lf 10671546515) (lf 10671546515)) (node (lf 3288719401) (lf 14227783764) (lf 3288719401) (lf 3288719401)) (lf 15906480331) (lf 66527500738601)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 1531274456545656852) (lf 69826438291503))) (node (node (node (lf 1105927) (lf 3195149) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 13422362631) (lf 125906229469349) (lf 125906229469349)) (lf 6644342851) (lf 139103322218709)) (node (node (lf 1543675923) (lf 3227955) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 138548666662936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595147973) (lf 6778806339)) (node (node (lf 88520954912905) (lf 3490135) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638579221) (lf 1032278) (lf 31339638579221) (lf 31339638579221)) (lf 7449731143) (lf 61030076801067)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 1540282755446259734) (lf 17248886961))) (node (node (node (lf 7379382255801213173892) (lf 3326229) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 983047) (lf 11745419427) (lf 11745419427)) (lf 46734412161093) (lf 69825498701911)) (node (node (lf 29139004465171) (lf 3277117) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992683) (lf 109963242962996) (lf 12684992683) (lf 12684992683)) (lf 58829979607107) (lf 59930162274341)) (node (node (lf 10404369013426366930962) (lf 3408225) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103366442524836) (lf 15301804132) (lf 103366442524836) (lf 103366442524836)) (lf 53331750395977) (lf 59930565189677)) (node (node (lf 53328528793625) (lf 1105925) (lf 53328528793625) (lf 53328528793625)) (lf 4094074925) (lf 52232909905995) (lf 206716307046456))) (node (node (node (lf 1679493) (lf 3522845) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 14227767313) (lf 128104447402149) (lf 128104447402149)) (lf 125908377247941) (lf 123160269373598)) (node (node (lf 99516339658901) (lf 3195205) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 125356808634426) (lf 7449468971) (lf 7449468971)) (lf 1053962173263995074) (lf 61029808365639)) (node (node (lf 1286173) (lf 3506535) (lf 1286173) (lf 1286173)) (lf 3825639465) (lf 50033618214979) (lf 139104127639725)) (node (node (lf 2885984291) (lf 14227767301) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913260) (lf 122060489179290) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286725) (lf 210015244632126) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 14630821978) (lf 3422904355) (lf 3422904355)) (lf 4228341807) (lf 53332555816989)) (node (node (lf 253969) (lf 3277089) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 14630920282) (lf 128105521225897) (lf 128105521225897)) (lf 8412670172896167501956) (lf 53332690051105)) (node (node (lf 7822122132367603810436) (lf 3227975) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 12483280954) (lf 11879702695) (lf 11879702695)) (lf 6241755211) (lf 13208337187768711561254)) (node (node (lf 2214830101) (lf 3457387) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 6107586579) (lf 16980484269))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1187847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094107681) (lf 105181121531399715324264476)) (node (node (lf 927837191354318982) (lf 3260715) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 98966247473176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 113263121064070) (lf 141302345474265)) (node (node (lf 31338296188951) (lf 3277139) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879686313) (lf 128657088397396) (lf 11879686313) (lf 11879686313)) (lf 15906611405) (lf 15638241449)) (node (node (lf 14832607389) (lf 3506547) (lf 14832607389) (lf 14832607389)) (lf 33539064422427) (lf 120960776315076) (lf 131407344681134))) (node (node (node (lf 1122439) (lf 3162383) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1106006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 3422740499) (lf 3424565) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 116559507521576) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 7969822190145161576596) (lf 3539291) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638464533) (lf 14630715482) (lf 31339638464533) (lf 31339638464533)) (lf 16040730831) (lf 13355938164155175485482)) (node (node (lf 12819112095) (lf 3473789) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 123709622395033) (lf 1071986469257216176))) (node (node (node (lf 368645) (lf 3375385) (lf 368645) (lf 368645)) (node (lf 22542605918217) (lf 1106046) (lf 22542605918217) (lf 22542605918217)) (lf 97926681079912863791333380) (lf 69825364451415)) (node (node (lf 46732801155093) (lf 3375425) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 125356405981236) (lf 12684992677) (lf 12684992677)) (lf 120410416455883) (lf 13134568226422339960868)) (node (node (lf 102814874558611) (lf 3309923) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308711) (lf 16912449638) (lf 12819308711) (lf 12819308711)) (lf 14027448521) (lf 13429720636300764741676)) (node (node (lf 6509830169) (lf 1187973) (lf 6509830169) (lf 6509830169)) (lf 68723570810925) (lf 12765570287955624935450) (lf 208915598770268)))) (node (node (node (node (lf 286739) (lf 17249050849) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (lf 8523341855) (lf 68725718605901)) (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 15302008932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 12986944728738600452128)) (node (node (lf 47830836387863) (lf 3457353) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 66527500755045)) (node (node (lf 6241361941) (lf 3309933) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 51132995624981) (lf 1957999))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 10201653272) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969645944864) (lf 123709890977949)) (node (node (lf 401425) (lf 3178801) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 10201251864) (lf 129204227498147) (lf 129204227498147)) (lf 57729259987013) (lf 8302034753247350751392)) (node (node (lf 10330428896601853558792) (lf 3473749) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187603) (lf 14630469718) (lf 3557187603) (lf 3557187603)) (lf 5436465223) (lf 1925227)) (node (node (lf 2214846487) (lf 3408249) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 120960574849172) (lf 16040927409))) (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 15033491552) (lf 56628003282983) (lf 56628003282983)) (lf 111063963566275) (lf 9298167940976408625308)) (node (node (lf 10134659219) (lf 3178809) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 125355600674856) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443769480) (lf 57731139264549)) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 15033221216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966972615) (lf 130857723322538)) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (lf 4094124061) (lf 123159866572952) (lf 811091))) (node (node (node (lf 630829) (lf 3522841) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 11275477032) (lf 26940786647049) (lf 26940786647049)) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 83418980840616371454885892) (lf 3547567) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 120407194820755) (lf 3457381) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515671) (lf 15704506474) (lf 1515671) (lf 1515671)) (lf 15101206733) (lf 16980484331)) (node (node (lf 123705863938201) (lf 11275378728) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 122610379350171) (lf 1711436585126035516)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 15704563818) (lf 29139809902627) (lf 29139809902627)) (lf 12819325103) (lf 53332555767837)) (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (node (lf 25841543503907) (lf 15704662122) (lf 25841543503907) (lf 25841543503907)) (lf 47834057990211) (lf 123710025212113)) (node (node (lf 87421443301523) (lf 3244363) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 13422755912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 66527500754985)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 12416524441) (lf 1531274456545771540) (lf 69826438324303))) (node (node (node (lf 1220741) (lf 3211529) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 12080701492) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 139103053766861)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 10201382936) (lf 129205167055019) (lf 129205167055019)) (lf 12101532526851584983048) (lf 9445746396616225063072)) (node (node (lf 88520954929289) (lf 3408215) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 15704342614) (lf 1482805) (lf 1482805)) (lf 6375989323) (lf 59930565173291)) (node (node (lf 4228112411) (lf 3506553) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 1540282755446358086) (lf 17248919761))) (node (node (node (lf 79791760605864921497911300) (lf 3227925) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 1106022) (lf 96218610196643) (lf 96218610196643)) (lf 46734412128323) (lf 69825498701915)) (node (node (lf 1220629) (lf 3506491) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 138549740404776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829979623499) (lf 59930430971973)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447573) (lf 15033417824) (lf 103916265447573) (lf 103916265447573)) (lf 1712209) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 3506559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 51133398278219) (lf 25233924200))) (node (node (node (lf 1679505) (lf 3277083) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582280) (lf 12483436602) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747322053) (lf 123710025195727)) (node (node (lf 99516339626131) (lf 3457347) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 12482953274) (lf 7449485359) (lf 7449485359)) (lf 129207314768067) (lf 129757741613220)) (node (node (lf 981871590655615122) (lf 3408231) (lf 981871590655615122) (lf 981871590655615122)) (lf 1368215) (lf 6107603027) (lf 130307900350669)) (node (node (lf 1008894837687255184) (lf 12483338298) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139100905971885) (lf 122060556427418) (lf 140754468831452)))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 16912523388) (lf 29140078370853) (lf 29140078370853)) (lf 4228358193) (lf 68725718556701)) (node (node (lf 1695879) (lf 3457321) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 16912621692) (lf 58827831894059) (lf 58827831894059)) (lf 98530627489893313900199942) (lf 123710025179297)) (node (node (lf 711652314142883974) (lf 3178833) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3288703017) (lf 119860995244116) (lf 3288703017) (lf 3288703017)) (lf 14027432133) (lf 57731139051561)) (node (node (lf 12684894365) (lf 3359091) (lf 12684894365) (lf 12684894365)) (lf 34638710399027) (lf 121510599237829) (lf 13503516619794991923246))) (node (node (node (lf 73735) (lf 3244301) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 13422878792) (lf 125906229502117) (lf 125906229502117)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 1812111379) (lf 3277107) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 10201579544) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119311039013061) (lf 6778806307)) (node (node (lf 119307280490633) (lf 3359067) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834789) (lf 123159932829786) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 13355938164705535475786)) (node (node (lf 6375858207) (lf 3375485) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 12617996332616565440534) (lf 15638077617))) (node (node (node (lf 7379454313395251101828) (lf 3162391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 783718705347707014) (lf 1106040) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530505183301) (lf 53332690001951)) (node (node (lf 46731190509587) (lf 3309885) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218155) (lf 116560312827956) (lf 15906218155) (lf 15906218155)) (lf 12175256455500821782594) (lf 13134568226422340206660)) (node (node (lf 10404369013426501148690) (lf 3440993) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103366442524820) (lf 138553766936676) (lf 103366442524820) (lf 103366442524820)) (lf 12396576851988690042896) (lf 68726792478797)) (node (node (lf 6509830175) (lf 1089543) (lf 6509830175) (lf 6509830175)) (lf 4094074909) (lf 52232909905947) (lf 206716307046456))) (node (node (node (lf 1417373) (lf 3490079) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 14228267092) (lf 128104984289447) (lf 128104984289447)) (lf 7822338331541218279556) (lf 123160269275294)) (node (node (lf 117108525703317) (lf 3227973) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 12483084346) (lf 4228243495) (lf 4228243495)) (lf 1053962173398212802) (lf 56631493189671)) (node (node (lf 2214830107) (lf 3228009) (lf 2214830107) (lf 2214830107)) (lf 3825639449) (lf 6107619411) (lf 16980484325)) (node (node (lf 3422855203) (lf 14228168788) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913244) (lf 1810525) (lf 139104060407996))))) (node (node (node (node (node (lf 155655) (lf 210015244501054) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 15033171973) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 51133398294605)) (node (node (lf 385041) (lf 3326241) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 15033171985) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630279) (lf 53332555735073)) (node (node (lf 7822230220957683957892) (lf 3342663) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 116561655005256) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 13208364209916567142438)) (node (node (lf 4093911069) (lf 3178861) (lf 4093911069) (lf 4093911069)) (lf 3825541145) (lf 102157552558725185994768402) (lf 139104127590605))) (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 1105937) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094042145) (lf 123709890978005)) (node (node (lf 1187857) (lf 3309867) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 102264782405656) (lf 102816082665643) (lf 102816082665643)) (lf 113263053914246) (lf 141302345474209)) (node (node (lf 31337759301641) (lf 3375445) (lf 31337759301641) (lf 31337759301641)) (node (lf 797232803100295312) (lf 14228062292) (lf 797232803100295312) (lf 797232803100295312)) (lf 8707854109071898132676) (lf 128108474212521)) (node (node (lf 8117414157133615939732) (lf 3539315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115739) (lf 990910679573102740) (lf 17248936173))) (node (node (node (lf 1237127) (lf 3211535) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 14630469639) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13356277955) (lf 8265136760400524181660)) (node (node (lf 5570224147) (lf 3473717) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 11274993704) (lf 7315234859) (lf 7315234859)) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 7969822186296669536392) (lf 3178845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (lf 13893198023) (lf 130307900137643)) (node (node (lf 14966595743) (lf 3506557) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 123159866671304) (lf 1153052362329948336))) (node (node (node (lf 630789) (lf 3424537) (lf 630789) (lf 630789)) (node (lf 26940786663433) (lf 10200743953) (lf 26940786663433) (lf 26940786663433)) (lf 97926681115943859833552900) (lf 52232909938719)) (node (node (lf 46732801187861) (lf 3408193) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 12080431156) (lf 15906218149) (lf 15906218149)) (lf 129206509478091) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3375461) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819308695) (lf 1032294) (lf 12819308695) (lf 12819308695)) (lf 15101206735) (lf 13429788191944845393964)) (node (node (lf 87046200935750735069642768) (lf 10200743941) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 12765561280206010400794) (lf 208915598770236)))) (node (node (node (node (lf 548883) (lf 17249042656) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 835589) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 68725718605853)) (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 835601) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834058006599) (lf 1585320401457250336)) (node (node (lf 47830836371475) (lf 3490121) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 57731273498697)) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (lf 11511308765289616048152) (lf 46734814781461) (lf 69826438324327))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 11274616839) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969377509408) (lf 121510733455565)) (node (node (lf 663569) (lf 3211569) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 119856968712216) (lf 129205167038635) (lf 129205167038635)) (lf 57729796874311) (lf 9445746397716005191840)) (node (node (lf 10330428900450345598984) (lf 3490133) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 15033172054) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 61030211084363)) (node (node (lf 4228128799) (lf 3424633) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 990910679573102740) (lf 17248936145))) (node (node (node (lf 40134926082057) (lf 3326223) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 15301640199) (lf 56628003266595) (lf 56628003266595)) (lf 1613893) (lf 1826911)) (node (node (lf 10403094675) (lf 3359035) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 11275124776) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443753096) (lf 59930162520133)) (node (node (lf 50031738724379) (lf 3342685) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 128657893703776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 3408255) (lf 12819095703) (lf 12819095703)) (lf 8389107771) (lf 1794139) (lf 811059))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 12080021521) (lf 57727649128485) (lf 57727649128485)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 86321931657363) (lf 3359043) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 12080627764) (lf 3288719403) (lf 3288719403)) (lf 120410416439491) (lf 129757943210180)) (node (node (lf 120409073901723) (lf 3506533) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819161239) (lf 16912449656) (lf 12819161239) (lf 12819161239)) (lf 15101206729) (lf 15906726093)) (node (node (lf 725166411895472272) (lf 12080021509) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021045) (lf 121510733373595) (lf 141304224653533)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 983045) (lf 55528088969251) (lf 55528088969251)) (lf 12819325087) (lf 68725987057741)) (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (node (lf 58827026571307) (lf 983057) (lf 58827026571307) (lf 58827026571307)) (lf 56630151012419) (lf 141302345490653)) (node (node (lf 10268893331) (lf 3260747) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 138551887888456) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 57731273269289)) (node (node (lf 12684861595) (lf 3309935) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 1531270608053633044) (lf 69826438324271))) (node (node (node (lf 1351813) (lf 3227913) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 12482723847) (lf 99517413531813) (lf 99517413531813)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 1712273) (lf 3162419) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 128653061865496) (lf 129205167022243) (lf 129205167022243)) (lf 12101532530700077023240) (lf 6913040483)) (node (node (lf 119307817394327) (lf 3424599) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538930286643) (lf 983126) (lf 33538930286643) (lf 33538930286643)) (lf 7449731147) (lf 59930564976683)) (node (node (lf 6375596059) (lf 3539321) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 1540282755446358038) (lf 17248919729))) (node (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342766243) (lf 15704342535) (lf 11342766243) (lf 11342766243)) (lf 55530505150531) (lf 53332690034719)) (node (node (lf 29138736029715) (lf 3522875) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 11275321384) (lf 11879686315) (lf 11879686315)) (lf 58829174300739) (lf 59930430971941)) (node (node (lf 10404224882845128286226) (lf 3342687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 15301656676) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412365) (lf 68726792478821)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 51133398278171) (lf 206716307046456))) (node (node (node (lf 1286277) (lf 3440925) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678565896) (lf 13422362641) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 117108525670547) (lf 3490115) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 981886983952629915) (lf 3424615) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954029718) (lf 5704933443) (lf 130307900350637)) (node (node (lf 1335331) (lf 13422362629) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 999920078253801626) (lf 140754468831420)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 1032197) (lf 55528357437477) (lf 55528357437477)) (lf 4228358177) (lf 105180088500219139439820828)) (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 1032209) (lf 58827831861283) (lf 58827831861283)) (lf 98531217785703672605851654) (lf 141302345490641)) (node (node (lf 1253401) (lf 3211601) (lf 1253401) (lf 1253401)) (node (lf 11215841098488869093392) (lf 123159530176596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832771277) (lf 66527500509225)) (node (node (lf 14832378013) (lf 3391859) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 121510599237781) (lf 13503584176538449985582))) (node (node (node (lf 188423) (lf 3260685) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 14227767303) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 3422724115) (lf 3309875) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 98967321215016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107132035269) (lf 7181492323)) (node (node (lf 119309428007061) (lf 3391835) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834773) (lf 125358956118106) (lf 33538661834773) (lf 33538661834773)) (lf 14027448523) (lf 13355938164705535475754)) (node (node (lf 86441664369572614550798358) (lf 3391869) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466222637210) (lf 123709622493385) (lf 17248690353))) (node (node (node (lf 237585) (lf 3211543) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 16912449543) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 69825498701903)) (node (node (lf 46732801122323) (lf 3277119) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 12080300084) (lf 11879686309) (lf 11879686309)) (lf 12175328513094859710530) (lf 13134568226422340206628)) (node (node (lf 87421711769747) (lf 3490145) (lf 87421711769747) (lf 87421711769747)) (node (lf 101167217803412) (lf 15301853284) (lf 101167217803412) (lf 101167217803412)) (lf 12396644407632502292496) (lf 68726792478765)) (node (node (lf 2214830105) (lf 139269) (lf 2214830105) (lf 2214830105)) (lf 8389107765) (lf 50033349713947) (lf 206716307046456))) (node (node (node (lf 1679517) (lf 3522847) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 704529) (lf 97318121808009) (lf 97318121808009)) (lf 8412634141899923931268) (lf 122610177917086)) (node (node (lf 117110136316053) (lf 3342661) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 128655343566906) (lf 7449468967) (lf 7449468967)) (lf 1679437) (lf 61029808136231)) (node (node (lf 1946378261) (lf 3359083) (lf 1946378261) (lf 1946378261)) (lf 8120639541) (lf 5839151171) (lf 15906676941)) (node (node (lf 6644080675) (lf 704517) (lf 6644080675) (lf 6644080675)) (lf 1135011022429847708) (lf 53332555817045) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286727) (lf 1720444884026638398) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 15033475168) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341883) (lf 68725718605909)) (node (node (lf 647185) (lf 3359011) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 15033573472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 43435608825923) (lf 1585320401457348688)) (node (node (lf 1237015) (lf 3375433) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 13422477384) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 13208364209366475784230)) (node (node (lf 6241394717) (lf 3195245) (lf 6241394717) (lf 6241394717)) (lf 8120639529) (lf 1744981) (lf 139104127590573))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1187975) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1441185969646010416) (lf 123709890977997)) (node (node (lf 139273) (lf 3457325) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 109961363914776) (lf 129204361732267) (lf 129204361732267)) (lf 1646665) (lf 141302345441441)) (node (node (lf 18143619751945) (lf 3391829) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 138552693194836) (lf 3959857203) (lf 3959857203)) (lf 1695823) (lf 15638012073)) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (lf 32439015923739) (lf 120960776315028) (lf 17248936169))) (node (node (node (lf 1368199) (lf 3244303) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 14630838362) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 3422773267) (lf 3506485) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 119858042454056) (lf 3288703013) (lf 3288703013)) (lf 8560226109437932765320) (lf 106993846205060452603936802)) (node (node (lf 7969822190145161576584) (lf 3195229) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782372) (lf 14630764634) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972619) (lf 131407411765419)) (node (node (lf 10671579287) (lf 3539325) (lf 10671579287) (lf 10671579287)) (lf 4094124085) (lf 123159866671256) (lf 1153052362061512880))) (node (node (node (lf 368669) (lf 3473689) (lf 368669) (lf 368669)) (node (lf 57727649128487) (lf 10201735192) (lf 57727649128487) (lf 57727649128487)) (lf 112713432342723) (lf 69825364451407)) (node (node (lf 83417800140907063963435012) (lf 3440961) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 128654940913716) (lf 15906349229) (lf 15906349229)) (lf 120410282221763) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 3391845) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 15704457322) (lf 1564857) (lf 1564857)) (lf 123709085556937) (lf 13429788191944442740780)) (node (node (lf 123705863954589) (lf 10201636888) (lf 123705863954589) (lf 123705863954589)) (lf 95509714816837451367415836) (lf 12765570287405265141786) (lf 208915598639164)))) (node (node (node (node (lf 548899) (lf 3162371) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 1089638) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705567) (lf 53332555767885)) (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 1187942) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 1585320401323032608)) (node (node (lf 10256524826167014998022) (lf 3162443) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452263) (lf 13422608456) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 57731273498665)) (node (node (lf 85837127663781805736280084) (lf 3162479) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622761) (lf 51132995510293) (lf 61030076833871))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 11275395112) (lf 99517413499043) (lf 99517413499043)) (lf 1441184869865881632) (lf 139103053766869)) (node (node (lf 1187977) (lf 3244337) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 123155503644696) (lf 102816082649251) (lf 102816082649251)) (lf 57729796874309) (lf 9445746397716005126304)) (node (node (lf 10330428900450345582600) (lf 3539285) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 15301640278) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 61030211084331)) (node (node (lf 6375612447) (lf 3449251) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 52232641470535) (lf 17248919785))) (node (node (node (lf 79790579942186610048679940) (lf 3178773) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10846892702916925472774) (lf 15301927012) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 46734143692867) (lf 53332690034775)) (node (node (lf 10403111059) (lf 3391803) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 128654135607336) (lf 7315234853) (lf 7315234853)) (lf 1663051) (lf 59930162520101)) (node (node (lf 50029859659795) (lf 3162463) (lf 50029859659795) (lf 50029859659795)) (node (lf 11363464596172608667668) (lf 15033368672) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040845519) (lf 129758144315562)) (node (node (lf 14966579351) (lf 3441023) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 52233044189259) (lf 679987))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 12080783412) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907840311491) (lf 105784551419033653416149022)) (node (node (lf 99516071190675) (lf 3391811) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 109963645616186) (lf 3288719399) (lf 3288719399)) (lf 129206509461699) (lf 129757943210148)) (node (node (lf 120409073868947) (lf 3539301) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564839) (lf 1032312) (lf 1564839) (lf 1564839)) (lf 8265082710607389065360) (lf 15906726061)) (node (node (lf 1008894837821505680) (lf 12080685108) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100906021037) (lf 122610245001371) (lf 141304224653501)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 1089656) (lf 29140078338083) (lf 29140078338083)) (lf 105015844126878) (lf 68725987057693)) (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 1187960) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 123710025179345)) (node (node (lf 10671562903) (lf 3293515) (lf 10671562903) (lf 10671562903)) (node (lf 26941189365801) (lf 13422805064) (lf 26941189365801) (lf 26941189365801)) (lf 14832738507) (lf 66527500738633)) (node (node (lf 14832345243) (lf 3342703) (lf 14832345243) (lf 14832345243)) (lf 101716906541208) (lf 12544200348022960848916) (lf 69826438291535))) (node (node (node (lf 1613957) (lf 3178765) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 12483354682) (lf 125905692598437) (lf 125905692598437)) (lf 5570601027) (lf 123709890928845)) (node (node (lf 1204243) (lf 3195187) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 10201530392) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101532530700077006856) (lf 7181475939)) (node (node (lf 119307280507017) (lf 3473751) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638579237) (lf 16912449622) (lf 31339638579237) (lf 31339638579237)) (lf 6375989319) (lf 61030076801099)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 1540278906820018198) (lf 17248886993))) (node (node (node (lf 6198790635083801870468) (lf 3293461) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745435815) (lf 15704580202) (lf 11745435815) (lf 11745435815)) (lf 55531042021443) (lf 53332690001999)) (node (node (lf 46730922074131) (lf 3178813) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 102266661453876) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 57731139018789)) (node (node (lf 10404368998033204142098) (lf 3375457) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163456660) (lf 128658162139236) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750412361) (lf 59930565189709)) (node (node (lf 2214846489) (lf 57349) (lf 2214846489) (lf 2214846489)) (lf 68723570860061) (lf 51133398212635) (lf 25233924152))) (node (node (node (lf 1417349) (lf 3490077) (lf 1417349) (lf 1417349)) (node (lf 92919941079177) (lf 13422960712) (lf 92919941079177) (lf 92919941079177)) (lf 125908377215173) (lf 123160269373646)) (node (node (lf 117110136283283) (lf 3178821) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 123157785346106) (lf 4228243499) (lf 4228243499)) (lf 1053955576194228418) (lf 61029942616135)) (node (node (lf 981886983818403986) (lf 3457383) (lf 981886983818403986) (lf 981886983818403986)) (lf 1515577) (lf 5704933395) (lf 139104127639757)) (node (node (lf 2617548835) (lf 13422862408) (lf 2617548835) (lf 2617548835)) (lf 851282596235411612) (lf 120960977551514) (lf 140754468700348)))) (node (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 1089662) (lf 55528894308389) (lf 55528894308389)) (lf 4228325409) (lf 105181121531399715726917660)) (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 1187966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 113812943986883) (lf 123710025113761)) (node (node (lf 13745439023113) (lf 3342673) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702701) (lf 125358553464916) (lf 11879702701) (lf 11879702701)) (lf 14832738501) (lf 13282196222757233557544)) (node (node (lf 12684861589) (lf 3424627) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 119311307415701) (lf 16040943823))) (node (node (node (lf 319495) (lf 3293453) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 14228185172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644359235) (lf 139103322218653)) (node (node (lf 5570207763) (lf 3375413) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 128107668906181) (lf 6913024067)) (node (node (lf 6789122479188201341064) (lf 3440987) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 14630568026) (lf 29140480991253) (lf 29140480991253)) (lf 14027448519) (lf 13355938164705535279146)) (node (node (lf 10805829787) (lf 3416479) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 123709622493337) (lf 1153052362330144976))) (node (node (node (lf 368657) (lf 3227927) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 16912539772) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 69825498701855)) (node (node (lf 29139004497941) (lf 3309887) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 119858847760436) (lf 12685025453) (lf 12685025453)) (lf 12175328519692063703115) (lf 13134550210374361710628)) (node (node (lf 102815008792731) (lf 3514795) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366241058964) (lf 15704342630) (lf 103366241058964) (lf 103366241058964)) (lf 114912858317001) (lf 68726792429645)) (node (node (lf 53328528777241) (lf 1187845) (lf 53328528777241) (lf 53328528777241)) (lf 8389107757) (lf 12765570287955625001034) (lf 2072701))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 1187926) (lf 128104984289445) (lf 128104984289445)) (lf 8412670170696942895236) (lf 1843297)) (node (node (lf 117110136348821) (lf 3162439) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 12483231802) (lf 7449600047) (lf 7449600047)) (lf 5436448843) (lf 13208364209916567371846)) (node (node (lf 4093878299) (lf 3391851) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 5839151123) (lf 15906676909)) (node (node (lf 2886000675) (lf 1089622) (lf 2886000675) (lf 2886000675)) (lf 1135011022027194524) (lf 53332555817037) (lf 69826438225983))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a68ac32b1735344e61686da973720445cd4d11892216ca687c9b31862164a686c9c11a17209c4d687d69a130f743f34d0781c60d22682c45d0db6340e5c089689a03117436d896b0b2133fe047879b1096254c4ca4cfd852e0a742f085df029a054c26c84d31729243e4db890e87f7111c28a848087f30fec03d83f899f71fdc3fa8643172133e635a8b6099ef2f1427a4cf58a46020431f878899e7147c23d4cf18a3e1202677c37f174f0134097497d8c6a2e9a2ecc7e9137620bc4be899b0e7617643e84ced86fa1f5a675cbc30fa533a62b684ca99cf26ac3e94ce5939e338e63787d299c326644854cdf925a316266ec64f0d11336e50887551411336661489aa925b24b466bc7d5105626ca5ffcbff0dfd335662c89fc99a720bc668c9310b65333e3f18ccd984626ea665c82f1392325265fc659192a32ae5fc85b2987f26bc49a4bc7975e16ca5d5c9cb12612dd65d5880093af2f944b2489b9136283246ec1d5028d208e50a83891045226e60b8a08904727f40858822909b21244c988dc90472854016802b0052208c4f687d7135626cc412882b1182259c434834b069e301c09787cd078a0f744f881e314322f1c5024823943a285450689df005600a401387d7135626cc412882b124e21a462c812f13f2078c5028b75183a28244268823143218e461f484d942a2834014802b0fae26cc4158869025e078c502884d10162862426ca15143a208e3eb89b11052226c42689ab104a26f441187e4909b00b4014841d084a32fc6554823983a28243eb89b11052226c4d4882f13920194031802d00521d4c66489e904ea108440189d70f1a21343b188231319332611c8cc78e461bba662c78319870fcc3fa4cc189221bfa5e3c80b178d32fe3e989a9135620bc41289c912ce200c60b878d1412284465ec2390e461da43774c838a5a320a4a7c9b7129d3126017802b189132ee4aa8cb9811e208c4264cb787a60eaa65acca510012f1e4ef802f005a009c5e387f50fee065c3a9852301021b843c38a08996715ec32785e0996305bc2fc4c8b99161662657c927137e2562656c7cf0b2932ae13a89e899531e5c4004ca78efa0202652cc2312c9328e64e87e6990f321c1a74ca1985a2f8260bc02f005a305a64fc4770dd92e463c08b9096eb1c445ba89f4993b2dfc4614bff97fe25e264dcb7f1251326635a86fe992f1ad43814c958cb22012649c12f10d220ac4d987d699232004647cc2312ad323618680a2991724a43478c89904e256a5d5cbab1391321e64088e4990b19743468c838a5e2002640c9bf118131fe38887d898fb26fc4b34c7b825e31e64d98c7792be21a263acc6d0fa92dd6384870b0e2628245ba89e898e71e343834c7188e6168a637c827135921b64db886c98db26b44d788e698d7201429d880298d3023c0ab884518cf26e44374c658fae318e612880498c316cc29c880098bf20bc4e4880498bb0fb41de4c5b87ba0d3a62cc02f005631525e3c9df004e2f1a62bc479010131562b8859498a70f343f34c519052226a61fc7f70fe60fcc1fa8c3e989f1f4445f89cb1335313623685a298971e1c0404c498c221662623c7e7188b26ac621c9bf1379310661188be97e700bc0158bf29873194c4024c139826226a4ebc9dd13ae1f5c4d4882f13922014401853b187130fe3c28080986b30d44604c3d871e0dd261dc6250be530e63cc808e919320b44644c3787e21fea61ac825186726ac3eb4c31905624b2617c6df185b16544b5c96b133224aa615c92d12be231a614c9bf124d309e4018c259352308e4e589c8983b1ad460e4c218dfe307e5f289a8983b00bc01686df17861f6260dc6010fcd306624786fe982f1ad436f4c159216304e4cc89b0978f1fdc1e087f50c7e148c5e34c11939220bc607c9a90fad30364d3889698170ea4466c82f119930263bd87f4980f0c9c602c02d00560d2a5f8cbf11135300e23b84cc980326cc5ffc4b3121b20ac4864bfd8ee21fd25fdc4990b6614ec37f4bf9926a26bc4e74903934e240a5fbc6bd0fa12fd62bd8661093216ca5f9c5730b292fc641489b10fb12fbe41789a90fb12fb63ec8bc1978223025f5c4990d7a1e3c37f4be990e6228e4c988a297cf0c9c1e9834697cb272c4b84be38a3e02025f0c45d0dbd2f7e35a86dc978b145c5e24bdd85da0a7a5edc4350a02136c231890f136e23da5ecc6f10dde14843bf808097af0ad43a84bd5924e259c2ca86df01a62f4e108835e97a31adc3aa873a979f1adc3aa8b890e762f364dd8bcb939625f25e4c6b70e852f1e16d8080978b14643f94bc392ce2f064df89aa977f26644bb4b85970a00425dec0d30b252eee10886f2977305bc2f94bb7890a15425dac82912d52ece22e8590976316d42c98baf975624c25d6c76b0e912eae4178924975300441108b92974f18cc0404ba587e22e2a5d1c74b0ea20b9c28c808097431dac3fd4b9f908a2056036881510712e7640880dd1737203c0084b9989e61d3a5cbc0e5172b00445c9c06d101e26dc41b4b8d971a210a5c8c78301012e3e4878b8d936e246a5c5c7790eee02025c4c3dd0fc92e1e22e8b0a970b023c40989b910892e0e422808e97031f8c5bfc82713812df64cd89cb13512dee223874896f30e4c0a34b7781fa16a25bac47704721bc25b9c033019a064c0b880910101) (ReplayFast.packedGroup 6 0x7660ec868c9af326ac3ec4d7799d61b726bacbc30db92df63e88b7d0fb135be039806f1add35ce31487f69ae319f43574d6f8b3a19126b3c8011abf1e345474827952e209c4b38825135635161c487d6904f209c1448a930d6e1b74415c70b151d209e413811d15261d4c3aa8a9b1056202c3fd859d0b8d23062038c389057209c3a98a930eaa1fd454d482795260f1454b8d5f0ea61d5454d882b06aa0d4c1f68d4514e6355c4d489ad105e209c4e488e7153e0e2405a80b3080e200c214878b03c61f144058a8690572a5c1e2811d01a60a24364807100de278c53781010706007c1a78243118220944d5882b0fb1357e54b83c501a60a246af8a6f0706358661a834e9abf2a4c35b835506a6351436e8967104a26ac6abc3890fb1351605980af0e121c641478a6a9a872754474c429105b20b44744d3f8f1a1bfa616c65910012f5661686e085130a2454b4b7f96fe25a2144c289104a26ac5478b938e161f4a485c4910e0520ae05980af0e121c644158a6a90d31e34380482b851e20a61bb87d68af317ec2d54289952626744de828914d62a5c53f8bd5172615e44158a67043e29bc1e2871906ee1f644d88829121626b441388e7042a08744b386b71aaa2a6c1f68a731a8621a435b8a2313be02940f181dd150e16f453b804d1a8921a62148407153d20ae10f839114dd15e61448a6b1726087c53785790722299a2bcc28914d6087c537821106be2a5c53f828914d61c645c983770fb226cc4158869136220a44858bd5042a08744b38a930d6e288c4ef80a501a634fc0848579025e078c0ee8a870b7a29dc6a2cd450022203c408883700da353e3ab8d4988b61b6a6a2c451091212ca2bcc28914d6087c5378b9314fe2a4c54b8bd50e320ddc3ec89b3105621a40698d3f021203dc2ce89ad104e256c4738215043a26f44ce8967127a1adc51189df014a0134135812114ee16f45438d49085a353c2bc8a9b1a8a1f4441b881d8afa2e6a2bcc5871526288c4ef80a50fbe355c344868d031a14240368837107a204440e880f11b2252c00883e70c4215e41cf84d90bcd355e32c8a9e9a9f10045498a2313be029404a809100e601bc1cd8a73066222d445d8811103a20dc46b881b002210c427b8d4507ce06341de868902e6351e32685f09a8b1adc3aa83e10db61f8c286806c9a7f0ddc0958129009a29dc2de81e3150d2e4e1448a6b043e29bc108835917aa29fc54b828914d626f44ce8a93078a34fc5c98a9b0eaa1fa25c9c7190422087c5378d4714ce0e2c3ec89b3105621a44d8882912161adc1f68a731a86351454385bd14ee0d740698b931a9b12445474b93809a1c6425984b50a0e2e4a6a2c2111a9d34fe1e28211051229ac10f8a6f14fe2f546a38a67152e1c644de899d12ce2a4c35b85fb1a7e0fb453983870fb226cc41588691a86351436d87531ad6353c5434d4781fa0d726a2c21f14de0844286835d01a603f45c98a669a8715fc6af4d3f9aae2a4a5c9c38b0e32085410e8a2313be02946a68a870b7a29dc0268451025e00440ee8b9297ab2a5c53f828914d61c6410f8a6f042a08744ce8967124e0844549806f13c629ec2b88d4b1ac22a1c5ea8d4306ba0d6422e80d3078a29dc2c985c314ce040c1c580b70fb226b44d988271056239c4348d4697ab2a4c493828914d6087410a821f14de29fc4b38a970e3229ec6a586b70ae2084451189df014a0254039806f13c60e445338d3f0bf6359c1af8bd50206115c01080b7019a004427b880f102220dc03686090bee2a0a69fcd4b1a8a164c22b8d3e9acf2a4c108892712ce26f41448a6b043a085410f8a6f152e1c6453f86b7133a29ec2b88d4b1ac20ddc6b38a9b07da29cc3e8832f078a0e4453387d9136620ac43489ad104e239c54385fb1a8e1b6c6b6c7531ad7202c3f94d47842a087451189df014a115c2c78011101e204441b806d03ba351a6b4c26b085d359e5438a7b1a9615c435b8a2313be029403789e30eaa1b6c68c845714ee170c5338d3f0b26186c03688371022203c00880b702060d7c1e28d549ac329ec2b882110cfe171c6b085931acb034c6b1c39106b9358635b85711446277c05286110c262a6c03688371022203c1c88d4306b2115c1f6801114e6357e19787d09abb18443f14d5b90161ff26acc5fb0ff5355e54d8d558eaa1f926a9c6131aa315d42bb8b949a9f35046a6c3c51a91352e35b875708be1b6a6a4c38b03c61f744d689b3104e20ac47388691a8f10bc135812e9a8b1adc36d85990b221d5c2ba8d3e9a8715c42ca8d4181a60d7269fca2313be029406b80e1172934f641389cf10050a261448a8e9a67004444a88139372204a696c1e1173f2e7c0474897859a0b1c217428984222a4c35b8d33152e1f4c4d4882f12e227246968a6f04322a7c3c6825d144602cc05780a50e021bfc12382890e4e29dc247880110060bec0dd8819811e211c40c8897049d34ee3a1873d0a0a136a69cc755171134b6549838f0d6e02cc0578285048e2a5c3e989a9105e25c46964d37905e26a43e94d3581be0d22699c70b152d34c60718c549a5f0e245334d2d8e021e3454f4d2b86fa0c9c1e383469a531c9c2634d27906e01b2692c6d70b29348e1c187d69a430f741be8d1f9a1a1f9a5c0cb81135934762b88d1b81c6164a68cc71708ba1b6a68bc45d19d6)) (q (ReplayFast.packedGroup 6 0x2a1c6048a8b09562a0c547870b0d6a365c6d3878b14fe15ec3278df314ee37fe2488dfd8b661bfc6fdcbbf126d37ce05a80af144e025426584cd08d212925f7c6ff12e32fbc4b84d97952e2a3c6048a8b0e1637bc31c8a871506365c53f8a9f0c9e37ca6fccc251001365e54b8def150617ec3f887ed153e29fc6cb8dc29bef37744024df39be637d667288009be702d4059878b0f1a1f143b58a929be3367c4004def895637bc6b7ca9706fa35ba6f7ca971bde30244158a8a926b26bc49a85b29bdf2a0c54d85fb14fe2a5c3ea89ab137e26f454f87e30fce1d4c1e28d969bdb31143ea4deb9b961f526f3c7090e22379a6f4c3c5188d360e3c5880298132a7c54b806f00e630242558649180629dc6c189af135a374a6c1cc09153617ec4e087e7078a360a6e9cdd30fa5300e3908c029bcf300c53b4d8394fe2a0c33184ab00de01cc6048649153617ec6f389cf139a26bc4df89ad137a34245378a971b061f5a6cac401080e36526f3c093012201c4037809500e620144008401080e1e2c53983bb077a05cc00f8021057213d43b48748981312ac5418691016a02c46048a971b4e308439087230e122a1c5478a7714d62a7c32983870fba26a44e5893114fe37962bd8d109b2f198c2bd89ab135a26a44df89af139624f44e78d970bc220140a58401074a36526f1c23914dd300e05a80af1805378624285b29bb71f4c6ecccd90b2135be6c18a6e98131e2c2558a830d2202d4058806f00e61dec54f8a8f152e30845438c090c8934be3908c9e9843202c3584c098ca620044e789af135a1f4c38487110dda11dc53b44ab895629fa4aec407100512ae2558a9690df0fb460444ab950612ac3318a9e908f1adc36e482f8b8629da414c847011d1f6e5c087d28e6f12442db464798421f4a256cc450fa512ae2568a830af61a8c51180a50bf62a7c25587d7135626b44d489bf135e272c493893d133a273c49885df0bc2200440285b30b6a0bfc29c81b7087603040478845137221bc488864714f618e44178a9a8c8f35ec2c8817d0a02055426e83a50e6e1f42255ca9f095a2a0c2fd86470c7229ec1c48a670b8629dc2bd84ab135e24fc4e785e1100a052c200837d105229ba255c929126a26b42c885b309561f4a323c4ad00de01cc32485bf1a5d12b654180b1015e01bc0398a870c8a191c6b78ddb12ba04fc1bb8a9f152e29fc2e08a77023a37642fd857b0c9e12b464a81b710020bfc3c58a23014a369c38487db135626a44df89cb127a24c42ef85e10b6614c406089c9811e21244c98861021d12b64e789c9135e272c49a89ad12ae16cc3ee84ad0d0d37765f789c892bb2a5c54f8a67150e17ec3298da312ba257c4e986531bba26bc4d688010f16370c6d34ddf8e4629aa6eec5fb12b6368a6edc107153e376632985fb14fe2a5c2bd85b5126224e44e5895f12ae26a44e98689192a20043c58da70e12107c3ee4dd7991e1a226eac1e30d1232243ee4dd38e222a3a6e8c95f12b9373e2628a769b9b0f7468f4bcd979a1cf26e2c35f04221b726c6cdc50d11360e1c48d8d14ce045407e8d829b9726ac412c825137a34226e4c7110fa5371e68687e29b8b2eac4ab4dc38e121f4a6ddc721151e1ad454546918d220254048867b0c4a19f2417c0b5016636ec38487d5135226ac4178825139226f440087e30f161d4c3e24dbb816a02cc6dd4dc181fa05226dfcccd0fcd36f63eb8a969b771f243e387530f1636e63f18db7999a20026dac6890fce36ce62189589b631af437f4daf82961782650c485194136b620e86889b57087c5ef4da9843e1b7a6d3c0b501661f1c3f687c29b4b1d4c36d4da383c61a226d0c0e30695367e4e78d9d935e25d26cdc9d3186216426ccc0e31a1e1f626cbc93b133627242ef87d11002133c39b878b0e922a4a414c805080e317453946918c9a17ec04a8091153e19ec33e86910c5217ac4148a9b152e36343eb89a9135620bc41289c9137a20143f38401080e0f146cac3bd14e5364e3bd86ee9b2324cc4df899c975f15c4248845d0b662ebc2c84d8d816202bc1bb8389028e299a6c5c38903c61f5c3448c89991226b26c4c3c50fcd2f1e5e38d7a9763087c1a74829820e29ec53f85710c9a17ec05880af1b1229bc54b85b5176224c406980e3105e299c4d48829029136266c48a97020e29fc2b885b5126220bc49289a90b2211346c18021022a299c6c58d8d14ee1174545835d047229ac6c7c38b1b09363605a80af012a289c25284c49b1702d40578377071e1f6453587090e3a133453b4d83816202bc0488a271b06046a6c4c10714fe034c5d8c5711761361e5d589a89b0b1c743ec4cd799ae24e26c1c39102910d960a083650291360641789310b6935f63c587c29acf15c42c84ca18f161bfa4b3c78b1001209e200880490232a4c144882714ce359c53d80d30d6e2a5c4088a870b8629fc53b85710e2e11746504811902229fa41bc71719d62f82408c67f152e2a4c4138a671ace17142538a930512209c5338d6701a620ac53d85710d6e288c4ef80a50fa626a44d5882f104a24c44e4892712ce35ec2ca86dd1a96184c22b875900da20dc4088a9f11fe196440085b30f261e3424e4d678b7e03f42e08a9714fe2a1c5378a770e2e35f44d4882f13922a7c32c8d669aff0f143fd4d7d86fa1f626bdc5710b25) (ReplayFast.packedGroup 6 0x254c047481f92a6207a48bc953122d215e4a988568d8f264c363483d932620f2410c9931041206e4c9881a922b264c48a48b1932622c245bc9a7116d21e64d38878902f269c40b493b934e25ea447c9a7111d217e4d3885e90a7269c4294835934e20d243ec9b910f924e64dc8986924726e44a349119372244244fc9b9113d22364dc888c90a326e4428487b936e21ea44ec9b71139224e4db889290b726dc42d48ed935e23b2454c9af115124864df8e0c916b26fc45a48f5937e24f2467c9bf119d22f64e588bc910f272c44342079396081a475c9cb12750b4e47582d2837b23ac0de418f91d6063a46ac8eb11a921ae475886a914f257c453484b92be212a424c95f109123ce4af894091e3257c49c44439332110a43ac99910e91f464d287d091df268c3e848ed933e1f4245ec99b0fa122ee4d087d08d8f258436348b992c61b1a2c2c9230b0922de4908584888723cc22148b591de110a454c8f10885229e47a8442910f23b4221433191760cc243ec8b7066121ee45a833090f322e41984877917a0cc2169c8a905a521d645382d2840f221c10341bd90fa06f2425c87b0379063e43c818e909321dc0c7484190ea063a047c84b011d20f6424808e80db2104036483b907601b2410c83d00d900464108010903f207c008481b9036004240bc8170021263e35a898e9a031c346804e8d8fae2d3a6ccc3831b31384e35a8e1298e71af46394dab8e1e36aa18ec0ab0639079605481e481d300ac07440eb805603aa113c02d044d088e0168222844b00b41124111807a0442087c03d021d093e01f824e84a300fc128449b8082126a24ec0410939118e017846297b700bc5ed4461805e1182232c02f08c901460148050809f00a4027455d815a15722adc0ad0ab5014e014805281cf00ac0734cf3806e33ca678c03719e1129602484a48943012425044a38092128a23fc03708fd016e021805a8adf02d42b7410180660402081c033020504160198104864b02cc19241ed816207b20f8c0b103e1015e021805683e702c40f94059808601625eec2c117b9046e022811a88f700dc23d4245806a09120f7c0b103dd096e023825a890300dc240447d806e11f2241c0370905090e01a8242847f00d411f4241806a090211ec0350479393e0198e4e99a3145466843fb806e0fea745c1e306f610a25fbc4f10e9d26764df899d17ed3a263e085430f9126b64e789af135a2e4a743c0550995260e4cc89829d0b26f43eb4e8398462002740c0550291399e6088c2c92ff0d1c461c9af118521164df897e907339ac3c9808f108a26e441c8e670eba1d6c0364e7f88ea1bd273ec7730e92145437649bd937a26aa73dc1cb077939e62bd8b189cef1db43b780809ceb0ab41dd4e7383161f9a421c843011d39c627287489c6312447184db1892236c2737c2cf068d39b625a84b708661192735c6171cd30f943f34e678fca1f8c1f283e30c2a01b2732c65f1009398e06f83e5069139860c58348907f01b44a9883e9cbf198c72ec57b0b65396e3e586da9cb306843554e578c022c6a72ac6b5163d2136426808e9027204c0084e538bf617c247dc9a711f5394648e88f9937223e271dc2111c75393e06681930209393602a813e9c9708341dd4e498c021f8a723c055099926f64df89bd0fc9391616b83ba9c871e344004e418ab62e365c6808e9c7f194c6fa4e3d856a0eea71dc247050938de2428e369c7307543464e319c621bfa71bc553098938d614883c29c6715ec58d4e318f9616da717c9cf100138b623a86ec9c570f0c1dd81951745329e3bf8ca69c531fec3d787f691ff26dc47f4e278c5e1fdc712c5f30be20b9c0ca8bc50101388e2fd862f0d12193c56f4e218e2212443e98d870b71369e4e0895b0c2e369c3f34d3d8cda20124bacd3d12e9387e18582b89c3b190c32080808c7b18f431f80809c37194c6c54e198cae1a3429585b29c2f01f403f83f69c2b074420b4e138e161f5460f87029c230d741ac819f0205383e1e68afc9a031ad46804e0d933a1f42705c22d0ddd2ffe0268bfe991b011c6464e09806600dc2d44e0788ba380a6c8c2df07ed34de35a86b716bd210e4db884299a3111c27b498f8dfe275c36d49778066067c5c849318fa236442d94927806600dc2d54889936e263a149ca8f14fe12ac3178a7b0ae218a45438a971516288c05285fb0e161ad466885c7023a0a4c5c989ab136226a44df89991396249c4bb89310b261bfc5fd87030b6e16cc17e80b90cb62722149ca9715161c2c149880f9a6e24c2149ca7f090a12ac31786290bf62a5c5438cd10b8a171c545870b14f615c405a80af1726376c4d5844d08be26fc26389270b262a7c54b8a8b172626b44d7895b135626fc44484970932047432c85b50d0e1a2405c81db03c2129c35a8a23014a277c393855b14d6246c48e89b71372203c421883910a20044047806d01ce092410c83290526081a702c327068d380e2c8896b92d61b7a668ca8b14f62a7c38585710cb22e4c6ed89a9089a272c6e78cd09c031d543f14dcf816a02bc24284911b9d24a64d7892892d326bc4b44def9272257c4e9880090cb26bc4324c21984227426d4c6b50e1e36a26d3c1850d11365e61387d298432efc37f4c0983c61a3a255c691016a02c40378073095630243228c210c91302654b8def0c72))) (q (q (ReplayFast.packedGroup 6 0xc9c58d8b410ae23bb459f4ec5864e1b24529857b139e274c4948c3f18de23b46e885b300823bf43eb8381158627a47624cd399a626a277ccdd10d0d3b8e3848eff15c22ba456f8ee31c7e2b9c3c58ef89dff1c241938f010af63bfc5a787d3135626a44908bab184616cc40086f916953c063848b1b168615c43e989ab135224845d58c230b66200437c8b3e9dff0c9c38486c914a615ec4e789d3125230fc63788ed1ba216cc3e98efd808228545928ec58bfa3b1277cc7710e921fcc3fa8bc51df13bee3b887f30fea1bb428f8ef98346191277bc81b10c13bd664a8e8b1de720b44ea4ef1939e27344ea88c3119e20b4777c34907563a2c214817b017606a40ab80e910a621c2776c6bd0f1a24844e688009d63388c7528eb115d62db45698eab16e13ac67588ccb95da2b845748ccb15b93b8e3848e3f0f1a2b92758c6c91d4a0c9c7588b6f143a298456a8b39168e0e042bd87d7135626a46408921175616cc2da843f078e34ac1a48211042602e440f8ee316d622e43b884910de63bae23b8b169dc71af45b24eb19d4a3ac459a8eab15893ac67528eb115a2294c761c9cf18de33b2758cea51d62294c4e78c6f1db63b0c7738b429db73b9c5a74ec3939e31bc77389d5105a3b0c4678c81064e161c50a8a59080e0de41e38e8b06920eac1d48e05084e05340a981f904360c64074884f113a2e6c36182a09d630c9c7588ad1158e15ec4988921135627343e988010dee2b32758c3271d8624842bd8eab1685388e7528e2315c62d745ac8acb1d573aac7734e2387323ac47528edb1d4a388c7714ee58dba2e0c3ab88149c473a947728aed157a2b844f68a3114da2ba456f87190af6388c3e98e3f135626a447a89211756308c196832f0b6616d44028539036e10341d288290bce10ec40b4ee9881e10345cf4ee787021f5a772cee51d4a3b9c5b78ad513722f046764ee79d722b44665ceaf0fae101c66589a89dcb3a945a98eb915913b8e59c8ac51d722b72770c0e91036215276dcaeb1db62b4a43ac21d07920c6c14b88749c4729b45188a6f13da27bc2bd86b90d761adc5738407192a27344e988f51ba23b542fd8e231c3a177c34385e103c20afc27f8edf82a62e5276ec85310753b6e75c8b709db326543cd4ed7815a02a43464ed58ed61fca541ca83003a006400d89409da70e0419385710bfa1f5c4d589a9136630a44908bab1da337442d98ec59d8a1a1a767c463002223f2762c43f0a56164c2c880dd0952141c7624ecd864e2482765ceb502a93b260d580c102f60552763c457093921d63ac88749d8b118c47b88ff17361b0424e4ec3939a294a760c92113993afe3078ebd88be164275dc6b512413ade75787d69d633a9475d8eb115a22d6457f8eb915d13ac675d8ea51d622bdc5788a3514e22afc57c8ad715ea2bcc38c85fd0ae61f4c71f89ab135226cc61488f51756308c6e88d7b0bc2177c2da88050d0e039406e8eb69d633aec7528eb09d773a945b78b5d16a628745308a9d15aa2c0c59c8e9716522d1c576821f0af61f4c2fe8381064e26ac6ed8c29190223d4490845f08ae164c1a385e10d7602ec0be83cf17293ae620389b91882201275bc1b102aa14a417f8eb598ce2e0a759c57b0b693ac67568eaf870e0df455e4ead8fae3aae4d48c2314a526e61e389b89d4b3a947538b3b1d53198c5964ea78ca619645954ea596a62ce43278b469d470a9c3a64ea18a82152c2654e9f856a38aa74ec4bb097e1f0a74dc38b009a09d274ccb530c022d1a74bcb5d0e322b5274acca701023a4e23c86f29d230c2c187820e9d1f0ad473b874a9c1b39dc3a44c1d8e421bb2531c0a10a8e1d4416d82b694bf1c646ea4a5b8a96151c2254a578a961292434c6bd10d1294e2038804948f291c527cb6b0eaa2d72525c1cb02e1291e5b58a3f16b920464088a8a948734dc3aa86da947f1adc36d4a3b813a19ea33cc03500660d7233bc679013e19da51bc09b012e19ea519c7a70f5e1d22517c1cf0235016e057805a945716a40d085a293c71a4431689e2944f0b543a54a25928218044cf49d9803e276250dc07d02e1284e37989af841626ba501c21f17cd278e2f4863105b602024ecc0f713970d741ad82e3047d26fe0d5884293730c9c1bc821f068d0b6e3a482db0ea126de0f18385085d26be16b823c934f08745ef49a58e163072012c9ff0049268e4fd89a49343286c4d1499f940e26824cdca17133d266650f899a9327284c4cc498793ee264a4bdc9ef130d258e4f3897a92c3283c4b1495f941625824a9c9eb12bd251e4f989529283280c4a3493d93c62502470c9e11279010e01880428073276c01c40a3804e238202dc03100b5015e018805680b300c402c4051814e0142027c0a7009d014e053805280a300ec028404f8076013a029c03b00a5007600e80a28037006c05140198032028a012ca430049269651f80249347297c01249a1949600924cfca5b0049266e53180249333295c0124993947600924c3ca33004925ee515802492c7294c0124961949e00924afca2f0049254e51b8024928f291c0124941944e009249eca250049026604c8024812f025c012404980920092023c0470049010e0218024807300e401248e193b2009204dc09b00490116022802480db2384036401191c20042442c8e1110921664708858811f) (ReplayFast.packedGroup 6 0x29bc4f78ae115c63abc3eb89a91846200c64a878b1ec61fd43f98e1712fa0b6416f87c10f8a1c842b78ae50a7a1e343a68ae69f1f038406b8f739a4e114c4094eab8d761ae440948e98cb23d6a249ce2309262d4c5a88a07150e2b244748b1d0c5e38945a7864d1d553bf63c68b4c91d32b245a98379078e101c5a78f8f1a5623a44e789d518de20b477e48e995922d4c5a7840706f20f1c7a18b49150a292440188050ef614ec1e387d71ee626d40d788e89f1f23244da8e8c9f1b15d42bb88129c4f210c5c18829102e349c7918452917322e469544939c4e124c7114eb581ca0374693883b173620d4124805104e1124e75a84929f1726e45ae4ef78ae22ce2249cad516de2a745308a1d064e17341c087d7135626d46148c81119e20b47a98ed3078e34ac1a4821301ba3e1c2498f5902ae0eaa249c3810fae26ac6408327153a298450e83c70692038c06e8d2b04263b4c7a989a91756100c2028f771672195c2b885b50b66043c2498ef69f0f21c443988171042183c2294eb59d6a3e1c7578ad09f1319645624f8786f23ad27c2c0a7015609d27c1c45d0e3616443e58be09eff0bcc17e826e9eef1f5c4d58c291eed22e63eb89a91846201432e865f100626ac6408f53119e30a4109802d064e3dfc4678c290436084c10f802d064e183c7918317107e2e0c49087950f320be445c843907520d142ca4f738b9a3dca7bfcf6f1efe15d42c88f81887224827bfc81b102e21cc41481571efb0be41d84f7b8fae26ac6148d0f0b323c7c22f8d268ff31fe42f983c502960eaa7bcc8431706349c791845f0b313dde42188291706349c79184531ede205a7b9c7d7135632047a988cf064e1fd43f983c50bf60eac1d48c691edf15dc06e8d0e88a715d422985909d6b0f1c75a8f6f0cb23ddc7b98e049eef173475a8f6f0cbe197432c84071ed6200c10d8f771ee723244da8f729eef084c1e38407064e17347a9834901ba3dd446888e707560ea4214815705f202a443988a3107a0a843c68a509eeb31bc7b9c7d716693dc62c8844d0de53dbe2e68f6b14a53db664186869ed7273c4618ed31ea60c9c60289d5105a27344678c6f080e0f1c7ac842707560ea47028349063209b40fc80dd0fa6055c52c887110e6205c4518f5d05413ad619385cd14d228b45688407078e3ad43eb8803100a26ac32f865d1902233c7a9834907560ea406e8c689ed303742ca4f67939e294a7b2c45d0dc53d8e3bd8b2e97d3055c5f482a09ec31adc5994f5f88ba16627aec5750d8623b27aac2ab0e953ad64ea882d139a233c4e788c3078e101c5168a690b9a38147ac8f551d693d6e2b885b49eb30f1c7abc1db08513d561e783270586101c1d44eb5939e230c7a989d5105a27344678327080e0f1c75a842707560d2404688b18176055c43988b106393c2e3098f0a9ea70c9c1e88ef181ca0d2275ac9d5105a273446789cf11860c9c20383c707560ea41a484270176055c1768eb49c4f388c7138ef116e13d4600e8019008d3d3e1a4817d07553d3602682729e971cf428287429de32b4c5b685cd1de13d26633889f05420ebc05d81569e8f1dd43794f35809a12da778c381080e3bbc64a8b369c4f0e647138a1f153e2b545948b6f0c5e0e043fb87f31c4a0f141738f4316ba1dc479a83f69c4f389c7788b249e8b1adc3ab873c9dcb1adc3ca8ee49de32b0c1c08a3d14f23bc432f865d1e7f1f5c79ec9ab136a3204467882d1e730c9c20383c71e71389e79e83791e7a18bc3fb87f305ce0f1449383991e7e294c3268e270be617c40398095152e2dcc7a185ab15161dc46684f43843e1c645f68e049e83087c3714f3f8b9a3bba79ecad11e0618bc4938a6b1c4a19345294eef93aa20b44e688cf139e230c1938407078e3bba79dc06d129a1882634c2f918d13ce61a483ab084e3a2c21480bb02f60c640748853105138963fb8e250fe53bc619385cd080e0f1c1bc8ef110093cde5c587f49e6b06540cf85f70b563cce2a38cd09e63246c2ad4d0f9a1e1f5a797c6690cce3c44362881317061034796c79510053cae1c08573150a28145248327043e1c643ea89ab185232044908f2106961ae435d80e501ba2e6c6938f298c0a3af2793c8d513a93c9622685949e47184c30788149e430e04769c3271da516361a584418f96163436f43178426086c6a842d38882273447a89d519fa1b1426984d70e62204c5cd8d2717060f3c10d831705a53c7e2ba857717353c763078efe976715cc2fe8bb29e37160c40b4df7880e0e1c6fb4efd9dfa1f5278cc76500da263278bc2a11146215278aca8d14a22e7a789c71d16193c463618f0f8b022482786c24b04922e12785c1e10d113c2642188f69e0f1e34782cdf90fa93c0e4e78c6f1d6d3c062ff8eff8ab21a1a77ec26d084d3bee3bd87be9da70f3c768c21b068d094613a827303ee094267bc77119ee38743f94cf78f0e1fd417182d90de61d2c3a784710a9233da762c90f1a4d3ac61a483c50ff9388e7528e230d923ac47628b27168a2d445758a5d14322cdc5b885fd064e294c2b889cf13a624a461f8ed111d93b163648ea51d8a2dbc5a98a1d14c22b5459c8b29168e3b4c5764ec59d4a3b1459a8ac51d562b72762cea51d8a2af45748a53139e31bc771c3870fad3b167528ee31df60c9c77e857b1d8a2d347768b4a9dfb)) (q (ReplayFast.packedGroup 6 0x349c4368407117200140ab8fef878e0eaa45cc3811dce26ac64088b89fdb084c1a54f758ee21bca69ac32707a234d2711cf7515a22b0c5298a2d13d229a4193865f0cba101c4018eaf078e3dbc3eb89ab185232044678d2b1ea60ea40fc82c305f2388a7f5c9b1177e1c127baca530cbe19747ba8f3f94f228f459283811e7d3dd62038f75015a02a454a868f19123b9a7bacfeb0cb20de47ba4feb8cb23fac7f48b349fd7239c46886590cba197c2e68327078e0de421383ab06323fac52c8b8318ce055c7cd8c2b1f313fae2e68f6f02ae21cc520883c9fd30e043eb8bc11ea53e7e1c08f9e9fcf0f543f282c507513f96207840d17053f863b089a69fbf101c7e5400980123f844e78c6f15d22af47ef87d29fc300247f08aec9fc70ea41d6832f02ad3f865708a530cb22b727efc71315c9144e289856e9f970f347cec1e308513a665378019003a006c4bd4c358fae124e4d58c4318a500262498009186a2b547468e991f3930d60048493186a0de47e54e578c22395a7e5c00909263f2c61acac9158e101c61a4fcb8012124c7e5840716762d3c7ef89bb18463a944024fdf87a60c9c68487d7135626a44678c23075617444024935939e124449a4fcb8012124c2038c3514022a047e58fdd8fae2d0a7edc19d02913e9638486ee986b18043298d09199a201227fc4ff0d0d00260048ad5186a3a361c08b6e986b3a340048ad516a617342498fdb0e722dba060c1b10182055a39ccc351b9a0f4c193834901a63b4c5948f4316ba1ce454e8a1d0bf6185468585ab1076234423b885307561f5c58b8fa5017626cc0d881a901d231dc026812c9fb73a340048ad516a6124c3638b6e9fb306dc0d6812c9faf06ec32b8b829fab1ad438786de8d8f34341e98d091cd61f942fd8615186a0f4c5948f4316ba0c9c68588d1153a298450e8e051da60d24109883b107e034c42988a50b56113423b87d7162e26ac4d8871d19c21b1c0748fad009a12cc21f843d12411b1e05d80bf075e248417b8fba80133a342e6849300122b2420383790d8e2d3a7e9cc6702ad302e46188d08d8f2a14502832707a61b1c60589bb119a308c1d581b51009302e19383d31a121f942888c0b1a163f3c468818107553f3e30e882112951b1e68683d31e862a1450283271a121f9468588d10d8e062c7e6cc3506911b1e288832707a618744a2894d129621b40368ed3058a1d7445f88c9075e26d40ab87d50016003406487130d8e22f2004ce8d0b9a0c9c24983d3080e002453489e91f9a3e2440289cf139a230c6378c43119e342473587e507560ea430a82c51076214c4478ad107063f3c3e94fd18036254a7e7c2c51fa203a41a681f91f9d3f4600580bb069a3f3e36a82249f9b27a4534832707a61ce47c48805139e27344618c43119e38141a48d0907560ea416181f90176185441d883f1042223c4528873044a055c6aa8089054100261bc80089f6702ec0744f4f8036266a004c739001122de46783aa8e730c9c1e98f4e8013173419383d31f6627044dd8865118623346118c051c0a3b4c1a483ab075232544018805042602ec17c865f02ae21c4439885310be228c074811105421ce447688b700123f3c05480a702593ece2e6832707a634243f285fb0c2a302c7d98fcd100a273c4e689d310ca230c4678dd1180a0d241d58815104202ec7d2891d10aa022c0d881a901d21a34096804d0ab53f3632c89fd1f963f343eb8a589e9f39ac4e089bb118623347a74fcf8cba197c19383d31f9a27044dd88c3119a308c1a483ab0752200c06a8c689f9b197432f832707a634243f286151816205441f8b8313163f3440189cf139a230c4678fa507553f3619383d30f2a0be41d4876311a2230c5014c0b864e302a76ecedd01d13f2e19383d3135626a46218c81119e308c6848e6b0756201430a865f1f493bfe30a8efe9f9316e42d980c5021d3f1e5bf87e49f8b02e42bf85b49f87002c0744fc18f1a2d827dfc5570d193ef632c8b349f771ccc1504fb9805600a4411812a9f6f11dc37a4fb58b4e2c927d9c32707a62a5453c8f431512029c05687d7135626c46408ce10692034c2d5844d08ee29d438e84b69f63231c63b812a9f5f11dc2d14fad9c0a3b4c7d5c21317293ea62bf80c10b693e9e23885a29f4b0c9c7698349104202ec7d1c87302ad3e7e61a8f209d1b124c7468b5315aa0de47cf4fa1835a1a227cfc6111f3b34244e08c6f1edb1f5c5b74e8d8926101c7b68e8c98173b4c1628c0b117d3a36564832707a62d3c1c08e8d135626a462188cf18461f941d488030ea61cbc148878b0e962d327b6c32707a6184468489bb119a308c1d583a91006201417c865d0cbe3e242e68f6c9f370c9c7a9834901ba055a7b6c6111a1227044618929064e0f4c6248f6d0702296454a8b8318ce3e640ab80e5069a164c1098f8c9f3315dc06e85929edb184468489c1125231244e28dd11376308c63788c3064e0f4c3eb8e051ea63b4c1a48a59152a084c06e8f6c98c319ac6304f738a7216ca655c66b195632a27b6ce231ec719747b64e2390863dcc5c144939c46124c5768f6315d13e5e22f8b9e9f2b0cbc5cd4f9381c204ba7c8c7f70fea1e1c4be4f6395d62b8455e8399080e3d8c38c87d31352308c64a8adc81b7210c5c18f231f1a343c2c8845f08ae349c06d88129ec7) (q (ReplayFast.packedGroup 6 0x15c42da8d870fad40a661f85b6a04b23444e79024a04f19ac59a502587521cbc4015023937623ac2ef502191aa271a80fc595203b30c44774d0786f6341a80dc571158512e625c844508f9406631285a6997732ec33750179b3a30fc7ce5015889a034c2ca5013976a22ea808c0d30b7e169a625c7851895403e7c2821f1511402e22c84b08d231a44805500d806600dc4fd86390b591a4605880b50d221aca805c0b1016a1ac2804c041007a16da7f4c06d123d2e765ce8d269f3f16f43128fae9f3b12447cdc6ff0f9616ca7c5c3851fbd3e1e30b8f7187ae1f9a7a4c95b1b4e3bfc6934f2b88a2204a77bc2f305fa09ca773c2cf0fc93b863ae87e49da717ec6bf4dcd865e0eaa6d9c3851b27078c2164ccb8d8209243804739888e145423e40098012332a21fc4071f390026002843f00111b1e6d9868a887f2b545b783811b9a2d4c1c082d30c021b1c39c4317892212c206cc1e301d100260028ad516de3b9c4d58c811f1600145b88b5315aa2dbc06c8ee7136a20b44d58c8118522ca47cf838100120f1c6958317087d155677b8b28887f2ca4108877b1dee3dc218bca9d14c228743418f230852100c7eb8b38801300145a98ad516de3b9c4d98dd11356233c6408c2913522ca454e8a61143a00243bd843f0bf61a2434381db064e0e041e3834901ba3fa47cf8d2b04263e1c1088316887f2ca450e832707020f1c1a480dd1fd22a747cf8a611a56084c7c382110ef60e643fd8e171b262dac21f86890d0e076c18bcf711a56084c1e38fe91f3e0e041938573062e3e6c2aa83ab08063dda6c9c6f30dde1e9c3908b7b08f5342e2b98590887f183c2c5883b117a1b0c40b40d9800a2b545b7838116e200241e38f4316ba1f5c4d58c81087e342c55d864d078e0c9c1c08c810692034c695821304223c84467877b0b0e2a7c54e8a61143a2d4c50f83991d4a2ce42e6862f1e5617c42f985ab0ff617042678515029606542268b1701020b646c98b6b07563b4c20180d91fae204c244857d0d8622d26c9ca9f143e2e8c3d38d929da7052c32d83990756100c7eb88511e9203a439580b719a2027c0b84d0b878e0c9c56a8b6f07020d240698399023a1934752862f1e563fe42d5443f800a2d4c56a8b6f16e2161c5308a1d1da6342c5a38b39078e0e041938ced0af626ac4d488bd190223d45d58d2b06923fdc2d982131f8a10fc7704d0b878e0e041938d0b12b62aec2c38a61143a2d4c59c8ced135626a46408bab1a560d2410980d31f8a3eec2e08b171dd603a44278b9b200f12247ff4eeb83c2062c3444ed387020f1c7a18b5d153a298450e83271a46362c0f18f9f135626c44d489b3136a32046708bab18ee37444168d2b069234d43468429136e034c06a850908061014136826b1dd63eb4769812d0b0221745c18e1902213cee17882729dd717ec2c38a9d143a3cec28685090b563cd47754fbb8c5e169a102c2051f75401646183489bc315c46f04c9d993a3422801c37f1a0d400664e834898431e5c2478c2119513ffe2be85b29ffb1d8440a4ff1828a051c0cc81ee9ed715c42d94f3991d6255a769c37f1a6a3b4c40a4f2f9fe217c2002c009000a1f7c4064f1788ee3c0e3908edb8ed21bb2169c6111b99001600289cf18de0b4c76d8ac89d871c4c5a542d3800a3c0c568837905a522e637989af0e9d0e7e0728d7a85a70e7c00480051e062c9454a8a59142a2db456889cd11ea273c46183271ea63b0c45c8b430ae617f449085df0bc2133c0a9815105a63ae45b38b590ee21d3c3a489af0f4e1bba761c005073e3c0c5928ad10b9a3daa1cfc0051d860e7c5688b431e5e2d841bc8a9514b2161c4ea882d139a233c4e78d9d11860c9c7698407078e3d6479c83ab0752109c7028349011a05340a9821304da097c07488691e2d3fde3018ff69ff72d9c35b8b589e5f27544168eef880e215e1e38e8a873f00144e78c6f1d86348c2c3839f158e275441689cd119e273c46183271d5e101c1e38d2b07560ea42138349058e05340a982ed063a03a442b88b2873f0e7c0024ec38b9a161c0028ec315a20de4777439f939e31bc7734005800a0e7c5a78a531d4a2b243268b510c5e17cc0a583271dce26ac4678f2e9ff311dc2e54ff7829a17827fac5e10a06179a1cfc39f14a53fce02684b29fe3072c2fb4f898d1a14243444f7d899e1d2279ec193019a04021cfc39f1f793cbe2038fee9e5718bc49385a30b4e17cc2f880d3032603340b884470a2a0d2404f8091078a13dc5c587fa873f001432c8f8914fa0e7a1e8c32707a10e7e32c8a4107023b9c32e865f0b0e3cf2002c00516a22d3c5298b1d15922a145028a49064e3fc459d86670cd23cac5a48fe91f3e3b9c1cf89ab0c0a174446788151fca2e0c7be8802873f15cc5648381150a281452483271dce3dbc4d58c29190223d449085911e5e11345a687710de608444d78e050e9e1d2c267878b0bca0e7c4014ff195920e0458e8a85149217347f48ee7135632044678407100631ac1e38c689c471aec35c8511172931a6193834907560ea406e81b518d100160028a531173194c5228a81158e2c6c5a1840711710016711800514a539863b887fa87a30f4473040058cb200145624f3f8a222052002c65d0cbe3cfc32c8b3514fa183c309865f0b9a0c9c1c08f9f1dce26ac64088cf180e) (ReplayFast.packedGroup 6 0x43ae019803521d644d28a6c78b0e9545262c588bd017a07ec43d50eba26e005c00a801313361c243ee89b119c231444d58c81185231f48618a0b026a27ec4ed802721d627ac39389f712c2117435a86db17c20b3c10c90f301ba038c07291490a16144422984b71736452e418804ea29327844ed8027102a349c41991479736013c24584b2a1e7320461489e113b6009c2ca85990f9e3c7c2888ef11a4d43ae38490c3141627844ed8017002a009c009821f173a25846d58fd508be115c863832b06522e6c40b8eb5069e0f641ed883a9d6b430c505845708be087c4f089db004e038c8758eb5059609d2863d0c31416087c4f089db004e0d2c76880e31d692e768618a0b043e27844ed802708ba2f847c18f410f961f3435d86b90a2216547788ed11739429630890f30f9e346a4f3c0330062196468e88e90d1242944f34135802e004c00a81351342005c00a8013133644dc3eb89ab1886005400980170cf225ec8638d08a28b102c5cf4135826a00dc01986390b550b4e3318804826b005c0098015133604d44b1867912f600dc0198a0713fe0b4c4d090d91282193c2bcc5791b15450e1e28e2885a744dc16951418bf6342209ac135141d44fe2bd864f0b6904d600a8013002e19e44bd85872186282c03a803300622e4c4d58c43026a05240a2903f038217ec0f7900d227b34244d04135a186282c5c989a9175626c45df89ab19021ad438580150026005c33c897b226e27844ed80330062009c2df85c1140e27dc4ff84911c261bfc12382fd026a04fc08384891c4216dc327865b0cae15fc4a0882921b2205c4d083dd225504d603a813503de070c1ba513b8c22359a89bd137142d44e638c87d2a26f0ddc019803506fa44d61ae89eea26715c42db51318be2153c3a4512f835a06bc40250ed9a1a2e22861d0c3142d436e62188e4a187005c00a801321b6254c86190ed006e00cc01a86f30ea61dec4d087d51356310c3f28b89078a0d7c4f7512d86562482861c3770702430a86dc0150026005c896897b06fa436a896c033006a449e1c7835ca1b7005c0098015006600d489383c506be25ec1ee89a10ef6436a893d1270ea6436a894c2fb225144ae10081f7068d44a61778426a24f005c00a801321b61dec74289a0a24b14ac2ae508193de00cc01a9080a2471a3c296855aa13b117484e8d18a24312442ad511f806600d488ec3ed06bd446e22b8590a23327844ed80270e061c0429c8b83102a117c7ea86db042a14447c68590a22f181c3f351158ae6181c2c951138dfa16ca768c3d91da144461ec8347058f0b1c213510f878a0ef2886c3db03c231b2885c6111a11442615983c2a20f223c11251058a6e1bfa881c6111b9544061ee8426a1ff0ae41e04fab84363eaa778c3db1de131b63eb8c6d085143f6335848d0b6543ee40589a09ae7202c6b950f991560c72711c9e113b6009c6b386e31c461b7a87bc80518d632ea87ac3dd205d43ce1ee80e30c22327664e8348a00340043f250f19f1a2e0a877c793108543b63898a0ea1d723dc418805101c61182874c75f1e82439e28687e2a1cb02ec0aa50e388b6142425850e18fae437e6c385b6a1bb0d1422050db806e00d43e8c7230de91b5e47787d1124230c446489ab0b2a0d2c36b87d8a1b300dc019862f0b55435e329880521ab178420090d382960ef246cc82111b1434661485730b2a1b44490500d8026005c00a89a30b7e4032867cc691f9d43364d58dc2a19710d426d50c99b120ef2169cd0d05a53e8632d8fa085a7281c00b801500260b4c68489a3218f17ec49350c5917a26a2861c67913dd43061bb82849eb310147ac50bf881e399285ec5730b2542ee2168185084d42e628385091acd42de85a8429030e060c6bd50b5831a06246bd50b384323e32858c221215f0f641a350ad85661d2a855c017002a004c2fd8611124e268a366cc430d9a1f8a854c58f06951b3661489210d9a16425f6cbed068d35d638c821f1aea1f52853c1d103960efa852c10703aa04fa851c1e30852239c6378d44a1433c7c4458222a13f1ae435d8b9aa13b1f2c2ca4fb19f620d2a84dc619172942660a48145038207ba84bc1e31a3a42566578688a1271c0c0858f0ca1230394847c45f08ae2e52846c8bd1375422e2a385f6a11307140f750878ec20f7c3f548478442211a842c7750ee60202841c0fd06b542061e2835ea0ff16dc6fdcdfb0e0541f624b8499170941ee1f983f501012f8e3fa87f307e60fd45f1507987de0fc470e80810a421fca83bc5b7124224ca83ac1670bed41ce4e087e4a0e31114252506f863a10ba836c3bd05b20f0a835c2f503fe0a7a834c2390ddd419e1ee8379043e418a832c3e103ba10ba831c9691186418636e905f8f9a0d1a82ec1c503d9416e2808460a027404c36d5059950e006c00c899ea0af1aec19488ec975308645d4505587c6414e3b087e4a0a31aec1948920a09f010440a904c98570d246158592a09b14dc825c1bb170512262be84890b6d412606a904786560d2262bc5a70b52068c62b50458e321f52821c01b003a0112820c66719513d0e1c08f42a07f00cc01b85aca07b11342d1503b815a029c25b8a74a073199c40050378ae6178281ac0cb020140ce40587f6a06340b41d4502f81c6348c5e0cbc1069140b60fc82c3054107f60fe8224a057))))) (q (q (q (ReplayFast.packedGroup 6 0xbf4131894121b226841ee90492256093c44a8899102615f42448bfb1a2206e404742638af634443318a1e806b005c00a80130bf618e489e403393fe005c00a801312a6430c50580370062098c50380330b0e15c44f9899b172626ac4d889a9136631f46708bab1ba2279c4b185c703c6456c4c380350b6638dc346403593fe098c5038659143d00ce0098017002a268c1318a0713fe254c03a91372186282c4f0802713362e4c4d589a9136626d463e8c4319022eac6e8882d0af2250486c89a1006604741c8897b043e36ac1ee875f0ec20d3c1a38e6b06563b72019c017002a004c4cd895300ea44dc4f089db006600d44b1839703c642ac347835f1b16314c29683c50cb2196c4db8429063221342084579802e0054009899b140e00dc019857b0c9e34444c38e090b8215e44b1426380ea430c5058017002a004c493894104c6268c4cd8b931356310c4f7897b072e40342df89a1228240fa4f7c017002a004c01b8033006a0d7c2d583c50bf618e43f389a084c7430c5058017002a004c4a9870f226e27cc1318bb513dd27ce8618a0b0e1e44dc62889ef93621f7450b4263a186282c4ff857b002e005400989530e1e1ad489b89e113b6009c4f389631c46087c10e821513de266c5c989ab136226a44d989b51852233c5df8bab18ee20b45fd8eb504c6384c38084971f1e35ec88a86090c0a268440a8d27223e2e0c5cd89f305fe0be48408ffd865e0ea27c7d0c314161c3c4f089db004e035c83e831905fe09cc093842c84c7430c5058215043a27844ed80270496098c5c1884322ba03847c786051029388e50b90c31416005c00a801312a63f5422b845f0e1e1ad44f3896313fe15ec89b89e113b6009c5c989ab136226a46148bbf17562fec75a8ffd0e02458c7118f7f1af62e0c30488149ffb27fc8618a0b172626a45d58eb50af6005c00a801312a61c3c35a89b1177e2fec4f089db004e3c3408487bd143d3ad60858eb49f2f054420281bc9c47035c070827104de047c7118eb58cca3d6a4f3d0c31416005c00a801312a61c3c35a8075226e0e444cd897b172635d410f89ab1faa2f8464090c6924f430c5058017002a004c4a9870f0d6a01d489b892713f6279c1c8899b12f62e4c6ba821f135626c463e8c8122a631447ea8be11d69279e4ff85712186282c2e6867f002e005400989530e1e1ad489b896313362e4c4d589b1135231f46148c5119c22efc5d58bfb22be3ff4380878b1f2e042c084916521d608545ef827104de1d4c08f83151c4635ec30d89e721f61f127cbd0c3141644dc00b80150026254c387899b172626c4628867f0b9a258c7fe916313fe1ad45df870122be15c44d48bab17f626d441689b318ee26ac6148c7d1eb645847cb81dd223245963cc8a1ea2c70c6c10e826e9f2f27fc8618a0b002e005400989530e1e44dc4f089db004e04a409680e101ae388c216826f05fe085483e4e23a186282c4f089db004e0c6c18c826b1f2e388a8b0c66d143d3ff68af89ff0ae2430c5058017002a004c4a9870f0d6a2e4c4d88bbf13522eac5fd89b5105a26cc63b8c51135630a463e9137049609248758f5b1ffa075c0dd812d04ca10b27fec24b049243ac2b890c314161c3c4f089db004e2e0c83e892301ae35ec2ca915d0252117c13181dd0c3e3ff45ef50eb93c2276c01390eaa2bf27fc2b890c31416005c00a801312a61c3c35a8b9313622efc4d48bab17f626ac63e89b3226e27844ed80270b6e384c37f810b0212092c7868b8308ae229c48886db0a0a1cb426f515da186282c2b8859508ae1c3c35a89e113b6009c095812f021604240ee8f0d04e209cc10e83192231456e387849108ba3fca493c625124d431e8a98eb58a1e115c75a8079218d454e8618a0b043e31f46408dab1faa0d3c1a582d107b6454a840c3c7210145662b684c4a2af0f848aac60d0fcd454e8618a0b13c2009c287845700f2349a8a8c6691009453e2038678a1d7042c729c10920f92e761f280df069d27ae3358ca88f7b15ec8a746798f1a200a09ac3150f8501e64ed802706560ca45cd40778aa6131a03ac07700ea01e433c83f702690d5e18a842680f301e409ac0150026005c01a803306ae25ec875899b2186282c09a89fb226e00dc01887d7143e27fc4b089ab136226a42b8870b185233845d587bd140e279c4f58987098e133424284a514ae170c2d9854512c6198c68e8e53128127ae8618a0b026a27ec89b8017002a004c4cd87d7135632046148c7d12c21c2c4ff90eb006200d45ce849113d6384c123828a93cf430c50585530ada27dc22e83168f7b04d44fd9137002e0054009899b0fae26cc6e889a9175626ac6218c2913fe15c44b08a1f006a00cc1ab897b21d600dc018910b0cb2279c4d085b31a2217ec24289870fee1fec3d984c680f343ac00b80150026266c09a89fb226e01dc03a8037006200d433c87d7143e27fc4b083ff135626a44d9857118522eac6e891510f161e344c9876b0e961d241d982b300f2202c503865911d216cc6888107090a261c1ba84c704b61ef41474079802a004c00b867912f643ac09a89fb00f21fcc3df85fb0a7a279c27a8629140d45468618a0b226e005c00a801313361f5c4d48c2313622efc35a870b21d600dc01886ff090a12444c384c70ada30b4503514f8cc616d289acc830ab9) (ReplayFast.packedGroup 6 0x45c65d58c23144602944ef85b30b721c0c7cd857f0afa0bf43cb8c95102e06dc414444988921a42038ca8b172626a45d589ab1852024404a8a870cf645bc2d3903d023a2e4c4d98dd11352308c4d58c7d18de1c2c35a8a23014a024c04889df012a1b6c36f8753059e45c45418071153630b46d3875f13d632543cc806d102a247c5c181b7225e38845b9c55b0d1901c603880730ff617cc5b983ed1e7945c65c989a91756308c4d5870b0d6a288c05289df0af60b4c3de8e3f124216cc17f810b021207ec83e516f8126024404a8a7b0ae216cc6e7844d07f616442fe85f1150541c632c8a23014a277c5c989ab135226cc6378c43184637446d387e3185a27ac64a87610ebe1e647d08b9e9b2b19646c549f394de129607e85a688931c2c3e9880b153612944d58c4318521c2c51180b5015e02944ef80950bf612ac3f186250ea61d5453d8a930ae2164c2c889f3089a11743c58a7708921312252c9a918461c2c4058a9b13d6365453789b5105a26cc63b8bab13622efc4d58c7d0d6a288c05a80b1014a277c355864d100a2004200840b08121e2c3c6883d10862a4c43084a514ee124471087031f92424c0838247187a29aa252c0b5015e02542528927899641c426644a58e161ad43648a23016a02bc05289df012a01cc39387af14d60e1c7f0916f089213142268b7b0dbe1b6c240875f0b4e349c06980fd14ce249c8324449894a11243a4516f8e161ad410a82490dbe384c2268dce9b2b36544058a9a9b2b0ccc4d48c231356310c05a80b1012201c403780950fbe0f745c48d091aaa0ffc3a985fb15261aac326867d100220143c58d950bde1d228b6c3ed077545ae0d08cf30042040a8b4c2b50e9d457e1ae8359033e457a8b3c35922cb0fa41f58080a2c30d741ac86ef0de2067c290915f85ce02028aec659100216cc29c849ca2b70ef41e181a305b20202849cbe517563e6c2d985b90f2e1f2c2be857f21253e6e5f28bab1f35454e47989d2a26f148c0d180809e37160478d4eab91ea177c81b88050a6a06cc05d817d05fe20f44148b8310e6205c7558155065a248288fc6530fa626ac4d489b31c7e376c47a8c231ba2117c22e9037100a3d8c34381b305fe390288cd0eb0c7e18f45c890fb87de1fd2765c5e70bbe06cc0c08ecaa1e721cc0aa50eb8fee1fcc1f88b90a1b32e2c1fa87f6a1a325a4461905f0dbd431e2b685bd0d5135263af8d48a1873bfc34386890aae06145cf50ab9a1a1f9c845c68318d942164018c6b225e0bcc5c15081805e00b4371507b93ca299441f507980da26343b1504b8d9e417a821d08b0be540fe0728f0b195e35ea48ac4dd122a21ca806ca670036007400c89629fff067c0804f91897e33ca689c45d1a252f8e2198ffe8027004c5f14f8f802641e27bfc01320f53dee00990429897004c6254f518026421279bc0131e6d315e0098c569c4b004c7124e9f80263e4274ac0131ea13a3e0098e9499ef004c67b4e7780263a3a729c0131d3d02660098098946f004c51b4e0d802638324f1c01313c5025e0098096808b004c022409b8026026a023c013008d012600980489c3b004c70e4ca78026329a31ec0130c7938ae0098e2a9c6f004c73b4e118026384267dc01319f533d60098cf49723004c5c8497d802625f25ecc01317b1020600980809747004c5d14b8b80262e2a5d2c0131749388e0d18197077d382633188009a5317040804cd98a2a13d25d4c3892145287e0ca8170942f18e46b54a0f85ae0ada505c52d2095281e336840b100d27fe32c868693f70f743f549f788be115c5d449f3935626c44d48c2918862efc61187e30fce2004401818905a21644287883f13161d8c366833d03761f3405e839b0dfe1c0429b820105f6023c43b49ef8e162582453cbfb092e137c45349e78d6a225442689e113cd21365ef89a71099279e7868b8304de0b2c40a49e184963dfc38049db821616d40d78128924f097c13587030e0204bc09582f30356394a44ac21d109b08545ca42638ae2165410f807908ae0d2c1a787cd065642d436e881705a220ea03cc21906520d2a03accd90b2900ce3318df680631d84013c3df0fc9004e0098a0e802f0c6c4db4015838e046a009c075226e430c5058017002a004c019825d07260e3c4cd896312f62e4c4d589b31852320463b803113f6038c01a80790696004c00b801500ea00cc1c7897b13360e4c4b1803113f6430c505913704ba2e4c4d58c29136631dc64080e3006a01e477890f518fa1c2c35a89e113b6009c10c8f7b04c643cc36d4263a186282c4f0802708be117440a88211066252c029812f03c6434430f407981c6430c50589e1004e1f3c2ca845f08ba115c03c88311a4e014c0ee812e806b0f64110834e8063430c5058017002a004c4cd8b9313522eac01a8a0704c6250401889f713fe15e624880378af6193c2d94031802e005400980250026005c00a8263128201d4019839312c600d450381e32186282c4cd8b93136637444d48bab006e00c42bd864f0b661a3424285531a51098e01a8a072186282c00b8015002601d4019899b172626ac621838f12f643644d090ab1a1100d68618a0b002e005400980750066266c5c989a9175626c45df89ab1902310c385838f12f60e4c4b1825d0d6a44dc4f089db004e00d481f89ff0b7a27dc2488e130dfe)) (q (ReplayFast.packedGroup 6 0x16fc53383890fae26a45d586990956024c04880951a9a2a0c2f88bb909e601cc49e4d4d8af6198c688407389222a5c3888053153601c453d8a9f089216fc53383890fae26c467089ab188619fc05289df012a01cc15a8bd70e9613d43a990610ed217343f183e107be2a2c8718fce8d23014c54d80b5016212ac3578d71153e01c453d85cd0d2229fc54b85bd14ee16fc533864d0cfe02cc05289df07121f5c4d589b11352310c6708c2310021e2c3e287c70ea61c243f187e507c20f7c7e785090a1a35342584d718122025405a80b11ae212ae0388a7b0c4a12aa8d2c8051ba706dc2da41598ae2376a038c053153605648d285c314fe29dc2b88dd31356310c8db8c29235e01c28dbc3e1236b186c3f340719ba629fc2b88a9f00e246dc8da4dd382b246942e18a771ba62a5a8dbca23014a26a46118c61108610244018799151d46d60ac91a50b8629dc53f8a9f152e01c40298a9b023a19fc05289df106221fc48d8d2703ca46cc1c3804f151e1c4424887d3136226a46708c23226a12d28d9c3df0fae3a144da82cb105a10ba8d7c61908b216428d2ca9f234a2a5a417c44d0b2d01c654f840b152e46bc40289cf187e2a3c53f8a9f02b215c40388d11105d46be54f866d14fd46b622e8dda9ee71b342314159952e299c1c4815894df32e44aa867082b329fc3eb89a90ae23dcc53f8a670fae26a45d58c230ae22a7c87a91ad0b0e29fc54f84490b92129c533857100a62a6c3eb89a9175643d453789b5105a26ac64081590c32186c51180b501660294049809113be025447c881507be3a1483082cb0ec20b3c2138a8b08121c8441487c3151e1e2c8d7871314d641a474c91b181c60d3a8d7c7cd13622efc4d58c290ae2288c4ef86ff0e02125c1008463102e02f42ca50f5821619b42da4a6f94fe1f5c4d4857114de3dce6308a9e9b7714ec7b94c619756308c6304a6f94fe299c0298a9b21ea29bc2b887d7135624844d48c2302b2186430d80a513be2a7c6dd83df102a45f4402866d235945f651180a50812102c5c14dbb8b0e29fc22485c91b76014c54d8a670fae26a461189b1177e26ac61481590c32186c2b88a23016a02cc05289df1d0a41843e1878b1006281c2048829170620543b08a8b20d21bb45358a8f089a1c4c66586bf0b2a035c40b41bd84660d7a0acd17d14fe15c45338053153602944ef8a97153e0e246a28d0f135626a44da80d701c230a46218c230b221f9c3f18c530a1e0b44410881510e605640de91ad951e288c05289eb1706469e2048799100506f6085866d225e102c0de517d953e29fc331857114ce45f45458a97144602944ef8d450712469a8bec0531536299c53f80b10b9a12ac05a8095012219f435586630ae2161c54b85c91a8a1c844d5917d18522a4c2c891ab8ed227ca8d3cd0f135626a46148c230b22200422b8eaaa34713cc8d150618ea6014c7428a9a9d5b29ac3e982390e120a3a6c0c3cd0fc920461ef842680a7202c029428989e617c2029d1a7016a02c405786910d5e19348d58753152e014c1bb838914ce170c2df8a7f14ee29ec2b8877b0ed62a2c144881108ba1c5c09f86e3020e36044b24053a35a29fc05a80b1234e1abc3fb8a97153e19340298a6f07da3ab45394053952e2a2c8d387f7078a46ac3a98691181e014c53d85bd14ee1c5c3ec89ab18fa32048d7906080a72a5c3eb8a970ae202d405891a70d5e19343488bab0b6a1fdc1e291ab0ea626ac63e805308ba1c5c37191af8ed60a22029c9b318ee26ac6408c290ae2288c05289df14ee170c533810901c634742ca834f00f2115c4fb821f1026061c4198053025d46b63bd91aba34e1fca8d4ca93135626a44228c23100625742008a7307760a4439e86bd151d469e31484aaa34b112453f51a3856a24f28d0c8051002349c204840b21dd32b61c1902f01c632b28cfc0ef027d46761658426a3370e3c14251998fa62f0c36f51978ed635aa8cac62f0955464e0eb8428a32317ec629518f89261f4a8c6c16f0781462e6148ce6a3131d5436e518790a6039a8c2c0b1015e0ddc08a813ea307342474c51818ebe1f8a8bfc60b0fc539ce6408c4307ca39cc1a74b818c222e028bec5730c0e26ac4d48c4311ea308c3f185df0e5a20028bdcded0fc53fa67f4855aa2f324742ad51778c0e1f8a8bacbbf13a230b28b9c5711bfd45c61e2834ea1b7436c214516f82de17da838cbab1a2134163088d04a07b16fc5334fed8af63b041694ddf88922a7a6e7c3291fd9300e40d833093e711343764449951e01c605a80af1b9e27cc81e89b113522efc5d58071052629dc6018a7b0ae216cc242872109950a4e5d58c23144602d405980a513be124468885b91f361f2c2bf857d0f161e343cb88050e062a4c0db87691e1a377c3e14071951601c422485fb05262a1c8388a9aa07b373c3e949f39b9e1f4c4f989a89b9f02d405780950e121c444938a7693e72f946118659150e024404980950cc62a0c058864d016a1aac3128a7b0ae218a454d85fb0cd619b451180a513be1f4c6ed89ab089a30a46218dcf0b261f8c3f381890a1e0b4440a8b830f321c1417d880280e32a2c2248a870cb22a2c2248a87172626a45d589b1177e26ac6148c7d012a024433d870b00e2299c8b786b5207a1b7c4f98a870d6a086410f8a6b22e2124453b87271be5) (ReplayFast.packedGroup 6 0x3a6a507c6bd1a7d282e3878fe0927b02b4505486b808241322e3c43520b5081616282048a7f082c5074293899214fc26640b580a6006c00c801d12c100560678014816703c406840af80a6323204ac01b1d29024e3088091988e1f72038cb2716e223a459b4053852629dc0388a8b0e42014a037c23d0de5014e04a8093012202bc74c9185152e1f5c4d48c2300a62a1c05a80b300de1f0c3c591e9153d1126435892e8163320470240af852629dc0388a8b015e08cc3908a8e815f02bc1498a7700e22a2c49e846b0b8d02be54b844914f629ac1c58a6706ee02c40578115233d29ee2248377052629dc0388a8b016602bc11c8725051d1126224807115160a4c53b84770b8f01bc0388a8b0526307453b444980e22a2c1498a770e4229fc54b8a7b00a62a1c1498a77016a02c405787d70ae226ac4d48c2917562a7c224865911d2171c2d98107072212142639015027d2a3e03891e515150a4e54b8a7f0526014c543806f016a02cc54f880d0f8a1f243c58709214929ce49c8b8285272a7c0298a87152e01bc25391eb0fa626a46118293151e1fec1f68a73080e325453f4a8f952e014c53f919523cd0a4e54b91eb0126024404a8e9906fa2a3c1498a7ea3d701c45458a9700a62a1c03780b50166024c04880950e121c743e18a6b0f1641a474c837d0fae26a461191e99002196453f51e78b8a1122696c1db1a59479603786eea3bb1f9c34482d123a344bc8614ead9852359a6f1c347069e371e19580e89b7b01341c282748527014c5438071151619643ee89b113522efc1494a9b8b722fe464a4101803e0402037c07115161d4c3bd806f153520ae3088dc680df378c03789c118de36f2037c053150e01bc4154de380a62a1c6f1806f14f618443f1837700e22a2c05980af138231bc54b83871d59378e6f180950126024474c918586fa2a5a6f1ca97012a024c0488e9900a62a1c0378a7b0c221f5c4fdc9ab188627ea037c06f152d3436412893280df01bc5338095012602446f191dc95271974654406f80e22a2c0378a9323a208b449e80f1230a34328e8d1e506ee34366868095012602446f191d08d0312c43408d10a3cb2a4c0388a8b016602bc391828ea3c703f46f3c39506b9378e0388a8b152608e46f18a8f1bce1f4c4d58c430fca47361e28df3871e0d626f1c07115162a4c11c8de30b3e0d741af8377078a3a126f1c07115162a4c11c87230de101be0388a8b08e22a4c0298de30b4616ac037823901fa1bc439285ca80df01c454584711bc616ac2d18021151e024c048806f012a3a6408085c114ee1c448e64de380e22a2c2388a9323c61c943788df30b82299c6f191e523c347844e051e58bf627ea8f1c5fb151e29dc38887daa3c331bc69151df87a61f928eece991a46476e4d58f0398862e22549ca6b15262a3c3898a9695272a5c5478053150e01c45458a7f153e19643e989b113522efc6118293185a29dc3c684771e062a4a038c071153d341635a8d04a3b3082c11f51d787da1fea46cc8d907cd47562e085a6a3a703f42d551d197123a628e7c2b50e9547361ee89bd937a1f4a833c3dd20ce41ca72dcc2918fa396a8e5c3950b8203f474051c983c60f748e3c429085e0bc418e4e5b9cb616428e2c8f50bbd470e35d81f70db9470606985aa9a6734cc12751bf8f32458e40182fb21c537a66f487d2a24331f436d4a23804204024efcdbf100520ae6ae8a7a814b32041a7407180a62a1c54b8a8f0e161f4c4d98dd113522eac61189b118a220ac3c5878d152601c43cc87971446029453f8659089246fc4ef868d224204742e584a70ab6246c8b18842a243014c5438a7f0cb22a5c547870b0fa626cc6e8882b0f2e1e643c5878d152601c44d88c5113522eac22491bf13be1a34611912122c7102c64a5121944602944148cb910be247c8908fc893bf1c2c0298a87144602944ef81e103c6076c414884310be349c7e486fd092229dc3938a6b070e458a8dfc70b0fa626cc6e889a91756014c5438a23014a3e240f181db14ce20a442f8fc9092229dc2e08a7b0ae2183c8dec45f1bb546ee16582d1085d46e6288850b0d1d46a6164831c9f7f19747df51a38d6e35da415d1a310562a5a8d1c053150e2a5c8528a7ea2fb02e41a450e38d6a1c02852c6591be941861bd90a49ae31d5435b8d550dba35be1e2821106b1357e104823e80e7273c61f8f5a80e3014c05a80b30f8e1f0c3b5880c80a72a5c0388a7b00a629dc2de8d5e80a72a7c54b8d6f00a62a6c0398a73079a01c453d867f014a277c2038d7114fd377e0c384289ae311242df8c6d1d0a1f5c53381dd135626a44da8c43184620b462982d3084e14441658fce80e701cc54f4d6f80e235bc53d4073952e01cc53f46918c9a12ae608880080e71a440298a9b00e612ac0388a7b0cfe288c05280930122025422485bf0d32299c1c487d7135626a44d989b51886308c63b882d1002200c503866b0cc61004204917d10862a0c49188ab0be22ee46b88ddf0fce144430e806720ca062c0c3903d974e0c726efc0a513be0f141f083df077620543ad91a3152535c60388a7b09561a4434c8bb90be2014c54d89a91846200c20085bf14ce0e2474283c52352468c1dd4d5f9bbe29fa039ca9f00e6357c5494d6f871240f46b7407394fe1e2c5478691152e01c453d8a9f0892))) (q (q (ReplayFast.packedGroup 6 0x4806123825516ca2b5492b920122714b5e5768b5304aa2d9456a871307020f740494c7f870631fa96ac24b25a71e443804f9380363e4a968c45d18fa30a46a58ed197c23e642cc8ed10b214b3e8218cd10bed3f362d580d31f994b363178e9f0fe61dc46258195033e4b2e82185f719a216aa964c7c50f7e0c0416a872306494b1e391924691bf0cbc45e441191be104276fc14d1dbd4b160e583c31cf60b6415c502187a6477c81083aaa58721b40aa52c19166471a95fc25706e904c62d581310b454af634c86950b454aee2798748a5730f7421452b78726016c0a052b583c62d4a959c3050f894ac626785dea4f71fcc93d90329f27006400e89988f8f07747c942e18f8e1efc1708324a55f223c41d52ad878a306a955c4f3245947be8f783baa553007400c801b0049044605c8110a24b12cc89284b6a54f0204952c4790b454a8e6218e48a5430e2c02687dd18f204aa94fc5bf0c6e169a94ec23306b91a9e02d8145027e1a9c2e252238cea488a877c7a106421f0a648cc910d1542e63ca90eea01742e4805529b8f1a1af454350df8ae2437c3e9529981f20d6a94bc3ed23ae0d6c07c8b909baf196430892970fce375c3eb89a91366308c6e88dad1929375e32c84190846375c64a52978c2219644e089bb138a31bc6118dd10fae325420f8688a52b181c2f2529381024a463dc87af05d14a3e2b985fd1a1d4a362f985f102ce4a2e27580809e7f0f7447389c1139e44042148b891a120b2c84281871e7d39d61f78e74a2bf0e3c8af528987122ad282ec6b320ba1aa2943ccfb24f64a163fa87f30c823dfa941c3b1075a0cb419783d707aa2e52940c78d1be221a293fc22b06b149f63fb87f324f71e047bf4c4f93721ad462752798f9a0ea293bc2b1003549d63db86aca4e70f040e48172a4e3104c00d526f91060792936c7fb24d70fc4934c3ef0101499e3fb87f307e2312a932c4d3173d3a4e6258e92a4c70fbc70e5119901644625e6c6b71aaa1d545e65261870e2b1267fc80318d633fa92fcae516422b3455991cb161d4676168919c858f0b341635229877248a292ec79f0f42006292dc7490e9e0c2c3cf8fd0a4b3495c565871316a9495e3858719159944de5ad871915a5014e0299136a2b7014c8ad515f80a6457a8b3c05322cd44660299118a1d7014c875516180a64582009c05300253e3e0298f8e9eff014c7bf4c4b80a6312a7a8c0531ea13cde0298f3698af014c62b4e2580a6389274fc0531d3d3a3e0298e8e99ef014c67b4e7780a639da729c0531ca538360298e0c8037014c00d401980a6006200ec053003938760298e1c994f014c653463d80a618f2715c0531c5538de0298e3692ef014c4bb4cfb80a633ea67ac05319e92e460298b9092fb014c4be4bd980a62f6202bc05300ad016602980588103014c0404ba380a62e8a5c5c05317152e960298ba4a4ab15c486287d6a4a71c2c1108bdf05a20d1a928c6b50e161b6a927c0530c6218b4040524d8336420a921c39101fa490a8c4c6b72311090e1718242a4970dec8244f4f80a600747a75249902620541948a6aa48f014c11c90690de214848af524598220b4a8b2c05322c9490e841835d24830b8c0d183fca47f2144440523d8c22380291dc05317161d2a91cc053010225f491bc4e70be13f46029801d1fa148d60298f7f0ef638b273dc1d11cf548ce2478557096948c62d385ab0b7a11f231bc0530c6e18ec040522f900e367c871522d8e9e1d2418582b6a457014c00d8019003a251a914c309056d436602990d90fe5489e02984771f5e1bb43788a2b0a460b940405225804613bc15c522380a613ac040862b244305842f9511f8e1617f42b9911e9e2b071c78a521f84220ba290ec6b51a31486e0cc81eca427074490952198e2e117425852178312205290ac6b71aaa1d5470087950dba35240c682cd104220544a58b830cbe19a430e5213839217ca908c1670781483e156874aa41b1c2c572520b86460a32904c7270995481e3c68ae69a0b1c9c68252058b7a15b435550e58bca177c0da90e4a40703d40685201983e438a8ffc7270f9147f614882e8a3f7091c87151f98d6e2df28fbc9c11252359a8fac1cd01a13fa63088659175e15c44e789cd13a624a461f8c431ba2359c6bd85b30fc61f9c4ff845f031212643b08fe88a2714f428941138226025a8f9c2d5064947c60638154a3df0a4439e51ed92ba33346c0504d88ba41328f5c921139a20226dbcdb71c0147a617183baa3cf080c15051e59a4e227414f519f8cda20140db85baa32b12443c6898ea30b3604852cccd14a5425661188eb100a20042ef82ff0a6a33fa83ec6070b21416e22e8491209b1c344c7502f8a2e13da80ad08d0fc53f8657c821f157d3dee03d864a9e2b033c0b84f0d80a600647bd4e579cae2c743038b3a9da315d410c8b969d37196c5454e9587f617e42f881970a3e192a6eac1e3212a346a6bac19f07fd34fe029801b003a00644d044c98992132c28d84809a0b0154146430f861e02560298094991b1c346824a9f870640ba002c3330009297e1c38a5e94871cac52148478eb2211a54bc0530326020244ac02d112927de01689f6951f010483e4a8b807e3c32543c7111bfd29fe1c08d7494f7283478a4a7787123752535c3791da1269e38789a694c7153c5314a678e3a) (ReplayFast.packedGroup 6 0x1af47608678a6f32ca45818b6b16722d945768b6f064e0df435e9254980f301c4f8537782820e5a0a4c149015e4b3c0b793730be20ed43fd870926e94d369a689cea6eb1934200844d26cd4dce668844701354dc620b936f814219ea7f0cfe115ad4dae9b585f4a40f481c572536d96b22d9c5b68b13232b2cd45b0875523294dae35085a6a6d32d745b88b39162e293c5b2898f8922263a9b3d2df100a4a4e4e7896918de4a4a9b0d3610b4d05260a49213082e0c44182935f014219ec9b19365a59e1a8480c53638d2e1a643e253618d424b3a9a4d34914a54d7e0508cd10be10c5e4b68bb5121a26c43ec8b13166a0c5c5b0535d96d24d6e3c68b62a6b34cec9805347872a0d6a99dc4bd0a3615ba0a4c14907f64d1c99d5357966a1e348b9535396ba2dac35b9308a6774cec1fd93370802113438493530c9a384400e80191e9e11fc3938d93070e3f429a9c3fb0be14d063e98bc314854cee20981489b274cec9aa8805139e31bc3ea8d92829305241fd9337082d3846326867325be20144e789cd18de310c3e98b2516b22d9c5b6923d169d286e50f87fa829302741fd81490be20c1418880a126a21f14405867a82930fec05785f7029217c2350c0cd2665052604e8a1b098212fc182831126a211343e287270e1210049a1864d26a649b44069341100a1a8410889cf18de1f541bb8149028e272c0668e108293033c08d933302914d565238b70a6a74d0c69b8eaf25f21f544d589a918fa3204611880306da4c5c5808aeb13722b4a50dc47f0906008450d5351897a146c24152718a361f121b1c07d00fe0ff2057c0af06c6484c938534f87ba2b8a186c22f05d102be1b1921300360c3437480af00360c24107430da68a0c329a6c9690dbd4d267798f8a861b0274186801f269212fc2d39333259d4d2604e8023003e11f403e8171259d4cd6182831126010c361b18023266a4d24374830d003605b40e885f519a213ac98d430d861a4d2e157820ea6934cd41b183fb0be2074493853478ff60ed42fb526d96e22d749369339a2722b5299ad3390e424cd29a2c31106121d2a99ac02309020fec03e9334a67b34dc9a1919926794d0e6528b6ea68334dc3268709267a1b7c4b28bb5184626c4402933f95aa44e45b7533da1462d7299dc965176a308c4d888050faa2dba99cc02308f601f428a9335a66a4cde0e881c90be94cd600f81710bed4cc604f9330a667064c0b84363813e0d8c998c0a1082d4cbe611867892172ce45b2890b162d4cb65b88b6925022d8a995c4bf0b4d4ca61938cb680eb01d43e95327828a051c0cc8104a64b1af4380532396461af4590532196464a04590531f95e615c4578531d8fa62d9a98dc72108f54b969728b1e86c7410c1dc83630dd24bfa98cc6df26294c5e69b930ea62b2d5c5978b55161a4c4e2488a0ea61f1b7c5218ae7043e2b3a1b1d043076a1fec1b1854722d21c2422692df0c9a100440289cf12d231bc3fd8709089a45a4949c7d31b272d9c5ac8a4316d90d8e1b19043076a1fec0b383b90046100422687090be2138c27885490a7a11f404084bf0e4e364c3549293042208bc69b92f9194a3abc69b87d5135626a463e8c230dbe0db44014d93810211343fd84010b4e20343e2831505ba4b7c6528d93260b329475792f1135626a46378c7d18464c145b4867916c54c1640190a306da00b45218a9114aa3cfc5734d9381fa459c1bb8d930fb932965b38b5916c22db433c8ca51485364e4d489b5184620b46c9867925e620126c9cb4d1b262ad296fcb6f16e21f4c936cbc3148d428e69b930f06da46647e0cfc116cd0db65ab878d16a90d8e011801f08021c2498287210dd21c8c23d807d00fe145428d916924da1934339854f25be475c3fd87f3020a0f141d9820f048e0db41b186a72146318c98892f125022d9a978ceaf0fb9428e5b78b5315763abc85152df81424c0a96bcb6f16e22ca49768b52a4db4c14011872108f614548b4851b00fa1c8c374801f08021c2493685f525be0ee41da878b0f4e083c97b824725ae1abc0ea930d1006273c6ce8c6f25e24c463e98b60a61b2dbc5b88aed1d5e0f7463652d7848e4b5c9868bbf25e24bf296bcb6f16e24b5c5945305804612041fd847f00fe146c3939304a6134c24576530f9006273c4b48c6f0dbe1f4c5ac52fda5fa2d8a986c9d110054be697c8b70a60b17dc2f883b50ce6153c982530ba3322d72983cb61159a4c1c5aa530996de2b545ae9307843e4662982c0a10ff64c0e1929301901a1f1297fc36f041d4bf65a58b6125f72c846eb8b30a5f32dbc56a8b5d149e29fc57652f786b20d7c1c88102a5eb2dc459b865916a14b9e9738b2ea5e72d2c32c8b30a5e321a43828b1109222cca69bcd3716ae1af45aa52ef96722d4c89d8b28a5db18446ed52eb966a19645a752e999ca2012973c65916914b963088b48a5c70d641af839502054b8635b9198a4db4b84271926ca5c317d41da87faa5bf008c23d85150a3612842a852dd87e2020225dc4bb0a3611ea96dc5091f9d486e31285bd0ada406490d86aaa30701f400e8019008606740cb81a103464b6c4d58c43230646448ad8946a5b73c343eb837706b604fc96d5183834606842fd836706b6460a96dd00d1a463a6296cc08109d6383292bc74b0eda38dc908d165242125c6385897121c5)) (q (ReplayFast.packedGroup 6 0x1c8c393847c9ec32ccc32c8b4c9c2307447084d959ec22cba5fbc6790eb61e5453d459b815e4ebc317851f029216849d586e9266e11dc312924f0c62166c2fd844d0e1220349d9805b080210540f7836518024f041568bf70e9e1d2c278925d255241648068d9513354f069c287d3136226a46708c2318be4e1c9dcc67925e54ece05093b8a75702bc28f847d097a13049d7924f0c5e168431886250b3605242fd844d0e12203495993b3080210540f7836527820ab45fb874f0e9613c492e92a91f2641647e8900d12be4eac4cd53c38e9e1d2c278878b10063e4a9e0d30525bd4ece9279165266e084416b822f078205bc4af899b12c21ad48cc53af815e4eb69cc8cf0a6df3abc3ea89ab1352310c611939102b22b746848b36a6370ee42fc4f91839a3c32531c97d07de3a7a0a4c0af26de4d140a480232636298c0e8801c829302bc9d686250291166e2cd8f908293052437480af273211dc2d0862f275e1c8c9d953bf985a2bca9d9c401001227c451a8a7116022bfc55f8b0315ae2bbc1c08d8518de3cfa9d7c36706b94e2e6848ae8a6370084279931aa6e30024581536f82924dc4238846b2716074405786e9089a4dbc01081d108021c2439193b3275e4ef633986950d264acc00e53b38bf64ec49d953bb8c5602029dcd33b25654dc605793ad0c4a4dc49c553b5964e15c459b539196464ed4594538ba716111c9c880aea76f2c9457f8b67166a2d8457485711ace1af4193901ca7674e149d9810307220d642568d89164e056459b53b58cf22c829d9c35d06be0ddc3ea89ab1352310c6118d8916d22d8c33c8b70a76306840d1835ea71702bc9d681490dd21c24391938aa75f002457e8afb15fe2afc5818ad715de1e341c08803274b30946c2538b8c4a18bc23b805b0b3616843188401089a4e149d2938b1c2207bc1b253a58c5e18942fd840124860d7c1e293a4a75b052405793998e4233ca9afc009266b2bc498f8ddaa5ff24b46b352938a9e00720a4c149015e4a4c2f4935f1c294a4e0a480af252612fc26084bd2732168423492fe97ef0aac5fb801aa5ff493c31786250bf61c9c99a81c327520d9415592ff045e002457c8af315ee2a9457f8abf16064eae32c8a5ea75307340e480d1012d4e9e6298af8829302bc0a48625274e4dc60e89370a66b4cd420b52b386224aca9d3c149274e12f40578709089a18bc312924f0b424b7c200880d05b94e9e05792938a3e1ce49c8847c85bb4a4c3e282dd05be0c8c1af91a2a5271e2c9498802a347002457e8af916022bfc7f0875523454e963e989ab18861f9c5a88ba91571384604f81c919a217e20a4c0af07f633c401081491c2217e40e8936f882e0744314936e9c0715c470153a3963e05645ac496d92da2ed461889b1273b1f4c5928d67166938460578cf126a210042268709273a0744182c3051c220072182c305062202840e8867b0d2a1f129cec0af273333c41fd939180424c6e0a485f89b2f2c9c59b815916d905260cb81c902e102be2008709015e05249ce8d970dd24d1498d847124264e449c9809b27414e4694685f3055a0ed43a587ab05d14c6e6cb8721263607440a49345015e100438493790e92153c00e93a0a637365c98d85f0a66f45941af4d97a66e484c9ce8d9727324e4c0a480af08021c249c88469272d4e4639c85f707721d3a6cbd213273a0524057828917724a34156874b1332026404d84010e121e2c6cb8f4ea66f4e740a480af08020fec99b916f0be24e8c3a4854f003a19343849390a7470c445bd8098a74300649cb539f83622e7a9bfd37926fe11ea9ced3992426105a9cdc5f10be61ce4350932aa7334d140a4537f80fe48b29afc3110e9105269af81490ff60ed41f783f1010214542fb4149815e05249af84010e124dfc23892cf18fe05bc9cbc9990c9a4ba44cd53959b3e19e29bfc0af02924dfc9af539193364ba44cc537f98fe4dfc20084130e424e429c9c0190a8e45ba9c8c64d089a1c249c8801d0ce64e143e989ab135230a462f92ef16e14e469bc916f271b4e344cd538f88de0d9c8b3538d9332268c0128993130e4dec4b04c7f97724dcc2f84bff96ce2c4c5b08ad1166a2adc35e878d09222ffa600cb6f162e2b545768b6516722aec2488c7f009a30029c5d3850fa626ac4d889a918de310c4678ce1177e308c9c58803240e4e1c33c902516c54e1e5888acf16be2ccc9c38ab4a04b19e457d832707a640948ef538b96062dac5b88b1715da2d9459c832707a61f9435e84910dfe1cbc1d4537b8ae24a6a9bcc515088e11ea98dc515088e4c6a9afd37f02921ba42008709082e0284668935f0c9a4dec3f987fb0bee0f140ca814b0d4205c4010867b06ce1a641ae8fbb1c2e4de423d88050e4a273c4e68c6f119e4bc49c4caff15d20c9c1d5537ba6fe105c0508cd1015e0c1418481490dd24dec238847901324e2c1b385f706ba05949c4538b81ee03d49c4c3f926fb0ba4040537ba6fe105c0508cd102921ba4200870906ce17dc0a586a106ba4de49be937b0e463aba9c3c4911fe54d7e9bf935f082d4e165b78b6716262cd45b0867909224e0e6cf8a0ea7033ee44f2537f813e334499b537da6f24dec3ea89ab135231bc4678c231006481c7f789f1146a29c479f8b009fdf0c9c7f7537b964a2bfc5b38b3516c22ba419385711d83) (q (ReplayFast.packedGroup 6 0x2cdc5938aeb1a622ae2959c229041d48060b580969f7708d41ac4a4b86b60a041af42bb8a923342067c0af24024acc15d93ab0e4e01f428a93c10bee4f243fd8a4b019e09e470b42bb85761ca425f920125663b543fd87a726d211cc7dd8f7f033e0fdc16c923aa6d30fec3a453659e4e0ea29acc3d3075d487e93b874aa4030aec22687092402147c67885a1249e487c23e93ab097a4d949ac93690bda1d1c9eb93c7012e046406853c7845e083c1b4835ca6d34da404b816b0bf2073c068536985561d3a9acc80d26b14d9640693590f4249743cf801b133226844a989471336267c9ea83cd070e101c8555359944e1f12900c2bb24024eac393807d00fe145423f93c10bee4f247978a4b003e49743a682b70b4e0284190936326b1490e79784eb013a4d6c2f981cf0cea03449219302a6b705840b592430101480615d8729097e1c249b484730b4e4f249b2935b0f161d1c3d393c70c9a19d49ec80f7240228da9ecc00915fe2c0c9e5ceaf1e09480607f920101014f1e23987090be64f1c54b80cd012e48040048aff15e62bdc5818eaf0cb23c12900c22f041e091c9008aff16b22d845b790e31b3e2572900c2470fa626c44d48bbf1846480457c90e315f548064ae920116b94d6e226870926b6193433a93cb27af002457f8af9157e3f8457d8eaf0faa4e6e5e18fd4a6cb0aec39484bf26d2169c9e484f108e61c249cd864d26ca4f563d0925d1f263f449158df71e9d4d963a593cb24ee4f4c15393651a7d4f4e04082b701ea02629e5c0ff01ee02047aa899912a6251c6fb899aa79317c46c985f6a6d312041fd807d00fe17c42fb8a4b003e48b29b2c0191fa248ac7a78e9912be0f347a1535b8be64e6c54b80cd24873d5404b50899a222bea65acb3716c6344458a49d997363d22260cacd15f64bcc6fb42dd96662d349c78c9485770aec9598d6b05764acc85182dd097e1c9c26080af0e124acc92183fb0bee120403e8a4b019a007c0e58f150c9a276433d80a104b60dd41bb87fb21120f1465a814115fe2d3c55b8a5324db3bcc21f5243a59e3eec6c9c1cb0d4132d632692b3089a12041fd84fd0bee072c33d85270fa626a44d98c231ba22014400938f24361e349708a8d14a228345908acd15f62d2c10e8f0b1dd127665b78b5d15aa2d945a98b0314c22a7469b864d089a00243fd93391efe0fd44d489b309fa14542398bab1ba217dc594930b14963c2c05b8895167215f424b85b285bb0aec95990a3015e1ce423e85f700fa1fec5258f151c2e033413cc729071e449c13c837485771c2416e89d9057612fc393844d145e19346c98b5916ce2db45b08a430f1a32d26c9d21f0cea4d94226921f0cea19cc5178cd1090217dc03f807d0c9a292c350801f047e0d8c6c9837706c23aba8d1c9ab135231f46118a4326b62002517d26d16dd0aee16e89d9243e02bc23e807d00fe19cc66886750c9a113438487290bee292c949801f0642095c15d83130f164da44008ce52765276616e80af0e124f2425f84bd0e4e193422693d327aa28bc4ec91a324861292517d3cb276527668d189d9146e28bc1ba820906ba168407f8a4b259d4f2e1bb8d939b261f544d589a918fa308c9e553d5889a4b7a9e9ccf109020fec2fb807f039619ec050854f26054f26326844d0e1211f496f84fd27914f461b1835ea79f1f4c03a89ab0ae231f45978b3714862cca9e6d3b30fa626ac4d48c7d184620149e5c801271e486c3c68a4316c54f269b68d370fa626ac4d889a918de31f46708c2320762014400836d23321b6c01682cf26ba290c52a8afd16662d7c5a689eb1b4e3ba29aacb5d16d62dc49aa8b7f1c014f1e25f84bd0d510b7616e921f214717c485183faa6d717d435581bf26d5486e2038af89c2312942f88e1124354f162038afa85bb4f0474a84bd101a113438492df2766428c2fd82dca7831ce423e851f0be10b762d0924f0fa60b744d58c43060a4ef62038b00a7672bfc2039342a71f101c57e5375843e2baa959c62f19e14a4e00c8170a43f189467850a38be24e6c708c09f19a1166e4b48c6f14864c721b2cb59163e2cbc9728158860b4e9c3f38e011c1d05263398550815f166c0a490a31c220c1437480af243e18d4314847108d600842fd8401089a1c24391805b03de4e3c2e29385020a3abc1b293c12765487e18286e90292166c8518e11088a111c057851f243e18ac04093bd0bf20ee41da82e90f764aca90fc305015e147c0a4859b214611c4011864b00f6059c0d190ff882643fa851c4470e9e4d145bd83b90bf2074494943058b36111c0a480af060a493c99e80af060a493c2cd84690e520c8c2268149088e18bc200870926ea4b7c2fc90a307720ed490f43719a122b8a182c59b088e0524057830512fa0dc499ec2ad0e9d0dc61828149015e25f431a86290a3e120c39384c1097e4d442cd8445088e17ec22683ef0826008420a81ef003a100438487f50f4e0d9c1b88551028e1934081835b26a64ba45928b35169e2ba484b8ab6860b02bc28f84830292166c2238727004217ec2268709060a3a542fc862b07722e6499e53b396524bfc59c52b3a5220ba495987ab26df154400e533d876a10049a1933d26de4ebe10892f6860b166c9a880af089a0744182934516f61e7c00e430583a2100438483048b3702bc28f859b2757) (ReplayFast.packedGroup 6 0x46fc5cf54119a6e28245448b5916aa2c7c5658b5d12be2cbc5ab93cf06da07d43e9838713623c1492a8bbf0cda02f496a8a8f141d45261cc916924b6266c4d1896112be028c47089a1004a1ad40ac87d30ae2466430d8075135208748a48d26a7f705b433a85f4a79f2d649e78b1ea6974d2c00d538d8e924f543c58fd11e9e508c7c94d47819e02bc9b991d7089a1c24390872308f601f403f938d282245bc96c91690f16266c4a98999070e351c782538d819e02bc9b9916f0dd21c8423d807d0a3601fc39193fb0be219343398675271a096600d82af04b2083a9fdd16f0e124b6451993d522d21e2c3cf86a927f63f447a789990c9a508e1c38f04a6e714541fd91650dd20eec1de933702de2a5c15682a926e5507e4748b30838f071c08d4a3b814228ea9efc09f0d414f5e5aa8acd13722b929cccb7f0db533ce9ef8b3689834f5c5b140cf819e1304679862f273133ce26085fb019e1ba438487210e4633cc2d08625283e508c57f542590d22d9aa11cb4f16de2db47de90a5a14a314aa0fc5fb0c4a507aa10cfa12185507e3e989ab18865084a0f93a0a8432c045b88b3715a62d4432c8df6a83f36241af541998a633344ae4bef96162cb45a58b4d15922fbc57053a18fce0f346848ad6a6cb0f341ee8ad689834d94067872109822dbc7f5c70927a513069b280cf09821fec390870927423fac23c8f7f0e463abc9b880090faa505657e8aef15f626c43c686bd177e33045794feb8e42113438493d10fa626a46118bab05ba3faca0a931e9fd73faca0a8aef15f62bcc32c8d10a82b101c9dc8a52a7a32d9458b8b530d032ca43e989a9175626c46708b390aaa05642488680a74335ac2605365819e130439187f30ff61c841e286e9089a1c243d3880b14661d2c28a84f126f20a4416c8f7f1d1e06542f9864d27422bfc5b78ae9080e0c9c9b28a52a7434bc44d889a919c22efc5d5903b00122bbc55f8afb160627c4326867b15e6069c6888f9d200e12443e5857f0f2e404654587029fd72d2c8a78af68983033c391872127423fac226870927a240442609361a7a62dba260d3610fa626a461182dd277e1e34260536196062dc45b28ad5162e2ce45a993c709221f4c1e68387135626c44da8c4319c220b43f384b109661a14132842e97df1af41c0849117dd40462e68709089a1c84391941520224f4c384844d0e421c8c2e69415202219fc2c387230e42113438485cd283216fc9b0501196062dbc5b88ad515da0f4c19383811782404460054158cfe161ca0a93d3282e5062a0ec78d183e3302a0cc7d3135626c44d489b5188633845df8c23105a40ec9c39419141e21a43c6867900820beca0d848f100206ec41e849112a219baa0dc40715dd50665068afb159a4f14559838716c60f346c08c53085246743ad81dd1f9d505e2df84a4a82b2a7450e8b0316de2dac5b88b6515aa2c5c59c8491079a0e1c9e387d31d0a26ac4d889b50eb61d746218ce1105a1f9c2598fcf04ca504e0c3842ea82349dc6a3940fa80e4c443e98b67281b2c4c5928b3528171e3435e9172a80f26ac4d48c2918462004a03878d16c62cc4590913b1695501e5b48b33169a44ec59153d1819e1c8423d93790e464e847f586e9089a1c249e88d8526f21c249e98eaf0faa26a461185f10c9a3c14a02c805280a4e3a6c2cb0316de2dac5b28ad5162e15545768327070226744d58d84a7a34f4406986a10bea1934a039070a81302547868374a80f19341b193d306b21f4c1bb8391136226a47828ce118464e1c40294058f1a4f12838cb6516522c5c59c85550b2a41c44925403982a3cd2a00cafb23be2b929ffc5091e694ff61bb8374a7433fac9d053ed9e6a2aca9e9caff080e4e129e3cb6f16d62d943e986bd13622efc48553a1813e3344797537d96022bdc3088af0a4ef155496b41c7839e071a915d2eb16dd071e0e385f49fd7033c93b91310e461c8437487091fd648ac99d937d101a4fb2915d13126fa1d2c90f93c727fa17cc34b85a727a648ac20393a08d2f1a6434b93eca7fb0adc74782a725254f1e898921f0e963e4c4cc93d306020a9c2d393631d1e4e960b285f2a6fb1e2c3d0925d003648ac7c98fd11e9e261c4ae838727493fae0679277226211e4374937f26764dfc79787230e421c2440693ed0f161eac7f5937d278d4fb6964874a9fd73cbc3c587471fd64f1e2f9864d278e4efc4e78c3f1b3a31bc3e98b1316c23e7459a53c796de2b543e9838727da26a27f5c3f9032a05ac7478097278e083c07e82471fd64efc4e789d518de20b43e98aff15a22db45a78f8b156d4efe4ae93bf15ed3fae5b78b65162e2ce43e984911fd54dfe33a85f326b606fc3d387a90d5d49de067872126f24dfc3a4874f0f3e3cbc93b537da6b605843a3937ca7f719d42fa81bf0d5d4fe607d929ea26313c489853f7880e4fd657b93f38cb22bca9f8c37d15d94fbe9158a531f254fb67828b6516722c5c2488f9aa7d713c433985f0a7d30ebc1d481b302ad0a861d783ab05ee0a829f3cc0513d94f969248b82a5db3d3c00d90591a7e4bb44d142b780f6059404c82b6a7c7038c03a53e19dae2a129efcb2d0c222c629eed2af04454f6e03a818b1bb52f065e087d4a7b3032c02252bf871e4afa9ebc61116954f4e9ea84eb243e1d2c15393d2a7ab1d24185874ea6d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e438487fb0c9a11341e29353232a2ba45b38ad116b248cc5b05047a08e2b328cacd37279650449039199260e087c823c78d159d166e06793051e663cbc3268c7f03ea258c057844d0e12166c393904707760abc00d867325be4d9ca0e91950fa650849fd519596ce2c4c8ca8b58a84334dc3e989ab136226a44d98c7d19c22efc6118dd120764c5440086db2332290c17f87610fc200b452a8b33162250845a650478b364eac03f8279019e4c1479990470bed4fee4d589b1135231bc6218ce1177e2eac3f2903b262a1d543b08a5516be28445998b11169a38848038d111e9203145cd534b8f1637d297ccb5d16d650a45b8459b92c609e406793051e6617dc0b38f2f0c9a31fc69b80af089a1c2439492f927f60eec72589af05524d2c040867308e650b41b294071c8a166c3e989c116ce2d3c91e8b24a7f734dc97c864d089a4c9e1e2941128662d9ca148b6ca60b033c63f89631a6e09e4057844d0e124f042f893fb0e4e133c15483bb07de0b8c97c932725e250cc982824725d950ce97889ab18fa34dca08930f2863391436f532795d22d9c5b68b5916c21e345e7530593622efc69b92f9260a1ffc380930715c935a65b38b6d28522d624b1c0cf04f2113438486e918fe007c391872100b635a488c87fb078a0fbc1f88e8f27f64de432685f7076e083c12385c506d20dcc9938c0117fe1f4c4d589b1185233849c392812642258c5724d698dd231fc3918721019e09e405787091ad23ccc2fb8f2f28620aa41dd82df04b215042a78673260150c60b3844d1d1e50bc9a590471c9550be326867327fb503c93b504782ce0ffa6b4c1f5073211342f893fb099e334415d82bf05524bb4293853d0776091c1e282df0f8a203433f93fd1d5e4f1c6b487d5279626c44d49207177e308c5d5880505fe411c5af8b3316221244a04cd110f961c0a823c7d51352308c4028bab13563204621928128462a345288a0d16622c3c3f387e5200e102c3ad882914f6205c0c59046a7fb296454a8b6716de2d849c286bd08161024434878d011e25cc4528845053e1d0a6b4ceaf0faa26c46378bbf278e35a45738a9114aa2d7c5088b3316d22c442488f3f0ffe1c126b4ceaf0faa26d441689b1177e33844d58c4318de21a45468a51141a2b345728b3116c62c3c33687e71d0a3cfc204875b108629ec48d8e73030e35a489253fb8be217cc28a8167010131fe06780af0e1231fc3268f3322de266c4b08993275a3c1c4cc53ad808a011c9fe5375819e4a349b9c3ef0ff54d061c08f04a5db0aa41075233843e0de43c690d11c5d39169ba8ad299bf337c4fc4d47908a1cf24b1ccad15650c0e15a83c284f3033c057830304f2147c2d0924f04f74594722933684f3033c181844d04f612fc2cf89630e7245bc13c87090e52351c69b9233042208ac4cd919912bd48ce89387289a8f45a44cd895f12c21ad48cc82111bce172a4dfcf05133109e6181827b097e033c2cf89630e7245bc0579417038e09e24b1c6e908f24cda13dcd470606169c07b80ff01a6129406791d7015e11343848963137e14542f88a37019e0c0c384844d015e475c25285a701fe03dc6a380d312c626fc28a85f108e601643948f2f0a3608ac9b9854f038e09ec1ac8283260109ee3948353260209ec1ba49bfa2ca02041dd82a9055a266c9a0895e92c71c24374847708f21c8c747916722ca0afc1bb83bb05520ab44cd89870072028c47089a1133e31fc4b1896112a6264c32687dd0d7a013495089b1136631bc6708bbf18ee3d2491992d5137e04ba6a3c303019e02bc2d38d4701ee129497687390e5201649e08f2f0ce64dcc04c838f28114dce115801b055e094c19083bb06a60a12976c5a701ee03fc252870908e61c9c8b2808107760ab4154899b132631fc4b1896112a62664326838b1e0d351e07b80ff0e121ba423c916722ca02041bb83bb055a0aa44cd899318fe19344cc84bb9e0a1e344b04303a75a351c25f85c5015e033c9b9916f1a8e12fc23f86e909761134384872325da0c0c9c6c99b130e25840128993271a2662181d3fb060617c2a0ecb6d16e22d8c59b8b69162a4e363e986bd28390c0e339869906054bb69fd916f22d21d3c4cd89a3013600949c685710c9a01d42fa80d3076e0d7a8a4c6111645351e6a380cf26a211fc05793730e12452439392eca853290c5bf8d54a8472db45698b630f1a508aa08cb5915960db4a1152eda3ae11348b7848109fa4bb48b4807f00fa50448eb9169285e2034226836522de0c0ca1492f68607006c9a58e9106061f12a14c3c522d24b7c05093030f16153c2fa83b7041e091ca148b6d15a62d8c1c38970a853166ca1489cf169a30b4599542f813e02743d19302a85b0d9436f919912da2c945b68611169d50a62cd89c11aa90d961b28b5aa5db266c4d1895312c202644af803911c2268404d8097133e1ad43e9861125da26ac8cc85750aee30a462188950b3206243f351499a8e120427e807f019e475c23f80af26e645bc199844d0e124fec39391492852504669b916f042208fc10583bb078a504451786df12ca2ed461189b1138617c4326880128561e346aa8b62a8572d9c89c8acea8531c2422680cf066602bc9b991d722de351c24084fd27f611fc393914927f645bc38494110be219cc12c899b2683264c9a089a0a84f) (ReplayFast.packedGroup 6 0x4cc84dc5eb20da493a623cc470fa541c679a8023026617a428f844d0e122dec5cc93d50f163a44838909b245a01ec16c864b226328cc3fa509b8c9a17ec156897d24ee20044e7892918de4e72838cf35026618bc5cc924f05ae0ab423484710b422dec3c5864d0bf61c2439491271f1f3e3c5b68aeb16e20df47824f8fa74227044dd8c6f18461f4c4008b6e9e6b04cc2f5851f015e456c0674e918ce619d400e4d85a2922d32187c009160104ce1878447026617c250dcacb161a3cd455844bda4ea1aaa099c30f088e008409984bd0bee3cbc50d4d3396ce50345b04cad8a221f9263fcc0113521f4c9b04c0198462eac2338b1716722d945e5c5551a210dce1908372897b0c3c09984470d2e12f450fc64d089a1c249e68b0316e20f3497c44bd88e211ac3748021088e17dc7978a1f27921c24391864d097a4f4c353cce508cd12f61af8d8488cf5014400436995b6087c56141c78ff611b49344133861e111c2fb816702660da48eb87df0d2e3cbc2268709038e13f4233846d0e52097425e83c50d4e446433d4a37981a093a121c24316211a9e69b864d0a4e19cc3538b6716de2d84589935716491a9e9b393d0897b1fec09941c7861e111c2fb8167038e04ca1b4c46f038f49a43fd4133861e111c34b8f2f0bee04cc3dc87a702ce1934057844d0e12071c1e283b706d235a497c84bd22ca119c236942f003a15041898d33048e50a499644bd8e1211341e287b90f4e02bc97c8d690c9a2034a198673003a0dce12b831286d30f143dc87a70c9a0084226870908d611c4391846f285e459400e81050626091c1b484bd06e61a9c51b8c00838f02bc2268709038e4b7c1dd8291038e34dc226870918fe2db45b38b6116b2290c3aa878d12ca2f2c39e4c7f8776071c326844d0e1231fc233846d0a8232b4699cb55161a2cbc9bd8b1e995b468c3e94c7f81020a9400e867310192ffe903878d07ba2d8a34fc36d1be91506588880f04872c8c5af8b33048315c468841c7889a1c24374846b08e211bca178081003a0a949484133861e111c2fb8f2f0d2e1a7c0b380af0266071c233808122ca0eec15282d5026e00720e3c64d015e11343848729048600741908bff07760f148b28d6925f2146c2a04133861e111c2fb8f2f0d2e1a7c0b3864d015e1134384813308ce1c9c0409353264e008c12081c7003a0a9418f82e8838f04dc16a83ba826704cc18784470bee3cbc34b869f02ce193422687090e524b7c0e383c51ad2090c00e933b064215069a587c484871134a17813708da0c8c04041c78e12113434f92df0e52059c32680af038e0204236940e838f0c8c09b801d054a0eea09bc5410a9e1f12099c30f088e17dc79786970d3e059c3268023089a1c24339801d0266119c393808104824d4c152831f264e0ba2099c30f088e1a5c2fb816700460084057844d0e121ca41908bff07760f141218d6925f20c84384825706261e2c3d48f0506ee0dd414281c7026604dc3594bff854a0c2c93880808d3f059c21880af089a1c24374846b08e21c8c2378081285e0afc00e82a5063e0ba41e291650cf6193434f8a9d143a29845b78b6515da4f1c5b88b3920e22ca456a824902b2039406e909a8d3f016c32689bf0f16481c3e2831326c61a7c123836906e6051c51bd32117fe4bc44d589b1185233845df8cad270e21a455949bfa79620045b38b1316c22cd44b1c9cf0d7a367466046979e5e44c49ea801c897b2bb4572928115cd11fe5d59408861f02bc067847f061e31fc3268709146e12f49d5851522de17dc4cd83b7275a1d343c589be897b28dc05780cf08fe0c3c63f869704f21c2439484bd12c531fe8b485ef0605258e22689630a2a49ac4b185ef07860ab415987470102067c40c9243272528de187864d08fe033c05787091c7a28dc9d5807d00fe14548b78f2f1336026404d93ad0faa26a46118967a5b2259c7c94a37861e11fc0678279015e1c2451b46978e461ba4187847f019e09e405787090d2e28dc15a8e4b041d28de3268a370bde0ef251bd16f1e5e1d2492d899b12f626643c593408d2f0c3c23f80cf015e1c844b185150bde4de418189630bde0f0c34b82ad039e025c040819f01a11a5e4b185ef07860ab4159874701024e4c0cf8a370d2e169a4b1c5f7076e1d3a187c5f10a2a4eac187827908fe033c94682ad0be605b42f884f1015e113438483bb17720b8c40c8e531d22006a40cc99b12f6257c4b0895325e2087c9cd459b98fa3f52187c72308fe033c2f884f10be605b494682ad0e960c3c374827926ea0afc5dc870925da266c4d092f1135626a46218c2312c20264470803904f225ec3a5878b0d921cac4cc93c3081234245c48801037614443b18985108627ac012447f98fe07d44b18d37019e09e4057844d0e124c143268f330bee3cbc2cd87df232a097439393ab08fe13f43fd8f8f078a0edc88c87a70f7248cc00d85271a664d9c52c8a9516ce2d849c284090816206494053679a6e1f4c4d589b1135226d463e8ce1177e308c62f882d20764c548cc86db059e2004539d20705fe4c1c3c68a550eca102c539530794a22d2c1be840b108629ec45581e1238d34ce5b793f11a6548ce12983129a671f544da882d13522eac4d88bbf162e2d945308a1d0c9a2ce44858e21200e344489480c51a6546562cd930512c6)) (q (ReplayFast.packedGroup 6 0x20a4606825097ef1f9c3f182d1083a200c6358bf6887326cc63b89a9184626c45df8ce101a62ffc5488a5514222c445998acf270e2ad44f58491009a424c25a8507226a246c48e88f908ca0e2c09581b9108610e43cc86fe97ff26a461189b1177e26ac42286bd0f1a21a433c8743048e1004148837506a60eea4dfc78d1bf915067cc848b15150c2e10983290492081a15ec07f1ef509e615e87210e460e643848541066609e450e8a6116ca2ca45b58b6f15aa4f1c58b8b3924ee1af41c382490922495422790df0186300a13cc2bd0e421c2413c8b61164a2c4c5b38b352456502a13cc7090e461c840578279061525b632c899e84f31c243918721057a02bc13c47bba7624bda13cd41d0fa626ac62185fb0fce0f144d48c230a82203413c86f3046625b40cb864b0a3a1eec1dd84010826200c3c593028f77387c9644541a83a15045948b6f16a62bb488187d28a831ac4a0e92fd0a822d9c915878d137d150697e8eaf25e226a461187bb16f61ffc3c6854096f730b45f747bb99e61eea50fcdcb0fa50dc675792f1135231bc611837092db17e428b91650dd343fc1de42bd857a1c8439180af0e120c2a358d385095a3abc97889ab136226a44da8c6f18522efc6118bab105a0dc49c88a9d143a29845b28b6b15aa4f1c58b8b7116722bb42aa930d236e1af45fd824b171246bc68881af1086467469344b998c229ea185cbb90de617c42f98167061608ec119808109ce4e32185c211135e0c2c1dd8401270a3abc3ea84ad135626c44d48c6f185231446708bbf18462eac9c88371153a28745308b6516d62b5458b8b7116722bb42aa930d0d7a2fec73989e11a222e24248900b035e1d745cf43719006481c1b88679151a29445068f3f16c50dc65488a5514223cfc5b4430b85c60ffa15ec709015e1c8c39086270c5609e404042a985c60efa13cc5fb0de608ec4d782e30776100413c8b6316d22db45b88e9125e109e62009385095a4bc43f3831f1352308c13c8d0915d909e65ff880282672d845078b66820b00740b685f8819f2c840ac8b30815f09e406783fb0266147c240830b020a17e40108635015e05c404e862912fa17ec1548b9905b244c2154c4830e4e1204011844d0e1234dc15e896d0552004c7bf929104221b7c1b842a9a6be4eda057c279019e0fec099851f09020c2c08285f902da25f41f79351097202bc15487f4897f2d845688b591b522ba2154c7a705520eea082c1330a3e09e4067848106163a5431583fb0bf2008424184bf26a217ec226810502e206fc3588a330e124d5450f93b286e34e8c597410584f204cc28f80cf09061c9c1fd848106163a543158081267a00842fd80af089a1c24082916507760b5c97b41059b2e04146b4814987ba2ba2082d2f1135631f4621931706e1033e13c813316f618a40a480cf08d6171428f86e90046111c0108635061617e40b8809d037e3c54057872300b6096c1ba8f07020a4dda783cf7f25ed3a463c68c269c0747dc6294c7f8fce365a50fca1f1b2d2dee0a480cf026609e423585fb089a1c2463f8b7b0f16365c50f8deb96de506457f4c7f8bf611346cb9361143f463c99a41498dd209e418581330a3e1c849bc847b004211142fc819702da020450f814907de3a7c3db87a705524a4250fc6e922ca4bda18fcd0915cd052613c872126f204cc28f830b08f617e40cb8081267a1c8c37485fb089a1c246cb81490f16287c18f8b6102b22c8250fcb351d5e1eea18fc31f12e62efc61489b125e2359c59247bb966a37ac56e431f863e36c4589815916090c7e5b381591645052613c81330a3e0c2c2fc81970c9602040b684450bf602bc384831f02920074152831305d2091c1e287e71382367463792f116c250945b741498aca052218fc7bb063e4dba40cc6b519810c1635e870285530a949b74279826618bc50f8625249e168428f85fb089a1c2413c84690e520aa469b9355283a4db43e989ab136226a46218bbf18460c143f193150eaa46645a68b33042230b46849337240d0aa62238b7b17324cf43c582d7224e3e3c91587d3135626a46218c2327424efc5b84279826618bc50f8625249e147c2fd80af089a1c240678279275631fc69b935520da05bc40c82a907760f146b4943325e24b9c4d58c7d262e50c263fd24f055a31fa50fc1330c5e17ec057870908ee1c8c23880cf04f2287c63f941d07760f143f389c11b3a31bc9788b6116de2cd4589931316cd31fe927874f0bda41b250fc4710c4a493c28f870905520ab48ad816f133625840128993133e26649d686591e0d1a5616c874e8d272d448528af6861704cc185863512fa287c8388f350bd6147c2fd80af0042193422687090d2634dc8368695164a2cd49db8b591c063dfc9d746958fa626a461184671672056459446938c9a1c24235906d18fd0d960d690c2861704cc50f830b20e23cd42fd864d089a1c2493b8d970d260d944b68a43280e4c72349c44d0e1211ac9fe430b8266147c31580810d261a5479a8e91143e41c42fd844d0e120c7c3e2878b061645243268d9726aa20044e68c4306090c2e79a8e9102661a54349851f0c56020418f87c5061641c450f864d0bf6113438486e908d60ba48a48d97180226ec6c451498266147c31580810bd602bc8364a1fa0e204cc31791491e6a11c450f5149815e) (ReplayFast.packedGroup 6 0xc4e1e1831302da006a154c723023602bc3798fd9135e44643908709047a0b8c3fd85fb0c5e4bc44d589b1135226cc6148bbf184637448c68f8f0a82429c2f58a5b003a104c1544fd9a3ae08ec4be4f8f815e046c37991190e421c8c384823d05c61fec74f85fb0c5e1edc3d392f1135626c44d489b318522efc6118dd11f1e15064c9898712c223840518953133e25ec4d18a0f10d219e42058f630a813e3e97889a913622efc11e82e3135e3e3c7d08fd920e317b41e04fd9882604127d0c23d05c626bc1dd4f8f89da154424283bb0802317c9798a0f1ec13dee8b283bc9e6b4d140e88e229e0f333c4014ee1a49e16aa74ac5f30be2059c27380809a5317ec26785f093c705bc5dc906d077a17e49278da90346259e28b864a8257493c2d58d290b45046e05787090e461c8408d8bcb1bfa04ac7c98b6516de2c5c0b689670c9a074433a830316721f4c24889a917563e6c688878b0aaa1d2c4f182ad0de62fbc11e4967979637f47c98e95179637f47708f928257046c6fe8bcb0e4602bc09589671c4605b40e881cf0606096c78383bd1e6a1bca783c1d10de60aa64d782a90479259e095811b1bfa1c8c05787091e0e1bcc11d823304b6259c0e881cf1cf63cd61a8837492cf19346fe8bcb003a00649cb84010fa626a4611896702ce0fac1de4f079bfa2f2c5098b990e961d3c3c585ef1e0e07441e14f078c9a006c00c8e992682254a095c11b1bfa2f2c39180af0256388c7838e958de608ec74a4f07979637f47118ee18de605b44d78ee1047a10541814ee185c60f02711c0191e9d04ae08d80af0e1204ac379823b0466388c74ac16d251a17e4275841522b5388e6fe8bcb1a7e4aa43e989a9184600749468da92306416432c896697ef15c439b412b823637f45e58723015e1c243e9812b0de51f1e3c58f54825726bc3a5874f0f16309c20084eb135e2fdc0b687c70be604ac711864a97ef26bc00d8bf69bfb1e848564da98c4e4eea5fbd1e904792f2e278879f0e911f1e0b682a92445046e3e38721162e1c8c56a8b6f16d62d9450e8a9d023619343848b7b16724f1c2488e210fa626a45d58f9b200e34443c7857f151606ac08581b715764c341c38c6d07220f1484143658bf6493c3f38689057e0d925bdcb6f16ca193438487d313522eac5e58b388f8f046c32687210e4602bc3848b7b1b5219343e38b8d151a29445068b63159a2c3c59887d3135626a44d98c43184637445fb8b4b077e2fba5fbc64d0fa626a46118805136631dc2c385cd0cfe1894a0b85ab1566034c1c5804d1fb22fdc09747c78666193413c86730cea2e345468a5116c62b345878b5f16422cc498880b50ae226ac4d889a913660bac6308c29188631446118bab18ee46bc40088051eb606dc85c884f0f8e04746fe861b14f6387e3ae80269bfb35ec3f381890172039a3e3ca51151a2cc47ad81b710523034559838b009a09443e3831b14f52dee08d864d0e421c8c3848b7b1b532d845898b67166a1e346f88db096f702bc384864d048650743e98b8d135626a45468a51141a2b345878b5f15ca2cc46218c231002201417f8da916f62d2a6d4c64d0fa626a46118805070226cc63b85870b9a19fc31285a30b5616fc0698ab3009a33bc7ec8bf69a6718942d14b8d8fa626c44d48bbf18462eac400880519521e345488a1116222ccc5679007092238845c68d10848734cc3e989ab135230a46218c231756316c400880504862d8c5878b2115ca2cc417f87930ae23d6c8d781b71b52186c53d8dcb87c63b826d4cd7b0fce03941f18a7a98b7308c5d588010f1a090a13cc7d3135626a44d98c6f1886308c6e88801100a09e417f87930f1a2d8c5878b211696369c2608d5d1e3a1a243ae81db14f50efe402880105fe17ec92787e70d120afc8e84279900a200417f93e114aa28445b48b1116462d3430891dd1ab9046e3908723015e1c2413c811b077e2dbc5b887d31356310c6408c5b1b522bb262dcad516de0e048a085ab01a61bcc1088c5a877f046c13c87210e4602bc1df8da997de493c6b4c23b0de52fbe2d185ab01fa172a1dfc709077e258e5b08b1316ce2cd45a7878d12c630b21dfc709283a1f4c4d589a91886308c1df8a8d14a228345af8ae525e62d2c62f88010f2a2dee2058838877f1f4c4d48bab184626c45df8b7b0be2133c1df8a9114222c445998acf169a325432c849113d638846889007171b06dc3e5857f20210efe3e989ab108a1af43c6873b0eba0efa5bdc7d3136637444d48c231356310c63785fb249e1f8c15f83bf152229545088b1116662d3464a865916f63e844f58f4908731e6442143bf8fa626a461189b1177e26ac621878d141e21a433c875b17de2dec40082fb14fa27f456e8e6b209d04ae2f983bf05c6493a08dc2790b0e1c8439180af0e12173433f862518762ee42f885a30b5605b426785bf01a6046c79e8bff08722a745308b6516d62b5458b8b3915761af4248838b009a1f644d889b319c22efc63b84b509661bfc96a812b0a5e141c0858b8d0ab92ffe379823b04662a5c273899a88731c8439186c901a619fc384941d0fa626cc63b8439159a2c3c5988ab307160134095812f02162fde026838b16be294454687d31352308c4d88ce118a226ac62181dd17ee2ffc85c89450c3a14349ff4bff9006200420484210cd6))) (q (q (ReplayFast.packedGroup 6 0x298a770d4150fa513b61218c270ef6046c39186e50e1213b40048aff15f62bf457b8eaf0f1a4fcc78244ed8ef61bcc27687f31d3e0b8c4be4c278ef618a46b54bed82122a3a5bbc5c116ed045608a8044977729f45208cba94271afc37f44659902310c8ef8be70ea62eea1b5c9ab188631bc1e991df0ea643fa121c2430dca1c2439084650ed20dac5b28b6f162e284c379823b046648b427584f301022664718816501e62ca406881071672124486f4a1396e21c8c5b787690dca1c2456a8aed16060f4c19386f3070208445f6436b88ca1da439082430dca284c379823b046648b427584f3010238c46138b2516c22c4c57f899b02ca03cc068810706d62cd41ad84910ae2068c2db85f3187e19347b34c278dca284c23287690de608ec1218233245a13ac0408e3109e61c843918709219e45246138ac1158a254c7708ac2a2931c24598896116424c440b280f3135203445d5810706d604544748f5b06b617245a5864d0336068c25e4c27870e08ec3b48233245a13ac04084f30faa26a46118407184e20143c5864d0e9614fc15b80990be603cc0d180d106d60d6a867caef15f6251c5788af31dc305940798491219e0342718c0ff1dc1284e12184650ed21c8439186e50e1238c45b68a13162545065cc899aa26332e448f86b094272ba457f832707a62b445b0872b0d92101c87f88c31b3a2cd4248913114262ba457f832707a62a5450a88030e0a27341308c43119e0d349c58fe70fca062c2889078a263230c5dd8be6a1ff23444e783a910060a448a64e31848611943b487210e461b943848e310fa6284c53150cf820e437a856c3d3064e0ea2718c9f114e22c045778afb157e2b5c5798a1307021f544d48c2313d62eac4d88bbf092233047188f050e0a1f3435f81b9151602e4808c3dd17813cee1258f3a94271e2c509874a971b0e2c026810b0fb226a44d98bab18ee16e40d7812c8d6312cc25a85070ab9119635882430e421c8c3848465153a28745308b6516de2c0c5b88b6b15aa2c5c9e38b3904961f4c4d589b1135226cc62188cf177e2eac63b8db10f1e2e341e687e70fca14443ae872f07520eb43e78181273e1cda5c6cc431672092c1238b0314c2287454e8401079a1f9c3f285110eba2e3408381b706ea2e0c1bb8391102a2aec5ffc18b030e2e9a5c6c4910b6e1224710857f03762a2a232c7210e121194a0e4b7b8c4a505a232c6b104861c84372870908ca285452c8a9516c22d9c5898aff0f1a1af49c28b351b6225cc5df8c43108a274440089eb0c9a4bac4aa8aff152a296450a87e70fca17ec3a985110eba3ba430d8b25187616ac2f880f717fd25561ea83d7073a3d2c77444658e121f4c39087230e1226c45df8465159a1b9e5678ac10f1a36c456244658e121c84a0a89a91756308c4d88ce11356233c62187230d921b9c5878b5f166225743c98795079a1f9c3f285110eba1cbc2328805075a19b40c08a7a88cb17ec3c98a0d14a22a3420787ff1fca3ba485c900711f2186c30b891b164211945a59135282e4fb2373d4151352308c4d88bbf19c226ac4678c430d9217343738a9114aa28445888b33092227ac5c686590cda0f343f387e50a22298c3cc87ff1972247c4a6898d226a1d8c25880671fce18743e6832f089e4042373cc430b9a1e3435e8a0f10d219e496a8801008214dc20786e70fce1f94288875d12aa36c42d7849713ea29d44ce832f151525562078a7d13fa32e477489550c2e19ba373c53700821af43c6884507360e744ce87431e9616bc21e84db14fa24447f246e58dca02ba358c2430e461c8438485cd0d622a7450e8b6516de2c0c9b88b7116d62b54576832707a619fc1c08bc10faa26ac6218c81133a34248ef8f210b160f442888fce8d631b9c9e986b115ae481c3e98a639352308c4ae46b18fa617344d589a918de310c64088cf184650540048d0923be19fc28886b114c6453c5674a6387a60c9c2038f21070219e4401880518d630141e88a9114aa433a358c6b116bd1b9e5b18b6d16022da45698aeb080e0e046ee86788d63101c81242af87821d142fb4279908a1cea121c11b0dce1b943b487230e421dfc3be8ca702ce1c24531864d0486459499b86e9077a39ec1e080ff055e100400d8673270a09e45bd42438c9a059c12183bd1cf643fc20082590d62493c82142438ea60f14029819f0b56090c5b78b7127e23a125bdcb7b162d298e0b38a63276217ca7c7c61116a5298e0b38c5f0e12298c20086b098bf493c2f94a6382ce0ef402985f292c72c545828611161512ee9c98bb884132c542488b36823702bc08d82090de63f6425d84ed8e461e9c4d7874a8977298c3f94313899e1d0a154c4bb1325082608d8723015e1bcc7ec89af05522d945b586bd09da08c4104897d0fe61fec3db87a70f720fc4040852509c6258c18944ed8e12046c88c8b6f0e4602bc3798fd915da4bc44d48bab13622efc3908b1716a64fc456a8b65135e08f417187fb1d3e46342fd862f0f6e1e9c4cc8b291ede317c52d84ec98bf3e844b1c41508263e4a276c431143a2a7429384ed0aa212143818b390aaa2a2c32d8d108553046c88c87210e12258c39180af02361bcc7ec89af22320aa4118820912fa1fcc3fd87b70f4e1ee41f880810a4a138c18983b50be6074433d45419846317c97986791ec1) (ReplayFast.packedGroup 6 0x3d1620093c507da45b462e816f02ce2e448eb897d0c5e0b5c3dd4df58eaa28345468c7d188621148c48a431c02355416682150a1a063441f806d114a24641cd8bd10e821e541e6829e873714cc865409386e2046c39487090f1a024c1cd8f451be93b1640089cd108a310c4e789691b6e46245218d5517a21434166818d0a623b148654f459e8a1f4c3c689a91846257455f911923072b1483dc65915913d1653489e915a61f4c46dc9ab136226a463e8c43177e308c8c48a431c02355450791bf0cf20b34286818d209d0e6e69b84a7070e0e6a2d7cc7d188635c21cdc78d066617343ea89711e0a26ac4d889a9136626d46288bbf184631dc4168a0f07361f7c2d7805f00ba02a403080a701563e14217895d04220f141f38a71223a0d6446d80d3072204bc83d45af8cf206ec29b88450492092c01f878d10d620a444f890312ba10f42d7892087371f544d48c230cf226c45df8a0f13561e344b8824904963c14199864d0b9a0e6c2628a98873706ec29b8845188600fc4358829113e240c21e8921073616be708806b053e3d1221ec5370b5e10f424d439b87320e6c6aa93bc9c23244444f918281271e341b8811b1a6e1c242e68a891596024ca0883870faa26ac4d889a9108a2efc6118a0f25aa19e429b840110d6486c488916d05221d0c7a5843b09b5024e08d8acb0f1a0dc439487090b9a024c1c38f050c9a4b9c43ec5bd0c4a38442d140938666129c1c38b1f16b629345448a090f1a34dc3ea8f05135626c44d48c29177e308c50792d5199619e429b886b037623e47c688291242240c8ee887d151e0e6c0498cbaa3bb2c7c5ad800d017a126c6bd93cf19bf18642314371823634dc38483710fbe337c5488a5514222d5c5af8ae7159e29fc10f83810ea61f5405789ab190245c46948b22a3470e043b28985131620fc0728dcf1a2b34541a54d29843e0e043ea89ab18fa1b7c22b8a7f0a1e26c45df8c5113c226d441689a918463204694879723ba102c8d151dd8702210c4c2876500ce494c19589e6a34746743b289851316210c41f912f07b610a2694c21f07021f544d58c7d0dbe115c4d88bbf18a227841c087d513622efc66586ff0e0226a461189ab1e0a200c29b81bb10d62a2c7c6912c99bf046c1b88d370e12337c5668ae516aa29fc10f83810ea61d643ab87d5015e26ac640917116422b9456683810faa26ac6408b55043e4f5c6948afaa2e318bc2d587fb01a645c2694c7d51352308c4d58c8118fa28345288a8d23461e4c694880508163b948e8c0e507b60d3a694c7930f2a1f544da882d1352308c4d58c81185231f45068a51151a17343ff91d11dca42dc69451d1a25e197c2148b4b078a18a46ad51a39e0a465688c92f2a31f06fc0c881ec9a5328345288a8d197629ec06d83291de1337e3c6837102361ca438493cb0c9a337c3178e250be61ebc05785a30b56170479e4cdfa5e226c45df88691352308c33c82fb0f1a4f2c5078537007e31444d58845190231f47578d370b9a337c60b8d2914da2af456d886b1996101c6a5889f12223e34490918390fa003426d873b0e861d648354d2985f606ec29b803f108e34a45348ac31086023c6a58d271132039403c824e9a53211c17d8537201e101c53f821f1a514526835874299bf34dc66f50ff97c623f423050cf8c4a431a69cc7d51352308c4d88bbf1e0a1bfc401886b086623e42304cdf8f1a28245448acb15c62c7c59783810fa649542b88f05136226a41958c610cda2efc4348a0f092e2a2a1b8c11b1a6e1c242e6837125e226ac4d88c7d108a2efc66f8a9916c62d6c5b493bd15a6508c9ae8aeb10d2283c72283990812211c53f85371a5321ac36f8757113e2444219906b09b62f2266fc70902364bc44d48c2313622efc4d58c81188631f41b88eaf19be2a4452a8a1116ae2d7c5738acf063e46fc205905521d20f7410f834f031620545c189eb1665337e66f870902364bc44d88bbf1356310c3948d390f1a283c9e584850c9a04e497384c5908a310c7008d2917a104e661d856d0b7a189486384bd0f5e06fc0c880af03da131409c85a499bf1c2408d8eaf25e226ac63e8c431902433c1b88d3721fe4bc44d58c431a721e349e589a91846337c9738c2d247a2c6287fc11b0e124bc44d58c431d5e31f464090cf06e234dc33f8cdea19f34dc5ab8ae7159e2c8c18f930f07ba087c770c58f069d337e97889ab1886337c69ccae51a722d5266fd2f113622efc4d5884518863abc2e6878d10d2283c9e582fb0a6e19340dd8bbb19be16bc49082011dc217ec2f884cf17a22a24571832b151d3b863f38e01269d30068af83631be51b961c38389154113b657d878d15f9090e07b85aa823713b45b782430dca1c8c3bd8c2702364dc47708c009d37433c87f4c0196ca1c8c56a83870e121c8458b8c2716a61f744d489b1177e4dc43bd8a1d153a1b945b586bd22921fcc3fd87b71efe149427386f31672242c11983551b6226642d5878f016e2ca43408c01089e3a6a8a4c77b0dca35a44be50ff847625f473050cf85c61dc41198f7f09d648b27f5c95d15e13d9e4ae8ad694c7260c4e844ed84861b943bd811b09da298c770c6f3047608cc4be922d1cc213ac7bf4a6394c6090c3bd811b0e423faa531c2430ef6046c61387210e123b843e989a91846119c97982dd0f1a)) (q (ReplayFast.packedGroup 6 0x129c38480ce910337d440a40cf9356310c0188b21236e26d441689a9184626c46288c29141a29445468b310cd619b42b880cf102a488c440890106321024216880303ca0bf41398127024201d476390de819f2c8422f8619019d098666f870904c227a45168a6915862b4c93a8ac90fa626ac4d889a91886439c5df8c231aba46fc3b0931ca4eb2b0c38487d31352308c38489b1177e46fc4d590e7188630a433f8a69145a27a42e6803125fa31ac9118ac486d31f544d48c2313622efc8df89b5105a26ac8738c43236e00c497e883f102a31ac4598b83063a06bc21642618e121f4c1308cdf02360da439451f78ab61a3a1b8c9b1177e4cb435a9305135631f460b8c290cb2197432f91f706e220a21b4c70913622efc35a9305135631f460b89b5105a26a46118c511852129c1b48a99164e49d45a84369936637441b480ad015229e454286110d1d0da64d58c7d1416439c38489b1177e4cb435a9305182e310c253931d06d22c7298ec65d0cbe2e0c40a8d978c2e0f843f34369935631f450590e713622efc99686b5260a305c4da882d1352308c6288c431852173493a92fd18d6488c59642618e121f4c08d87290ada337c35a864d01261c244d589b1136a31f45df882d1b4a0da4199930d263a09849969327070e365a996c24b0f32438a993c401277a45941dd8e3d077a0ab411f8a9706bd365e35a89b1177e4c144d58c7d182e26d44168c2924e22cdc3358b27166e365c990c66d216e2e7a938c9b5105a26ac63e92709b2f2c9c22f8d972623144436d42618e124c44130531d870e44b605580a9225a10b2988c9ab21ce26a4611870913622efc8df8c7d14161ad49828c17188630a433f85cd25fa31ac9119287225e0e1c4d589b1177e26d44169310a62f0ab4040531198fa282c38486b5260a305c6218c29094e46dc2168429102a349c1e68901219a3c7c490887b017a003424d870304be1b743f08592a61f0ab47aa8b9900494c363b684eb0c4e1492896c0ab01521004203842f14e20f141dd8e3d077a0ab40b78da905122382130c9ab21ce26a461189b1177e46fc63e8a0b182e19fc35a84a70b9a09841c389a9184631ac53c89b1177e4c1458c866d170620546efc9b5105a26ac62183e11bbe1f9a130ca790d6a26c45df9305135631f43ff81bb21c61bfc29b886b197623e424b84611faa098489650e7988631f43af90e724a144b653c89ab18fa282c60b89b5105a310c827846107c23f5463f825f28250da638486b513622efc98289ab18fa305c628872b25f20da45758d29164d0da638486b513622efc982912d06d14c16020803f0e0544b64d48c230b9a19fc4d58c7d14164bf463586b51bea26c45df91bf182e310c61484a724462b7435a89ab18fa37d45058c1713622efc621821f236a1b7c40a8d271076115c48090cd1e3e44b440b52fd8d6a26ac63e8df51352308c4d88bbf237e305c6218c290ffe06ec87186ff007e14dc94352f994da0e048075287a44632ea1b4c9a918461c244d88bbf237e26ac63e8c17188631bc35a84a715b628f41b48a79070243a436f8d390ffe3cfa66fc11b01261ca45aa8acb19be485e7b092e6a36725f49464f618c52465a66fc7090fa626a46118b5b163e29345448a090e1226ac6148c4319be1f2c8d38f6116924b9432e865f1aba1f9c2c8859317060b4428792169ec3469c36086bf0f9617349438f6123654bde2048802a50f19b459751b38cfe2c7c5268a891412129c65d8829107a4a1c47d88171106019c035846300ea035c0f283872365337e97383870b9a1c242538a091512293458f867f19be200c3cc8c6b136a20b44d58b2f10224a1a96fc4eb0a49204618d8810a50f310c6148b1f149a2a2450492230c324e8c93bc50f0fc5337e4d88bbf135630a43ff81bb19961c0437f824b0a6e21ac65d88f91f1a2a3c24b8921017a35ec66f8074a36b0f948da4f6193d62cba1b8c9032199024e08d87290e1234dc1b8809316ae2b3c7b09277285626a461192df0c5e4a1c3d78a5323ae2bf296fc9a918462da45af88010f3232a45088a551522129c4d589b318de31f46218dd1141636946998b4d1b4e4a448c0c61523014a460368815123e2e0c2ad912f0d1934ce2de8d329b4b1c242268da5015d49ee40a855b0c2e07843455277959e2d7c5ab8d370fa626a4611927714a62bf493d92e89eaf205446c8f57170549ee1f6840122da31740b3816f25ee476616b91d8a4ef1f4c4d48c2316462da440288010f3232a45088a55152226ac63e8c43141637d4921d1b722893d860498b5f02362d5c1b88d370e52490c8ee8f60a4eb0e1c32f865d0cb249a440187991052240c86680db24e346744d35269870e197c32e87ff0812332c8fb8829134e087416582d1106a09d44db8050a4871c243e989ab1352308c5b4864d159e1c24921887d1ec1490e4d88bbf237e31f45058c431852284452a8a91164637d4921925b98d6488c59952439422295454887ff0dfe2ccc29b92238cda2e0c8f48814a3ef197c06d51e98c3642d43f350cd801e092424d87029beb117c3af86da81270dc408d870901262b345aa8df5219a47a45b18f45100a273c6379138a3d328345288a8d18fa310c8c48a431c02355410e850d031a33948d04df596aa34dc38485cd0fa626ac6fa8b6325e64776314880b24f5) (q (ReplayFast.packedGroup 6 0x16aa187c11b0e52024c067864d03da1c241878ad31a722b22934c2bf010134e65348a2d13d22e4c66fc9ab136226a462190e7177e308c01891bf26390c3e3848ce50e121f4c057811b0e52024c067864d03da1c2466f830f0ffe4efa187c3870d6a26c45df9305135631f460b89b5105a31bc40192710f1641c469c8009061e3cfc56b4d398c9a161c39584a716ee3b842fd8d38a0e302a4055842c9dc317cc14482430b564d6c9994d39870e26c45df932d0d6a4c144d58c7d182e34e45a88ab924ea49a269ccc4321ce314c98e8af699bf0e1c4da882d13623144049811b0e12337c05480ab25f210b48b2840126a1337e1c3870913622efc99686b5260a26ac63e8c17188631bc08d87290126033c32681ed0b0e129c4b684010ffe4d448b292f51416439c69c931d1faa087c570496d82361ca404980cf0c9a07b4401878b06e225b41448bb9251a3d544bd8f3f134125b6907924e86e319348b2837105122ee49468f5512da4c3a1b8d24f055a41c43a641ed8b7a189461d90c7097a4fac14487af0f4e06440df80af027207b490f85a501e20122067c09302361ca438480cf06e22b345aa8cdf0ed602bc9a58f610fa626a4611880508023d1400492dd15f5337e5908a0d14a22a34253870916c6337c27e876d09d615a40578525120217ec5a587d3135626a44d98c6f1b4e310c6118dd11aba20044028f631dc1337e5b18b210e12337a770c76105fe4a4266fc387227237dc4d589a915f631f46218c81184620142009351078a45943f287e715ca412c10f8c379dc21b7a1b8c0cf0236024c394870919be1dac057934b06e21f4c4d48c23186d4dbe9358ba0986f30dc402536d80122be261bc40125ba486a1b8c76b015e4d2c25387091ec20dc456187d3135626a44d98c7d1846374461b4fd180323f4261bcac914d228b44f486b5100232a43cc8d290bf6183c30993552522002415f8abf186e02021b8cf610ed602bc3848370a6cf1ad453f8387227226ac63e8c81068e29ac7ea83db0a1e3c629b0c52b0dfd4d5e295868686e34d2c1b891391bee26a45788c23100a100496e43718d6a0e1c89c8f05135626c44d489b30f3231f46148c51177e308c6e88c17260a4f841b8534b8ed613ac2b486330a4934a63448687225e210c48d855b08be142c36d4371900a100465486b50ed61f7c39584a71bee102c694837126964d5c275935f8ad214929abd35515ae4b769a88e7525b94d567bf87faa697210c41883870bf625f43448a5f057e108402880db042a09d266fc0cf0236024c39484a70e12337c5048a89149a2c7c5ad934b16924b943e989ab135226cc6378da71886308c6e88d5d0fce2004654868705a21e642859290a6972b2c384867f0ada24045268a890e560e1c6fb87d51e0a2be44d589a9136a1e5c3cc8c431902308c41691b7100a10042058b83108624e443f9351078a45943f287e715c618643b1821b23760d3c07181e499bf033c66f8ad30e122b0c5348a2d13d21f4c56289ab136226a42b88c6118862efc6118031237e098440253219f0e3ba2889c0cd06bd337e88986b5019e046c0498729094e1c2489c89ab136226a44d98c7d18862efc6118dd1182e4c1499693e119be2c9c58e803121ce32a4402840b1706210c48d927a99bf203489c83871e0a337c3c5807f0eda13ac2b4912da6061f14180874ca2270e1c049811b0e5215b448080cf0e1244b499087d513522eac4d88c51014e02ac53c8a7d04e615c48898f04a6431f544d48c2314a626c45df932d0d6a4c144d58c7d182e4c845938b1915e2439c50589eb1e0a20143c5840108162e0c40a81791c6e0204156906d0bde1d32990c7d519bf1ad44d88bbf260a26ac63e8c171352308c39588052642282c66f512d82361c243ea89b5105a024c39480cf225a4d2a9a8c3bd0776059c98b534b8e121f544d48c2314a626c45df932d0d6a4c144d58c7d182e15b4480934b164e2bc48738a0b1e0a32a4402878b0802102c5c1881502f238dc0408f5520da0ab40b78b9913454d2e38486b50faa26c45df9305135631f460b856d12021cac9a58a0b19be49c29a5c7090faa15b4480932193622efc99686b5260a26ac63e8c171352308c3958ca9100a098466fd3271a522baa130cc4321ce490a067c11b01261ca466f80cf1ec20984979518388024c849e242619ec209848c15345a33a1b7285dc8030f322e0c421881511560c7485d42618e120e1c3ea8f6104c24d0658e933b8cb22c6299ac401080e2bc4990ce75236549d64d98dd1135631f40f191b90d1e141c92852698cbe26c45df932d0d6a4c1432e8b83127223e44d58c7d182e26d44168765102a49445ef81e108c210cc37f87030ffe097c2164261936a20b44d98dd11ec21dac13080ad015235fe0558a850d1e17ec6bf842e84c31c247b0876b094e09844d58c7d134e1ad44d88bbf260a305c4da882d18a230a43ef872b1a5246749348371a4ea2b82130cf610ed61c24253837113622efc35a9305135631f460b87df0e5634a4570826108be1b6c28881591659098638484a706e249d44d48c2318d6098293ac401080e2bdc8eb8ec79cea25f2130c709094e0dc44d88bbf265a1ad498289ab18fa305c4da882d18524c8459640cf99be046c394870904c22b345b187d325e60e1c06749018eda02bc98640cf8cfe) (ReplayFast.packedGroup 6 0x13144b9813325d6121409c4c7f96c22d9c3c68a95142a3b144008d9f026504de5928ad102362d645b68b670eaa2d843c691ed15fe04dc440cdab16fe2e2209bc11b0e1217341cc8b3516c22d645b3878d16da17b435a8a9514b22854335866d0ae204dc2048b83113e220414f8ccb040626744b948818eaa1cf45e6898107c225a4440413796c22d9c3c68b590d6a2a5452c93430cf2117c4e789cd1b3a23b4422886925aa332c7088b828197046c394809301962b445ac8ae918fe3ffc0578eb915fe409c8968a3b026e19ec0e8816d1cf641b492783ff033e16aa09bc80d09e21e7c2b181370e9a0b54981512da192278c87f879f0f42388c0b6906d18bd43fe72992bb1335432620a84131c4613c43cf931b0e99409e0578d329fff19340f6922a98ff024c065811b16c23ffc63f50199706156c897868a98ff046c0498ad116b22ba410f8b6d16c21c245cbc14906f217b45928b6d0d6a2a5452c8a15166a15c463f86b5172e273c6548d38972f230c868905711da0d3c22b832b172d3ffe5688b59164a2ba45b686b5152a296450a870902920de459a866b0cda15c47ff8c7f88be18646fa8b7f18fd3ffe2f6821f0d6a34e44618d9d21a223b41a7932d08ae0cac07293e49a73270479f83718812490a065c09316da046c0578b5916c22b44394870901962ddc6998ab7169e0dc457f8d39269107660368815123e07626e3c79709321bfa0eccb830ab6076269ccd3324550dc669c86b5266610041b88805139e274c4ea8969187e37444168a0b1a662d3c5bb8ab70b0e2a5450a84a7070a078c21483e1166a1a247c487e100da43fc36d43719a724ccc69983710f3e1e8420a8e228197024c08d8b5916c2032c394425b94161d846e340cb964a1cac5b686b515a22a5452c8a150e1217342f6825b01962bfc8c28a53214a1d7c4e789cd0c363674036883b12322cd47ff84df0a621e5c37f4fff8d6a15c4490832f065a205c22b84971151032e5688b6d0bda1ad4253870901962d3c3088f4f1ffe4ccc03f84eb0ad240643c5879f0f42200471189cd02da310c8645019901a44b27ffc611152a296450a8401100a273c4e689d31b3a310c6e8932d236e01b440a891f1e6a149c7efc4150826388a79acb830ab6076c34540cb8ada240499980cb0ce63cd212dc25b0ad22404915425b96da2c9412d922a9e9f1d7c6fa8dc796fe357212dc64d0bda1cac54a8a59142a1c240658aff080e0f34067861b0c3220544b689cf139a3674996902704b525b62038a9514b231ac4018799170619b459a45ed94162dfc018425b98fa233c505883f102a22945c181b5075a479c1d540cf95fe0f3439586b5152a296450a87090b9a1f9ca0c89c1137614ec3cc89691bea2cd43368571170622f4488832f065a137c4098a8f08ae22a2065d16501962ee414485f1133613c415a8dfd078205b47a740cb9b520ab45cc918d0782266c2f691688127046c39487090126033c0658acb04b61d4c3b5876f1c6e2d6c97c8ae30702476c3ea425b8196046c3948093019e34e412d862f1ec24d549b7936c84b7046c0658acb16aa293454480cf0b0e024c395870916b64c3c5a4825b15c60e043ea89ab135226d46218c81184620b4735896d1e0a32a4402879908162e0c5c483dd1a12214449c86150ec6086c18d8a6b069e26dc6e34aa1a49e4a324b6c11b0e12032c565825b15c60e043ea89b5105a26a461189ab188631bc04980cf261e002457c8b4916b629345448a090e5234e44b68b891a121024341861523764c72187c2ab0619096e384811b0196024c067930f015e1ca45bb87d3136a20b44d48c2318de2b2c558838b16922d6c5268a89141234e47ef8af9266610044b688048197046c3948093019e34e4187862f0ed63b5405787fb26aa168c2d5880b0b823cf41cb8fff0be6410c00f80cb0cf628ec909825b06e90c3e08d87290126033c69c8709061e47043a9876f0f5e1ec471b924f20324be45508acd16c6419c5724aa182361ca497c87090d6a2a849788bc31b494be69278e3101fe4caa80cc5bd0d66066480c51c1861e046c3948093019e34e438480af261e4be45668b6326ce00245728afb043e0e043ea89ab1352310c6408c23100a10049ba83dd23820d3a9b3c0af0e122ddc559838b0faa26a4611880508024ccc9e252f98126033c98780af061e046c3948d390e122a826fbce3101012a862538df713d228b45348ad315924ddc5508b7725e23abc9e58abd135631bc3cb87991e7e310c873840b006249ee7358b9e9bef1ad42c384a71bee00249788eaf279626ac4d889a9136626d43cb879918fa31445df8c231ba220b460b92f9260a20142008c8118fa1ad4395840b1706210c4288939123649ec5a88b0115d6391453f8fd526ce143c19593510eca0f14033831b006a4c9e4db80e8a4f732046218c7d21ce282c40a927b07c22b843f3821f03160d3a6fbc4a716ee1f4c35a89ab136226a463e8bbf1846305c982880508024c9c9998df715ee29c4552937797260e246c589ab135226cc78286170c2a310c6118dd10f2e1e640189290a6eb17ec92787e7055a0f141dd5333a2ca4d42987c0af023634cc394430f82361ca404980cf1a7219340f6830f25e534e63b684eb0ad211cc3168524861f024c067864d0e120c3c3b7924f18be2a5c67586b51b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x26ac63e8c43143e22045ad4a1f8ea61f8c2fd928c91032d8c58a921d164d036e326811b01261c2470880db16b6220455080cb15c61f4c4d58c431a1217ec5dc85f30be237a44af48818236036c5ad80930c9a1c243e989ab188622045718a1f25ca3422620c4eb22d1287e4d58c4316b6384468485fb177217cc9f5895f02da287a440c64d019e4b9a06dc64d1c22024c393870901b6220455080cb18822d8c57287d31356310c68485fb177217cc2f889611bd305b42788a1e9883193455082ad1882193455080cb064601fc15f8e111bd205bc4f185f909e220342b787c5082a49726f4c99f12f600e405188e11342197432f87d3135626c44d48c4321ce2efc6118dab9cd6509a440c5870c9a384439387090b9a19fc3128c3b27d62ee4946816d057e032c50f89610072028c4bd898711c226841be8ded04b71ad45c4837d1a121d7c3ea8fcf1362377c5df87ff0376102437f8cc10a6e32ea06dc0930e4e1c2412d87d3135631f46148c4301b62c3c5908b63098211743f385910b320f14069844104220d141af8ae481b71c2404987270c9a096c3e989ab18fa30a462189b1177e22046d580db2519192e4d18611133d036e3e989b1177e1ad498289ab18fa305c4d48c23188630a43268e111bd20ad415990190c9613ac2fc816f245225ec4d1899f130e23844d093ad0cba197c41b91bf20aa086406d50198342059c2fd85f909e2406489e897aa033278c8fa80189bd340646f4864aa033059c0d183c09b571c2404987270c9a096c3e989ab18fa30a462189b1177e22047088dab251938462798bcb1bfa04126d5c70901261c9c12d87d313622efc4d58c7d0c9a30a462188811b561eac13f82831c223ffe03e92d89c2302048b281a106c136ae38480930e4e096c3e989b1177e26ac63e864d1852310c4408e1105660ad412d880d0e12024c39387d313622efc35a9305135631f460b864d1852310c4408fff09d614742fc87c50f3e36aa7ffc0811ffe059c2fc4fff89e21d1c75cc56f2601384668a8de989d61d3a6d5c16f02da416469f88e119bd3456908808091030af40658289177222045878b2116c61304572845d0b221f9c86e859891030ab44408f5525661e2c8fd4881933e25ec4d0910b1345096e32680930e4e1c2444084bf16422c3c5b1845d055a0c8c5cc825b177231044b0425b855a2e643e989ab185217ec2c887cb04b5220632680930e4e1c2406784bf0d6a19fc326825d0b9a0ab41918b9911022ee409b8c4184522e5e12a820e943f37f400d4881855a2e642fd8881057e097450c8a5d15322c545938aeb106e11740f6837d0fa608646ed83c5135626c43e78f1f1902396c6708ef1153e20c4693896d809e142c25b488184b6287c56d425b9bd207b6174918d042208a441b8986819f02bc06781398ad64c32067c0cf04fe0a0c8b340cb87d20c8c065413792f600e405188e11342268c1be8368819f459425f80cb855a08d417440938236024c5b08b5915a2032c3a987af019e1dac3c1878116ce25f43c681371002273c4b48dab15d23dfc3fb4137819e032c3c1897d0ed61ebc049811b21d63102067c0cb0f5e024c08d8b590e521c242e68b6d019e31fc3268137219e48aa067c09302722bfc5b6811b01961d4c5ac8b610e521dbc71b918502f22bfc568864d019e4be40f68008819f2db45928aff152a28542f68d81019e26ec30c8c23102a25b209cc09316da046c5ac87290e12173409c809316da032c3a98ad102362d645b087290ede38dc3b6825b25f22204574425b82361ca45b08b5915a22db468a81790ea61ad454a8a59142a129c3848b25172e2d3c6ae86111e9e096c4e089bb138a20546ce8c231ba224749968ca920312e5e08d8b6116b22b445b68d1502ce1c246d482af15d2087c5cb8b6c855f45941574d1582ce05e43a986b5152a296450a87090c9a317c59284bf169e197432f8d5d1e9e096c4e088151b3a4cb45c144bf9b524a32065c09315a22d8408d87290e1202bc0658e1116ce1e3425f8aff188220044ea882d1a2a18bc3fd85a31a660f142e08b4f156e0e1421f4d1596ce2d843c68801139e3674099896915a24a04124824b15fe2d642538b251a962c943c6880113a637444e7892913a22a5452c8a151d7221d457491dd169e3c2c693882110763c7c42a8eed065e205c22b84950b2a07640734c4195fe2b445ac8b6116ce1e344ae89cf118626e47ff8ae8897f024c5b08e1116ce1e3406580af15a2046c5ac8729097e18bc8eb8d3315d24bac10f8379100231048b844bf81262d847088b670f1a032c568811b0e521c2481392811002092c12489cf13a625a44618d9d1ba204cc5928b591a962b4454a8a59142a129c88c8b4f22822ba425f821f06f2211c22b8f0b2192349c2c78d14a2832d3c5928a9514b228548eb85fb12fa0afc864cf0b0d0e2054295891d1e69409e04980cb223248aa7ffd1dd24553846049811b0e52032c70880af26962b445ac8fff15fe3ae45298ae913a647747bf93550fea37445a785fb12fa1e9c7aa90271b462ada813c39106b60d6407782d722813ffe08d87290126032c057934b1ffe4b740e884131796388a7ffc0930196046c39480af2696432496e4e119ec248aa065c09302362d6439487090b9a2db4065813998fe04dc2e6870918fe19345b38b610f1a) (ReplayFast.packedGroup 6 0x79e11a92e281b720cc48e804f2249009632680930e4e046c38480250ea61ebc3d8876f1c6e036c1b58b5b163e011c3e98b811691036e012876d1c6e1dbc3d887af0ea6036c326811b01261c9c12e870903ce0dae9278c5f0be2064c39c85aa83cf05e43268483008e1f4c4d58c7d1886079c44087e323be4df20f3c7d3135631f484089a9184626c45df8c4306d6079c3f287e307aa258c2568b4b243a2c72256c65d0cbe184430a8b21147a29e4a1340479b5212b2012c0db0c9a046c0238961004a287c9278d8318bd287e01280db008e193450f4d838be213ac040816102ca05ac4af4a1f82361c243e989ab18862d6c4b08a1f14974b949d34a1f815e04e46d4808105024e944af4025808e02bc06d872b0c9a024c393825d0e1204dc0128a1914ba2d8c58a8b2716021ad441b87d3135626a463e8881059e0dac1998327043225b445e8f1f0a2226143b2436b964e2c545b186b5106e1f4c4d58c7d11020b3c4d88bbf119e30a422e8b011532297450c872b0b9a0dac5a8865d0cbe124c75f93db1e31124e3e78577214207dc0fc90e30ffe1e641d883a9107a05fc7d1436b964e2c545b186b5106e0b3c54c8a190e56173433f8139204e020428881791e3104de9278c5f0be213ac54b85aa804b1c243e980db008e258432680930e4e097438489ab136226a46218bbf1846009409b84930bf64df452589a9184626c45df89ab1886192c0b581a706d619747c386110c2a2c8451e8a7913f22b6c8df8843133f4154693436b9356310c2e68b4b163a2a144cf832720aa4bf41b544938fce1f8c1688a1e826f2584057864d027236a404093a50c9a173409b8281a44205aa09bc67f0e1204da012c04701b6193404980250502124c525c5f30be2059494544938e121c9c19981e71356258412e899f092618445908a3d14f227e466f416b979605ac00d499f98fa2d2c5858a05163a2a14524899f0d6a439c22e81f51a322f843b08223214222443e3d3db107d0a0604980db008e26ac62189610c9a17ec3e387e7078a292c275808103420a049d84a4b8bf20334525428185020d6a4b0c02325551f1e06d89ab188617ec3f3870901261c9c02380250fc6079c1eb875f05a20f143e3865d0cbe258411593b104564b8a4b0c9a9184626c45df89610072238405194268f8f2c2c5028b1d150a29244cf845d1a4e07d478f8dda83cf2bdc4f88a3514e2337c57d4025815e193409c8da901024e943268da9051202bc09c80810e4e1c2401281e70f4e1ea4256c6a90d5e07ac2e441e7979608ac393921f03ce12f42e480f91bcd00964d48c2313622efc4d58c43185231f44d189610072261c47080a3004a117435a90e7237e19ac8cc9251059e488a0b5c7a1243d011e05780db0e56193408d80930e120afc0238a0915122d6c57c84ad169219743e989ab1352310c6118f8702d61f1c5718d0923be185483c47c795f229345448a0900fe0afc9d385fb0c2a3b849908d8282d7046c0b58b5a895b2be45448a09057e1cac38482bd163e1f4c4d589a91886308c2568ae31a12477c8da861920f112b657c84ad05120da44ae87c712bd12b62fd93a6808f036c326811b008e0af425692f4994313cc2258ca11c1912b608d864d01b6011c15e80af01261c9c25685f317de36ac06685aa9b570a24191807b1bd20fe411444ad8236193406d8047057a0afc04987090bf612b43e989ab136226a46218bbf1846287e3f387e30ebe287c32e865f131234241eb8ae514da27b45189426931327c44c44a1f9a122b824c4cad7146a29c46d58afa895b1c243e989ab188608d42fd8d891be50af603f862518760a249bf86a12461011e06d864d008e4bd438487d31352308c4d58c4302d70af41448093064601fc39384ad0be617c40b584f124ba3ae2256c4ad26fa192c7aa878b12b912b66c48229143d011e06d864d012612b402382bf0e561c9c12e8709143229745b18b15164e2c0435a88370fa626ac4d48c7d184622044c4896d15d6144419382190eca22f478f898493132c04144836912ba1f1c4d04047895a036c049804700f619344c485f327d605ac949925d054e1d2a4c4c64d051219fc19187090b9a26226f4c09702e217ca4c4c25d07f208a409bc13712c108a611482ab05d1011e38487d31352308c4d88bbf046a1934144867f06461c242e68369008e0aac7aa92b30f16091c40190e327890da611a85f3019a449a023c25d008625844d1803911c2028c02390c106d112b615f80db0e56024c393825d0e1217ec6f4896d095a40624b6ca1914ba2d8c58a8b2715d61ad422e88370fa6376c10c89ab136215dc2ba88171e3e30a472d8ce1131220c42cc876501c625b2867c04f096d40662fd93a09bd31c2425685cd0e12024c12e872701b60afc33f8333204e08d41918d8920320ba41538bcb1bd20072813ca1914ba2a645b18b15164e2c0435a845d106e1f4c0ac8ddb135626c43e788cf177e42840fb81f921c61ffc29d8799076206d465d5019846a19fc19182bf0c9a17346c482e905560a9c50f91130bf213c400c8de9834e37b46f487d29bdb314c57d4de99bd2314c5784de99bd226c45df86b5260a26a461191bf135631f460b8ce118521f8c3af845d20764a1c97e8c6a9bd3314c5774a1f98a6251a06dc64d0236024c393870901b61d4c3b78aa10fa6)) (q (ReplayFast.packedGroup 6 0x2c2a012c11b01261c9c38485cd004a2d64589804716ce033c5928b610f1a2db458984c512e604e66d88b34819f2d845b3878d16b22db43aa8a9514b21174646904d194a290c4c785370376259465d8be505f621a2023c02516da19340498047019e2ba412d8aff064e04e49278c5f051217c40a584eb09e202040b081651c46266c3d08321056248cc0b584010ea6408209cc11b0c9a04e212dc64d15421dbc89640cf808e193404987270236033c92782890be24f042758df6819f0094049864d008e033c08d81398ede0af491540cf81962a82023c02516da046c5ac8b610d6a024c3938b130e122c9422e80cf008e2ba409c90550ec24e6209cca1514b22a5457f83270d6a04e44e08969125223b46a48be10aee15d410c88171076186c0728f5e82732bfc19383d308ba1ad43f3861902721b7c4b2896f117a23242c5834c82732a548da8a151a4e2274436832707a6117439586b514b2173412d8219124a3c7c47688d1054206d47b48156808f00940678aff164a2db404987271626046c5ac8b61152a296450a864d04ba1c242e6833308722d3c02380250b9a1c24049825d0236285452c8a9516c22d643938b1316da2c940678aff066610e45a7864d06d2258409c443988ba1ad47a78611191a1d843d88439138226ec4b489291b3a233435747b188ba1ad44e789cd12d224a46ce88cf0d5f2f843578590827302bc6d4813886d300940678b6d057e0ccc57f80930e4e2c4c08d8b59164a11745b086b5152a296450a864d04ba1c242e68369138226ec4b489291b3a23346a48be10d5e1644476861b065a4f72357d0a10aea07dc0fc90e30ffe14ec94181b509250da615f833315fe1c9c5898b2508ba2a5450a825d0e12464414483691b0246dc4cd875f107e07d47aa88910f16088c9a6895c819f00945928b6d01261c9c589811b16b22d8454a8a59142a193438480cf15d225545a786af008f1ebc3d8876f008e38da357c6af097d255622e86b50cba197c7a78611191a25543b089c112d224a476849558d6a41548da8d2710861e6446d8973139a458a46dc45d18fa30a476846af95d2024c3938b1302362d6422e8b610d6a2a5452c8a150e120afc3578d09138225a44948d491da122062cc859101ca3542357ce110bf618445dc8b4f13363d540b587a70f5205b435781c320d9033e0128b2516da024c3938b1302362d645b0864d0196033c3a98c8d097e2d3a067c093004a033a065c76f019510e632e865f1f0e4c84693843910050a06156918d0452266a09cc13901020a049d2899a84b7117435a91b50432349c78f890f117a0cac5cd848b110e14cc26f40cf8c9a033c91540258236024c393825d0e1217340128d3704b62a245268b5506da2c344408b5684b7009408d8d3701261c9c12e87090b9a096c52e8a9916c62da458a935d11031f4c3c4c9ab136226a44228bbf184621a4507867905f614dc435848b037620a44888c0d1a760dae0ff824e84b70dac012811b01261c2412d87d28a330fa47dd425b9a6e193439387091356310c12d87530fc617ec44087890a3217c2440c9ab0ea631f436e8211110213144aa488180fe457a12dc9ab18fa369462187270e1217344408b81143e096c3aa9401135631f43aa9081188635544d48c23108a1e3446d86790e7a0e74538425b9356310c3938afd19be096a50fd24f1356310c63e87091c62020450f91891aaa08448e64a1f8b5603f44da882d1356310c57e8cdf143e0c549c792891c1e109a66fc76107aa1f9250fc2430c9a1c9c3848a1f045648dc4c94b818e121c9c4d58c7d1b4a22044d48c23108a310c63785cd057e0c8c66f825b0eaa46246aa8211078a0ba4148873d240e1ffc812425b9352308c4d88bbf1356310c3848a9114aa28445af8b1115ce439c8df8b810e12096a66fc2bf1356310c11a8a1f239a355250fc9a9184626c45df89ab18862a4452a8a1116be2bf487391bf19be287c32e865f1f0e2e7a66fcb1116be26c45df8b7b00b22ccc2488c97048e466a440c9a9184626c45df89ab188619342e684c5152229545088b5f1622439c8df8881249e317c5dc85f11d2a059c0b689930102138c00d832104a6337c57390551702096e5088a55152226ac621858704b5337e11585ab01fa01648cd4881935613144408954898b310c63e85870c9a1d5426290810f1a1e4c5468a51242a2c3a4aac2bf1352308c4d88bbf1356310c5488a5514222d7c5888ae721ce46fc4aa8b81943e197432f927a92ab2b9c5088a5515220afc2c385cd04b719fc12d488187d212b611a8df286d7009408d8d3701261c9c38485cd06d628245448a4d16aa0db45868b5716b62c7c3e989ab136226a46218845177e308c4348a0f1b6219e417d8537091606ec4358cbb113e24443088d5d0fce1d743ad895509b64522241cceb11010dae012811b1a6e024c39387091b8626ac4d889a9090631f45df8c231432297454c8b6316d22c54593888110d2283c33c883708ba352c3ac836a890726ac2418c43185212b450f923d18922a4452a8cdf16bd287e5a58b4d140a2a1446d44ad935631f425687552102346453a88db161d12b64d58c7d1bea19fc4d48c2313622efc6218c290b9a2a4452a8a1116be2c448df88371a320b3c97e925a89072c845918a7913f2236a1b5c2fb03ee413c4358f8d27b5) (ReplayFast.packedGroup 6 0x29345448a091366374477f8ca9136a20b45d58c8118de161c12e85cd07722b8c5978d1112f61f3c1ee837d1cde2e22092cb0d16aa29345448a090cfe2cbc2488e210fa6041c4d589b1135232046708bbf18462eac7cd8805195234448038799080206dc89887cb0f9e15fc41e88290e06205c430824703ee3f2408f812506ea0d2c1c78ae2818b1c2467280c5055e011c395802501261c9c3848b810fa626ac4d889b3177e37441b28955136637449f089ab18fa201438486b51b4a2fbc9de8ca90d6a26c45df9305135631f460b8c43100a439c262890115ae2bcc82a8e21036e26221b2d3e11886200440282ff06ca310c63e86b5182e4c141df44c595ee1314570436594a228345b1836516950efe40293bd27c217ec1df8692970303140128805055e011c04987090fa64f149de89b1177e33844d58c7d056219fc400878b0b0e097438485cd0d6a305c9828c891b4a28d44d590e7195226d44168c431002201417f8b8114bb294c56b4a358c4a168c2d580ff1c6e0204770896d86464d8a062c70919ca03141dc8047004a1c244b68b630d6a1f4c4d589b118fa2efc6d28a1f100220143c584011ca626840b789e320da0ef451d924f0976073c90183fe943f13cc65081670c6217da4b6c0c507720abc02380250236024c393825d0e122004402840105fe1f4c4d589b1135226cc4da8c6f18862efc5d58dd1105a4f849ba843912da28345728b311696415477f8da71e920f741be840b102a216c98388ad0a7247247e4496d90021e2c402840118864dd49f08c7d1ca60bfc2c385cd0d6a305c9828ca921ce25b482a897b92f628d24b6c40112da2b740b7916f1c4241b42758107240602024bdcf490816210a4b6d30527c22b844bd836509e641d465043b9808e024c393811b0196493c21c8bee818b0abc02380250236024c38482b104b63394393862508721c241dc8b6315d62a6452e8a190c4a19fc400880519521e642d185bf0fa62cdc55c89ab136226a42488e210706102c6408ce1175616cc89880c51052401c08f8079102d0ee63938625087219fc2c3825d0e121734400880505fe168c2df87d3135626c44d489b5188632046708bbf105a25b45468a51141a2b945988ab320aa0e0c6848b890a223f3c1dc8e630f9e31824b6cc4318fa200440282ff0f160ac433f87091952439c60b8c8912da415450f4c89815a029c53e84910969287e20082b10cfe161c2e69351078a1f943f387531f9e05e4907808092db1ad4982840104ba29b456e8aa3092238840db808f226222cc092812126a200c41e291c6887302bc39c90751c6d096e065825a855f009404982af087122263848ce2855f024c3938b15161e011c0128709055e2b644448b0b0fa626ac4d48c4321ce308c82a8e6b13ea29d45858a39195220043cc87d319124a42444c72715b22c5458786b50e1225b43ea89ab135231f462190e71846369482a888892db0df456c48898c4a19fc56c8b1514ea28e44fa858704ba17346548801100a1e642d185bf0fa62a9c4da8383105a0ee61ee8a1e855f1c9c065924f04b61db415880af17dd096e92793331a2a02041dc8e31055e02ba023c0250236024c0238b6104b62d62241ca5315fd096e5928b6d0e4e2c4c12d89330905096e384872716261ad4610845d18fa310c5f08df50db60b3c12d87c7939e30fc241c2411669096e54a8a59142a200440287992485011e39580250236024c393870904b6011c24144c5864e0f4c4d589a91886320446790e71846342466f88051fca3ba444f818b03020d3410c82a089072a345068b0f16aa2c845b18ae50fa626ac4d889a918fa30a46218ce1184641548da8801100a0bfc1308d2711121e6c29c852f243109866a487cb235d011e3938709008e033e5868b1f0fa626a45d58241165d011e395872704ba1c2435a80471432297454c8b15164e120c575845d106e088410c896d0a221d944c2898b1e3e1f1a023c6b50e4e1c2413087d3135626c44d489b318de31f462190e7177e308c6e88c17237e4c14654880527c2011c0678b1d15b6369c82a9144819f308c4028ca9019d011e0238b0484c31ad4393825d0e12173433f87d3135626c44d489b518fa310c8738ce1177e308c41691bf195220142628c17260a098453c8adb1703415451ac3dd06fa287e684840b1f9e263e04781872581098663e8c170d6a117441b8d1920760b3c130496fa36a08646938f1f117a1ec619f8594898b2c1456c8a75147227d4621905504c1096e012870904b613143e989a918464ef440244c584b6009408d87090f6213144b1c7d31352308c4aad3c510091ec6384857586d22be2262c25b004a1c2435a84c5184215d43e989ab136226a44d98c7d1886439c5df8c231ba2305c8df9305100a4f843d88b1d15e2240666f93208f632014067cc7d0d6a033c68c4575898a096c01280930e4e1c2415887b1010205e467286b51842200440287990aea23365298af08aeb1ad422e88370fa600b44d589b118fa439c6708bbf1a3240ec98287611dd215d23d8cce5057e1ad46108801100a1e6452985748d5f186c7b8457595e227c451a8a710fa609844d544c584b6009404984398e4e1c24577836999ca294a158c56b1201096e04980cb004a1c243e989a918462004402878b08023ffc99940cf8ec20982023c9631a52))) (q (q (ReplayFast.packedGroup 6 0x33c21c89630e120b6a21cc709019e1dac05784390ff61fcc2d587b70f4e067c96f808105b21d2a21cc72709761c242c287d31352308c21c88cc8b0b1c24067919689771c2406782db8fa626a4611876b015e201420092dd09d614943db87f2819f25f42f487d31352308c400878b05b5011e08f802501261c9c08d870903be011c0678b54808f1c2402387d31352308c25d40478e121c9c0ef8f61008d131619f8074808f1f4c4d48c23100a011c99a84398fa626a4611880510021e6465489b31ba21ad44d88bbf260a26ac63e8c1714a62bbc68c8837059e10e2023c6b5008d12ee8c1880483db214449c81ec88734f8457b8af11e3a3c2c8a2411f804a047c7b092ea877f31f449090b30dbd0a06191876b1c220fbc140411f82360094049811f242d0ee690d880286cb0f1c1be8426823f193408f81df8ed602bc31785f30be21fec14487f30b5613ac3d38a9726b60fbc350411f823e3d84979411f9ec21c2439381df023d0c7e579832715b90abe57b832715c108a658386591615047e3e989ab18fa305c35a89a9184626c45df8ce10c9a1dac39587df0be208a408f84eb10061bfc8718c8910324d5499a82fb15ba2cb441b886b0442214449c82ae83bf3d843b580af0e4e1c242fd87d303be047c32c8b1d08ba0562114c64d0be213ac3b593550be6052c3e9811f0d6a011c4d88bbf260a26ac63e8c1719c2233c39587df0ffe14ec3cc82290cbe0c7c22e88371a3240ec167883d19722e0c7918855131a07b218fc5f302962bc47f78ada855f3c8c0f6422995ee3fbc57041df8fa6047c32686b5008e26c45df9305135631f460b89a9184633842fd86351942077c40186ff21c606ec17d8537266a117441b903b1bb607dc87841df92fa0c8c2fd86b50fa626c45df9305136637443b5872b0b9a1e2c3ff853b0f323d540ef865f04520a0e05680a90d1d08a64be82bf0bf61ad43e989b1177e4c144d58c7d182e33844d487df0b9a20f465c8b8310aa26340f68af1134602dc1148adb064e22f42c2845109161b6c25885590ec908a64be82bf0c6617ec4da882d1352308c12e8f7f046a0d641bb8395217649d455441ed8d6a1f4c4d88bbf260a26ac63e8c17136637446708c2908ba20dc68c8ddb0b321d942bb8f8d00d215648dc8219096e049c07341df8fa626ac4678af7150a2c7465d845d106e06d46ed82110f9e0eac1d883c523f9047e32686b5008e26c45df93051356233c4d4876b0e5629d45858b0515de197432f811f0be213ac9aa8ad9064e22f40ef87ff081a1bfc65c89050879077e2f9812582963fba08fcaef1352308c319897d023e506c401411f857e197c32e8a750d6a26c45df9305135631f460b89a90fbe1e6465c8b83120a263408f8ad9064e22f421e8f8d192e07dc8e186df0a1e1d9208fcf7f0959011e3b58e1123660fbc19182ad045207b48c689a2804b046c38485cd004a011c08f8b5918fe2db208fc5cd0e12046c0498727004a011ca0e811f06da37c498a411f9a6e04945468a51141a2c3c5af87d3135626a463e8c431846352408f8e011aaa06348d041259a6e09740ef8c21024a124471087d3020e00f44d589b1135226d463e8c4321ce33845df8c231f3620b460b811f191246fc5078c97100a091c20081b706ea023c5c18377071e22cc40a9207063e0f7412dc187238d049659989fd14fa04920efc9f514ea2c44092c78d10023b149c1411f8ec235dc062c2cd0fc9011e012811b01261c9c3848047018a285452c8a9516c22d645898b6d0d6a308408f8b4f024a2bfc59a849103be294c4e789cd12d230fc6ce8c43119e096c6d28d491f3a16e466f8f8717de1e6440a8ae9170606c499441df892217ec92782bf03be273c4e689d3187e36746218dd11f3a16e43f386890f3206ac86141df89221ad46108801100a42fc3cc825b107a24cc4ac88611dfe1a247e481df1dd1096e63e8c431a922402092c0c5023e2d3c38480930e4e2c4c0128b6d16c2046c5ac86b518422a5452c8a15008e04944e789cd12d230fc6ce8c431b4a352450f825b166a2fbc7ce8d11200e2ba43cc857f1cd6415441d8d27102e210c0fa81a7133612ec51d8bb884b717ec92787e70ede0c8c1e28280824b047c0628047004a024c393811b100220143c58401024a05bc4f1906d1476493c25d8439039e02cc2e585a2824b394c87f899b0ede38dc279924f20e9047e38480930e4e0314589802516da2d8408d8b590d6a2a5450a80470b0e173433f82b1166a124408f8aff14a6273c4e68969118630fc6ce8c43119e36946a48c971982091c3c58cdf146a34442dc8ae927161f3c0838fcf07a206041bb8cb708020dd208fc0930e4e03145898b610236011c59a84910c4a4fac1588709004a2d6435a843904b6047c4e78c3f1b3a325c6608a1f048e1e2c2dc81071fbe394c2d1837513360a0c4f1916f1c561d149b1411f95d21244312867f16da1ad46108a9514b2097440088050f161e642d185bf156e05241bd840b107a32e4047894b123e22cc09288e5121224cc3588d110b72048408f87cf238e1d8480041258cfe2db42c385cd18fa310c6a48d09171218743a98179225a25b404040c5804a046c38480c50fa626a461188052436046c0628b5b004a1c240498727161a011c0928b490fa626a4611880516aa20043cc89ab1886) (ReplayFast.packedGroup 6 0xa244cc82b51c7a0f040e481671c6e05aa0e6cb7116ba2dbc38485fb0926314c0e68b02897700944448b6e89272dc45b78709149e1f6a0e6c5fb16e207343a98e3703421f4c4d588251aee2f4c57641cd892638440e6816b097626642788cb0839b05b40e68c5f0ab30ab41e041cd82da0ef41e081cd056a266406885f90342259a25dc16b1f262664159918c892718ac6d48e3707720ab43cf87a11f2605b41e043b9855a38447aa918d13310c2631490ea85b70c241de4281864e22f2129c0d31af507b676a87f3172225dc0ca92ca83bf3cf42d540a5814a26aa099c4cf05221d0a059c01d20b1024e71b87a11d45011e63e8c810b1a2482012c11b0e12024c39380471a6e02cc5b08b1316ce1e340ef8025026618bc02380b301261c9c08d87090be2389439c87af27a618bc2f985ab019a1fec2d185f123ae05b41f7926b076a3cf474a84e3026204f44cd8e2304a60dd2099c04701662d9c5b0878d01261c9c589811b1a6e1c2409981df8c9a390c4e78d9d19822cd2099c7090236024c3938025008e02cc0ef8b1316b22c9422e8b6716c22a5452c8a151a6e09740f68aff05022d3c16d89cf139a25a46ce8d4b17c228fc099886903ee1d6424582a9044642844458f9512410b6e8a78afe85032c4c592845d16ce2d8454a8a59142a202c8ee8ae9064e453c4e789cd12d2367446783bf147e04cc3a9848f1fca1fe20f6c0930e4e011c0598b13164a2d9c5b081ed24561f1c72141eda23200920efcb2516262d645b085fb0c524bac5d78b348167046c023802501261c24059864d0d3e1c240ef864d0d4d077e3268d370fbe1c9c12e870903be18bc87591190f5e02bc8eb87fb0b560f1493580d309fa1f4c4d589a9136626d463e8c231ba220b414093e103da2d7c5728847100a20042048793260d07b63e989b31ba24f844da882d1352308c4d88bbf1356320463e8e43182e4c14573837d1f9a01e401a832b100a2004654840b081229cc5c18f2b24a1077e69b825d03be1f4c32689ab135231f4611828105b62a345288a0d16be2c846a58d19100a20043a987591e8a1e2c3ca879315ca236c1dc81ed16950ee640586730cea1ff405a926b064215ac3e242db8c9a316c4d44281961e390c58841df8b9a17ec319897d0c520afc14040b3808e024c393811b01661c243e989b1023f2efc98a40b38e12046c0498727004a011c05981df023e38946e1880b1352308c979846685530c9c10c88db1aa6248208fc04703be1c2408d80930e4e00940598d3704ba173415482db0f1a047c2f990a31c4a16ac6e187af03261a844d889a9136a1fec78a9213177e308c41683c5260a21a472182470f120dd405480ab06ee10ba08fc5cd0fa61e344d889a919c22efc6119305023e390a16dc04703be1c2408d80930e4e00940598e251b86202c4d48c2305b90aa60498727008e2c440ef941b1d22370a0efc7090236024c3938025008e02cc5dc81df232a17cc2f88e2502da1ebc3d387b923ae1fec57283ef24d60edc1da837d1d2a138c1549233016907b6309840b14f5077e01287090236024c393804701662ee40ef85f30be238940b687af0f4e1ee43fd83ef24d60edc1da87d31d2a138c4d48c231c86264c919801a83bf0094384811b01261c9c0238d3704ba173488c87d3136226a4114854119c22efc3ff8c89260a20643c48b32823f1e2453c845d207502ce69b825d0b9a17ec319897d0c5218bc15f87d31352308c14080b306da0ee2059c9b31ba226a461189b1177e26ac3ef825d0b9a047c98280b327c2390c4028ca916222d345918afd03da3f9208fcc2918fa2a345288a0d161e2d7c5908d4b08ba20dc46d859904222b940699126816726a461189b1177e26ac63e8c17260a02cc16d89b1177e4c1467089ab08ba20dc81d8ddb03be1f3c9828c7d182e233c5a68afd023e197432f833309250a063e989a9184626c45df89ab108a34dc1cc828115122d541b68b0d16ae2d2440193250dfe390c32e82fb091621ac44f8911087b41ac69d4281936637444d48c2313622efc4d58c2918fa12ec60b930505024f847218b11169a2c8c78e845d106e236c2cc8211087a2b9a25dcc2918fa2a345288a0d161e2d7c5908d4b08ba20dc46d859904222b9421ec0d3266d0a064d58c7d13622efc4d48c23182e4c14059828105b72c8c53c81de850326c45df9305135631f460b8ce11852117441b903b0b32376c10880d30f9e447408f81df8f1a1e2208fcc2908ba16645a68ae711b6038c1df80cf8ab220cc86740b394ea2c445858b050cf2283c43486590cba197c6a582fb1972210c6938905093610f422b93da808f0094049872702361c243b580af023e011c5b08b5916261ad406782db15fe077c14089cf139a27546ce88cf105a15d457484bb164a1fec70b87f30b56101c7f787a71016067c0a58b4f010232847778f5513362adc9ec80b28aeb1dac057935521b21edc96f44bb864e120e47684398ae22cd2140c2db0905077e31782811649033e0498727008e2c4c5b0811f004a077c59280cf0f8e120a140c45d152a285439587df0bf625f431482bf169e294c4e789cd13a624a472d8dd10b323c7434481831e31033e14091b2808f047c012809302361c2402380cf0aea0b6e3b580af05b64dbc03e807f25be1ea496c42db92fa17a499e40cf8e12)) (q (ReplayFast.packedGroup 6 0x4dc0b5812b0b0a2c0c1e28b6f0e12090c57693f1064e3d0c3ea8bc115aa26ac0698c7d1902369492985ab16062bb438493f10faa26ac6408d2b0e4e2c5c5308a1d153a2ca424a8f6116a6033c30782a8892b2c0c1938a61143a2a745b589210b164b42121c02502362d745b286b5026e05ac0958585078a2dbc50e8a9d0e1247747bf83f307ea2d4c3c09239015e12542f985ab04863c5406980fd0d420d4c4cc8abb034e484c0fa87d30712078c4d889b3136a2efc63b882d025210bc21482f106ea091c64b8bed167112560b581371efe009408d8b5d16ca1ad409585850f0202bc3f987b70a4a133c27e857516d647745a9833316060f145b7870916521424186cb530e122ca43e989b5105a26c45df89ab18522d7435a8a61143a2a743938ad5070e21d496a830d0c263c8c693883b10a61a0498582151e3e1654490832f112a039c45a81e3092a10a42028b828d03115c2c48921065e0cb45cd458596de17ec317863312fa18a47bf82bf019d04ae0b58137004a046c5b28585026e05ac1f883ef247200944be8bb9133249ac3c080af07da046c2f9812b0be238941db83b502da1ca427187a70f7248cc7c94585a4d61e041f883ef247225f45dc899918822dbc1f693f10b0a44645a9416b826e35cc0b58e29077f00945818b5302362d745b286b516de1c242fd862f12fa2ca415f87d3135631f406786811a961a9c186c7090fa626d441689b31ba226c45df8a61143a2a74253872715aa0e1c96a830d077e07841e5868f0d3e10a21dfcd27102a210c48e81db23ed033e5a9870916521f4c4d88ce1135632046148b0314c2287454e8aed27e24dc41e383271f3226e46958f530e4e2a7c4fb8219162e0efc06788808d032dbc15f8b030fbe2d9434086a7895a1ca2340cb530e122ca43e989b5105a26cc6e889ab185217ec5ae86b514c2287454e84a70e4e2b541c3868108be49d49858599157608446b246818bf61a0478581e107961a3c214852d08061a7e2028e408d0331f42fd883f13161d9472d86dd08ae084444a80b70f7505ae09b8d73004a2d4c5b78b65023605ac0f3831727e2161467d87af0ff51616576870916ba2dac5b787d5135631f44238c81143a2a745948d4b057a184c41d83b90e4e142658b845d0d010ee65768b5d14c2287456a9353043e115c2c78dcf06960cac40b42bd96de2dac38487d5135631f45ae8d4b15da211c4d98dd113622efc6288c8118521ad45308a1d153a4b447cc82bc862f475c3d790ea83cf00945b5811b16ba2d9435a8b6f14c2287454e87090bf618bc319897d0c6a18a459482bf16a61f4c4d589b1136631f46408c51177e37446a581e715da4fc47b792d1057b2c5c3938ad526a6087c96a8457061a474435a8d27102a279c47f8b9b123a3cd432d90cc83cf1c240128b2902362d745b787d3135631f46a589b5105a26cc6e889b1177e30a415f83990fbe2d9419982bd03ce0ef41e0840105ae459c1bb842903c60e4455d41e7804a2d9408d8b5d07322ca415f8b6f0e121f4c4d58c2913622efc4d98dd118fa352c19982bd0d6a052c0b7831703ce1ca218bc3330e121f4c4da882d136637444d88bbf057e0e645308a1d153a129c3938ad5070e4b54186831703c2212421480d3080209ea18bcd27102a3d5c421891d03763cd2186c78f0dfe14dc86442bd8d6a298450e8a9d0e12236478590b5031207842c985990d1e1174296855b162e246c39388ff1e3e433456a416b8ed616144be83b90f4e1fd209bc02502362d745b78b6516e212ec4e08137078a35545b5816b06c614241fc87e70fca17ec3a982890be202bc77085ab04861e2c3a380fd06aa266455d820f0712091c4b8416b96e20f146aa8b6b057a2a843b78e1102d607345b842bd96e20f146aa8b6b16520af4186875305ce1fac25f8f8e861b2dc41e28d5516d60a240b5cbb913320ad40b5816d082a0f0a15ecb71078a07362fd87e6826f12ec4e088e711a200945b8811b16ba2d9435a8b6f143a2a7438481cd062e2c0c1e68d811aaa1d4c527875f0ec214242c385f3029604dc5a98f871a4e20ec40a889d10a622b415e8aed27e23d0c1938bc123923f0c15042bd8be213ac2f98289015e3b843d587470b56090c54b830d133104de05782bd026d142608d802516ba2dc425d89c1160636043b0875f079a35544688b650d6a2dbc5308a1d153a1c242e68b29236e349c41d886d111e14243948b1704ba117441b87d3135626a4614869312de088a349c00b065a07e49f4458d875e10140ab4509921e2ca435a8a61143a1c242e6872715aa4ce41c389ab136226a45df8bab1672155492a8bfb065e0cb426f8b9b08ae125c45a4317823600945ae8b650d6a12ec4e081cd0b0a046c0128493097627045b88a4f0fca06341ef8b8915da2dac1cc898116ba2d9435a8b6f143a2a74384858d0be20c5c2678b5317a21d046bb86150f2207e48f243178b0e046c0128b5d16ca1ad45b78a1d153a1c242e6867f16f621f47e78abb162e14342848389062e35222c6c49316e20e645ae86b5143a2a7438485cd16521864693889d121e1a4c5b58b5d0d6a2dbc56a93390b1a26c45df92d48d272ca45b88a4f16ba2dbc38487271a2e2c5a2c6cb710c322dac5278b5d0d6a2dbc99c8a2f1356115c2c4899d1aee07ec14f873d0e821e3c26d45859772) (q (ReplayFast.packedGroup 6 0x25ec37749d9880e25747938fee80ef121403b49b98fde39fc7bf499b85be1f24744856e933308e46f9481d8afe20724c4c23322c1258e203896292fb08441b0497ba6f225be9ea853f0e9d07c67798c94838706940e181f092c70f34193896292db12142a984c292cf1b641a6496386f6038c4aad0051e7d24b6171808092170c1c3d14103819a064c08149018f9e2ef41ad48ff9936418246fc6b508ba40742c848db96462ccc4748b4c8bd317a455c48cd88ba2c5a2bac0190ae922d61088d40914f124465f4889a0362b1243ecb390f1a2cca426d20715d92126588878d162d20de1b68b5c904b2c8c3c68b288ff3189c27185f08fd724b46bd47c78f0a18cc3f947bb83a627040839028862f039418b47b78a9213da3d5cb4d03c62ad23c4c239224d1d1e1c48aa28d63065404046a7884e10a417681a917d11a7e28693108d2f2b8c35a8ae48d2707ac355468185ae2e622f7cba305b20ff22f4cb27166e347457545a58c222c822c2c381140515de5468c8914e915d600d801d12bd14263ac89a6897736145b4449595f62bcc577931f1a210efe2798696877336049be431781ba27da186cd430cf10c263e78ef085631ad415842bd974a1fda158cbdf13ee1b6a0f6c5c10b45079e1be8ae482d708d4040411b80da253430f40cf856a083a049c19903360d6a012c02502d61c9c58b8093019e19345b78b650e12046c3178e29078a079c3d780af0fa626a45d581ed15da4fc47e687cf1a222ce20f6c093023618bc71481e70f5e02bc405816b0e4e2fba0f3c62f03d9046e012816b0e4e2c5c12e8093019e193408d8b5d16ca1ad45b78a61143a2a743848b2908ba0ac45a988370fa626ac4d889b318fa33846e88d191e163c741678d27107620d40f38aed04323c7c03a80dd01c6451a0f3c11b004a2d745b286b502d61c9c58b8b6f16521c24067809305622d4c3e989ab18fa346432689b31ba23c7441b82cf143a2a74785883b111e349c43688cf04ba173419981e704462c0c15e91430d250ac6594864d23ba4fc459c87d91b0e09020b5c02502362dbc06780930e5205ac5a984a715aa19345ae8b650d6a298454e8709070e1f544d589b1135226cc4da8c7d177e2eac63b8dd1105a369415885870c5e16ac71485a301a60f1459c85c11576078c5d489b71f121a340978129036e0bc413582650dbe1c045f1852f1e121182158c11b004a2d745b286b516de2b541c3870901261ca40b587d5135631f46d28c8116520ac4581937113720af42ba8e2916d60f147bf8d4b061a1e042b484cf0a490af6049811b004a2d745b286b50b0a0efa158c02502362dbc06780930e5205ac5a98ad5070e1c243ea89b31ba219345948f0b16ba2d9435a89ab18fa369464087df14c2287454e81e715da4c2410f8a7f0a1e115c15e872b0562468c2009270857b2dbc5ae8ad50d6a2bb453f87092612143c1c387d51356320463e8a1d153a2dac15e8847077220ea158d34b25b9079e04980cf07da0c5c4be85e903ce1e0c99e416b95aa2d7438491dd15da0e043ec816b1355098e4bb87f282d74774576880b190226e41848b02812700940498727162e046c5ae870916e22d9435a8b6f02d62d4c3e989ab18fa35246d289b5105a26cc6e88c4318de0974067864d143a2a74131858705622c0c6d383cd18a636042fd87611076205442988ad17de2bb49f88327239224845e08493817e03a2158c709004a046c5ae80cf0c9a024c3938b1702d62dbc5a987d313562dc45b286b518fa36944d48bab13622efc6408c4318de298450e8a9d05622bb49f883dd20aa2ce44858d11200e44ac2bf89d885631c245ae864d0e4e2c5c5b787d3135626cc6e88b710d6a31f46a4826317de17ec92780cb0925098e6218c2916de2d4c5b88a1d153a2ca43088f0b08ba209453b908710764b5c2cc8853048715dc073416b8126009406786730cea3e4c1908727162e2d9459c849116de2dc4326811b16ba1ad438484950fa626ac4d48c7d17563e6c6d28d110f161f3c2aa816b15da4fc41ee8fcc82d7505c2d1805926c61d4c1c78242812700940498b0316e2046c39484a715aa033c3268b5d16ca1ad45b78a1d153a1c2425d9339079a256c4e089ab136226a44d98f430fce1f9463e8bbf17562bb43b08da502d62d4c158826316ee2aea0b5cd3316722c0c5b28a61143a2a742e68b290aaa05aa049c11b0e52129c0128ad516e2033c3268b5d16ca1ad45b78a1d153a1c2425d9339070e256c4e089ab136231f46408bbf1b4a282c0498b530562098c55d8b770b822bb41ee821f069e034c252cd090bf61692131cd8b03c6185430b82630d190ac632686b5143a2a745948df50c223c2c3438263902a24742ad852f26c1024e5b78b5d267226a45d589ab16e234cc33986751f262ce456a864d16ba1ad43848b290aaa3d6c2d98497094a0ac413191650125098e5ae8c7d1bea32046148ad516de0e1c5308a1d153a2bb498488250b1e098a252cb5d0d6a31f46fa8a61143a2a7452791b71242030c426409385620acc1e08d150bde059c04944958ce619d47c985fb0bd218ac6d4809309250aa62e084a484872d9435a89ab136231f45df86dd1c76242a0b5c6b512420cb41978c7d1bea186c693890f0d022e6c52188a6826f3c7c46f8b9a82571db462040cf804a046c5ae8b650d6a) (ReplayFast.packedGroup 6 0x4034954867b016a19646eb8c2d0f1a362c4d1878b144b264c5508a24a32f325495451958b7e3e9a8a1cb290c222dc28a0c0e10b25338e67188008c8b147c1af93b10b4219127b9c54d09951a5626b878f0e75014e02981a30de6147c2238695010133de6218c290ae6445c3f1859105a206242878d27104201b442a88fd131a33dc7b980e7067a45048a189209ee7003405e8f7299ef30a42b985910a1e23d422e844f0ec6450407380bd017624843988cf6a28330a42c8850f1f3245045cd5191801a02ec67b903722eb14cc26e4ef99df2274a839d1751981418e8319072a31b194c8525075879641d2756cead1265460e5968571163945c632c8c9517f23daa719ce3322262c62527ca4f16e145be59e8b450eaa2d028b5d1150b2a458e58a845d16b538ce8898e329aeb2aac6d18b2c8893112409741efa0da35d41de41bf833606fc0f74fbb9f7602028b0c23b0101457e3bd8d2ea29f08441a7514799de0c6c06f8814891f122c2478b84a28b395c5a28b510bfa2c9a3fac7f50fe60fbc31e5143a13e1b0c3b15141a0a20ca43b186c5124125561ee8954a27b014c94248b5916a1652899c1cf0cf5272665c89050ae23d6c2d989c9001a1272896c6b51aed44963858b93183e325a886d113221a164a889c5730ae22caa03bc5fd0c9e01da886ce570bfa2d1287fc22b04aa0a2a878c383065603541a54e0198fa462410c884718861adc7008d550d3e0cec1f2892110763c6c7e74077935626a44d98c29175637446b380370d0e113403b4f51817a06245ca47a599f61e943fd45179ea21bcc11d8233245a145c04049619016431a340c68112c1437614f8740919b2ca44668b5ca0ff41fc5924a278ede289c3e050cf84761bba866c5611c8d432e30c8814a1931d6c3ae883a9327007400c801b1325430e11986eea1831c4c3ec456f8e4215ba720c16d1c8142ee3bf87c2879f2e6c40b8d2710e20a5c1e790b582ae0eba859cf6115850ae616b82b8a143126485050a3808200f48998a40a143195c7b54ce79242339a84bc0d32239421622e8074a0ff2c4c22e8b58970f2c745c38b4897b32f6411b8080a0eb0f2440a5061807a272282cc611274141365a58711161540fe7b48b0f205f1c5c5aa502996962c74585824116590b5616a874ca04f0c5421747b58f6a0c043a55025a4b21f52691cb931a462ac2810c39300aa0a3280ec9ab25e1403e536900f14d1406e02a89269fb32d6c7ea8ad282e302047ec817083db2d6c64c8b6283bf07b40ef501984661bca7abcf5715f5401628685070d0d40065b486b716b53ffe02b84c695433c245504f4784763d1a0efc1df0be53f96596881916913f66317877926e53f0e3e783aa9f473da438887130ed241a45604f95864608d41474f8f932e1e727b8c2310ddd3da6385871116193d9662580810ff60b8c3774bc397262f0c92842e586460a3c17287c29ec30e549234f5795ca0f4c5b14f4f96b62bac53f8ad29e8b2d9c5ac875516d93d0e38b871915813cd60f084289e574cdc1f482d707813c9e0f18ab08ea31ce43a84f1d813a37da6dfcdbf100137de6fb83c29e130ab43b7874a9dff462477f4a638e76298c4014eff9eca2c42777cb1f165e2d749738f6a909321245874ee580fe189c9464ee18d7a1cf2768c805199a1f9216fc32505aa0b7c1dd4ec5a2b617ca75cc3231d113aae1568f510e9d3a8e897842893c704140b689e30606025a082c09d013e041274fc82516413a565088a5515222e7a748ca09149a2a245cf428d8642095c14642db85b60f02743c7c90f7e0c1c19248ff8c2223fa737c75515cd396e3f387e509761d5497248ff91fe3422720c5f9205e17ca71dd395141d38c63fd852524d5323e3468c8f1c8511be23786ec80e701cc721412b856a38c492b879f003605b41e0812b22c92f1e2b88bc69c631e8415992569c5b1df47164e2980f608ec5ec4e258ad2131a708d16522ce0d6c11d80f9010102be3b88fd90de602bc3774e0f8cb218442b88d09212e27044e28929187e37447cc900911d229dc76b89c89bef41b415c4a13892e284a6f8cdd113fd1f1e74f87c724d537a60ed868c9bcf010401e803f20fd041627981049b9f125c2304dab900a2004200878b1ca536966668d549b1330a462189211b1224026c1c84f01cd35ce5fc82409a0f341c55d49878032007400d89869acb3e641584d538b8615b47434d519a4e20ec5cd888f01ba0d241a683790449350e43980c09a8310147f74d3381ca184c2c94d2981ca164a671c57319c520e63ca88389a2f19fc0024ca183a2328268ac72124692066386881899ef15cc94a4ceba59a33da672c80b198a18f493e49e78e1e279a671c02b1d5531a629d8c6883b33b5c0ec4cd99dae430a65fc7931dc932ee0559084971b1c745c64cab893232aa65bc02d214132c6312936a994b1c749504ca1813a4b12646c70b237d31fe309903e98b71c3c996427b80fe09ea620c6bd25a9305e95b814297db0df4886430b8d820c2a15bc167056d2fa6193935897a71c2c3ec4bbd8702373a1cdc50107352ee60509224974b14048654b998b4245aa5c0c44719b1014e173805296ef10140ed8c6c953f02a4055842e951b1dc43774a778cb629ce0ed8688946b10243cc8806945f19647214a1f8ed22f2a4fbc0bb054127d63b8897b8dda))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x472405980392336268201ccf9300921024205801d003600644708039080e4aa404a866b1706244444f8e2305163f441c387130fba26a461180431c1226c45df8a13199626ac4228c430146264c35e8d3b053e0b1401340a39c46007400c801b009210047c98407128e4aa4051803905163f441c387130fba26c45df80431996284c204840b11c202543358b83102615fc49c91c9016619344d48c231c1225044d58c430e5612fc77282bf26663a646848b890e02144475d8762812b010c711828b1fa20e1c3898f051f25010e00e8019003601247c98407128e4aa4204840b1c460a2c7e883870e261f744d48bab184626ac47a88e100721e5c3c687ff1706264c4888043150608f43de857b12be1ad44f789210166030c8cd8df921ce34fa021c095003a006400d804908023c347c98407128e1e344c9878b1e1238ac14582df06ea010c96c807d056e4ccc96e935103de456c76285f7072e066c33d874526c605020b8d0050b21012600e80190036388c1458fd1070e1c4c7c987dd1352308c02480431006465c05982e125520b4c4a0802502e21be42489255130e22e44d141718032006c00e8e2305163f441c387131f261f744d48c23100a200c635919705c24aa41698941004a1e6447080390cda2e0c05980490086028c0b889870ada22e449389a30b86495486f900d0d821afc084881282e33e4c711828b1fa20e1c38987dd1352308c401879918d6007400d8019007223844029197255219b441e88830cf2264c1698941108602cc32689b119c231bc02180a31e1a33a48068a25134630ec3128b7b0b7e17c474c857509d63cfc0b889a0944b0e1c3ee89b5105a26c467089ab185242dc80581e51a4e0c6c21642e1a552006c00e80192196268c711828b1fa20e1c3898f930fba26a46118803144a1bf43e787cd232e02cc3cc878b18d6201433c89b119c201244708043014600e4169866d21be25045c1883d0186009448888611516043c67489870ada131c170844d10164bfc4438d3f0c32137a865ce2305163f441c387131f261f744d48c231006289437e87cf003a006400d919701661e644028c6b175626c4670804911c2010c01c92a905a619b42db8941107a030c0128861021e22e44c38ce9809a44c2512c7cd1c463e4c00e801900360a2c7e883870e261f744d48c23232e02cc4d88bbf0092010c3818a2513464aa416984911282261c01288b8944b388c3e6828b1fa21c4c1c38f930fba26c45df8703003a006400d89a91846465c05988030f3231ac40289b5105a26ac614804911c2010c0518039255242dc1698491092e19b44a089870e022e0c012856d1d32131c672844d1a7e4bfc40890ca8e031f34194832b102e2a2c41487990e0122e62de8ce88c971dc445c428b85163e4a20bc71119ae1cda1abc5e50a0a1f8a145c25d003a006c00c88e1014600e478680950c960a2c4d589a9136a310c64088f518462eac41683571a7e468c20b8401080e102c204837506ee0e4c1c7900d1d324aa405a8d0907ba2e244f590490a22210c5c188ab122237e48d98067144946ce4a285111a4e187416791b09bf315ec3318ecb0b6610ec26e4417803a006c00c803901462384711828b18de0d5c69f91dd1352308c402864d2366105c8ed8df8a3bb0df479f51dba346264c32580b31d32032c25f51b386ae34fc1458c6f003a006c00c88e1014600e4786809506ea0ddc1c78f3f1d31468e14589a91846468c33c80b4a3470d5c69f828b136a20b44d48c231356310c12e801d0036006447080a300723c3404a8401081610241ba837707260e3c8068e99255202d41ee8b8913d61d6c3ae88431a4e22ac512c1dd238d0d5e14589a91846192c059801d003600648cd83570f1628928cdc40723450d5e32580b3051626d441689a91846388c05a867913261dac6728e9906fa0d5c6fcca8305a64aa21abc80b0c5200943fe87c1078a0d5a512c01d003600644ae91a285170a2c711464b9c460a2c4d48c23144a4fbc6fc864b136637445d5867f003a006c00c88e100723c3404a88050802102c204837507264aa433d80b5201a28bc4f581e31326210c7c4868d1cea246c2ad91b30af22a0a512cdf91352308c512464b9352308c69f864b144b1ffc8cb464b9352308c4d58c430f1619fc00e801b00322384051803927de2014205919b1d3219ec6848839144a192a6fcce23239237e414551d187da26628e4c659255147065c587faa18b1af48624ef38ada4822764c8031de64402627c327189d254e3de86631bdd1dd631c8ed48aeb03ec0f5814086a318e42d3428b803a006c00c8043012a1f5c3e983770e120e1c1be80b512a63a64385828b047215d211ec01d0032006c5418f0d012a0b4c40084010f160dd43ba87690e922e0427a8edb0de601f43918173047a0d441de49ef950615ec7c986530cfe0e64395801900360074470803913de38fc3e98ec9135626a42ff88f518462eac63082d30f7a00dc17f81b71706244405a86b5092e248426e80c31d953b267c980b3150638fc3e989a9184630e417f8653136637445d589ab11ea006400d801d11c200e47b18689035a2e0c63392a90f7a15ec76485e093df007400d801913dd1dd63ba920ea34744644a351a18afa1b0c490519b8cfe3c3400e801b012a006471191970802101c1ba89470722) (ReplayFast.packedGroup 6 0x293c4c784a71e8a3da49458d3719b640bc93987d30922379c4d589b11352339c6558ce1177e308c5d58c89232e0bf498a8a0f1a7a1cdc72f8b830186244440984df08a2221a17ec70305fa1bfa751c40b1d45263e25387df1e8a3da49458d3719b649cc3e984910afa15fc4d589b1135231bc6218ce1177e308c644930519821c0c52782fd106e490c69e87611e922a2c910882922620f8441a87e7009e0e244c752038722420a86dd0db0fcd0e8607881448507193c30089ab135226cc6218bab1ba21f9c16888f50af616d49018689050624842f081ab0186349c1d092c2a52b1d747218679209e283a93bcd3725164c1466d902f250649dc6208b569cd3183473452938bf60242948c57b16f94a3618e842c99df061c677502f8ebe1d6c5ab4c258fae30947044d0d8af6180468685b29ed33da4817528b96aa1d545af4cf78c0e33da943c72d0bbd49ee93d8b48a5074a0c5ab87611d294a0e3ae87551d2149ee3aa8b4ca4ef1d543b08a9124422d7a8d2c66d234949ce5998755165d49c65918755163d499e588875516194996933926515a5499e8d89265870e3d12737ce6f15c5497655a87551561496e4e089bb18de308c3eb88051686194c5a751ff864647fa696c6870d12142c6965257817e0362882cca90f2e44124c7c9a9184626c45df8c8d136a20b44c789aa8eeb202c3ba44b788ba1c5c3e591991a32087c11082191e3e20c469385110a16166425b80e3009d31163e98c452369490e3cb8c18a47b19a42058804a4730f7488b50a98da242a2848cd7b0b223e64848523783ae10b26f4c65f1bd136360f186010c9e36342bc513da3ee44f486c5235892215ec48489330b6e2fd408591309e9327040188659139e3d2469e8842808f08640239050a37b1a7c8de51918a760bcc4214e5188c639442ad408b8ae617842ef919102aa022c26e52338c3648a60708d0ea44b1f5c4d58c430c3249dc16b5223a36e007469383712172200a4c7c98f24413c0e0c38f02a443439c6468b9e9a7b102c69e521f83c6321290ec65f225e1a2267bcc2919ee445290cc381177a0d2c1a7908f0f9a0b4453f4f4187021c647a086df25c23c64168904aa21b0cac06e834a808f1f2c3e7804682bb01140ae80d09f4f16fc2d38fa701e13d4625485909e3b1ad46fd44498892164a5cac02b172931a67a98c6887731f7c1dc4e4f8b0e443254dc02b1ea1258632c8a9a81671af405947b586f6393a34ac6bd0d290c1e18387b482ef05a478e40f78c72258204bc0f7012d058e0b1809682bb057404b416982d2025a076c0ed012d03c6078809681df03bc04b416f82de025a066c0cd012d02de05b8096804300840bb4173804205ca00fc01f02e529ce2fe8a7288b315cc30284591bb5485e07d863b08ee16b25bcc05516f148560cd81911a7d484e5a881e3157148460af8302a317450c5a94c5993f2462c62c416582ca025a669c57119a61f5a667c8050bf6333a8a7c57118c1376630c83dd136a20b44d58c8118de34e442191bb10fe46cc0f242d78ae237643eb41a18ff61bd41e2914e8073068470e862f01ee0b5c01c4ff58bce3fd426e520f8f961f8c2c486daa3f31c648fc52099f122dca901c185031a1a228fec6631ae60b4a6b1c0fd1ac536e63008db8a3f718543f14b958bc2177c0be8435172947de3fb86431e6d1e6e044808b0f35328e651834692ff3cfc1ee897ea3eb03f484c4efd96963bf45a951e783c21a3287dc19f05c60d541fb4787a4ce38743c390faa3cb194c72151db89ae49926fdc4911bf6344267dcb3125022cca1a8cac1158a3444566426399f618e41318350a393101c57a40d181a2025a08ccb03064e2bb2022c1190089245e299829f114a245c0478669073538b63908e2ca3632b3c3aa8acaa34711c4379519b917a25944928be1068616528cbc6c11242080438151618cc6294a6adc6391ab5234e1d888d30bc93be677c8a52a2132b7432c8aec9fb703e47ed50cba2a61782840c3250f85408e07c900d87220d6a322c6450ff521be4c687668a2f21bc3b890d917fa004c0d1851681e703cc04b4fd18f0e433a7c9c54f0cf53c3e8b0835891a723cc4694f0d90863c0e45591c681d704b409780b901d51ea63d487a70d6607143544ee58f3e1e8400c4edda0461f8a22ac81308aa2052762cf0313993aee3a585490e9d393e1ee91b09c47104c88449158a5224526b2cc7d185235926dcc6531b7103d607a80969bd7393c0f74d3f856a0f025bdc799081a200a54bc60120463922541c6bf1e1d28966f58b6c93df18dc95341c183821aaa4dfc6ef0dda08ec23c8080934703fc31d85a681371f8c5b84099a102282204bc0970136026400c49a1919a4bba0b0c1610bed265e3038b2893272ca44c3c6071a41257e5c18cb9102a265c873879a928f2db46df8b6e928303fc04048e18b7a3eba45cc5c300aa3bca3fac77b19911d1607e85bf06a118fe1698bf90f7915d610c800b00f20d1c0c48edc872f0e3c28c8e1d23ad0b864098f8d0866165215bc7170fa50a2e39885de847b200417f880482831c9464f40b58fea312c31f83f10fed02ce33189be81471fdc31f8f36812b14842d140498b46169c2908a9680730fb401c4043963635ec5954039a4e645b200cc0190169007630c801b8eb61f8a00cc01d003600647c98049012a)) (q (ReplayFast.packedGroup 6 0xac23288cf064e41548288821107e21cc42a88a5077e0a84303840c940719fc7e7440d988646d41e987e723be233c193858b01ba24840ab81b314050816206840f040a42d2501d0ad2652280c1024be798860f4c3f3860d23be144423288cf064e2fa45f34c05a05a42b25f3c1fd124128a62328c4307a6477c3f3860d182a43221bfcc4323be161c3ae83d31aaa1f9c2fd85110cfe11946408327180a2f9c1a483d11f9a3f3c06990c9089a3c442d3888f0b7e3054003803b14520dfc1124c158a22119446783d3064e30545f48920982b1b143ae8c14970b296450a8b84982b233c788873318292fa62ea8f1b03f22fa260acedf075d07f616792af03f9280e04481569147310c68488cf080e4ca40c08b890a220c9c00289210cfe175430e4465952a32041e9832708ca034c1be834888cb018402e8085010e017c04184651d22228c53c8c8118860f4c54e91df0fce17ec2d385ab089a30545f387d714061b544d88a8519c216f481d4c15810e0214041806100ba017c1c18a6523aa29ec53a870b191230545c94a038fae26cc6e88ed70cb229f2232cc4308ca477a2bbcc150aed11963a98464896726c4670903a88cb0df44518a791a5e29d40538087010a020c030805d00be32045f384650422113423c84710dde4eac3848a7b14fa29a43ea84911362338425948a39886342454a88a30ae229f2451c8a3064e0f4c3038c4323be1d4c5408c811852248450180dd069a08443678a89004a3c9437a4a03864e248462191df010a020c02e88cf140621c44508157040a2fa2501c3271242017c640888f1a5607f636781fc9147310c3038a9d23be0214041805d119e32041e983270702101c1a490ad265203742c58157124221cc451820486ff0dfc1e983270692034c8019049140634d412e83331f5a28f45268f81254e1f643898a50a54f292402089b119c212cc51c84770b7a12927c0c67f001112ce38e84b2886f10dc7c052a18c1a024294ac46b1839473611c91cca51b0f34048528b8722040a941c7eb167149ee3898ad49d1b3a3456a51d387122aea539c5a123a5195632a8a72a4c71aec8fbc32d11790af615e926323ed0af615e87f2a4ef208441d8873102e10d487241618346067c0b084f301a106160c28189025d49ce011924ca4e31d6c94a526785c6067c040497598b61e6420489749a071d7c6818df4999b33348bb52658c0e198c8524b818ace11d4266496d9ace1134343896d1ed514fe546877112de1bb45c0847508d6028429f924c8fdb03f43f6525d83c60e140965235892223146408bbf05fa48d2926c74b0e9e152427a51f5877610542098018a363028404e867ca2df042c0848b84a2af23e42314ead9d5a3daa8a4cd3d17f243d2838c40b03ae4ae281cc4851cbd22d663e8c29116a1b7a7cbc10b1f2d40be07d85ac9f23115c36f4f4981e60342786c70b16c93b9e1f18ee720bd3c0e389899d1af13b261bc831908121e547644c57a47a210c85c903893ef3cf40f747ed86ba08ec62b835a877f03a400589f682574ccc09584eb0eda18b42fb83bf02dd168670e83f31c3a08ec1af8e1d0476190c62585a10de519163c38f031c3a18bc3f6823b0c8a1bca781c77b23ad01be03f878500dd39be8a287e69ccb183441d431186223e426f3c2910781365e3ef8f450fbe04d45274d058af6199408585b4987710bc18a87c4931f0e548fa4135931e499c9458d370fbe379c4d589b11352310c5df8c23026a1c240128727220a45bc8d8923d22ae49da09ac98f24ce341493d856d1bce26d441689a9184626c45df89ab251634dc3a987df187646c493292591b2e441493b840b225e200c216878b0269365e61d92590fbe49944c792671a0a49ec2b68de7136a20b44d88bbf1356310c9458d370ea60f848db87e724e217ec30681870b7a45bc21783150f861e2c78286ff0c9a12142f882bb098530ee682927b18760e247a4925c9a0b4a2c6f389a91846469c4d58c43205e2a4c66d8d972505336e2058e6498774a2c6f389a91846469c4d88bbf1356211469b8cdb205e39bc3858b5715120db43ae86791c8625742058c3b1a4e4a0c827889d0a6645246394c3b931e499c8178cdb251639bc3858b570eba29345448de71352308c8d389ab1886390c98e927b0ada19343ef83e1236e1f9c93885fb0c1a16f4355916f187634148c74e6f84ba4a2c6f389a91846469c4da882d13622efc69b902f260a4414781840b1cde4a0c92e806700ba0f840ee8f0c9e074a2c6f389a91846469c4da882d19b640bc8388ddf233a205494188ad225e4a32737c39304ba3c0c7378de71352308c4d88bbf1a6e4a2c88291a7131e499c817840b088a4a0c93d91cb87c23e5630b80909e07379c4d48c2313622efc69b928b220a4c148d389b5105a26ac6218c6f19b640bc1ee8d09153e477420592831086019c7814f49931e499c1bb837d088a39ba6f3cde724e2351492e898f24ce1f4c3eb870924b20ddc1be8e6f088a49ec6eb9272888b015487f856d0b86354c266844501de04540a24de7931e499c3e9870924b21f5c1bb838906fa497473785c11bcd34164c792670ada0154266846908e60e4c7a480fb01e2020412a83231a093d264c792671aa601542b68e8103d6020417290210a9a1e8a6f3d1cb00aa03f49268f95213218dca0b498f8fbe) (ReplayFast.packedGroup 6 0x4424570412b91ea40da056c2b5055a05a40af84e9010102ae04f91f48077186475e402980ba00a401d8b9e80bb017454a40a982ce17ca053c5a10b5611e47bf835e810f001c619408582c60202041c6071acd01865e2926a80bf16fc94f80fb13dd017602e8a6d015a1f5c4da882d153e0f1c5388a271532446402f405d815629a41c7805d0256017e542805f1366374453e8ed70cb22a7202fc0ad0fad017653280ab14d202b405380a900ba2a243c480d31925017653280ab14d20e3c05680a7010e021404180610152017402f8a7b17a626cc63b812f01a60d6c0568bd3136a20b42c64345871e09ce3929246815b2a741398a85010e0214041806101520174056805f14fa1964346895b18de29ec3e9870904e62a1405480ad14fa1964346895b18de0df45368377015629a45c99247151109ce139838914c909ce1bb812b06fa29b2095c0ab14d202e4139812b1512491c38485770fa509ce0558a690e4e02ac2228a68825b1214779412b94f229d438b87d308ba12ca05cc0fd23c608d494f40ab952a0e1c53e858b15322a74041808500be021c02e806114f62a5438987d5136a20b454f83cd14e2289c53680b9015202ac21687ff08021e3454880a71362314413986fd13522eac6698e5f14f204ac54040b98106021402f808700ba018453d8a950e26162c54c87d5136a20b423282110172299454f8a27078a29b41c883588173020c042805f010e01740308a7b152a1c4c54e858b15321f544d88bbf14fa284c78280ab014e31441398249136631dc2328a2101522774451812d017216c45cd86ff141e222c4c286b50ec6089c1a28e848b17020c042805f010e01740308a7b152a1c4c5f88a950df629b4041808500be021c02e806114f61c4c2c58083010a017c043805d00c229ec0538a950e263e1410880a906b20d7c1c880d314ca31ec3ee46fb8106021402f808700ba018453d8a950e26097405580a7015202b41998a29135626c44d489b3136a31445d58dd1105a09cc807877b0df6202c6bf46fb953a097437d8a851a2e29c43e38a810ca64f8237dca9d0106021402f808700ba018453d8c2722322a045388a7d0af6397c37d8ecc94532a54041808500be021c02e8061218229ea513c3dd153d280e23485a291470e2c4518c790fb1228e05380a9071604ba2c6c3c5153d162e1e28c75153d161623985ac88cb1f546098f84815f2a340578fd10ee21bb44b7853f0a2a4de470e9354815f02bc74d440d8e961f04513830106490efe16c863c83db2dc49ae81ec86ff04540684213a2461a22102c2050c1a182c41f42058fce1f8c1f0875f107d07f6040863718e106ce653877f27f10326a018d8e800f0ccc1bf8b6f000e002433f8c8107a60c9c7468349040a2b541098f210b0a298401684651886477c3f385110316208483c894b145206cc30e86c31aa1001e1bf8b6f066609741df80c927e2001a064c3bf04ba0dfc102802d08ca233c62183d3064e2d4c60d91df0fce0b3c288882103fa21cc490858b0192002c0fc858c87a311342d643bf86fe2dbc6408c4307a60ccc3f393f107a10dfe451840d18860f4c3f38c810666345c7578005077e0dfa451c40d18860f4c3f38c8104ba228c1be83d09147310c8ef83d30fce1444102802d08ca0c9c0fe8921080e162e62183d30fce081446790ad265207e42ea80c8881b310c8ef83d30fce144410282cf005a1194467832714b2101c856932903f2060441f88211a4e262c4a5840d1242175478f80c904ba228a206c2cf0d9e1ccc3b141b3840a00b462191df07a61f9c28882cf08ca349c1938333145224840048f1f140503261028c4323be0b3c1e987e70a221194016883f114a20ec447882110e6233c19382251aaa0a840648157011206cc602437f87a2001e1938465040a00b462183d30fce477c28881fd12420b3c41f88a50cfe233c64083490b163f3c20685d5000e28f41bf82a0877f081462191df059e0f4c3f38511005a11944678c81064e1614203838126520d241e89079182a162c1df440d840a310c8ef82cf07a61f9c288802d08ca2f9c7324143827e050c2e1805a877f17547e7420599020c9c1e9834d0056381423288cf1886477c3f385110316081436483bf17d2208483c887310aa32241c189210e660ea41d781b3017610340ab4c8996de119462183d30fce477c2888c81064e0d3401582050d92062c5f49079077e101c7608b60982b310c8ef88cf064e2484203873321592fa66408d2b064e233c6218fe7080e2dba1dfc20519020c9c1e9834d18861f9c0c585fb23be14443a980d31c0a1194467858b017e0efc1628fe7075e06cc2ea815710e221b4429894501d2187408e83830cfe2c945a180251f6a327c2e543bf817e162c0c585110056208442a899e840b320419383d3069a310c3f3818b00563814102858b017e0efc4cfc37b01d1207e772874a877f310c1e987e723be144423288cf064e213c42a886d104241541628fe716ba0ebc20785d502ad0816640832707a60d3462187e70316477c288802b1c0a119449082050706035452c8b59213e267a102c3271242310c8ef8d970e5632041e9834d0fce062c288802b08ca233c1df8a4d16ba41e41628fe7075e2d5405d86c10d7e206c40f887310aa2294102840da22e03a21dfcc4307a61f9c0c591df0a22))) (q (q (ReplayFast.packedGroup 6 0x263e02a83951fb6263a2afc83f1165129642f882887430f741a7905f01a61b7c22684a4852701541c9855f01020a4c234920b04aa04541d0455f88e6157c2664fd19d4244cc33d81c5028d3f3e821867a9f6b0e4c7404fad87be46ec7424ce98fae26a46118d3d1356310c8db857118c231bc6908c791712102467444458e4e11127d5c7d31685007e1ad835923b20f0405581030326007c0b980ee9f3f31046934a85950a28b27c7ca291f1d28de51b88289f1b1244059411183c60e1492e8111025d3e1614d829719c53e0648188289ef301b447e4f2f9e5e13727bbc90f144d266e3208e1d0fe2266a01fc7250c86312c01f4f7381fe3d0e5c887fa9e63210c79847d184721f427a0c22b224d3cfe04b85a69e6b19043c0847326bd3cbe4888a2c86bb03f41ca823906b93ba623c8ee89e472c1c38a8b309e430e3c9234f1f871e4b1a78dc56b0a4935a607f8d6901013c6687d86f280df1c8c0374f138e423eda52eca5d15d93c462e085ac9de72b7c8b68af49d833b0400c404184720e3c02091669dd31df437a4edf943a28343c68a109daf459416d4ecf8a1a05da765c2cd02ef063451e41059d9605dc08284f31e5e493c156933d05ce429a765c177004605b404e8ec1882a37da720d25922f5317e6cb87e282ef05b40bb8c5f082a41b2106cb6f16ba25c45b2417782ee07440e7909b02c23cba0bbc09f1c82074484d8f2f09ee01f40b683c302ee083473d816d259e16ac0e781d11d820d4c1ba4ec182da4b3c2d185ab039e0744080813d06e905860b683bd20da13ac181816101013af6171822f072203bc1ad4e9b8eba1d6c5134e8d8bce178c53c86031075399601891b7144d150e2a18f729cab205c4144e27967e34445844e05903621ca700c3db1e6937e656e857b15bd376672a8b209b1f28c45134d7f88ba2f8436d82cf180908164218a2680bb01741024b8580ba2e126b2c05d20f100f601e805d24ed12de01e805d096d354602e92da99ef00f402e8cf69a73017401e92349a5b00f402e916e9a4f01749384d17807a017487b4cff807a01746964c57807a017462b4cfd80ba00f48484ce980ba00f46ec4ce380ba00f48ed4cd980ba3d0265fc05d007a486265dc05d007a464265cc05d007a48825cac03d00ba2e524bfc05d007a25fa65bc03d00ba488a48bc03d00ba245a170c03d05c1327e02e9074992700f402e8d6488ab017401e84548aeb01742ba4c8980ba00f47d5448f807a0174247495f807a01744af4a9b807a017454d4c7b807a0174671470180ba00f43804c7980ba00f48ee4c7580ba00f46fc4c6980ba451a4e4c03d00ba2722613c03d00ba423a4aac03d00ba255260dc05d2365305602e803d1c01304e01e805d19d10f3e02e803d079d301602e93dc980700f402e8e2694df00f402e8a6e97e301748644be980ba418240ec03d10392f9e01e8ece978f017478c4963807a01744b14137807a04da18bc05d007a0c5a08dc05d02350ac602e803d05612e7e01e805d1a712e6e01e8cb683b300f40ec4371807a01741b84b8380ba00f498e4a9f80ba00f4898488180ba00f44404a9d80ba00f467f4a99807a017476f4a9580ba00f479f4a91807a427a547c03d00ba42e2545c05d1fd12a2601e805d2129236602e88d8950b017401e92489503017401e911e94fb00f402e8eca94f300f478d4a7580ba00f48494a71807a3362536c03d1975225601e805d1129279e02e803d13cd24f601e893c90d701744354a6980ba2a3a532c05d209d298601e8f8c94b300f478f4a5580ba3c8a528c05d007a32fa526c05d007a31a2524c03d00ba3dda522c05d007a3de2520c05d007a3ba251ec05d1f9d28e601e805d1fad004601e8010903700f440d4813807a204a40bc03d102d28c601e8b9a945b00f402e8b82905300f402e88289087017401e8842945300f402e8cb8907b00f402e883c811f00f402e808e90430174410483f80ba20fa036c05d00d920ee02e883a902b017440a4a2780ba349a510c05d151520e602e803d1071277601e805d19f925066cf881891f3017401e8cab0cc6181c70488051c8608f491e8cb9123223e45e38f6b1d5a24cc22b8ce291f3017401e86b50cc6181c37b84971a06137476e85df0ec223cc4e28370914712445e3488b8e2a33021dcc3b90fc5203e01e8c028f8f3d0c7898aca8e6f170c7ff46fb8c6e250491845b195fe2bcc6698af08b1b4a64040458b966e1fac593457781fe2e4201ec03d14a101063be8e7e807b290401e8a60802708e400986f4807f3edc11b8e1c807b15dc2c68a450af6162c01f803d0082198c2dd893711e22efc4d98c7314aa2964389870b145a29343b485b08aef15dc52c417f80ba180472487e70bbe1784168850502fe41e22bbc58d148a15ec2bb458d807a01045308a590b1a292432c85b911e226cc3e98a590b1a29245308041007a19642dc88f113662e4c526803f126e2efc6398a550ed2162c3898a2d0b6341a46768a308b1b2964530858b007e00f402086fb147216c451e857121be428c87087130e1624dc5168a4d177e31cc52a876920d2163237dc03f007a010438887d3136226a45df8bab0e061f2c39b45b194b200fc0208f9f224a29322c6c37d1461162e52c8025148a15ec3848577901e4022259c43511f22444231875509b911960b280d082bf) (ReplayFast.packedGroup 6 0x1a4279dcb431dc70df46728ade989b15fc49049ef80fe01f42df89ee97734c5c926473f83760bec5dd45038ada1c843df40ad85ee140a042c2b3055a02b400c84e517720212281c73d0e7e1b0c28185331eee136a61bd119168925f6026849118261e6479d88028fb72d0c3898b3e839b1d7c40a41858fae26cc63b81851f29036e77181cd01b6110458d46cf989a3cfa220cb43070e0e2456380b91559036e77183770882036c9638b3c81b72d0c8a3811d1dc60734220825d0b0e19fc1bb8b4314022cac71984451612117438b87d302b24f6c4d589b10c32310c6708031102a036a220c441168507365a181cd08830e1c56341cd9dc6110459e8239168607343ef91451be60f141c48aad186e3d82220cb430d9e2d0c59d81cd16361f7c8a28ee314021f4c4d589b318fa30a46218dd1210e1f6c3af87e706ee0f141f08423088201b422e891f042511062c8859901a625f422041cd9dc62d0c8ef8b0906ee3c7c59e82b70e2e26ac6218b3f0d6a0e2455680fd2106478c1e28211233211340e685aaa3bf3b8c5a1898f228f0e245564fb38d6a441465c498f8b82263c1544ee396860df456f4dc38b821c9c8a3495185f628da1a0c6dd06821f92443cb43110e3b8c56348879686221c3eb8b4306fa0e2456f8f61155922c67148e86910f370c5a1466f8d3e05da176c725244d09b61e3832707322d0c1be8b47239206a44ae8a5318d6055c2148427225e32ec179884f107a25447e989ab110e3204467866f069229347f781e103c63eca0abc3c7064e239c47288c3119e0d241d48fef05f206d405d817d02ad06a61e3832706fa273c4e689d5118631bc467882d1a560d243ea83a91fde10a4888842704da060c17681a911613f4e6768b42910f221c5a1837d15ea0c9c1e389ab19020d244da882d1352308c4678b47239219b421384291fde060c53680bb1fa5221e57a89a91846294c5a3475596861b3e3858b3e844f2d0c74282cf1402289c48787d7135630a42b8822723be1d5436a86cf0b2a339c0fd80bd14622cfc4d48bab13622efc5fd849709be221a113c2cf107e22446b2822703f61b1492a51df889a08445a18a011d0a1d4c16786d9107e359459e88910dea089c38481fb0d8a339a4fdc61906fa0b5c3eb850f13f547762ca93db01cd476e3eb89a918c2489410241df964e348459241cf8c9a3a9492781de8383073c0e051d58b46169c23980f5010146ce053859f0de510460478410a3231c446d851678d6e4a42145c9ab11ea310c3008e4905160a0a7d8c6b5192e0bf451b43578c160d5a06ac32b021203547d84b9586520cac46190d111d62e541a74a7388f229ca7bcc377248e1b92000c00d00023de280ec7e30fce46dc168850f1ac90d5e49f89c106ad06b621381ad085d3f3e408831b07be1024807842e9e9b0f84a094cbf87163d3222acb6108aa1ff63eb89a918464bcc52944558ffa1154590837716c613045b08387159a08e46f99247078a30de3848c468ffb2d841c387f5159911561ae8acd070e2d82054cb6104ba0ccc92c80a919024072054c25d24b23f3c288875316aa087c1bc85fb141a411405489ab16c631f422a8b21221a32fc5a5880b0ffa0f1482f8c36997f087c3098cd90b1e32fa22ac7fb078a417c1a786df01a611342d540a98a220de482289b5105a26a45d589ab190231f410f8a0d07ba1d841a3905f069e1f3c194832b0dbe062c613845510762c84429881701d211442198b0f01522d2c5988e8b136e16cc18c8a389f9f17ec5aa825d06663f3c8b38c8113564bc45b05167843e0de482f8a7f16c13f3e5aa83c507ba2d8c5b08a7f174234da6bcc0071af13d5e04788b2815316f40548b55043e0e0c3ea89ab18fa310c64083a0815302a469741a18b56034c0d041058e4211dc2de856d22de133411b805681530ccc3a98477194e1dfc05485c1145502a68af8b6315ca2acc1c1916f22ce3a1459f8f57249e059c05481051f9d45be2de86371f5d459e5b18b4b23c239228a3c29320420062302c4d30c0a177a898c9b31ba226a4611921ca24f1c2c8ce82c7225944960f08db4a23f41244288d09138a37444e088c307ba447c00583290692368c074512395261e4c5af511f9a1226ec4758805081608f41ee90491052319c53c85e12122327487bc32b02a9435e035831c8037185400d50cfa0aa289a5fccbf91cbd43260eb840b061942e61ee89c1139e34243f290b50c1a3a6a85ad23d2082210a856c8171225316e33186b517ca2eac4758a7518b6371c87a85df092e3cba853c74b23e61f120a3c1e9022e051a851c663184623ac63090490bc2319c0aa509f90a620a27bccf7908c5426e54c880e92f71da44bd50958ae627044dd89c5125223ac6e885930bc2368c78580bb01cd424e3cb9048a12302ec0be815482af055c847cc67145941e630889cf139a274c4948dd117e61a240f18cf6a0eb308c47590d6833306640f9506189b2134c14b8d8e98f724cc61f8c29139e359c2c9845718f5413e4e688f5139e24a4304859302fa1782824d23d047a28b2821c255019d403e80781e4a0772a3c513502d99063cc2807c83d1105111e22386eca013227c516500381ba03946c74fff8ede433a7f4ce2300313f965858fe51695029605287d48557190470e862f055649ca7edc4071fd93f5e07d819d1d01)) (q (ReplayFast.packedGroup 6 0x2c2433f8a010fae348474289ab136226d41788511190233844168409081606bc60d8a3d0c3a210c8dd82cf1292320c1a788fb024e2cfc0eec7111cd906be1ee806703ba2e7473191c7065222b44468224819304d459e8b4301ee2c2458d871d035e2b7c0bb8aad0fba26ac4d489b31886308c63b825f168a03241f08bff0fcd097e88c877523922cfc33c8b4082ef16fc1c887ec81932d0c07b8b090e3a1f544d48c23136233844d58c43035e2b7c09a8b1b0cfe28040bb87e70fc60f141ef9203155a0134064883b00da23ec48f91351cd9032638e850b0a1e03220bbcb4301ee2c2438e87d51356310c58d867f1402097c3f283c507be05dc9018d510a1a0324556425f8e3a1f544da882d136231443f0851105e228f430e840b23760c6c167825e835f2d0c07b8b090e3a19fc500826d0faa2bd44d589b1136a31bc88c8c4318a220b45a28d0917122a542888409081606bc51e861d043646ec18d825f929a299c44281e4835f0f745a1871d0faa26d441689b1177e26ac6408a011e9a062c808834f177a1f34195825f167e123c3814135858e2d0c06d80f716121c5c3ea89ab188600c44d48c2313622efc64081af15ea19fc5008b3f0d6a439c9218c8d026a0f143f382f1147a102c0c58a2d1086248c455914717622b7c1f48b1b168619fc1638b3f01b603dc58487170faa26c45df89a91846323435a9243140204d41e289ab18861f9c178840b108622ac5168923228e00c48738a3d02f217ec6708c510fbe0ffca0b8aad12fa2caa09ac2c7167e2d0c06d80f716121c5c3ea89b1177e26a46118c8d0d6a490c4d590e7188600c44da882d035e2bd43648135163619fc50084410fce1f942fd82f1147a1d4c200840b02f23d3471e83bd077628b44218315055a021449188ab0102451c2b5825d0a4a1ca423687c302d23b92220cb4301b61c5c3ea89b1177e26a46118c8d0d6a490c4d590e7188600c44da882d136631dc58d8a0107c20f7465c883b107e2b7c205912f10a622cc901842d155a0c7402680ea858f06bc61b8af4835f03dc5848b430e2e2c6c33f8a0104da2b7c22087d5135626a44da8c7d184620b434881af078a0f341e48b450d3a0b1c513845b1ab61dd43a98a3f16811a7669e8b2a858f25745478775168106be20387170faa26a46118c6b14a625744da882d1356233c63e8429084e06bc53682f31086345c43f88ab03ca1a745018a27058e467416092790db9280e17990d68d3b1c5c3ea89a9184631ac4d88ce118a226ac63e897d06362a7440a86b71a9d1a461368adf1636110420380f7079610a40ea81dd155a16fc1c880b900b63702337cf9516890bc64d589b505e2310c416919d0fc90bc64d58ddf188632b451e42ed9406475207bcb3f163616f42b682f1167a1c8423b84cd01ee1f6c5638faf00aa18dc082877f1f6d03de39084771db62d042b685bd0986121417680f7168a036c5a187d513622efc5078b4685e30bb458d80f7168a036c5a18b3f0b7a129c33f8a010e161ad43ea89ab136226a44da8c43177e308c41686910cde1f9404887610ebe17ec51e8ddf030e3d341788b47220a102c8e484071052023c47d88b3238e1a7410f825f15be438c79f87ff1b551a766408c4318fa0e8436f8461001a003c43b84368cdf19fc1768b1b01ee2d145a18b3f0e161ad434880db0faa26ac63e84a714020f141e683e107be0f7457a8adf0cde45ec3a9875f144e01b447e869d0dbe1184006800f10f610da34ed203155a1cac5a182ed01ee2d1406d870b0faa26d441689a9184626c45df89ab0d6a16f450082111be60d7c563805701fe1a748ac8485168e326438182fd220a097c4af840b246d1a76234847317711a465a180db0faa26ac6218c7d0d9228045a08c5f2312355434f8eca826b036c5a18b3d0cfe1f544d58c7d188600c45a18b3d14022d0409a8c5f1aaa3b3c51f42ed967e389c7718b4723622cac63186910c9a3cec4d48c2314a634f47218ca915ea08f45a082ed04ba0b7c7328b3d0e421da434e4e65968619347718b471e7626a46118ca9165634f411e82ed0e26294c57a869118c6390c5a08e53108620044d58c81188631f471380db1402439c0188e6512be2c6c1f085bd0fce17ec79f8adf20cb087c1d04f3f94063cfa79dc0db16863cec3ea42ed9452253404788b305da2b7c7138ac70e4e3b8c06d8b43168e1934500838f088a2ab43eb89ab136226a44da8c43177e308c4168a5315ea010459e8031063a419465c42ed958e389c77180db16862d1c595867f14020f746748b1b0b7a451c1768b3ca28f1c2c3ea8091135626d462190e7105a00c430e831d1e99389e77180db16862d1c595864d14022c243eb89ab136226a46408bbf18462eac69e823d200e451c56f83dd167e389c388849119521f2c2bf87031442477e8958a36a28f2d1c3268b431dc6036c59587d71352308c69e8bab13622efc6318f7796122d0c8038a01167e389c7108711092232a43e5857f020e1c0c1238a2106ea0e3c5634ee396862d147718b45168e19347ee89a91846294c7bb508388822b7a7d5c39118ba040c88e469d8f821a743e14f9599ca2b7c1368f77a2322bd2631c4010c9a2d1c7bb8b3d0eaa2d1c3268c631f553dde63188868d232d1c5a1878b0c9a1a445a280db09553cee385888716791a4679d8b430f16) (q (ReplayFast.packedGroup 6 0x3efc04746eb8d0e479c34f8a268d3b0f14935842f09fa078451340a78b56029c23c86eb26a903267298e2b0ed204d43a48085077901be40a9178803f2d0c00f8adf00de2d146908b43003e2b7c1be806f168a20e45a0869d167a2d1c0648b3b1402185c30a8fdd0eaa26ac4d48c6f1886308c54a803119b610245138b8310863c143cb8b3e9073007c56f806f168a2d0c5a380c9167628043f6c3dd06fa34843eb8e850c2e18544d48c6f0eba308c54a881519b6102441c469d803e2b7c5a1837d168e032459d869d1cce2caa34ec01f15be01bc5a2888501922034136c78b040f1da43a58d2f0e92144c964406f9686007c56f837d04da2d1c0648b3b1fa626ac4d48c7d1902308c66d8b3f1526469c516889f00de1ad434e872b0fda29bc1948219040e494c1514a6f968e2d0c00f8adf1fa626a43f68a011356032459d8c2319b62cfc8d3806f0d6a0df47098b2b14a329a41958c4c8fdb1a743958b43167e01bc38580c916762d1c00f8adf1fa626a46118cdb234e2a4c414885f136637445d589ab190231f43ef8a011836200437e87ed146e2cac46bca751f911fb638586b506fa0ca403c82192386494c77591990fb7143c5e347198e161ad41be9253224e088419587ff2332204c2198c988d3b2d0c59f806f0e16032459d8b47003e2b7c7e989a91846336c8d38a93145a227c4d88bbf1356211463e826d1682390c423886920d61fb2037c0c9167a3a94037450d849e07fc0078d3a80df2cfc00f8adf1fa626a4611826d15ea2d1c40288011c8610043c58b411b561dac3a58bad010a0ef4935851500de39f2164c55b0d0e479c310404386fa401c38b8813108e01e410c8eeb14a1007e5a1801f155a0e2460780c91676007c55681e316860e245a38a011846336c021840905922d143eb89ab136626d46378c431ba220b464280db9f5a210c06d83e79b4e3e2451342c9968e308c0218401066609b457a8ef318ba306c400878b167e390c5a08dab0d39010e0648b3b168e336c00f8aad04da20144018c6b0592010c5a242c981922cec0f18b4307122d1c50087d72156496c4d989b507be3744416842d05e6036e5c191b923f5010e0648b3b03c62d0c1c483330fbe1f5c4d989b518ee3744416842d08520bcc65d82c91156235c48d83e700d206240c6868f207a156a00fc26d15ea2d0c1c88043158e0e1c00f8e1101b62d14286920301fa1f6c23c83c5252616aa286cb4301b62d145a380c916762c6c6eb8b2a81b70e441368af5003e38445a18043158e0e1c1f6878514e60d6c8eb8b1b01a617ec7198d0e803f010c1c8826d15ea036c1f69203003d036e0218ac71686032459d8b3d227226a461189ab188631f438c839104da2bd41998b47168a29bc07e8ea71ae2272c6d58b4080870ccc5a38b4301922cec2868239167a010c5a280db0fae26ac4d889a918862efc6118bab19b629bc4c78ea7100a10047bb8b2a94df2d140648a6e8087143411c8b3d072209b457a83ed06b6480c06992970bf630dc4d58c29008530de6748b428a1b0e441368af5186e2704637850d168a318e1f68df2986f478c61b835894df451453787e6986f09b457a80c9078a0fb47378b4484db2d1c5a180c904da2b7c61b838707122b1c5568c6316861f4c3848f6116862cf4674cb93167d32b67bf90231f750b062038a6d084a319c40a82c11fc531961c88f7f20463c3a631c9a918463a945294c3796862d1c2038c65183703247524bff880e30448458a52977b0f348558c649773455c51646d18f961b4403a4b099076309c42991dc9537076c07b842894df04745a180c91636280406d8e570fae0f7c1f089ab1852310c3f1875f1076214c537859104861662537c11d01b62d0c0648b3b0fae26ac62187e307be28041f0875f1076214c5138c290fbe115c537800b01ce393a537cc430fc61d7c52c86cd1536343a533cf8304260144212827494074014230497d8ff60f147e6494da15a136a4a4c7fb111b0eec1568e1c910f0cac40b48858fbe2d0c06491451a4120e641c865d14591e6e32f879b100120e64d589a91886308c41c88008fdb2d0435e8b4701922cec32e8b410f1a200c7a58743141e4c9417d843b09b62444435469d810a2eb2348c5c105d919be7c0849c8ad718543ad917a87ab1d741ea8e84815b0bfc056450d81b63f7222dccdf1971089e0dc8a6e81ef06dc0dd8f5a81932d1c1138b4101ee2cf433780c914022cac44389ab1352310c611914f1a7a110670f8cb6844f19bc59f8227138231bc79d422781ee2cf43b4866f01b6032433f8b431402089c6648adf19d22caa113c66f019246dc07b8b3d167e1da406d8b430cfe280456387130faa26ac4d889a9136a30a46288ce1184620b48d38b2b222633a4912914f1a7a476c7e783df06363eb44be8227161209d439081271e4a1bb207bc66f01b62d0c0648a010fae26ac4d889a918862efc61191b716562d1c018914f01ee2cfa0d7cd971b0103de69e8cb881932c6c07b80c9168d04d68b284790de60d542d540f796860df484140c98192273c6378fdc819304d459e8b4301922b1c78f8adf04da2bd488c8b4501ee2c2433f8a01035e2cac4438d3d136231bc6708a9508122cfc38882f193d60b1e248825f9086452c54f41af826a2cf40648ac71e3e2b7c5a1826d15ea44645a283dd01ee) (ReplayFast.packedGroup 6 0x1c9c810805503ce0ddc012812d01da051c2b68d5310163a642a6854b0f7e3bec17286a90ed633d2076c3771d5e00940f3812d27e201543938ae122122b747e8819d01da2b8c54b89ab135226cc6148c23175637445178ae70ed6058456d82891cde133404f879f08d23fc48e781148513154c2b489ff24d635620b0c58715023dac4b6801f090a17ec14484c881db27b451580ed15b62b9c2b88e4300e63bb44e780c3187e05847b5419d95ba2b8488480550e4e2b5c52e8407139e274c61f8c6f1ba22e4c5718a2b15b645c47ad8485020e132c5bc85531c7104b65768add0b822b6c2b885c315c2057c4f6811d094e3abc0968ae71c8601cc7768cab139e274c0618929187e31bc6e88f6b152e2e4c785849702c22b5c196881314622174427810f01ce29dc6f485950c1e39420b0c77b092e1c9c8108399101e07d43768e2d0dde11ac9358bd905722c6a096cadd0b822b6c2e18ae102be3abc393902106ee04b40768ae3152e2a044d4801f17563d6c083876b1796006420a816d02c23b1c2fb40ed8ed601543938a8d1db638b4116846b24d62f6408a87fb01da067409f412d8ed62b742e08adb0b86057c3938a5d139e30fc6378f5b152e041c5468e2d0a7e08b43408bd901da1192012ce0f27e200942e185c115c2106456e4025804a4fc40968ad70ff2101c00f82d315b9009601293f11c1e3abc393902103ce273c2118c6f15c22a5c56e87691a5e10666eb8ada825b00949f88e0f1d5e01543938377025a2b8456e8fd12212375c6168c9515b61e2c20c841f1b6a3a94550801e825b00949f88eaf0e4e408402a8377028e15b46a9812d15ba3a64172849f0a96150c20082d3097e007a3fcc0251d5e1c9c810805506ee278c52e864d02be051c2b68d531d32133424f85450ff2287c658848093c7383c0f389cf139a108c6378c4315c24e8430885fb152e3ebc56d4423825a3abc1c48aa303ce0ddc4e789cd13aa24a46378c43105a372456c80550b86051c74c856107122a8c2e18eaf00aa009456e8e0f06ee4fc43938ea1219a132c226849f0a8a108c5eb8115028a034c0788c5515b5150e1bb8e53022a05140788dea88472b5c9b293a1080e36042fd87530d5607543e18315085504b675783891546079c1bb812d139e31bc6e48ad900aa170c39381470a863a62096c78b004a2b749f888031002257470484010c9a2b5c00f89e31dc90096096884d004a007c7528ae115ce383c0f393f123ca194c4e98dbf1ba2108c344412d804a213456e83891546079c757801f1bf22bb457386bd1c12198c4e78a87187e2b6402a85c3025a397a012cae71c1e0e2455181e71d5e0ddc9f8884d15ba3b8c0128ad92322307c6e44025804a01546a9856d0b86249c26686730a8a153422682e51b5217d43558191010211d46cb8bc315c53b8e56e8ae1145e375c4e78adb1b3a31bc8c88a9715b228ae69784770b8228ac6534e0f95d60df45b64dad95f6384c57c4a8b969e2db4592861116de28543958b35245615c447990a515fe36b400f8ecb07be383c27e8a2716c232ac76789cf139a2a2c4948c43203a44ea767ccdb047a210a765c5710c221f9c6da89c11376078c0ed8929187e308c63085930b6a3f14759c23d17d1383e3088a1502920f7c9998401100a45c44e789d31252374489d90050d0e12a4295806e9b5b15c43088b6f0e5641e466d88051c1e2a244dd89571b5a1f9a707c61116de429457f9079100a1004704878b1b5608f42b88a1519562bd447c8e0f10a22d6484a87690fce02148874159805e282450689f913fa1c2c0ac4c0980de3022753c5df0bca06d48f84ea595d618045704a978fae2e4c1be8ae291e3082447848f387c2449227fc75f25462a5c4ac84fe91df3acc2bd80c31f5223bc47985e08f3b125c3ce8a1288fb16ac154847c9037043c24b881b10c123c65a88b37162a00dc47889b3056e2d6a746c717235939c63af82828f3b0bf43ce4e6f8e4e406a736c72700aa170c4934e65829a289a731c3930e4e01547e84e5796da2d9c5ac81492851393e69b90251356211439e8acf16ae29fc5734bcd96da2d9c5e68b589c7b0cac5004e33889a4482042c74b010a1d22715cb6d166e4bd42d98d8717250dce159841306e5389e5a892132411387e2c8859301c2309a6e0c0c709b2134c84d4153942a2bfc5b38153029a28023a3c37d0e8d356e56b8b011a422bfa322c3ed0c8935463868f1c9a9f12442bd893099d3101c77a4c859532313674685ff0bc530de39e8f850e75306e529800713992fe63af8761139e273451e8c3f119e06047e18d10968f05441d64b4589222cf215cc20b05712d0e804829e8a473c8c56242458e2a4a0204ac5230129033e12280ce9683154400c4b3f99c2304a59ecbf905a52cee738808096572d2ca0f8b209637058c1e04af5a082412256fc3dd1a1236fc6da89bb0f2e0784611911f083e2012563c1db081610a2556c02b005a0d3a54ac0e9069929be2268524940313642698d8e915f1f5c01682210432087c4d48c23115e22f435a8b65278a30e2457c9b5105a26a461189ab190215cc53c85810b0622bc409881b10aa280458183c7238e0d240f181e101d128063298c391002424c9e2498b9c3a0bb2442c74f0e9615248fa483986fa42c2174c32305d11d565e387651c0207844c5840b0812))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c2d1829b053a1a842f985470c9a2dbc2038b6716c219e44ea882d169e2cd451d8c710f462c4c2e08ab703c610fc2158c8f070a0c542a98ad10e4e1f0a350c19f15fe0f1450a814b0d423c541d59389034e0724197835306ea091c6398a691669364e2f88d93003d33467998cd127be17ca15dcf330a2a1ce415d85f326aa3a740ca8d90811318bc3fd83c516de2d3c8eb926b01122adc59a8299190b2c4c638cb6716c23f044a08a2e85331704638408996de022420089dd0532273a4eecb4f16ce121e59a8a2f16c10a6608e862f169e367414c8b34874737dc51d85f285332d9c35b8b611f8228bc40c89cd1626211479a8473099e16ac3a18f3d1c6902265748b4f16de3bd459a400b8d923d145928b6716de1d643ab8b4f0ea6194c1d183a70016102440389d31ba2121c14c8da316de194c2048807139a23d424389d5105a21144e78ab705d6006457f8b2516ce28547ef899f022e2ba4044837706f20dd45688b3504aa15ec6d78ec085332d3c5b786530812201c4e688f513aa20b44e98dd1108a273c6ce8aff164a285404f85d7156e267c574808906ee0de45688b6105322c4c2e08dc307e23f5c3fd429990322cd2044c8c30d6e000c7008821107621cc53c82990111267e1f692028baf368c5a7448796de194c2048807139a211447a89cf15fe2d9c50a85fb0c06475c410883b15d221cc30186b70112174c82b82999c7a23b2044c0890e860a6453c8c4d21ee23b2005c3a70d923d1459283a315fe2d3c5b7865316ce1d643ab86b7142a1d4c24384d71002273c4e688c3108a1d0c2eb85fb0c061fec8eb8821107e0f145748855114a0a7c005832903f20d1c4cf834c8baf2d9c26b86531002273447a85df0af62cd2243cb2507462bfc5a78b6f0ca61b247a28b670eb21d5c50a875316c2390c4e989d51ba220b42438cfe89f707840ed8204890f28542fd86030ff6475c41f8815078a2ba44598a2d0816076c563842b06f20c721d3cfc116dd0e8e5a78b6f1d4a2dbc2038399169e194c3648f4516ce1d643ab86b7142a1d4c46788f51d5a0e8c39a8eab1d3217ec2eb87fb078a0eb21d1cb6f080e2d3c3298a1516ce1d5c3ac8ead100e273c42288f5119e0e643648f450d6e1d4c3a18ea705360a742fd8603190a31343fd8815086205441d383a3145a277424385271efe2c4c27d8f349d5b23d446786530f261e54397872d168e180c40a8a2d02a2179c3e783b09d33178474c91ea9d571f3c2ee83b09d4f1d0c2ef829d0b0232125a3c7930f2a1cb42f18151029a0812454c72f168e2a3a243c7570eb220ec40a86b707520eac39a829b053a054454c8a79145a114424388a893bb2dbc57f84070eb21d5c35b8b4f142a2ba419389dd1d4e233c1d48fef0e5e17548f54ea796de2bfc7528b4e93bb101c4ee8ea5939a23024eec327119e23d41d48fef13ba0a742c08a989d332bfc19681529cb723d472d84d90bbd3a5e24b84571d59396e47a8921206e0cb454c4e5181ae287a71cc5fb0fe224026fcc64f0d6e15ec15b8717135626a467388f51756498c1978ff7200e28046424dad9ace32bc6d14c19966e2db46698b268eff1af489492d28beb1af43c78c18820b04142fa8ca71a5d0416082916f0efe3c4a6d4c3df1029356637686f30e4a26ba089c11300310a2e2bd89ab05161d6c9514d538ae6423488b4d2d8e2e4212686c1eb0c561aaa131c5bf04c533d638182fd146e002c5f445758cc615d265fc64f1a19000e194800299631f3c75348f38c2e23ca656c7cd2151307e2b9916a8cfb075c60f4085a39e021233bc07b1d5517362e6867c8c93173432440218b9a00820b9c5cd02e513e62e684f889eb173427a44fb8b9a13ea0bac5cd02e917de2e68676803f17dc00f45f18be2007a2f9c5f3003d31ee900801e82df05bc00f416582ca007a316c62d003d18c6318801e8c6b18d400f45eb8bd6007a0b3c167003d05b60b6801e8c5f18bc00f44e789ce007a319c633003d19d633a801e8ce719cc00f462b8c56007a314c629003d189e313801e8c4b189400f44f189e2007a271c4e3003d13ce279801e89d713ac00f403d805600f2045c60701150f3e19383ce89ff185427f45758af631ea001c0030ae923c64788b6c99131f7c72d4c599b5a2bfa62ac6012319309e2b9904e852717041494c1f8cca3e5a602c57b1f19162e2c58b6c97cf0dec83842639016098a059c57b01652f667a78b6c82b3056450a41fd8b7a07f25ebc72317b1029e2d080a69797141c72846058ae618125d3c71d197d2c6e1c58ba695471c2c8964aa18056400a020c721008112ce28784b28e6f1cdc2614823904634b2222c39108892a1e0168c88943f00bc61349e3805a30124d2c07f1e5525b60178be68ff31f4c5b64681872232b22fcc38f21fd17d62e092168a871c9c810453f8e123e8a139c39504e513262538f68897f3c345b744a598b2285223fd04d169d079e0f38b6088cb4fc45b74423a5122d9a20cd13716d90a2674b8b6e833b269450a41618bea007a012c37d07122a8c0b0802515b1058656e816115c20ddc0af8ae51b9238844d4810718460dd42008c9515d905860af824703ce058456c871109221f4c4d889a9177e11fa0b0c389004a2a8a0a3c5f9003d04b63888dc9092226a45d58f9b1f921e5c3cc84a481db09541ba40259d5e) (ReplayFast.packedGroup 6 0x2d9c592819715d20024071822d031e142c288850f191508b616782d1190e46ea0c7cb6f169e23fc19587cf142a21bc309818f0951065e2298b25156e0684568838516de2d3c0f187cf00162d9c50a8b61032e0c3433c82d1139e27344e989d51252310c6e8882d237210b418c822d1b8621ba116c6111706368a0cbcb6f1f822d840058b5911d208ec1998453164a06845688b4f156e1f3c5b38a150ea610042038aff032e2db41168245089a013460e8b12832f475c62e85fb0296065c0448b74848b102c2048407070a078c3e7875b0c2208b422480e1017a3a6c5f8887b108623ec00782010cba091423148e980162d645b78b4f0f9a2d847e088e90e121c845898cc7a0e62cd2631cb6f080e2bfc2008fab18c923a63a986ee845b1d743ad861111d106865b78453156e1f3c0058b59169e2d9c50a875303421d743ad8723045a2c9447f861115d208e45b086f5089a23a62c88925185224a4611895913823d8c463c3710cf108b60058b590ea633240058b59034223a4391825d08a62adc3e78b670ea62ba40a4832906560dec663822d046e231c04084790dd9231e3ad875d169e2adc0f18a1502f23a6c41f8a31116610c48e380f502c6239c0688c3f020e2cd491585b48343114c0058b590ea62db446381a115fe0c9c57482390b4237cc8d992a51efd06865b786450e461bbc55b8ae906f61c8c11b8e1d0ff649ac23c81a1186322fc61189dc918f002c5b68b6f169e114c55b81e30f9e2d6450a8753164a318c574832706f6038c57f8cc7042208dc6ea87fb078a49ac1a784fd118e320461888e51a6646ec4374dd58bf637543298e9d8c6a2dd2657c16f003d318e2298b2500162db45b78b4f156e078c3e78b59142a08e47e08c6315fe101c4ae87891be6273c4ea80d3078a3dfc494882d085613f42c982cb0c2621ba632c64507da0d6c1ac8103057123a657f83271e3e2ba2229c8e908a62c940058b59185b1d4c69748e9966a2d3c5b78fbd0f9e2d9c589868516c123765398c648d0b24d4517452b852249ac1dd44a996de1f3c5a78a15015621bc4e789291a65114e5b7811d185a114c574800b24563aac5b6922b166a04743e78b4f0ea630fc2da80c30a56475c25485fb195e27fa295c0c3020e2d3c59a88e916da48ac2c3811d16b22bfc2038a530722319465789d51e1620b45b68b59142a21bc3fa8e2d05960b442e2805b11ba10aa254cc3f0b6614ac49491d70bf616447a88be31795114e005922b166a1f3c5a78453123626145b788e90ece3a7475389cf13aa24a461f882d0b6614ac2ad84a91ea21654342833923753a761958b6f195e48ac59a8b4f1bd23a7461f8eab939e3a9e7e088009d3b0cac19487cf142a16cc2da810f10ba204c24b8b60995f2cd43e7895b12ae30fc6118c61234a3a72474c50b0a22143c4ff8caf1acd114e9158b35169e31fc19583290f9e002c5b38a151462114c1ec82cb16de362447188e90816076c21548e990b6043c5478def11d136266118c611d9d114e59a8b4f142a2dbc437850b0a22114c65789fe90df01b44374c2da4562cd45a78b67142a23cc74d8c2d07ba3b2c5b74c2d95d218445b3839116de362461687931d9d3a763e78b3524563acc2da4d898f9e1f344e789cd1252310c6c485930fce0cf45744daf9e7a346e2d58ff90b4d082e26785f0819b23ac94340898f9e194c865880080173a743e78daf00162d9c5b786c91e8a1d643ab8b4f142a1d4c066820b06520cac05589cf13aa24a461f882d1a360cf419c80e501c62b1c4108861021e022268dcb4f0b26184c50f859484171b247a2800b1b5e2ba41058aff15d2161c364839106ce3a9a5bac6330101082e6d78aff0d923d143a991d716ce1d5c3ac800b1d3a03341058b6e85730f0416d82b89083336c6358a2c84170fb42fd8901124a056e61180ab8cf22d8204ec09d057202aa066caff16de1b245b3840116ea056c57491d707da0e448b68c5d032e0d641ad91d90572082c340809d019a05cc319415b8f9e2d3c50a83290656102c2048d1b09f6210c41e8a2d144e21cc52a8d3301ca0f6c6148929108225640ad86531e15346e3c9865d1002273c4e68929108a34cc41f8a27114a28c414f84d517912dd620584090802161c3e78aff0d922d3c50a8ab71d4e2ba407183290656063c52a8613145a287c3c9865d16ea16520c7c40b081237540c786530cba423c0ad418f81c60dec0f1840b0812375468d84490cba24bc01483db031d3a9e1f6916d18ba040c1ad835f071e476274ec00b08722dbc5b08daf00162d9c3ac86b711da273c33c8b6f169e2d9c5b08fc11dda197432f86590d6e24844b988ed13023a742048a2d1052227c4818ea5053e07fc0078c7310d21c3424d4ea5945a244435b8bc91a76003c21d8a0f18e61c3c51b4e9d969e194c2b98eec9d3340ec4004e3d99b62a3c4014dafa4562d9c35b875900161d5c6d78b6f0732119c71ac483139d36be5b78fc1065a0cbc4ae89d31ba248ac6d74dc38c2645026d7cb6f080e2d84642cb4f142a2cd48b88f0b092e363a044c8e91669002e3648f45164a2d9c5b78b4f0ea6002c31787fb078a022457f840716c219e44e688cf0d4216ac2d382bb003e052c9c48f7f08e6321459a46a196de2bfc2038b6716c219e44e68845119e273c6ce8fc1078a1adc6c984cf19a2)) (q (ReplayFast.packedGroup 6 0x39441784c28aaf17ec11d86f1266e2cd422680d30ae2165a066c5fb144a2c943908527014203342b988ed0aae010419287c30a9a132c261805708ea17ae1c88e108aaf2db45b7941915d20524684832b0652251c4ef89c30cd210244c180df170a13643a1453d8d7a2db43ad875d16de159429380a10bf628543a9853d164a28942a78c3f1b3a2cd42ab8b130e423a242f580cd0a3e3a1c02081488bd71c842fd84d523fe0b7c20089df1c5205222abc88b1982353456887091d7213522a7c9c1139e231a29ec625020a14ae5898b3508a715ec704866312690e9e8038b12816b02d45b742a5a3ee04da066c07f00f6192205ac3a708a602d45b68b35164a17ec0058b67019a189c26a82a51a121f9c6298ae9078a2bfc11d8fdf266e0d64945906c854b2d9c5b680cd0a5619ac33689c112520a947e08a24854b28547ef906d02da006417582a5108647d474d9165073e2ba2295cb6d214a2bfc7ef906d02da006415291f5078a3f044a340cd8ae2285433190a515fe3f7c06683c507c23a6c0a689cd11ea13de86985e0829b08f462b40cd8cc6147c3f380cd137502d63648b25166a15c42fd800b16ce28543ef880b0c5218f405a8b6f057e2bfc331840719ca2ba41e38327029a13dc3028733128623541d44453874e2c9459a85710bf6002c5b38a151e8a2d647fd86290c7a1d5c3ac8b6f0cc613dc2298aff080e396c193832f065a2734404872f0f2a1e4c5a3893f128624a446a852b075a22a4732452b8ae20f2c64f883b143e28b442985970cfa039a27bc8ed127e17842ef814b0e5a47ac200840720da2bfa1d3c00b0c4a18e47a28105074e13da28fc6631b7d13de59a8b1316de198c40089cf187e35345b044d58c4e18ac04044a989961534493446f8aca153c3df4453a232002a224c0e518550ec605d859686bb19342f9414d8ae621bc304814d06ba234449f83b10e6a17921aec5731eba23b436287330e622a64469434d8c521fca174d0fb0b550b169158b131a9e2cd2122c5df1e721a22005c00b16dd08b63918e0a834317ac0b787fb08de49aa055c7231c1602ac0b3816f088e1bb45eb851f0be102ae39185f3028e18d4319844709ee1edc040853d064642ea005cb670156002c592819796c2063e35e8483139e48ac721415b8d7a21a46e3824d0a19037e17b8b42807f11c4376400b80162d9c05580df16c23f045a781a113a637444e688cf139e367461f86bd16da2d643a98fbd007e2bfc6978b1302b61fec9358479166a330438486ec82b72c4c3178579166900fe5b68b590ea6101c0ad85a11c3a2ba41e38005075200fc11b829105d21c8c4cd415b880e2db45ac8b4f142a1d4c3fd83c507560ea4697829b058a2c4c0ad850b0aae21bc0c08cfe82b7479c77c851110dd044627e852b1e95037e0058b590b0e02ac5a78b67142a1d4c3ae875b01be17ec3f086010c2e20ec429888f0222078c0cb8ae902b6063c5b04197823a065c0698d1a832f0dec61883488223161c5b38b59169e2adc0888ae916c21af40d089cf139a230c476800715fe124c1a6834904220de48d1822503ea03c40b7837e81bf2d9c0058b59169e1d4c06f8ab70222065c57441a19f7a390a0cbcd091376308c24341119a5e2c4c5a78b6706ba2b445b08fc10e2a1af466340df96ce1d6c3ae800b16b2161c0558b4f142a1d4c0f180df06662d840ad811107c2063e0cb818f19922b420cbcd2f1625063e3ae875b1076214c026871501d6219c4318bbf18463e7a0adc3851e3e2b42088cb61169e078c1868b4f142a3c7c568840b08121f9c4e28dd10221037e0f18a1515d205241bd8db521b6327432f865d0812037c10240ab80162d9c2298ab716de0684568818f045a056c5a781e30f9e2d6450a80ab080e10242058aff0c8a065c5b6875d048a04444ac8c430fce2e0c1f08e988223078c122868f0d123d8c8168659170620a402689c110be21940884245939a274c6218dd117061a22055c3330b0e0e145a781e30f9e2d6450a80ab15fe19140cb8b6d0eba436c1f0883b144e01b44298e3d123e273c4e988651ba203ac026821281572d3c0f18a150156274c4ea8dd1105a46e4224415b88a62adc0d08ad116de002c5a78b67142a14441228aff080e11240ad88e288930e140f191bb1f9610a41e5886e848b002c5ac84530a2208b40c78ab703422b441c287cf169e2d9c50a864516da1d743f08617144e2d845b781e3061a4324204884319562cd2116c00b16b2063c0d08ad116de2d3c2298ab703c61f3c3e68b67142a1d4c574800906520cac57f8197045a17ec5b08319048a19343298daf0be50c661e283dd0ff62db2122c3850f1a390c18690c9139e27344ea840910ca230c422882d237610bc12280df1076289c40b889d10860a7c26a8742848b04bc135834e845b2d9c5a787cf08a62adc0f18b6f031e06840048aff032e2ba4195832915a2002c50a822d048a2d8418c83d907b621ba18cc38503c60c3486484090632255c4718689237624f449c87668633308c5f2902d0e2a123c507424595d20e140f18a1502923b2468490db138226ec4e3840b10ca308c4168c83205a10bc6348a2c845b2adc5a781e316de2d3c7e0922b1921065e3a984fd0a161444282875b16da49ac3fd862f0ca61a2c79c85de831f114c55b81a115a20e145a781e30016) (ReplayFast.packedGroup 6 0x3a4c7bf4039832600e45688385156e358c07e92030b820b8c7bf8e1d0b0900e60c98b5906ee234c70e8b6f11aa2cd407f81fd010200e43c08f350ff60e5c27586a091ab0d6c2d584731efd064e0c98b3491a70fcc256419396de0ddc024803992a618fc200840715fe0fb41de835b06b2064c01c91c11f8101261bb88d301fa2adc1c28ad119ca03f431785cb17de1ce46c9801f0a3201248eb48d38c5e2dbc5898b5906ee0d6c2d385ab1efe1ce4290801f0be21fcc0e586991f262d3c3a48c70918f3f0440c8b609163293c5c48b70915306ec6e9487b8ca63c123aacb1114221d545a640a58dda1bcc3848211014921be39580b3142a1cec830873c8273101c4048139139a0a5c4228ee082a72d843c686bd0c5218e459285730c7a0afc2fd872b0166285443788ed11a2260439d8ee109b2446457f840702720a74334815290df18f43c1880b223218f457f832719862ba23fbc31f07562bca310c6210d6320844a542e78fe61fdc17385f10be62f14358486789e217c20a9caff16ce02cc39e829b0e76285461b84d702a60f2c6e68b848e831d0439e879309b50a1e14282870e4e0162431d27f012d20be275874e8f83059c3db8e7702dd1ede27987488ecf46045bf8d488e6b4f5400c86750be11cce27886770d1d1b1e73586170d8d1cc632685f08e3f1c7c3a4472f8e923c2438fc4eb01011b8e01f8e0b0c551a9636d86e30d760b344f1434198fa310c1a046a380aa1c942b085c31d023a8472c468f89aa192627886730be1184e27585f08aaf1e2c3a444cb82ce007a237c57b1c1208f48d2915d1b763e02223c62511c10c8659a8383155509a624b8a3084cf49ac1de41338bf642f431440b5811a1af429b8533141e31cc3a1906b03fe0f34203824f070a099c21340b38ea6002c05a8557016609a4592813316dd0c4e39183210f8104ce59a8b61020a2c4c248864d1ad62db45b386bd1f82390c4e78c3f1b3a222c6d88ad10e123c7c7058133007e2bfc6a685b90ce605bc0838fdf05eb07bc068426996de2cd42b88753001602d42ab8d6b16da02cc3268b670eb61d743648b61142a3f04776868f1c86273c4e68c3f1886211412091b716263a6c5f8856d0e42224c48782f504d21a6428187c908de242a17ac93b166a1af450a871f10d2371c5098201049e205c17a80c312a634ea134cb3516c2390c4e78c3f04822c4c390856d0c92378457f825d1c86273c61f82411626273462191b7118615c4776875b0eba1b2450a8737099611d402b811d04d2125c2f58ae902920de41948aa106562a1c1a742699c86273462191b71d36216c4e78c3f048215c477685bb04d2030c205810e81672d9c3a9800b016a155c6b58b6d0eb61d745b08b6f1f82111c568864901660c4c59240b395fe2cd40828b1309221c5430980b286272b445b78b3516da1d6c3ae8b610d7a285434783130a3f222c589431396da2dbc568864915fe2cd43ad875d0d922d8435e8a150ea6129c2b687210a3e121424b84990e6e153c226846b1252120c1898679139a310c8db8bf10d46205c19580b721862ba2351c57103ea41f4315431395fe2dbc5b6875b0eba2854204840b06e2210c4dd8e9b18460c4c70481f50c55147e50a8b6116da1d743ad8b3516de1a3c2b886bd18e60924351854f0a3e120a351cb6f142a2db43ae875b0d1e31cc12485710cd63bb428fc51f04d11a3e5df8d9d13a227ac2a7451f96de102c204857116da1d7435e8a1506263a6c655884286272dbc2058b6d0c360f848db851f128e270c33589830be2037c18942698eb61d7433c8e3b139e27344ea89291b3a310c4168c73236e099c13482491d364404213887b0fc202f400085968c932cd45b086bd142a0f34203895d139e27344ea8d9d188620b44458b13020a2c9424191b7065e0cb474d8a311426125c639826704d2109a223cb6f16da1d4c3248105164a111c0998afe888f1c8c59a8041029219142f88e0b088e18aa324cb6d02662bfc3918b3516da382c664814908a600fc2238b250c8a17c2229cb13166a114c31541338e4625744e6800720d22ba2059c6bd0dfe38ec0598973080221141dd81330be11916303851e8c5705bc2f9461395fe1af450a86ff1c7625cc5df8d9d0812102c42289d113d638242a78a2d0be217cc592889f099e06543a1829f03ea05bc273892d23451816664856d0e4222c22abc00b1e8a02d46b6453d8ea6285a261cb351c12367c44540b5801602d43148639164a18f45b38b6f0bf62d847e084c30a57198c59a44c38d7a0afc50a813922322bfa09cc573080e20244e688f50c0a396a066c14b078102d67a28b6f016a002c5b38b611f8214f435186a5019a04e429586248273002c5b380b51e8a2d845b78fc10a7a1a8c35280cd16262db43ad875d0a4e2854592854f187e04e459a839f8cc6090209cca1516ce02d42938b6f16da1d743ad8b61164a153c6ce89290bf63f045128f45001619fc31384d5073e155c3848138873f2db45b78a1515d205244a389df0812102c5dd8843073e3a6a066cb6716c21af45b78fc116da1d6c3ae8f45001602d42b285270bf619fc50a8753020a1c845928a250a9e24a4066862709aa155c5748149128e277c200840b1bd6130c2048bbb1f6a347455b44c38a4e028450a875315a23b2416f8bbb10861f0c2b88e9b0a9a))) (q (q (ReplayFast.packedGroup 6 0x100c5bb81e30e1604a4083810906ea29a412383048e37101c367d3f508cd16864d489b5184620b421487ab0b421a869dc84668b434ad455d448d99ca02547bf864109fa0fb41e281230042172c36781f5014e1f5c350872b13522eac61189ab11ea19bc330848d0a73161420385a10a72397c57946a193522eac61181f50cde1984269848d96062c5c59c8b530806193c01b913f200e1234411466f935226d4611882d0cc20d1495a8428814f190415380a70b4d19865558aa522c22aea2d0c40b0812101c5168af312221ef40848c748ac312343308e5c854f0a9c2d34095a406008409185610c72168404a8e1d095a40944d98dd11352308c4d588f50c5e17ec27084f90af6198c2c285df0f16133c5d64561974202520d5d21523ea158475086aa812b480c0d58e1d0c5e17ec67280950246008425684f90fae26a4611857709a5161670488010ca62cb211fc70b16b906ae2c28ce50356025409180210ff61d4c1af835b04220e3c2d5844d1a6e4964812823f061a35dc4d4843f06da3a0a0d5c1ab0b0a025409180210ff63d0c2d58753089a11a41af82110c86059c0b2822b1a6e4964812830d1aee26a45ab921b265e2d52321c01f1e6617ca2c2c1230042339404a8f730bf618bc70e84ad09f216143eb863f9352308c26945858246339404a8f730bf618bc70e84ad09f200848128577935626a44d988f51846374427184e089f32d4c5ae8abb15aa10fc52f44e38af60d1433190d489c32cb421f8d7489a7119c9fb8344855710fc34342a79b2633442d1427f8f9e17920d5d203035609fc1538e1d0ef2168431c85cb0b521ce499e896f06bd0a9e0d5827f1c3a190c31c87790556025c153809f17321cac2d0862f0bf6048c01084d3087e1f5c25189ab1366112c47a8dd1099e35d42bd85de854f3b94706923b09de0a9c00c44d396a62c2c5968aaf16921c5c2bd8d570cc645244d48bab1a9a2a220d5d20304fe18e42d08e1d095a0afc31785fb0042048c3e387dd136631dc9c08dd113522eac4d88bbf135623d41998d3707e60e5c21f8d750d1215ec89f87ab06a206ac8fc88ef0bbe17842698dc102f6208493190f2887f193c3298b3887e73bf47f24397961a2cbc2bc8b54871b194c233427f8ff6480c672857704fd0d1661c82d316590c365ae8bc316c908fe5a48bc31695048e0108123227a08fc1e283ed0fe207c43f7830d1efe44f43f88193156e2cd41f68aff078a2dbc1a28775169d0d16203926d1929064e07e8192861b1dd457f8b6f080e2d3c59a8c9513aa20b421f8ab71ac603f4142c5ab0e7225ba11fc1230eea480c55b8b4f03c6048c3958a1516de1dac04a87fb16b217ec3178e1d0ca612b45688b610d6a1c3c59a857b22921a244ad8957187e308c62d88ef118201a48514123824618e45a78e1d07e6480c55b81e3095a2b442d08ffb16b22d9c31785fb016600845b78653047e129c59a857b22921a24122895b12ae136426b8c3f1846397c8f2823d0cdd08fe55b8b4f1626013438d868912b625a4432812f01a637120f8cf7f07da1e1423c81759e3216aa091cce5024603f490188dd1efe2cd40c98b1316b22d3c6388b6e82472adc5a7802116de048c1e283ed15fe101c21f81f11669048e091809516b2129c5b78b4f156e078c5b38a150ff61e0c5c8878102f203fc1af835b071e2b4411f91d9004607d459a922b050a2bfc87587a50f6605d2142ca53139e27444e98c3f10ea37447c4868d144e01bc40e8e1882eb47d41e0916d02ce100427c85f7176e2cf2091cb6716de2d3c55b81e30042048c1e283ed15fe101c1868b608247172c3fd8b9101fe169a053c4eb1b2502563bd85a126aa029c3fd807d00fe0d54747403987122a9a010c021007205d4372812300fa2e441cb402186ee00e40ba86e519ca048c320838d012a0d14253807d03e60ccc2c3858508020a141ba92bf04aa025c79a807d09ce138401085f703a60062142c07d020e3c541428d9309c644cc2f945858dca09741c48aaf15762aac558925f0a93196438592e8850b0e245528aab1576101c31f40958c8201642e586cf012a095411585f9050a1ee4942438d91aa09fe2e585a682eb048c3208ce500fa0ddc6b180fd133e480c13f822b0b561454236811501a206fc09f827706ea4ea499881750cf617c213fc1230c8203f40c9803919ca29cc4cf87c704ae0e1c5648ac5157e19641b44257870e2b520c9c4731e21048e01c83771efe480c1ad835901fe020411a86e480931efc3e2827f0e5100e60c983770072041c0918d6324060b8c7bf8e1d166a095c6af83750802505c14c8b6116de01245a78b130af6229a12bc12301fa480c6b182e31c3a2cd41fa8f7f133e04740c98039020e0ccc12e82a904560e342d588cb08da216c05b80d1021e069c0ba804882470ddc55b838515a2234c0918f7f010203fc1ad412386ee2adc1c28ad111a63874091835b11aa0fb42c28afe824701f40918ab717220e1456888d31c3a1fea091c3ed15fe25dc09184730b09048e1f68aff21f60f1403e8377156e0e1456881930072234c70e812316de16142038b3503fa2d3c9158c9513a627546e8882d0d1a10ac2a983150a4a1c9c14387c304ae09542a4809709d21e8a2c2cb6f080e2cd45b78b1303262d845a280488327237455b838515a21e2411c899901fe) (ReplayFast.packedGroup 6 0x4c45894113808618bc70e83ef057e17ec13180210b0e00943eb8c11135626cc2c28345190223d46e887ff0802044c08e83bd029617842f187cf0b0615ec2c0853527ce2b745968b07165e412478080031025044e0128c11068a10042c287ff0fae26cc6e889ab11ea13842bd84f68087098c01080430ed61fec1e2926b07e209dc0898b1316de2ba459a8b59169e48ac2bd812301a616ac2268b610af2229c35a8cab1aa20b14499840b0812080451b833f0b35048e59a857b04c648ac5a7802115d22c4c5b08579114e1ad46558d51058a24cc2058409040228dc64083791761044e13b85f7004a1f5c4d48bab0226048a0cccb17014e2ce2089c0250fae26a46118277068a1614200878b1ca6074c0cc85a70b56172c39c851b0ea20acc1db84a101a2154408941999ca603c40cc41d389d21d220ccc5cb03323cf451190350b46074c39c851b0ea20acc2508b4084ef13ac00f81c78f8205b4772404384c6010c5898b6f02632cd45ac8c71169d010e1318021004a1f5c4d589b1135226cc63e8c81177e2eac6e8804315da28745b58b5d16a62c5c59c86b70e2e211c0e3843f1e0244fc2bd9291200e030c828881710760f6c7758130838f010c5b5802115da098c01287d7135631f45ae8b170e2e211c35b8b3916a628744d98dd113522eac4d88bbf1902161c13b8f43078a49ac27e813101a6169c2d585cb0e7204742f880030c9a401c7758fc51b1d04c65ae807906922ec43e78b651a2212445fd865b1f61010e0108263004a1f5c4da882d136637444d48bab184626c45df89ab18fa1f7c0e38585068a1ffc02185a70b56172c226811d02621fec1e2926b09fa0fcc1cb8d370b42448c424866f09921b7c36d82cf067e1d5494891e5166104c6226875307e60e5c69b884909921b6a021c263004200943eb89a91846071c1a285850ffe26c45df87df01a60b7c08e80fb1e860f1493584fd008611341f991230cdd010e08e80250fae26a46118345080216143ff89b1177e168c098813d06ea0fcc123804285bf034c1318021004a1f5c4d48c23038e0d1420085850ffe0bfc3c589b5105a26cc6e88bab13622efc4d588f5190231f487583990fbe172c79e85a3089a0ef41e183c524d60fc43f784fd08da146c0808df7016e0c043e1870907e60e5c69b85a122461b7c36d82210eaa0d2439687cf14f9071e0108263004a1f5c13b8b911e8649ac27285ab089a1ce432181c70a3617c41da83b702da05bc51d8f9305be2e5c108903f1a6e26c45df89ab18fa4c6216fc2df0e521f0a272c26304ee3d0c93584fd078a00843ef80d309ca04743a2844d0e72190c2f8816d0c9a28ec00c85270cdf40fc69b80250fae26d441689b31ba226a45d58c2313622efc4d58c8118fa4c5436f8f05047a1b6c167884d0eaa0d2472187cf06562cc48d2866e8e8b139408e80250fae26c45df89a90b4604c409e854107e610041ba82470e8a010e81f87d7136637444d48bab184626c45df89ab190231f444d931519f63c1411e91231a7a2124426812d145a3f345af832b00851d1611492e725e61ffc26490e28cdf2fa42da44e58b963cf432185a284ef059c32185ab0b4603ec2e5426384c609da1b4cae315b22b7456b87170cc60da213bc27709ca1dec50b46398fae26a461185e788ce198c5798b3110fa25722d0cae715b22b74572857b0cc64a6a13bc80b0c7216f413b453d96de2ba459a8aff1ff60c9c7ed44e5804244643ba86390a7a2dbc5748b3515fe3fec19383c7080e13947f685ab0e72179a29ec02122321dd43a385a1089a1ce42f3853d16722c5c5ae811916d61c5c8b3453d80421f5c4d48c231356233c63e91190eea190433788052836486c9c787170a7a28fa337c66315e636541e384070502176c3fb464195ba198c52e45e7a23218e4010801f2066285c0ca878307ed168631c85ab0c7240cc4bb8a1689cb2ba40698ab71e7a0dec1a488bf18460b4c1ae8804891b067c0ca83f58b561ce400f438d8ff60fc49358f3d0b3e40d47118e3109ca00641a9c41503a50a1639c874e84ef15b482e86b3033640ca03dc5a71e7a01ec0cf83ef0202262a03dd1c11a7e01ec4c541f1833e065432185aa812b17cc32192bc804302547bf864106a6064c07e81f107da358c01087770509048e58b8b3916a6029e2bc8b648043008409180951efe19040f88353032612343eb89a91756308c6b18211072213f41f680a704ee100415d843f071a2ce45298af2871b10fc2bd913f020e0dd4123838d072e2d946a88b1685772d4c2038af684ef26ac4d489b518fa308c4168345143a2d745818b1716722dac5a98df90e2e1adc9a240a786a60e446b1848d012a3dfc320819301fa07c41fa83ed014e16ac3c082bb0c8617c40df8f151476385409f837504ee016a29cc01f03963b943a4448d8e8a0d4a1d2c1fb13c50d4e1a98ce5012a3dfc24684a70c8207c427e83ed078a048c01087d7135626a44d9866f11ea308c5d58dd10cc20e94395853916062ce45a9840316ee15ec21f81e31c323cc434643a59846134c5ae8b0316722dac5a986b70af63cd421f88bd099e0e942f3435399ca02547bf848d08e619040f883ed078a048c01085ab01a60d4c6c984eb09ce025c0fa87d7136226a44d985a1177e308c63b840127021c6c5ae8abb16062ce45b58b5316ca)) (q (ReplayFast.packedGroup 6 0x49ac23c8fcd027b0ca44434125814a0084131802516a62d2c585847f0faa26a45d58d4d1659029609180370ef6008413180250c5e1fec1e2926b08f216ac06980a482470084131802515da2b840918ad7027a048c131803700421dec31787fb024a11dc1748f12824b2b940128ad90e221f744d48c2302be2972091c263006e00843bd8ae1004a048c0928ae50e221f744d48bab0af22b72091c263006e00843bd8ae5004a0a3c4268ae7024604966978ad882471c443ee89b1177e464456e411382a23502053c1e124ad01ee10c9198808707843018cdc806f010c03d803716ba008408c846515da2c0c1e382631eda26ac640834901a62dbc41c8d2b136a20b44d98dd126e209745a98b39115e3d641e38a1d0b0e1f7c31785a70b822aec0f188571a6a029c8e384030cae3d5a01bc021006e2ba403d8aff078e101c1938263169e2d64021922b166a00245298ef5139a2adc46793890296048c2e0862f054e007c2f984f10cf644cc0e28b78820312147d840378042098c012807b0086129c3eb89ab135232046118bab020219041a28585180e486c15d82ff0ffe23d4529923d15e600dc2bd8dbb20a20c7c177846e8203008413180250fae26ac640807b1352308c467862f019a29746038043175626cc6e8811313622efc3ef88051002486c15d878b278a1c2c35a876b0f6e201411e84a70b0e294c2058af31b8e0404414811d0b82217c7e485a714a207d407841138c5e129c13180210b0e1f7c15382dd0b820334402880105761e4c080ca531d9e2a9448d894503c63e2416440cd8c9a057c9fa85f3080e049203dc02104c601ec2328b5d1eda26d441689b31ba226a45d589ab16a62bb402184a70b0e2ce4080857b006e10fc0bd8b6b16ca2fd424b86b504c600842328f6d136637444d588f513522dbc5a98a1d15da129c82888bd019a0cac14c8813157624740f1811316e505ee5b780370af631f45ae8a1d0d6e4144490832b16ca1c2c5fa8497108e204c518891d11ee1bac501855b0eae0c32080cb6f04c62d4c50e802115da161c3ef862f02f60a6455d81e3020210045f682c51d1504c64028401129101ee131807b169e2d640108ae9142a010c59a922b02620a3c2fb857b0ed60b644e789cd13aa30fc82b88f5105a2d8435a80cd05320c6455b8d051d16397c2048a50819b0af42fd8e1d0fe2178415680cc85b3098c15e876b004220146d58401129239d493583f10fe21a441b4898a826301ec131922b166a2d640108ae90732010c0598b671ff604c44e789cd11ea211416c857b20ae23b419582df0812102c18084d909ae2e12180ca7d0f261cea16fc02115d204c44e78b67166a0b642bd88ed0656415c4ea882d139a21144b480b3142a0e6425385871f821cf439d84d9102e28c445088f717ba171c370833b066e109a16cc9d5105a274c6e8826324562d3c0108ae9142a161c3ef862f05322adc1bd81e3020210047458e01058904c613189dc80f70b640108263004a010c25385f70fae26ac4d48c23068a161418082df02620a6403d876b0ff649ac1f8836988e615a40f9838d0b550b7e3eb89a91756308c4d588f507320b7c1b4887d16610da617f87ff1756308c47a857b1cbe22a4630882912060c7c8ae86f906da3b7c8288a50863f003421d8a7c85bf0bfc3ff8add15ce28bc3c9857b08de003416f43019846161417f8bab140a2d245968ae1247a15ec72f905116960bbe35a8a5085bf136453e42d984c6010c010802502f61f5c4d48c23104e0402162c3d9014d0a662e082990b4e49ac07d8f4282030a3c3178021058a49ac1f88473053216ac79e810107450b163178f4302ce0ef2159c08f1db10a3e317876b0ff609dc93541cf82de28ec6fb417b8c5e008432685f302ce3d0c1f7926b08e6073a09ecc11118104ee17d820c816328742168e010162289a089c5ff24e902c665d884305de0832053c6891f121882021c02104c6010c053811315da2dbc232811916062d745a98ced078e26ac45780b08227029c021802102262ba459a8b5915fe0c9c203812399f23fb2089c1130ed6029c0218263004200941b487d7135626a44d98c8118462eac6e88c070b0a0d14a0d921b05fe1ffc15d8f01024622bc1a3834b078a06243fd85fb1c3a3d8c89882bf0409048e3e7831f064e4222089c04304c60084053853d004a18e2053c04304c600843178113014e2bb45b78a1d08ca04645818b6b16ba2d4c58b8b3919da0f1c35b871716ee26ac4d98fcd19ce2f0463e8c81119e46846e8844d0e7215fc69586db0be208643ab864d1dd60f3a089c62f0086098c0108ed50ed61fec1e2848d07ee364416c82e3050a16ac2d180d30b9604ec09e8ba30f4e0a3c0048fe115fe2b5c0128d60814f098c0918263008618bc15385cb004200943eb89a91846029c2d587390be2193423340a78042098c012862f054e167c07d8b9108ce18bc0af93f5064e25f2021c2630042010c317811302f62bb45b78b53162e2ce467689a91756029a0bdce1d0c5e098c0988b13166a2d3c2bd8e7516c2100445341318c5e38741f7826300420094608834508022232089c0431c3a0afc31785fb04c600840898aed16de28742328b6b16ba2d4c58b8b3919da1adc21f87170af64a444d589b306520cac47a8dd11966177c344817b1401044e13181130247) (q (ReplayFast.packedGroup 6 0xbfc09d435d8e162ac2099cf910e0102fe0f39119017e028c672872b077e26ac4d489b51902233c611882d06d248f41ae91a7208228b444f8133080e19041d4c327078e40c469541338ae630a4672880b15f22b5c76a9051024604ca1aed3c515f62b9454e880305e60d921a6c0c318e90c7e4148a2d11ea320463e90510e1620e438c8fb1063e04f205fc0bf01471dac40580a2817f00146728adb06fa1f5c4da882d1352308c4d588cf19021cac58f8b211bb244645788407064e0f1c6958a531d9a449c7f783a90692086405f85db02fa1a9a0f3c00503ce2ca440583f30ef60d342b9911916062dac672846502322bb41e38b650d7a267478188bd13562b5445f87d90e46341c388835d162d10ee0dc825e87e700140f38b2916d62d745b2911919ca2c0c38586b7143a119408c8aed17a626ac63e8c811242011c6a588471ea6296451343b58656287c3d886de83cf202c0f3877b069a446467285e7139e31bc3e987d71d6e1c243a3837d06ba1682173c3872181079e88c82e7000a339427281e7072e0df42b98d37077e26ac6148ecd17e62bf457c83f315f5079e2b98d370fa6339c4d58c7d1136079c1da8ae7064e2bf21dac7d31352308c4d58c2918fa1e3433c8f670876486a0f3cb5f03ce0ed2272cb1f16422b6c74f870b06fa37747f543b58fa626ac63e889b16aa4f141da8afa87e71e3438585730fb226ac4d88c7d185221144908047177e211c1f783f3065621a4500889d20d62f2221dd23d07e610ec54792f689432cbc3858b3088df29a472f443b98ae0fca1fbcb2f106e38221f9c3ef02460fc64238a2687df15cc3048d28879f19e459841338bf618f40998591057e115c55042e7a232339417383bf8fae2a5c0f342e7901618a44d48c2308ce193417343b58ae61f644d48c23247a26ac61481230fb226a49318c2318d6200c4da882d135631f435b8795151e339c4148a2d065e205c64f8457084e4f6c51f82cb144d028e3f980a30c510e8e33a881e871b198c1cf880916261e2c2b687270f7d028e672876b101644645fe87f30146385c1c6863c8147202c76a83bf01450e5e9068ae2871b0b8c75d874f00a613d21b4c80b0c523b521aec56d0a0601542e184a886772c8c35b8b1e863305b433a85f2833f0f1c52640138e4a1e2411c8999033e26e46258012860306a44d5880512ba32044678a4c85df159c23a82bc85d3199c29885de85bf07948dd42d9885a46a421441139716044c03f9354814f2c9459a8571014d0b265348a2d018e24447fa42c58a1e14446b342bd89d61492157c201049d0a9e608895c851f29344ae426388ae39520a6c329146d046e513811b0cc6053210bc457065604f450f882901ee42da0bdcc7d185224843d88be082eb19d400c413182ca17ca092c67f1a2d048e2b98f2882272e2c38f40cd8c1248a2053d0f5156d00de11d9096804315140b04005806e457c0028b6f04c62d3c0108ae9006e029c3b88ceb019a2bfc19383c7080e044c46089cd119e0ea4148874f0e963aec3d3803f0dda11e427a4113804200140668263006e029c3b8862f1cc22d8470b817508e22dbc57f840715d20f1c3b88b13169e2cd42488ce9192a258455b89cd020e233c00493890e462f5c0a58e0b01f60342066c263000a2d3c5b780a7051e194c01b8b610ee22c4c0108b35092215e459e8c3f0802273c2c281311b560af2053c00516de008457480b316ce029c57f8327080e2d847e0895d0d7a276453189cf11da052c26785dd0c5e007a053c00516de2c4c13180370ef62d847e08b670d7a02cc5a78b35245628bc34289cf139a15ec6ce88450c5e3304445873b0e122b44267803f1c1632ba052c89d144d001601b877b1a5e029409180370ef6008413180250b0e03340028a1d16a62c5c581937102322d9438883c704ba1c8c7058dc9178200fc05b89ab136226d464088cf15062efc4168d2b022608445468b6b133a1dfc2fa8829011e214c40b88b3014e085c83740058042098c0128c0f0042098c01b800518462eac4608afb15de15e45794005804a0abc57b847f078e00143ea8723135626a46408c23068e134c1088a8c819b029409180370ef6008413180250d9218bc3fd83c51c2e04943eb89ab136226d40668c81119e2efc4168b1716064dc408c8b650e2234ac7ac825d0e4625f41088a8d03e2190c5b5808102961dfc2fa82bf075e20a40fc9106819b00841318123014a18bc01b877b0ff60f14066812482a3052c1ae40cd804a1f5c4d589b1135226d464088cf177e308c5d5882d019a2b1c5298afb15de2bcc51a87111c4212446888f9d200e1f2c2bf87970e062fa48958822824b008405280370ef618bc3fd8e170246098c0128b53055e2bdc15d897d000a06a423893ab14a63d9432681950be5029601b877b1a5e0294091802104c6009401b81250ef610fc3eb89a918462eac0a8817b054e1dec4028585026236ac20082bd8f160fbc93583f11d1e39f43918fa082f705443eb89a91756308c21f878716ca28345878b3119b61614098857b1b76401c11e926b0fe220a423c813d12f905463eb89a91756308c21f815102f64794153cb17053315e459c417b9666379458841518fae26cc6e889a91756308c21f8b65141a2d7c5878b3119b616143c98f010086401c11e8a7b10520afc1ec8e1d0ff6) (ReplayFast.packedGroup 6 0x283a009c0b103b60adc3bd80a3000a0e344e78c6f0fa61f5c1c3801304523324444422986ee30fc49483690ef623b471c87fb045234541a842298ef61e243e88cd11b25004e97987110452004c83d9260871b1c6c35042b783b602c43bd80a3000a47448eb85fb0c6a18cc2f5808118ca1b9411d87d7223a3eac4d589a901a610046148c231af60f3a055c77b01550a561ec8a6b04360c6c1958275136e123c02841db800a2ca40518b1d01623a7c59081db004a1f5c4d48c23145e2c620edd3411002273c6378d4505ce37245548ac304e62c12058c0a301622d3c0028b2503b62dbc5ac800b0bfa15cc3298b67142a2d847e091e51dda340404489cf139a274c61380c7125221146e88ebf0b221a5477086550d0e115c0378203052a2e120edc0b116de2d845b380a3000a2c940ed87cf031d076e0588b6f1f822d845ac8ffb16ce028c002800b164a01ce5a78a15166a48ac0c78073145e32ac06189cf139a24a461f88451d7e3dac770873b092e080c4a640bf990230a46d080e31a4902c605f8b5d01622e4c5b240b1800a02fc59480a316a62d745b586b7143a26ac4d98c29190223d46e880b10ae617f45d981231242164c15b802515da0b140ed42b7817a2d4c2fe8573066605ac7858da30bbe1544343416b887e2d4a058c9b31ba226ac00280bf1652028c5a98b5d16d628740588f0b02d6009457681db96ca1c2c63e83f1108e30a435b80470acd05ae05880bf16ba2dac35b816b037f26a45d589ab000a2ca45ae837704ae0e2455d868116ca1c2c2aa8b39116a3dac22688cd090a1c9c02a8e2482d702fc0588b6b135631f40028b2916ba2d943858d4b0666028c5a989b31ba23c2c61489a90d6e28742aa8b39124240ac061816b16060e3493181db02160adc584416b96ca028c0028b2919a6125c81580c316a626a45d590a1135631f45ae870b1a960ccc4d98dd11e1626d441689b1177e314450e87df073206fc55d816b15aa142429e89e6837f042c0df456794b224841958a1f0b2a0cfc97040b1817e02c45b5416b87da0e549a3929706b203e4319816a856f26d441689ab18fa1d6444b8bde816326ac63e800516522d745b2870b1a9626d441689a9175630a40518b530d6e28742aa8b391242196c850838d037e00940af80470276211c67e8683016106fe58180051652028c5a989a917562d9485089ab18521f7c1998369056e095c1c481bf15750e3635b870b13522eac85089ab124226c45df8845185231f4197832d0536437c17e8fb117d228b42848a551c3d0a6e24b8a69102e0a6c3c889131a750ade4d58c7d16ba2d943858d4b136a20b44d48bab13622efc6148a1d0276449c85b88d9144e1dfc421421d8d6e1d6410e41bf872a38e494b40bf817e06fc1c680a3000a0adc5a48b1f16ae17f43eb87d309ef15cc26489cf139a274c49488f51ba216441dfc5df0d0e10d426b84af17950ade0df838d0146001427b82b7169a2a045af42b7817e00141c681bf09ee35142b986b7077e17f43eb82b706fa13244e789cd13a6309c49488ed11ea37442c981230bbe1a1c05e855189ae156c0738859123d13262fe85731002201491e8a530f26107c824868918ce256c4ac892907f723d42c99091206d0efe05f80a308c906fe69b838d0146001427b80bf1a8a11943eb87d3077e0ddc1be870924b2132481f81bf0e1628245ab8ab11c862cbc34089cf13a615c403984fd0f0218cc4948c3f11da37448eb8f6b01863c2c57c8497065a25b45188d830b2906fe051800515661a0402a8b310f0218cc2b491d70ff64f142339171139e121461f84c716560fec32181071b2606fc72640bf871a26a461180bf16ae390c5aa40bf814626a4611838d000a34dc27b8503017e2d7c51a89b31ba22eac4d58c291666236c2b890a104823afc298437587220dd229ec8d9153514c666d8921205a030c34681e317d102fe4d98dd1135226ac61188010f26390c5068cdb047a3c2c5d58c2918fa2cc45958571017d140e5a68e43169513de5918b1f164226b4721421d843a1b7205fc9211d7e030c05f8be91a32078c272d02d0d190e36051838d0ca63aa2232cb4917262d2a1f8cd4b07e10e361c6865f0cba19640518b33165e3654979878d0e162e4c32389ab136226a463e8845177e308c9928679234e25741f9c86b011e3a9444f8911113241ac284850c871b028c5a68b490d6e00148c18b2d0cd619b45a58efd0e162e4c3238ce7135626c44d48c7d108a2efc61193250cf225748d3820110d63a9451b889f0a120a7a1b4d27d198a3a72184c6330c250b161848d3283cf1dc43a58749135e4de47ba4153a1b218d43198f7f1e6d02fe32c87591b12289a051c005017e2dbc592815301462d6488c8ce515d22bfc193840716c21ad43b5880b166a120c2b889cf1d9a313c4998ad1071a0da20a9c0bf16de0014592911915fe2d847e081530a5604e62b98b670d7a101c0598a15027247ac4048609065a0cbc4e6884510dd054e5b38fc102a602cc6728ae9064e2d8435e8407166a120c2b888d1130247ac7f7873b0c9a052c2678160817f079c05f80a316ba12fc6728aed08ca00145948a1d0ed61cac40587df0fb226ac6148c8122322c0c08c8f5310722d9459c83f3058a2f1a1f9c6b5190231f436e86db0562324c18b832b0bf63ac209dc8a90822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafc597819d9086213c3eb89ab185231f40ce870b0d6a291451391bd24ea090a147c9a918464fd4402407f832e002c0c780a300fe00943eb89ab135232044678c2315ca2bec1e3828f14a501fe005818f0ed6028c57d87fd070e0e245668ab30d0201fc27582810c9a4ba4384903f00aa17e491642818c66076e3b58228833f065c0518b4901460014005818f15ee2d2c385876b17264ba44d589a91902233c611895d03b600940cf8ae083b71c2c974864d02a608a431a86330fe202040ed8377070e0d6411a8ac883b72e4c4da882d135630a438586b5224e076c8c18ce683b70cbc19681da84530c249aa41db8f9e28142fd8e391c3e0e4455741978146001458e8b1f16421c2c99d92e8831f1dac0e3818f0c6609da0c7ce2324d60ef41e08415055a006404084f10c6a132a09cc3090be6022631a8080806f00dc75f8088822307841e584288113278c5e38aa2806f1ad452c8b9b130a2a8c8cc845f0ec9004e35a870b0fae26a461189ab1526011c6738a611459002e0098b67014600140058b2516de2d3c50a80370ca617f42b9808915d22d847e091e502723bb44e689d3022205c66e8865481132c942b98b4f0bfa2dbc3298b6716c23f0435e91e502723bb404489cd15fe052c42283ed1bce1cf201bc01301460014005803716de2bfc2038b67164a2d847e086bd0cf2273c4e689d3108a374439e829d052e05c43e7819682e348ac4948b61080e2c945a788ed065e3214058c60f02e100de0098b6716de028c002800b164a2d3c50a80b10d9200dc5748b611f821af459a922b031e28bc2b889cf139a1a146558929187e21142d9873b092e2f6c09e8d671226183c26d403780262d9c051800500162c945b78b4f01621dec36491d70bf618d431985eb01022adc632823b223a3eac6318b611f82034c7ef86bd14c62cd491588a30a4e2f6c6d64013802602c40518005006e076c5948b6b16a608a43e987d71a8a1c2401282571ec22aea114c5fd0ae62c0c4d589b1135226cc61488f5177e37442c9865501a62d9435e899d05020464197878915aa1c4c620843f1b16177c7fb80e709ae427a0edc037002602c405180050156076c31f87d30fae009438486c9070e08a42118f61159d08a62fe865309ed076e05180b103b61f4c3eb8d450e1200941c38aaf1ec22b220edc0a3006e18fc00940ab963a2bc4329840711824ba44e7870918de1f5c6a28025070e42cc55440378162028c01b80ab0fae00948e88256815700dc5b28013000a2ca40518b530bfa15cc5b58a1d073202c44d589b3133a374432a80ab15da10fc088c8f50ae6177c09584d9027a21c2055c5730bfa26ac614859301a626cc6e88655136a20b44d88bbf16d6267447a8a1d073247441f68901223a2b5415c83910e26052c55d8c41206e17946e18ce30ca20c6c2088db2806f0e6400980b10ef61b2405180370ae602ac2fe811116be057c4e7892918de16443eb82e7089a00943e88ace82bf17f43298c3915ea48f4633812b12b226ac344841f0fad04ae2b98c2907f504462fe86530ae604444e789cd13a624a463788f51ba216441df87d2822317f43298801047a1e4c91e84c9145a1f5c9478c671356424409540ab802602c40518efd169602ac4e78c6f0fae0b9c01291d1159102ae0518584806f004c05880a3000a2c743298e9f164238fc40087130e22273c5618b0518de010401287d6802f15cc61c85fd1b35004e05880a300262dac00b938f05ba2bf44e781a918de2b9c3eb87f5070e2b3a00bc3990146004c5a6800516462dac50880b10ef62ccc32c8b5f002e009457387d719a631fc4d589a9136626d424c8497092232046118bab1ba220b45888a35034202ac5168829159e227c09e8a6b05460c2c5244017a3ae17ec3198d8b0bd62ad2009c01700261af405880a316ca4bcc57d93c5071a4ba44e781a90e1231bc57287d708aa3de200bc0130d7a2d9400986bd141a028c5a58b310d861b143e681db25e60adc0128ae50fae40ac63f89ab13523204611914f1a7a08f44118a4917d20f648be40138026076c05880a3000a155459c8b65006e2c0c00b87f50221005e0518b53143a1dec12b8ad50fae495438989ab136226a44d989b5065e0cb46148845177e2eac6e8882d1882005c0d08a6919a5005e32d8657053616dc5f48dc318060f2400b40378026076c5b28b3901462d4c50e80b10ef600dc0128aed0fae26ac4d889a9136626d46148c81177e2eac6e8882d058a42840af8cd30482125c58b80ab15aa1c4c62081a1145a20a409e8a6b14aa205480282d6834329dc7698a9a81571c843bd8e0b015632840d0867b1f26158c2a387c3003e0c8c74e415f8fae26a45d590a11356320461482c513622efc1cc8a1d0c9a196c0558ad50e263104208925506520cac5288a4921be0f645d48be8806f1dec8e891d704ae2b542fd86350c661c4c3f580370101044608c802524a9004e0ed80b10146001400980250fae26a4611838d0fae26ac6148cd513522eac61181110a0608f4721880119b62cc45958ae50f26495466980c317d228b419480e305c104463eb89ab185233544da882d1352308c4d88bbf18a22114640864d02be4bcc055878d0cf2469c20081bb022208a45968ac50cba0b143898a2d105220545078ccb106a0a52114c65924aa2b24194871314a2) (ReplayFast.packedGroup 6 0x2d640088005002e2c942b98b6f01462d3c2fe86530666002c395807715fe230477c89cf139a274c613892911ea37442c985911d7e40dc2ef85d708ae02ec29484dd01ce216448c40778022001400b8b250ae6028c5a785fd16de194c1f69075124a255c2c985d701a6403455b40178022002c0518005002e2ca45a985730bfa044412b8389197a2aec5ae8b651d1a2e4c58b80550e4e01dc59c41118022001400b8b2901462d4c2fe857300161dac3eb89ab135230a45d58591089a04443768721033104460088005002e2ca40518b530bfa15cc3eb89ab185216444d98dd111ea26a49478a1d00161cac5ae8ebf08ae04445819263087e177c81b86870a52137405d90ac82230014051801700222ca45a9928f01a617f41f6835b07220e3c27c407f8ca615cc4d589a9136644c461488f518462a246e880b10b22177c11e9041086a3cba00bc07f070e0044005872b014600140888017159232f408940178ae6194c2fe8119080e230477c92e9002e273428384af11ea177c21a852909ba2e3c2ad41198bfa194c2b98119139e27344e9892911ea374405885930b22177c81b86550d0e10d448a9090823317f43298573247a30e411e880102be107c1598535048900de2fe86530ae626a48988c23006d044e00880050146002c03f8387022215cc1c4837715922d24557868116961c2c35a8b93135626a445a8bab089a2e1c39380550ad22cb481c84c682231dac0888ac3197a2c7c5c98b2080ff0044005876b0e56028c00287d71352308c91e81110ae601fc002801101461f5c005876b022226a4611811305760d12089c0110ae6028c3eb800b0ed60fb48eb85fb1a1e034c1ad83910aed04464d48c23135623d458e8c391182100457891d718ba17ec0a58cb3163101fe32985fd151223040af403782be2a22008c00b01460014008818f006e0444004807f15fd04460c7876b0e46382c4fa8a8d0dda38b44b7823708d62f5c278863502ca1fec09c92670113057433d407f800a002c008818f006e028c01287d7136a20b44d98dd113522eac61189ab190230a43b58b0315e22bdc56b93f515e6068457d8a3515e20b1457d89f1263e2bcc2d884950162428424b8721145a20a409e8a8d102a084485740378ed6145c0578721146613ac9bc93551e8e0222008c00b000a00dc5b78b2516b2063c57f840700222ba4193807f16c2201435a8e3480ff00dc051922a802300dc005818f15fe2d645b780a3000a2d8435a922b00fe13f4203880513a637444e78b61164a2d3c50a8b35090615c48b888a719560cbc19684970022247c2ad8de90d1a078c40289cf187e2d845928b4f142a2cd4241857122e216d4197832d103501fe01b8b6f0016063c57f80a3080e20144e98dd10ed63dfc9aa85fb0c6a175c0408ab707220d6475e84f312dd00de005818f0e56028c00287df00fe28745948b5316ba2c0c25f87d316ca26ac63e8c29190200dc012811915da20e477883c7069203741588bc70aaa3afa01bc0a300fe2d4c0028b2900162d7425f87d3136637444d88bbf031e2c0c5b28333022200dc202840302a63c2c08985fb051e065c343852f1931044e3b5935503b613ac14d876b0225054e0c78b03080610141998b5d097e1f4c4d98dd113622efc4d58c7d16ca1ad439587df0c9a076c2fd86350c66020415f8153193214dc4358843032e24e448d806903c21d9468c821282a714ec7c7411180fe2d740058b650d6a12fc3e98257071206fc55d864d05021a0201bc15316522d7425f87d3136a20b44d98dd1135630a463e8b65031e2c0c0889127006e06742fd87f11b462aec1c8835b04a62ce20cecb5d143a1dac39587df26aa13f42758bc724a211349af88cc806f2d7425f87d3136a20b45b29127031e2c0c088833313622efc4d58c29143a1dac39587df0c9a06741068c990a6e076c0cf81970496093401b419d8c9a054c25f87d3136a20b45b2878b0f6e08a42fd86350c661fc4040819d05e610b40f18abb07223af41ac419d8a760ccc0ce819f8cb62ce203fc00b031e028c002807f080e0aec90d8409081627c4578819f004a2b5c3eb89ab15f630a46408013858a1ad438587d71352308c4d88bbf135631f48828047002620a4524813d04423e420cfc18f080e2bc43b58afb0e161ad45c989ab13522eac0cf8377070e0e2455f8aa50d0218cc275931f27ea125445a856914dd067e203818f15f62e4c4d98dd11352308c4d88bbf081610249fa8f0b033d0a3e5c989b31ba23c2c2fd9357032d067e35a870b06661dac8828f050f16065c089d35500fa044a0cbc5fb0c6a18cc934819c80ff002c0c7872b0146065c0cf807f051e009454b89ab135226d464088cf184620b414a800914a642fc5bd811118d609744208843113e22ac1d482d915c61a0c893819c852b2a5c4da882d1352308c4d58af915ae27c48938e010e16011c6358cdb234e2922147c07f032e067c005876b01460a3c1c38389052a0a5c5658ab10d0218cc275853905010a6e77281cb003d0a5e1bb800b02a61dac3858b9325d226a43268c2312ba1e2c3db82290c6a18cc3f8808106b208d475e86e4852b063c3b58af9157e2a945c98681135213ac1408c230c9a155c403428f8666063c3b587d7135226d4611882d051e294c85f811116f631ac64a864d045217ec31a86330102)) (q (ReplayFast.packedGroup 6 0x33c42408c43000e33dc08881610a42071c57c4001800a2cbc2b88b5b1562348c1c19233135626a49128c29188632045d58d31019e1afc3608000819f00145ad800715f22ac45978c291a620e0c2b880e31a1e181c2fd8c81244a2484194832b12da10c45f1864d0c56039c82182110f6902be5978005094e2d6c5aa8a090ae21f4c62289ab1852310c64080af0d7e1b041be92251dce01b455088fd08c61652000cee7000102be2b887d313522eac61191a516aa32ac50480af234e02ee2b88ce706560ca43e989ab14a22fa486f40af800a15c45ad8ce706560ca43e989a91756308c8d289ab000e2be44d88bbf185231145aa8cab0706038c6cc93e3244a44542fd896d086210cc5f18a1305fa1c0c326836d1d22091c51b862b057e097406740ab818a02ac81f80af01761ad481f87d3188a26ac4d88c7d1852338444d816d20a215c425b8b0681772cc45068b0f0ae211743e98c451d1a34b44d5861901ba310c0bd8a91219d02be00293b5162a458c5b186b502f626ac3fc40ab818a02ac1be85c30ada02bc05d870924b2015445c8e6f099a12a4750849f090233c43eb85210d5626d43e183dd03aa20b481340bb817628745b286b517a602fe4d5804702d902ee3ea89ab135231bc63e8c43008e226c82a80bb0d6a05b205dc153166102be0028e0f000a2d8c35a870b166e4ed45b880ab018a2f4c4d589b1135231f40238921177e308c5d58dc7234a02bc12e8101117102be00286b514322b4c72281328157031400280ab16e228745b28abb0e160e0c05d40ab815605c43858ab316620e0c3eb8571135630a462180bf1a6241540574171988a1f4c4d589b1135231f46218bbf18462eac44d905501760e0c1908ab30ae232ac8d28cb881771f4c4d58c4320aa30a4622804702da1f2c3e686b500761b3405d8ab282db1f4c4d58c4320aa31f46228df5144e2964673832b143e13148cc40ab800a286455c93b516c62cdc1c1870b0d6a2f4c05589ab136226a46148bbf18462eac9b48dc721ea115c09e91a7105103165718aed072e0314572413982721f4a0b5d19924a20b3c1d240c5800a2bac4f68add006e1f4c65589ab136226a46148c43177e308c5d591e9234a32e43b080c51545057e3eb89a91756308c8d291da82a748948a78b9e827333dc4d541198be213cc31540bb944e1f5c4d58c811852038c03c8a590b2a32b405d41138c36287a073c7470fae26ac62180e7000a1d1c3eb89ab188604444d98c77270226d441689a91756308c6408c29166e2da48008ab9276a17a49b4914f1242038c828803508be085c08d8409216d04460028b5b01cf365c5c440bb815602be91983290656287a055c0e30dad028e32e87931e0901de92c8d3716f90006000896c80c3219c2f9816d003100de56d857115b9005e2b98e78802308641a3400b95420d2c36586d0800b0014051800b0022005c01b8b4f164a17f45b7865300c22d640558653118201dc57f40ab8ae61dac4e789cd125223d42c885df089a133c37687230c9501de3b58801100a1e2c20080af017501862b98b6f15d22d3c50a872b00c201dc57f88c1064e273467c892080ef17f43298399015627344e9817100ed02ae1cc85fd0ae6194c91e823d100a01dc47289591ec61a243438ecf084240b40358123124a41d420f869c80ef30a47cc807680c317f42b98653176624944958c2918462ed44ac923d047a3d8c3448f01151213ec35a870d04422f8201bc01701460094008800b0ed600143eb89ab185200dc5948b530ae617f42c8844d01561bb47ba87210e4626bc9b8864b03ce3aec3d3806123e902ae01287d7135630a45948b5315da15cc2fe8591251e03744d98dd10caa28746408b5d062e34ac0b58077985215cc2c8845720a238140954037800a005c05180250fae26a4611801100161dac39587df006e01dc3298c39100210043c580af017602ac03fc5fd00fd02ee0428266815f38b473e872303cd01de00587df000a028c3b58011002e00dc01287d71352308c4d58c811852281458e8ae1247a15cc1f780771ede164422686ed0e121c843918b4b16162b2482091a708b2113c5424077801626a45d58c23002e1dac05180050bf6398403b8801100a1e2c15d8bad0e9649ac28a8d59205101de0518ea9002100de01280770fae26a46118653100208f461c89b31ba226ac47a8c810e5648f4460803715b62c7c0578f631b161a2482482b303c2107463388510e161ad405d87cf09260d2205dc5e121ee339a057c72b0fae26a461188c1006e2c7c56d89f90ca626cc6e889ab11ea320430185ff015e1f3c2ea85d31072313440a8003243e4122057c5ff0c061f5c4d48c2311821cac01b8b1f15b627e491e8653047a30e44da882d13622efc4d58c8116423764385904115ea339c4288815065600d41ec831f06364c9a03bc0250fae26a461189ab190230a45028b1d15c22d2491e857320a201dc7b785930b220c5c22b8d2b102e21c4754812a80ef2b8401287d71352308c4d588cf00ee101c7f785d114a501de58e80250fae26ac614812315c20fbc2b989a9184648f450289b5105a26c45df8c8118fa3aa411e88051696410457a8815063e088401a858f19b1005e00580bb0a2e00440028017164a15cc5b780a3169e17f4329807715fe02bc4608a33139a133c8e240bb802e) (ReplayFast.packedGroup 6 0x6ec52880bf177505c60b887be82af1024796406b800a286458093bd064e0f1c0d4895d14a631ac0ab83651d4610a41798cbb11560c74033806b2222302c160417b834a1a6c2f941718a261d220b6cbab184615ec3318e0918c2469411e82b282c3019c10d831b14d60d3c217832b03ca48fc074400b9756308c2bd800b11520b4a072c2bf044200d431b905f01a60f4437040e3a47a038a05fc0050faa26a4611923d136a20b44d588f5190231f450c80bf01ca0f6c8258bb1068e1b7c05e817d03061f3c194827f0852178421a84090cce3952072c005247a28645e38a2701c72a3c97b8c56817f001450c80bf01bb062c0c6834e817f1ac4311406981e216b2005cc2300162a3c7044047831a1b7434f82cd1479002e5d58c230af60b4c70491a521fa0bfc1594001800a002c0008b4f16da2ba459286111a1226ec6118a8b16ce121c5b74013800a2dbc5a78b6d24563b2c59a400b80020094002800b164e000458e8b1f15b627e43eb89ab135231bc6218c23165241548c08e6b102a336c63c8409170628b46548b2080170014000806900162d6c9728d20801700043eb89ab1902310c61480690026415402393e7001602fc385910b1695004e00287d71352308c4d58c81185228645b88b6316a2469c66d8012817f02fc3eb4047800a1f5c4d58c43236a415461487cd0f9e0ca41958047143e1c2c260859080171f2c35d86b90076002a034c00515d62b845768dd715b900860028b6d1f8e1b82000c00116b22d8435a8b2515d20084589907f0e1a01a406e8439233503765b080050cfe28545b68b6f08721c3435a817b11be05c445e9013203e24244b9861912ca1d8406e924317c2086409940698e1a1ad459280e300d22dba071c7cf066e0ce46174069800a1c3435a8b250f9e05ec4b9924312122db450a80691a2616543b0875f12522e7a034c00506560ca43e7870d0d6a2c945b68a150cfe039419f833d1c0e434430c89c120a604ca010c00116c22c945748b5900d2008421c80e282270dec55b40e386ee2c945748113000a1ad445e89bb16da1c3c56880e3203e1b4c5c440e381a6038c55b85c300aa22e40a28485166a041c83b4113800a2db459286b5117a22fc4dd896515d2044c80f814912ce1f92089c0050d6a2db41a186df0b1e3422010c0050ada2d8435a8b2516da1f3c193832906560cdc19c833515fe0584384870f15a200843b08bd5089a0dec0b64021800a2d843878ad116de15b435a8b6d142a044c3a980b30ebe1b4c2ca8b35124a24a4655837b184627041b88ab711f2342440285c3117239bc0e385fb0c9a0082089c11313821fa430d8a1f17a9044e4b489290dc2044c2c94161800a0cd419c833706560ca43e786b5164a2db46178161143e1d847e382b082c300143e7833916da186c2c98929138246d2034c00500022d645b086b5164a2ba45b6806902c21d841f18221068e231445f88c3176a22f44e086e10b121fa20b0c06900022d645928ae9000a2db45b78b610d6a285459a84830ae232ac45e892500762e7a034c00500022d845ac8b2502c21c3c56887090ada1ad45748b6d00d21d841f1822120aa27044b488c30dc20d3c22680e302db2adc2e18e4680d300045748b6116b22c940b0870f0e12001450a8b6d16b22c9403487cf16de2d8459a8cab033d01a619487cf00d246d430d80e502da063a0cfc00506560ca43e78ad116de2d645928b6d142a287c0cf8595125227045cf86191a11067e0028b350f9e2dbc2b68b2516da285406980e3156e170c02a88b91cde0e4c0a284cd090a127c08384810b6e13f461f8b9e833b1864681419987ca186c0728c9c82db0f9430d816d0b25065e1f1822120c505865ac816115d1063e64d888082e30f9430d844882db24bc49488c913820d3c36c87e882c3001459a857116de2d8435a8b6d142a32ac023893312e627348d291bf1086058424188bd1382259482a91b51bea289a0b0c5710d6a2854194832b14d22e142db8fb108ae2fa410f896b1a61039e50788690cf20bec534404798fa30a46218047124241548da83b48003000458f8dd901ce2ca4002867f13f22b6c5938b21160a013c58c41538e161f4c4d88ce11356339c828832b026701b4513891f14621574228848b0961013e38587d313622efc4d48c23191a44144d58c4320aa338424880af0afa15fc64b87cf020232e44218a9f144203144188383009d040633692e9036e3882073c001163e2c846ec8adb01ce2ca40028b27094e1c2c4fc87d31356310c873905502021f3c0628b1900f715f42bf807a8203001459389f9015e2c62073c37d15b503161f2809103162f0203dc06d144e23f4518846100f502be38587d313622efc4d48c23191a44144d58c4320aa2eac6408ce720a246941958a69197216dc7d88be9043e0e045ce40ab8c0e056409c4001818a02ac5ae8001015d033e0b38e37038d02be002903f16b62c343e989a91756308c4d88bbf135632046218c2918de2d545048b2f0ae2124465591a5235e465c05780cf06fa3b9c5cf40cf85fa02ea057c7d3135630a42b891af13522eac5fb849113622efc6408c43188a0e0c9f18109089e28c44118a271dce0bf2000c005018a02ac5ae80af24b21c242b684a716b62d54504867f000204742e1837d00aa22e473787d7099a1514750849f1356))) (q (q (ReplayFast.packedGroup 6 0x4bd214bc00526b90a560028cb4851f00146794281800a4df213fc005098109e6002936884cf00149de425b800a0d8a129c005083101c60028070849b001450c4245800a2da2114c0051019085e0028b6c84270014575420d800a2ae20f3c005164d07860028b6283b700145a841d5800a2dc20e6c0051629071e0028b36837f00141fc41b7800a0ffa0d4c00507f906960028b5a8223001456940dd800a2c02056ce43250227348358d4680cf1d840e6401b800a2d6c7248b48800700140018b5515c62d6c0008b5d0036019c41b8d3716ae365c08889c31376260c611873b07ee390c26786250e61019e0338c3280f318942f84067800a1cac0018b2f003619fc5ad8b5d16aa2b8c50480010b0e1f5c027cc431a122e24288800711ea32044d489b518de308c5d5882d18f227ac69e91a7145a210c4888923127221fc3b1806723760b3c30e81e521e231d201ac7d51e0a45ec4d585cf04f1006e002800316b62d745aa8ae3141200042c38b490036194c3008c5515bd006e002800316b64d3c5a48b5d16aa2b8c50492e7165e2a5c3f68d211d0a23cc73389ab136a006c30a8bff0ea63594167878b190220b457c91bb069e473c3db80cf1e4e034c1bf401b800a2d745ad8b551352308c54989ab188639ac4228a09106e2d5c62f8d971002200c00d8dcb0cbe02b47484003800a00d40008587009e2d8c572800316c9013e00280350e161f544d58c7d1886226c0278b7115da2d4c0038d0911622c0c2fd8601019e007c2f984f309e201e400c913303a20c0c17a4079800a26ac5b880071c462c0a027c0050e161f544d48c2313622efc4d58c4318fa1ad40278aeb15c202fc66d91cb1f65013e002870b0faa26a461189b1177e46fc35a9105175626ac6408c7d01ba2d4466d8a2d166e013c517857d0afe01e440940dd834a1c2c3ea89ab19020f94048815b043e03720d2c70b0faa26ac62186b518fa02fc4d48c2313622efc6378fb3081631e20c4c92117f61e7409e41838ebe18548bd41538c5a1db413b407b89e2051a001ca0d16964bcc59887d7135626a44d98c6f18fa310c6408c231ba2369c8c09055047a20ec51388fb02a61f2c3e7857d103a0864001834700f61c5c0ec84611ec61f84370407b8f9e1f5c4d58c8118de369c62190552302289c40e8219068e1f2c41f89951352308c11e89b31ba231f403d90ed23121e6c3f08a7082a72eac61191a50971013e35a892120a20cac0028b7114322cdc71591a514d100d6002804f006a054c38587d5135631f4621889b03062bb400388b11a122c0c2fd8189019e0c642f98ee50ce60dcc00c41898e161f544d58c4317121d7c35a8c7d017e0974734805d107622640c48b38831f3b941b941898e161f544d88bbf13561ad42bd9051124204f424b8e1305fa093a0c1c25d02b71c2c3ea89a9184626c45df91bf1356439c35a8c7d188602fc4da882d02b644bc2058ddf0abe0b620adc70b0d6a44148df8fb3011e0f84459825b0121054e0278b6518662b941ee8a0d0cfe00042c38c43000e355482a8b891a122bec5af87530ebe17ec0a98a3d063205e4772872e82a72b945988c4307ba35543eb816d135102fe3b087e5059a1b72057c70b0faa26a461189b1177e26ac05483d7254102a66218cdf0e161ad488290e7197229048a8404f800a2d8c35a870b16e22bac01a825d0faa26c44d48bbf184646fc02780050e561c2c3ea89ab190231f45758a1900f22cdc35a870b0faa26a461189b1177e44148df8d3d015101e600286b50e162864194821900f220e41a38bdf0dbe06243ed40a98e161f544d88bbf13561ad45288fb0809f00145b18b710faa26a461189b1177e26ac50c935d16d207b47828803037621ac4888b37220a20a460688451c12056c5284035817e00d492c867f0002161c81289ab135231f46218c811756226c82a804f16ca2b5435a821f21d20f7468483a1068e03742de87cf147a2ce458b8bf502a5013e01a80bf204a26ac621925918fa226c4da882d1352308c4d88bbf000202a487386b5220a46fc62190550cfe161c0c7821f030616fc7398fb3009e2f9c555404f8d6a013c03d80ae831f310c82a8ac51a7a342465c884321f23d320c1cc81188631f483240a9959a02a468440bf817e00d492c869715ca060c0c78adc83431f544d48c23216a289c0cfc3e12541063e56b8aed0faa26c45df89a91846441455e89ab18fa282c4f68d3d197205e41f08ddf1c6e024420085fb0c1a071c13b906d0101060e01a8aed0d2e496457287d513622efc4d48c23220a323455e89ab18fa282c4da882d13da02fc395839926ca3d9c2038ea31bbe257a0b0c7cf065e46945348a29145a397c48c881309be110a05fc0350cfe00042c38161017d05f65138a01113a43720b0cd971a6e49648128a7f135627a460a8ace817f365c92c8aed15ca2b9c55e92070faa25c47828e4f135626a4125824918fa310c4228c2324a2269c3f28bd110060e7448b4035800a2d8c35a8b711c8a2b4c57592590cfe00042c3902517b226ac4d889a9136a31f46408c51177e308c41680bf000a1cac5b18ad31c8a3f5428786b5220a46fc575867f0b0e00d469e8b36806b28a44c6876507b20c6c8dd803502c2049c13a40bf800a2d8c63e8fd50a1e1ad45b89105237e28649ae81ed16d23c144018ccb0a12) (ReplayFast.packedGroup 6 0x283c6658a5081d3308c0c8813319b6072c0748a93234e1c4c41e8861038207145d58a1116222ccc248865911ad070623b87210381072e5068ae50fda2d7a0e0c1c1038b28bc56e89fd0fd907065738b890ea61bb20c8c229040e1e2c3d0880110061934329840100c2054c067915a829b000c57d8abf05ce26a4611814c81d32b3c5178ac481b318c404040d1800608a40688aed15c22b74733878b040e481a068c7d71356310c001872301b207545a980071a122e2458185fb0c021d4c3718e0b007e05bc00f85470cf644cc0e881ef01a103663eb89a9184608a400180e901b205c409940d981d21f5c4da882d1352308c4d88bbf1356320462182290006001c0a68c2304521c8c12e81710a8203642008d09171217ec30087530dc6382c01f81ce82e31c8c3b48edb0dde05c4705803f08f208dc772808101ea05720a6d3bf04da1b3a074c7d71352308c4d580030e4611dc76d80e90267078414d8e43048903a66218c2d17110396570821315ae4d945ff93a081b32d2c77e850308fe2d345858803264a06ec2fa83dd0efe477a050c3d50ad62052008c6310c5a0202001c0d90002000c0508b5916c21c3458985bd0e1e2dbc574821701d2052409980b316ce3f0419c8b89179e27044dd89c712d2230c611882d01ca3a8c40086790a66037c19480108267085c0a48ae916de2b442de80e915fe2d8435a8a15067a2cd42bd8663032e035455b81c117123b444e084090816230c61f9057249611ba074c217142a0f4c09940a180062dbc50a821716b22ba40a4813304322cd45b086b515fe03640008587067a198c2bd80a1032e0534568821f20ce25d42f6875f03221834033883b15ea214c4e789d511863674476882d1762371c19580e917ce28b20a6c003166a000406c8a15042e2d64574814902662bfc10c833d0af6198c5b086b504ba0da40a6419795fe2dbc10b85fb0c6e1f9c17a876f055a27044dd878b0f2e1e643a688ed184623ac267832b14fa20120a6c25d00062cd400080d9142a085c5ac8ae9029204cc57f8219067a15ec3318b610d6a065c55b81c503822c4c2488c211bfe24c46fd9149029907165c48ed1138210044b4832107a21b6a0e0c56d067a1d4c0e2809f082a070419085ad08d211cc27a916902d305a406841c58e4e15b43a98ee5239e1f0c19182ec832f000406c8003142a085c5ac8ae9029204cc57f8219067a2d8435a80d51626063c3a98e371712065c0bc834b1381063e000818f082a045c0f48c1703de072c04287ad0d55063e772818f00321d240e28739205d07167848b3a81ab15b439380551cde0a4c75086928143000c59a800101b2285410b8b5915d22dbc0a4813315fe086419e857b0cc62d8435a867f03362b4410f90670bda1d7c0c885fb014216fc2de80d483231f9c65189c1172a26ea050c00316b22ba410b800101b228545b7814902662bfc5b086b50432066c56890670ea60cf433f80a101aa15b4863905d0d6606440e28e231dca429a050c001067a0284394837b1dca1032050c56d218e1acc0f48ee50b9a1f14050854705aa0c920cdcb35067a15ec5b7866316c2085c0a48ae904ba0d8c0cd83698b7e16f46558ab7162645242488dff1bf624c40a6c79902990d8e2fd863705ea1dbc156914c8337097459a833d0af6198c5b0821702922ba41b18ab703362c4c2488c211bfe45246fd8931167a0bfc0a6419b8ada1c9c863905d0d6606440cd81c5077a3b9420087bf0ea63b421b1c36306f6063c1b4437b882a045c0f48c170d5a072c0f743699dca00642b286b30d5207ac2a38e0c86c715b445c90c70a9639ba19ec625044108660018b61042e052406c867f15d22d6450a80010b0e02cc5b38fc1067a065c8318c15179e0ce410c88e512e627343bf836884430c6406786491fd104ce1938007080e23944e688052202200c4bf8ea319760bcc10f822121f1035659a8b13092215ec331821f0d6a085c50a8ab7009a37fc53a89311a7203543cb8965120e0ca45ce8a0b1a9204ca1a3cd4d162503661b1800316de2d64000821702922d3c5748a150b0e2d84387837b139e27344ea88c3188620b482a91811cd61f941a888210daa22b442a8347069e471c19580d886f72d843878ad1042e2d3c5748a150b0e48ac529880510022bfc200878b1f82394c1b980890c022b7a044c153019e07bc83683bd0102068c030801f09e613c404443638452000c10b814916de2d3c5748b59142a48ac59a8b610d6a0d8c4e789cd13aa3674621882d1b8e0d445638a2d08121e64894922e86c71ad45498cdb047a0d8c767882920ce2e2483188ab1382271c1108219063a36744168fb1085e125c53484fb027a15fc30a901486d3245c72143638ebe1d843a98cdb152628d44008ecf09f628b43c58a2706a21b1c4e38553105a30ea1a8d055230239ac40a434b92d2352436e86db107608642288a79027a23b2002c00518310d0e0028a8a867f0014478433d800a395a19cc00517990cde0028e26866b00146ad41df800a077a190c00513ed0826002820883db00140f6431f800a162a18bc00524810c2e002918a86130014512409b800a026a17ac005128d0b860028c1e83df00140f742d9800a458a162c00527690aee0029142856f001480042b3800a3f62158c00509750a8e00285ee853b0014600429b800a)) (q (ReplayFast.packedGroup 6 0x30a46708bbf18462eac8d38a29123e06640e682090e222fdc8cb900b0aba12c42278823032208320ccc00900061da439980cf0e4206444f9827882f71da46fe87d70e66006433a817a8323388c00c867503d2045c1a9417b9356310c68485fb00c105c62b68e6c82cb064437340e581ca07545b78aed01eb021c58140e580be002433f80e515d22d845928aff042e001c4e688e507a60c9c50a819912c6101c4ae8ea3085231ac3cc900e818b1f5c4da882d1352308c4d58c4318524d9474280c513da2b6c5728ad715ba00dc8f491a7080e03d2062c0070189039602f800901ca084c0f380dd04ce1f5c1e3830081cb4d9407289ed15b62b9456b8add006e101c3eb8ddf1d0a26a44da8c23105a2dec07ad19d02bd039633f8087018b4d9498f8afb13e22bcc57892250fae0cd46558e85135626a44da8c6f0c362e7c16782cb1902308c4168fad0f6a06b48d3900e80d72bec1738abe80bf0024001810500be085c5748b6f16c22c4c0a4806b067a2cd45b380b31f82124435e87e5138226ec4e388c31b3a308c4168c7311163a8c4f5912923bd01ae10b8149000604145898b6115d22854312867f15fe06fc1938407000e25fc4aa88e51212273410880d322023a8c4ae85a705e6345c7e085bf09221da407a8fa501c9017e0048003020a161c33f805f16ca075450e8aed162e0f7438880910faa26ac4d889a9136a310c0038bbf175620b45c48b030a220cf459c8b6b0efe17d43ae8a3d018a377c3e788a90821017e0048003020a01ac3eb89b1177e0cf404a805f15ca2b7456c920723222b9a04ac1e1039a071c14b91910489017e19e8105012a1f5c4d98c771356310c31283190b0e19fc364805f270205ec0b2817103671c4c0c8c71115810596291816482f72c3c5af8ab3159a372c6848b890a2228f40c58cee82e326a461189b1177e26ac37381710496092402786bd0f1a283c5038a50809f013c4d541658fae26cc63b9381136a20b44d48c2313622efc4d58c8116622c1c5998ac5155621f41ee91a71d46283c9258ccb091d017e08287d713522eac61189b1177e26ac64085870cfe1b2408e85bf03663e9c2d381f501a6017c7b882310e1209649768527048e0dbc72583c5155a0d243e7832b02ca46940b88b0f16be2b347648a2d17d21224409417193622efc4d58869009d059659888691665025631283190fae26a4611833d012a329c0b381f10be619cc16d8018812b1c8c31283190dc608b401f864d0ce605bc4008019012a1e2c189406b8012000c08285870cfe1b243eb89ab135226d462188cf184620b403589ed04262b5c56e936527421f9469e840718da14446ef80bb8582109a035c9b5105a26a461189b119c226ac640806b01761cac0b2406b83c207340e380dd04ce01ac1048b7b1a7a0d9438889eb1a5609ac54f416593563204603800715f6013c579414d836608b47d340f58e4618943b48edb045a00fc23c8bd701ea05940bd85a681cb1da456881051626189455b8ff3089a16ac3798f3d135e0e8c2f940d1962e2c0c3888d78817726ac4d88007177e2bec5778af309da464457e401380262c9203fce9b22fe289a004c00902e200240a6807f0012000c36480d101ca2d2c57081db140a2b241ee82e70e2602444d589b1135226d430c861b188632045df8c23105a2e248d38ea31a4e359410d8ee7165a1ed488280ba81a3034458e407f801201fc0b8c21716de2d3c592861102920d0c7e0922b1b7d01fe004807f029b07545a982bb1a422bb203fc25d001201fc0728b4b15c22c740ed8a0507ba1f5c6908e85135626c44d489b518de186430d8c43108a2efc611882d18f2469c751814d1dfa2d3428186bd1b963a6c65b8a65112614cc639836b0e8505360ed8b1d15c2348430387d713522eac4d58c811886186c30c85fb07ba3a1450280030d921cac0678d651c463b9c1678061165a460c92a910d0c9a16cc1948a6881cb000c00486c90fae26ac4d489b318462eac6e880d101ca02c60f091a700e32a4c61481c705360b140388f6b0482200405886f90a6103963eb89b31ba226a461189ab188630a400186c90c2220ac62491310fce3d8c168910315ca46dc8d38cb710863594427850f237216442cc81e3048503463eb89b5105a26a461189ab1902310c56d81e713f22c840ef8b891cd62a4c1ee87ed234e336c30a88431aca213c7d682cf03c6378a03fc0d104ba01fc3eb89ab1352310c61180e509a605c40a6407f84ba1cac3eb89ab188603940a6807f02e34164035414d83ce001c57841419852181c68e8cf681a32b840ed808715ed002600180d1042e2ba45b78b4f16c205340048aff04522cd40a08b35169e2ba410b87691a5e081c589879f0f4212447ef8cbf019e0c0c044414d96c22d3c5b7821704522cd4074c0e902832d9c0598ec5145d03a63b4814102e1034600180d101d22d940ea8b53143a2bb456a83dd05ce1c4c04889ab136226a42fd86170c2a310c6408bbf17562e243a98b39029a2dac6208e9b03222c5c24885f5060a210c124865b103a34420c8c4770e423edc2d5821101a635820a6c1d517121d4c50e82290d921cac1038d651a5e1e2c7738cc1162d03a611480d10012161c00186c9029a1f5c4d589b11352310c5df8c2301d22d2c57081db140a2cb456491a71a7a013c38986bd0f1a) (q (ReplayFast.packedGroup 6 0x97a044c5bf02e21c9c149863b01a901861be8002804b000c0128ae90226009459a8b4f16c22dbc5748217000601841bc814904522b44074801280c30474012922b166a2d3c5b08b6f15d2285410b800300022d642c386b500c22c4c38684910ece31c4839878b06f205245688cbf183623cc57f83730112273c4e68969118630fc6ce8c43017e344464b8821144e1f3c2bf881d03ee215454a4089900a36ac200808880c32d64000922b166a2d3c5b78ae9142a085c00184a70b820de40a48ad10a86398c60d8aff00c22d9c6d28a2e80c304f44e68c431a1217ec3008060827b1ad40018cdb146a20146548dab145a20a4200841f01120d44300857b138226ec4e288ed11d6374409e85df0d1613448164189965a11fc5a58b0b169a3bf424886bd0c8d04b614d81c703c2073408bc101025903ee1eb9154804b0094001409f8ed23b943e1408598863e1c85f8fb280bf180458e4037994e39fc04040098c9e0a2a002c26705a6071a001c05f0012000c01b8005042e2ba45b78b61029203943b48b350cc615ec0428b250c0e191491c878b13761d2447592b0810b085c5748b6f166a15ec331876902920e640828b13092206240428ab71a9a32ac59e8933187e102464088f5139e492c7048a7d0f163df2042c415013e085c0a485bf03d2045c60b80fb03de02144f7878b01020bd433b85fb232a13d20c4cb35020a2c4c248857b0cc61da46fe8399036e3b9400c8637239e1d2429384cf09de151c05b84531a9a2cf43cc893311ea29f2072cb61142a085c5b380b31f821af45c489c31376260c6118ee10d2a1cec91e8e430cf20bdc26c85cf105204f42ec404f999a2002005c6bd135626a4621884518461f8c39d85cf1c85001602f80090cfe000c3648005010e062400587d71a4226ac30380e5009e2ca20c4caed15ca2b6407a8adc810f06640ea400b8d92002c5b28a1d16722c5c1ee857b0e2212446e480911d0a26ac4d889a9136a182c3068c4319022efc5d5882d17ea34443328087105228b40478843102a265474d8ee70311021e1ee877f05fa3b9c6b2400b87ba021c5068b31161e1f5c6908e85135218340b6800b1d35021e2c3867f0d92013e1ee87d71a423a144d589b1135226cc4da8c6f010e182c3068c8119c2308c63b882d1f7241048d390b5217223dc48d8a27009e157416791bb160e0d3c09381dc810f0f744d589a9136a310c6408c23105a39a46848b89155a48f48d390b50c1621fc16f8a26800b017c00480030d92129c0828017000a2bb41098ae515b62b743038663244a491416b8cd30812102c0434005820a00144c981d4800b041400b81ad049a07840e381e70cc6491465580050956102420584970df220a409e9254835b04140d68987020a19fc3648b1913f21f5c612878d009d0156390856d0b8605c445c8055072615345c082e5010207ac35141bf8a1e0f7c6b241b79dca3c220d6c9871641069e609804d04963bdc38240e5941a2c840a08b30806f017c01b821715d22dbc57f8007139a101c1698b3481a32bec3888aee818b03940ea40879956125c5dc403780be00dc0438aed15ca2b640688adc810f0314043819983c2071c0e680f58e22335c6a64087810e037e57d8af315de03466a68d871b9103165b280d103a900de00480030d9204140628aed04262b5c9b28036818b0024001810500be19fc06f80c501cb071c133924481bf03d40ea40b58a2228f201bc40715ba084c4f68adb244a1f5c74289ab135226d46ef8c29188620b401b919d1ac900de5d58c2304260f5456e89ed15b600dc912914f23d246948ed8a411e59017e004800300be03941cc80b5042e2ba45b78b61164a2cd40bd8b6701663f0435e8b891382270c4dd84831306308c1948ee11a7a27ac40180df0522100415f83bb0786059c0db417b8ed2033c3998dfd1fbe006483684d50631043e62188450fc61cec2fd820a816b039402f80090cfe000c36480b516ca2ca40ea8a1d15da0f7459c855513f61f5c6908e85135626c44d489b50bf6186c6408bbf175620b40bd8b6b0d7a1d745f88e9b133a217c447894f06520cac09e849719a643840dc810f0ce21ed45fd8713044905ee3a986c90e561ccc39a8dfd1aca13ac2798019057e467433a80810802484431540b581ca017c00480b513da2b6c1098ae515ba00dc3eb89ab135230a46218c23175647a48d291a723b60afc1ef84d51d0a1d741108ae6816b017c004800302f602d450681e116be2c8459883dd244a1f5c74289ab135231bc3ae8c43229e0dc463c40b5816a09340f381c7058a09143eb8cab0d7a26c44d49255177e308c194832b234e34f40738a69011e1c4c6398899055d02d633f86c9034e1f5c1ee89ab136226a44da8c6f1852310c6408845177e308c4168cd5236a2e2468491a71d4614440cc878d1b96390c6938bf11d36153c41f88210e26303444e88b3110602d40f291c683332ccc6b28199229e3eb408e900e834f19fc4fc8b1916461f5c1ee89ab136226a44da8c4319022efc611882d171234246e589eb234e34f4288808f147a22cc0c581870692471c194832b0e26039a0cccab51aca0b3c3da417b81ca002400187690e6637f400c817b03c234842fd831882f70024001876901ca1ccc6fe8019034e033c02f867f02f6079c0e382c50fae32ac4d589b11352) (ReplayFast.packedGroup 6 0x1a411c844513321e2414e86f5078a040c68f85fb0c85007600081b70142001436487d5135626a44da8c291886308c5d5882d026e007465e8069035a04740d7867f092a2bcc98f8af11a7a469c8db866b23b6027e41e926f1f5900763ea89a9184626c45df89ab108a310c61481b70cfe028400286c90382066c23389eb0f1a1af443486790cda3fac50982fb145200748f489191a4e136c39d4069800215b4390876900d23b6c7ff86050dde11ac040823301e61a3c0ae8019060e027a0e2c849054d070600286c90faa26c44d48bbf1846119c0cd86bd10d219e4882873e83374e3c57e8a11033506de05081b716060c2c61a41b784520284002819700021f5c4d589a91886308c1dc93bf0ea61e2c3c682dd197a1d2c3a4840d25921c8428940b5a39a347a050c001000a028433f84470c4a505c3eb89b1135231446708bbf016a2d9458b8abb16721c442488f1f15aa01345c684b5034e14bc2968f9a816b00040508625282e001422385871e3e1f5c4d98c77270226d441689ab188619fc00286c9009606b457d93c5159a37b46c0818f102202d20d6c7d7136631dc9c089a9184626c467081ad035f101c0cd41ad8cfe2afc5528aef15e634f48d3804d092205c64f58a9e814300140b88b6500022c0c1e68b53143a3c7c56a871305ce4a344d589b1135226d430b8c43177e2eac4168d8116722ddc0d68b6b1882028451684990cae1e3c7cd41ad8ea62d4c30b8615143a08a4364872b040e3594697878b1f5a2c5c3418f9c82e305c40cbcafb278a2ef45a54171800a08a43eb89a918464efc3c5878d040e0b720b0c78d10f504de66a89f881832c6458e8e9f1ccd012e0d98b0f0e3a2b32002c04b049a078406e81d5034a071c35a870b0faa26ac4d889a918fa308c5d58a5312ba0014326829b0f160a5c03c81e7058a4954057d26302c101e6000862500f213cc27586fb24621dbc7aa8096809702bc5b28a1d16722c0c5ae86b50e160f343ea928d135626c44d48c7d18862efc5d5869f1b02355405f804b0aaa2ca4931861b17f6019c51389910f3a04da025c0af16ba2d9438587d5135631f435a8c43017e2c0c1e68d55035e4a3434f89a9175626c45df8b39143a0304025805d0af62fd430689951242498c3ce8a2702530cbc518404b800219fc2c38b031356310c6c0875318fa2d9435a80bf0d3e26d441689b318ee26c45df85fb1672287451e94170c9205e46ef818b030e3d3455d8401025e04a418a804b020e03c458b8491009a325c56a8247187903c60009417029a15b42de81fd061e417449387a7054503060008b5d16ca1c2c3ea89ab18fa1ad462180bf1b024a3434f89b5105a26a45d589b1177e233c2fd83cd167228745a980f11f0e2ddc0338a2710ba03047e590ab15763f241548491162d030643686b5080628e4516849917f6325c2dc87cf103a03040b840af815e2d543eb921b14122be44d589a9136a063c6218c23105a065c9d3419b8faa4a344d589a9136a063c6218c23105a065e6c0867902f74674074c5111ac902be0578a0d15f64f141e687d718da3a144d489b5031e019c611882d14da109a057c6b50e161f544d589b1135226d463e8c43177e308c416889b017e323407480af15e64c7c57891b71a7a476a074c70b0faa26a461186b513622efc64689ab18fa310c05f889b136a20b407480af815e02140bd8d3d1f66063e2038dde82f72cb41e684071d460492074c0010b0e1c2c3ea89a918461ad44d88bbf220a32344d58c7d188602fc44d89b5105a26cc63b90e715e603a469e88291f6623ec1f080910bf6185c0c58f4d030e2bdca0b8aa5025e2c6c13582650dbe373c62c41618e161ad45df8dc7065e46948de8b7b01ce098c0b0417183fe0eba0a6c0010b7a3cfa0a4c3b915ee0a045c18cfe82832d2c2d28dec827b08fc5b2411398fa226c6218afb16062bdc57c8aa5237e439c0188a9319b6078c5c1884307cd03c63ea8091135626c44d486010c1a2efc6118b4b140a2d4c0548b4881d32bec4f88b0302b62be2072c33300010356305860d144e2a6444e82a08113189c3b984eb0e661cd2034c6270ee60bba030c64d021d015680b8e2e807f103c8a84025a2ea022a003c78b1ccd000e18c864900310006001806115d2044c0308b3516c22dbc5748217004a000c1bc814915a2000402a8b13092200fc59285711956001c5b380b30d7a2e244e089bb187e36742418c23233e31cc19489510cf1001e5928b130e46001c499839f02f625ea003ca15042e001c0a0817b15fd00fe01f80e50c4a053201fc7230ed200fc11686ef01e208dc94f400180c22ba4001837915a22cd45b08b6f142a085c012867f00022d642c3808916261c340348b67118e30544b9406980c22d8459a8003004a2ba41bc8ad100020224589849116b21c3435a85bf042e05245b7806915fe066c19e857b0cc6065c610818f0ea62e241a08ed1138225cc204840b20ae28dc64b40698d6a16fc2038327000e306c7f689730c9a19b4335862500f23ec439c84f303ea01a2030c0030e8e01845768add15ca009433f8003023a3abc1c380d500aa2b6424887111b92040408b89b1135219ac6708c23234e097a06ac003070e3abc08e806115da2b7457280250cfe0004571839701122b643e984910202045c4d889a90cd633845df8c23191a))))) (q (q (q (ReplayFast.packedGroup 6 0x7541c4820d0172111403181e7058a07340e38209034a40fc3e98cab0202437c35a89b1015f2efc67a4083800a0ddc0578083027e474c092870b00c60502092c00506ee1f4c4d589b113522efc6118063000a0e24614813718862a945558ab11552337c0d44083800202bc12e8023000a0ddc08e844500c640fc3e989ab1852052409281970105052607287d3135630a409b89a91846233c6218c7d15f62d945aa8b0f16422cc49e283cd12ba337c1308571229e47a469e8a7b24c62c2417c8ffc824b1f4c4d48bab13622efc670867f024a2ce45ae8b170aaa2ca42488bf70d6a34445fd82fd087504963e989ab1352308c4d88bbf19c2469c0928b1f165e2c348a781ae824b03948d388cf188631f400283770d6a439c8828149080e0f3452981ad035e2c6409291b708ba06d40b583aa835f19fc69e82c6835b310c0188c29026e2c1458381a9a3d2066e69e8fb282930004578931f15de117445a40af8002008c00280b91e3e04fc057870b02830e2455840af8002001401180b923a604fc05787d31352308c1c48660815f00040028377017209743128085015e00e209fc389156502be3e989a9184626c4670867f000a0e248d38aab1a7a0bc2042c001017216f479f89a304aa08ac0fe8323050d008e0028085004602a61c3811080470014042825724c2008c1c380939592375c56140658e921d2c20684eb09e215bc964402380020014372837701fa480c6b182e3062e06a4049802314564a7402d8065027d008e00080050dca480c6b1831704b603f41bb89cb004611f2042c001000a02140f081d503b6099c1c4820d0152079c0e3829b22e24ba4104870b04e60692054c001041a075478f898f207e04b2042c00506ee021400080af000a3c7c054903f131e044e1c4835d156502a600087d3135626c44d489b318de31f46218bbf1846374444d811301524ab490140af800a0ddc0cd8085810a018c05789c1137630fc611813d277e04c497d8b4a82631c2c37b8eee815f05043858a4a810b00043e989ab1352310c611814102624efc042878d149632f416e40858fa626ac62183b9185204dc4d98dd113522eac61189b1177e31f435a87610ebe46fc8828149010a2cb458e9183015e339a098cb030616314a089c0050712044c55d8131155d066e00080051e3e066c1c48ab315762a945588aaf1556101c2a4419b8002263c9018d6304b60c5c11a848d0101065e3e989ab135230a45d5813702722c8458c8d4d160905d63398174831f4ba40558663163105760008b6516ba1c2c18687d3089a26ac0ae85af16d505ee56a838b157503ee44d8dd9008d02a66218b4915ee03ec054415d9c6e0af2098d0bf18863e1c55989e515622a4c22d40a9969602a45a941298ac61e7c3e140f398861aba06fc8211a8503762b8815e81ab00047a38d6901b216aa068cad50e3a2c5a062c8cd148d02d6306860b144e04a406a4083965223340418b3880bf181c02f40a1800218dc0c9808080d7079c3ec8573218900ce2488bf5006501962d584710229018e9638000806734140d3401d82722aa2004cab500122aaa002c005003a0312002c01d03aa099c06e8005006600040f381d503c2018c088871305ce26c44d48ce118462eac33c8b7b14a6257463582450f161da43db8749038e0a6c27586591a7a01a40e6820908f62fdc6099019016e2fa2031c001197a0a5c1534033803a075413380dd000a00040ea81e11e3e044438982e7136226a46708c230cf22dec5298c6b048a1da469781c70536073410486591a7a05dc609820c803b0074002803316ca2c0c1e6806500c62ca2032c001079a28743648f1f15aa1c4c173928d135626c44da86010c1618346218c51177e20b45a98d8102ee041455d8b17009a03cc01f8d65102a1dfc2fa8a2c807f0c6c167827480670074002803f15f6065c1e680331642018e3038d1e8067000478f8105159a012c0198b30807f00740318065007e1f5a032c001000a00740358af100ca181c05a406b8002018c00e80051e3e01ac62a803f0faa0b9c0d98105159100fe20389ab135226d40c78c43184620b46c08c53208219e401f8b7b233a144474a406b803a27c42768afd00d62afc4d8800b0e262efc3ae875b18820682031c001003a0014364872b197a018c03287d7080e0f344d589b5031e310c41691171b02314c4fc817a80cb00744f88af100d62afc3038573135626a46378713012245ec6148c2307be0f84820923d234e068441e83570a1e21cc1d8815480c7000400287690e5600743648d2f0a7e1f544d589a91886308c820923d234e28a44c680a1035e360403180650ec502863b48d2f01bd007600280a1036e007458183cd165228745b2867f01a22dac35e855516721f5c92a89ab136226a4742832d18862efc5d586af1d36224c4a782a5092e334c87081b90ce202346dd8bfb0e0e1c4c12740f3880a464a068c001079a2ca450e8b650d921cac65e80690aaa2ce456a81b3162e1f5c742928d082e26c44da85110c36041c628882d1aca467418d82cf080209bc6de824706ea2aea05dc4d50262020200ec0a1003a283457d93c516420f3459887d7244a31b44d589a9136a063c4678c23105a34f405d401d8002007438880f301a214fc0e240f3803a1c4c38481b70142001403480f3157e411c15340f38002) (ReplayFast.packedGroup 6 0x2eac611920f1dfe0844166836101a642745838b11229e469465b40ab8f8e03ec055814681f71f4c4d58c4303360012055c7d313622efc4d58c4318fa19fc00285fb0442365c98a8d370fca346407d407b80f6010c024811d000a496405080ab02b3496408e814902b204e43e98c47031e2c7c59089ab136226a41ef840b07c22efc6118fb282934964303860b13f22b0c58f8149164217b44ba81a0814300046b1920305c60fac050407b800a04b42538043009249643e989ab136226a463e8c2918862efc5d5889b028e2d7456a8b290aaa2ce45b291b700761ad4505806d107e2fec48c88a50346033c0c8867300f5068e3e989ab18fa2d7450586b513622efc42280050732365c5b58a471aee31045d2821521b9051e92c87d31356310c00281470337311c62f83c5019e388c0d94147a4b21f4c4d58c7d113626a461189b1177e310c637867f000a17ec1108d971a6e26f40c680990c32064c05f8147035a066c93041939a6e2d545ab83df0105051e07292591b2e34dc3e989ab18fa226c4d48c2313622efc6218c6f000a0e646bb920f0db602fc03b8457107607ec481880f0186026c8a78d3d21be3ecc24e409b96662cc4041d1050a9d010e024811d00861f1c04d80830092010c00080fd0f8e358c90191d9078a311c4de85fb0ea6365c14285aa8137000402480430f8e064c3e989ab18fa30a462189b118a226cc6e8809b0722051a04dc11d16ba2b5412b809a8327012402181838f8e000407e80050722480c4e583c5036a017e6cb89bc8087012408e8005094e017c50e8b5d05122b5499f825716a626ac4d889b3030631f46148c4311ea31446e8809b025a180459c843f210e0aac2bd80430bbe0456294806e81372d4c0c18a1d06162ca404d9087012246dc0338a271066247453386d9042a29646ed405f8092068c0c9805f023a496408a8130832700040029203078a45940c985fb24b2311a0d1c04924b200041c88005025a1f4c4d58c7d1886051e0d78c5f1b0a35c4972409381262b12098c7d3135631f444d89a9184626c45df8c4315862c7c0a48b1d1642336c4ba85ed030607047d9412d800203f42e082a90b5218c4316846901024cdc117816f134901260a38049034a07540968131039a1c5c3e989a91756000405c81e70ae6071c331829482630004222812d809207540d2811d0262073438b812c826301240e781a4809300040a3811d009202e409881a3143a2d7458b8b290e2e04e20d1d03f000202e408e81968263079402440ab943a04e45944049815608a40a3811d207e0124041c05f022a07145944049800240fc0028d6324060f148b289bd01061f4c6238753136218040248bbf0f163f9208ac573022902ae0008147131e017c253825d023a068c0ac80ab19ee128449989cd027a005c1a285850cc646946dd82ff026227220a3c147034a07540ef81e5039a1c5c3e989b1177e0014001809483cb111400041df839e073438b81dd83aa074608e812c839f00040ed898f03ce07540f0829b0e162e4c97489ab135226cc2048c231756374403841b796ae2c345978d3d07be15c487e8cb68133026458f833b008d000e00080cb019e135400f800309d63b5a0a3c001000a051c05c867f04ba111481f87d3135631f40db80c501ca365c4de87d31356310c62f818d13622efc63e8d37262a03ec0ce8d77017e346490789e316222c3c0fd899c836f000406580cf0d1e06420dac001019e06d20a3c001028e0e5400281b7207e1f4c4d58c291342073c00087d31356310c62f92e50b5e0ac20e7d03f035d072e000822b208506be00280cf1c4606bc0d941c5a07e1f4c4d58c7d113626a461189b1177e310c58f8b05163a376459080312302490c66d91bf197207065c188f2836f000407e92031e8245940a9862d0b56190c236816e836b0ad469f91650eda20ba0a3c001131e1c9c253825d0a86068c0da84a1037204f41148147036e317a0dcd2e50e1609fa0dbc9c118de375c2324147800a033c0db83bd0802105400c8ee50ac613c43df8147003e1d4c3268cce836f000400283c522ca15a400280cf0eda13ac13b87bf028e17ec3c5864d1b7d06d6072811d0fa626ac63e8c291886226c0da8b3916ba0c2c2aa809b23d21d843668d7b007620ec05e9186836b1f4c4d58c7d113626c45df8c4318de06bc0d98c5f1a6e0ac4972861904fe0a3c05f8dc70a9d06ce00280cf077a100420a92e90032193403d41af80021f4c4d58c43000a0f148b28c4719121db40d4c5fb04ed068e4fc8b29163e2c740a18b1916421f4c32c815b135626a44d992e921ce308c6e8841f08161024272414396421c2c58f41159bb600bc09c40f9800226f46b78d768107000428e851b17dd008e7a48000800b001401180830dca095c93081250152000400281ad0dca0ddc0d481af0e12012c38989891c5215b42e18e2d157e02042c680f903d6068c0a186ab022a193494a8753230906be00286e5035206b408e84a50fa626c44d48ce1184627ac1c391a7158606bc09c8ac100021c842b685c31c5a01a471484670102193468641a9800a06b492c84a50fa626ac4d48c23035106b61c38acc8353310c614800513d60e1c69e91a7157e2b0c5658a2d1b0247a40334149870e2b0a092c00101fa480c6b182e3253d020e0008023000a0ddc12e808303c2)) (q (ReplayFast.packedGroup 6 0x4bbc6879233210e00ec7468e510d762fec60440e5803e2aa45948b1f01ca2c8205fc4dd196100e68bd87e5031a161c00f80bf04321b7408b883b036e172c47d800f094e118200dc01b1a6e00e40028043032204ec10f87d301f226c408f8b5c827734dc3e980f913522d545ae8b5718464b9c72141198086072c0fa80fb023203fc1058e7b010211b42748a5b089619ec0a684a28037070c00280cb0072010c00d8637137a0f1407d80ff041638dc040846d09d23c6a00dc01b137a08441e2813480371f4c4d58c7d1886392400d8bdf169500d669b801f16ba2d5c1b681410069045e8bd87d50bf626ac71985a281cb0e240ad40398436365c00f8005019603941bb91d3028204fc3af86b5071227945558663022e00e410f8aaf05061f4a072c21b1b2e1cac3ea89a901ca03d6598816d16c9039610d87d513622efc4d48bab135631f444d88f51886365c00280cb0e56161c12e801f073203d459c8b5d157615ec3b0875f0d6a01745fa8d05117a265409d879d1bbe019c41d80e5145a23ec230849105f903d6021825d02b62cbc2bd866301ea05fc5868b49043f18dc042421b9b2e070e002801f0006032c0a980cf02ca02041de80ff0c62070a0fdcddf0409068e0fd81b682d718b4318817701320202008c1a300220fd2072c0e502d5086607286a480034064000421393320002105c86300010326064800083ff32f400041fd9e7e00020fbcf47000107d62568000837b06f400041f181ca35fa020c041000107be4c78000817302e400041eb81ca203a0f4cfff0001077e9018000812f025c00041dd9ac600020e8cf210001073e4d1800081d7039407541c5937e00020e0cf7b000106de07289e2835b1e2400041a3934a00020cdc2a90001065e2d780008197032c00041918a3200020c7cbef0001062613d8000830f37cc0004183a82e00020bbd337000105968b2800082b3039443b414581ca21e209cc0e5066104de664800081ff03fc00040fd81fa000209ac3590001046e0728222820f0d7c00040fb86b60002077c3e9000103461f5800081530d54000409984760002044c233000101f611c800080f708ac0004043871e000200fc07d003e075402180fb015201ec0cc407d800201f400f81d5000a010c07d811103c20b9c4d88bbf0092025404485ea80fb001402180fb003e044402481cd0e3a077200fc001008603ec08e807b003e2874068807d013204e40bb8b288133007c5b2807d008603ec03d801f01a2095c3ea89a9175626c45df8b1715aa000402f8b290cfe00142f5808916722dac1208bf7188217d4113407d8002007c5b2807b162e2d4c002804301f6034412b87d513522eac2f5877d00fa0a64083407d80020e4412b8b290616311c1e2835b01a64a0a00fc07b008603ec025801f00f6010c0008005023a17ac3be819724060f1409a85fb188d007e03d804301f6007c000805f0fa626ac6148137136a20b44d48bab1846310c33f811d000a17ac044807d10064e4482391b7070e204404c80dd9662024c2b891a481331e6406e887c80fb1f4c4d58c29026e26c45df8c431352102c0498165070e01f2049cc2316622c845af857118c2110203ec40b08121f4c4d58c29026e26d441689b1177e310c4d48053236e026402dcb0710fa2ccc78285f51775014e5828b19104a4c8c660401f800201ec002804301f6016c1c885eb00fa13f43be8107012617141c3909901a6014c0678e23105e007c1d981b280a71f4c4d58c29026e26a461189b1177e31bc0608189105618446eb8d0f16661d743e5809a803f00040da80cf09d603bc1de801f06aa014a083c0010bd6480c316813480cb1da403240fb80020e5403140c580021da46fe8fff210102c656187131641027e26a82208133453c04f80dc80f7010c024800480a33b0c5644049800238b42f540438092010c08881a504a602a40ea9045135626a463e8c2900f601440ee81e7039a0b645d58c23034a047404c923d05c2071c8a782d30cc61ef42048fc517d102660f382c5038e3a349ed80b080a3010c03d81a5009202a408881d504a6014404c40b18cfe093400285fb044209146a5821d0235014625381e7208a26a45d58c23136231444d58c2918fa0474002839903c20b140e391a70d6a31848d28843105246f4490883100a2031405887bd01862fa2062c0e5038e079c126831f1ace02f422b8a2110f207ec13840b1a08a26a461181e1234e28b4491889f0cfe26d441689b1177e26ac4228005073217ec30f8221031a061c1228297085e332c5ee8ea48133010c03d81e703b6069402480a9022241144d98dd113522eac61189ab0162075203dc0010086069402480a9022241144d48bab03aa03f403d805b013216fc02f80010722051408387bd038d0266021807b0092075412981d080f700140508001000a04b407e8043034a01240548111208a26a461181d503b6194c1c881331b56272a02fc0010c4a505a021c07b0086012404c805f018a2d7458b8b290ae6181c74640c582b2017e00087c7000a03f42df8d632406476417183c522ca18dc2d687390a421d3c02f409980020e44024807b0f8e010c00281830fa626ac63e8c29013223345948555018a16442fd822081331f4c4d58c29026e26a45d58c23188631f433f800501f617ec1108d970fca02640db8001078a) (ReplayFast.packedGroup 6 0x1da40ff872b0faa26cc63b89a91756308c4d88bbf19c231444d588f518861b2400f80051a5e4e04030819f01ea01ac33f8033208248f48d3883d10aa01dc0418ac5160e01340d380eb010e200c20e89bd0fce00f407440878faa021c4d48c23234e26d441689b118a226ac62186fd0ffe2e9c40884250342182c3f340879352308c4d88c511002201437e8421174d020e0028399184a49143de857b0cc61e2c0848f7d14f901de00f8aab1a9a2a9a035c7691a5e007c11482070f16161455d8b531672363458b4061819e00e40a98229040e070420a8ee4807705ac2d540358ae60332001c00303aa00d40f3801f041a35144d48c23007609140ab81a5135631f46a582b713622efc4228389049a00141cc81e103da0a5c43491051c8619e443581bb113e018410e8ccb14ca41ac53080e11d4a2f242e78d0e80c3000c01a801f041a35144d48c2300760adc4d88bbf03aa0784882824502ae390c33c81bb011e22640f6886b122221a414b89ab108a0e24157806b0a1900ee00181e1000600d40f3801f041a35144d58c29034a00ec0028039024615cc0ea89a9184648f43958bab13622efc47a83890d6a46fc8828a2919ce24640e38005073249141a687bc8073027c07780388077000c0f0800303aa00d40f3801f041a35144d98dd11352308c0ed8bab13622efc4d581a5237e01c201cc0cf0ab2027a01ac0350072007c001820d0712075414b8f050cc6071a01cc00303c200d415b8245034a007c10680050732075414b83890faa3c144b889ab136226a463e8845177e308c8df81ed220a19e40dd83f2806b005c00181d50e56069400f820d000a0e640f086b507121f544d589b1135226cc63e88f5177e308c5d58dd1237e441491e90b5145a20f448d8911006a04440e3857b0cc649143de8ce7018604e463a8a7d042a14041594035803e08341c481e1002e075400280cb006a18dc0e380870cc636ac0a6403583aa007c0ed8653066e129c19f402f85b605d42f9402d974a1cea00bc00503860072001c0171b2e000c00f802f005a1b940488e40805b00bc00b8d371b2e000c00f80050732161c37280350fb239047428d77135626c44d4860b0c1a0f141ef8211005a31f44228bbf1846289c41d81070db623ec069803915aa2d9455d8b6b042a310453c817d00ee00340618ca508c100e601d80e316bd00be00b8d371b2e000c00f802f0dca1f6472089bd07be26ac4d889a91366063463e8bbf175631dc44d803916522b545b28abb061a2dac2aa8b390c3231042c78bfb102a276c5164039800600bc01c8147094e02aa01cc003003e1b943ec89ab18fa005c6cb8e4105624b9401c8d4b018100e6001801f0dca1f644d58c7d113626a461189b1177e31bc6cb89bd07be390469b82b10262020c13f402f800a005c69b8d970006007c1cc85870dca1f6472089bd135626a42fd818d18fa310c611889b07be009436d86dd0d3e011c226883b107e19fc0c788fb0072129c10a8461001a056421b40259a6e365c5aa8b5d16ae0db400dc0611c85005e3958003003e0094017801701161f4c00d89ab135227e45548b1f16422b0c58c90e70122316a045c01f00062ca456a8b5d143a2d9455d817b1672181c97f87eb208a1ad422f845701c2035c4d589b11352225463e8c51177e2eac36e89e11d6a2fd40338a2c805f0014067802f0442022c26a402f8006007c3729025135631f444d89b31ba226a45d589b1177e31446218c29004a00bc5948ad516ba2d9455d8b5316720c2c97787eb236e1ad48508a7724ea495422b80bd13cd02460a48996811703bc2ac402f835e00960028003003a1cac00f86e5204a26a407a80250cfe26ac63e889b1756308c4d88bbf19c2314402b809b1c8202443a982d1078a0f84045802f0c6e0ab4442408b9886007c019808b0076143c2858a1a81370014001801d0e56007c3729025135203d4012867f135631f444d8bab184626c45df8ce118a2310c02b85fb0c16022c2de856d03fa00bc15a876d1c6e059490a81ab0f5e1aca045c033234e06840188b2f1a9a2c3201ec2cb059e36f2019c01f15aa2aec59c8033162d00ee91e8fb2805f16f42b681fd239e3b943d484a8804b000c00f86e5204a26ac63e889b136637444d48c2313622efc47a8005004a390404884e1078a138c5ae8b530d6a39c2012cc7d0c0218345968b4915922d4c69e8a0b1f6500760a980cf02ca0f041de91d906ce04d200dc5730c0e00141cc87d3188e376c4d583e107be00bc6148c4311ea44543f1850f00da208448c887321ca10d40124003800634dc6cb801b04ba007c3e989bd135626c44d48c6f18fa310c4228bbf1846226c62f80e5031a181c30c83df00da246400e819300761b6c22b8d7708461d040fc81b6803b155400e8b5c8077000c6cb801b137a09743e989ab18fa226c07283df1886317c30c89a9184626c45df8c6f1a6e064c04d815b1a7a024a00ecd770346339a001c01b0fa626ac63e889b0e5609740728003003e1f4c4d58c7d113626c45df88f5188630a44d480050732005c3039115222e03d400e91b707be16443f180d70a1e00f46b2806d1042003c8cb86cd123221cc0458537017d000e12e801b003e1f4c4d58c7d113603944d98dd113522eac4d88bbf188630a40028003035e15545ae8b6515762ce48e9830b16a6))) (q (q (ReplayFast.packedGroup 6 0x12a003c00d0006002c0038143003e005c3eb89ab135226cc6218c23175631dc9c080250066365c74284a10ae2453c8d280350e162d5c1ef8cb6806b002c00687d71352308c00b8003000e050c01289ab188600cc00f84a10ae22eac8d289b318ee4e040494033803e1f5c4d98c77270226ac6218c290006001439580390c0e33dc685911722ee00d428786d305a23592012c01f001a002c3eb89b318ee4e044d58c431852000c00381430372317c68f87e30e560b4425092251ace47a43698d64802f04f4001400b8006069438581e0800f000c81f800524b2010c0c880071b2e003410f8e85078a03ec07f80810ad213f43eb89ab1886317c0c685fb030e01ec04b89a91846128415c809d02e6002c0ae80250c9a19ec69e823d0e16149c0188a7a801b000c00f8112800f000c00b9259207e12842bd800501961c2402181cb043e08a42fb8007030e03ec07f80971c6e020423481d309d215a429287c90b3a09f4254400780061c2400f800502ca0344239876d0ad207cc3df8ee5082a001c04b804502d1001e0028165078a13a422585250e9e12142fd83b70f761f9a001c00703c20754001803303ce007c1068d451352308c8d389b1177e26ac0028399007a091414b86bd10d2283c33c91050816023c51488291132241401f85731c1226741008145055e003406b80c3194a126a01fc00703aa000c01981e7003e08346a289a91846078401e82450cf2102c8d389b1177e1af4882808f1132390c507886b12221214434829713562114614824d0a1a071c16280950266097466587210ada039c39b80d71e4900f60f081d5003e08346a289a91846469c4d98dd1175626ac1c4800503fe071c01e80391c1206643c587210ada031201ec1e703aa01c40ed40338066007c003820d071207840ea8003007a091401f8105039a30140e3403f800e07540b081da807b00cc0038005000601dc08881e103aa007c106824d0ed234bc0e382091aae198c53a89a880670014001800703aa007c10680611aae26c44d48bbf184602540828132800f001c0018377003e018c3724027804e00cc591402781c601fc74d80268067181c88b9177037e342a005c62d09ce17c2003c033000e007c3ea89ab185233542c389b5105a26cc63b89a9175626c45df8c43000600f45b28abb16d62ce42aa91b717d601340058eb5007d0136620877f15aa0f14109403f800a007c55d800303ae042c07b89db085240ac86f8bf701a60f1432d8485162e06b40de810716a61c842b682b90e6e11ac0b7403d8faa26ac6148cd50b0e26a45d58c23188600f406e87d51352308c0ab89ab188646dc4d88bbf0d7a19e4882840b001500f63ea89ab188646dc00f8c2919aa26d441689a91756308c4d88c5100061b2455a8b5f1666469c4f58571244a46940af884307be3eb447b89bd0ea604dc567803d007e049c090807521be125c2314033809a000c0ff872b000e1f544d58c2919aa161c4d48bab13622efc6708c51188600145b291b700a619fc01c80330c0e1c848d58d0a80a7007c55d87d5136a20b44d58c2900061b245a9830b25de078c8bd850f1f5a3592026c72b000e1f544d58c2919aa26a46118c43236e0134303911722ee03d4820923d1a160b448d388430a1e289a026c0030ed200146fe81b3078a05940d48c468017210c5168e9b22f63a1430c8da8800f1f544d48c2313622efc4d588450006007c002800700162c8459489f916323a7c9918b2300a6469c4348a0f13d6030469e8e0914261c840208247090a15b451480571586131c48c8a2108d634ec05b82910112083a005c005000601dc00387d5136631dc4d48bab184626c45df801f00fa016c032867f020a020c9c0819f247a002c5668b5f16622c3c0ab8561009a022a005c9a9184626c45df91a70dce021c3c6800a80cb007c2c2806500d63bf203ec005000601dc00387d513622efc6708c51003e28745b28abb15aa2dac59c8beb00fa2d4c0828b1709222e340d3407d8faa26c45df8beb188226d441680050732078c2b58fad00fa01342488185171a081203ec07d0cb610440fd407d936637446378da703b1016e002800300ee001c3ea89a9184626c45df801f00fa19fc082808300b62b345af8b31161e055c69e804d01161e4c3358f048117007c3ea89b318ee4e044d88c511356310c047883d1086226442a82510116377c0758e9b084a3a12045c41b08421f9c097818b01d5016e00287d51352308c4d88bbf135621141cc91a70dce021c72186bd10d2283c33c878d0c9a4414124840b10d6043c02d889f12221d7424b829f1a75021e4d48c23136233845888b33009a1244080817081072acc55a8aab26262a9a03ec7d5136a20b44d48c2318de020c03e8b5f16964bcc05181570ad6336c0f18da71f5a29ea03ec7d51352308c041801f136631dc9c08005136a20b46e889b1177e26ac4228c4318de0e648d3807d165a140c5a68efd1a7a27ac32686bd10d2284c087808f14521d7445289190879020e00f8ab3156a2aac5178aae80fb469c54981e319b6036a03bc07d0e4604dc7748ca701fe05da005c9a9184626c45df91a71a4e002a035c6011c3501965598ab523ca2aba003c7d513522eac61189ab11ea000c035876903fe007c0028b2116522aa458c91a713d6020c01c8229163a001c032406b8006) (ReplayFast.packedGroup 6 0xc5b08b6f16b20044005801d16ce02cc7e08023166a2c942b886b5005e2adc8a48cab0042007c5164021800600145928571195602cc5b38b590d6a2444010803318be27044e18929130600b46b34033800a001c30c861b10290086002800301662d9c5ac86b500620f7c4e189bb0672260c61182c30e76390c1cd8020803f0014175840902ea007a017c00316c2002c008801d01662cd45ac8b2516de3f0482d8b1316ce0794011c003166a2c942b886b500e500760018039068500460028003000e002c59a839916c22d6435a8b6f0b0e004455b802f15a2007438785ed12ea0e145b380b31f82008c5a780350c9a390c01989cf219225a40238008806b001400186251f8202cc5b38b610d6a043c2f98973231e231c9028b128067390c05689cf114a36745f5808e805f000c59a800b16c22d645b7802f007218945b38fc100060014021808516261c3440c819712e500be002800316de002c59a8011156e2d645a7922b03c623cc0218191006600240a980d9005d00ce0018005000e2cd45b086b50bf618540178b6701663f046388a2f191e273462188450062045439d402f82a6059408c401180062d6402f80fd025a2d3c0088b13019e31c2015d0410f2e273c4e68d9d11ea0ba437f4027800e001420586070ae60dc451689c11376019c49488eb01c2165c2ef8f5f0965008e0018005000e2d845ac86b516de2d9c0598fc10046102c864865f1e0e063405686150149008e001800516de3f040598b6716c22d6435a802318be00244e089c30cba25a44c18a2d14861cec4888ba48047001400386170c2a20fc40a88a5145a1974056401f8cf2005608789cc8017000c002800716c22d6435a8b6f15fe101c00a8ad10e1e17b44ba8027156e2cd4005866305a6461485289cf13aa1d7c3068d9d0cfa20546e38a2c8017000c00a802700ae2b440058aff002e2d645b78b6100462c94312801f0c9215b42de8927039e38dc82e87b901e1009e0018005002a2b440058aff16b22dbc59a8125164a4994011c005000e000c59a857116c21c3c35a8b6f033a25d457f80170e56008c18490a518a61e5c33689c1138626ec514848324c624641978a69170a137c22b84428047000c002800716c21c3c35a8b6f033a2cd44ba85ed0c36205401780198cda19ac5164015800600145b08b590046009c0158b2500162bfc00b8b35005e193401a907f00b2172400a85fb1c05005602186490be217cc279918f002a12f4019828d003100d6001856d0e4e00d42fd84d506121dbc1918d7c806b1c9c2b680430c9217c42f984f302060054019801921de38dc0ca80fa8067010c0e480ed18f500be0028003000e2cd45b086b516de294c8c290a5139e1d843af861b187e120c5138f6b065e0cb4134402b800a000c5928b6f15fe0f3435a8d530c0e15cc88b832f065a0c2485289c10f2e1e64334892922362e12013c00300462c940058b6f15fe2d8459a8003000a15c408e825d16b21ad40f28b130e1a12440ce8cab004a19b4015832d1f62009c07989728057000c5ac86b5117602bc83b40278006001c5ac870d0d6a07c44eb8fb0804b35cc5294023800e0014001800b15fe005c3958b6f080e0f345b08b590d6a008c59a86631fda0b4c8c290a5065a273c4e687610bf6010c61f88cf010a0e9c05a402380062bfc00b800b16de2d84312801f0086021200fc003166a161c33f8b591626007c32680790f1625044ae401f800a001c20383cd14a646145fc90a48017000c003800515fe005c5b78407079a2d845ac86b5169e0d0c0058ad10e1e17b44ba801f156e3e2c9a481e3070a239c47290db12d2310c34f8b82803f00140018aff16de005c07e922b230a42943a985fb033616ac39c896f03b9005e001800516de02cc7e091ec8017000c003800504ba2bfc5b78b4f0452101c1e68b590d6a002c55b81e3166a48ac64a9185214a23cc4e989d50ea614443b088151ba220b4456891d0d1a10ac2a98315063a1f2404682f30e1241cc2ad400b800600140038aff16de2d3c62a8407079a2d6435a81ef16261c343b38b352456325424888a7230a23cc4e689610f9e1d8406f88b68013000c0028b6f16ce3f046db400780062852002c2170007001c0018005001207843898711022201040e640098012001c3648003003e0094372804b0162002c2b986070046005c3eb8d0f1a3e26ac4d4802b07c230a46218c23004d005e00b80028047000c384800503d21da471692951bfa1bbc1928165010202240948163003210541de400b80060094004804b003e1b94003802f0046001400180b10096001c3eb89ab1852310c3f387e3078a1d4c94a800b00061c2400f800501a6040c2cc82b9089a1bc2011c00500061c240f48769019e06d401c8e2d252a37f411481c101020c9420680231d120c42017c005000602c402580070bf618440288039005e00cc08381bd0572059c0b78ca7252900ce2b6801f00ae000c384800502ca03bc019877d1702022494a8e870d3218aa017c01f000a040c01780a90065009601280068067000c384800501de034401b402580061c240e84017a4f62d92005c1bd020e05bc04c86e88013002c00380030e12007c00280770dca012c23b810500a21f5c4d98c772702003401d8601087e362c004400d81fe329c0e2400b800e000c38481d11e2e)) (q (ReplayFast.packedGroup 5 0x27346ce8c43119e005c00cc003000a001c1e686c90e561da40ff8d2f15a22c4c44587cd18a636047f383ab030203a2008c0050006001c5b78aff080e0f3459a800916c21e2c7e0876903fe1d2c3a48d2f15a20a442758b1301aa1c54248844d001e017c3128ab71fe6242448388cf14ea05441d6400f8452081a005c003000a2c943088d5d1e0e270c200898323dd00260018005000e2dbc5b08b590d6a002c1cc8b35002215ec3318019164a181c004872b003e2b4438785ed12ea0674015800f139e273461f8c4311ea45dc8db90370bbe019c0368a2d123206c426e84970b75003e00280070006181c59a86630af62d8469e82d315ea20a41b88911138226ec24188eb206e177c06384dd001e051200fc005000e000c00c8b59166a2dbc0088663164a181c004834316c22ebc589800b07321ad400f86451c12013c1ef83e1139e27343af8821187e120c47a8873206e031c0aa81e5014d007e001800516b22cd45b780110cc60064592860700121cac2bd800b07322d8435a87970f32007c55b91490aea3a5c41e8a291cbe21cc48c86f7025606744e684dd05a63b743b08026803f00140018b3516de00443318b6116b200645928607175e2c4c00481e5068500660018005000e2cd45b780110cc615ec005839916c22d6435a858700322d9c0598fc10012390c776860d0c16273c4e689691b3a310c42288c70062017439e873b00da2244452820309b223f405684610e1e046c3704019800e000c59a8b6f0cc615ec1cc8b590d6a1cac00f8ad10e1e25d400c80211c12273c4e689d31b3a23b447a888b1996284c37f8dc7162607ac16480a1029e04342058ab703ae212a010c00316b2007c00c8b3516de198c2bd8023004217ec31b80ef055a0f041dd814b080217848a982d28047060c31b80ef03bd00660018b5916de2b444ba8b35169e001433188f30031007e0018b3516de032c00f80b90c6e008470489cf1b3a206458981cb029900860018005005a00c459a857b0f2e1e6401087e30fce0f840114021800a001c306860b102a0082016c003166a198c4e089bb187e308c6d5814d068d00860018ab7166a15ec0104023800600140038ab7166a019c010d1491459007e0018005000e2cd4331857b169e13fc3008cab11e600642048799146a277c45389d307be01bc6f84019800a15ec65586010cc613fc00c92a3126625644e6857914ee40b44ff4019800a001c3b08cff144e36244ab40118006001459a800b07322d845ac86b516de0044592801d16ce02cc7e0801f15a21c3c2f68975033a0064004866d0cd600845164019800a001c30d8033107e229400c80ac803f) (q (ReplayFast.packedGroup 4 0x2dbc33187691a5e2c4c5a7800f0af21e2c6f7400b800600140008b6f15fe002c59286070a564292005c00315fe00245b78b610016101c4ae89cf139a367462188cf002e006459a400b80062bfc000800916de2d847e087691a5e2c4c2038b4516690006001800500122dbc5b08b35002200345928571003a2d9c0598fc10d7a002c33f800116261244655801315a21c5444591731c7625cc4bc866d081230a4621890d153e46bc8db87e507be00a2009c72303a10006001800500120044006801d16ce02cc5b78fc116c21af400580410092000400984010826200c0ba8014802705941de81670206062404040018ada1c843be862708ea4a54000873714ae18aa005c00316de2d3c00983c500150036001800500222cd40048b6f16c201dc568801f00422d9c05986bd001a2c4c4458973177e274400d400d8e4211dc006803a804300240308010803f000c004801116de1e2c7e0833d001d0046003800500062cd400486c916de2d8457f83cd080e0044592801700261cac0ff8ad1003e1e2c4ae89df23da273c4e686190c36367462188cf1aca3f9c03487cd0a3d007e002800315fe004400b80090ed20f340098b25166a2dbc5b087490f6e13ac0348b1326f200940fb80010c9a02ea008c00316de2bfc2038b3500122d84008895d139e) (ReplayFast.packedGroup 3 0x1800516c22dbc0048001001600345928011166a198c0078003000a001c33f857303fe2b440098b130e2a0e7c24891fd195624cc49b840b08122cfc67b4013800a001c0ff872b0cc6181c2b986c90e4215b471681e9018a02043c581790c8a382402783df139a359447a85050bbd00460018005001a2c940008b6f169e0d0c329800f81663f04027400d800a000c005800100122dbc5b0807715a200345b380b31f821af46dc8b4f020a130c589400d8006002c004807715a200045b78b610ed234bc5898715166a198c248800d001e1e2c02a400f80062cd478486370192100459e400d8006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h61 h64 h91 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z806 1),Z3921,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,Z2332⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3470,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z3997,Z992,Z992⟩,Z1744,Z2437⟩,⟨⟨Z468,Z3644,Z468,Z468⟩,⟨(R u71 Z1139 71),Z4088,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1912 6),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3805,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R u57 Z2081 57),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3939,Z863,Z863⟩,(R u32 Z1595 32),Z2354⟩,⟨⟨(R u71 Z313 71),Z3521,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4015,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1796 u107 107) u115 115),Z2471⟩,⟨⟨Z532,Z3701,Z532,Z532⟩,⟨(R u120 Z1196 120),(R Z4117 u115 115),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1950 70),(R u120 Z2685 120)⟩,⟨⟨(R u70 Z677 70),Z3839,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1434,Z2161,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,(R Z3959 u107 107),Z895,Z895⟩,(R u1 Z1659 1),Z2372⟩,⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z4036,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1841,(R u57 Z2503 57)⟩,⟨⟨Z575,Z3739,Z575,Z575⟩,⟨Z1280,Z4135,Z1280,Z1280⟩,(R u71 Z1993 71),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3876,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),Z2264,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3427,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z953,(R Z3977 u127 127),Z953,Z953⟩,Z1715,Z2393⟩,⟨⟨Z434,Z3613,Z434,Z434⟩,⟨(R u70 Z1099 70),Z4055,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1879,(R Z2566 u58 58)⟩,⟨⟨Z610,Z3771,Z610,Z610⟩,⟨(R Z1321 u122 122),(R (R Z4155 u115 115) u124 124),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2042,Z2771⟩,⟨⟨(R u32 Z755 32),Z3901,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1497 32),(R Z2299 u61 61),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3237 u59 59) u61 61),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z821 65),Z3925,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1543 32),Z2336⟩,⟨⟨(R u7 Z295 7),Z3479,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4001,Z1000,Z1000⟩,Z1748,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z478,Z3653,Z478,Z478⟩,⟨(R u71 Z1150 71),Z4104,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),Z2647⟩,⟨⟨(R u6 Z650 6),Z3813,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1394 32),Z2122,Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3335,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3943,Z872,Z872⟩,(R (R u32 Z1610 32) u64 64),Z2358⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3534,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4021,Z1035,Z1035⟩,Z1800,Z2482⟩,⟨⟨(R Z550 u44 44),Z3710,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1225 57),(R Z4122 u127 127),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1962 7),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u7 Z688 7),Z3858,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),(R (R Z2167 u105 105) u122 122),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3386,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3963,Z902,Z902⟩,(R u65 Z1679 65),Z2380⟩,⟨⟨(R u1 Z386 1),Z3570,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4040,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1849,Z2541⟩,⟨⟨Z579,Z3745,Z579,Z579⟩,⟨(R Z1292 u58 58),Z4140,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2000 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3880,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1483 32),(R (R Z2273 u107 107) u124 124),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3437,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z960,Z3981,Z960,Z960⟩,Z1721,Z2398⟩,⟨⟨Z443,Z3619,Z443,Z443⟩,⟨Z1105,(R Z4060 u124 124),Z1105,Z1105⟩,Z1884,Z2583⟩,⟨⟨Z618,Z3778,Z618,Z618⟩,⟨(R u123 (R u91 Z1357 91) 123),Z4160,(R u123 (R u91 Z1357 91) 123),(R u123 (R u91 Z1357 91) 123)⟩,(R u120 Z2049 120),(R u120 Z2780 120)⟩,⟨⟨Z772,Z3905,Z772,Z772⟩,Z1512,Z2304,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3929,Z845,Z845⟩,(R Z1560 u27 27),Z2341⟩,⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z4005,Z1004,Z1004⟩,Z1754,Z2462⟩,⟨⟨(R Z500 u27 27),Z3663,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1156 71),Z4108,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),Z2655⟩,⟨⟨(R u70 Z661 70),Z3820,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1404 91),(R (R Z2138 u44 44) u58 58),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3351,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3947,Z878,Z878⟩,Z1640,Z2362⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3548,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4025,Z1043,Z1043⟩,(R Z1820 u44 44),Z2486⟩,⟨⟨Z557,Z3716,Z557,Z557⟩,⟨(R Z1237 u27 27),(R (R Z4126 u107 107) u115 115),(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1971 7),Z2706⟩,⟨⟨(R u7 Z697 7),Z3862,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),Z2188,(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z163,Z3413,Z163,Z163⟩,⟨(R Z924 u27 27),(R Z3967 u115 115),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1696,Z2384⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3593,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),(R Z4045 u124 124),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1857,Z2551⟩,⟨⟨Z596,Z3754,Z596,Z596⟩,⟨Z1306,Z4145,Z1306,Z1306⟩,Z2005,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3884,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2280,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3445,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z975,Z3987,Z975,Z975⟩,Z1727,Z2406⟩,⟨⟨Z451,Z3625,Z451,Z451⟩,⟨(R u7 Z1118 7),Z4079,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1892,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3784,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u123 (R u91 Z1367 91) 123),(R Z4167 u127 127),(R u123 (R u91 Z1367 91) 123),(R u123 (R u91 Z1367 91) 123)⟩,(R u57 Z2067 57),Z2784⟩,⟨⟨(R Z790 u96 96),Z3911,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1517,(R (R Z2323 u105 105) u125 125),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3935,Z854,Z854⟩,(R u32 Z1588 32),Z2346⟩,⟨⟨(R u71 Z309 71),Z3505,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1017,Z4011,Z1017,Z1017⟩,Z1763,Z2467⟩,⟨⟨(R u91 Z512 91),Z3670,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u32 Z1168 32),(R Z4113 u107 107),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1941 70),Z2662⟩,⟨⟨(R u70 Z670 70),Z3830,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R (R Z2143 u44 44) u58 58),Z2824⟩⟩,⟨⟨⟨Z88,Z3373,Z88,Z88⟩,⟨Z886,Z3955,Z886,Z886⟩,(R u1 Z1650 1),Z2367⟩,⟨⟨(R u1 Z370 1),Z3557,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4030,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1828,(R u57 Z2496 57)⟩,⟨⟨Z564,Z3722,Z564,Z564⟩,⟨Z1272,(R (R Z4131 u107 107) u127 127),Z1272,Z1272⟩,(R u7 Z1977 7),Z2713⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R (R Z2195 u44 44) u59 59),(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z189,Z3420,Z189,Z189⟩,⟨(R u91 Z935 91),(R Z3973 u124 124),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1704,Z2388⟩,⟨⟨Z427,Z3602,Z427,Z427⟩,⟨(R u70 Z1091 70),Z4051,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1869,Z2560⟩,⟨⟨(R Z605 u5 5),Z3759,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4150 u124 124),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2022,Z2760⟩,⟨⟨Z746,Z3896,Z746,Z746⟩,(R u32 Z1492 32),Z2287,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3458,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z3993,Z981,Z981⟩,Z1736,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z459,Z3633,Z459,Z459⟩,⟨(R u7 Z1126 7),Z4083,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1903 u69 69),Z2606⟩,⟨⟨Z633,Z3791,Z633,Z633⟩,(R u32 Z1386 32),Z2075,Z2788⟩,⟨⟨(R u1 Z798 1),Z3917,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1529 u96 96),(R (R Z2328 u105 105) u125 125),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z809 1),Z3922,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1536 32),Z2333⟩,⟨⟨(R u7 Z285 7),Z3472,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z3998,Z995,Z995⟩,Z1745,Z2439⟩,⟨⟨Z469,Z3645,Z469,Z469⟩,⟨(R u71 Z1142 71),(R Z4089 u127 127),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1914 6),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3806,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u57 Z2083 57),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3940,Z866,Z866⟩,(R u32 Z1599 32),Z2355⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3522,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z4016,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1797 u107 107) u115 115),Z2473⟩,⟨⟨Z533,Z3703,Z533,Z533⟩,⟨(R u120 Z1202 120),Z4118,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1951 70),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z679 70),Z3840,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1436,(R (R Z2164 u105 105) u122 122),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3382,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,(R Z3960 u107 107),Z896,Z896⟩,Z1661,Z2374⟩,⟨⟨(R u1 Z382 1),Z3566,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),Z4037,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1846,(R u57 Z2505 57)⟩,⟨⟨Z576,Z3741,Z576,Z576⟩,⟨Z1283,(R Z4137 u124 124),Z1283,Z1283⟩,(R u71 Z1994 71),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3877,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),Z2267,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3432,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z954,(R Z3978 u127 127),Z954,Z954⟩,Z1716,Z2394⟩,⟨⟨Z437,Z3614,Z437,Z437⟩,⟨(R u70 Z1100 70),Z4056,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1880,(R Z2567 u58 58)⟩,⟨⟨Z612,Z3773,Z612,Z612⟩,⟨(R u91 Z1353 91),(R Z4156 u115 115),(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u120 Z2043 120),(R Z2776 u56 56)⟩,⟨⟨(R u32 Z758 32),Z3902,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1499,(R Z2300 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3304 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3926,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1544 32),Z2337⟩,⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4002,Z1001,Z1001⟩,Z1749,(R Z2459 u64 64)⟩,⟨⟨Z481,Z3656,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4105,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),Z2649⟩,⟨⟨(R u6 Z651 6),Z3816,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,Z2124,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3337,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3944,Z873,Z873⟩,(R (R u32 Z1611 32) u64 64),Z2359⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3545,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,(R Z4022 u107 107),Z1037,Z1037⟩,Z1802,Z2483⟩,⟨⟨(R Z551 u44 44),Z3712,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1226 57),(R Z4123 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1965 7),Z2700⟩,⟨⟨(R u7 Z691 7),Z3859,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R (R Z2168 u105 105) u122 122),(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z141,Z3388,Z141,Z141⟩,⟨Z905,Z3964,Z905,Z905⟩,(R (R Z1687 u105 105) u113 113),Z2381⟩,⟨⟨(R u65 Z396 65),Z3581,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4041,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1850,Z2545⟩,⟨⟨Z580,Z3746,Z580,Z580⟩,⟨(R Z1293 u58 58),(R Z4141 u115 115),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2002 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3881,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1484 32),(R (R Z2274 u107 107) u124 124),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3439,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z3982,Z963,Z963⟩,Z1722,Z2399⟩,⟨⟨Z446,Z3620,Z446,Z446⟩,⟨Z1110,Z4061,Z1110,Z1110⟩,Z1886,Z2586⟩,⟨⟨Z619,Z3780,Z619,Z619⟩,⟨(R u123 (R u91 Z1358 91) 123),(R Z4161 u127 127),(R u123 (R u91 Z1358 91) 123),(R u123 (R u91 Z1358 91) 123)⟩,(R u120 Z2051 120),(R u120 Z2781 120)⟩,⟨⟨Z778,Z3906,Z778,Z778⟩,Z1513,Z2306,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3930,Z847,Z847⟩,(R u91 Z1571 91),Z2342⟩,⟨⟨(R u71 Z302 71),Z3498,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1005,Z4006,Z1005,Z1005⟩,Z1757,Z2463⟩,⟨⟨Z501,Z3665,Z501,Z501⟩,⟨Z1158,(R Z4110 u124 124),Z1158,Z1158⟩,(R u70 Z1935 70),Z2656⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1409 91),(R (R Z2140 u44 44) u58 58),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3352,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3948,Z880,Z880⟩,(R u1 Z1644 1),Z2363⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,(R Z4026 u115 115),Z1045,Z1045⟩,(R Z1823 u44 44),Z2487⟩,⟨⟨Z558,Z3718,Z558,Z558⟩,⟨Z1269,(R Z4127 u107 107),Z1269,Z1269⟩,(R u7 Z1973 7),Z2707⟩,⟨⟨(R u7 Z700 7),Z3863,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,(R (R Z2191 u44 44) u59 59),(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z164,Z3415,Z164,Z164⟩,⟨Z925,(R Z3968 u115 115),Z925,Z925⟩,Z1698,Z2385⟩,⟨⟨Z421,Z3595,Z421,Z421⟩,⟨Z1079,Z4046,Z1079,Z1079⟩,Z1860,Z2553⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,⟨Z1307,(R Z4146 u127 127),Z1307,Z1307⟩,Z2011,Z2753⟩,⟨⟨Z735,Z3885,Z735,Z735⟩,Z1488,Z2281,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3446,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z976,Z3988,Z976,Z976⟩,Z1730,Z2410⟩,⟨⟨Z453,Z3627,Z453,Z453⟩,⟨(R u7 Z1120 7),(R Z4080 u107 107),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1895,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3786,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u123 (R u91 Z1368 91) 123),(R u57 Z2070 57),Z2785⟩,⟨⟨(R Z791 u96 96),Z3912,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1525,(R (R Z2325 u105 105) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3936,Z856,Z856⟩,(R u32 Z1589 32),Z2348⟩,⟨⟨(R u71 Z310 71),Z3512,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4012,Z1019,Z1019⟩,Z1768,Z2468⟩,⟨⟨(R Z522 u107 107),Z3689,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u32 Z1174 32),Z4114,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1944 70),Z2663⟩,⟨⟨(R u70 Z673 70),Z3833,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1429,Z2154,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3375,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3956,Z889,Z889⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨(R u1 Z373 1),Z3559,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),(R Z4031 u127 127),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1836,(R u57 Z2497 57)⟩,⟨⟨Z568,Z3733,Z568,Z568⟩,⟨Z1274,Z4132,Z1274,Z1274⟩,(R u7 Z1978 7),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3873,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2196 u59 59),(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z190,Z3422,Z190,Z190⟩,⟨(R Z947 u115 115),(R Z3974 u124 124),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1705,Z2389⟩,⟨⟨Z428,Z3603,Z428,Z428⟩,⟨(R u70 Z1093 70),Z4052,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1874 u5 5),(R Z2562 u58 58)⟩,⟨⟨(R Z606 u5 5),Z3760,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4151,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z2034 u56 56),Z2761⟩,⟨⟨(R u32 Z749 32),Z3897,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1493 32),Z2289,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3465,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3994,Z984,Z984⟩,Z1741,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z460,Z3635,Z460,Z460⟩,⟨(R u7 Z1127 7),(R Z4084 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1904 u69 69),Z2610⟩,⟨⟨(R u6 Z635 6),Z3795,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1387 32),(R u57 Z2076 57),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z800 1),Z3918,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1530 u96 96),Z2329,(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3923,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1537 32),Z2334⟩,⟨⟨(R u7 Z286 7),Z3475,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3999,Z998,Z998⟩,Z1746,Z2450⟩,⟨⟨Z472,Z3651,Z472,Z472⟩,⟨(R u71 Z1144 71),Z4102,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3810,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1392 32),Z2086,Z2796⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3331,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3941,Z868,Z868⟩,(R u32 Z1601 32),Z2356⟩,⟨⟨Z315,Z3524,Z315,Z315⟩,⟨Z1032,Z4018,Z1032,Z1032⟩,(R (R Z1798 u107 107) u115 115),Z2477⟩,⟨⟨Z535,Z3707,Z535,Z535⟩,⟨(R Z1210 u96 96),(R Z4120 u124 124),(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1952,Z2689⟩,⟨⟨Z682,Z3841,Z682,Z682⟩,Z1440,(R Z2165 u105 105),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3384,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3961,Z897,Z897⟩,(R u65 Z1670 65),Z2377⟩,⟨⟨(R u1 Z383 1),Z3568,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),(R Z4038 u107 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1847,(R u57 Z2506 57)⟩,⟨⟨Z577,Z3742,Z577,Z577⟩,⟨Z1286,Z4138,Z1286,Z1286⟩,(R u71 Z1997 71),Z2736⟩,⟨⟨(R u71 Z721 71),Z3878,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R (R Z2270 u107 107) u124 124),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3434,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z957,Z3979,Z957,Z957⟩,Z1718,Z2395⟩,⟨⟨Z440,Z3615,Z440,Z440⟩,⟨(R u70 Z1102 70),(R Z4057 u115 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1881,Z2579⟩,⟨⟨Z613,Z3775,Z613,Z613⟩,⟨(R u91 Z1354 91),(R (R Z4157 u115 115) u127 127),(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u120 Z2045 120),(R Z2777 u56 56)⟩,⟨⟨Z761,Z3903,Z761,Z761⟩,Z1500,(R Z2301 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3313 u96 96) u124 124) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),(R Z3927 u115 115),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,Z2339⟩,⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,(R Z4003 u115 115),Z1002,Z1002⟩,Z1751,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z487,Z3658,Z487,Z487⟩,⟨(R u71 Z1153 71),Z4106,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2650⟩,⟨⟨(R u6 Z653 6),Z3817,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1399 u27 27),Z2126,Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3339,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3945,Z875,Z875⟩,(R (R u32 Z1612 32) u64 64),Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3546,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z4023,Z1039,Z1039⟩,Z1805,Z2484⟩,⟨⟨(R Z552 u44 44),Z3713,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),(R Z4124 u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),Z2703⟩,⟨⟨(R u7 Z694 7),Z3860,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),(R Z2169 u122 122),(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z161,Z3390,Z161,Z161⟩,⟨Z911,Z3965,Z911,Z911⟩,Z1693,Z2382⟩,⟨⟨(R u65 Z399 65),Z3589,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),(R Z4042 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1851,Z2547⟩,⟨⟨Z590,Z3749,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4142,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3882,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1485 32),Z2276,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z3983,Z964,Z964⟩,Z1724,Z2401⟩,⟨⟨Z448,Z3621,Z448,Z448⟩,⟨(R u7 Z1113 7),(R Z4062 u127 127),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1889,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z622,Z3782,Z622,Z622⟩,⟨(R u91 Z1365 91),(R Z4165 u124 124),(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u120 Z2054 120),(R u120 Z2782 120)⟩,⟨⟨(R Z786 u96 96),Z3907,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1514,Z2311,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,(R Z3933 u124 124),Z849,Z849⟩,(R u91 Z1572 91),Z2343⟩,⟨⟨(R u71 Z303 71),Z3500,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1008,(R Z4009 u124 124),Z1008,Z1008⟩,Z1758,Z2464⟩,⟨⟨(R u91 Z503 91),Z3666,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1163,Z4111,Z1163,Z1163⟩,(R u70 Z1938 70),Z2657⟩,⟨⟨(R u70 Z667 70),Z3824,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R (R Z2141 u44 44) u58 58),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3353,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3951,Z882,Z882⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3553,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4027,Z1048,Z1048⟩,(R Z1824 u44 44),(R u57 Z2490 57)⟩,⟨⟨Z560,Z3719,Z560,Z560⟩,⟨Z1270,(R (R Z4129 u107 107) u124 124),Z1270,Z1270⟩,(R u7 Z1974 7),Z2710⟩,⟨⟨(R u7 Z701 7),Z3864,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R (R Z2193 u44 44) u59 59),(R u120 Z2900 120)⟩⟩,⟨⟨⟨Z187,Z3417,Z187,Z187⟩,⟨(R u91 Z926 91),Z3969,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1699,Z2386⟩,⟨⟨Z424,Z3596,Z424,Z424⟩,⟨(R u70 Z1086 70),(R Z4047 u127 127),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1864,Z2554⟩,⟨⟨(R Z601 u5 5),Z3757,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1312,(R Z4147 u115 115),Z1312,Z1312⟩,Z2013,Z2758⟩,⟨⟨Z739,Z3886,Z739,Z739⟩,Z1490,Z2283,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3454,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z977,Z3991,Z977,Z977⟩,Z1731,Z2412⟩,⟨⟨Z454,Z3629,Z454,Z454⟩,⟨(R u7 Z1122 7),Z4081,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3787,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 (R Z1369 u89 89) 91),(R u57 Z2072 57),Z2786⟩,⟨⟨Z792,Z3915,Z792,Z792⟩,Z1526,(R Z2326 u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3324,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,(R Z3937 u127 127),Z858,Z858⟩,(R u32 Z1590 32),Z2351⟩,⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,(R Z4013 u127 127),Z1022,Z1022⟩,Z1769,Z2469⟩,⟨⟨Z527,Z3690,Z527,Z527⟩,⟨(R Z1186 u56 56),Z4115,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1946 70),Z2667⟩,⟨⟨(R u70 Z674 70),Z3835,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,Z2156,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3957,Z892,Z892⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨(R u1 Z376 1),Z3560,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z4032,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1837,(R u57 Z2499 57)⟩,⟨⟨Z569,Z3735,Z569,Z569⟩,⟨Z1275,Z4133,Z1275,Z1275⟩,(R u71 Z1988 71),(R Z2722 u61 61)⟩,⟨⟨Z709,Z3874,Z709,Z709⟩,(R (R Z1477 u89 89) u125 125),Z2260,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3424,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3975,Z951,Z951⟩,Z1707,Z2390⟩,⟨⟨Z431,Z3610,Z431,Z431⟩,⟨(R u70 Z1095 70),(R Z4053 u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1875 u5 5),(R Z2563 u58 58)⟩,⟨⟨Z607,Z3762,Z607,Z607⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4152 u127 127),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z2035 u56 56),Z2762⟩,⟨⟨(R u32 Z751 32),Z3899,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1494 32),Z2294,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3467,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,(R Z3995 u107 107),Z989,Z989⟩,Z1742,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z463,Z3641,Z463,Z463⟩,⟨(R u7 Z1129 7),Z4085,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1905,Z2613⟩,⟨⟨(R u6 Z638 6),Z3801,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1388 32),(R u57 Z2078 57),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z802 1),(R Z3919 u107 107),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1531 u96 96),Z2330,(R Z3210 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3236 u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3924,Z814,Z814⟩,(R u32 Z1538 32),Z2335⟩,⟨⟨(R u7 Z287 7),Z3477,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z4000,Z999,Z999⟩,Z1747,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z474,Z3652,Z474,Z474⟩,⟨(R u71 Z1146 71),(R Z4103 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3811,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1393 32),Z2117,Z2797⟩⟩,⟨⟨⟨Z35,Z3333,Z35,Z35⟩,⟨Z870,Z3942,Z870,Z870⟩,(R (R u32 Z1609 32) u64 64),Z2357⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3531,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4020,Z1034,Z1034⟩,Z1799,Z2480⟩,⟨⟨Z538,Z3708,Z538,Z538⟩,⟨(R u57 Z1223 57),Z4121,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1958,(R u120 Z2692 120)⟩,⟨⟨Z686,Z3854,Z686,Z686⟩,Z1445,(R (R Z2166 u105 105) u122 122),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3385,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3962,Z898,Z898⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨(R u1 Z385 1),Z3569,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z4039,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1848,Z2511⟩,⟨⟨Z578,Z3743,Z578,Z578⟩,⟨(R Z1291 u58 58),(R Z4139 u127 127),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1999 71),Z2742⟩,⟨⟨(R u71 Z723 71),Z3879,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1482 32),(R (R Z2272 u107 107) u124 124),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3436,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z958,Z3980,Z958,Z958⟩,Z1720,Z2396⟩,⟨⟨Z442,Z3616,Z442,Z442⟩,⟨(R u70 Z1103 70),Z4058,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1883,Z2580⟩,⟨⟨Z616,Z3776,Z616,Z616⟩,⟨(R u123 (R u91 Z1355 91) 123),(R Z4159 u124 124),(R u123 (R u91 Z1355 91) 123),(R u123 (R u91 Z1355 91) 123)⟩,Z2048,(R Z2779 u56 56)⟩,⟨⟨Z769,Z3904,Z769,Z769⟩,Z1506,(R Z2302 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3317,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z3928 u115 115),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1550,Z2340⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,(R Z4004 u115 115),Z1003,Z1003⟩,Z1752,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z495 u27 27),Z3661,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1155 71),(R Z4107 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),Z2651⟩,⟨⟨Z656,Z3818,Z656,Z656⟩,(R u91 Z1403 91),Z2135,Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3341,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3946,Z876,Z876⟩,(R (R u32 Z1613 32) u64 64),Z2361⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3547,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4024,Z1041,Z1041⟩,Z1811,Z2485⟩,⟨⟨(R Z553 u44 44),Z3715,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),(R Z4125 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),Z2704⟩,⟨⟨(R u7 Z695 7),Z3861,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),Z2181,(R u120 Z2896 120)⟩⟩,⟨⟨⟨Z162,Z3412,Z162,Z162⟩,⟨(R Z919 u27 27),Z3966,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1695,Z2383⟩,⟨⟨(R u65 Z405 65),Z3591,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4043,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1852,Z2548⟩,⟨⟨Z593,Z3750,Z593,Z593⟩,⟨(R Z1295 u58 58),(R Z4144 u124 124),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2004 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3883,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2278,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z3984,Z973,Z973⟩,Z1725,Z2404⟩,⟨⟨Z450,Z3623,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4078,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1890,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z625,Z3783,Z625,Z625⟩,⟨(R u123 (R u91 Z1366 91) 123),(R (R Z4166 u124 124) u127 127),(R u123 (R u91 Z1366 91) 123),(R u123 (R u91 Z1366 91) 123)⟩,Z2059,(R u120 Z2783 120)⟩,⟨⟨(R Z789 u96 96),Z3908,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1516,Z2317,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,(R Z3934 u124 124),Z850,Z850⟩,(R (R Z1584 u96 96) u127 127),Z2345⟩,⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,(R Z4010 u124 124),Z1013,Z1013⟩,Z1760,Z2466⟩,⟨⟨(R u91 Z506 91),Z3668,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1164,(R Z4112 u127 127),Z1164,Z1164⟩,(R u70 Z1940 70),Z2661⟩,⟨⟨(R u70 Z668 70),Z3825,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1427 u96 96) u124 124),(R Z2142 u58 58),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3372,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3952,Z884,Z884⟩,(R u1 Z1649 1),Z2366⟩,⟨⟨Z368,Z3555,Z368,Z368⟩,⟨(R Z1051 u69 69),(R Z4029 u124 124),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1825 u44 44),(R u57 Z2493 57)⟩,⟨⟨Z562,Z3721,Z562,Z562⟩,⟨Z1271,(R Z4130 u107 107),Z1271,Z1271⟩,(R u7 Z1976 7),Z2712⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R (R Z2194 u44 44) u59 59),(R u120 Z2902 120)⟩⟩,⟨⟨⟨Z188,Z3418,Z188,Z188⟩,⟨(R u91 Z929 91),Z3970,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1701,Z2387⟩,⟨⟨Z425,Z3598,Z425,Z425⟩,⟨(R u70 Z1089 70),Z4049,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1866,Z2557⟩,⟨⟨(R Z602 u5 5),Z3758,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1316 u89 89),Z4148,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z2016,Z2759⟩,⟨⟨(R u32 Z745 32),Z3895,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1491,Z2285,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3456,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z980,Z3992,Z980,Z980⟩,Z1733,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z457,Z3632,Z457,Z457⟩,⟨(R u7 Z1124 7),Z4082,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1901 u69 69),Z2600⟩,⟨⟨(R Z631 u69 69),Z3789,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1375,(R u57 Z2074 57),Z2787⟩,⟨⟨(R u1 Z795 1),Z3916,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1528 u96 96),(R (R Z2327 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,(R Z3938 u127 127),Z860,Z860⟩,(R u32 Z1593 32),Z2353⟩,⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),(R Z4014 u127 127),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1773,Z2470⟩,⟨⟨Z529,Z3696,Z529,Z529⟩,⟨(R u120 Z1193 120),Z4116,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1949 70),(R Z2673 u56 56)⟩,⟨⟨(R u70 Z676 70),Z3837,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,Z2158,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3378,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3958,Z894,Z894⟩,(R u1 Z1656 1),Z2371⟩,⟨⟨(R u1 Z377 1),Z3563,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,Z1839,(R u57 Z2502 57)⟩,⟨⟨Z574,Z3737,Z574,Z574⟩,⟨Z1277,(R Z4134 u115 115),Z1277,Z1277⟩,(R u71 Z1991 71),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3875,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2262,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3425,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3976,Z952,Z952⟩,Z1710,Z2392⟩,⟨⟨Z433,Z3611,Z433,Z433⟩,⟨(R u70 Z1097 70),Z4054,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1876 u5 5),(R Z2565 u58 58)⟩,⟨⟨Z609,Z3763,Z609,Z609⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4153 u115 115),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2038,Z2770⟩,⟨⟨Z752,Z3900,Z752,Z752⟩,(R u32 Z1496 32),(R Z2297 u61 61),Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,(R Z3996 u107 107),Z990,Z990⟩,Z1743,Z2435⟩,⟨⟨Z466,Z3642,Z466,Z466⟩,⟨(R u7 Z1130 7),(R Z4087 u124 124),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1909 6),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3803,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R u57 Z2080 57),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z804 1),(R Z3920 u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1533 u96 96),Z2331,Z3231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
