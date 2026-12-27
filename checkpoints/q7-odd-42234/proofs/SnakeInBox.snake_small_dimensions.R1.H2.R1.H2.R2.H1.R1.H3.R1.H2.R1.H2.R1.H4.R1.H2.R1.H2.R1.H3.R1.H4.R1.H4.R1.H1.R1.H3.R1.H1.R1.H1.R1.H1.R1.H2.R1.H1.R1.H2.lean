import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109412288176133265261609002) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 3547567) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 121510599237829)) (node (node (lf 117108525703317) (lf 25233924200) (lf 117108525703317) (lf 117108525703317)) (node (lf 1417261) (lf 3539301) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 68725987057755)) (node (node (lf 10404368998033204142098) (lf 141304359002305) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638579237) (lf 1245208) (lf 31339638579237) (lf 31339638579237)) (lf 57729796874309) (lf 140202833862863)) (node (node (lf 53330676293663) (lf 3195163) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405299277976) (lf 128656283091016) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14027432133) (lf 130307766132901))) (node (node (node (lf 13423149193) (lf 68726792478797) (lf 13423149193) (lf 13423149193)) (node (lf 1384489) (lf 3490121) (lf 1384489) (lf 1384489)) (lf 12953575583) (lf 14967038103)) (node (node (lf 10671562903) (lf 8389615723) (lf 10671562903) (lf 10671562903)) (node (lf 12685025453) (lf 3162479) (lf 12685025453) (lf 12685025453)) (lf 55531042054213) (lf 123709890978005)) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 136350717116456) (lf 103915996881045) (lf 103915996881045)) (lf 119311039013061) (lf 53332555735073)) (node (node (lf 123708011454621) (lf 3162407) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559979) (lf 123159664394326) (lf 105016045559979) (lf 105016045559979)) (lf 7449731143) (lf 13208337187768711561254))) (node (node (node (lf 1543675923) (lf 1067481769849749676) (lf 1543675923) (lf 1543675923)) (node (lf 128104447402121) (lf 3359063) (lf 128104447402121) (lf 128104447402121)) (lf 35738222010401) (lf 119311307448473)) (node (node (lf 10330428900450345598984) (lf 14020088513050138345532) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7449600047) (lf 3473785) (lf 7449600047) (lf 7449600047)) (lf 1026937276964839618) (lf 9298167940976811344076)) (node (node (lf 12684894365) (lf 3326217) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542185) (lf 139650057355316) (lf 35737953542185) (lf 35737953542185)) (lf 58829979639883) (lf 141302345441441)) (node (node (lf 11208532131) (lf 3522861) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 125359358771296) (lf 68723570860085) (lf 68723570860085)) (lf 53331750395977) (lf 66527500754985))) (node (node (node (lf 46730922074131) (lf 131407411994831) (lf 46730922074131) (lf 46730922074131)) (node (lf 58827831861283) (lf 3318163) (lf 58827831861283) (lf 58827831861283)) (lf 106115557105825) (lf 104576584825608357357895706)) (node (node (lf 119307280490633) (lf 69826438225983) (lf 119307280490633) (lf 119307280490633)) (node (lf 1369121227842879528) (lf 3441023) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 118211393167559) (lf 52232909938767)) (node (node (lf 6375858207) (lf 3195157) (lf 6375858207) (lf 6375858207)) (node (lf 12953526441) (lf 117660629778496) (lf 12953526441) (lf 12953526441)) (lf 1053962173263995074) (lf 7181459491)) (node (node (lf 95119098552483) (lf 3309881) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665325) (lf 138553901154406) (lf 103916399665325) (lf 103916399665325)) (lf 1761475) (lf 128108474212521)))) (node (node (node (node (lf 1335443) (lf 131407546245291) (lf 1335443) (lf 1335443)) (node (lf 1324114368627269666) (lf 3178821) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738356244511) (lf 52232641372183)) (node (node (lf 954848893111279762) (lf 206716307046456) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288703013) (lf 3457383) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 51133398294557)) (node (node (lf 102814874558611) (lf 141304224751841) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 98967321215016) (lf 29140480991253) (lf 29140480991253)) (lf 12101532530700077023240) (lf 140202699612367)) (node (node (lf 53330676293657) (lf 3408159) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638710399003) (lf 139651399532616) (lf 34638710399003) (lf 34638710399003)) (lf 15906480325) (lf 129757943210148))) (node (node (node (lf 1417373) (lf 13429720636300764741676) (lf 1417373) (lf 1417373)) (node (lf 57727649128485) (lf 3260747) (lf 57727649128485) (lf 57727649128485)) (lf 12819325103) (lf 123709622509781)) (node (node (lf 14429708439) (lf 8523833435) (lf 14429708439) (lf 14429708439)) (node (lf 15906349229) (lf 3482023) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 121510733455565)) (node (node (lf 2214830101) (lf 3326211) (lf 2214830101) (lf 2214830101)) (node (lf 103366241058964) (lf 105565196386356) (lf 103366241058964) (lf 103366241058964)) (lf 128106595131529) (lf 12986944728738600452128)) (node (node (lf 1008911880453079196) (lf 3408169) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 104466222637226) (lf 1753174) (lf 104466222637226) (lf 104466222637226)) (lf 14966989007) (lf 128108608413863))) (node (node (node (lf 3422740499) (lf 1957999) (lf 3422740499) (lf 3422740499)) (node (lf 128104447385737) (lf 3490135) (lf 128104447385737) (lf 128104447385737)) (lf 11806208975238779502624) (lf 136904298930329)) (node (node (lf 101715094462613) (lf 141304224522429) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040468655) (lf 3219847) (lf 16040468655) (lf 16040468655)) (lf 56629748359235) (lf 9298154428528259072156)) (node (node (lf 14832607389) (lf 3260685) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119913) (lf 117660227125306) (lf 66524279119913) (lf 66524279119913)) (lf 12175328519692063703115) (lf 9445746397716005191840)) (node (node (lf 1351717) (lf 3260721) (lf 1351717) (lf 1351717)) (node (lf 35738221977629) (lf 136354475212896) (lf 35738221977629) (lf 35738221977629)) (lf 123709085573325) (lf 57731139051561))) (node (node (node (lf 46731190542357) (lf 140203773452495) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204361732267) (lf 3440993) (lf 129204361732267) (lf 129204361732267)) (lf 141300197630113) (lf 122610379350171)) (node (node (lf 7969714099905612644488) (lf 1720444884026638398) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97318457409704) (lf 92369177608216) (lf 97318457409704) (lf 97318457409704)) (lf 127008023044291) (lf 69825364451359)) (node (node (lf 12819112095) (lf 3326229) (lf 12819112095) (lf 12819112095)) (node (lf 16711622825) (lf 126456722931776) (lf 16711622825) (lf 16711622825)) (lf 6241755211) (lf 57731139264549)) (node (node (lf 125905692565667) (lf 3522875) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021021) (lf 138554169589866) (lf 139100906021021) (lf 139100906021021)) (lf 981902380739608722) (lf 1049465172316979368)))) (node (node (node (node (lf 1122313) (lf 130857723322538) (lf 1122313) (lf 1122313)) (node (lf 11745435815) (lf 3162439) (lf 11745435815) (lf 11745435815)) (lf 69823216705583) (lf 188022327394326)) (node (node (lf 1237015) (lf 136904835801273) (lf 1237015) (lf 1237015)) (node (lf 7315234853) (lf 3391851) (lf 7315234853) (lf 7315234853)) (lf 1663171) (lf 68725987057749)) (node (node (lf 120407194820755) (lf 1157564759124410592) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 116559507521576) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128106595147973) (lf 9371954918371161194702)) (node (node (lf 88521357631641) (lf 3277089) (lf 88521357631641) (lf 88521357631641)) (node (lf 34638576115739) (lf 125358553464916) (lf 34638576115739) (lf 34638576115739)) (lf 5436465227) (lf 1892455))) (node (node (node (lf 385055) (lf 130307900350669) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 3211601) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866527) (lf 123709622509721)) (node (node (lf 13745439023113) (lf 8255135803) (lf 13745439023113) (lf 13745439023113)) (node (lf 3288719399) (lf 3473779) (lf 3288719399) (lf 3288719399)) (lf 125908377182403) (lf 139103053766813)) (node (node (lf 6241361941) (lf 3482023) (lf 6241361941) (lf 6241361941)) (node (lf 12416508055) (lf 119858847760436) (lf 12416508055) (lf 12416508055)) (lf 7969930299079227113608) (lf 141302345490649)) (node (node (lf 2617548835) (lf 3522857) (lf 2617548835) (lf 2617548835)) (node (lf 104466155389082) (lf 123159932829786) (lf 104466155389082) (lf 104466155389082)) (lf 16040714443) (lf 127558852591782))) (node (node (node (lf 10403094675) (lf 69826438324303) (lf 10403094675) (lf 10403094675)) (node (lf 8560081976655523119240) (lf 3440987) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421857) (lf 9150593986187843240088)) (node (node (lf 119307817394327) (lf 140754468700348) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819226791) (lf 3416479) (lf 12819226791) (lf 12819226791)) (lf 56630151012419) (lf 53332690034767)) (node (node (lf 2214846487) (lf 3211535) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023577) (lf 126456320278586) (lf 66524816023577) (lf 66524816023577)) (lf 129206375243971) (lf 6913040483)) (node (node (lf 29140078338083) (lf 3375413) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570810925) (lf 128658162139236) (lf 68723570810925) (lf 68723570810925)) (lf 123159329751244) (lf 136904835916005))) (node (node (node (lf 10182981046451145187346) (lf 1076488969238724782) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 102816082649251) (lf 3260771) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 14967070923)) (node (node (lf 7969822190145161560200) (lf 141304358756543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959857203) (lf 109961363914776) (lf 3959857203) (lf 3959857203)) (lf 1035945575462789314) (lf 105785658228184424664121374)) (node (node (lf 14966579355) (lf 3277079) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184565) (lf 138551351017536) (lf 136902151184565) (lf 136902151184565)) (lf 7315529805) (lf 59930430971941)) (node (node (lf 125906229469349) (lf 3277119) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472877) (lf 2080894) (lf 139101174472877) (lf 139101174472877)) (lf 186923151433748) (lf 61030211084363)))) (node (node (node (node (lf 145140367032329) (lf 1941613) (lf 145140367032329) (lf 145140367032329)) (node (lf 127005338427555) (lf 3375433) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405487) (lf 14564384967)) (node (node (lf 1252017190694215698) (lf 136904768684216) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11611234469) (lf 3195245) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 68725718556749)) (node (node (lf 981871590655615122) (lf 1157563659344150720) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 125355600674856) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 114912455614601) (lf 9371954918370892693662)) (node (node (lf 123705863954585) (lf 3457315) (lf 123705863954585) (lf 123705863954585)) (node (lf 94905178124558541550665754) (lf 136353669906516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5302214727) (lf 61029808365639))) (node (node (node (lf 1695903) (lf 139104127590605) (lf 1695903) (lf 1695903)) (node (lf 92919941079177) (lf 3424597) (lf 92919941079177) (lf 92919941079177)) (lf 1581121) (lf 123709622493385)) (node (node (lf 31338296188949) (lf 1711436586065690716) (lf 31338296188949) (lf 31338296188949)) (node (lf 4228243499) (lf 3375481) (lf 4228243499) (lf 4228243499)) (lf 125908377247941) (lf 139103322218701)) (node (node (lf 10537361557) (lf 3178761) (lf 10537361557) (lf 10537361557)) (node (lf 12349390998) (lf 128654940913716) (lf 12349390998) (lf 12349390998)) (lf 8560262142083443753096) (lf 141302345474265)) (node (node (lf 2886000675) (lf 3260715) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026781) (lf 1785946) (lf 35738222026781) (lf 35738222026781)) (lf 8781650092566125297862) (lf 66527500755045))) (node (node (node (lf 1269907) (lf 13503516619794991923246) (lf 1269907) (lf 1269907)) (node (lf 1400875) (lf 3277149) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 52233044189211)) (node (node (lf 88520954912905) (lf 2089087) (lf 88520954912905) (lf 88520954912905)) (node (lf 1450033) (lf 3539325) (lf 1450033) (lf 1450033)) (lf 12027736546106405347394) (lf 69825498701911)) (node (node (lf 4228112411) (lf 3326223) (lf 4228112411) (lf 4228112411)) (node (lf 12953526453) (lf 138550948364346) (lf 12953526453) (lf 12953526453)) (lf 129207314800843) (lf 7181492323)) (node (node (lf 55528894308389) (lf 3506485) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187765) (lf 139653278580836) (lf 106115557187765) (lf 106115557187765)) (lf 1794261) (lf 136904835915945))) (node (node (node (lf 117108257235091) (lf 1007667) (lf 117108257235091) (lf 117108257235091)) (node (lf 837765199746654370) (lf 3391845) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 999920078253801626)) (node (node (lf 50029859659795) (lf 1153061708313116862) (lf 50029859659795) (lf 50029859659795)) (node (lf 3959840787) (lf 123155503644696) (lf 3959840787) (lf 3959840787)) (lf 57729259987013) (lf 123710025195679)) (node (node (lf 8191210140627843104918) (lf 3424537) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288604825) (lf 119860189937736) (lf 106115288604825) (lf 106115288604825)) (lf 14027432139) (lf 13134568226422340206628)) (node (node (lf 1026919682631049378) (lf 3440961) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 7084401006900703232156) (lf 14564368533) (lf 61030076801099))))) (node (node (node (node (node (lf 548883) (lf 109412288167125515646877738) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 3391811) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808193998979228) (lf 121510330671253)) (node (node (lf 117110136316053) (lf 206716307046456) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703019) (lf 3359079) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 53332555816989)) (node (node (lf 10404369013426501156891) (lf 141304358969569) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 31339638579221) (lf 136349643374616) (lf 31339638579221) (lf 31339638579221)) (lf 44535120437257) (lf 140202833862815)) (node (node (lf 35736342732825) (lf 3244315) (lf 35736342732825) (lf 35736342732825)) (node (lf 1531963) (lf 1638472) (lf 1531963) (lf 1531963)) (lf 14832771277) (lf 128108474179749))) (node (node (node (lf 368669) (lf 68726792478765) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 3162443) (lf 26940786663461) (lf 26940786663461)) (lf 17114341567) (lf 14430036119)) (node (node (lf 14429659287) (lf 8389615707) (lf 14429659287) (lf 14429659287)) (node (lf 15906250925) (lf 3244399) (lf 15906250925) (lf 15906250925)) (lf 55531042086981) (lf 123709890977997)) (node (node (lf 1946378261) (lf 3227907) (lf 1946378261) (lf 1946378261)) (node (lf 103366442524836) (lf 138549740404776) (lf 103366442524836) (lf 103366442524836)) (lf 128107132035269) (lf 1585320401457348688)) (node (node (lf 123708011454617) (lf 3227943) (lf 123708011454617) (lf 123708011454617)) (node (lf 105016045559963) (lf 125358687682646) (lf 105016045559963) (lf 105016045559963)) (lf 7449862223) (lf 13208364209916567142438))) (node (node (node (lf 1812111379) (lf 1135037413930401964) (lf 1812111379) (lf 1812111379)) (node (lf 128104984289445) (lf 3408215) (lf 128104984289445) (lf 128104984289445)) (lf 35738221944865) (lf 136903762026649)) (node (node (lf 10330428900450345582600) (lf 1711436585126035516) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702699) (lf 3506553) (lf 11879702699) (lf 11879702699)) (lf 1026937276964864197) (lf 8265136760400524181660)) (node (node (lf 14832378013) (lf 3178765) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542169) (lf 105565599039546) (lf 35737953542169) (lf 35737953542169)) (lf 58829979607107) (lf 141302345375905)) (node (node (lf 11476967587) (lf 3178801) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 126458870415456) (lf 68723570860077) (lf 68723570860077)) (lf 1513254010252525640) (lf 57731273269289))) (node (node (node (lf 46731190509587) (lf 131407411994799) (lf 46731190509587) (lf 46731190509587)) (node (lf 10994520702001000833058) (lf 3342687) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728433) (lf 12765696388745191309338)) (node (node (lf 119309428007061) (lf 1720444884832075870) (lf 119309428007061) (lf 119309428007061)) (node (lf 1369129474381430828) (lf 3473791) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 127007486189767) (lf 69825364451415)) (node (node (lf 86441664369572614550798358) (lf 3227925) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526425) (lf 119859653066816) (lf 12953526425) (lf 12953526425)) (lf 1679437) (lf 106993846205060452603936802)) (node (node (lf 99517145063587) (lf 3359035) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665309) (lf 139653412798566) (lf 103916399665309) (lf 103916399665309)) (lf 1761427) (lf 136904835670185)))) (node (node (node (node (lf 1597587) (lf 130307900137643) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 3227973) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956091) (lf 188022797295686)) (node (node (lf 954862087250813074) (lf 141303956185305) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4094042157) (lf 3506535) (lf 4094042157) (lf 4094042157)) (lf 1614019) (lf 68725718605901)) (node (node (lf 120407060603027) (lf 141304224751809) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286613) (lf 102265856147496) (lf 33538930286613) (lf 33538930286613)) (lf 12101532530700077006856) (lf 140202699612319)) (node (node (lf 10625612834976808796184) (lf 3522847) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064487963) (lf 117661971955796) (lf 33539064487963) (lf 33539064487963)) (lf 15906611405) (lf 127558718357668))) (node (node (node (lf 1679517) (lf 13429788191944845393964) (lf 1679517) (lf 1679517)) (node (lf 57727112224777) (lf 3293515) (lf 57727112224777) (lf 57727112224777)) (lf 12819325087) (lf 136903762043093)) (node (node (lf 963857191877664914) (lf 8523833403) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8707709976289488486564) (lf 3359091) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111478853827) (lf 139103053766869)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 109963242962996) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107668971721) (lf 1585320401457250336)) (node (node (lf 1008911880453079192) (lf 3424553) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 104466222637210) (lf 136353804124246) (lf 104466222637210) (lf 104466222637210)) (lf 16040730831) (lf 131407143297191))) (node (node (node (lf 3422773267) (lf 69826438324327) (lf 3422773267) (lf 3422773267)) (node (lf 128105521225897) (lf 3539287) (lf 128105521225897) (lf 128105521225897)) (lf 11806208975238511067168) (lf 136903761928345)) (node (node (lf 119307280507029) (lf 139104127525053) (lf 119307280507029) (lf 119307280507029)) (node (lf 11745452199) (lf 3277179) (lf 11745452199) (lf 11745452199)) (lf 47834058006599) (lf 9298167940976408625308)) (node (node (lf 8117414157133615939732) (lf 3293453) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119897) (lf 119859250413626) (lf 66524279119897) (lf 66524279119897)) (lf 120410416455883) (lf 9445746397716005126304)) (node (node (lf 24741763391523) (lf 3309873) (lf 24741763391523) (lf 24741763391523)) (node (lf 68723839311925) (lf 138553498501216) (lf 68723839311925) (lf 68723839311925)) (lf 123709085573321) (lf 66527500509225))) (node (node (node (lf 46732801155093) (lf 140203773452463) (lf 46732801155093) (lf 46732801155093)) (node (lf 102815948431523) (lf 3490145) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 14832853195)) (node (node (lf 7969822190145161576596) (lf 14093884496544365527102) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105564995961004) (lf 98966247473176) (lf 105564995961004) (lf 105564995961004)) (lf 127008023109831) (lf 69825364418639)) (node (node (lf 14966595743) (lf 3162391) (lf 14966595743) (lf 14966595743)) (node (lf 16711622809) (lf 128655746220096) (lf 16711622809) (lf 16711622809)) (lf 7315497035) (lf 59930162520133)) (node (node (lf 125906229436579) (lf 3277117) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557138605) (lf 139653681234026) (lf 106115557138605) (lf 106115557138605)) (lf 1744981) (lf 1117020816129196200)))) (node (node (node (node (lf 40134926082057) (lf 1071986469458493610) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 3211591) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705567) (lf 1540282755446259734)) (node (node (lf 47830433718291) (lf 140754200363224) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315365933) (lf 3441003) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 53332555767837)) (node (node (lf 120409073901723) (lf 1157564759124410560) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 117659019165736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 110514274869385) (lf 8265145767599913156766)) (node (node (lf 106113677910173) (lf 3293473) (lf 106113677910173) (lf 106113677910173)) (node (lf 32439015923739) (lf 126458065109076) (lf 32439015923739) (lf 32439015923739)) (lf 5436465223) (lf 61029942616163))) (node (node (node (lf 647199) (lf 130307900350637) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 3342673) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 17114325167) (lf 136903762043081)) (node (node (lf 18143619768329) (lf 114248139091603012690067514) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228259887) (lf 3506547) (lf 4228259887) (lf 4228259887)) (lf 117111747322053) (lf 123709890928845)) (node (node (lf 6241624093) (lf 3514795) (lf 6241624093) (lf 6241624093)) (node (lf 12819161239) (lf 123157382692916) (lf 12819161239) (lf 12819161239)) (lf 8560226109437932765320) (lf 123710025179297)) (node (node (lf 2885984291) (lf 3162411) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 125358956118106) (lf 1548349) (lf 1548349)) (lf 14966972615) (lf 1071984270166769830))) (node (node (node (lf 1220755) (lf 69826438324271) (lf 1220755) (lf 1220755)) (node (lf 8560118005452542083208) (lf 3490139) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744829) (lf 9150562459341049888920)) (node (node (lf 101715094462601) (lf 1153060608667254972) (lf 101715094462601) (lf 101715094462601)) (node (lf 16040452263) (lf 3441021) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 69825498701915)) (node (node (lf 4228128799) (lf 3244303) (lf 4228128799) (lf 4228128799)) (node (lf 66524279021593) (lf 128655343566906) (lf 66524279021593) (lf 66524279021593)) (lf 129207314784459) (lf 7181475939)) (node (node (lf 55528894275619) (lf 3391797) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810909) (lf 1867876) (lf 68723570810909) (lf 68723570810909)) (lf 123159329751240) (lf 128108608659657))) (node (node (node (lf 10182981059645553156114) (lf 1144045712696787118) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 129204361715875) (lf 3309923) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 14967070875)) (node (node (lf 1269787) (lf 140754603065566) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 116558433779736) (lf 3557187619) (lf 3557187619)) (lf 1035945575865442498) (lf 123710025195735)) (node (node (lf 12819095703) (lf 3326231) (lf 12819095703) (lf 12819095703)) (node (lf 101716973658265) (lf 139650862661696) (lf 101716973658265) (lf 101716973658265)) (lf 6241755205) (lf 57731139018789)) (node (node (lf 125906229502117) (lf 3309887) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472861) (lf 138555109113976) (lf 139101174472861) (lf 139101174472861)) (lf 186922681532436) (lf 61030211084331)))) (node (node (node (node (lf 110512261243017) (lf 68726792478821) (lf 110512261243017) (lf 110512261243017)) (node (lf 15503515811) (lf 3408201) (lf 15503515811) (lf 15503515811)) (lf 106115691405471) (lf 14564384919)) (node (node (lf 1252047977422446610) (lf 1153058409375531192) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12684992683) (lf 3244397) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 68725718556701)) (node (node (lf 981886983818403986) (lf 3162371) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447589) (lf 126455112319016) (lf 103916265447589) (lf 103916265447589)) (lf 128107668906183) (lf 9371950412022486253726)) (node (node (lf 123708011454623) (lf 3522851) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178124558541550600218) (lf 138552693194836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6375989323) (lf 61029808136231))) (node (node (node (lf 1695919) (lf 139104127590573) (lf 1695919) (lf 1695919)) (node (lf 128104447402149) (lf 3473749) (lf 128104447402149) (lf 128104447402149)) (lf 35738356260921) (lf 136904298930389)) (node (node (lf 84626873552489231146975240) (lf 1711436586065690684) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7449468971) (lf 3408249) (lf 7449468971) (lf 7449468971)) (lf 954875284611965122) (lf 139103322218653)) (node (node (lf 12684861595) (lf 3211529) (lf 12684861595) (lf 12684861595)) (node (lf 104465954029718) (lf 1474612) (lf 104465954029718) (lf 104465954029718)) (lf 1663051) (lf 123709890961569)) (node (node (lf 3422871587) (lf 3309867) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311931) (lf 136354072559706) (lf 68723839311931) (lf 68723839311931)) (lf 1712209) (lf 57731273498697))) (node (node (node (lf 1220629) (lf 13503584176538449985582) (lf 1220629) (lf 1220629)) (node (lf 58826892337187) (lf 3342685) (lf 58826892337187) (lf 58826892337187)) (lf 141300197744801) (lf 12765696389844770185290)) (node (node (lf 101715631349909) (lf 69827243663455) (lf 101715631349909) (lf 101715631349909)) (node (lf 26941189365801) (lf 3359103) (lf 26941189365801) (lf 26941189365801)) (lf 12027736550504854511682) (lf 53332690001951)) (node (node (lf 6375596059) (lf 3490067) (lf 6375596059) (lf 6375596059)) (node (lf 12416622761) (lf 139650460008506) (lf 12416622761) (lf 12416622761)) (lf 129207314768067) (lf 6913024067)) (node (node (lf 55528894341157) (lf 3522869) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187757) (lf 128658296356966) (lf 106115557187757) (lf 106115557187757)) (lf 1745091) (lf 128108608430249))) (node (node (node (lf 99516339626131) (lf 811059) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053937981860438178) (lf 3424613) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 1810525)) (node (node (lf 50031738740763) (lf 140203706269886) (lf 50031738740763) (lf 50031738740763)) (node (lf 11289668610479358230546) (lf 125354526933016) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 40136939708425) (lf 123710025162959)) (node (node (lf 1318945) (lf 3490073) (lf 1318945) (lf 1318945)) (node (lf 136902151184553) (lf 123158724870216) (lf 136902151184553) (lf 136902151184553)) (lf 13758980293) (lf 13134550210374361710628)) (node (node (lf 1026919682631073957) (lf 3473729) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298023808194401697964) (lf 14832804037) (lf 61030076801067))))) (node (node (node (node (node (lf 548899) (lf 109412288176132714901618730) (lf 548899) (lf 548899)) (node (lf 56628003266595) (lf 3457347) (lf 56628003266595) (lf 56628003266595)) (lf 1564735) (lf 990910679573102740)) (node (node (lf 117110136348821) (lf 25233924152) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009387) (lf 3408231) (lf 4094009387) (lf 4094009387)) (lf 11880144576919061954627) (lf 51133398294605)) (node (node (lf 102815008792731) (lf 141304358969537) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 138548666662936) (lf 33538661834789) (lf 33538661834789)) (lf 12101532530700077023300) (lf 122610245099727)) (node (node (lf 53328528777241) (lf 3277083) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638710399027) (lf 136352864600136) (lf 34638710399027) (lf 34638710399027)) (lf 15906513101) (lf 130307497435301))) (node (node (node (lf 630813) (lf 68726792429645) (lf 630813) (lf 630813)) (node (lf 26940786663433) (lf 3195211) (lf 26940786663433) (lf 26940786663433)) (lf 140200686117039) (lf 122609976533143)) (node (node (lf 10671546515) (lf 8389615675) (lf 10671546515) (lf 10671546515)) (node (lf 12684992677) (lf 3285391) (lf 12684992677) (lf 12684992677)) (lf 11953868503918762827842) (lf 139103322218715)) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (node (lf 103366442524820) (lf 139649252048936) (lf 103366442524820) (lf 103366442524820)) (lf 128107668906181) (lf 12986944728738600452128)) (node (node (lf 864779649745649816) (lf 3309863) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103916399583387) (lf 126458199326806) (lf 103916399583387) (lf 103916399583387)) (lf 14027448523) (lf 13208364209366475784230))) (node (node (node (lf 3422724115) (lf 9298226494919463764140) (lf 3422724115) (lf 3422724115)) (node (lf 101716168319113) (lf 3424599) (lf 101716168319113) (lf 101716168319113)) (lf 11806208975238779568176) (lf 136904298930377)) (node (node (lf 88520954929301) (lf 141304224653533) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879702695) (lf 3539321) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 9298167940976811344028)) (node (node (lf 12684861589) (lf 3195149) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023605) (lf 109963645616186) (lf 66524816023605) (lf 66524816023605)) (lf 12175256455500821782594) (lf 9445746397716005191888)) (node (node (lf 11476983971) (lf 3211569) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860061) (lf 128657893703776) (lf 68723570860061) (lf 68723570860061)) (lf 1513262256791076940) (lf 66527500738633))) (node (node (node (lf 46732801122323) (lf 140203773485263) (lf 46732801122323) (lf 46732801122323)) (node (lf 10994736874783114616866) (lf 3375457) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728417) (lf 12765696389844702937114)) (node (node (lf 119309428072601) (lf 1720444884832075838) (lf 119309428072601) (lf 119309428072601)) (node (lf 106114751783081) (lf 3506559) (lf 106114751783081) (lf 106114751783081)) (lf 127008023060679) (lf 52232909938719)) (node (node (lf 10805829787) (lf 3277077) (lf 10805829787) (lf 10805829787)) (node (lf 16711688377) (lf 123158187999296) (lf 16711688377) (lf 16711688377)) (lf 5436448843) (lf 1876069)) (node (node (lf 125905424130211) (lf 3391803) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021045) (lf 1917034) (lf 139100906021045) (lf 139100906021045)) (lf 1794243) (lf 1117020816129425608)))) (node (node (node (node (lf 1597603) (lf 131407411765419) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 3293509) (lf 11342766243) (lf 11342766243)) (lf 69823350956079) (lf 1540282755446259734)) (node (node (lf 954862087519248530) (lf 141303956185273) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7315267629) (lf 3309929) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 68725718605853)) (node (node (lf 120409073885339) (lf 141304224555201) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638464533) (lf 105564391079976) (lf 31339638464533) (lf 31339638464533)) (lf 114912455614661) (lf 140202699579599)) (node (node (lf 10625756950164884652056) (lf 3178785) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064422427) (lf 119860995244116) (lf 33539064422427) (lf 33539064422427)) (lf 8707854109071898132676) (lf 129757741613220))) (node (node (node (lf 1679533) (lf 13429788191944442740780) (lf 1679533) (lf 1679533)) (node (lf 89462576903014139050622984) (lf 3342667) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17114325179) (lf 123709622509769)) (node (node (lf 1253401) (lf 8255266907) (lf 1253401) (lf 1253401)) (node (lf 1433647) (lf 3391859) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 121510733455517)) (node (node (lf 6241394717) (lf 3416479) (lf 6241394717) (lf 6241394717)) (node (lf 12819308711) (lf 116560312827956) (lf 12819308711) (lf 12819308711)) (lf 119311039013001) (lf 1585320401323032608)) (node (node (lf 1008911880453062808) (lf 3457321) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 855787295844155546) (lf 138552827412566) (lf 855787295844155546) (lf 855787295844155546)) (lf 13893198023) (lf 130857454854342))) (node (node (node (lf 10109040946669330530323) (lf 61030076833871) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 6789194545579406164104) (lf 3359067) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208974138999439392) (lf 9150593986187843240136)) (node (node (lf 88520954929289) (lf 140754468831452) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819226795) (lf 3375485) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 1826911)) (node (node (lf 1302559) (lf 3326221) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 123157785346106) (lf 35737953443865) (lf 35737953443865)) (lf 129206509478091) (lf 9445746397715736690848)) (node (node (lf 29139809902627) (lf 3277107) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311917) (lf 139653010145376) (lf 68723839311917) (lf 68723839311917)) (lf 123709085556937) (lf 13282196222757368004680))) (node (node (node (lf 46732801187861) (lf 1144045712696983758) (lf 46732801187861) (lf 46732801187861)) (node (lf 129204227498147) (lf 3514795) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 14832853147)) (node (node (lf 7969822186296669536392) (lf 141304358887647) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105564995961000) (lf 102264782405656) (lf 105564995961000) (lf 105564995961000)) (lf 963883583378350274) (lf 69825364418591)) (node (node (lf 10671579287) (lf 3211543) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703145) (lf 1572928) (lf 106115288703145) (lf 106115288703145)) (lf 5436448837) (lf 59930162520101)) (node (node (lf 99517413531813) (lf 3309885) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557138589) (lf 2031736) (lf 106115557138589) (lf 106115557138589)) (lf 51132995510293) (lf 1117020815994978472)))) (node (node (node (node (lf 145138219417609) (lf 129758144315562) (lf 145138219417609) (lf 145138219417609)) (node (lf 15503532199) (lf 3227975) (lf 15503532199) (lf 15503532199)) (lf 11732417495893935505438) (lf 1540282755446259734)) (node (node (lf 47830836387863) (lf 140754200363192) (lf 47830836387863) (lf 47830836387863)) (node (lf 90673421238059478307651620) (lf 3457387) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 46734143692867) (lf 68725987057741)) (node (node (lf 120409073868947) (lf 1157564759124213952) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 119858042454056) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 119311039013063) (lf 9371954918371161194654)) (node (node (lf 123705863954589) (lf 3326241) (lf 123705863954589) (lf 123705863954589)) (node (lf 94902964506261946789871642) (lf 128657088397396) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 6376005711) (lf 57731273482311))) (node (node (node (lf 148439304618014) (lf 139104127639757) (lf 148439304618014) (lf 148439304618014)) (node (lf 89464347826477860678565896) (lf 3375445) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 17114325151) (lf 119311441666201)) (node (node (lf 31338296188951) (lf 2072701) (lf 31338296188951) (lf 31338296188951)) (node (lf 7449485359) (lf 3539315) (lf 7449485359) (lf 7449485359)) (lf 125907840344261) (lf 139103322218709)) (node (node (lf 85837127663781805736280084) (lf 3547567) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12752191654) (lf 125356405981236) (lf 12752191654) (lf 12752191654)) (lf 8560262138234951729288) (lf 123710025113761)) (node (node (lf 3422855203) (lf 3195179) (lf 3422855203) (lf 3422855203)) (node (lf 35738222026805) (lf 126458467762266) (lf 35738222026805) (lf 35738222026805)) (lf 16040714439) (lf 130857387475110))) (node (node (node (lf 10403111059) (lf 69826438291535) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034123400) (lf 3178845) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 9150593986187843141784)) (node (node (lf 119307280507017) (lf 139104060407996) (lf 119307280507017) (lf 119307280507017)) (node (lf 16040583343) (lf 3473789) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 53332690034719)) (node (node (lf 6375612447) (lf 3260687) (lf 6375612447) (lf 6375612447)) (node (lf 11511056563710483300376) (lf 1523770) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 120410416439491) (lf 6778806339)) (node (node (lf 29140078370853) (lf 3424565) (lf 29140078370853) (lf 29140078370853)) (node (lf 95507501207548606221221916) (lf 136354743648356) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 123159329734856) (lf 128108608659625))) (node (node (node (lf 86321931657363) (lf 1144045712428351662) (lf 86321931657363) (lf 86321931657363)) (node (lf 129205167055019) (lf 3342691) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 122610245001371)) (node (node (lf 50029725442067) (lf 140754603065534) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557187603) (lf 117657945423896) (lf 3557187603) (lf 3557187603)) (lf 1646665) (lf 123710025195727)) (node (node (lf 14966579351) (lf 3375385) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280873) (lf 116561655005256) (lf 136901614280873) (lf 136901614280873)) (lf 7315497029) (lf 59930162274341)) (node (node (lf 810742502202319010) (lf 3350935) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 139100905971885) (lf 139654620758136) (lf 139100905971885) (lf 139100905971885)) (lf 1531274456545656852) (lf 59930565173323)))) (node (node (node (node (lf 11275534473) (lf 59930565189709) (lf 11275534473) (lf 11275534473)) (node (lf 15503581351) (lf 3424585) (lf 15503581351) (lf 15503581351)) (lf 140200686117051) (lf 122610110881943)) (node (node (lf 87421443301523) (lf 1153058409375531192) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906218155) (lf 3309933) (lf 15906218155) (lf 15906218155)) (lf 46734412161093) (lf 105180088500219139439820828)) (node (node (lf 981886983952621714) (lf 3187075) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447573) (lf 128654135607336) (lf 103916265447573) (lf 103916265447573)) (lf 119310502125705) (lf 1843297)) (node (node (lf 106113677893785) (lf 3227941) (lf 106113677893785) (lf 106113677893785)) (node (lf 94905178115550791936065562) (lf 139652204838996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7449731147) (lf 13208364209916567371846))) (node (node (node (lf 13825851550) (lf 1135037413930598604) (lf 13825851550) (lf 13825851550)) (node (lf 128104984289447) (lf 3490133) (lf 128104984289447) (lf 128104984289447)) (lf 35738356260897) (lf 123709622493337)) (node (node (lf 10330428900450345598996) (lf 1711436586065559612) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4228243495) (lf 3424633) (lf 4228243495) (lf 4228243495)) (lf 1026932878649893058) (lf 139103053717709)) (node (node (lf 14832345243) (lf 3227913) (lf 14832345243) (lf 14832345243)) (node (lf 12752044182) (lf 136351522422836) (lf 12752044182) (lf 12752044182)) (lf 58829040083011) (lf 141302345474257)) (node (node (lf 6644129827) (lf 3391789) (lf 6644129827) (lf 6644129827)) (node (lf 33539064504365) (lf 138553095848026) (lf 33539064504365) (lf 33539064504365)) (lf 53331750412365) (lf 57731273498665))) (node (node (node (lf 15944596496403) (lf 13503584176538181550126) (lf 15944596496403) (lf 15944596496403)) (node (lf 58827831877675) (lf 3162463) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171361) (lf 12765570287955624935450)) (node (node (lf 119307817394325) (lf 69827243663423) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737416622121) (lf 3383707) (lf 35737416622121) (lf 35737416622121)) (lf 113812943986883) (lf 69825498701903)) (node (node (lf 4228112407) (lf 3522835) (lf 4228112407) (lf 4228112407)) (node (lf 12416622745) (lf 109964048269376) (lf 12416622745) (lf 12416622745)) (lf 981897982156300482) (lf 6913024035)) (node (node (lf 10773132750418941878306) (lf 3178809) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 106115557187741) (lf 1884262) (lf 106115557187741) (lf 106115557187741)) (lf 1745043) (lf 136904835899593))) (node (node (node (lf 117110136283283) (lf 203417839222834) (lf 117110136283283) (lf 117110136283283)) (node (lf 1053944579064430763) (lf 3457381) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 53332555817045)) (node (node (lf 50031738707987) (lf 141304359002361) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 126454038577176) (lf 1482805) (lf 1482805)) (lf 57729796874311) (lf 140202833862871)) (node (node (lf 35736342749209) (lf 3522841) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184537) (lf 125357748158536) (lf 136902151184537) (lf 136902151184537)) (lf 14832738507) (lf 13134568226422339960868)) (node (node (lf 1368103) (lf 3506497) (lf 1368103) (lf 1368103)) (lf 9298023808194401697948) (lf 14832803989) (lf 61030076604459))))) (node (node (node (node (node (lf 141841429446674) (lf 131407546245323) (lf 141841429446674) (lf 141841429446674)) (node (lf 1324083581899038754) (lf 3490115) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356244527) (lf 1761367)) (node (node (lf 810733705035423890) (lf 206716307046456) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7315234859) (lf 3424615) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 68725718605909)) (node (node (lf 120407194837147) (lf 141304358772929) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 139648178307096) (lf 33538661834773) (lf 33538661834773)) (lf 12101532526851584983048) (lf 140202699612375)) (node (node (lf 53330676293661) (lf 3490077) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399019) (lf 138551887888456) (lf 34638710399019) (lf 34638710399019)) (lf 14832738501) (lf 129757943210180))) (node (node (node (lf 147339658756124) (lf 68726792429613) (lf 147339658756124) (lf 147339658756124)) (node (lf 26940786647049) (lf 3244363) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117023) (lf 999917878962077846)) (node (node (lf 14429642899) (lf 8523833451) (lf 14429642899) (lf 14429642899)) (node (lf 15906218149) (lf 3309935) (lf 15906218149) (lf 15906218149)) (lf 11953940561512800755778) (lf 123709890977949)) (node (node (lf 6241361947) (lf 3260675) (lf 6241361947) (lf 6241361947)) (node (lf 101167217803412) (lf 102266661453876) (lf 101167217803412) (lf 101167217803412)) (lf 119310502109321) (lf 1585320401457348640)) (node (node (lf 1008894837821505688) (lf 3375401) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 105015911211163) (lf 128657222615126) (lf 105015911211163) (lf 105015911211163)) (lf 14027448519) (lf 131407277777063))) (node (node (node (lf 1812127763) (lf 1135037413527748780) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160357) (lf 3473751) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779568160) (lf 123709622395033)) (node (node (lf 84122774184073) (lf 141304224653501) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819243183) (lf 3187075) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 9298167940976811278492)) (node (node (lf 14832345237) (lf 3244301) (lf 14832345237) (lf 14832345237)) (node (lf 31339638497305) (lf 116560715481146) (lf 31339638497305) (lf 31339638497305)) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 93469629776035) (lf 3244337) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738221977645) (lf 1835104) (lf 35738221977645) (lf 35738221977645)) (lf 114912858317001) (lf 66527500738601))) (node (node (node (lf 29139004497941) (lf 140203773485231) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816082665643) (lf 3408225) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695649) (lf 14967087323)) (node (node (lf 6789122479188201341064) (lf 1720444884831944766) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751766697) (lf 3539327) (lf 106114751766697) (lf 106114751766697)) (lf 127007486173379) (lf 69825364451407)) (node (node (lf 10805829783) (lf 3293461) (lf 10805829783) (lf 10805829783)) (node (lf 12416524441) (lf 125357211287616) (lf 12416524441) (lf 12416524441)) (lf 5167996997) (lf 59930430972003)) (node (node (lf 99517413499043) (lf 3440955) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021037) (lf 136355146301546) (lf 139100906021037) (lf 139100906021037)) (lf 1794195) (lf 1117020816129425576)))) (node (node (node (node (lf 13020446866) (lf 130857723322570) (lf 13020446866) (lf 13020446866)) (node (lf 127004935774371) (lf 3342661) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956063) (lf 188022797295638)) (node (node (lf 954862087519273109) (lf 141303956054201) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094009381) (lf 3359083) (lf 4094009381) (lf 4094009381)) (lf 1630403) (lf 53332555767885)) (node (node (lf 102815008776339) (lf 141303956119745) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 109962437656616) (lf 33538661720085) (lf 33538661720085)) (lf 119310502125765) (lf 140202699579551)) (node (node (lf 10625756967207516225564) (lf 3211553) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 34638576115755) (lf 123159530176596) (lf 34638576115755) (lf 34638576115755)) (lf 1695823) (lf 1062977070777794724))) (node (node (node (lf 13691617436) (lf 139104127639781) (lf 13691617436) (lf 13691617436)) (node (lf 89464347826477860678582308) (lf 3178833) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866543) (lf 136904298930391)) (node (node (lf 18143619768341) (lf 8255266875) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288719403) (lf 3424627) (lf 3288719403) (lf 3288719403)) (lf 125907840311491) (lf 139103053766861)) (node (node (lf 4093878293) (lf 3449251) (lf 4093878293) (lf 4093878293)) (node (lf 12819308695) (lf 117659824472116) (lf 12819308695) (lf 12819308695)) (lf 8560262142083443769540) (lf 141302345490653)) (node (node (lf 1335331) (lf 3506473) (lf 1335331) (lf 1335331)) (node (lf 103366643761306) (lf 139652339056726) (lf 103366643761306) (lf 103366643761306)) (lf 14966972619) (lf 130857454854310))) (node (node (node (lf 10134659219) (lf 61030076833839) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123428) (lf 3391835) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421881) (lf 8265118743802991411352)) (node (node (lf 101715631349911) (lf 140754468831420) (lf 101715631349911) (lf 101715631349911)) (node (lf 16040452267) (lf 3391869) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 53332690034775)) (node (node (lf 2214846491) (lf 3162383) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023593) (lf 125356808634426) (lf 66524816023593) (lf 66524816023593)) (lf 120410282221763) (lf 9445746396616225063072)) (node (node (lf 55528088969251) (lf 3309875) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311901) (lf 126459138850916) (lf 68723839311901) (lf 68723839311901)) (lf 114912791199944) (lf 13282196222757233557544))) (node (node (node (lf 10182836931263069331474) (lf 1144045712696983726) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 129205167038635) (lf 3228003) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 121510733373595)) (node (node (lf 7969822190145161576584) (lf 141304358887615) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105564995944616) (lf 105563317338136) (lf 105564995944616) (lf 105564995944616)) (lf 1035941177416278210) (lf 105784551419033653416149022)) (node (node (lf 12819095707) (lf 3227927) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 136352327729216) (lf 106115288703129) (lf 106115288703129)) (lf 6241787981) (lf 55531981545509)) (node (node (lf 125905692598437) (lf 3162431) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472885) (lf 2064508) (lf 139101174472885) (lf 139101174472885)) (lf 186923151433796) (lf 1925227)))) (node (node (node (node (lf 145140366901257) (lf 130857655943338) (lf 145140366901257) (lf 145140366901257)) (node (lf 11745419427) (lf 3342663) (lf 11745419427) (lf 11745419427)) (lf 12953575611) (lf 14967054551)) (node (node (lf 47830836371475) (lf 140754200232120) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879686315) (lf 3178861) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 68725987057693)) (node (node (lf 837756402579759250) (lf 1157564758855778496) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 123156577386536) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128107132035271) (lf 9371954918371161129118)) (node (node (lf 106113677910169) (lf 3391779) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665770) (lf 1736788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7449747535) (lf 61029942616135))) (node (node (node (lf 1433759) (lf 139104127639725) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 3391829) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751483038) (lf 136903762043033)) (node (node (lf 18143619751945) (lf 68726792364093) (lf 18143619751945) (lf 18143619751945)) (node (lf 3154468903) (lf 3252619) (lf 3154468903) (lf 3154468903)) (lf 125908377215173) (lf 123709890928797)) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (node (lf 12752191638) (lf 126455917625396) (lf 12752191638) (lf 12752191638)) (lf 8560262142083443769480) (lf 141302345490593)) (node (node (lf 6644080675) (lf 3244331) (lf 6644080675) (lf 6644080675)) (node (lf 35738222026797) (lf 128657491050586) (lf 35738222026797) (lf 35738222026797)) (lf 16040845519) (lf 1908841))) (node (node (node (lf 1237139) (lf 69826438291503) (lf 1237139) (lf 1237139)) (node (lf 8560118009301034107016) (lf 3195229) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 1794139)) (node (node (lf 119309428007063) (lf 1153060608667254972) (lf 119309428007063) (lf 119309428007063)) (node (lf 8781505959783715651750) (lf 3506557) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12027664488512367419458) (lf 53332690001999)) (node (node (lf 2080595991) (lf 3293455) (lf 2080595991) (lf 2080595991)) (node (lf 11511308769138242289688) (lf 136351925076026) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 129206509461699) (lf 6778806307)) (node (node (lf 55528357437477) (lf 3473717) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714830349899919622172) (lf 138553766936676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1761493) (lf 136904835915977))) (node (node (node (lf 99516071190675) (lf 1007715) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167022243) (lf 3375461) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 14698504347)) (node (node (lf 50031738724379) (lf 140754602934462) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 119856968712216) (lf 3959840803) (lf 3959840803)) (lf 44535120453701) (lf 140202833862875)) (node (node (lf 14966841503) (lf 3408153) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280857) (lf 117661166649416) (lf 136901614280857) (lf 136901614280857)) (lf 7315628109) (lf 13134568226422340206660)) (node (node (lf 1026915284316102818) (lf 3408193) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 139100905971869) (lf 139654889193596) (lf 139100905971869) (lf 139100905971869)) (lf 14564368581) (lf 59930565173291)))) (node (node (node (node (lf 13423018121) (lf 59930565189677) (lf 13423018121) (lf 13423018121)) (node (lf 1035923583082487970) (lf 3457353) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 12953575599) (lf 14967038151)) (node (node (lf 10268893331) (lf 8523849851) (lf 10268893331) (lf 10268893331)) (node (lf 11879686309) (lf 3342701) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 105181121531399715726917660)) (node (node (lf 1286173) (lf 3195139) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 1376296) (lf 101716973625493) (lf 101716973625493)) (lf 128106595147913) (lf 53332690051105)) (node (node (lf 123705863938201) (lf 3309861) (lf 123705863938201) (lf 123705863938201)) (node (lf 94905178124557991190806554) (lf 119861129461846) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6375989319) (lf 13208364209916567371814))) (node (node (node (lf 1204243) (lf 1135037413930598572) (lf 1204243) (lf 1204243)) (node (lf 128105521160359) (lf 3539285) (lf 128105521160359) (lf 128105521160359)) (lf 35738356228129) (lf 136903762026697)) (node (node (lf 10330428896601853558792) (lf 14020088513050138345532) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7449468967) (lf 3449251) (lf 7449468967) (lf 7449468967)) (lf 1026937276696404162) (lf 139103053717661)) (node (node (lf 10805813397) (lf 3293449) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (lf 58829979623499) (lf 141302345474209)) (node (node (lf 87650737709102135901454371) (lf 3457325) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504349) (lf 139652607492186) (lf 33539064504349) (lf 33539064504349)) (lf 53331750412361) (lf 66527500755017))) (node (node (node (lf 29138736029715) (lf 140203773485287) (lf 29138736029715) (lf 29138736029715)) (node (lf 58827831894059) (lf 3277151) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728441) (lf 12765696389844770185242)) (node (node (lf 101715094446217) (lf 69827243532351) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416605737) (lf 3408255) (lf 35737416605737) (lf 35737416605737)) (lf 127007083520195) (lf 69825498701855)) (node (node (lf 6375596055) (lf 3178773) (lf 6375596055) (lf 6375596055)) (node (lf 16711622837) (lf 116561118134336) (lf 16711622837) (lf 16711622837)) (lf 1053955576194228418) (lf 7181459523)) (node (node (lf 10773348923201055662114) (lf 3211577) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 139101174472891) (lf 136354877866086) (lf 139101174472891) (lf 139101174472891)) (lf 1794263) (lf 136904835899561))) (node (node (node (lf 99516339658901) (lf 2039929) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053944579064422562) (lf 3506533) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033746499) (lf 53332555817037)) (node (node (lf 10404224882845128286226) (lf 141304359002337) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286643) (lf 128653061865496) (lf 33538930286643) (lf 33538930286643)) (lf 44535120453641) (lf 123710025162911)) (node (node (lf 53328528793625) (lf 3162395) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614182553) (lf 126457259802696) (lf 136901614182553) (lf 136901614182553)) (lf 15906480331) (lf 130307766132933)) (node (node (lf 25841275035683) (lf 3522881) (lf 25841275035683) (lf 25841275035683)) (lf 9298023808194401632412) (lf 14295802005) (lf 109412288176133265261609034))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x38563e284a10eed384e6e287769c2333443bb491d892614ca48dc91d1235383e267860a9c1b38245614e0b95ae382666a85f09c0f2b4c497c92f157a2212702c42308e5380e1e588bc9c0301ac1894dff894237f63bb8a7d0bdd37ee01a885912ae2984553426184ba098432f865b01ee03f46fcc5430a7e3072511cac714450ff6244857b09810fee1fe802907f537de0e08331064d37d61b08df3842a095266dc3f319b537c62c285810f0d37be1b083349bd337a46f6c6b9107223326f4cd031bd137ae0d086bb0e9137a646688cf0d76336a6f3cc5d0ab9379647988f7084e31ca422c58b005e1aec4224de38b0e12ea6f0c587098137566ea8bd29bbf376c41c883b186e00bc6eec3f311a1376e46688cf07e230da6ecc3471baf004c0614dd597061f2458f4dd382ce05cc2384c378d6230da6e8c42311ed373e1bc81a301dd37361f783249b1f138c3d649d39b1e274a6e5c1fd0461372645488e69b8f0d144424dc598b222026e1c405066d370655d88809b7f07041914dbd841a0ce26ddcae11b73348c4404a1f9552287a661c849198622026dbcac1110136d637d8db389c2189a6d8c8190f0d36be10d83389b5b1b3c3934dab8d6a36a625b86049b4f332c55d4da5854a00ba6d1c36b112d36861bb88969b3f0ddc44a4d9d83fa0ce26cdc9371482182a6ccc33f1129365e45c8d95997e2b326c9c6371131364649b8adb1a85363e56889a89b1b1b646a18d8b9936182a6c4cabf1489361e625860a9b0b2b745204d83990a29da4f8c035082a255455289f09b0307f43d14d7f8b9216326bec3f5119d35ee267879c9a5b25ac563898c8b2b16546964a5d958e29726bcc2e508d535de1ec832292b3298c495c035125625626bac4051a8535ce1e083989ae31b3c32f4d6f934e08c26b6c4051a1528de51b8ad114cd35ae42a88e29ad30d7c44c4d6787ca23526b2c1150761358e1f788d0936324d44d849ab957e26aa6b0ccbf14ed357e0bb82d1086d35766a888bc9ab733446404d59896e1e1a6abc7c11111355620b83aa9aa7108c6734d51981627526a7cc0b147135363a8879c9a971d443d04d49882e0cda6a3c2150f5d351621683aa9a871b644734d418e1a34fe43488f29a7b13943d64d3b997e299269cc2d1007934de4978a68926728f445e893315ad30fe61f8ada9a6b0d7c44b4d339a5227da698c1fd191934be36e872b1a5b165c4714d2b86e2225a694cad113a529e65688a789a4f2b0c4bdca6d12f5349642587a49a4724bc55e497f958e25fa690cabd157e27e268fc7e31991347647385a311c9346e37e88f69a3300d4080895113032b244c04d1788be0eaa68ac60b0b42238a689c3ef06b211ba688c6f50ab219e2687c3e50755343625c802e9a170d7c19b4d09877622f24d6c9d7046224c649889ac9a0f21f44e88add155534161ef83aa9a0720ec0174d018fb233fe1bd889499fb22f467dcabb19f32b44567492d925a2b3c45e4cf7921e224a67accbf13a133ce315889899e318ac44b4c5f8462317c56d4cef86e22252676c633112533ae20e8c1499d31b4c4734ce786b20cda649cc93046133960f8832299c70f944674ce199be0c424edc93513b5337e4e9892d19bb2aec4424cdb87e200ba66cc35b0671335e2f98cd5926628f2669c90b112d33462f98a7d94fa2aa451d4ccf947a333653689d899972b4451b4cc986ea2262663cc4f13ad33160f8824e99872394660cab9197f2b7456d4cbd8f3a32ee6428ab8997331644434cb78d0222f265ac4cd0f3932ce56d893715722212658cab7134532be4858cad86ca2252655c39713c724dc4f14ca992022332653c365112d324e64989ac994b1f444494a2192662882651c82f119d328631f8892993f135430585a30f3932764758c9b948a2afc5704c9989ca1ec264bc953142b2adc50a4c958eb221f2370c6e109aa182a649c9311582221a648c9371572221a647c88718af315c4e94c8d86be0ce2645c90119130fbc46749b9954a26e2643c2f107820c42642cadd1505320e2c3802e990312843bd4c7f8ea21de263ec1490d8e15f42c5881498f7240c324889698f30ca463bc3ed07d600ba62ec57d18b931d63c587890b1212ea639c5b518cd31c643585b5007931be13b881698db083c3ec87b098d71d4c40d87fe98d32b34547cadd151d319e16a803c98cb1d4c4024c6383fa071a630c2710761317e56e89a698bb15fc4664c5b886210bc01e4c5994f2315e5688aba95132aa45444c119822001a62ac05b0be1314e0e4878c98a3126c3bb4c4f926229f2626c4a10bdd312e61f8a409893133c5bd4c47901223b44674c458e161c2401e4c43923e001a620c92d146e17c261fc937146930f63c687870fbe07d260dc00703b6306a61dc5e7187317940074c378d5e00ba61ac3e9182d30ce1f483e7005d30c64088817055230be2bf802e985b043460b4c2b90ce30a6432803c984f2544612c027184724844a24c21923a019448dc91b000d307e2ad8814983b001c60dc02712362b1c4a14c19929e2b1c5174c17906e20d40174c1587b20eaa609c3cb1175304601a891f15922542607c9510069303645c8c0b925e2b4a604caab15ba2ae2603c489101d30161b380ee980717842f1800e9803083c3d84bff842a1ec25fec1e3064d2fee5f68bd30f722f725fcc139005d) (ReplayFast.packedGroup 6 0x3cba7edc7df11313f6631788969faf078c0f6827a9fab0a5c1754fd383120d0c2234fd182921b2c7e7c02d08053f3600d80ee9f97171c2984c9589d61ed2556cad1155a32527e4c559101d3f1e2ac8861101d3f162ac85b8952b2aa454a4acf959e22127e1c01b01e13f0640487889f7f32cc79149d5957e27527d7ca650e4d2a465688a9092a304dc2374945913e3ecc428803512a22b244a28faf104620840134fbd896a1e3a7ddc831101e15ec3c34acf959e2aea7dcc17107553ede13783a8929f253c01a4fb5853a09ea758c4cf1d613ece34b8fb187a622f27d7c8bb11720f4c1e88695004d3eb636f88e69f57019c1e983129f5304c41894fa783860ea24a5c02714c2252a7d2c6e30c153e8e40c878c9f431a045c64f9f99f2290a7cec89f1175247e48f8006941b29845064c23804e308c4e24a0b956e282a7cdc3df119d3e663f1864b1139291655f8a450c1d3e5e3f188949f2b014409c808c9f27070c0fc4f918036039a7c7c1c507513e3600d864b01dd3e2e451868111712b3e5688acf11753e2632588989f0f0a641d44f859cf222027c1c5cd0e8d3e063f1863311353dfe42588e29833170c60c80349e0b1b4c7824f7d84ee0ea27bdc7e311313de625687869eef059409b81a69eeb1f7c44a4e7995722b7473c4f7386c20f646724f71896a1e1a7b7c09106753db61d883a9027630c241fc82f102120f641e802d107d28465638a109ed7085419a4f6984360cf27b3c02b005221027b2cc5d005d3d8e27187b09ec31efc26788811d02184a788cad314d21a5c78888bc9ebf1bb44734f5d90f221ec78788e49cfb0ea41d7842b1cf93d6e2158c7299c321e46704f598d7e1af40174f578d721aec0174f558dae1cac2c9860a9ea7117c22983349ea300ac01683f89e9f05dc21b4cbb8f72220c65d87a09e9b0c9c191814501113d2e2108f4981420cda7a3cb5307762daa6ffc7511bfd3d16556887c9e8713dc3914f4189422de279fc1e50f113cf621988f49e772d1c6268b44998f07646638eac9e731c3c79bc43511ed3cd633c84910abd3cce3a8875317b5253e563894e9e630da444a4cc7998e0c42797c4890abd3cb65dd863f16f1360e3ce8d830eed3a2643e8e890c15389e47d88f3083a24624a1c02710b2250c550cac7154129067138a409e570bc41884f298bde29f43bd4f2791fa23ca792c8a1103622e2791c89f1ca13c8644f88b89e3f0c7c3c54f1d9a9e17ba51ccabf14713c6e42f88f29e33302c3bc4a7b957e29ea78bca4914da2b944714f15865e225a4bccabf12f13c3e7878ae29e27241444b4eab8ea21ef47554a1d957e2872788c12b0e4d3c3e544879c9e1b229c4724f0b90922042784c37908d53c1e02a83aa9e0b22a477e4f03899e3c06305879d19232a245234a8399222a0a77fccc111c52b6e56d88e69dfb36ec4714efb9d3a238a77ccad3157e29143054ef79a46222277accfb11053bce424880e9de3101419a4eef8fa21eba776c8811dd7369c2f74ccd83e21f543c54a3d947a33341894ee9892617ba773c40b11c93b96004800d0bd13b8e3a987789dc31f543c3495392a600d276fcc0d11013b762678610997b32f44404edb99f6220276cc03512aa2a9476bc97101312b6e6488ada9a7734ec3934abd83121c9c55e88889dab24046e84a6b94da29aa769c6cf1a6d31a663488009da333ec4614ecf9d861c9a766c36508e53b2e1d988bc9d9322941e088bc9a1322946844ec78f7e2202762c42d11e93b0e6c28a649d83020c0784ebf9b2a22f275ecd9511c53aee1e58eb98e4e22f475bccf914cd3ad644c836512293ace1b580ee9d631d643ce4eaf81e6197a21ec43d0e4d3ab60ec8c7e9d5707643bd4ea98c6e3682753c8190eed325e64b80349d4b13943eb86330a6d3a8e31988989d4306243934e9f80d60c5274ecae1150f2afc5434e9b83b20c446638c809d332b9466a85ee9d2f028c74ac36301dd3a4e0358e0d110d3a4605180ee9d1f0d444424e8d898a366a745c42311e93a265218ad115593a1e26784a11897182c62585ee9a6f0d440c488850e4e2af669b8abc9c130c5470489d89d0b361c2f84e8383b20c62740cd85157139fe3e588869cfb016408c493781de24dc0488e789cf703a419780f09cf329043074e778c1e101473ac0911a1539ce1b48df29ce313142994e6f880a239a736c369067137163e28dc5190139ae1d988d49cd30dd444a4e6782fe1caa732cabb110d398e6e287789cc331643bc4c0990fa30244434e5f84361ed272ec21b0f61396e35288d09cb3210446a4e57881633a272accdf063127fe1a88886926b24d44ff4e5390961e72728c6d911c5393e34885f11c9b353c4604c0b981629ea725c35f064539263dc88809c8f133c3d04e458f6e2202721c84b0f3d39061ac84749c7f086c0e34e3d893e1dda71dc497098e141a71cc8a1103622ea71bc753103a128c3bb4e3580b60c9a719c8fd1199310e42487ac923f2b2448f49219242126c6214e31830e309e61380349c5f1b3439349a3851e0a242264925806a254c49289a3040d38b640288010ad61512715c067062538a603585f29c4f24dc55c88809c4b21240fe879e9c470d1417883b5062138860e4881918fd387e10a833c9c3b250c0134e1b8696221270cc3cb068a381c45e4c0d981a2af270bc06b0be1)) (q (ReplayFast.packedGroup 6 0x412c5c88b8b15e6076430583151492168402f902f8eaa40ba825d04700d60c540ec8bc11766412633e85f0a08f2be481d8af6a01b40745fa8bd9179a2c945ad900d173a2efc5a081d9110222c433e834905e22aec7768ccb1a52281c52484a3093617c4188865f0eae010c0919045877a3072814d01f20522e645e48b2117aa2eec5ab8bf317562cf433e82f119ea2dbc81e904395c22b7c5728a39139a281c53585f10eaa1d5c32f87270086048c0359041923603ec81fc98d031540f667a82f10cfa076447388e3082610448108347207629a45338a391b12273450385f10c161d543ab865f00861684608503b8cfa1c8c3938595129226440c58121025240e632f85f114722942810c8e7207229a453389d5140e4084795503991ce104420982f10e461c9c2ca817b181e11bc51283b319b63cac2b189d11402270432d87550ea6151a67ac40b155633d44735029a03e40a45a68b4716162d3c5a58b490f8e19f44408f0515762ae45618ccb140e361465f8a6b0be2197c32d860f11ce1c8c3938129008640de0ab80ff0b220b0481ac981181d40a68149031163d40ce33e8abb1586332c5038a4914d617c432f865b0eaa1d5c39180430b223042818c349165a2ccc59a8b310f8e19f44408f0515762ae45618ccb140e361465f8a6b0cbe239c07d8411205940a6811888515762ae45618ccb140e361465f8a6b11ce238c2098411205a0bc48148b1716322c445898b150c1619f432d860f149216842f785f108f60104817c757182140b65968b3316622cbc33e860b0be21c9c32f860f0b4204a402180af181e25840375029910a2ae465f88e70822104c4718ac314d6361455d8a0705e240a45c88bc117462ecc305867d1492196c2d0872309061fe42b2902b981e28942a35029910a2aec69482f1157232fc473841108262b0c5358d85158224c43e381d906220ecc1df83bd08de11b40bd82d9045e07f419d80912052183c5c55029a04e183c5d050278e4e34bc3478c26a047408c812d025069e0d145845025961a0d245945023910a2aec55c8d29140e32fc473840b16be2c345948b6516ce2d8c17881d9062219f4810c3890cbd2aae1da8aaaa03f22ac4548b4aa03b407480f8bb10dc62e8280fc6d30db22e7a80ecbcd175e1b3c5df501b97921a045dd50198e1a405e387803ca02b16a42d98536a02709dc7b65011810a0fb4192500f86a6004c11a500d97b21f1c592500b82d6069a804c4b90f19401e16782d3038d401610c87b4a00700ec2d78817153209e2800c8a511422d4a7ffc5a90ba53ff62d984f29ff7228c4508bb69c871d647214ff9963a2f1457f8b6b03120d342234ff79fee2fac40d8bd89fef2fac7f98bd89feb3ccc40d87769fe71d4c3bb4ff197ca206c5e94fef8b6e21d438ac0370e311c4638a80390e213fb6452889f16b53fae0ba80aa9fb312cc2984f45969a2d0c7508aec94e337a45388f4511713f5605383369e8b22ec1e08b330d022cc26f4c8a3114a2d2a682c2e905460a5c4084ab580122ad2663c7af0f6a146c3f64add901e2a644234ad1801e071419a4a73838629ca565c36b15d52b260ec8c86958f203c54c88470b12162c3024abf86d62bea55bcd891c1d2ad603e8ab3864e0c9415281f694e329c45a588a311712ac631f8aaf8fae2262555c2f1068207641884aa98c7e2a963ee88989533203c14e881694eb06241a6844c94e70a640fa4a71969a1a045a54a6f83ae31fa536c7bd198d29864868de894af240c7ec4a53882e34124fac2c31fa9009e4fa8026800f27d4003499593ea26524b9c9f512e525064fa894092d327d44b4403594c200d2515ca611455264e5308992927f298449f496794c2259a4decaa513792526552894892532a944944927954a249a514caa51451272655289c893372adc4cd4923956e248a4cecab7133925be55b896e92c72adc4b1493d956e24f2527cac9153129365648a56944b2b2451249b5959226d24b0cac912c127be56389ee93672b1c4d949a1958e26824b5cac712d5273655f89cc94932b447a2499795a2265a4aecad112b9256e568895a940f2b4452749e595a227924e0cadd1381280656e8a4c852b280414a49579402255a0b1ca0102c50136500804c93d328044f4497d940225f24c5ca6d131504d65368134929b29b44a64a0594da294a501ca6d149112165548484930f2aa44c341bf955206fa459cacb116521f655a887c939f2acc43e49cd955e21f24e0caab10f926fe558887c8ec729d43b149bd94e21d8a4cdca6f0ec526665398762890b28142424997940612124c5ca0709090bee4e682fa9313273c17d429593820a524c3c9bf052925764de8294837f26640df495b932e06fa4abc99b037d058e4c5816292ab26240b14135930e04d2026c95d009925364ad804c806b255c01a494992aa00d2013c94d004d251e4a380269253252401340079252001a493c927000d248e49180069fd31edc3e08b1f03e21efc5c184b70f15098645782609d371f2474d4d838ea2360a6ffc7bb1bfd3f9e4428bc89d270d2c7494cbb8ea232ea692c7591a493e661bf8f989ec71f4c7b14cff8fbe33fa7c6c37f1f193f961b18f4a9d5b1ef47564deb921a37aa7f1c89f18253f8644f88e498d722846354fdf8fba3a8a7c9c2991f253e6e4858f9a9fbb0dc46bb4f2f8af6) (ReplayFast.packedGroup 6 0x151c16d81d7130d41fe3a88753166e217c59c4acb8be217bc05784a115d62cac3258acb112d41ce33e82f120ba2c8c793907b139e3354839507b8ea21d4c58d885f163941ce2f885ef00d612845748b0f20df192c6d1503197962c5c5998f2705e240b6811887d13b62aac2118b64a0471d443a9902ca01b40748379065204640344738ae115be2b9451c8d891a4629ac839907b20fe4204305860f20e22c448188b98a0e3281c33e85f10cb617bc3938129008211fc2b384a120e142065d59031162541fe5ea9031163141c682c9071161241f61788a48a0f72c545dd9031a0622212839cb17179240c47f3506fa03a2d345a38b5b169e2c9c5a58b490cfa407c473907315c2332c5038d891e7617bc2f8865f0cb613d424d806d00ca41da811d01d20ca408c5ce8b9116222e345c58b2d1736239c0ec8cf505e22b8456f8b5f14f636244e68a070ea21d543ab8753172a41a433d90558cbe196c07e8923144e127c3055023a0ca40748118ba3175e2c4c5cf8b2f1742239c0ec867d20aa2b7a829c37d112d408e8329023177e2ec45d98b1516622ef447381d919ea0bc45708adf209e2d8c51c89cd067e0d1c3a98af7176e41a444b867b0c963d042f75023a0462f0459a8bd90cfa0bc44738ae115be2b9451c8d89139a281c53585ef0be2182c240865b0e46159c27b806520dd408e8118b4116122ccc473867d15c22b7c5728a391b12281c53585ef0be2182c307865b0e4e1284251849b0252010482c5023a046239c5e6905d1649408e1788ae115be28e46c489cd140e182c811867d0cb6166482b502397962c5c0ec90528167408c47b901d01662d345a38b5b169e2c9c5a58b490cfa407c8398ccb140e3cec2f785f10cbe196c27a849b00da019483b8a031b0a2b9453288e711c61c9c0a9859d058241e681a80fea0ef182c307907102ae292407f82f320eb248c4c15073968e2d345a5901f0cfa290c5338adf0c16183c391872711ce238c2c98151058224ac4a48a33130a183432f8a5114723cec2f784f50946170a306c151008e048407f42d981ee03ec5218a670e461c9c0bd85650b22062c696898d131e183423784731446253c612847f07660b642a3825f130f207c4c3506d86d62252059d065203a02cc5a08b2d16122ccc59a8b31165e19f48368ccb140e17bc32f865b0942128c24d80fb01ee03f482c860b14062b9447388e308220e442ce8c0f14921d5c48f505994f216648388a4905ee248c82c8a27128e1ef42a3881f14dd41c63a8875720b141b65978a4315be183c4738091081641845945065915622c45df40b385e240740598b9d17222c445c58b9b19ea07645af8b8d20ca29e45038a490ea21d543ab8753172a41a433d865f0cb603ec07e891f1246289c24f860b14062b9447388e308221674607449f8b3241642a387c9093e15ac3be5069919a23446ccc3f3182d02ce178901d1b322c645e08bd917462ecc33e80b31996281c52485ef0be2197c32d847d00d6019407d856720da182c834906f8b3228462538a091422246c3ae84d8a0db280c6c28ae514ca239c835c411081640ea834c60b0c1e166427b872314ca32fc473902188223b62059c67d1352290c5338adf0c1e1c9c473809102f60544208840b16ce40ec1b28473068e02cc44a833b05b21edc0fe82329b330bc480e8bb920422c5c592867d20d2332c52485ef0ea212843b78b1b161e413c3eb8d98a0d32c4c5218adf0c1e239c048840b20c22c32833ca4915bd40860ec901d204241745e68bcb19ea2d9482990659486183c048906186ca0cda829c2f114f2332c6948a490ea21d543ab8bc320c20cfc44a87b70fae2dec2509052a0c72064466506185e20c54795806d00ca0ecc1de892311a2251c33d904aa0bb0bc433e905d1486299c305860f0e461c9c2c9815120c20d041a38d2d0cbe294451c9057139934b60a880f701fa062c6968098a0c3164c0ec90610eaa1d5c82b8a35147e28044ed865f0cb63cac07b80fd0aca411282bc7570eaa1d442f785f10942019482b506183b20bc44e689cf10fa294466a89db0cbe196c2f88aab1e5603dc2b2806b077a417e0c589291321417633e82f1199634a45038a490bde17c4555865f0cb61d443aa87570ea61284251806d00d6019407d90590c16361453287230e4e164482dc18b0a8e28a44c850598b32415e26c8007142d40860ec8baf175a2e8467a867d16c241545338adf11ce104c208836520760d1c810505585e2332c524904f0bde1d4419f84a1174a2ddc3eb8894a0a71df42f79051903219ec466504f85e2332c6948a49062a3cac3aa875700da01941de891b1c3a4136347904b894617ba821c923144d408e47b9022a07b2ccc59886cf165d40de5c78b8d0d9e2e2a819c7510ea640a4367902d9786217c5e25029974e217c5d25023a03a403480f902317322f245908bd517762d5c5f98bab167a19f41788cf520862d5c67a8b6f05e219f40ec903d067e0d8c5818e0980d63822811d00d203e40748118b4d168e2c2c5a78b2716962d243e3867d11023c1455d8ab91586332c5038d85197e29ac2f8865f0cb6183c473872300da019481b5023a01a407c80e9023087240a419f8363110a2aec55c8ac31996281c6c28cbf14d6239c4718413082240b4178904b162e2c6458890331629412e4718d291996))) (q (q (ReplayFast.packedGroup 6 0x2b7c473840b139e281450189c113a229948168e88a0670d244424d919e76407483287532066364458a8bb7159633d45b1503397ea2c948198aab18ae371a6c8c75320862c8458e8acb204a2c34442840b1b222ae2821c5eb03b233d48218b6f06922214822cabb15722b0c6948a071b0a32fc535860b0c1e40a447350438ea641141a488851982410a822cacb17cd410e67a81d90ea617ac56588e717ce0d244428abb15722b0c6948a071b0a29ac305902da052183a79dc2f1203a41945e68b17179233d41a48b65110a2b2c55d8bc50ea629220dfd01d037e2ea24c3c0af0e4d06fe0df8bb885b3225c1b2836b15dd06fe8328bc705b210140df8b3f16462fdc17881d919ea350c5b88ae113aa36244e6860f0eaa1d5c82186830cfe411482b8b04837f06fc59d41ff83ae0edc16f825d130d06fe20282f11e7627044e78a49137e3a2453b8a6513a2280c5028adf0c1e239c59281d9155640cc816867b1eb2196c393865f04c20a042a0847f0a7e054407b80fd184a251c4918c0f03fe06fa816caab16e6076482b8b07068e3cac1d9836511ae225440c87b70ef13cee79d902d16493cee3a987570eaa0bc42028f3b20662aac1a083b513a234a44f189f707320e5c22280fd05ba0b7c49189b704c93cee0ec87570eaa101467a8d4315c2410c4ea8d890d0619fc30790451e762bbc83dc6431b453cee3a990571e750b6616c8b3aa0ef024419b505581fa307216cc2d9163d40b617885eb0eaa1d5c3a98b1d15962c3420583b51a862b8456f8ae713aa279449a83991fa603dc07e8ae91236190c4af889700e20cfc18942d985e241940ec82d9205a41545fb8d4315c2410c4e6505585e241544e089cf1492273453289d1140a2b7c4f387271556239c0bd8b73206609841cb83b306ca11ba82ac1d90ea641dc35f904311ce40cc5f58f591556305c4e888cf14020a6c32d853b1029410e3a987570eaa1d445708adf14f636245039054893f410c24f502d85e241ec4e08a4914ee274456f88e7205941ee33f86830cf607643aa875720ee2fdc6a18cf515c22dc482b89d51b122c143079045868e024c8228f2aa0ef2fc43ab875503b20bc46a18ae115be27546c489e50c1e23441d983171e560e64020834701f6416648f896d0131415e32190529e772b2c57f42d983b20bc42f590651e7627044e78a49137e3a2453b8a6513a2280c5028adf1556183c8148b7305b240b68168bf685b32aac0ec82f10cbe196c3938389062e3cac057833f05b140b65558b7303b219ec816503d92c6251a816c365112a1edc8318778a053057420888e30b4225244a78965132240b432f872701ee40a2816c2f10d0619fc70e83bd062e3cac020834700e13cee5f787570eaa076417885eb20ca3cec6948a07205a197c07b80fd07120c5c7958347206f01c448d895ea0672fac5658b72a05b19ec555875303b240b446883b31e560cfc1a388970c862bba816cacb17c940a61c4818b068e3caa811c0470cc93cee521860f20ca3cea806c63f1f5f1f5c4494c978822238c2d08c9709b13cee5f88cf5012241845b64acba0d21afc35e8c1719b6233a059c0b3080a40345658b4d168e2c2c5a78b2716962d245ac867d03b21b3c79d8b5706921f1c4428eed1d262aec5608ab915861284251849b14f2332c4988d8514d617c4305872300da01942c990570ef23d146708293128e24f450a8923002e136410082309e8b281c32f90770cb53cee5a68b47169619f47a28ccb1e7617c4035906f15d93d167938faf16962d345a486cf168e076433e8a4314ce182c76a8f4506d6225c44a864b0f6e2d147a18f289f5f1d443a98b5110be2d4a565cacb206e40f48168faf204622c458a8bbb03b240a2811d03d204642045d85023a0461b3c5d5907b16253ebe8188faea05b2f045d186cf17653ebe81e82f11f5e2eb45cf8ba11e4e19f481989c1146a41627d7c2f1205a1b3c58a8faf177940b61788bcb162e40b47934acb959640c64588bb8a0530d2467083b520612b2e565902917222f5458c8bc1166a2e8c5d9908386920bc433e888515762ae45618ccb14923614838ca6b0c1641765088722a05341745888b2d17320bc41a488851576292481488f2a0bb41745d58b13165e41ec5d0505da04641745848b3d16621f1c4408abb15722b0c6658d8514d6182c838860ea0bb4174840cb15177641ee0ec8349110a413c55d505d85e219f482e8b2120f627044e78a651572280c50287271b8e386c307907f9a5a197a83dd05d20f623ca811cb1717922ccc1a482f1110a2aec524902311e52b2e5658bd2a0e7129c0038a0e92d725ac04c4a118902164c2f885ef00ca13dc2b68a1095972b2c5888b2d17360bc4793902913822744555842316bd40a63a887531726217c5ca4acb95962eb45cf8b2f17423c9c178867d20b228d44e087510ea640a282cc5f10bde01ac2508af520de2dda565cacb162a2cc45de82f11f5f3c9c7d789c113a22aac818c42316c53ebe3a88753176a217c5db4acba06219f48398b09167e3c9c83f8acb1996281c52485f10bde197c32d82f705f21284251849b01ee246c82c895f1daa182c0378b291b0a06247d74acb8cfa290c533860b0c1e1c8c393859302a22b2c51a8a3b19aa280432f865b01ee03f423f8565139e0bdc1c58393123e248c6078a27128e) (ReplayFast.packedGroup 6 0x2da255fcae7126a2b7c50389e515c22a1c4ea82f108160ed41a08fd3072e111479582290446390c55f863715e619f41304abf9126225c8168abea1a72b8451c90d3067e0d1c44b86370c662bcc57890d58cfa3132869c1d915be413c5cb4adb8c6e368a330c40b069e2b6a1c6c803071a1982868c8cf11a21afc60b50cf9032233a866c575219720ac864c027153d431e3158892a18b1d4c3e38c08a187292455d50c18f962df285fc753138142f65f890bb8da62ee285cc75f149142de101820118213bfe77f8882a16b1af47ac8cdb1076233a859ce1d216319fc85650af8f822c7a856c5c10e45429e7118229088942765708d2317da221484dc349163d42563c58787054e07d2849c0a3066d420e5708d2320e322045f6506b877a41760ea83109fcf08d411981b104113a362eb80b29bcf2ee43698bc692d320bc4b4899b9eb223324b4c83b119e0a9414d878d1022205425885b11bcd02ce832901d01661d944cd896917362ef45e58b3f175a2c8c5fb867d05e2310c47384130822102c5b88e8d17e60d244428abb1586332c53585f100d640ea746d09b1959310e5708ae51472362483889cc92d31d9480e906512d2310c5fa8bcd164a2ebc5ce8bbf21062d02621c969203a41946218b8b17562c4c5cf8b2f174219f41a4888515762ae45618ccb140e32fc53585f10cbe239c03580fb20d5310e59d9065203a25a484e90a305e241747468b1717922f141a490451fce310c5e1505d85e22c545dd8bb7069241144428bb518872ae46c28cbf0c16238c2628c429d1b0bc43b2906520ba239c74684130822102c3c8904521262c745f390ad0cfa1f0484a505d95c22b9451c8d891a462734535860b214e22141a4905d162142b658e903317cd3a368328bdd1d1a2fb2855ca370bdd3a364718849163e0d2474650a99b362ae2746c8850f5a3a3455c509d96762ee45e382f10f6e1d9484e8ae115ca28e46c48d23139a29ac3058881214f2e6482ec67d20b942763db88e7082610442058b970cfa2fb4440909595863a4c535903a9ff320bc40788cd119e317484f496997e22ea43b2901d20ca42748518ff916722cb45998b310cfa42545708adf15ca28e46c48a0714d617c42f7860b0c1e196c32f87230e4e010423c853f01ee13dc05784a700de25a4507509591ce102c6568b28a1272e4c8228b949ff30bc4851901d20ca2ee47fc8b8f178a225419f909315c228e44ea8d89139a183c3af876106d62be403580930be20c4c48d86890d0a0ef470e509391ce102c6568b649ff30bc4851901d20ca42548229093170232b44498b6b0c96102c1da8d43211e3fe2851c82f119a233c3c38587213f05243615093899e424c30550958eca407483290a3212a3ebc32590a71486280c6658ae511ce102c656909ea14f1d9484a8895067e0bc4305860f098a408c42488e315c22b9c51c89d5139a24d42408cad213e102c1da84471e560c4c7e98181036e010482c50a5924e25c284fcaef20922d7a84ad09f212a362a851c893214322541b5864ea12b0bc45c9867d212a427e473840b195a2da284ecb3b17722f1c84dc7dd205a424c84b860aa127290c5018ccb15ca239c205909321332e5c824c06b2091425e2678b82a12b2b845728a39139a29ac82e5093940636145728a6511ce104c208903b172d40b63e88bdc933702cc4cd902d17dd42466a18fd3211f24d4573502d97e240b459d508d85ba309a816d02d178d422e1be889ca05b40745d4906517720bc4816908b161a102c1da8d4315c22b7c5738d89139a279449a860b0c1e0e5c1cc8fd3090206f407d80fd20b1422e5658b1d208a2c6c842c7d1195941163ac884b149240de56f88e2a05b0bc42f5902d08160d041da8d4315c22b7c57389d51b1227344f289351e560c4c305860f07323f4c0e68041090203dc81b502da08a40b43e89085112942260e08e5d0f5e421e2da84eca10b0d945b6502da05a42063ac8bdca05b0bc47448a49098a2b7c4718849204640b4822cbe515962db2816c84b17b9408e3e887ac933717ac0598765203a41944cd8bbd17962cfc5f98bad16462fdc1788349110a2aec55c8d29140e292465f81be93372cec5f88ba913362c7a6c8c6410a5d266e80e902313362b846918d909e770204302499ba0ca3cec5038d290eca2fb45dc88e70816104420988e30bd606fc5b28acb178a1d7c3b087f910a219944a980fd124506fe1a488e70816104420988e3110a2ae45618d8514d6182c30784810f3216848148953039a06fc4cd502385e241948118b211d1229242628abb15be220447187b70f2e21243d68b1aa0470bc48328a491e772aec6c8d03317d902ce0598bd2837f248c3fc902281671c441c180b30bd6407483281bf1b222ef45e58b3f17e62eb45918bf72066076467a90449b2340748328d9117562ebc5898b2f06921f1c81981d919ea0bc455d8ab916c229e46948cbf15960c4447388e3174e0efc1de841308221d4c4288779181e20746124d919676407483282f11e7636448168bbf162a2eec0ec8cf506921f1c8198b6315762ae45658a791a5232fc5db87790622239c4718851103a207c1df904388261044613502d85e2270455c902d17ea40cc592502d85e2292456f89c11572238c424902d164239244408e8916361edc26287aca05b17ac0ec82f11492)) (q (ReplayFast.packedGroup 6 0x1d5448f51338db2183a059c0b3178d44c61a083b5081622ac17889d113b234a44f18cbf19aa27dc1cc839711ca239c223844502b60aec2d1812105be253c4c68e1d031a01ac2f8912f8ae617ca059c0b317dd44b68358e168e4327644bd8cd513ae287c0358013094231346ec87210a1544ae249878aa247253c6078953124638748358498a23f071413c502188264082871d1211c4508b64428abb1a5240ec87b8ac314d62ae465f88ab039a448488f84130822238481340b3a1c602cc11688ab17e1443e10080170461441e6ee8c171bb508b61168bf09a670ed469950e98c96443a873ca3d0be108b658f822d21ce43a2882c4eb0079413e25085f2845b439c1788657220e10e458f912317da221455d8ac115722b0c6948931197e29ac87b903b062a0194035904f2252104c20890270dba1b6488d894f181e001449c898d13863874835818b0e5a170400b82e3045a08d40fe90b70f6e377c5d18bcf19322df2813d1050316409a894c2f1110a2aec694831500d6019481d90f7158629ac55c8cbf158224c44f288e511ce1b7c36e91292236253c6078939131a270c70e898120d6062c080872d073e17040dc801705c608b2894c2b505760afc116839f045e04043e58983127a005a893c0250b85449615a82bf045d448e21c82f10cae07640e681d52246221455d8ab91586332c6948cbf14d643dc88f912111c2104c2089027220a062c035911b0b2a35ac42887230d1e252c4ccca490be611f44cc511b910a2aec665911aa243221455c8cbf11ce1b7436f88e5157634a487b89e519960734178912113ca332c0ea81cd03b20bc4347906b1296303c524885310ae0aec4cc847d072e0c3c2f95121a21a44842f7847d149144864938923130a254c0809120a247377c5ea512185760e7a88fc885157634a487b8ab9197e332c47188e50dbe1b74208911b929e254c6078e1d20d612648868922a09f0764827510d80ca436224cc4990bdd44262ef8baaa20b26344c7894f20d644062ca8722a1ff43ec13250e785e22c7c87f8341068e2db46ee90e70db24424880910d1bb5439e1788b1f22360d1c8808ddb21ce441453b8a7f1b0a32fc66a88e70826104488f860b138216843cc84810eae303c64b891f094201942f9511f97524104580511b9bba0d1c6ed911b0db244240ec910da20a29dc60b90bf2219446e1a38ddb11c62b845728a7b14d6446c88290e6a2370d1c1a081d9039a07541868d89147244242f8860b0d261a3c83589cd0c1e17cc2408e1d004e263c48d8a0f012e129c0c584f70e55441640c8ddd220a1df43bc84a10ea6305c7998b810fae32b2886cba720822bfa87fcb1f21fe441c88b90e71bb6206488688d107663cac4eb8c4f20d232b43db87790efa1d4c79984a10fae2e02886cddb2236239c202910ca237413c56f5107a22e2c7c87f911b15c2441a88ec4a10ef9446e4ea8f2b076a2db287fc1d921ce43fc88cd107222f1b64885c5df1751441e88588e6a1ff076487390ff0826441a87fc65721fd44563a98ba6a21b232c1b2910ca22701ac888c4a10be9443e3ee8892a21b11b41518c369bbb1ac46ee510b88162db2884cddf15f641045d1510795ce24d487c8b6ca1ff2b8456f89e515ce24d487f8b6ca20b1d943de8dd516022f74881c64b1f5d44060ec90e6a1ff275487b82f108160ed42228f2b06260e641cb82dd05be073403281011373260c4c289b904ca43f649190fb8ebe2732699c06b1fa634cc18950f9876a060422349c9808604044c289c905c143de17883bf21eb01b418950f3802608ca878c981136a09941ce8043020143be4da8c0ea1db20cc3c650eb8026142a874c34917d9439e6ef8bd2991f07643e38c8f1e5543960ec877ca1c702cc870c5d9172d346615d8d18a1bf305c46740b381662cea86ec91b21b728bc2e150d99c1a2212746c761123e303c55fc41110a6239214ac685209502ce5e38bf11d1a02cc8328b1f052a42ec55f506b8d261a3c6125047869240ee178906a957f2c7c1a48b97110a2ae45618cbf14d62ee4473840b0822104c1c4903a852b2fbc832829521762afa7fcc09b017d2afe5dc906511ce102c2028abf17322dbc1c48b031c13028c1b18336957f4194471884911ce102c208841305e22e5c33e8abf07120b6431b8afb208e3fe45348a6715fe273450387f90cb50e2633e82f1068e01ac70b8a35147e28044ed865f07120c4a55fc1d9157e18dc3198e09208e2bc453490d3894228e42f74e09868e382255fc897067e382416c429595ca29ac56f8a0715c228e41788383157e2e645dd867d0da6273470b865f0cb603dc07e80fb0a76434c5ea829517ce3fe441788cf119a20540a4829b059e1b0c13c858705b7070c3c6429589062b7c5038ae704c21d8429f85410fea247c48d8e1d181e0ef40ea82db0529434e2418cf50ea61d5c48f8007131e28b40c587290aca16442a34abfa1762afc5dc50538d1e42b2820c63720a52afe5708a3921a62afc8208b970cfa385c16c863716014106573893515be281c4f28ae113aa0bc420583b506820e647958397088a03dc07e81cd03aa0b7413289bb136e252c33f865b139a120c4914abf957e2b8451c8adf05e242e45728a6b140e436433e89cd0cbe385c393876101ee03f482050d985e22e445af9045210a2e4a86bcb670fa2) (q (ReplayFast.packedGroup 6 0x385c8a342d9816e0d5c1c180b31fda0d241a382d9125e2ec45e48af920f63cb45c788e70d0e120a497c3831fda462c5dd8af71f423cb44e991888907365476442d9978e02dc1a3834106920cfc1ab80b309060b644974fa1a0f62bda497c0b7067e0d041a4834701660d5c24191670822104c20283831fda22d480d8b6f1d922b3456b8cbf14d6451a241c411082610141c18fed116a24bc4e98ec915a62b3456b8a01197e29ac7d086d311c6120c8a38b5e89071b4c51c841305e2273432d865f0b3a1fe424180f70bde1c9c391856d20b53e865b18af7228e3cb656d901c93a71a447d0492f8822104c1788bbb20361b4c7648ad3159a2b5c4e68a01197e29ac32d865f11c616743fc848301ee24ac4a48a2d1322151c0c585650e5102de1ab82f101660f041c18fed016e2c5c58a86810da6462c76484130822102c5698acd15ae2c344ea8d891a46280465f8a6b1e560c4c471888516420d944978b1120f6225c574862b0e4e2c4c057860e925f01944e6865b036e461205bcbc706ae0e0c0598fed016e462c5dc40b7a2860e0c2098411081624bc43f80b713a2276c6c28ad914e23b247d985770d022d8c83d8365195a2bdc44b87b70c563cb45cf801313a630948c040b7a28624bc205841108260bc41e0903b062602dc34086d31d922b3456b8a01197e29ac8b28ec915ae29ac5668cbf19bf4404393894f025240fa05bd16b20f602dc57b492f88161044209840505e222d41c1892f0d023b245698acd15ae27546918a01197e29ac81d888519be45967d591578da644043918c0f184a159432d4cdf96de1b4c5818363228d24be5dd8e0719be24bc8b2514385e20f048a1918b171a1a447648acd13c632fc1cb88e511ce347415d86df22ad462e34086d323133b248c3cd9511cd450e8a18b96a30b16742418c10a307381c7645181a2f6303c8bfc4cb0c1545f60ae8153018145ee0b086d7181d45e63a887bd0ef545de17883c11d9222ec2bb8cab14aa049c0988399062627544f34a558d3a24a452c49d383aa40ec14689d3046926f62bb82f107821a7452a8a5b14b225fc013903b050e208c4e889db073a2b1408088830002000c3e089bd138145c620f803ca2cf1b648b891669f573ecc6a88faa99570bc4655503da07a01c28bacad714d61c9a856c69521590b6620582d90c862c028b9cc0b117545a6020860ea2bb309482f8c0ea1e3212c5ef435786ae43824f4c1d5062d1f3640882cb007914f6050803c816f0f0417889d50626017c7d58f2b039a2b2481d89ab10fe104420989e915aa2b3456b8a9513c632fc535853d11c602dc8ae8e1d073a26cc8b4894e816f238c205841108260bc41e0869522021c9c3918035181e02dc2e089a513962a343e690f08a7b104420982f107821b744708953181e248c61290f10a7a20843af87fe93d30f0417889d51f562b2481d8f2b0822104c76488bb0d2a457470e894b129e2a7436e9173073a27a457388e3128a20a28b9c9d51f561a5470e89b3039a45bc4e6517185b218ac3218af4a0bf1b7488085950d2a417c395516f8fee09928b6c5df171545ae5699164a2d3214413247cd90960b8c3e682090465459e36c85d71755459657089e71d921a547d9841108260bc41e08f2b207645740e68c2512960e7460789bb0dba09944a288e2a2c73cac81d9161839a30728afc0470c1d4576178903b062624a402189850201456e66f904686af0d5c5f8515582a61c9a1abc0b307063fb41ab9155178d45661788ad3159a27544e689e307320e5c0de87fb04ca008c0ea810100ca0c5a8abc2f1078225244a7898522ae3b2445d86990d363874655d03b050e32ac4e8515785e22b4c56689d513c645441cc51558d223b245668cbf11ce1b7436f88e507820bc44f1839705760e645698a390cae45144a489850202454e03685f0a2a30bc487b831300ca04028a2c0650be10d5e1c180b31fda45141ab8bc6a29f2a244df514d8c96226e3eb889a9a2b1bac68a50218b42182a24cc6eb1b1635aa1abc40b0822104c1e086911d922b4c5668ad7147227546c48cbf14d6408424c887f2202253c4ee8e1706ad1266205841108260bc479590f7062601940358ae9197e45340e981db093140862058b6d22860d1c3488ec907822c045668cbf15ae29ac8808ad31b12275451c840b05e245340ec8c4d062e01948a786d92042183a8a7d04105b2192c5bb514da29a1b64391860b142227028a6c2d90c6e2ea28a2c40b0822104c20288b50706451458b8b21161a1a447648ad3159a2b5c6918cbf14d6221470d833f228e1b648a5c5df1625451620884130cae45145e48349110a45261a482f107822aec55c8cf91a52279476488bb208e3cac87b83130aee07340328e1d128e248c4e0897f13661d7c08082650739451620584110826101445a83830d223b245668ad7197e29ac8a1833f06920d1c5b79145228f1c9c471872302f6165c2378473129e0a844c68401023e062a8a2c6d92211450e3488ec915ae29ac5668cbf15a6275451c841108260bc41e08f2b21ee40ec18981cd00ca126624c91018dba440224cc94f0932303a059c0b31675450646888cd1ea20aa4420513f80d2030a89ec8d1119e20ec61b513b8942141a89cc94f181e41ac86c806900c2126670e8499123d44de89a89c10ef60bdc49051358eae) (ReplayFast.packedGroup 6 0xc4c1cc83971a3a2394223812902b60aec81451b997da2db420591b8a3772fb41a48b6d076a323c5e982f12376220c55d8d290626466c02d8b971b5718e46d551bb97da46e68198bed06922aec5628d29213b24d484e51b7915646dc4738ae115ce2754691893517de24345f6834911060d2484ecbed213a2db28dbc40b16da46d64868beea3671a5c1e288bca36329a478890ad1c3946be6c48a390c1e02bc2f851ad95c22b9451c8d8914d617c44c3860e84670ad415f8232a353253c4a989c3196246a47f351ab852222ea8d4c2e3051a0f0c45d4e6b8cf639aa8d3c34d0312112a8d2c75d04021e7a8c0c82f0fa6460440851a3891215ec25e505fa0be2cea05bc40b016d45d68ba8ec8a33f24f44a3518ba33e14128b7c4c70c1545660c381310e4d417e0598bf0a05340a40c640b381662f1a7d5c1bd22dd0ef64ea831284c3192c55240b3963e098405983bd1156462c1e08fab0dbe1b7482f86911d922b3465f88e505e22b344f18397057600d44a489bb130a456282fcfab0db222ac8c5905e9f5722ac4738adf19f23eaa8d0c7890f1a1f7425d4d519aa23b228cdc3471c010ef61de86d30db245b68858bb8a0bf45b45c64cdf9aa20c4a1ded19b1f562b5c53588ab159a32fc56989d508161044209905f19be0ef282fcfab15ae29ac5668cbf15a628e40df8b9722a622ac20584110826417c894872699bf06fc66f519b87820bc41a38fab15a62754189902d80d62e5a7d5cec9037f1a445cb40b384c222d405981bf12293e862eb85d920393c3e42a84cd1e1e35aa0dfcfa1037d0b666c48614837f06fc13085d91f5622ac5808bb90c860df4340918b1d92104c2088ad3159a32fc2eb88e311322ea48cd82d917062f4c55b902c9d6f3b2475b8722a2af1a047644fab91560bc41a38fab17721a048c58ec9082610445698acd15ae27545008cbf14d640ec8ab519f9b0a28628cdc8ab0c86239c208841305e22abc5528bdd17a635ac3a8894f233646764e68ad2a3370f047648fb311761a544138e1ca3331f4444c51978fa22f4a8c8c825104e3092699c3431a6527a607680ef027e06a2130cb1f037e02cc4f4826117dd44661b58d929caf024430744db8026136a4dcc7d71a79098648589b911560bc45cb8bb916da395c369867d08160ed456f8cf513ca281c5e9839704c2196c12c8be50a7620bc40a49b98cae44645708adf15ce279449a89b8955f192c5574eb3814618dc7595151890213624dcc9d511560bc45cb8b6d08160ed41a090f9088a0c4c7958399072e40ec16e8043039a26e48a851199156446226dd0eb0a12125426d49e98bb22fbc2f581bf0166242c8c889e915c22b7c57389d5126a279445582f116da102c1da8341088e11141898f2b07320e5c81d818705ba010c0e6807112be26cc48d9195a17209924f4c0b313d206fa72bc8ab1772395c5b651938816239a8c8c0b3037e242c4f48ae7126a45ac5b6518f8a721e1c29a8585231b169c2e849e9a31a22ac85d88e6877b0bc41de89e8a31b102c4858b6ca3071a448c151898f1a46165398814a30329cc3c451438d06450a8b5c40b214f0ed47e9509d876a429a0dfd09d037d459e5708d23206506fe0df8bc6a2cb004c6ec80c100be026a8adc7b5229721848a3c8630079450e07b865e8ad3197c2b48664837f2fb40df8b1ea2731c9c8809129831640a64a489909f531cac2b7872689071f2c0098482845b08743da41bf869222ac7d488e7081608b42f582f10bb234645dc888515762ae45618a491a52281c6c28a6b037e182c30781d92051448610b8334992f1e6464b505b82720144043502f8bb22ee2813cc1711a93ea67d0822c877f0bc41df4fa18db234662eb8ba8845b08b45e3499985e20c4c1cc839700ca056c68c4389893a1362116c22d21762c7c7d08b971156239c1c4912917761a4c3478998845b40bc1168b1f1f52409c5cb503f905e2352813c6930d1e2fb44ccc06b068e22ac47384110826238c1788e1b1e5a2aec6658d29062a07640e6903f129635ac42889989f53409c5cb43bf877e3ea2813c69317da22ac473840b0822104c7969026845b1b648a5905b045944262bb8c24845b08b45cb50e3936a0992116c6d922121b7432b8f2d20d624bc1a49033157634a445590e3045940be8179121163e2e5c894c8ab11ce10442098bed1156386c81f8ac314d64402890d05b163d445e417878ca0b7416c5cb4e2b85e20efc715505b8cae416c88b8bec9a670bc4699511780d60d1c45582f11c362aec69491210629416e20886dd0dbe2fb481fc06b068e0bc470d8f2d1576332c6948315039a44e2817cb1f222e3e865cb8bed1156239c205841108263cb47d09027a0662b0c5359026845b0d24455822d22513e861a4888518ae43da796c34922b52c561e188bb050e0e5a497c4130822303a265c5bf09961422241c5950b4214221c8c82714dd02ce0598b3a86af239c2088413117a22e43919101078615c46134101872e0e6c17c810085b32b4c5668a010cbe196c07e83910b3a40bc4e640b78312111a059cbf106ae0e0c0598fed116a02dc19f82d9162e2c5434086d323163b2420284130822102c5698acd15ae2c3451c8d89197e29ac2418b11125e2c8483d8ae9112e18ac3938b13016a183a497cb0d162e2c54369833f0696451a241c6d3067e))))) (q (q (q (ReplayFast.packedGroup 6 0x221223ec48120be11f44de44f9824e295223ec4f908fa2b24324863b16022e5c1a387f29593438c79687f3878222ac17887f315a62b344ea89e3197e321c189903b072e0e644728d1d039a019487f47f3878222ac1788ec911761a6434d8cab1296309454e87f310522b244e889e3197e0e5c1cc88e51a3a056c15d8c0e8fe722ac17887f313aa43ec189806522c51fce45589e715c21fca871cb9721c60d041a38b6d1602243c83d50e3878222ac178871d21c62b4c56689d513c632fc643831320760e5c1cc88e51a3a073402190ff82b60aec4a98035124626ec87f50e3972e22ac8bb909d8dc6346223ec4f9078222ac178871d08261044205909d0c9218ec317864516022e5c5d48b83233601ac375847d13b2253c569897b131a3b246ec869b031d13e687186490c7618bc32284f8a1fb03044be8a4a89f30f0445582f116022e5c5d48b83068e466c035847d0026275c4e889d913822b4c57089311b0a335447388e30c1617cc209841108161e642d084f92351438e1e088ab05e242744738ae115be33e44f28ec911762c541cc90e31e5b0d0479650e3824e15dc4a58a9d128e27541e082f11592321c1898829039a010c87e509d88163cb66108b6c991f0a8417449bd8902417c84e83c111560bc438e8bed0692323c8198f2d15762ae467c8d2913ca32fc76488bb077e15dc4a58a9d105226f43f9c3970fe623924decabb19f23b2445583c1117615dc6948349077e279464784130822410c37391491379427624083c111562fb41a48c8f20663cb455d8ab919f234a465f8ec91176239c47183bf0aee410c4a58851153a20a2240c481163d40b666a89ce9c57068c3a44e018686380252fc9090d6a18143a787490b52160444985230b9d1206240905f14be38ac5f782f10e3a2db41da902d0c9218ec5808b972262466a816cb6d06820ed420589090d9a22ac1788383205a2ee437386e90dc62ea484e89d11a52278c65f89f7072e239422282bb05be270460787fb037a438a84ec909076a0bc42eb8b9723362b6c580502d8d4a1d2446688d102820aa41fc4e2b9c562fba4acc06b209d1bbe4ac86ee9c57243c1788abf17ca3084324863b0c5e19145808b9717522e0c1a386e317721a946ef88d117a60ecc3a98e9a9843243c6534a5f8902417c6108a5f17dd11f6009806b068e0bc451c897913aa27342f980bf062a38ac81d849d08fa024c8b04e8d891a16b42764cf58d76234252fc90911560bc45b6840b076a0d0467a88e717a62b8457389d5150e24d47958313088a08a41118e8d0c9218ec52f4e8d9b46224c58087d100d62f745cb8e430bb225a45f24c218902308482f4d05999e17ca610cc2117dd340e3178ca69843243c55f8be5180e2e0c45582f118422f4c6ea81d90ea6270453b8c8106ca2e5c31d88969843243c4558d0517ca41148428bdc980f243c3228ca68903120458f4abfa0d21aec8c044838dfe1bec01e44818902465424091b50906417a469cc4f137d1fe641c8d028c5305440c7448397da2fbc5c183490f96220c55d8a79199634a424188d3175218a43fc8bd294bf40b458047f9869207643e585df1772175c5cb8c4d19021a143aa8757184118a64698ba906922e0c3e58883157634a48238ab9197e332c455871d1a0a377c5f28bb90dce1ba43fc86310c522c045cb8e2b157e297a3fcc6cd22cd120e5f6834917061f2c4418ac312f62ae465f8d851582287c55d8d290872008445582f10e3a239c471841308221fe45d489c5160238ac241894f12a626344b7818f22c927160d186311d2d1fe645588e31092239c2098a0717060e0c307860b1492131426384cf0b422f746038be50f5a1fe474687ed008e377c3328bb88903417c2408bef23722fb48dd88ab16da102c33088e715c22b9c4ea909c890346d482f89c50901460683490df226f0fc47ab4deb8d6a23424e2c6cd11562fb45f7834911a62ea43168deb138a2aec44187c714c22f4a4e2c349087213d41788a791a52411c2eb8b9723022f4c0ec87c7062a220c035806515822ae489b89311276271400b823504620ac417151818c5a459e6f58a6091a70d2445582f10dc62ee435285d91bbe2e5c5e981d90f8e323c81983b31576234c53c8d29149220643aa875721ca128c6104481a36a120482f512f804e28ca610c2f1207643dc18a8c211c39341665183f314c1325e1d9846e890322ac5f68bef0902459c4734481880a120458081a30c8e0d8c23783f119b63d5c2e6874e8903325c6948480992f2aec819448189ea22ac66584811752325c8b388e2992f0d24715903b192e410c2eb8b9700d644bc86c4c97909210141a4858f10aa21445ee8be5230213945e987b5191e08741d98d05007a066c2384481882622ac17890331572361465f88e30c1629242408c96a36b417c8db91b5232b46548de4a5f9292303c52f86ef184a127434285eea32b46ec45582f117da2db45c1840b076a1f2c4418abb157234a44f28cbf2076388c1898399072e347447281cd02b6010c15d8035181e247c4dd9194980f1ed43d6821d04361fb4417881114e609e43c6802d0536301c81f86b5097546f64558bed16da2e0c3e58660a36f417c8db91b52372244a8ddc34906822dba8dcc8ab05e21c745f68b6d0692102c1da91bb2372220c55d8ab9158a34a44f28cbf126a) (ReplayFast.packedGroup 6 0x4d163879343884e23da9a0c901267f21ac21288f4a67b381c45e933b8e3e49b299cc8e51a3a054c15a8c0ea66f1ebc3d684df0436003a99ac291183615d4999c027153e20a2998c76d23a54cbe03e808502314cb60369329146f28dc2f84a298a8e28a44c2532b80ae3faa994c1870d261c9a993c335067205cc05551ed8a7247b429a532580a6022a991c5251bc54c862508e10a63f0c9c0298f4ca5c3076c970531d88f2182a896c06b03124b6c061912d1276006298dc149027a0eb2901d2030be14c662c484bca62f22a437188e2a62b15ec2ae531385420baa913c351244d4c4609d8116a61f0a6413c530d8286069a985c13d02314c26192832906ea07da983c35b03ed4c16376840f11d14c0e36c8722a60323fc46652fd8796230a60dc4a30936306a4c5cc9f09a615244c552fb8ea24be497b92fb25f94bfe308859f0c1d4bde63f8a6f25ed4bf685b8c0f045e0a3461252fb840644943cf4abf921a2afa97cc1d725ef073c60e52f58be60764978849b062a0c6443d82f5247a1de44918293128d4bce1b084171ed54bc60e982f306294bbe1b0833aa5db19147d74da79b4e17ca975c06b19a14ba60548336a1c7243c8714d519aa2321a973c86324614b9642f88f48cc322c43718660a5c7004c875928b0a0d4b868e183d119c134160b680aa99a31f242508cd11a094b7e48492dd8c8a224a96dc3c703b60c6296cc4cf25af1b3c30552d58c2207f4969c09106794b4604a86e50c1d4b3e16f81d7045d4b361da82f114d94b2e37488e6a59302a419e406787a6019c18c52c78dd635aa93ad275043d4b161628472a4eb0b4c93a52c3922211ba960c421015534160ec8d0510f6320295fc84b1e194af62dd8532a57710a447d52b98122367295bc6e30c1d4ad60c480bca56716542e252b192720052957c6911c2d418e33d90629b8702446e152ad881e309a955c8a90dc6239a954c6cf0c1d4a9e3db8dbaa54b1a442f752a3921622528b3c7d922cd0556432870911f5054e0a9815511cd4a8616382eaa53f0d8c0518d48a53b0cf494dc36301554a6601b80aaa52f0b4410f529599f227da949c363034611aa948c8a511754a3e45088bca51b066c3a342b1857a0ac4222528b8b261712944c49518394a1e1f28328a50b228455652838d0e228c45e52818d0e17c282ec3c720b949fe1e3831105130a24222404d80ca013293ec6911d9149ee348922ca4f309d41d8519fa33e005293bc59f0f3949d61658810a4e709d421783b0a30f227c34386e3230e48b2938c3cb088949be13d83aea2c307548b050f5879243d2936c8851a433484223517f8dd645fa740ce811c1d49ae3ec8898a4d3239c68e86eea4cf0f2c6555265879601ac34890e6a4c70b3c1d84a3d80d628f470b5063a0c61dda390c06b0e4134160ec8d04a4c3337c45d525f90a2253a92ec82521ca15cc45c525b808603fa92cc88510fb3a043084773939e21f45248cd513b62aec2f983150ee6221a92bc6d31152239c32f840501e60eaa4f5c3d7125227aa92ac327089e0ca2929c59d24a311ec2a2524f920a23d28aac6db22a90f5649489eb07a9493603591b8a4970f7c1d4524987b20ea2923c2c905d143e620490f8a48b22ac2098faca487112c0958444a48323fc479456f8ada15bc2f7523fa47a111c09681290be148f6099812f0be148ee42488e8a4731bdc47b5237921a234291ac211083e0cea919c1db078e0c42918c27510213b9e4558ee6a45f33e491788b89cc31f1c730522f999629243b585eea45b227c7014e61869207643a98e60a4571f1c0ec8e619cc2220a914c17702e20eb2913c189088e27e46918e8ea44b18bc911c90f1a5548863aa875712351c860ec8721062934162508d050629487e51e85f4a43b18dc90dc37f112d48663aa87571839376626780130f6e01ac4eb89d113b2287c6c28cd512f6142470785f11bb216ec366867b02f6485e3a5888b0e8d485662790e4a4271a6460e521181e203b4907c1670351483629a918d0a71482e0c48e17241328dc39352078f5e1ed43eb84eca40b107448288f6a40745140ed81d3240301b48ffc4a3093630728fec17b0e4d47ee3ac8f00a3f306b40d2873302d223da771c1db1dc547de4198831005d47d61bb91f381060c928f8c61123df32443d051ed891e169c27951eb89a6135460851e987ea0fdc0174c83919e23341fa83f71905479e46788cd0f1205246d251e587ce0fa47ac802f0b1223328f1c405075547860358a3d0be5477e1d5829b07610ade15b81b904c547761d583af059a3ed28edc1f10f1147661e5834103b247528ebc3cf030611328eaca7b13aa1de48e9c87b0621297e35a88cd11a20aa452f802f0b0a1d143a7845d23a305ac0d24a5f8282051452f51cf86be323419a804f085602aa8e6c42d0751472e25088d391a61dda8e4c1f1238f20cc4188323064e051401751c58eae0bcc4e64c1b83a6306a8e1c3d1104e22ea8e0c75705e629228dfc35f066946f66129180a3730f0434390e6a36f0dbc6bb51b58e1a46a643488faa32b241482051818b3e05846075177898e18428b3c21506d2094a8b2c05f05ea0c4a8a4c7810f061632898c7c7110543fe3668744a1f71b9c6b550e38c76329a81dc6e711c53cb623e8b1e995701ac70d8ac998ae0c4a4dec1b703bd1fce30784819d02)) (q (ReplayFast.packedGroup 6 0x53468f490dea69b4d3446654cf87ca437c4688147064953364859106a9970a9c0174c919922184aa64c5ad091a1572a63c00d0aae09eaa62c7d90f5d32663ed8c98a987029c19e54c183ca401aa5fc00b015552f643588faa6a31ee433e9350a90f05b4a4354bb827e0692a5cc6871e4152de3e284a10a0952d63e987aea96704341d754b18716197aa57c84b167152b621a925b886600f20adc6630cb6056c92d54ab8d221b64743889f15c22b7c5728a391b1233e453585ef0be2182c79088bd2606128c09784d5104e4e12490c2f9124152a62e78744a94f08446f754a59dce36549d554a3841e094aa50ccbf1dcd527e10e87aea93b292456f88eaa9370a941d454998dda239c0ae8614a92f4eaca4acd952325524e65f8a0111ce238c32d82c10b3a37eaa48c55b09d9360e25084cf0f76360aa47c6cf0e4552368ce88b8a9172d3c0ec8b0aa91300a4365548780aa045aa42c7bb1705520ea418b92a8ff1d44a3f5483966e2f0c9578afca9034abc580547f8f3a2ec63de8b1e93a7274c5c78687176151f628985190b1951ee36d90b6a8f316942bc85d0a8ef084419a52b580d60d0c95a5475828a100aa39c3690762071410f547184b2205aa37c1751fe951b62199466a8d71c34a34c86511e5519e43388f4a8cb0b5443854639a0e2aaaa30c5350a6e1604260545f9032203c7f853a982e631ca99ac01b04ad3fd6169803c861f0c3c99a49ef879627ba23ec22108f91c861a3872099570d2c6554f2d91b23cb2059c2fd01653b8e2eb93a890df1fbc7fa486d903e3b8a362c86d007621ba360c6c100561b128aec89f22b927be1e989ee88fb236423e47218f921c828dcc2f123713cb617e8f2c962b229458a40b391b202ca822c8a720894936178924ca4cf0d44933522b869248aa55ec3511579464e4559192a59b0d0496652658686499282ec34120b946ce45291b2a28722c48a14a6f8f7a29baa2ec8ad2171400e2db9002a01f1f2c8074e538eb2394aa10c8a528410e463de8390a1f722a487d545b90be1ed291ac36124693eae1438faaa23f0b2c88f53d78b5a4f5a987c1c3261d516629a85a70a71363e6c7803c9a0b015468254578d2251567758888a8a72fdc8998baca8a307d43c6544f86d60982a26c3df11a1512e43b88e2a8931d7c8b1544791ce1014673544586b2108c19a5443880a2392a20c3b300b60c92a1fc00903d63d32a1ec9791356030495c8230a8770d7c19254398916175c25d4e31830238c2a1bc90b119950d6009834d046950ce248855ca86310b419a542f81460d7419c40878012021a4d6c013135a3a7aa16cf4d273600249b4542b8d22381c7905261914a0f04930541f8fbe507aa14c6dd1ad5509e041942586e60c9aa11c35b064550861e088baa83f190ca0ec37f11310a2e147828b045d506e4829056a833070c0fb541784ee2042a0ac3b31db622eaa09c20d06690b86223844d05660b82a08c41d11e9503e4808d62a81b00240e08f4ca8170ecc6a241b18eae06c43bc5409884637baa03c9f30829501642b8fe1057a4fa24f5c57513d5500e0e48e62a8033afc47253ff8d223c829fec88f066d4fee36c86910c163e7c79053f99a520c629fbc4a31dd94fd6146829308994fce2bb85710e594fc614582e0a7df0d7419153ed9276005a9f5c1f706454fa63a8879ea7cf07ec0e353e586d602aa9f1c81b0ea638e43bc83b327c3072419153df838207da9eec34f22614f6e5228ae0a7b3095c12a81c103f14f5e24684eea7ab04b422353d38c7a3b029e8c6e31c1d4f3e009917ca79b002408b53cb91ce4f260ae860ea78f0f3c9e2c69b11794f0e34c849d0bdd4f061b58898a77f10b419b53bd89423bb29ddc7d1112948be91784a694c724ac53186f0a77301ac18c53b7894e248c02285f2a76b0254376860ea7670d847b550218b46408268acd85197e34529d8c1eb06514ebe5708adf147233e49bb85ee9b63124c6d853ad9a9e4a029d5c8a5077622ea9d4c5e3274f022419453a5879a11125ffc7d517fd4e8e18d878b091631d29d0c4371a154e7e4c6818ca73b1034207925ea7370c9c0278f4ca73305fc3935397851a11129cac8ff11a14e4e19e823f066d4e464408c590ef54e3e0be8446a71b04541d7538b90361de29c4c65b0fe2238a740ce8111013bd677a88b8a70f04a49c2d12f0b854e0e3668f02a52b4a542235381831234ea9bfce9d11c94df63488dfea6f729e45215067a0ce4aaa17dc92705f54de627687aca6ef124c6d888b8a6eb21243d95373882e4dc409c8c14a6e30d64192536f8faa211a9b6c3e507514cd64508cf919961a442f7914500da4cd4461536b8be20c0c442536986724a5c19b5367801602229b2c27710294d761938323028a4d729b1c32326c30f841f1802ea6bf0c9c19187890f1605142c4935d855200ba664c7d919914d6e1ba837700394d6600e8532a6af162c0a4802ea6ab04dc08c5353940e22a432d865f11ce16740ac804302460b044a48953181e2614491913501fe0bdc524535191521b4c4408abb15722b0c7828eed140e32fc53584a30942197c47391010e4605641608c18a69f0f9c46750798cca196c0ac812720f14d3660b83f711a14d2e53d89d523a61dea9a4c2130f5d38f64128e3c93df0f041e8841513de38729a3d0ad0e461c9c2df812b184d) (ReplayFast.packedGroup 6 0x3425d857b0b0219e42dc83a709e259263d481c6ac8f1a445b256458bb2130425f85810a2216e2b21c8a117c959062a5800d2c7f176426087dd2a82244ab1ec3e9005d58ee37c81690e8d148629096398b0212eab1bc10d028a0ebaa59d361296558d60b9816d07612ed65f086871769141626785051442273a200c02b005a1002b19c0f11fb60082b18c1d9068208c2541c7b915064fa267ac1f106da0caa530c90d19ea2982b17c17f0e4e057c060562d840658ae427879eac530b9420f8472ac4f30dc1f886b10d4a294c20b811308da11c41b181a6ac4b00bc63b843ea947078ca5156238036191c078562185f22702b0fc85f11f558763ea961b83ca31d2b0cc1ed065541563ea87ae81ef03dc82a561787fa14cab0ac4350e0623eab09c0a1070158460b883b11f720a6c13d55ef978e1a045dc54f1aba2189638694f111e223b480b821d067a57b43129004a9e353c4ae8886b203157462f195d111f657bc7b4960eaba310cc21a95d12c1f1784007560d86661ed2b05c97f01fd582665488d107e61fe2b03c36306755816108833cac0710d401e560184220ceaaffc3672be957f63ed9522abf71c0492055f9886a029419e552390d2548aafbc5b311f557d621a95f381420ceaaf8c06b168646e45b855ef815256b2af6d2c9298656b4af2800ea59310d496455eb8796111a074c367004203a2af4c4eb2bcf10a4215803ca20b108420f9104abcb13a43da55e38e9e1bec2e755e186c210f2aefd3a9276557762db817718cd44fe0c1913ea2e310848b855db933a251aaecc0a9086a575e7b48c02abab156ca6d55d386b63daaae8c21b007a21a464a55cf82820692ae6c35b0879026e020809aa517246447b450b8a0e4a2c28555cb84aa094c14f82eaab93219447d55c786b651daae1c02b027e570aae2c3ff005605040a495c38b9e1d1aae0cf4d011256fe01481f6ab7b33e47c54d2786a6004c4448d27017d324e1a98013192556ee3d7821d1b1d56e614f82e8ab6f169c27655b583d60c9aad9ccfb1a1156c610e95af88660cd2ad6c8692b5721ac01e55a9923223caad3c1f326ba1e32ad2c02101da039c3a0864cab4710b447d55a1858a0ba2acec58b121656742388143005e567e14e83a8ab3b162c151802f26360b0c174525f86f611b423782e7028600ba69dc85324bd21f61b18d48888321f4440443f80fe0c9221ec215067110ee36c889f0d2210fc45e843b110a2ae45618cbf14d610f46a1443b8db210ec2208d3b1a8510fe348889f0db22b4c5668ad71a4632fc53588851a8610fc393559b8c8e50bc05190931fca36d469c55998d0e198aacbc67d21b144261e5889f13f22b4c5709271088e3f8c701828d267204b48845595902e2a6488f55938bce003aac8cd9f1b42192c3f4558f86d60da400e4fb787ce3eda9cac6b52729563647f8d1aab171f8c31f8369113156261ad935cab0f2bfc1a88b6aa3a31d3c8e88744ab0b22bc4568b4aab074c9c106800eab031fe43bf81450c0955fe1d983b51a8a2d42abec8cf119a1af48f4557b8cfa1284855948eaaf30854a045577838e0c8cabac29b04f955ce21994bcaae302840bc556f8fae4a8aab6c1e50f1555ae2d888749df7212c77d8e42aad3242c56555679a76239aab2c1e30645558e55587511a0d421e3d790870f6155860f5878caabf17fc194555d803a14c2aadc2730079556614e88ceaaaf079c1fa8328aaab071413e803b200e554e3da87af0fa613b2aa8c86b11e9553e10d820d0fd54026aa783f507ee4022aa7c3292a9217f43fc88d4aa9b0ebc0b78118aa9710a401e5549810a0ca2aa3c3dd07b600baaa2c9910319550e3e98d8e8bf71e3425c85fb2a8330cc46a553f91a223341f487f8aa7b14fc6135009805e1fe4804553b8fe241e2634c7531c72206c634553990d223ec2d987b4a3531c048d4553791ca34746fd539785264e5a144c28f051154d608c802f02de0f9ca99c26b075132de32b8de9196d54c6a988b190f822f3aa98c7b90f8e2c6aa97cbd70f8e2c8aa96cbc90cfa2eeaa95c29307a954a61d783a9261705bc9855527a1862212a92c7b903b631fc1498310aa47138c3d95521977a4aac5fb551f8ea21ee43bb4e9186ce3a42a8ec6ad0d5200baa8dc5db0bba0c9c0f1800eaa3305048f9538b8ea64e2aa8bc3b12a2b04ec08c551386864592a88d1e9119e543e1538328aa1b1c2c01e550b923e3094179905caa13206c6ff550791ea3fd419e55059eb2210aa81c1f123b61e2c2c4935caa031d243a685830b9d53fe65992aaa9fb0a94a7dc14907fd53e615482a7065553de4408ac314d62ae465f8abb19f21b643488f23113e3ecc3938e932202239c0a982c1225153d63488f24a9e71f5c299852f0c960072a78c8f511e635040bb925aa9df305c40854ed87d20f9c1d1802f186e154c33c53a986721ec49d487aea9d710bc1d482cf11f53ee60bb8fb8a9d313342df8508a317462c30854e78d661adc01754e5801232341af804f1565538e4748e9d27d1538661d94dfa9b22fdc4518bbea9b3227c4548bbca9af2fbca67c89f17e14c1e9a694d9105e232c60b8837027a051ca6b94cf075e0ca413b9306a9bb22a45dc54db902a203c1678278a9b3233c1f294d7a69a534c8184961813201bc4b0896ca9ab0b3413c5031a0622d52a69c6af0d62))) (q (q (ReplayFast.packedGroup 6 0x5bae59d8f2d16a95ba61da8caaadcf2dac95f8b68a4cf0bc493356e58912003aa45d48b164d52bea578b36adc70d6455956e180fa003ab6fc5112db55b76053800eadb7121c27656d980aa02aab6bc37306495b561fd82aaada7045400747058e0a30eab68d6d11156229c5a956d196b622bc5f556cf83920932b5ac0512d695b368008b59115e2fa2b65c05501565ad407856c99fe222eab63cdbb2d155b16291858109855b0e015802d07fd552e2888487097d358648a88968e0b1764382800d1ac2552c3c18c5b2d8200f408981770cf23cbc2a98277097620443e98874ad830b44b5ec271038d5ae6218803caa97358438283fd2d7205dcaa556819fe22fbab1dcbf717b25a04b1d56b98cf2044caa5564597ba4afc5f250f1ac8a43c2b1dcb2527ba2dca6b0c7052d7a148c288852509261edc6b087830fa61f74b5c8f2f2c9e00f4b1d81772c9e00f40b98627295a21d440881c502e610142108339122e0cfc466966d2d7e5a2c5708d2311122fb2b5fcfed11562d62b45d64111cd593e16a82cd1021358638296bd0a221494006849309820ff4b5d802b2d72072401680090f6e00f408b82d50cf2203c366964f0bbe401438c8d610fc607ec69a89092d163ccc2028bf111ce2b8453d96be9ac3358446a88cd121a1f9c0f18f509ac3072420287b71ac25a2e7f690f1ad162fda6b0cf331ac24e448784d619ac22fd2b5fc77b17a543c68788bd8ac9f002408b8679007a0b5447886f7200a23340e487b72c9d5af600684bf09761e0c2bd96b9ad725aee0bb816f0cf15ae601e8d39059a071ab5bd69d010a079c01756b58272045ab28c7df2907417c5aa47058bb21c12723cbaf17c6391c5c44d7397ee2fa477d8be099530bc46b947058e0a00ec01c800d09261edcb2887832906152c2ac85b10b4a16bc8d084bb0a4a14a43f08ca9086e5a7cb37874508b61d1a654c40519521d143a39301120e5ac60bd8b5517de2db41dd96b0ad670c8c194835d2975369e6d38880ad632fb458f8b6d069e49b2654c009080a56a446a91e9195255d40e38333065a5abcb54d6a9172d5abe07680ef027e0232b56cd3316795aae3ac879ead532d545b68b3b178e34cc58056a7972a1d645c956a59576332cb4bcb9716765a567148b00ab53108cad45483aca21e0c382803b007200340049483086e5a54b4b91a1005600b408b86790d9a16dc407827d038e07f4a1b87b72d472fbc7f69674ad432e5477d8b92ad2f1c14b2880390076520c21b878309261edcb4b86f50b6e203cb4984b52cde5a7e66d88d4ad3b31dcb4dc35906455a4e00684bb2a9e5a4ab4cc27d038d5a5e01c800d0012124c3db8679022e00ac09d813709761494291874711aa59bab4ac783007600347e387d3043612ecb49c1c7005a09f2a41d6510f061c1401d8039001a002420287b70e125a440798117005600a409c813b026e23548d084bb0652149429485110a461f4c3f087470b722124432827d038e07f4199832d084603bc5f78bed2d0a2aec4f2900115762b046658a8929061e7c43d87591e8e0e645a956518e0a00ec01c800d0012101424987b709820ff425f802b0a4a045cb4884372d261f5c33c86cd0dea16dc4078ca71e66242c5f78fed1fe25944b3888e715c22b7c53d8cf90eee22e4b2dd65b17215a4e382803b00720ff4004800d098200ac08b9691086e124c3db86790dea59bc46a845311995a463848678ad1f2f445d18bcf16fa5a362678e52ad17227c4538be8ad130dbc8f94d6197ce2f545ef8bf3257e3584437568198b23fda878cf332d025a1c9c890f117cd5a1e5e8884b179d5a168128888acdb2fd45fb8b9d2cda2f32b41c88117bd5a064728ae114f6348c3bd967f91022f52a7bcbe117862f7c5c98b37174a10eca7b567d86460ca41ae80888e0b1764382567b86ea5592b3cc375064559765fb8bad0db22f2ab26d65d1745592e5e186d9174959065f88ba90db22f1a382d641085a00343db964d0fba1f4425d964b0af61b3438293652cef2ea48fdcbf117ba2f9484b884b23f559d65f88bdd1df62f92b2bc60b212f425c5ee564dac8210b400684050f6e13041fe84bf005a16049b285110fae1f8cb3586cd0e0a1bd4b268bef1ace23540fd83a1038e07f4b2b8bf0ace7229c77d565797ba2f945e9884b29c5593636688b52cad3cce7998bd10eb22f3ab22c89f11422faab20c5d9085a124c3db96410dea5994b375641ac8a10b424987b72c9a592c29285110a461f4cb3596412cdf59bc5f75671979a4a945ce566f972e2fb45e3966d8d223bb2b35d3650d8a16e2b25c5df0f0610b400684bb2c9615ec9b286790d8a0e9c3d381c6ac831d143a3845b2c8159a65f78ff11cc1599e5d586d9179139865f28b1f17a62fb47308b3aac8b1764b2256619b76239ab22c42d09260ff49b296450d9a1bd4b30966591aa23341ef8916acc32fbcb308b96acc708340e35661880a1edcb2885ef2cbf1a445e35645892610b41fe800d26ca1edc33c9645074e1b14b2ac7a72caa071ab2ec6d91781595e5cb84052cad596e3488bc0acb30c8c19483730111595e5f88bdd17a6535c5d48bc72956239ab2ac1c917ca2f4c5f696538ea64e42b28ca35147632fc6278ff7113e239ab27cbef17ba2f4c5cb8bc70ea21a44794564dac9a152caa0564d8cf20e8c46a564b8f06) (ReplayFast.packedGroup 6 0x560cbda57bda1862202b2ac037005a09f401c808f09261edc38588fb2caa21c2bdcd67f0bb20ff4bae85e7098200ac08b8679119a552c46a808f2f72243437a8f512f7a1f9cbdfc35b2ee15ef62ef85e72f6e5eee7fa9774af7359fc2ec975d0bce130401584bf0a4a233446a85df2f72245c1f7845f08ca5ed40468fc32b055ee6b3f85d907fa5d742f384c10056045c33c86cd119a552c2ef808f0e1223b4bdb8bed0fce1edc4408ab91b0a2ea4307809127255ede01e9005001d2b265648882af6b233446a97ad922e0fbca41567f811e59fc2ec85e71bc2130425f96c507fa00ac0168525101e2054bd394db038a5ea4bd697b38df25e4abd6c0392f5a21d4bd8c70b2f555ebe3488bc2af5b177c42f87db29065dd4bd5d7790cf15ea608b955b0b6e19e2bd3c80f059e2052bd2cb6d2f47464c5aa57a1ad7e3bfabcfc20b038d5e760f081c6af3700dc43a5799917a5e5e4528b5484d3219c1348810af2b1d445ee578f95062f723e6d61f1f8e4b9438588ed0f9a516ab3fc08f09261edcb6696810bb2179c6f084c1097e5b141fe954b005600b4292978f0fb63cccb8997930d9a1bdcb3f57938cf21d1c0b28116ae275a04b89578f8bce177c2ec87b70fce5e4cbc786f90dea00f461d90050432401cbba81faaf1f5a04bc75793ad0219e408b81650e8e5e3abc8c03d2db3084419a833d06ce5b62bc7cbed2df2220455d8a7917de596cbc6cff317c95e2e0f68322af13244c3a58165034959fe5f8974d11c62b8453d8d230eee59fab89cbed2e26220455d8a7917de1ddcb2d57878b623cbabc2d6411dfd5e0e4f28394af031be4bb4577f809e003abbed55b10215dee1368814aef305b4088833d038a003a728cb7316c22d94b5f8e50a43f2f245cc8691243d5ddeb5a8328aeeb0cf419a835d26555dce5d38bc52ebe350abb8c3352edf003c10b803caedb134c3054e9d9d3a23aabb5c21d06795da629285230e895d9e5a7840b16cd5d96a439392aec72d642058b70aec3212c773575f96a6102c5b5575d8d563782badcbd51722596c7765727972a515c5e24f47ae4e22f47928f46aea32f745c18ba91d622f92ba6cbdd10962f92b60c3710649023e2f2808e8e0b1bd42dc408f811e1c142c396c10e0a161cba1c5d909815c762ac95e6ad831e0cba6526f885249ba88ac26f1029023e2f285d9011d3f1688a8ba28ccf1c244328fc4811f1c1404785870cf6101424987b71bc2378c3c185110a461f4c3f0971d2e861a9c01797570d8a179c336866b0cce16e4bad8bed001e5d44b60841b00795d6e0179361075e5d66135800eaeaf593c137975590222054ba9c55910e95d468128883157232fc77696b0ae8737842499742ae8f05cc01e5743882e245cb378c3707ce44f2b8ec42d011d5be6b8f8bec811f1c142c3971d0f061794ba69747011e5c743c187050b0e124c3db85d90cd6378c40a87e1187609b401786a72e854c8eb7c8bae8c031804991574f9e462d22ba1c67b29765a74b5689172e855d362ec91a0ae972d5c7648b3cae9333f44405747811e593c382866b101e5d164329602ae87534c365408f8e0a199c04757419216377ab9fcb251682466c583573d979a2e745a08b7324162c1ab9dc6a7005d5ce667c972d17dd023e2f2808ead632e54b588b9cae6f3b2459d573597e249547968eed1659487e5ab8b3d07822e645ab8b2116062cf4035834705e2487ab99c2f119555bb67768b9aad634afc5c956ad828e5ab274ac35b064d023e2ec808e9cf731dc67a408fae3a1e0c38285870cf6101424987b71bc64c8c8d085290a22148c3e987e11cf6023c35285df1d2a377c66d8459064652eeb7d905f24ab3bb45a34e95ada2245c64196ed2d162b84691968517d9115e22b84590e99023e2c39255028e1b2c01794bb2d3a0234047804f03463a52a5dc9130e9a05a4a5d843705a20b3416382ab07f601dc0e3800ea4ab161c249966f0d4e00bcb58867b24aa5cbcb7d5731968e2e747968b2cae5f2fbc4408abb19f25cb659d8ec916a95b562dc803cad63244c3a68169034a10dcb9582cd058e5b52b56c149065139ee2c391a11cf65ac29f7c9011bbd39ee35286b1186e161c33d8493086a108c0d485e71cf6023404491e927dd39ee2028e7b2e3e2e645ab8bc9001e2dbc58195572d595c7e7768b96ad63161c8d0971f0cd65ac2b95c35d064d5ac62118405295a16e447796b10e995c7e2c3867b09261b2c0a3814317da5b3420284231cf63bb4b8f8b4717360eec5af572987820eec5945727969e34245b3571d8bb25c72b92c1e7001d5c8e48a8d34ae435a04b6688b915a629ec3bb8bd2ae272fb46e096812e255c7e4408abb19f222f45e58b71244e2c12b8ed7150e095c6e4858ca6ae33242c820571794fe313c66a8ac1110217bc5cc57158bca3782b89ccf92e2322e45f7570fa07e0f9c1f483a1005e15ec40a570d895a003ab85d36106515c26b8184bb005a536ab83ce9d257d59c6b388bf6837f06fc45e5705add62fc2b81c57b091212eab80d69d06b215ec19396b50cf15bfe5ac8bf7164611f459f56fd91025bee5ab8bf51e5a2cf2b7ccb491e5a2cbab7bcba9212e1852b7ad39b06715bce5fa8be7170a2eac5ef92bf099e3a7472956f187762db2b77c2f1076a0e62b76cb5b17d62dcc5f18b4117ea0bc41a287592a4d)) (q (ReplayFast.packedGroup 6 0x176477e508386962c0277ecbf12e9a5b343db9703097600ac2c08efd2d26521c33c86cd2106238ab49d2352d2630ea77ec02b17e25d3427886c52d9a1edcbbc8efd0d9a19e42dc94872cdf179cbd540e5acaa023c3c18191022209fc2ec80e488d3015400740e589261edcb59966f0976160401597030fd611a4016976b01ca339c01e82e908021bd494983370ca6119c3a356b389261edc489966f0976160401597030fd60394234d4870cf21bd4b6f803d043a5f143da40e5aed600f437a87450e960cdc072865284ff064408882ed2d9a59543c1808f09261edc2928523096e1f4c3f084b50d8a5accb4e97312dfe5becb7e8ab91dda32fc3488bf12e9a238c366827f20be2d3213fc5230a221494047827f2ed219e43a385b92f9e04dc233846508d200f402a802f06760b2c155427f8a461494797803b0b5e5da43a381a10346119c2328469005e0aac13f8009038a02ac19d56b3ad9a244cbed87450e9e1b3437a8bf12e9a238c5708d232dfa5acc0a091d12e5603141ae80772ede0ceabbccb572ef25bcabc0cb59169a1a445a3577988162dbaba7cb5108162da2088c2ed0322595404785d90221515e0ba9456accf599c5fa545782da19e2946cbef0bbe2fb4440966d17522ae4ba68cbf1e462f1a088c0370f0604443f09456822300dc3c18111251a515eb499592a51b1e0c2928523096a4a34b4e9482822300e479780370f06124c3db94572d26003c08880a50cf20cdc36686f9067e2fb44448bf115762ae46658cbf2f465f42a2bc91309261edcbc097e09ca339447738b592e9e2d32961c6f90cf205943a5424ba586092c23842eda8ae0bb404785d92e133f1cb8197092f7220547b4977902ea19e2bd4cb4d2f431b645a4567196820d145b954bb88162d52a2bc19105da30fe2ec955485db0bb40c896550f06124c3db85250a4612dc3e987e1096a30fcb4e97312dfe5beca2b905f169a1a44a5d54578fc212d43c1969d096e5cc43e985230a4a023c24987b7251a515c36686f30dea4c8c4408eed15762ae46d397b50d3234a46c291690c16183c0489671067e0cec01e821724e959c6bd08b5b16820f04bd454578a46149425a87832ed21d1c0d08469005e0aac1368c3a987f5f9461f905f2e625bfcb7d902528ae2d3261fc323067e177cb388bf52cce30fabf2c9130e9e1d1437c86f32d665cc4b7f93232df63bb434c90250d9a220455d8ab91a523614307860b1b4e5ed402097a116b65ca4bd457a18d9a5e844248671101d5ea65ad8be316822c942699162aaab5c0c25d9709101e2054bd3802b00125ea401c88749a231e6447142edacaa023c1768d110fa6555463b83590af60cd43d3880e9a230bb40c89655011e3444bf284930f6e12dc3f084b518ee5cc482f96fb2dfe2c2c5a68b270692515a688c2ed011e3444bf2c7eb2fca55562009554afcb31dc1f5857b2fc72054a6d81c51bdd344617685df0a4a148c946808f0bce4c44688929baee24a6cbd5528d8df24a32176d6c303225954176955509261edc25b87e12fc3177cbedcbed2ce3220455d8ccb2ce2220455d8ccb2fa22ae465f96bf2fb65a2c1a7840b161530febed8b5717e62f245cc8b6f232630fc95257dbad7e222455d8ab9199632fcb4597d108162d645a68b4708762d22be8cb5f16e24a945b242edad860644489965505da55562ec84ba85db0fec3c1808f0a4a148cbb4874f0df21bd40a083ff23a20a6cb95835d102203147fa833a8323595417688cd11aa4fbc04785d90bbe179c0c8955526225a94366870911da5b7cbdb97d109761facbdf8f50afa31edc3f084b523d22fb4b428ab91b0a5eac048860f17515eae01e97c9001d5a9647d97870cf15556b2a8783011e055490f880f0ce223ea90fd7c500790646b2a82ed260217642f393ef011e1c2caaa800f11f65eac2ef81af0bb223541d9808f09261edc3f084b523d25f7c40a867717da0534b42902515722b0c6c28a6b243e02840bc817b03222ea40178281178e3d545aa8b9716762db4bda911b080e49b290fd6a52d0943265c78b331c522be2176d6550f061d9404784930f6e5f4401b870b2aaa1fbc2ec85e711ee23ec007921f120e5f6c29285230fc212d43a382ed2fbe06540b3802f05020aac19b83b3067e2fbc5f68b5511022aec67c88a5159e22f42bb90c8afbb0e741cc82b904c943265cb88292f6a432290fd6550f06124c3db89192fb61f8425a969d1fca5f7490f8bf2afbf20341368679020e00babeed69d1fca5a9444057db811e5eaeb8197ab10295f666d38b96afaf2cb49528b32aaab1c2c01b80390f0617642ef85e711f6003c43887d30f4e12ec0e3802d2aa95f561e58b42afa31764be8495182762542be9c23d08d55f46b2a8783011e5f3437b85e711f65f14be786790b6200f2be7c117005604dc25d85250a461d1abe6c4932f971edcb3757c9842e0cf2be3cb931716383c5ba57c5a00e30eabe1c06b1b4d5f065d0869117155ee6b8197b1af4e00f2b3fc1bf178d5956b3f975d0bb2179c46688d5098212fcb6283fd00561494bdc800f2f66595440a81c52f623d4c48b57b1af7259fc2ec83fd2caa2054bae808f2f610776aed81dcaf6b369c0988eecacab59fcbae85e70bb25b141fe84c1005612fc29297b92f66003c29485df2caa233446a891707de117c232808d01e2) (q (ReplayFast.packedGroup 6 0x5b7a176c7831226179c176874525861bd4b6fd6df243d5af6b5e803ca43f487cbdb46ad8d5a46a637b91a90cf252f4b51c113007959fe01e8271042e071a9d3c3d9236e4e9a5c2c0e51ace1e0c0478e7b0bce124c3db94370fd612ec7b9802b0b0259fcb5197010bbe43c45f8964117095a8e48996a323a15b9640797a710e959fe072808f1cf6179c6b394370fd61e0c25d802b2cb20ecc2c084930f6e5b94b808bed11022aec6658cf92d662fbc450967eae034d9400756e5811e39ec3f587831ee6124c3db86f70cf21d1c08981a52d475094b50c05b2aab5f645f654378f0612d49b0970b07520eacbac8bf89cf715ec1fe93610f060ea41d5970b022a2fe413596e481cb0394a1b95552eba233446a890b1cf63d44ba14e7b8bb25554a1b975d01ca23541fb91e90af60fd44668909111a39ec04787b7097e1f8c3eb8d0b237e521c0fe93df0cf25c9c3668fef2b2a5b44b3a565fa8ae02aa38ac03b0e29594610e8334aaab1764aaa80e5286e12fc3f19738aaab0394a1b84bf0fae1f8c29284c11bc239ec04787b72aaa00b4b91837107fa342c8df945703fa4f7cb8097270d9a3fbc40796a2aaab0394a1b84bf0fae1f8c29296c51cf6023caaa8525244555566f083fd098200b401596c305de597c0fb81c30382002440a97b32f261b1437a82d7007950de2ec965101ca1f743e887831cf6023c24987b72342378cb81802b005a50dcaaa88cd11aa22341fc832700b65a82bbcd09717515a86b688d0b237e521c0fe86790d9a2fc4ba696a111c62b8451c85f2ae7339ecb8256518bb203943ee87d10f0639ec04791a11bc65554b284dd99bb20f048cd5721911a0dac8e856518b0200ac3ee97031bc61e0cb9097392ca15dbeb9a8678ae731f743e887830f6e0dc419385df0bce5ce4044574b8c92488ab9ccfe52e025cd63669676ae4300acb61965f2ca31f4436287dd0bbe179cb2884f10e0a5cd4bc997b32e415cd6445889125865dc2b90d7712f560dac995565f8bce374a73dc0e52cbe39ec3e887d70bb212fab2fc0e511fa176446688cf0b0e378461b9655854a4682a45c905194d39ee2ec808f01ca064424987b72cbe130425f83fd005600b429287e31cf6241469588f711ea1004385924708da11c41be81a69cf7595473d9721169e522c5a88b470ea23ca2b90cb972e422f5c5f08b23167e1d44b97c1d91e515c8645297099e3a3bda73dd655005a179c73d81c903ee070c40a8f332e422f5c7948b9aacbf039404787830fba597c48288f711ea1c2c38497c52f7221c2b2fc493011e03943c191a10fbe179c73d8b552cbe5c24b8fc5ef172d5c2651c8ad317de229477b56edaf822eb2b2fc0e5011e59560c895ab972e5256b2f8beea4735ebc5f04e7b805a00ac6e996c3120a0dc469588f5064e3d3406e924708e5374e194832306ee02220c8c90324710396072819109261edc5f686ab0cf65c7a496c3f5125931e667c8c3e832303940c896550fa617646f146ad923223dc47a870b0e1256aa350d4951a1118067f688bc832306445f6424b9a12365477341918322039430085870cf659543c1808f0f6e31e46f187eb0d5a180ca8e86a1122239ecb7682e704960ecc5f787b71fda5d22125c24b08da0de40d3900b0072374c2778626addb3a544408abb19f249545f74e7b91025bb455d8e7b2e715bb64408abb158233e45448bef2e12508c92a4c798b0e19ec3c184930f6e12dc3f08c78a4ab3fb445e972916b62c9c9168b4298f35bb4b9a92552e965cbc63c805b11022aec66585f5172d5d2ead98880ae5f3bb45af419183222fb277bc8bd2e522c9c7018b4283230394b2a81911dee12dc30185870f6e1fac33d974b1cf65cbab84c3b305365c2445e884910224002ba5c67b11022aec67c974aaecb5ca4bea8b26ae9730fc5f75709917a21dc4528b4516a235ec5a44ef78b0e19ec3c184930f6e1b2c77b8bf3173217bc51c8ad32d5a5d2a77bc67b24aa2204b768abb199633e476496ad2fad064607296550f06023c3db86a11bc61f845f686f70926064447b867b0d425bb43538907187e24b456990251ded30fe5aa8d0916d924b62f3967c8323161c353802f05360ecc350867b09260644b6688811dda2aec4968b9a832319ac40a40e5acaa064407288cd11aa30fc3ea97ad2caa30fc3ea819101ca233446a9779011e2434bb787b72e0612ec0158bed16aa2fc44408ab9197e2db42f391930d9a003c33c94871ed130fe5f68191187e595407288cd11aa023cb8497650972336c48b5765aef25c0c25d802b2da22fc4ba687eb0f6e220455c8cbf11c61b34bb28678ae13064461f965501ca233446a9779011e24343f585d90d8a5c0c25d85811ea2177c278870506b6179cbdf93930142560a61fcc3f2caa1f540c880e511aa5de404788d52e125dbe25c976e987f59540c880e511aa5de461f57cfa3262db2bbcc7e1096a5dbe8f49704aec32f0c5a6976116c95c9e849942c81930cd4064833cadfb2d142058b5c822f19e42f38116970b5bf4b41888117ce2e145d5884b0eb23c0ab7ecabb1572332c65f88e32d66212c5f08b93254a2f0ab59cbe9178a4a945ca5693ae4e2fa277ec8e72ebe212cba742ed92261bcc33c87450c625e2213fc05b065103962ef80e482235d3477f40e58322044417696550f06023c13f80e50faa) (ReplayFast.packedGroup 6 0x3e3c339966b2d79487eb4187052cfd384e66a9696970b1e0c290888d120a100c7c794308a470f2c5b6452191ee23d4384900710e1119e3e887d7097d0bb607285d905da0ff42f3970108ce0bb43f380e50a421764aa583fd2d8a179c333808f001e148cb3286c52d061c14356803d1f26090c11d82d68a47179c176846701ca148400787e711aa17641fe808f2a1a148c0e387cd848e50c2291c20d0fcd148623385d905da12fc29485252a960ff4b6285e70cce039404784930f6e1f9c291800f2e021b1429096830e0a00f435682710416090c16b45238bb20ff42f397010bb21304016802b092646a4ac98f330bb2148c356803b0e1223dc5f696810f9a384cba147cd8e8e241c0d2840305d63e3c1b3824c8a4717640e48f932e2e0ea437b8403120e1d12233c5d905da1304016954b07fa5b1425f80e50cce1f6c0fd852311aa119cb3296830bce003cb1f921e8a470bb42ec8667097e1f6c1fe85e701ca5c04b344521ad665d0a233c6670bb2130401684bf0fb607ecaa583fd0bce039404787cd170a003a176c5e7001e119cb3687d501ca176417685252e06177c3269683097600b432985210f06179c0479365170a5b7c01d86f505d254e494985df0bb2193437a865312261d2c0688f6888cf179c00780e50f060bb429285d90a425c0c2ef864d2d061764b8180e526ca4a32176c5e7001e148cb3685d90fa612ec2c0802b2e061e0c2f380e5011e124c9b28b852c925a0c17696df0dea1d1c3a2953908ce2b441d456498bb25f2aa9cd5390cf216e41d29648aa731e9c2db81c7074a19e25c2d1a9170a3e3ca9c96bcacdb179c00780e511aa17643e984bb0b025c0c3c185e7011e4d945c296652d065b7cb1fc6f50cf20e940e387a90f4e1c125c2d50d0762071c33987a711f5148e3c185e70a462e1400785d92e0603949b2968309761604946c5df09e21edc3f586ad0e0a21249468becaa672a44400528d91022b045449750970b1764be685d90a4612ec2c085df09e25c0c3c185e701ca2e1498096830fd65c0436287051c4f1ab40074b858bce003c29187830bb25c0c072936511aa0f7c33385e7097600ac046808f09261edc3f59665235254340d483b1038e19cc0fe823f048223ec078884917da220455d8ac119962a2459d8be52d562e4c7148afc8a47176407284b52a82199c072808f0f6e1f8425a85230bce003c2ef8493170a59b4a7b8e2726ca4a32713c4932cda14ec33b971307560ec48098259053643c45f6974d005e22041ee8abb2d262a443ac8804970b2e14338867326ca0eaca8683b0970b23dc71389192e2619e4086802f07b654ca291c5e7001e12d43f087830cce039404787b72eba148c37a86f92e71148e29180e5011e1d1c3a2963f08ca06845c2578784d600babaec6f711ee23ec48388492e264d9433c810d005e09ac0e381fd17da40944418ac115122f94b558bdcae275e1c33b96a584ee0ec27c3d3611f0e5c2a333c5d90ccd50de1ec9688970b54cc017466781ca023c33385871bc2378c9b083ab022a50da333c08f0cce149425f85df0f062e14326864f11220c9c0658d0a970b199c29284bf0f06179c5c288910c923d325c2c08f0cce149425f8783170939ee19480e306452e162ef86532e560d7406583368d5b00f410596bc8ccf03940478e7b0bce359c24987b7170a130425f96c52a9600ac01686670fc61f5c356800f26ca5c4c1d98f332d022f4c3bb8c4f15aa5a945f757138752070c6e956a59c72230cb1dcbc70d222e528d4c1130e165a92356c5e71ace0644b41800f26ca3ccc87886c50e0a00f413883a907660f645f882ef2e9a2f7416b81fd0f3e2fbc5428cf92d91199e5c284c1005a00acaa584bf01ca023c73d85e71ace124c33387db23521ab4488800f26ca5d74b1d83d9075209c4174846d08e20dbc0d3563bad021edcb1d97932d6743c45f6971311021d4c55d8ccb2d655e4e5ea8bd717222c645b38bc1069e50aabaec039006e044c43983b12eb707143da46ad970a199c0728d6723521304015954b011e39ec2f384930f6e1f345f6968111025d0c55d86ad274e29e40e4877ca3532e1425f8667098200ac0728d67011e39ec2f3968323525d6c00783d90752179c0e193a6aeb7244cbb486f5001e5ce601e82712e715a4e5f38b6b163a0d3cb495759978a3c8c5d35717ae861dec9c8971717322fcc3488bc8ae875d6c5eb46678cce2e14260802b01ca359c0478e7b0bce124c3db87e7001e4d94799974321e25c4aba1c1e30bce4e9cb2c89192a1a23dcb9cc673076158eeb1d8bf48ccf03940478e7b2d062e1425f8529098200b4015954b2d8a179c24987b70fce199c00793650d8a1c14bdf568382261be433c46679ace1bdc33c87470e8a044c48388fb034a199cb41972783c630eab41cf332d020dcc42497c5284a0bac02d824d03fa5c9c3bb8a77189e321456093e92d055c9e5ea8da71721199e33397b0970b023c3c18b850fa21f7424985df2e4d54361d282712d4a5a44a8657279a160d7c048832700b62ea4b938b96a317133c8c557278be628d46c29723a12e1842b50c5e72e012e16072808f170a39ecb5085df187619cc1d881c52ee95a863e985e70f0612ec015858109261edc33c8c3b02265b7cb9185b90f52071c1d296a106515c8e3d381c7074a59f2b6fc5df0f06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bf45a04e2791062aec67c8f2117dd35ce230878110321edc6b985df1c4e4a6c015857f0b1616145f685e70bb24e9c878967d07662fc498d966b0d9a4a4ab35d7890cf14c6e878888115762ae467c8cbf11765974333529b90864d84b85936300520a741ae938d0bb20222713c6c521e220643f58bf12b12508c2bf858b0b0a0ecc71386cd0cce2b7c67c88bb17dd46a6ba688e49ae72fb423096d526361edc20b959f1086162c2bf85850bbe1b1487888192352179c20b90f10f6e19e408985e5253616e461d851b2de607f47c783b32cd6220455d8cf9117659746b956f3867a0cd41b1965eab3f0f6cacf56d5a63611843db87eb0bbe105cb7988430afe162c2c297cd2daa5b662f28b852b25389e2f38679022617942ef84f10b72389aa57ca910ffd4c6e878846110321edca5787e10bbe2fc4b798843005615fc2c5858508064c6cb6a86cd0cce2b7c67c97e6adab19e408985e5074e5b64b6a56f3853a0aa498dc5df07522fc4202974d2de64c6c44057e797de5e1659d8c1316d952be87887b70fd62fc4ba694af108600ac2bf858b0b0a2fb48128eff0d9a19e42ef978921e24094bc2578992261d143239788a95f2fc4a57829d05520ea2bf2d5471aa95f867cf8e02ad472dd43488b7a88c3023c23096a30f1a1794b9c8c37207e0fa401796a18aa65a82b9cc2a52eae5ce481f56a3811e1e3433a8461011e1e34beb86c50fd629ccb519665186e0a940f497e0ad475f5c53986a5119a235448683e907ce0bbc01781f50b9a07042c6854b2bce5a8abf0d38d18715f6e20d841900795a8e1d882d72d455f5e6b381f3186d118623085e50bce5c042ac8677187609dcb5288112c9e21d2bead36504ee071c2ac881105a621d2230c46117e1365e6cb88e488c3118404797d38f1a5f460f58c3aaf9b2fb487891a98d9a46a2230c4612f9619d60f28c3a8cd3148c5f744618f6e52bc3f5808f08c21e3453985210f1a29cca5783b10752043433486752f62551c2c685a90b9a00f42ef871488c31edca57808f08c2044c3c68a73076152be87894af17d91186be587b72f9a29cc1d483b102765ec401785d908c22fb2a7bc9b5230111861d981f5038229cc3f586c529ee00f416b846308c254748788bef0f6e220455d8cf92b5622f2a8ed73b0a5553de04787b70b8e152ca7b951d22915f3653990f1054a2fb4a5783a8af97023c3c6575987b63e3c072566b8e8a11943a354f7ae9a171c2a5858d2cd65cec26284e129ee22045608ab9151232fc729975917d114ae3a5852b0e9152be2028417295d5d0e1b79624a6372ae465f8ac1151223947f088772e851b2e98d86caae771a8cb9d549ba93607d2b03c4172c0d5f061e888bcaf7f208c60e49c3929e270c17157b990963c022aac555007952260169488a95f4094b428ab91a4632fca5756e7a4de0eaaa57d6e711ca52bcbdc92bf22122f82bdcd10917d15ec61528402adbf1d4c5e9408f8bb25b7cb8a808eaf5f47a4b3e577790e223eab6fc7830bb2023c2c397772dbd5eb633691deadbf023c2ec96deaf27241c6e857778bca4682bb7d3611ba5148e45e852316755da6b5587a3099e2e02b6ac6c509e25b52baec7511af55d0e5d68b871af62f82b9cd1150cde477a261c7d10fae130ab9ac29b10295cbe58f8bef17a62d5459d8b0103b20d1c6a85717aa8e0eb2b89cb1f172e2f4cb978b3a99233ac42678c909bb7242c6ed56df8cf6124c3db96f8ad8b4764569408f8bca023ab59c36b2cbd5a4ead58c3eacdb1f7cb7556498b6e21cab1fc6f50df200f2b19d63315a5552e1ec83712a9558ce53d8bd32c663fcc59c56339fe6439458e554b87520b0c236553986c25f4c6f7550da6225dda949cdbb0ccd4a3634886a09dfb3bf4471521f914e2f928d4cdb915c2199c5f84efb97ca229c5f84d73a1e235ca719d5ab1171384e1d2881496372c6c4258b1c970b083419a8247038d199eba688e28a4b229c77f452182260ec2260c5b30b6e1ed2176d6bd043200f2072c26b038d023e07285d90bce2e141fe9701170a1764260866705da12fc294852500560ff42f385df01ca023c2908f9b119a22344848e1328ae0cda709c08d035238ca290c5d905da119c2908b85098200b433384bf0fc607ec292802b2a960ff4b6285e701ca023c0078e131df60eac089928c9df7329c2014e138bb20bb45c284bf0a42384c5f790f10bce119c00796810cce130401687e303f600ac04685290a4a552c1fe96c501ca023c44689151df6044c1d5867907661b345f888bb2e9a3af277dc5df0bce4a342328e3381e23bea709c5210bce2e142ec82ed08ce12fc00786c5098200b433387e303f600acaa583fd2d8a039404796830e0a4a3401e840304e2243c1d886732ed1148617685d9170a12fc3f185290a4a1304016802b08ce0394333808f092646a471981911e6607ec2ec85e7011a1edcb40800f0a4222344828bd303521ddc0788e1314fd2e162ec82ed0bce03943ee97032e020bb42ec8783234200ac2ef84670fba5c0c2f380e50cce023c3db8b851f36233447e888b111a24240469293035258cc77dc0ab066d2e1617685d90f0646842c0802d0056177c23387dd09e25c0c0728667011e1edcac98b850d8a177c90f8be51df64a4e089976e9df7177c5ee8bf121e25cd4b3596bd03fa590477d528d8756) (ReplayFast.packedGroup 6 0x61ce1b08417067561c667c8600b0df00bcc36c1ed2d3961ae70e9621ac42246ac19c1f7038660cac34c2cd0755619e17889c0b0cb023c2c6586385e228f2c30c3612c51617e39981a32ab94fe69fc8abab0bb0024044585b86da07b41264f7f914e3dfac2cc3091b4d615e1b094131faa003ac28cc370d5e6142c2acb4d05e22ccac29cb770db22deac28d1e9307d613e09682e0b09b209c731828f1f39612e55b8ae0b013551cc045849849a084401e45978b42165ca5b5847861217cac22d3e9057a2392c21c82707863e72c20cd7b174d60fe0f69422b07b22e4a109780abab0034aea583ba46a00f20f0c1e104da0aaac1cc379034611d2c1bcb511a122da2c1ac55326c960cea598553102952cea59802eb06319ac88a47298e4630942c98a310e5160be9b28f7d0aa6551ac16c89f15a64424c15c40d2559399e0138c251466399ac14c85509aa1e72733cc0f0b86399ac13c5c30e4560960fe8334b0430e4441398208e53303c2e181810e51608e41297fb3043302c9ff581f8722302cc08581daa8e105cc04581ba53e2c9ac07cabb15822ae467c9803151232fcc089405301d4e1e4408ac314d62b045448abb199619ec77687230ada4e1c42a85930f394e1e33d8c370be21c9c3918281270d58f6c048fb72c7960668f488d4b02f35ac82188e6a1b7253c86d872ab0130eac1d4810d3011605667c98032559604e8928fe105660af41175811904e0f347ce580f913e1b7436f8c0f184a1a5c1e788bcb01b080c42b93e8b01715dc3bb580984de00bac03c8190ef16016351858ca7ab2b1449a8abb19f20f3c9ea88bcb00733e453c88252a3e15cc79058018ea22aec53c97fb157232fc5608a89280a33e466588e102c21e742cf889f2ffe1bba9e2c5530b194e9616f93a487a70f4c9e25419804e30945198c0f0b86054c3954ea78f6e124c753808e93e70a64a0c4415806a47ac4f982f708294ab69e392acafff1bb46078c252ffb1a6c91e88bcaff7128c4128776aff3166c92857f79096229c4418a8315762b0455c8a89197e394c95f859f081a058401a89a5040e06ec52457f594f233e49f157f38b12023abf8c1652fdf04dc0d254079ca6167c721888315762ae453c8d29197e21b471b92bf02c20af48de803521ee501abf6ca0f09495d7e0ec938aadb32f747218be4a9ef45c419b547bab125b0ca11541597de2d54a528b6ca54f0d3c1a88ae89bbf36ec773446188c22fc262bcc571c4536de6ef941498c71254a3d446197da35cc6318db7105e1e340e484610f6e4a9c0f881e503de536c61b85532d3e2cec5b68345295f220c55d8d291c462d52953cd7318c636dc417878d08c24a9cb7583ef282b07cc61b903ea54f20bcbf696eb1bbf0a9441781eb23d2154ca6d4db797da318c6b98db7254e377c0f8942307ee1fe43c652a786b20fbc191878103e6420661b88d49bbf4a9c6db974d08c25b4463187b71dfa46a4366974f2ebe1d646ef88190ff220e43c086b107ee4d74194833f027219e4444853b295e2aea6efc4612da246a4baf8efd0fd636dcba68c631ae65fb48f486af119a245c2e6858d0a765d3c3db88810eb22aec5608a9115121ffc4028e531c860a1c15c81b914920e3ca7b82629b6f5fbc6318db708c25b449538ddf2e9a1edc8d48667080a1b34b6c88190ff2231446394150a76220455d8a9117ca42043ff5415a82a19e2b6ccddf1ae65fc446a8f5304761e326dbd7ef2e9a1184b6887b71b722a4c57091a91b6e1014ba7975f10321d6440082592db136debf784612da246a4baf974f0eb21f84b7e8efd2e9a318c6b987b71b6e245c46697f1986e07bc3c64db78cae1c746db8161151235ec3ce879f099a0af437757ef88c25baabf6c8d5227a1a9448b57e980721be479a446198c611843fc83e9021a20bc3db8bed243e36ec8f191a8adab2a5457156c79dfa3b9cbb086d916c1318e5f88bed2d8e318cb5f87b72daa5fa444051c983e247243c657e9957633e40f89423076635cc5f78fa311755b56b6a96c718c61edcbf48880aea75d4c40857eb813e003abf4d6bf2fd22fbc55d8cf91ae65f4c40c878110624eacb4e8b6cafd32ae465f8ac115122aec3db974d2352104420997e917c22c8c5f485df234a1d647298bad23d60be452457e988261044ba68ac115122aec3db8b1f17ba2f948d28e530bbe2ea48f582f92509471e3c091c6afcf01fc19557558eb61e729d3d275274e085cbaa57cd85e22cea629cd2919f2314abc4c8191e155b566318b54ad8f318cb7587b716aa22046b98abb19f22cec5f7942110321794b38c78d2a730794ac95415826e54e2629d421190e20646295293925628cc9494f0b93ce2b841cb88e504b23c2a9d3c1c524e94c6e1e082f1072d4a6e1a4835315d54a4e28385090ada1712713c183184d35ce3bf808e98c71edc23088190f0235cc41891f71066043494d97e518c61f8494983b317da5a145f88abb19f23e745f74c63821a5f942ef929b1032389c5f6929b021a206498d8be317ee2e245b9967116822ebc1e58883159e2b0455c8a891b0a318c3668e0ea6372fbc0868819113e50549494e27821a05246aa83ab080a2fb4b9d8e272ce2535cb63529b821a4d84949c5e70bca0ebc723c277001d318e43b86790bbe53844058c631c8d389e4418abb19f219ec7138bf716e6)) (q (ReplayFast.packedGroup 6 0x2cec3a887b71d4e2c0470d8abb14f2547c2ec88191602398c0ed8e1b157634a41a58c17023e22d45cb96070946306c1c18c351296459446889ed122e10e41eb46f384fe3ff404b88131032305c08f8b3b0e3a22d43db865716020d2c4418abb14f2332c63f951f0bb2076c5cb84a31836009c37991449d4f1aac61b88371e66501c7538b369027025c7fe84610fce08843db88131e662f742ec8b3b278b5d349e29636a80f5d341108b3b29a64f1621c8b9716022f941a58e1b114e2b0477f8a89280d3a9e57e867b0d563a4c5c94813811e11843f28ea72c52154c40993c4ac531edc23087e504fe3ff40478ea72d3e4e1c4408d2311aa5b5c59d560796762c045cb8b55069601ac45582f10ee54e1e48b88cca06f51e42e885ab101d3a9e13f86ab0cf6025c7fe87b71d4d3e4e593834b15d93a9e59d8b011d262e5a6ccc6af1866233a04bc09717d930664558e91206d025e5ee84610fce1f9413f8ffd1d4e025c5f296290f6e220455c8cbf1efe177cb204097812e336c6cc86af0aa6023c2c688138b8e5b9204bcb3b0ea258a43db8097102618d4440964117522aec5608f851d222a240488b5527d207f4b034813812e58a45e3837900361edc4098c17033a03bc048888115723614bb948138f6e023c46a87510d5e30dc173888115822a249f4879d03fa131412685311f2651e42e885ab1025025eb148bc716761d4427a87b710aa215c60c86410c6a22045cb964117522aec55c938714f2332c6c2904d2266235440c8c171cc6547c08f81db1836309404b8c0e9d2322ac83e4c1990ae2154b148bc706f2006c3db8c1911aa305c0ce80ef0122220455c8d8522663a445d44c1989ea1edc33d86ab172e220455d8ab91586332c6c28a6b18320244bb9d1332215306607680ef00b605ec2fa87270e5a128c36f8c18ac530de4352890d034614ac37a86f92c5200f2753cbed1d4e11847998ffd0fce08843db94d3ae9a2f745b68b3b17ca0d14a694ea79d4e2fb2bb0c2a505420932753d7f32ec23ff413f84610fca1edc5ee8b6d16761d441a2888315762ae46918a79197e3a9cbfb8917119a30d4bb957f78c8e5b5c4638c17186a067c5aa87490d9a5f3ab6bcb6d2dae30cc7858b54afe75d8413f97f3122e2342bf9d7611ffa09fc45a87b70cae2f745b68b3b0ea20d144418abb157229e46658d2913ca32fc813811f11aa20643bc951f03b65fcc5aa88ab08160ed477397cf1a3a266487057f3833e047c38e8657021a052c02d8081172e128c52d85f0aec33ff413f87b7186e5d841f39772af432da41a28b36aee72f7459d8b550ea2220445582f121855d8613f86a5122e1ac486f4f0b9156102c1da82f11e153ff67fe8beca7c3177c20a4ffd84fe3ff41f784610fce0db43db96c711aa20649f08881157629e463f8bdcad8f1abcc368c369ffb09fc23087e70f6e177c7fe891728325d34a0c985111a20f94b688881157232fcbb98efd2d8e5e84bb04ffd84fe177c23087e50fce08843db8ffd2fe63cccb1b57f388c21f9c3f2827f2fee5c9cbf957ff8216003abf9c3f7284508fe2f2802b30320fdc1918329047e01ec09c800f0cf2202c0e34ffd8f6e5ffcbfb8f33301e47a4bf991e90b9a006c32386a50a6260542c688c730ea17947fe58158a96153c279580f8d4a235440c9801a806508abfbc6a5182e023cbfb88d4afff191c1b9807f033e3f0abfbc6a5269a47a446396d78b9a4f12b35c8d52dae01fc60b5637ae9a2f745b68b0117ca0d44a69c8a72fee3bfaa0cd4d3269909fe5f8846117a609fc2308bed0fca13d43db85df17de2f74a6b8bc72c822ea43a8888115762b0455c8ac31a4633e4c018a89197e29ac788984d30525014a0c52ad8bae2e5a13fc46117a62f7413f8bee94b7009c379ca5b0d3d10562f285e72b0509fe2ec827f17da1edc3798881113e10e43db8abb15822ae45448cbf1b0a50144738d6b0bbe227c3a88ba90c1e182c524815d00921052379cbed0f6e22045cb871d17da1edc32b8abb15822ae46658cf930062a2465f94050de62ae465f8abb19f21d447f0984d30011bce44f875110aa177c5d4984d2ffd19a613b81c684ff176413f846117da2f745e987b7172e2fbc44f8b6d178e220455d8ab9301e32fc6b5866884ff17642308bed0f6e09fc36686f317ba2f4c3a88b971752220455d8ac115722a2465f982929ae19a667c875111c6239c5b6885717de6134c0a427f97ba11845e9827f122611845f687e50f6e2e5c334852b02f6177c5d494d70ea222045608a8930522aec5628935157232fc5f7875119f2600ca02984d16da2cec95683452bd519a633d8bed11022aec67c94d70cd109fe5ee846117a62e5c3a8827f122611845f687e50fce1edc4408abb06b6332cb1b852b027e6124b6185cd064659ac0e485532d02398ac24c13f172e58dcc249877005d04fe09f8141064961de0f685e71e996126323801b033e06643a2802f0b9607b419182a1309158de33d973b0be207b471a427f88c22f4c3a884610f6e2fb43f387e511022aec5488cf919962e5c13f963707664d841f185cd2cd614ec2a990f12d025d34b6487ff17d158de2f38881157232fcb1b90f12d0246a4731840503920eac0869658ac6f179c2f2800f03c609dcb2c9637065109fe33d86a32e7617c49b081ed04fd61d635185cd0e89) (ReplayFast.packedGroup 6 0x1e346db8a73102a154c4088867183e3f243f594790bb2177c33b866b09e640fc46696f3054a23bc017803d028255c211fc247047e35cc41798910f1a5754a9c423f848e025c3f2823f11fe1a94295924110ca219cc078679100e4c0211fc247012e0e5404b823f10ce21941238c53283223bc2ef835b310e1052629c097048e08fc2ef8c530bce17945c2c865170a305c4038679020e04ecbc888ef11a12e164338865119a23544778f51007a003cbef8b8498a7179c2f28c370cd620dcbbd800e953302a401e423f848e025c11f83959202441a11fc097048e17643f287b70bca179c47988fb15320e546298c17001e078c11f4c53b032154c407451b8ae6602a1caca9911022aec53c84050bce177c2f288b5086610d46298819182e20dc463811f2542146c7228b6d072a0cfc1a28415166a2cdc00d875128e10e5608f8881158a24d455d8ccb14f22ae41ca887b05ee0bc4c2a8b35165a1de43bb904d0512126cc35439593ca29241ca96cf966a1d4459b4e45969e2d445a38b2716861d441eb834505ea549a28dc881157629e42f385df0bca1fbc46c865710ee146c722833f082a006ca389671868a2db2a38cb35001e1de410696ce9c8b2db443c888115762b1449a89e516760e561da8447159205ec02d814b01e619dca38839498a723544088fc92ab60a6c13c4a99986e19ac54c48b396da0ed459d451b9a52332c53c8879169e2d445a68b47164e2d0c4598345209a549487a8928848f2fbc04b988d2ce2091c28d8c532f26179c2ef85e52b12391455d8cf9187e19eca8e94652ee259bcc49c35d015554762f385b1187619e40f5950c98a7091cb38951d1ae6025c3db8b552f26314ac46c2472ce2547404b85e50bce23cc483988d16aa35cc7228abb19f22db400793ab03d63e8ac46cd730f6e2d54479890718a74094b428abb18a62cea933cb3b24ce2c02a8ecbef048e59c46b980970f6e5472bf9d50d2f8a19e42d88870aa3b2d54bc9951d03e251ec3c6551d8bca564ca8e81e51f45562601c803710e154766dc8ad32521496e48393428a37025c92d88672ce2091cac487eb0a3617646b9803d0bca179c00797830f1a07aca8e5783a3ee201c35397f2aa3b17942f3800f10ce1e3498781e903822054b9d85530cee00bc0ca951d120e23bc1fd814b01924c9292dc0972ce256243f5851b24b623ea28dc8650ab26204b9d851a9f9321947e4558997de025cb3882471ae66244b9d85e52f06179cac48867007a003c0f2878d23ee201cbf9c1070cf1562604b9671048e35ccc48973b2f061edcc4688fb2fee1e04bfb88312b12220455d8cf92fee2064c4957839ae61edc01c803b10ca1564bf985e711e6205c33c88fb10321e04483825901e61014a86989516b2220459f8b7105e22aec1da9782b12b220455d8cf931274a445aa588f8eb25dcab38d671048e1edc2ec888115762fbc67c96cd1ae630ecad588b910321e340f5972cade71944aae56718bb2091cb3887e1311e025c43388651ae6177c01e843511ee24642f285e71fca13cc0078651003a14c4a3c85d11062160c3c681c12de559c6123988f17de35cc04b886510ce1fac2f287b711022aec67c9797007a59c440c91f7100e22e4083867b0cf162460f790ecb11f605404b51c986da4722c46d87511f5622e0f5800eb103156454c4e33a3ee5fda123cbef012e1f941238e33310261e43db803910ca16c4b66968111022aec67c88b90cf614acb489889826e045ac40c097048e23ca719ce3317dd61e647b987785aa580ac1bc55915b938ce123809711ee23cc16a85d92e8a38ca123c24717dd496eb0a925a848f025cc3c89070f6e2f74c3b809730f260dc3f387b7310223bc1238880b10f00f40509392848f2b045448bd310ce21243db93e903fa179401e8335272657e4123800f038e2034136973b28ad6216618829b07fd620604b98373101620e0b4817301dd6206a5688fab0ff22f4b788b549c671edcb4096cd11022aec67c8e32b0f3025cc3c8e4515822a24477884912321f9c5ee87b717a64fa40fe8deeb0f360dcc3c587d8ea22f4ac3cc09730f223eac3dc2e708d561e648c9875884a6136213803cb06f025cc268907306e5a043db987517dd146e2e580390b725a4408b851b026e1d1ac3bd68130eb2204c36cabb19f2619e5aa93ab16d961363f38097123261341b09851a82630eac26c8ef2b515c465699710b06f00e404b88650ab260dc56e98498056162c08b58378ab2025c432880eb02b56a447d5239972648e4c1b580f82ca00f298dc8a526355fdeb2797f390224c3c3c6486f94f233e4548886ea1a7229434888bd21a62b4abb9c8af30cd494e42488f490df2284792886f1c72206c9c58573076604cc14783a91c3a0964511880124a6200ab6bd6d716f958eeb1d8be8adaf2f3c7078ba2ac6f480c711562997262e2cbae8b74ac0f5b347a397812cb658ec40d93ab16be53d45b254d3885e501e809800ea5235ca494853c5918622ec45297809ffb1c1c4794ea7884e1c2c47c49ed96ca34245a64097812e2fc24c5c98b123511860328c1a812f11845e9809717d90f5e3a883d69027305c35886f3986a23421ebcc7f18361dda04bc09717b909fe4a08a0e812f1edc2308ffd012e1f9c13f8b3b04421d442ec93c484ff1bcc23087e704fe3ff404b88131032))) (q (q (ReplayFast.packedGroup 6 0x28e46c489cd14d64134899860b00924ca4c5a84d310324bda490cbdd0bb208fc95987dd30f2177c49087df319a240cc528dd917dd63365f7823f30f262b449092b30fba1f7c59d8b55172e2c7c5c195ab16da22ccb9688a505e20d0456989cd21ce28e44ea875b00ca01b49e19162b0f3248411f92b30fbe5c126eccb3b16aa2ea45cb8b1f17063764580514fa29e35ea959c5d9256608fc49087b7315a177cc66890311e663443f198d316b22f5c5918b3f16e261e496688652d01634e5e994638ea22d5458f8b3b16da22941789462b1a32fbc5e988490ea22d545d48b8316762294bae82f1229d633e2199120b19b63345f78bd30fc62d5458f95ab16762db40ec83411aa163365f78bd331632e5c5aa88a53161631e5cb98c389422e0a959d8cd047e1f8c49087b70bbe630c38e98cf17de14165aa8fed17522fc45cb8bd317062cec3a884a105e23a4446998c70a0a2b7c41385710d3644bc95958cf86d2243cc5b58cd92425c12c65cb9717a637fc5c1579b80725e6abb1cb5917362fdc5e58b0516e22cfcbb18d32b1932b4c4bc9570b18f3fb45aa925515a62cec17889ccb18b162c42358c3b1562fc2c60cb97147a2c02c4ec1f329f21e32c4bd58911f557161b88f12924317644904c63ab8a23da490cbef312e08fc49087df0fba1edc1af98ad0bbe62746318c7b317350fc61d4c63ad9a2d545d48be5172e2c7c5c195ab212e2f1c3ac8c3f15a628e46c48a87139a4a947078c9f0f420be4631589d9ae66272c4bc5df317208fc49087dd0f6e625ac5fc5a50af2173ac4bd89717e162f60489368b12f5b34ba6835f17522f945c190971d621d64c468a85080a625ac5dcd9527fd47ee5d4964123f562e611f8921315335cc1af989da38e5f4aba2d77f156555762508b889243177c5f798a9124220f4047955d2e8a2f4abc4c6451a69557611f8191120623ccac4946518e616acaae837518f61052aaec7e92b221914aae5745924208fc3db989d17e124865e998a9047e24840c889032b8b23cca0ac8672e892486c5c8b55047e50541ba87e30ea262a43db8ba917e22e5c5c18b6d212e12846ad83bb081662ec324978905ee3d74424892110325b0c408983705365712c5dc375082962366858091311962e611f94153152243c1ba98b7b14a1052a0ad8a9047e1fa43229415120634d2a0ac23f31521fa432287b716aa488c2f385e5001e06bcc5a881912433fb43a88ba917e22e5c5b69415292e4eac42b88550dda2b4c6078a7b139a24843bb58b5a74e32348df81732c9e10dac54d8a917dd62be1af94ad1a1646fcbb881c1014250b2c54cbd3047e62a45f898af2d023cccb6687b7315a581c5698a7b0ef207241af83270646016c1d998b3972e393c5e358afb15208fcc5787e316aa2fc45e988a52f3a2e5cc58cb832b56128478e987eaf3b241447b979d11e562be5aa8bd3047e62a45f887b706be62b45cb85e50bce1d444528b1f2b562f1c007987f035e2b4c5668a7b14720e44bfd92a50be2126c02d9621064e0c9470e81e72d86047c01758ad920a374271ac1c91c6962a611f87b731561f8cb5f98a8b1572f4c46c8ba9172e52545c196411d0d62a65e9989d86be62745f256bf91b25afc48a989f86be56442f385e5285a626499356bf86e2179c2f2800f2d7e50b40e09326ad7f17942f383711fca627c2ac8bd311b25afc5d48b97178e52acb458f23080a2124aca91beb14f0d1c8f057899156234c4e697889bb30bc46ec4e9b86820bc474d58a58c92368ac51ca03139d356e25083250646016c0e48d5ab1330704007585396ce593435056a396ba5a8cc2986a0a1a762641dd840b3142434c5c558a1899e3632c4ccb5f16c21a44c4c589fa2e25dc2c4ed7f5150a2b7c72192bf03fa10148df589ba9ea302c7f958998db23a1ac4bcf5d149162565698f9cb11b60948f8586b975e212c5d35855972a212c5ce580f905e2332bcec86710ca6132bbdc8390d5e2332753d5891d4d5566106979d2aea5562abbcc370cd620dcbbd423f847e2fb2295c06d08c1091e348948c847f091c11f852b1ae655dcac48c3b2de630dcc07951d03d65f1443856f3907607a43c655778bbe17641238097047e433c2958d7311e6603cc2a95770fd65f4c3fc87811072231cb1b83290cf23cd403f94790b5a5bcaabbc5e70bca55dac2acc37118a07cc3c6580f847e1edcc05c88115722d54bf9cbdd17ca623c59d52b5969a2d1c5938b43256a2bb2befc5b10abd58de46a87f90f0258dab63c7f911aa1e3415283f8ac6f04e4194531183e23a52867c8ff0d4a4904ac485e71cb623dc98897df28c914ae3f3823f048e025c3db90cf1202377447988f72b1214aca3285b1022d433e2f385d9219e5b1cac496371876078cbf957df8b6219e2b63c5e70bca58dcabbce45001e0d6c0f1820d2aed58de5aa8b3b11022ae4799977317c9433e33d8c370d62433c0f683f52cb1433eb1b96f88a5724042ec867b186e5be41f896c716aa433c4408abb199629e455c8f330a562ce45e88bdb172a480c63f563791022aec6948ccb15723ccc5aa852b17a22ce45ca963716d555c65e38b9716da2cec95a8b00aa73489c580547187ea60fa722c43311f5314e01e8c1f886a23ea295d773167508fe1238097047e1f9c417852b0d4a4c02295c247047e1f9c41780971ae6) (ReplayFast.packedGroup 6 0x2e5c1b8979731ee63fca2795a731fa2f1aad3c8492e9a3eec2f296250976569ac7fc3711e9963f67f68691275e3c8ac7dc1f1284563e60f5935eb1ef08fc6d8841506e25e5c5f8441597de2ea459d8db1047e1414656890f120a1054a2780ad16aa2f745cb8fed047e63ce1e082f12b562e0c764905915a510565aa8db1047e32b4482890f06ca105482f57ef9d9240de6a78e169b632fbc81b823f1b620d7cc794db19b622d52895c06b14722754714912b063136c65b697292fde08fc282903716764f046d88f2d06d210526d8c2f1173a36c458353c18c924f02bf7d037120608fc44a836911260644324843511e65054a3285ab0b62638c3a597ef0cf1518eb819184877b102c1de5037a06e2fba82cca3920b244ac2f75037a06e2f72852c91531e140de81b8505047e42942f385e5311631d2852cb55214a2f1a82cc4cf13aa36244e683171c1e18443ad875d00ca057c82c4db180d60d0c8f08db124c142962829037172e1a44c7b80ad114a1a4477b8ad31b1228e411f90a516c22cbc2f385e528c6003c63a834103ca2c4a852d2a509261e1c40c92a50d22229459d8b83212e0bc48a28e0f092a184412386db01321d7485258f7847e141481b8b970c9e226419f8b3b28c72294a3158f58eb22f92c76c1eb18e963aeb8197a7af4e4c3c40a5037847e40dcc4b903731a30d7c7a658978c960ddc44c5037a06e141411f989720be24547985897968e2d34bc08b4916862d6c59386d92416513c57657098c965072888d72916ca2ccc8888bcc970b2be45778af5160e1a445c25693971e2e2c5af8b9d165a2bcc20593c5a2d6423c6a150c986ee098281bcb550a0a08fc45298d12e522e5ca2785e70bca5a4c8649899264e563c631888f23da12d43c290371f9213cc29b50c98f161e2424988192e124f143488ad314724322b49c23f2d262b4c51c98eb09261e2c3c382a7108615fc2c598492d76625ac75d2a5219163461af82611e99518e6a8970922570724895508b86fe09827c4c90f195914165f785051f1218bc11f98ed0a0a3e24317823f112524864878649211514167c48505121e2482282cbd317ba518c7c4871d047e5214c68890331d61414c79c8990c923d32c68cf890e3a08fcc788505047e63c4c6888f2b1e30d7c44a5463a8c62f721dec3bb05e20ef2a31cf890c8a08fca3198ed920663ac44c5463847e227469a836928c562c60358b00a5d70d1c975511188160ef227ccb1509f20e627c4cf89315a4442bcbc905112944465f7979706be2f4c5e3823f1132444432598b0a2232f745aa8b970d225e5c11f88a530fe2b4c53d8a3931da3a8c3a8869117061eec6408e35222163b67a69797978e2f74bcb987d172e63b4c77d7cd16a963b63488dd89f133e24c75c35f31d30da4b824f89978e2f745f798e9047e3e24303910a9f132fc4c558f89172e1a445aa8ba90db22cec580972d22ea46bc56958e98bbe3d345f898ab047e3e221dec34300d60ef488458e79d222b7a7a6c5e70bca4c9cc4c8f4cb1c3014409c8088b0a718dca0e56a38f7a4e2aaaccc5506494b0e5978b3f170a2ca2869d6a321a6614a883cd4f255d37668ce8ef698531d4425098b4970b1b643504921995a08fe2ec8921047e37645c28c291bcb23f4bbd913d11ee3c9c46685e5105e1fe4bef946502765a42614c23f170a376449088fd227a35cc61b88cb054a1e325c2c23f1242376447e98e1170a1a9472d930105524b0c1fc90cf0276441a5c2d8e11bb23794c73823f0bbe248447e8f271852233446885e70bca3d441548b85108130a611f892111fa23dc21a8f2705aa30dc61495591875639e6ec8ed512416396c658bdca20f23f479388cd100e19e26f2cde51bb2248411f8f2711fa1fa4c7088f720de441ca3285b131be638e33d98c1963e2d5459d8b6d11660d0417898c0a20f505447b4c2985aa30a26f2c7e91bb2248411f88fd11ee3c9c6ed8de51bba441c21394650b6216acc6f8c3711960a8cc71889106fa0074b8a8530b1c7225c23a864b034d63866ec8921047e23f447b8f27283251942d898df0d5e63748f49423124208fc6ec88fd28323c9c47b94650b62637cc6e959106be50b2c6fc8fd11ee23347b39878b1bb1abc61b91e9054e233a6ecc23f12423764c6e89090d4a396cbbd88cd105e1fe409d81411e6a19e42d2874ab1bb248411f8dd90bbe5f4ac6dc00f31b3029c9b457d38fbe5c143ee8d730f6e47ec41797d2b1af44f4bbd91e8b19b35cc1af85e70bca003c0f5943f2b6a1e3403f87f8a587396c3528ddd19b631742c292c3022d62de847916a9bb3376411f8921319a1f8c1b48bd31676635c48485df316d635e5ee875116aa2fc445582f10bbe63565d4964131a7425c74458cd9bb25c12c5ad02d0bdd37666ec8bdcb11b24243528e5b119a47a42bf8585258661226eccdd90bbe08fc1ba87e317a61d4411f8921172e2e0c3db8ba9212e356cc4691e907ee1abcc3c855318ba24248fd5879ad76045abc4c2a70645539648497889bb308fc49092b31bb21edc5aa8bf116da5d347738ae11b122a1cb6c81fd191a53948df81730bbe02445d480ab2266564497bc909178d4ace1af8ddb1216358c2c5935d054e30da6ecc23f12421edc2ef9419299a24245aa8bf1172e2c7c5e99641178e2db45d488ab0ea25f3c5708ae514f6)) (q (ReplayFast.packedGroup 6 0x417c3ac8751170a31247c68bd30fbe43745f24c4985fa63a25c2c2fd20be21dc82887510d9a24545c28f8d3256434a5c2c87b05fa2fbc5c28c492221434e5eb8bd92cb6434c5e05051968e2d7c5c58b8f173a417cb49840b1f1a62845ba4eb78e121c2c8288eb6a0c75d04a668f32a0a324143ac803d084a23d44338be49d6f1c2c3848eb711fa1d6401e987d17ca20bc433964f11e93ade5cb86cd16aa2ea45f78751178e312643b82fd0d223bdc75b8ad314723624508860a88e32f74c89905117522d545cb847105e2418c6249741299a376cb688819137e313cc6a8bd31f1a519a831c2f120c65d04a668ddb12165b4440c89bf189e64a4c3acbd328cf3ab458f4c498d9a0bf482f8f8d1891418e5f79927178d11c62388b549edf353c45c44718e121c2c5cb86cd08e22ea41be89051ede5d049518f130f6e192c8314f6f978e0df44828f6f30ea5e5c78988f50f6e192c4248f01099e2e1a7b7c37d05e224141e088a50d2227047448acd212e2304130803d1fe23a2e212946688e3241438587090d9a0bf47b794cd1bba402c23888711d1511c6ba08905084a23d4164847308e20dec1f881fb2f893dbe5d482f1120a00f4c3a88f51fea219cb668a491486183c1b28f6eb24f0bc445289c1146a5202624c2f118922fdcc938b86b25b385c5835051a0a22d52c90cbd3290a418a828d9130d9a4144c82d7f717e13e36325801b0fc6405438c817502d63e32bfbd8e72f9d4146c898b9732421b348288ba905e26414a278bef11fa41b43db8d73212e3c047448849115e23d45f2882f2fed64165f788fd20de41b43db906397a62e0c2508e0f1d0e418c5215051b22664843858709172e2fbc47e9051227a0ecc47e82f1325a2bbc01e992928da2c345b59905233564b682888fd32520bc417e8b013182380433d89d1119a20bcbf9505196da23f4c9482fd17a62c7cc609051259964ae1bf8f74b2530da4798864f112d3cc63f18f30a0c729e48315927899e22ac744592593a236147075923876a0bc47008aab15d164865aa8b97233a2f1ac6cc5850ba1621e01e94ad2f915bb645a96ed175e1a845b04c49914a0bc48ce8c491d11617e17381ef2669267670e8947123626740328313062e0d040ef582b88125bba4a2c85312895ece46c9482ad172364b45575dab8e621a800c89120015c3e417970eaa6b0024a9a50679152419a52fc90914bd3d362ef8f4cab870024c6c4c938f96324a059c71d016553260bb95c29197232c7cd53738f765d72026c2f500993ff61f1937292d317644b44ded90be3ff49728d4111e61c3c01e82cd102e593c2bf8d3929921ed2530c90d14c237b466d52fb8f7a4bea896c343225926662d18998a92722a4a495721913e60aab19cdd52c6524b6014892caa3b00e4a8e56cbad065eca728c8d91ca136c61ac8db0a0030d94b904f47a0023d1aa9ad535023526b61a389ac94bf18ec52f449989aa126239ac73530bd58460b696ca9a4f1f2c69355c3806e5842acec1472b85232e465959caa2300b4a8854058f725012996c693265911f617e847caf071be4bc1591f884237baaa5c4192a9560363de980c9f0f00b47c3566f8bca59baac0c8cb2b015876006961cac5b1d64b164c69914231a2674c8a919d1566e1ae959a81d303a4075559991465662a47c67d291d49861789260a14725a485154d390ce534a92dc70324b5616e173985a99532294654591d8f72221ac8dc6071a3154162c59504b2331bdc92057f98ace5fe2a63c3591b994d5601d94c6a4a3159c928532b82ca4d52310c62126554c562449314a6af0aa49ab519d85e21a44452919d1d914cd61bc9334aedb387488d891b0db65db2936c409030249b2c8bc06d0d2617c2c8ac82f0f11644e20a8becb22301b434990e6b21f504c10684332b95642636d898b83021c9a230c065209a54940e98461004e3874516898ab11b103442b88e8afbb1b647bf4de580865f72631c06b21b1105611f84151bca62342ef8c62b1d75bf45bd8b5d165634cc578588da99a2424352988d1cb623347a88c170276050444986790e9619142ac85ce98c710546f294cd3212318c5aa8bdd1156643a86ec82f0f0e63ac3c44c63847e6444c4b823f082a3794c8898d109ea642463194cd178e2d545ee8b9717522db4580964117a622ac3a8818923262b845728a391b122734535904d0c160bdc17c872b1eaa134c86e591198c608fcc8897092e096446c8484151bca637ea6698deb1a320bc6db87889bcb318c20a823f1bca2424c6899111b260dfc1bb9482b223634420a8de51212242c631823f06d622643258bf117ba5b44c87cbc716aa2ea45b68b8308166282c86c5e70bca642c0f2800eb217179463a52bd898a4af2c84cc6317e13ef64638fbd23d163462ef98d118c610546f28909121663a65f898df96aa2db420596a8ae2b07bc3c44de598c608fcc7898e911291c865e98b3b16022e0c3908b1e98c7105411f88fd112a0d7c20a88fd18c6105447e88f71e4e10d4639823f112a563c1b4906d1daa224c2ef90cf28ca193c2d585332e2a638c6f257159e4e16c4b8a98deb20f0c4cc82d77313a1640e1da977313a23802c80c7c3164536c60f8942308c6095a282cb830f862c7a20ac5df047e36c420a850531ef243c67756258afe1e1a282cbef175208fc2828db1082a) (q (ReplayFast.packedGroup 6 0x10141b488991f6e58f419b864b186e154ca2b94978bce02aa97dc2211b12383c5c192fb0fc65c2458043d797a62cec828887f0ade23f46cc881310322db45e383d717514bee51c897913aa44b21ebcb9707ae29a479988fd17ba2f9497d867b11a20ecca4b8f31163e0d040ec8ead1502276c18c906f3161525e47e992117061b346c188491e4d4bee6ff92fb163e3ab453b8a7f150232146c28cd513b6645c8a287bd163e5c4c251849b193e58b4a858c0f1462060436d85c30e494bee79898ca87af3ccc47e8a39322e27544bc8a7b17ba3ab458f94970cf623441d983d70f76521489692fa87af3ab458f877707ae1284a8992fb1705525e70b98cb25f73e645804d999b322332828cb3b10fe15bc1c192fb20a22fba97dd2fb17dd519e2189472a5f74bec5e95273a8ce045493952fb972e21fc2b792fb17b9507632587e328394bee5d48bc716da52541e592fb15a653d44618be510324ddc62d9473007a48c64339230a8e7044c2f396a518714bee53d8a391356362454392a5255e4134c8b9145093612845808b8306d6192c2168337113202443f1860f25fe2c7c36d834125f5519e433827529a6156c40b53778ab221946378c3aa0a32f1c5f88b9717a62f748288ba8a2235224c6250518d22227c82894ab1a8645540ae911114d14b3619b94730679414644f9051093252ac6a18f23058227c2962c8e711c61014959c8492025414636c8691113e380c5698acd15ae28e46c491c5197e29ac8a2988d20a114ae29583109c8f156c723473386e2243c6109171066a1ccc962803ca51b2d5459d928d17514a4645288ab17ed4a3620a86f50df21b3494697cf15c236241af803d0e6e0b4472b8c8ca51b105437b8bf0a0c71a446658cf926ee4a927d5c82f1b6e5f2cc68456f8ade2fb239bd121187515be2b7845d0e6d3e360f997428e6f2f7459d8b5525661cdc5f78ba9172e3e345f88fab178e418c3db9290a0c73eac1b898ff2b4e63f27d5d0c931fd3e365cb88a5256610543668bc717e262ac7d58f8d2d7e199cb4098ba9f570dc47a64737882a1c243858905084646fc39b803c8adf2f745aa90630eb21d4443b84150d9a11742b787151e9e3eac9468bd32fa663445d38bc517d63bf45708d891cea44ca946c4150ea21b3448a8b97251a63c43db87dd252362a48fd4fab882a2d045968fab20be5b3c59c97d321ba3e34c6f456f967615bc47e941931ae3cca2b7c4150d9a2ea45cb8b6d178e2fbc3ae875b0ea221dc1dd8691117a2b4c56b8a391b1229ac95285f11c1e183c39180410ade41ca946cbd717b22d9c9468bc0a0c72f745aa845d172e2ea420a90630e2a3d3c59d8b6d178e2fc468588ab0816350c0488ae1222336248995063882a1c243859063222223f4597803d25224b0e21995c6a2231b3447e8b3b31ae4444948d8d706be56447a651119e6264827cbc3751f2d418e5f78ba9082a1c2c38486cd20c62f1c1af88a50d2200f42198d0b0122183c869ca431d97332c67c8ecb2ab1418e4528b33165200f4b948691055a22f46ec8ad315ae0be417b8d8914d64146305990923d53eae5a08b33167e1a449614eb7914a4eacb2388b8989307c49cd4b8583fa46fa39bc2d311e911c61b3960088bb2fb4085d91308e211740858b548e5f1a94484980e82171b340858bdd20c621ec5cb8c0730fa2fbc48783c117522e0c7078a431a521cbc58f919b314a2c02397c90f19fd13e61bd87e31139042e08586a5121223345ee875930fa20bc5f2410b90f621dc37b86f50df21c74366865709f2042c01e8be316d22f84156974f0d42525c47386990d362b7c67c89e5162a4c6c4a589bb1f55042e36686f710ee1bd43a8875902162fc4be78f2d0e5e2b843ef8d890e6e2eb47078b868e6f5f3c56f8cf905fa4a4440c87872e065b945f2472faece2e8c5be984b11cd042e32b86cd0e3a1bdc27c82fd07f621ec5f897cf1e5a2b8456f87e313aa33e45c287370e5e61f40858b71076a3804a278b0482170bf41e0929110321e1c3c484b5095a07240f781e5062e00bc007805b0216052a5c2c7e30c8a0da444e445d97ba2d54c8984710dee1bd43668eb70d4a242446688d1170a5d0466d8585172e1174c908ba888bb19143a7845d112d2e1648486a5119a234415483b305e20bf47a883f902822e5c5c285cf0e9e19245d490d311562e24c928c48970b242440c8645170a206445596d116e620bc5ec92cd164a1f8c4494b858c8a2e5c17889c114ee274479898a505e2224c3ee8b851d5a648c5864eb7b22611c45f788a505fa1be437a86f70d9a64145cb890f1d6e4444828946721a62e8c3ef9322a8cf3e643ee8f2d17b1414675b88a520a21f7c3f190d317454446487892120a20dec44e87330c8a007c01e82e508e634e412a50d385e2634a828c8a507820bc417e8f2d1a0e5cfa75bc8a505e227045248acd15be3b241e991c30d32605c5f84c4996e638045834b8596ce380457d44f985e22d7c5ce8b9b076a22ac350840b292e464c2bb8adf19f2279427c4471b22611c45ee8b8520c62d545d488771d6e2e143a882fd20be2e5c3669051015a3e3462487df31e62fba828c2fd20be0dec9f04c4997ae596cb6b83c11f3e18025c2cb551d6e1c543ac87510d9a0bf47f7905f170a5bb45d18ba7175a1f7c4179915261e20425c2ceb705fa) (ReplayFast.packedGroup 6 0x33e48998e0f0c16134c5048691037e2cec2f883071885282636c8765167e2fa482282f3141241cc5825467821a47daa25c87f0ade4fb4102426186fa09829f6c41706ca17942f38335001e3e3cc1783dd23ed4e360f89678a5f7101412c936c840b08145d44e4fafea2b7a4add3e1007908169f68e4f12b621fc2b7820525f64e3441e835f085a50c4685944b001200340e281c11bee62bc1d89363285a1c242a5866d0196568c44c85ab30c9512e102887f0ade4bec1af943127da393c4ad938d2d022acc10f805b059647341d98bef17ca2284c5953eda5f6081443f856f06ea4efe61d842d28254e361f288fd119e23447b38c3731ba0a749c68dd2a5f7393c4ad92fb25fb2f1c5cb90f117e25a04ba686d911c62b7c67c93ff17dd4bee61d820510fe15bc1f2967b1c9e1b144ad835f0646079c0e181c1186e52cc9b683af191a359c2bf84052bce19cc04885850b7213143088a471b122a245708bf12e9a4becb26947f2c954beeba688e89c9f21fc2b78e4f227b4ddc93994670079393e4ad887f0ade081461d913d122a4becbea989f172e2064b3c837507660c9c02d8bc717de533c72752fb90fe15bc102895b187644f448a81e3313d44f613b800907ca4db4b3d83af021a305c6e9975730652a2e0158a8a951b1e243c585892ede2a2e014884292b7081443f856f151a10b4685809106be50c40fe913d12b63be42f38c3b0bca3d34c4c98af31f256d47c7944f0e121edc6b9805b0766568c3c6884910322a2c97d8b9695172a2c5e152fb95162f6c5f088a11c9d2a2ebb48a8b14065c8a8fdc1eb0cd144f61af98a9210363e461d4a8d951a21fc2b7820512b62454c7887b70fba47ea546c87f0ade08144ad8a8ca0a30ddc5f54ef98fbe0dd4a814beba6c24d8c19281f300fe00ba546c35f1e9a2454c548d9e92b70f5c1f2835f319a63e419197d70ff204348ee43d7905e5f5c187c78d011e1e22143c66f075908165d48bdd178e2db443f856f07ae08141438849172e0c3c5f78b3b07961a44ad186cd0e121c2c01e920b24e62c045f2944f251e425c77c430f972e08141878bf110aa215c59d86d90d2248b49058ad315ae28e46c48a6b228a44ccc848ed8861f21fc2b783d7040a2fbc143c84920a22fc4ba6882f050e203c408970304de09dc61e4205840a2db2143c82f20a21f74c8a8787096a5ce46199080840b08145e3422ba3be09ea102cb3b10fe15bc1eb8a8d20a244f41158ad314d22e5c5f584f50a0a133c5f783cb0d224bf445e990910ee21e47818d7b24ca1b5c5428a8b1996280cc8b93c3254a45142f88611092a0264187896d12e2309448f8949050e08144ad4beb87ae2a341158ad3172e21fc2b78beb07961a4445e887924ca4fb45804beba0a22fba546c22b15c20f5c43f856f151a2d0436c8f232fba23a459f8b39080a20bc2f3963d0bca60d40074a8da27a2e5c1158ae115a621fc2b78a8d28962fac791990125f52fae5fb83cb0d224bf494788bd10322faca7093650ab219dcaf396a4951b2e5c11583d7290a2b845698a8d29a62fdc9df8b06a9a73c8c5f74a8d951a3c8c839548584562b8443f944b0add52063ef990ca8972fc4b2097dd11d252145f253bf8d22499443c8e02a27b44f41eb87df289e64329bdc3691fb54bee36c944b1e0541cea278b86a0b350745c14a0d8cea1e22115c22b16d9282670b8e29012641ca3e7c4d32ea909fe00c827f094d08ae59d92fb20b228345e383d7172e1f3c3e1937b1b1228e41a089d512f21d9458096972ae2590403581891c2e024c98e868f094e030c504822b12360bcc74f4a8da89e2e22506d2fb20b22e5c1eb82210f9f2f1c6c494811b1228e43b2887f16025a5cb208e171c1e4c7434787cf094e283454652fba0b22e5c1eb887f0ade414459d92fb17de2f1c51c8b3b255e2c049bdd44f0a094bee6c4937b06fe422c84b861101224efa82ccb3b178e4bec6c483d729022e5c6c48a3925f64164543897907ae1d9458096972ae2590458f8e170126383c98e91a520e71a3c83952fb967621fc2b783d725f63624216944f06d60cdc84b80910c2152ae08683b0a5f721fc2b783d7172e2f1c82892fb17dd416682c83d7227a3624a40d6411c1e4fb6a278b82a0b32e5c1eb887f0ade414482c8b3aa7c31c2c21888f6a0b31f7c543937b015a422c5f79495212e2e0c1e5879d10ee21ec82c537b97de2f1c97dca392901467e67c92fca27b0da49f0505191fa44f4536d77b18650f5e59d8bd307ae2db23cdc1850e4d0f5e5d48b9707ae414443f856f17ba59043a8919f163e07643de879b1c1e4dec640479b86822f1cb20932d17e22f7445a92fb13f229a457097dd17ca5214b4588e910f21e6c9cb90cb0ae215dc98149b183123ea4733479b8f7a07641a08ead14da29dc53f8a81078e361466a89b113b6182c8268e9f0f3630949f69630a90b1014b1e85e5106a5a8297dc7bd03b20d043a88a7b147226ac4ea8d890ef6413497a91330936019403580912a162c0449d836b002e0ce40fe9630a33f0f5c5cb8bc72c824cb45ee875117e2088497d89f914d22b84bee8be52956425ca428b830c1612848298a43148e29e46658a1f0eee320471485070522467aa55c3d72c822f745f8988d178e414443f856f09ea52ac4748855283a2c040c48fd31f520f1c73354ab8fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc322835f11322a94a728335066e60c49b083e10d4617349ef939b064e027c06292170dea00f4bb895590952153c41e9804a74f12d42974a6d806e00ec356cc3b03ca1ab2382ca6d080a081439986452c624f6ca5593e5274e10ac214803d080a17942ac87050bce30ec196970104ee4bf40e353e5840a1ccc9ed94ab0c8a58c45368429085610143ee93e521e22fc400e91a915c228e459d803d0b9614e42499695172d4f962f285e727ca20ccb9d803d0dea1564a3353e58f125c045399752a7b71ccc10286452c6229b4214842b080a513cc52836b121200f438293a797e25a04ba6978517dd1c162ac8c3b18de4f6c424881917de5e145f845558b9613742aa870494db29b41028733274e00dc9f294972c7f00dc01d966eaab300dc01d82750bca0ec408a980ea957191448486a511a20fa461985cd23a14f961b58736a74f1914b1893a727ca391c01e86f50b96179c05592cd067a0434bf8821f1f1e100cbd68746a7cb58fc6cc53a78c8a58c4c5293c106d6242419a83371c8e087c01e8f8f013e4f9437a85cb076604343368fdd0e8e4e9c04780cd2d022f4c8788bf10a625d342628bef117655645694a6d840a1ccc3ee8a6d30d260d42f394aab06b60d410287330bce29b4723864501564b34b3797f10cda19ccc4fc5cb0e8d61a610287330c8a58c2c32ca8b1fb960d6a278732a95760d413883a9076252ac0868fdd0f1160d6b86909494db1a9453654ab94e652acbd85833a6c20e8c9ab857f0cf160c61d583a9021a04544f98dd29b2b227c4738d951f3960be68283b0a803227ca005817a51a0ec2bebc03700760b3c7fa83b10752094408697b0a51b179c1388c389b07179c055966e8e67081443f8d830217042c20a928d0dea1be43998b3aafa709bc8fb8814ad07192490d87e911254fb61af98b89b0708146c193ed0df21bd431095e72cdd4fb610293ed1b0529b64848a6d11a14fb637c86f506d600f421487369b0708146c19682985f5dec61787869b07360c20b82052ede360c20b8d8327da1b142f383652fae0cd46a485e5001e0714b1a53ed840a4fb4b41cd83121e179c2f2800f082e0d9465694130fd14fb69f68d82a8cf17942f3970128ce19e26c1c2051b325a0c5f797d31b0643c4362968117e25d342f285e7001e605c202982f11ca0d7c56f8f4d19f24f04c1896c8b02f179c9f286770cda605a9f2c3b104e2071496693e50669605e2f284f10bce19e4086980f0e0a1724017826b07520ecc15296c901ca2b4c0fe820d150e533cb6c4d83840a3664b418b9717de17942f3800f04ee605c20295e70ab25c0440b88191092360c44f88e52f0a2b7c1af8cf91e9a3e749e09831876659ec3f44d8397c62ebc5c48d8317b15e1644f88e515be33e4bc258178bce003c10296a51efa043433b97011fba46fc1af820d1e9a1fa49e05683840a5a0cb9d86a30bca179c3368c3904d607a41d7935723415dbebd6973aad075a0cc0b82051b32179c2028c390bca13c436290f12bce5dbc086867707461c142e4802f03d259f48d0881917e260beba688e515be33e45b68bef1fc62ceabb7c5e71b3219e4b8185a50a9660bc014826b03d20ebc8d0976f1fb960be01788430f0e1e3490b81c302820ebac0bd6830d8a5f4cbebc5e509e2179c10297d7021a19dc61c980f0e0a172401784bb04d607a41d482a90f19603ebb897ab06d63412bebc5e7040a19e41d88c3b04e2070c0e2803d259a642c19a85a50156033c90b5683840a5a0c353973b23ee60c2b41c5e70bca5a0c086867723ee5c02b41c5e50bce19e42ac9682afab054c2235683abce5a0abe9c2051b32391abbdc78b054e1e1ab41d6a5001d391e089803708564b341d891df0bce0eac050973b0bca597c0078e47038a5fa48df802b0805366648486a51cb63664a2683e91866161462e874b0e8a5a0c32481a4aecf107447b575791fa5d5621688f6ae7f2d541e08b3aae7301ac18b5729805600a4423572385a6205ab89c58b10855c263198f7a9197242c465944cae0f084412a5239a4722f82b76d869075d441e3489106ad9f18ccb18565b917a3e74b1d881b2cb5441e883922cad7f2b4c70156a18a6e14d42c085d0ad2f0ddc6c956938fc6614ab26d8eb1689592e6468d391a15591e10b800eac630da47bd562794d62762ad3c3691ee93e061b48f80aab32a1ca3f8bdca8ef10a4a3b5513ae0e394aa69c8d50b1a30caa67c50517b952ce3c388d5095e30caa42c6b1186e1fe4b8a42058bbe0812a25c2a503f54f6e13b93a726ca204419a855905aa21d297ec2a703f540b616482549fbb0aa42014dbd814636f2390c721178d204e4098d989faf0a1c88a4ea78282069a102c2051751337e66f88bc941340b470b495b9fae27ca102c20510fe15bc4ad8a09120a3a9a504ca0912b64bf4102887f0ade242ca268ddb186e0a8cb13495b840a21fc2b78fdd120a4ddc939895a9fbb0814a668b9717de21fc2b78bc708720e0c20b83651a926024048856317e21a4444f86d92266290c6c48cf914d22b8478893ff117a1c9c7918d432a56054c16089ee9413081443f856f14125f447ee4a09840a512c504890510fe15bc753c41d11ee23d475387091fea0d94a184a0997ba2e5c1029741289628245e35073a7b63dfa504d0f117e21d94ba686d911c62b8456f8a391b12) (ReplayFast.packedGroup 6 0x5d4c2768645113200246cc8a8d048a4d841f1831b26b61a8c2e682ed2d963cbc29c4245801a5d4c2768009048a512c176803710e64cda122c20f298a21cc1649007185a0914beb4a8d850e191400680091b32042c54698650f121e1c0f497b10a1a5cec0a08746ad672b4c53d8b972cb72f4cb19d38b2e01451e0858c3b2bce451aa76c50d0e8d451ea3991469fa33f4479a8fcf80563f3aa3ec1d9163d37861be8aae8a4315642904287850e30ec6f0810b0436369435687d10fae14848789681172e2fbc5e9949511724bf65698a391faf630c2f7452190c231ba143c2871876042c2908de104361ab43db87d90fa21f5c6d28fd7074e0e8c33681c711a2235444682a703f62e5c5e98be50ea6356c5c14fd78cf21abc61b8c331f4f09ac1d74e13a14234e463987ae9bc3579c1434c2d85aa21ca365c8a70ffe5b547864521a9da55dc13b88d5185a0eba143c5df02160a1c46585e70a42384c3658fd71876378435687d90fae3e9c33683aa9bc300346f088cb1f1e083caa385831f4e444627194f29f4f43c497e8bf08d9700eca4487d10d5a3e9cb8987890f0e07042c3827b0d953e9e43090132046139c0074e138a42042c14388cb2912179c70990f12e263e9c61d800d22221f643eb8bf109da4bf4b4a83a925330b3c4395111801a042cba9929909d93e9e3e887890f0e5d4c2438587001e551c7d34e138a42042c14388cb1c264444bc24e13af0a20c4c0448cb9196174e4858d008a430a1c08585e70a42384c2f2800f0ba6369433c810d28fa138c931547d98c220f48788bf1097e3c643ec92fd1f1e0ea4135802f0b1a16ac2d387b4a5fb2fbc5e9968107660f64b2d98c72c653c663568f8f2a8e16342d585a70f5936962d885ad1cbd174e2f285e702161f4435698991f1e3c643c584b52a8d14861438c610bce042c2f292fd001e5acc41e85d30fae5d4c29087ab10e60b24be282cf302e0ea433b83d92a8e0f6ca3e81fb06f609522e9c28718c24bf4b59883d0bca179c2e984ed1b495ace08585e50bce4bf400787d12532525aa03ce17165d3186485944c850f177c630803b00720a1c08594070fae138c6c785ab2d6630ec0068c6d1bc253cab59cc610216501c27185e70bca5acaa03cc61050e042ca0394b30bce2f4cc0784e7001e19b41d583b11fa260c60e291beb01f0a1ca59810b1fae2fbc2f385e5001e19b41d583b1076609640e287b5109231a45f24fd79f8e3f5c888540798c20a1c08585e71c26179400784bf280e20f4c1a98312b6e16b42c69361301d60d6143810b18c2384c41e85e5097e179c00798312b6e16b42c68679021a00bc13583a92f6260ce10d80e4b063498c0855701a23a2e02a03c10b18c2179c143800f2e0216b433c940707ca603eb3d9830a80f5eb43ec87a9280e23444468334af5b086c356570198c2179c08596b3a4c6003aa03c3e7074a4f9a946cb9d17122d045928b0725d62f62931c21b1cbe3da419a85b12d65384e2f388610bca501a630ce130bce0a1c085928d222231843eb97852ea6137c00785210cda498c4394c61850e384c94691110bce5eb4b80810b0bca003cb4a866d18c221cabd6c10b2f0b51ccb1ed2e700794a3670985e7122a042c97e963d0fae2254ba984df001e148443997c5302e4a3408683a906365ec2ba9c7b10f5a0b4c439563dac7a5c062f284ecac7b174c709828725fa20f42f385e51b4b042c00784bf2d2a21ccc0b928d2f8a043433b83a90b1a369297ec5e7021651cc2f2800f228f451c8094e13a96658f4143810b0bce384c97e87d70bca003c2908873251a5f141d483e726da07ea290c7af04320714290803ca5331f5c99b821b25314bf60858e130bce58f414385d30bca13b425f800f2d2a21ccc0b928d2f8a19dca69936d25f95a563da97b7038a148294ccf69066a21cc1b592989faf1abc6198c370d62305c1378fd6ac7b43a408556259132147412a4e13ac7a20d42a988d51c2619e2aacc83711a943a61b48f6aa1431ec47fa87ac850f177c08587d1050e1ab46c1c21b18750a1e0858287122a42848748d82951b1f44c458a8c9b07179c3e88d83266e00dca398872a143042c3e890a11949525e276949718e90a1e08587d1050e00e401d86ad1e32138caa185ab2ab253cc25a8c3b18663e3aaacc20f187552ae2d885ad0f593c662f385e53132642a356c7af0b6a1ec2143c10b0fa23c6435694ab07ae0a1aa55c7d12966204ea31810d0ff21e1ca4088d4850f204c417991529562324539828710291ab6a4294ab28c6044c35654ab905e40fc3c39481896a30ca78cc10b0fa25204a5994ab07ae3c62a59d7ad186d52ae2f39463021a1fe43c4878729665b6ca4bd8990f61518e33c8f350af6589278cc82f322a518c3c348c3ad023ccc4618f1917a510561bb8c7a8217081408586f7082a10b40c8546787c200f2399cd05066d0f861b494768217177c102887f021608141f08c070e654f962e5803ca7b70b0c1d44e4787ca2342382cbdd17ca15563ac880087c361a438282050e661914a72835f1c8e2a941f084050852579c37a85cb27b61b14b4090f10aaa2fbc5f8835f23522b7c67c96c91e420ecc33d8323064a179c3a39899239e031464653db840a1bd41af85e50ab2179c7a68c3b2e0209dcc198323075e0c940e0866d191a03143a343e1840a)) (q (ReplayFast.packedGroup 6 0x292430582f905ee26c24ebcabb157233e491c89d7178a2d4c59c927d17d1275eb66875931aa275c3488ef693af2cccbb98b4c90df1ee443749b189a6246a4aed8b316fe1f145e7428b8e0e1764145810b1e322b244eb895d13622f945e9875316aa22bc5b68b3b05e23a6c58f8aab13aa5e1456988fd2c0e2fba4aec95d1ba9275e1458ac90bb23c640858707172e2f945b68bd316aa1d4c6cc89b117ca22bc5e9875316760bc474d8b1f03b22aac4eb9785189e23f4b4087789d372ea443586cd301613147444d999706257458f89b116da22cc74d8b3a95931764085886b0fa2527a4d8c35f2b6125763ec934885172fb43838ba91b322b241458bdd0f824b0c58f428b97ca366456485d9055a1c2c38486cd172e2f1c5b68bdd11021d6455d8ac115722b0c5628931151236145358935193e183c7079329012210cc19b92f5067a581419f835d16aa07f458f8b01031226c412e828b27ea0b7c4d1895ca5eb10bca83833d12320b2c9b64e6791022ae46c296569b332fb45648e670f6e21ac97a8bd31b322e0c9a487cb163d4bd63e38b1f0866574a733c70711022ae46c286cd1752183c048976a9b3352d410c8c3a95932fb46cc8be516da2cec5ee8dc70eb22ae4bb9981716a911862308ac88e5322045618a6b157236145608a89157634a46658a791e660ab42178b97178e2ea45f28b6d16762f4c5ee83a7322e41343078c9f068a21b43948e6701224bd45808471163d36665f6981710d63664c96821d296964b659d8be516da2f4c5aa8dc70ea65dcc55c580f8ea65dca97ac1d925ea17b4b29580b8fb6603a6ccc5d90e0e605c6cc856f324a602ac94cb831e860e9ac93cb831c2a2f4a6ccc7090e0e1c2c6cc8c3a9cf322140488e78b02f10bcc0b5925b1862f72c0bc673302d648e5e18b7b1c1e2e82c90c881157236141d3517b984a101c8bd5913aa62220aa91c2152a45643613d91ccb20b10ccbe4590190ce3912c7fc7c7163d543e9ab950eaadb1f84ab656058866581206cc5cb0b5a1d1c06c8530b1fb59c459d58f38fa65deac66d58931993f361bc8fccae7f5cfc5f75837b06e2d42c75cbc716762c045b68e1b06960624561897b25a602f2c6fd81923d2543a2b6c5730ada1c8ac6acbe916b25dcc59f58d397d21d4c5eb58d1968a2d3c9b98b48b19b05bc47d50ed83e643b2c65c9011595631e0488d52b18b0d7419b4e2b8c7a38aac61c7bf170562ee48c9754b1730d4458058b38f721efc5be58b18ff200bc46a82a50f1162beb2196c8b157392462c951eb1530724b955869868a2ceac32c3732a0560de59b83c117c147968f288d0985f52ac7978787151630ba9a4c86b26913c260cb8f0890372f9c5ea881b17e560d63e287c7161d60ce0ec8b3cb06321a4ad1580f84261ecac04c187088d5f5e0c48afaaf8b12343d657b19d422c02bb5c4332ed55e162199550aed30854ae5575bac0623daafac8690f4e57d401e4bb197622f72baccd0506795c062ed800e95d30d0457456d585e22d52b65d769175140b601e8ff520595ace31f8d1ead2b3b0c395521b8c86486ab12c7091a7d32863ee8ca0a0c3108c83055c1920a32b29a1c9050e164d0aaa5c86326914f864309836a4c731d484a81f5005a12ea903c21506d24ea47b552059212224a143d4ab091a4282047c10b050e023a8a3d5c11565400640c87872d013f4643188169e33042c1228f1900721c2c218811327c24814b0f819111fa40041d583b130623f42800c113086200dc1154f19848a042c61d842d043656b4a1887af111a23d275fc86b293d3666006803d09da21ac8024d8386ee2aba6bfc3752c492fe62179550919704fc0d444c3885e52f225fc86909ce1eb2233c89f1d7e238a227c41711950e9e3058ba8850f16242614245850e091408585e50bbe19cc61d83a7006e05dc1d896a5038a21cc90343a7807a09c41d88e1305aa1f5c2769004845708ac1d842ed85920b143d742ab85960b3c3d74287848a042c6c184c0848b042c143824505da366461d800d074e0aac3e88467107a105c2274455951a2cea227d76f1afe551cb6542ab921e003408586ad112a224c0e081c50c8a642c25f883d17f2113c22a82ab075e5cecb4a4bf98d5a0704a5597592e763c621d3cc3b001a042c143824505da36648a387d108ce20f4aa583a71afe4d846d2835f0cf20c8c19281e717f135fe2a58d7e874f042c14382451876552c8a387d70fa21edc2ef82ed1b32086c6d28679021a40041d381c703922fbc59d968121e22db4b598c12a003086c004833524c6169c80056cb87520eac1359695821a19dc6bf802eaa975cec336826b075e0a94c1951479876042cbd68244951b2e5c290cbd316022c7c9758b82883764b45ce42ed8a4230ea122c2870216451c61d800d0bbe09144878d012d961f443eb84ed083600f4176954b28962a3220dc00d001200dc20d88732d295b2eba988930c8a13b2122c5df187600348a3810b048a1f5c27696cb151a0bb401b811310e65d6c1d74a8d8382070c54687b4ad97177c61d800d021609143eb84ed228e5b2c176803710e6397ab65c3b3021609143eb82871b32451c3e896810f6e43c40e48bef2d6622ea122cc3b228e042c12296cb05da00dc0898873075e07143d756cb8382070c3d78a8d985a0ea2122c10b050e177c61d800d228e) (q (ReplayFast.packedGroup 6 0x4014c85508d8bb2547461b86b10d5e07cc2f397aea00b07c47de9422822b0f949b68d0f021a045436b967d038a366614c827a9acb07c41b98322941b2fec3db8103015e5ddc47d85b1296619e4506810d0ff10e260578ed5015e176408186571aca2e5c5e38ba917da2d545b68be5115e0e2417e90051b322f4c58f8753069e4f743e3952715762b04562906b05f20bdc53c8ccb03fe24d4846886911f6101491f8e1d1252246c4b2849b1dda3fcc6d3867b103201bc46a83b3244d42369ee8ac5126a2b0c5358ab91b0a2b040ff8abb1522332c3e3906b175222bc1a787532a4e580c47d8849007a053474d8b0103123d5487c923f211a469a87cc8af080e0e3c6078c65144a309492897b4871322bc5b6879111662cec1a28dc705e264449368abb1572549c6558ccb1a5236143a9875f0ec22c041898bd31d7e019458f891f22c625b4509868f013217bc97f83890c2141ae8268a7d1c6d411e5618a6b1572361436d860f02a21caa802c5e71aca040c2f2800f0bb2086c0f581c7125a09f275fcbff042a3a7caff8c709d3f085482a4e9b81426312733c2f72c4136662ec97272b9a085474a942306b64e6c06393130499359605785d90206568c2168869007a044c68783b1045607147b480a1172e2fb459d8b0100d663aa662c869007931165e98b830ea612843e28dc51b4e0724536c05b250d24ee10786ac902712846d3472997da63fc5e9456f97da07465e987c51705040e2ec810303a2042a081c5df17522fb405799010bb202bc08181d10ade08fc3948607172e2f7401b803b1c8a3fd41648bef178e2d545f287090eb22204442919d0f820cfc59d8cc5163d1ca687081d1015e15bc0818bfb3202220455d8cf92d9a5a048028bee8adf040c0e8927321c215bc3948bdd0f8229b458f47298206074493990e10e522f944408abb19f22f74665838317de525494288a1251e17c445c923d060e2084a954729820602bc2178439251515be5fd8bc717ca220455d8cf917de53d45e94103820615bc9f78b6c8adf074430385d90e5215bc057810317f622045b68b55072a1c22394c0af02062db4217890111ed040e30381d10bb200dc01d80af020608fc2b7872912762f745aa87091102221474798c30f820cfc5808813163d1c2601b803b0e122ae249dc0370076219c417977d1875204e00d902d1c891cde2f386d68e5302bcc8085d90c0e0744081856f17f6220455c8037007602bc5aa8709afe639142f38ff508661b5e19a98930679040e5f6927303a200ec057872902062f74c6187c10e122c7a081c729085e02bc95d82cf26da2124870927307060744156803b0cae220455d8ac1158a332c544873717ba1f3c5e38be516761b6c36b87592d563ac4c8b89490f3a2e0c4c286090e12040c02690b7163d1cde4408ab91b0a10bc30780912c7d1ca6870842f24e610e430381d10bb20ab401b803b17f63ccc4408abb158229e46658a89102621247fa82cf26da359439487370f3a1314a18833d076202acbc880d701a61f9cb5090968e6f2f6c5e78e370e6d204e0578e448e6f2f6c5e18bcf166e1b6c36b886d322e309a394c6071cce13d4394470ba8f2585a384c7e1290a204a383c3b7184907460579572816b1f4485040af988a02d405785d9021607449728867043a1ebc44695b085171f64aa541d18bb2042c433870b0e121c1c16882cd1c26516c40b87d7292102be3838ba903a202d487092730e0e1764145856f084a10e415686cd178e24ec0578885067e1cda057c69115762ae456182691996361453588a50be2182c307872716a245a426a8151015e3b6249dc0b503a20e545f742698d222aec55c8ac31a46332c6c28a6b1e2217c4305860f0e461c9c2c98d9883a302d40e8891928d9074605a92730516219c385870903a22fec417977d04d25754ac941d1a1c202d493987070bb20a2c2b782ad0d9a220455d8ab91a5236142198e9b1d7e43e45b28b6116d22ca4305860f09aa0bc404899052c024d2449d8c0f1db247ac7498e9f03a241aa49dc8811572361430780911576332cc8b860b09aa383c5618a6b158224c469482ad02a202547d48aef08e22c348238c252eda24ec0e6910ea1f302d474d85d90d9a49cc383856f32422ea42198881158a24d455c8d85055a183c0489905178e2f7426a93492c022cec45982f121f232ac76c5601867e58048125349807e30e2893c82f2f96645275fc0b524e62d5274dc4330e0e5dd42f385e52c8d0a2e5f680b510ce3afc05a870710ce1b3455c8d85074e131411640b58bb20a2c05a810b120a4cfa05acbed0e0e2ea474d85d9051610e415686cd269213d48709605178e2f94ad58bef17ba22843ac966f17f61f0458f976b1486299c55d860f0c161c9c391888509aa054405a892b225228cc893576b999633e494285f1251e016c1d9830719ea2ceab37c88115762b0455c8ac31a46332c5448d8514d63c442f88c9f0c1e366439356058d9a0a2c74d93ef17f6220455c8d850c1e0244212870b0e1259ba9a4ce9b0d9a2e0c5ee92f58f7e3a0274dc7071d362ea2802d49511713afe44087b7293d3a6e5f68e9b11021edc75f4e9b90d61b3455c8d850c1613148028c3a9b330544057912895932d945a68bcb13da3adc17b93c70d325efa4d8cabb1572348c67c8d851e224eac41188211c3a) (ReplayFast.packedGroup 6 0x10cc05a88ff120e00dc2f391cd28620cf41d886d707660cfc04880f3021a100c1408bed17de2ea42ec8b97110a496455d8ac516762f7402684d317ca33e44509285251e0f4c179921281a702bc47f8bee816b02bc37b9572815f1764057810301a6042c05a885f02aa408c12385d90216138c406415581a602bc2ec810b016a055478c8103072b587c12384350ab23f1cc2493e0816b177c2ec80d3021605541ca87d1015e30bc78c81030a5662b4a2785e7266e21a405a84351876481c7b4821b28ae46fcc7140b58fa2363c63880b48a570e54069852b101b176408587d1097e1ab463a85e7313114ae2ec80d302160e543e885e50bce525a1cac395015e3cdc0698395268605542ec8f19021614ac4778c3b04363da48df809101422fbcc6496068f4b5ab46e946db891a13b2295c395015e307a1cac52b0bbe0e52295c0d30bb2042c08180af07fb34fc01e4395872a034c2ec810b020623bc1fe87d71b1d0ff62ec80d31e32040c1ca890511de055408580af0bca179c01e800f0436369435694c511162234010833907fa522413e94fb038e07ec192805b0cf62e5c2f88a3915a63d1c5f743fd8cf261e409b9610872b034c2ec810b020602bc66288fa82ab02bc06988fd11ee10d42ec80d3021602bc47e8d3f136104564f296ee81a7177c0698bec81d3332c694852b0bdd034e06980af01d2045443295a902a904562ec80e9022a040c1ca8423172e2fbc5e38b55007a0ff43488b3b2fde2c04230c3631e910ff61ac86da872b02bc08180e92c064a2a074c0d307fa03a44178fc881d3034c08a83fd0bb203a45fd8b9717520e545aa8b6d11022aec6658ab91b0a2b045448d2914f22b0c08187a5072a1fbc32b8bc717ba2f4c59d88b30ea20d14178991708c2388a074c0e917511e962ac88650072620440b85e7186e4c3c34bd50d2d2103a62ec80d307fa21940578115072a156447d88f3080a00e40818fc73102205c60b88c529aa4c3c88f85e72d22397ca8687af2d6a04dc26284e30f6e19344408ab91b0a184404880e92d510ff65d480d3015e04542ec81031daa091c11f869707fa20bc7d5991521ba179c3c381c9095a12d48f388ef0f4a20343e0800f03ca2c7a406c5d91daa091c7d5823f322a2e5c41790dd0f0e12d42f384ad3132124c776867b207e62c401e81070282564c0bc833503ca584a3d2cb6916a25e8459b8c5711090ff6081960301a602bc081824717f6220455d8ac312f62b045448d29022a1a5c11f892d0bca13cc4d88bd310923b542ec937327d207f4afc833d066a003c04880a10ca2275c4f694790aa6203440383fd038e14bc0e48b5d1c461e9459549edaaee515a4ebd8d1256a51841ad801c9363040c01e492d815e040c1238bdc8f4b19acc0c4697815e040c6294247ac06587a08ac0d3020610b40aa94730079034e5f6811501a6091c211869717ba1e944428881067e1f04c288b1e8f4b17645aa8b9715762ae45f796cd292a5fcc1ac8eca8d2f045412380af084623ecac480d30bce1e940fe88490bb22e5c4968bdd0d2e22043e08c3b041a2c7a34bc0af11f607f44248abb1582332c5e38a8917de1a4495285f109262f9467c96ab250a4a3c3db83070d2e2cea496cf3317f622045608a890f3e2f723d2c423253a50c21c4d68117f63b7a123c1150bb2034c08180af21c224b42118dd1302a21a41c496cd292a2f1c5aa824716760d6401e86db9d363d32123c2f123065fbc1a4824716023afc58f4389871200f2123cbe52d022f4c3a982468713108c08983890456086c7a942dba8c619e479a8d730afe08ac16d83b08d2f5f443c5411597da2ea449686db0d2e04543d2888511020cfc4d880af047e42045fd49b1910a5e844d88b6516d62d0c5948759233926c6c3488848f4b045449686db015e1a5c11f80d30bb22aec5608ab913ae33e45448d852472581c3d28c790cf65474c0a47a599f25b3408180af0bb226c4b1d86912f024a143ac803d05f210d456488fb09a6212496a87a49363176467c96072d9a418c4f6492d81a62fba457c35b2a051a5e06988ae822b034c36d96cd0bb202bc5c78b8b17362e545af8b47115e08fc5c996a7141a1a5434b811513620d441a2834f15e624b459649b18776221456789b1104645ec99e41159736581c08a8b90941b38646848b2d15a6348c4428e4906a20d3c5c88af3125b619458848af820602bc48c8d3f2eb51b6e06980af31750e2608984310755045667d8e4881a702bc76a8bed17ca2db45d4838917ba176405781030eb2443c5e380d3047e2d5450681150db61f045fd9005163d1b6e202823f0db6176461d81eb31f224b419696988db717645cb8b55047e163c5e986db1c4a2c7a36dc881157629e471b88af0eb2292417b82f9158a24d45608a8919960d3c0ff923f004e28cc36d962d22451b6e55c8d850db6411c70785c29c4b0d6c61d81e3041a508c989824e822b02bc1c488fb022a42345fd4a0d96765fcc55c8dc6822b02bc5aa8039071222045608ab915125fcc2f38e2481a702bc1c4910f00722f742ec81032b4610b442485b50b56045459d8dc715822b0c544897b01a61f045068b1e81a710b42ec8eb12d562e0c0fe9431067a0244ab8836701a6035c29b85311ae61f9a887c0af020643e6b019776a00b4014c6b4e2591f6389436b500583e2)))) (q (q (ReplayFast.packedGroup 6 0x315e5cc8bbb17564aa4761948e98a7078c1f79658936302841c48379003626c462b8c9f007a137404f8c52993f0de400d8df493630e241bc801b00ee01fc0628c9f2efe26c429a84dd007a37d61729706993f003462949b1aefe12a463b802f05ce327a04ec38906f2006c3ed8ebf013a00f427185370b56351a04ec7db06f2006ca518389013a05cc0cb800f1f86137c03f85370a6a160448ecc7730f600ba1c4c3790036191c320863507121f6ca5189b10072399c1d983ef07b224724d8c01b06f20e243ed8ebf019600f427189b118ee37d472d832a9beb1f6c6fa49b187121f6c00d89b11c893afe10982e504a92476048809d001e179448e4e6781960e243ed83790036528c068832b18e200f404e8173001e11ac26f8e5b846e1ec2722c4e319a3171c29949b187121f6c1bc801b294612a4bf5491d97de39145698d890daf2ee45e38461a5522ea21c4c0d10c6a032c1bc8cd11cb60cac1c4841d075611ac783816d046e1b5a1c4ccd106f2192c32380cb0c8218d4068801b2622396c733890106560134211846b04860b944d88de913a62fb41c4846100790e265fd8881172e0e2455d95c9199616a42d9891d0bdd26c65f08bd717e62e6c5d68bcb177a392433e86cf1361399e211846e9cb7334402680cb262218d432086470c9602441d983ef07b22fec8388abb157233e46c28e45175a2f2c9548bbc9c8b274cbcc4cd186f2032c98886350c82191c325809119a20cac1d983ef07b22fec5cb8bc717da220455d8ab919f23614a298e258d221802668c0910c96191c31a81f117f62ea45f6888115723614b20860e998b274c33e8bbc993f0954199846a98e300ec01b82e504aa34e42354c5786f2006c7e185370a6a06742c08c772c3200ba629c00f183f078c106825295932fb42208ba894bb3dac10a93a8880f0b7420391a6941b0d2c17a805f062927b653c938b19f21d4c71c83051491275e3e9878693632aec55c8ac31996361453585ef25ae1c8c24992bc933b23342c2874e925b16ac2db874c90df01140978c1c901b0dc48084737810a0ddc321951901e11c261f7890b119d1bde48488cf119a1bc635c91e88d2f07647948cd100ca01b490c452bac62562c322863302162e745e68baf291e2efa22ec32526c60214a6543958fa21ab4aa9419191da23bc0bc4103a3ee1e340f981eb29b615f401740af973a55745ec404d8bb202bc37b804d0216240c0c880b52c4a580a026cbed009a02bc37b810328d20134081946d0d2d091e0f987888207013405786f7120e23fc081937716aa2fbc5b68395047e091c5698d23110a22047478345069e2fec2958b3a872b2fbc9bb8b550776229405786f7007621941ca8fc71d3e206458f834f159d091e9d588191f91040e2ec80af11fe241c02686f7227a055411f99010bbe2ea45aa8bef172e2f745b69603114a0eec47d8849007a1bc44428acf02062b0455c8ac5103221ec1788a891b0a24d459d824717f61e7c158845c8de30d141a88b3b1d362c02081c3bb114a22145679527157620643a8875b0eba33e46948bd31a12091c34c8b3b06220a44081445d815e58544248435029a1c7446c8657193e1e7c53181fd25a6183a123c5e50bce622c3c44155ac3e10cc12341218faa476a069c14f024240a2026cbed17ca02bc37b979308ba02bc37b8155009a589406988b52d9a17644798bdd0eb21bc433d973b187e2b4c51c8d23110a0cfc5cb85ef0be227341c4849300b60c0cc4e8b3a8de316ac2d88039015e1bdcb4898890e95013602681550d2f02bc37b975a88bb055405786f72ea905562ef8be5175202bc483815516d90e9e586835315dd055606988b502aa5b3405785d9009a1bdc5aa8b9707760e9c1a28351069e2cec5808b1f08ba08fc2958bfb1db65b22295cb1f30ca2c0222ec8b52ba63afc10a96032d022f4cb6495fd0ea62b4c53d9926874f02bc2ec8b9716aa0eec45a96cd0e3a236432b8885159e2aec55c88192d0220844118cf91a52361468493c70cf6387452e852b0b1e0e9c22e8bdd0eb24a142698e6688bb17645cb8b5510d2117474f8b3b0d2e2c7a295c3bb0bb22e5c05786f72c0623ec438852b163e1a5c59d803d0bce179474d800f1ed207acb2f8f2f0f191a5e178977306260194a24452b9d7e574c933445d8072179c61d81eb1b4a1a5a0aacbe5175202bc4838b6d02aa0cfc1a793bf163d055629580af17ba1d642ec871d01a605542c78b9711421bdc46c8657110a549c55d8ab9199633e45488d85278e30ec0d7845d0d3210b4ad1886f10921c2441189471c3a282c52e83a7099e134c9db43a7874e49640af86f08e132b3c38283b304b2473222ec8a1116a11741c4452b82aa02bc37b983088bb221455d8cf91142386486c928f1676016c1d993b085b706342254155809a034c01e88b5015e1bdc21881131a8a0ec411583b32ede071416d94312d020cfcb218ace81a7034c5f7804d015e1bdc0aa90cf015e646422e887082ab0554b12803c88bb02bc37b88f70d4a64642d896910746396a0aac0af0dee23dc352816f2d763174bf44103876a43dc4ce404d815e1bdc026843311ed02d643588f2809b177c2ec80af120e02d4026810302aa117459e4155815e1bdc5aa8b6d16761c246e34103815e1bdc72282d3086600dc39b404d815e1bdc72282d3059e) (ReplayFast.packedGroup 6 0x19f4905451f8a3e0082733c9091c4f233c46683e71ead373e6948a4923820c6417a891b079238726e4c67b0cfa4bdc466475fa4421d7c4144d9fa3820bcc414876114912b1e9ab957c92db1f6444a424997ba19f43678e8720b103e68188ef681970dac367871d01962fbc34080f9283a2e0c0b18b971d0e2f743ec8a5c82c70dac8fa907b0106190ca1388990476092419a8f531c4e03c207cc0cb17de1a04451876501f22f941b586cf0e3a058c004800d12da47d483d80830c860ecc19388bd31322b3419a8f531402245432d88ef0a762b1a4b6c6070bd3195c77241638eca373c0658bef0d02228c07c836b015a1b3c559805b010601dc5cb800f0be211dc51a8a010cb6197c2f88a3b189e28d46c28e850c1e457c2cc8157013225b451291352ff6151a065c0f917ca0dac36786070cae1d940b180cb1b4223f44858bf116da22a42f48ae1147236247338b85172e3b9433e85f100b62aca5c2d1f5010623248f484b30c0917a6473919311c610145aa884920263edc1f293ea8197058c07c8be506d61b3c30386570eca192c3218df517062e5c51a867d197e3a1c5ee8ee5156601dc03f80cb0bd2305c6858491080a203c42f8dc917e1058e367941d1706058c3218b970cfa3a1c5ee895b8fb2481a0b1d41d17060dac44c8da124d61edc47e8bdd212e2fc476187511152291cc508a89080a2e143d040f986d61b3c30387ef1b3e29e46658cf91bea22646d087b727c62fbc47e80f9163e5074935967681f3367c6658df506d629e444c87b70ea6256c3bc8d9f199637d46d08cf906d629e444c87b727c62fbc47e890b0eca281c45687ef02c61d4c0e481d7064603e42b191e89b3f22b43a9836b0d9e290c73b8bf11dbe23f46d1906f1b3e41ec6fa8b830f6e2e5c51a8a3b25b219f4250906b1ab628046278bdd1e520f9432d865f0eee1f645aa8543103e2c7c0e780f69e0f49ac10a843d0fb20354ae54edf97de1a043b287ef2d02290c456875305fa1b3c7618b1f1b9e3b7c6c18bdd1f1652345698acd14f628043bc87770722196c32f81cf0ace11ec07b804b05f53b7e3b28a431d86373c5f786810fde5a0473b8bf114ce1b3c5c192a90c1602446a98e671e86190cc4d8b969cef2b7c52188ad0d9e39dc4734ec386d650745c192d917ba4aa473dc0910879058e34186cf02c5256e1af87650fde5a0440e881f0d9e22b43a98ccb140e37d46d0890b11fa03e43418163a286197c5aa80f307ca5bb41d7895b064503e65f88b6d06be1b3c45682210fde38744a380f91b06399c6c48ae111ce4e7447140f997e21b3c333974d2cea2f745708ae703fa08041018a87066a0ce4c1487cf080a02444a78923030203e40b14e6786be1c7401092a90122342c0778e27b106232a6fac64b0c862e0c86a8b969b9f1edcc4b8dd499a3128453c8ccb223a331671a85f28abf52ac2af4c57888a111c16e8e26923b447cb91460982ea1c4a299c92b142e183c3058ed900061362254cd4717fe1084639423789be12b429940dd805e1fe47b8409d813a573466286090c82027448e80dd06f2373403b83ef2cfa08ec66c40dd923a0fbc66286090c8202741bc801b01ba0b9c172802f18ae01dc629800f095239ec11b84210675315e1bc8dcc81bb2474a638cc5266a07b401783790036095448e83ef0c1201dc06e989918e2315c254491d86f2247402d8dcf064913763a88e62895312a401e84dd19a1373e48e805b013a0de47c8845119cd315e11b8c56923b24746d9c7e130c9331604e837900fe06747c8491d8c121904323864b1239315e2108f08923b2fec5cb8bed11022aec66595ab0be1182604e8fcd1bea399c04e8db318ae006c1bc809d01da020c02d891d1b9e18241028097198a0b9c01785c70a72124c25a8bed17f65f62662cc57013a006c6e7837901da020c102809704aa4cd40e08c3a98af247400d87db09c614dc2e3802f03da0b9c99a4609ac62315c04e8fcd02f6006c1bc80ed0106016c6e78ec330ca2f1c5fd8edf0c123312761c7b7198a2f1c76f860991022aec55c8ec31996361464f8b8b171a182496b4edf97322eec5d5952d193e1b3c9044e67813a006c1bc80ed0106016c73390150b6616a43db87e31dbe14c2761cabb1586332c5358c9f0e4e274c5cd4e67813a3f346fac19730751c6603b800e8e271c4c026871898af006c1bc809d01da01dc041891d18a6003c7e6819718ae1374c1d4c5780360de404e80ed00ee020c48e8c53001e0fbc6e7986f095214c42e398d90b06235204ec0a3013926c62c586c2923b0de403f8389833a3f0a04ec9b10fc61edc1c483790036028404f8e671d86016c03f80c518ae027448e8df51dbf124caaa491d8b96173401e841f123937d600d838913621f8c3db80910a6213145644c5787de314cb3e977f03da090c017846b095245c426e8fca813b3b0c062807f00b6399c04f809d13621f8c04b87b7071202441bc801b1bea315c21185bb2826003cbae891d095213742984ec39cce02744d887e3012e1edc1c4809106f23f0c0bd81a31989399e1bc80832a3533165e38cc517162e645c68a4194824aa2662cbc7198a2eec5d5952d0d9e3b3c9544cc59102331455c4df597da2ea480e8f84812f013404b4cc59b0a1b5a62bcbc718ae220455d8ab91996361464f8b8b25522e3264fccc50be1)) (q (ReplayFast.packedGroup 6 0x532e33d973b29be22e2a61c1a30c8e3f32a60cb990d0e2eea75dcbb917522cec5808bc717de1b3c0c4868111463aeaa59c29705d1528e5d792a9179952561ae9092a7132ae465f8abb140e4e229a3d469268d477e8ef8744a9234aac64d92b6a07b074c00092f1062204bc81e548d96e601345b15489886610d4a91803ca90b447c40b4c739d3e484c10a8bff18e605cc19c54758fea196aa39c7df240d362e3718d8aa8d3238c16088e6a8c31f7cbcb54578fc235629adc03d0e0251a2713ce270ff21aec1f488d09e3f1b8cbdc4ca186e2243c44e473d8fba2aa425b8ca126b614e439e8f1f0c09479e41788cd0f0e161c8f353ef86d22c729f5c62f24094e3646886bb21bd4cbe7ac85fd2aad4c2608e8a378356052a295c4a115e11176a6e88e681130f94044835f00a60c92044d38d11fa242491d83e52612359c22e8f19265e0d7c191832500b60224c70802b1ece0ebc1d5880904ee202c4f98405001e10aca3385e1091e473c38885b9042a16ec2ea8ba927d62e745e68bbf0a5619f451b53eb97722f1c5cb92ab15ca29aca47532fa65e4c246b3883b105e0f9422e923b31c25b9c1af943ea65f0f94a1d4ab5a99e59da22ed3091ace4e341f28ab50ff220e4042845d250e223c3c28604956b4fbc9848d67265e515c9c68d670bb24fac55a888d1ad1515e9c6890b13ea48ec1f2888f111618fc191845d003e070c4f9883504f60b2c12a532f87ca4db41d7816f06be0c942ec932ea7df4c246b383e5005a0d7c22e5309a71a23f491d83e5118a515ca9493091eb20a6472553098f4a070c14c800f2612051c9f78325111a51262458786a613022401783252612161c4468786a71b0f944689449271a0134a2bc6ab048951261f288cf11a2162c9df800927de437c01791dd00a254429f7c029028e4c229c6c3e5119e23442c593bf2a520a747ac802f0f4a051c0e19308a4770f941bb91f306460c9478c807f00ee49bc14c802f2476233c2c588d0a61723f45f8523b91fa2fc41f28377064a01fc19191f31e3201dc9378299005e070c007890911fa512480e9457247627cc1f0827b182e59ac2a8880f10924c2c1d5840511d14c2e9858e9b023149be1f293eea4770f941bb832500ee01fc8f98f1906462fac9c681eb03e61fe40078d67095e15f43c387d126d2028408c83ab24de101491d880ea8af0ddc1f291f31e322424191832500ee512447e901d00fe016c5708ae514723624535945717d643240f587f9001e359c257867b0f0e1f44c9197c7325217d2a2bc909178e0f941bb832500ee51248f98f1917722ea4a29c0cb17a551261bb8edf285d2ad61f28323064a2ad44f9808527df55349b653eb87ca0dd4b3d978b064a117403e8085106a477408c803702de09ec9b653e1a02a5a829dfc3e5119e234465187f9107604f4b5681eb2dcd4ede843848f0f61402e47e83710e120fbcae2940f276e402c53086450fd14ede1f7870906e223f4ac887f90f025f9a805d3b708de23dc0a1900aa76f109c212930d08ea0a8c1745345920a3a2e745946b268a00f29ced6970c6e3a94a1780a30482147c31353798da6464a9bbc82307a23e72670c69910423c824f5c87710f233843bc9391062a04bc14989ea8adb15b42f7537380264a4a9a9c8ff26021bc44674aad915a2ab28c4c82f23114d263ea87b0a6870a8c175494d929a389a99ec6e320f2182c23f8546a66b0d14884527183060b827a3c3e531f525563438cfc929b30d47a346e591ca423c9384115916203ec0be84090dca025408a895480bf0bc407e809300be45944a689d8a5ff0bc4ab14f17a56e1b8c78b52f786ca4b56211833aa57b4e5435a82a926013f662e68fd8a57700a413794eea56b0dac83788f1066d287650e8d89099645bc608529d8c5a139431345818b02161c3a54f838d663e0a947cb9d0d222fda945d08d0bdd2de65c48b2b16ba17ac38e8af12c9a09145bc92738cfa499e369920aa4a3503c38492399ece26c2917c0690be1489e1b891bf19ce486610d91349d6722a49a988e29d4b0ddc759909302d2232a4dcc4e51d4a26e42d59752a4272ffc27482150faa1ab474f94c3001e3da4a608a988c07161c19496ad0c061b0a907c7450e9a477e0a181a4a3b73b4444044f9921e191427c4cfd99fa220a244d35702921e342c384892e6a00ba6cfc04d17711d7e67c8ccb11464a0c45c85ef052604bc2ba8e1d1252009c4b28a0f153e476c8ef806f060e367c3af8a48a3bf000c022922ea3b7332c2f785751146281c25084951052367c0378045008629243fa95989b3f332c2f78575228a367c48d51a79146000c02195990cbe460e2cd8546a2f74754c4a46c780521b1a383c3b90e0d458ebe294ab26f1451e5d08bad0d022e7a89ec5e51876086c84351359566013c8a351238b5e1822887c5e50bce003c1079086a19f4a042f9908d970e12845eb507195ea2e847508b60a0d72dc43438b5ea0b30eec45f504784225022814d1df28ea0eaa802c6b523c93f2e092952a9f931c9c5e34fc7af1600ba7d5c64301e203b43028143241d3d263e288809e8f234441b8f569e6f028cb57445b9d66116c8494f358c764812797c1f3005d133610a8c98899313242668c108f371a0c3cd4ef788f2135a76fc5e131320c8a761c9d3177a2f2c33e8b9a966b2cd45d98bc11cef) (q (ReplayFast.packedGroup 6 0x31742c39188ac0f1f7406e56058e0600f2af9c3672be558060069086abff1e1c3c497a714e657f698a85b1102157567be813b2d4901ce06080c3008201caad4c00d001262643d38788ab3f4b6c18a92f106320bd41e491fe9b9f0d040ec87bd0ea229e46948ead0ef64b6c18a8575093621e46e74d5f86d6424ca178d5f2739566648498a4ab271f7465653378012397499b85b510e5564648488ccab0705a40b3833caaef1f6c1b48895113255c63228914aa435004a6cc6871771510640885b1102932564308c94a77317842ef932b9022205c2bf855ca5870d7c191832513e60ebc2eb98e0a5830f2c9dc528b86c2352293cc42924f1497e3218377010603b290ec37d19a5485e1af8f4c9aff00e401d84369afb19f45df4be39b061f8cae695d3042a4e6c0b981ed086e4a8416a8d7f0f651bc66268a3516da2d5465f919288a34d34378938c84875e246be404f8c7619243ef888b06ea4874121939b0476013c5c142438fb2181c3ef863b1116487408587b701120dd46858339080a08ecb3c832723d2016c35c934d2da22fc4ba6918b11d62b8451c8d89150e5b5cb14904f1705013e30382430fb2042c3ef87b701120dd4b7a91bf191a07b4202809102e63d5c21b80ab269a00ec02796d10e360c9422892170b7632745f1918b8dc62ee25f1cbe3015e462a64ecbf10c1e5d3464e424386ea0fbca638323048608ec23692c1191948761ba92090e021c0c961803ca4131bdc32498ad248223dcc3b88650b563d9c8fc921726ae1ae4a9050bd94d2299c51c8cf9219e51049414fcba17a0decb848fcb1ee62cea7e5cb3518c210e478c8383170642eca6c8bb91f96414c5f78b8d14722b4c7888f212a564a0a7e5d4d914d2299c51c8cf9140e4a2c9e18f2125063f2c32f50bd9e322db485d88d9167602241ba89152e1248747ba8b01171a2de60c49208966b3c64360808916762f1c5cb8f190d822cd447e925f0cf62de45f890bb2ae12de65cb8b791e321b0459a88fd0cf60dfcb4986371fb649ac85e8fd59e322fc45dc88a9265611743338405258a3f52995cae1245328e45c6cb83189a2f4a5bccf190d822cd446488fd24be022433d901d16f25cf4995957716be2e3c5c6922915e555de80e8bc72ae32db49058b00a6572bac5998b31165248a60c4872714ce29947c0ca07197e495a783cc9b27a12de692f83e1172e2de478c86c1283a2cd44628bb9178e2ea41248bd30fbe1e1c2458de296f30dfc7834a29b2121c8c07f859114512cd61b48bc71e321b04914921d172e3e04995925f011219ec7ba85f507c255c22facb350bea2de259acafb166a2d9a2fac5f5167555c680c97548beb12845808b6d00d6062490485f4a4533cc491487d912da224c1bf864ea4532f745cb932b0cf62e0c5d48e872b4e2f4a623cc472451558e7b388cea02f350462d8d4111ee554480b532b8d9a5d545f88f191bcd497e78c86c112163e6c2c583df082e497a878d049167540a61d5959f027a00ba7eacfd52c1d09061208dd3a1e2199a120d3c10c92558c08594df11ce238c962840510920cd419b90930122027c0078f6d09220b2c407821f103258c47ed824104762b7401590291ba60ecc5f78f9d15a63624b7b5029a05203c47e7932b0755558e2ed85d929be239c9628405001e027c19b50299f2a40a2aaecd891472648c64f97c6aaab5cac1928ab303ce0ffaaa6c35f31f207c4a7793691ad2186c055551ba75a52e2a77c35f26d200dc0b9821f237d538631b88910c5650fc3e8861b26d15306ad08472a94704fc0d35289a50217bc9e1806900c24a22816c277075d3d0642b841111c9114622895ce9e13572c01b902c9cb717742ed800f096e55b2726c219200e1eba686c1670e8d33d63c4878703e63432629c2a703ed2fd63ea950295ef2c1c57b8f1715e9211e1538846976737a445d492197de2ee45cb903125021a1c726421386da33d403b82132aca003a109c48f0425109e2f88b9684270db4109886129460c8a109ccf500ee016ca8c809d018a2fd48fb836d103224843d687b50f6e1f64109820f047a09040078f09007a620c2f28405032e109c23a89110c622e5c6298bed1102369ca7786871e822eca629cbf3173642346d3492199ea54640628bf523ee2064424885f10c600f41b68323032e01dc02d809d06da078c00785e529c2396c23584052982314c4908ec3172e2fbc7b785f0a98310143ec8c5398a62fba72dc2431cb5528e3d6823b0f69365e3438b9e99eb0db41924c5397e223946cb8ae12982348c0e84bf5805600a41f6807f19ea211a062c0a7018a305c03f94c6818b531c062890d1202029ca8d951900fe01dc6298bf5001d3c26109823d1e1200f25fac36d042a573497995d329f6028c04896d1080a4ea42738c3b0f6e1ed442494a317ea2eac78b8bbaa94740745dc8881157232fc6c288e7294503161b680a707de0854ae695d3298e508c06293a9048611d2a96c2e7307154a63d786ad10e5548e3a98be4814f548c1f795cd2846029c0f1960eaa475734ae994c72583013c9605521af122102a8ece6317a5546e3ec8cef921633baa8cc5dd06da5c0400681e3284e175cac154fba2e2574a0e8c1d1110153d61b6901118ee3f1aa77d4df15762ae467c8cbf117254845d646558c0a175c32a54dd9c0e3e2a2bcc579101d) (ReplayFast.packedGroup 6 0x2a46338e5e96130694575c1692a011b262c1895b1806086c31783310bae177c2f093eb1cba1ab43d7862310923da470995e905aa30b40b48b010e9a10147fd8bef0d924a345cb8b3b07965482364cbef18ea57fc0e481e9103220c4893867b29962b4c4ea8b3b258235445a345838b06242458083310d922fba574d13f0d1231044bb46c98bae2e5c5b685df29be2ceca6c806b1c16380a2d3c74d2dfe5cc47fd85a70d9249545698a391c2e2cea3a6c74d15de2ba4575474d8e9a0d1c1a18b0c8e9b2ca41a68b088b4f2bac5838f2d15d9160e31785e1112e0da42d38f150c4e02a42c141a5aa0252a40d245838c5e0cc42c187492fe2573c6ce46c98d0e2cc45df83bd1695160e31788930662175c2ef93b9034a1d342c187e91afa1b229dcc13d029236761d597048b4f13bc2d38039241d0cc62eb8d9d06624ff49dc862f0dfa23cca5685b51e29333eb6a8cce9e2b3c543134ccf97722c045aa88b32092333c7005239a4724502af8cbb9115a2f929dcc5d71b3a4ee419853fd92064ee6202842d2d5137266e48bc49ff72d7c5778b292be22d8a387cc032ab64ee2198c5e30bc20cc4387870d0c425eaa198cd9d0bae177c47b88fb11fa240c7618331067a4b240488bef18563fea198c8f70bae3674a7885df120623f476188fb27fa21942da8331066e02445f78ffb96763fec5b698c91c050cc644783310c4d4ff62f084ef1fea02a49fe8626a45348a456955e39806578c4779628acab083ca625629a95a13ac72f55e39a8252b2a1cd14124722502933c67d17193726c0b8b949b3b24146538617315935f6b8d8dc910761fe441c95e3178e3c248c487b70fa2300c2eb94391b9220ec3fc88392bc6499c33d85df17ba367431184c51afa417cb14888d2a7e5cc433e8b4aac530cdc202951317c936766e4883910761fe4af185d50bbe17848c485610f021f443628c030bae50e43db8f092c52242c44688c717ba499c5e38d7d20be300c5f28b55301659fc2dc86cd0c423674b394d7d9afa2e72b14cdc910761fe441c95e31806175ca1c88972c5219ec1b292678bae177c5e38b0117722db45cb8bf124ce2ceab14cc030bae50e4784953f2e09578e4848f5711a20504af187489b93300c2eb94390bc237244849591119e1ae4b2a8f56a87350fc0f5888d2d3137262eb85df2872225c1b28dc8a873175c2ef890b1b932f1c5808b6d17722e5c5f88b3b1b92499a8c4cf09105e46143e885d7021658a48d088fd1216300c2f085e323125c0c88b8a73288220442ae8875005615f401b82d502325a94b6351898bc2300c417918926ca50e46f18f51207d60ee2d7880eac53175c8c28103111a4c2ea1f8c02a30b3c242eb882f0f0e645486e970301124612784c5d7172e1f7c9f58bc70bae3c240858bb90fbe614c58096291df22cec98595a6b0631b4c7bf530b8cfa4c2c369920b16d9605e57f8bb720922ce2c05c1051f720eac0b98626a02f23f480b4f09ac522ffc10a87df09d63bbcc2984e5003e0da4784553d8a8254f236dc2cd045a1b6c7e85003a5ca217c78d81770e26400c2d98e5e94bf18ec52f8896aa170bc44e751ef899e47bc7074feb866e0cd47f58009043d3d2e7a5803c9283233c7a8909e802f0d045188a33184a250416f8017046a26a46658d29228a542abf9cf332b0a29224e1c86d13855fa633e98b4afcf412457a568d963a2c3cb468b12af9723d40bb88f2af7f04f41d540a5814a003aac2d58516a622c45db5411920a5042515c3e5250e0ebc028813924dd166e2cd8263137628ac01a86e92ff152a6a80802b028652a2bdcd84d11ed344e19b8d1302ce528a8bac6cf11621a048ba8ec915a62b346c48a0120fe4aa2bd7c8a319f2281c45e865f076603cc1d657a1aca20cd410d827aaf2312c43c650298b164d5c814577792023b547f2976fac7e23d29edc46b271a0a5c1d4538da7b60ba2186cc81061a17ca92dcdd124b64e32bb6c1a30c8e1d3a3aec75d149206ec3d0452b8a562bcabb5cbf116aa2ee45d4975d8dc6464a893cf4f086e1d1c01c85ce8c0720bc88b91270c055d6ec808c032ee9584e1f7890d11ad583e4248c30936323444d888ceaac70fdcab1546b92160fbc834961321bd4e36380803c8def4d349c693570ded3ce6a35946d1e7200f28d0d60f23415cf644c88950c5e2452b9ac00d31d95a66b4c83f70ff2320c3c65449813e5124007572783e204843fc88c72fcd5c8e48486f72cb25c1e1fb87f8adeb1edc3e887dd2ced5b5e3ef8e68a7032db49c09192a7431314b4b8ba911fa242c044909720461ec416990dd2ea600e49d0509f919a427c46756cd80521b0ab4cc8cf11a21fe43c096acad235a641fa83f70ff25a42b4cc8ff2cb159f603f967cad233d5c980407780ee59f61ae83248c07180c46a5679953e20b2b37c04d11fe1b0a11bc4ad09be08dc29a98d90ca216ac69e4103a77e20bc9a68ca3190605240815659919e234441d8f56ac7301ec00742479076091a286c50d2c7158163809604ac9b13145ff564786ee19248cc564391ee23d4ac4963f8b6e1c4ab1dd8a506be63c437b94e5285a1e043f45629921633fab12c9031125586679783228ba308dc26f85d10b56408ab0bc46f08ea0b1c1745613828e5b028d0c82f194623340a4802f054a12248d056118fb2614ab07c835119a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22765e3804d17721a04451876b1bfa2ea41b5907b172e227432593bb17a62e340658a392d7e2cea44ec76b20f62e5c1b5804d17721a044518da1194a227459d87d72452380a3b5c04d177237f45d4890511fa240c5b68bef178e228c340876b1e2a0daca18842d1c7e46643d38215066e1edc5e988fb163e032c3048b3b0b5e380ca2f96c49e2b1dac447888b1c7d327e5cb8bb917de2f1c3408ccb0ebe327a71fd431085a087419b80a12b5a00f4afb87ac8ed701345dc88fd17de240c5e386811bfa2ea4367890516da2d543b5864b0c862e5c6848ad315ae28e46c48a6b325217ba3b5c76b17a637661b591988ed701345dc88fd17de228c4828b6d12062f1c3408b551e2a380c56989d514720bc417e8aab163e1e945cb8c4d0bde38fc3b58dd89e2b37f45d48b3b06ee4664a294d5d9aba0c4277dd185050d37f61b580a31b5e300a3e4c4e51cba300a2fac67d09421f246fe417f972e2fc438e82fd1e2a2c0477d806b0f6e1f643f187df17ba042c5c18bd30ea22ee425088a9209219f42fa8cd51c22542c40c8b551f3605fc5f74f15ad260bf41054efb86d20bf45cb8bf10e3a2c0477d92a317de535cad596cf1706007c0bf8bb9021609145aa973f2e5a0bc456989d52e7207248b3417f8da6412451a8ccb147232fc5338ad30e4e4a0c0bf83d1268d3bee5cb8b0105fa2fc438e8b6d31d2441c78c8bef17723c24b8485f49c7f01345dc8b831f162b4c51c8e3f2c613bce1248ba89c7f192c31f90991601384e21690929c1718fc6b0420f8bb2083a6edc37b122932660268bf098db45cc3be493b8f4a07e6289863f003e18ac3ec81f88f4b190c164c37f24d5083e164820f06fe042c3ec8287009a25b49e089148593083c08596110216083c6f0810b0fb2443a0fcc369042a459c6f99601053e07e2107c5e7041e003461d420f82161f64026800f1276083c3d78873059230b401b810b001e083c3ec87a51932007c1b482548f4b042c00780ab1ed10a1e2ec8287186e31b41fa87a484870fd4448888b048531b66ed82870d4a31b402685d9048a63a26edcc6d050e1abc3528c371bb6242c66d82a306ca340e23a846d02d24c32636c287186e17640858c6d1bb60a7415385e50bce38fc0074c6d850e30dc63683f51a0537763e882468f4b17942f397250f49340e725807703ce30e2636c2870d4a31b42ec810b009a09142ef8d030fa244f2681cbe517e22db45aa8bd32c822cec8c9875331cd0a1e2ec828718da177c1b5810b009a09142f285e7001e086c19c83350142340c6d28d7f0982242c6ee98789a0713b461697b698db1764085804d048a360ca0e97048a270da493542878bce176408582872e82242c6808d630a261f5c22a4513995e0a1e2ec810b009a091414387d10a261fe4c5888d50f125f447a845138bb2042c14387d118765eb42ef804d0bb20a1c0858c3b0fa2144c1228c6d28c6041c01e8e4d03d65c12636c5d902160a1c61d800d18da1f44a4b804d0e2a4cda636c10b0fa2177c48492ed292d144e2ec810b009a30ec3e8800d2c36079449d820f18da55b4a62851310e60bb412842878bb2042c143804d048a35f48a089091a063d9c46a813b0cf2177c2f28715001e5924b2a97049a0701342ec82451afa450448482872e0a176408587d9009a09142ef8d03187624ec1078873298936760158f67303135f62ec92169a07013401b8715022d2ff61ba8bfc850f01342ec810b1afa0a1c68188d5048a376c90b8f509afb01342ec810b048a1f64b828d03119a22342ec8f4c9a071764085804d0afe0a1c3ec87d110820aa4468888d2f121764026855f848a5c12143c2872f8a157a143c5b110e65f7c01b828686430514152832107f1319eaf8804d1df531062ec8f1896130dfc4b640b591ee34fc05a96b88dff54fc7ac883b269d0156216975511ea16dcac488712a0e0b3c8e683b107d2015408c46fb9212389a2c8c71d1d862e0c6148bd28417082c601836b0b2236f4010460dab322f1a2c8c6370bae178c1b58f368663243c5e3420b84162f1c1988bf10bae2e5c2ef8bb906622cec37d820b0dfe2e0c58086d30cfa22a40359049146a28fc6658cbf140225f4533865b0cbe1c8c3938591029e2c7c1a38013017e417ca3490350c191bfe369867d1152175c2f08c0306f61bfc2958a35197e280432d853b0c322f4c5848b828c33300c636861924d52c26369867d11522f746ff88e30cce206477946ff8fbe586a37dc6fb167517d633e86d30be91bee2eb83310df6177c5f88b6d17722c049398b968df7082c5e346c993a64eb4701452b9c2e17bc2958afa841718bc610820a8c3f243c68145a797722c0459d924d16a9160e1d895150751082e31783310bae177c2f185e1034a188437f86fb04164fac44c83690b05082e0d286fb0dfe00f43108c030b4e082c73645a7834a1bec37f862f0662187c3f48d7d0b4d187e0d286fb0dfe188430f85e30bc2300cbdb95dd1ed1169e19886210bae177c2f185e10b07169caf397aa834b18bc19885d70bbe300c2c187910436256c36487d1034a2c24af384eb192a3c5448494df2d022c7c59d8bef0f6e31045af8aef16ba4bac86b4c4187965b2456991d917a50696601821b0c5e3da419a86230152223472f81a5125b24b42d591de9613300c10d862f1afe2c2444683390c46) (ReplayFast.packedGroup 6 0xbd453d8a8718fe45e43e78575000e5fb2023d0d107ce30d44cd4031808e1dac0cf8bc7048a2164037891508720df4018406f833e09143d286431bfa01bc51a8d85008e242c1b58aaf0042170404885d90dad09166fe876b033e59045e3806f1996299c51a8a011b0a32fc51c804717e22ea40568b972266098459d82c917de242c24f8b6d1706464c8bf8b55048a2ee4454867d0cbe51a4c84915f1db10b266c2913315a632fc44f8f110d22350ca348d15245a0b22130c19f178e1dac5f88dfd175201bc51a8d85226659046658a67197e28e402380ad1b062e0c8bf826117de535c48a95ab1e22350ca34843905931c9c0ae912884c337f43b5819f2c8201bc51a8cbf008e2fc4485923b2f49067e0378a3915a628ec6278a35197e011c3b58bf11bfa2ea43c880ad0e3a243c324890916da2fbca6b819f172e345413083772c8e33246c18bd3163e3754164824517724f8c37186872556103ca4942c994722b4c5b68bd330224f1c51f8935146a32fc5aa987f08160eec8c986990dda3874612894f131e0b740c6844884c32e5c5b68ad30ed62fc459d8c13079620649418bb9048a0dfc5aa8f0b1fe1067e023890917de1924487819f1676131c34b8bd2833f1e940378a351b0a1dac5f88dfd1752360c1bb85d9010600845dc892701d901be023876b17e237f45d482c91676360c1bb806f0c922424b23889924d62fbca6b8bd30f6e00840cf85d90106497c7608bb92e56024439f91f503923c5c30283b31092124c8d1945f18d9067e1648b3b1b060ddc037864924d60084b238bd3008e24245f7890f17061dac5cb84a10bde17cc343805b177203c4122819f2aa901be16480470ed637f45e3964110b22e5c44e888b00de2f4c4a18bef122a0984952494390b22cec6c180470ed62fc46fe8ba9121648ec5b68b5521ba22ac2059193050e36345708bb927423624493c091256d01be023889d111637f41648bc710b22e5c3b596411676360c5c18bf1175202b42508df50bde17cc5dc86932b560914485828716aa2db4455840b2326363457084c51b121eb43d8913322d221840378ff512be05344b5489d85922f1c42c8b971676360c5c18377008e46649358bd3004212842f785f32b56016c485921107ee0c9242ccb3b06ee37f45d486430bb24664a298bb88593011c164843906fa242c487889d0063190c8cc8bd30f4a2ac46ea8b8300421dac5f88bef163e37f4b208bc729ae2ea43c88aa110b229a45338a6513de29ec67c8cbf006200ccbaf925d23863ecc4a18f2290b346645e98dfd0ed659045e38bf117521e4405690ad0e4e21640bd892693df29a45338a6514f633e465f925d117a350ca3489ee95432f1c5f78a7d8d0240ba493cdfd0ed659045d48e5701dd21665218d8914f233e45348ae11e225d7c8e18f2328d238748ae8aa10066216244ec0470592242c5f7890f178e2e5c952826117a612846f08b8284c3011c485890f2b562e5c6fe876b2c822f1ca6b8bef04c21f448318a4314ce64a2164c2fd1bfa0b245e987d10d2e0dfc9e08bb9172e2f4c3e882fd178e19f42f7849312b63b9484a437f8fa2011c3b58bf1048a5bac1bf8fdb2116192448a90dd050d1a5e3218dd88593011c3b58bf11bfa2ea41648b970c861e942638bef12122f1c1b58aaf00421704048809f0bb640bc45492a91b122b840078d4304363bc22e0c33701de03b4c4180810351131e5b687a5163e0d040ec80470ed62fc417e96eb116a0f2c48a876506d64f043db917b10323fc42ed85dd001e086c13b83352882579a164c2c909422e0c24fc36b155d0b266fe8ba90bd62db417e80470ed62fc405685ef0be601941648bef12122f1cb20867d177209145aa96eb11560bc4459840b232650746c68ae115be2e0c2638d89238a279489989270732055c76b42c98bd60bf4023876b17e222d434389151772192412282c92dd5011e3b58bf11bfa2ea41b5907b277645345cb8bd3170612840238bef29ae127c59d85c1314a2f1a2e0c6d90d224a9451a8ccb147232fc5338ad311ce51a485688bd22aa27ba24fc76b008e535c5f7836b27762f4c8a68b8320f62e5c2508dfd17522fc469a8649178e56acb2092a5019628d46658a39177232fc5338ad31e2209141ab8b54808f0dac9dd8bd31bfa2ea4306804701962ee4a0c8286808f0dac8a693bb1612375458f8dfd0ed65664b20860d17a62e0c83d8b9709422ea45f88791167607642e0889d16aa22ac178889b0fde41a4a66867b177217bc7948a3514761d543ab8d851402313c307860b0cb6197c023849e8b830dac9dd8bd316122c7c59d81d9229a375444b860d170641ec5cb84a11bfa2ea43b58bf116da0d04b758c41177219f4abd8df51e52170451f887b0d2e276c82e489d97a62e0c2508f9b289a48ec40c867b16762e3453e90e491372f9414387532fd22ee23b5c76b11362fbc44e837d26824a8c21195f511e9227671f88190ed6226c5f788cf1bfa22745e9804d17722ea41b5907b2b3241b4306909f01963d44a18842d0f4e23d271fc76b11362fbc8818b091bfa22746ea8bd317062c7c0268bb9175241ec6d1860d172e37d406584a11476485459d4da18b5e31ba44ec7d120d9226e3b598a50ed601345dc8bc70d0222745b6837d28364eec5cb8bd308464b945f28f2515a628e46fa889b1719)) (q (ReplayFast.packedGroup 6 0x2cec1bb8b6d17e2031c018810b177200445c18bdd080a102c6858b551a6a024405189151752133c37186151936090216ccb6d17e200c4063810b17722e5c5f78687002248b45698d8906d60b642028337212602445d486e32ded0b665f78b6d17e2031c5cb803102162ee417e8011230e1702130c7490e9e1c042e74245899e067e3ac8f1e82c72fbc4518d9f29ad031e321801100620dac44c85dd018e2cec04186970bb6003c0f58bfd0fd1031e68c82fd02c61774321836b11321edc83d80310c0e031c5f88245121e334cb2094d704c21f7cb758417066a07f4b3a819f23ee40a479d4245818e2fc40088b8300622f74267860705fa1774321836b11321edc5b682452b3217645f78bb90dc617fc5708adf150e33e47298fe317ca206416c819f2cd917feacc8b6d17e20dac01882412ed509165b68bf117ba181c5c18bc72c8217645dc88a925b26284b3b8d8908162b845aa92c52e01031e83d836b0c8600445c1803117ba013447e8f1318f62ee45f78b6d178e228c063873e82c7190c1b5889920f600445c1803117ba175c5d481630f0635cc5dc85ff17de228c34b8b3b048a3c4c63d80c716da2f1c39fce031f3e4b62122c64306d622640b187830d2e2cec01880110bae2ea46b98bb90efe1f7c3db8bf10dc63cb45aa8245033e59da34bc0832e5517fe018864306d622640b18d7317721e0c3bf8bdd0022175c5d4907b1706242c30688fd16da4b646c48ae10bf65daa0b1c0310022175c5d4864306d622643db907b17062f745e981630ea2242430688fd2c822fc48178bdd115262848f784053049058e00880310c860dac44c87e90bae2ea483d8b8317ba2fbc2ff804d1e2631ec0638bb916da2f1c0b188a325b25f8459d45ff802200c4321836b11321fa4a6b826117e20dac0188bdd17a61d440088b830f76175c2ee85d90bb617fc5d48bb9097a003c5fe84cf0dc600ac7e79413041a2cec2028e6d2fee544c0508b5517ca046481642d9802200c49e087e906d65a0c4818bf117062f742ec85dd1772175c5d484cf0dc6176c0079413041a101473692ab01220b64570426184c214a22e0c20b175114a61be84c78c862262130c01100621fa4a0d8bf106fa2f745c190e304c22f1a1c8d17516a909862eb85dd0bb62ea400798a1080a504a008c03100220982065c6951e410046008837d0c9600c4a278bd3082a0e4459d8da3283a30845e380cb1752028ca17909326d2114c6df441586fa3c4a1c8d44f17a600c45ee8391163e1ef417e864b00220df46698bef1146195c0568bf1082a2ea437184c7178e520c34084171a920cd4122809103fa59d429485db001e071496297af15bd14a65e38ba92266147e64f8a42898f192c008837d121e225a20ac37d0146352461094828723513c5e9801100623e6427c958b120a2f1c5cb817f1de5004632596310021031e02689032bdd005e3408bc68023005c58f801100620daca278245018e2cec1c8836b089200c4037841517711126a18842d120623dc47a87030e023fd220ac8a317a607645b68341079600c45ee87bd17e2607c8bd88191fe2067c5cb92830d0e2b4c6ae89d5238a4d2c17a92010631067e1b580310bb6067a1c8c0c71676004445a944f17a60dac00b8b1f16da00c45ee8bc707222ee40268e0b02150e460ec834107961ef445186811c0635745698acd05e60bd453d89d523b24d2c50083910632209420a86d30d9e2fc47098ba8882b197c32d812308f63072063d44f17a6005c00888b500620dfc5d4806f1772031c0658bc6818f00c400888b5002e0dfc5d4836b0c9601bc5dc84490142024458f8bdd289e2f4c3de8245082a2fc4371824115c22b7c6c497f50c2a2f9426284c71566003c03f80c709160464298927927c9131e56f97f517ca2b845438bdd098e07f419992b327d1131e0068bdd15c22b7c53d97f517ca09dc0cf8e21038d11261b5833926d20704b95808302163b921bfc36b0c96028ca4a842d2bce36d46b04017802e2fc40268bb906d6513c5e9837f167631ec5e380cb1752028c95a939c86ff2c7c5aa944f17a600444528b6d00620b2697f8bdc802f00c400b826180de2ee200bc011116a513c3258b551e5a2cec6b4801717520ddc5b686e30d4219ec3438b970106555430285290e6d005e0088b551e5a2cec1bb88d9116a192c01896971ac2028ca1783371b6a4da410b8f4f2c96189c28f988280232fbc00b8ba900222cec754923b11fa24246af401197de41bc4848bc711fa2fc400b8ba92d262c7c5b6834105fa192c018806f177222a436980a306d6513c12285d7066e0ce4b578d9317a610140fe80110f6e076462f88e680df1764085401797de41bc0188261167601bc0858bb90c0e2e5c5b68bdd11fa24245f88bc72c8222a424c932d0cfa192c27a803117ba02b41b59631289e226458f8bd30f6e07643a88f290946126c00b85c3291e299c5328dcf197e3aca130c64b006243241308bd312122f1c5c2810b01962ee2130c64b1a6901be17e86070c9600c42f5944f17a60dac83d96312b32226447e8b1f0f6e2fc4b2081d92dd6091403788fd17e21edc5ee85db001e067c13b8819118e176463f83a914ee101465f845c848b002404f9368833f003c13b9441102221d4af3912080df07645f884f517ba319c5f2974d2cea199c822820115c2) (ReplayFast.packedGroup 6 0x24045e38bf1082e099a14bc1471eb21aac03e829924dd099e33d88792496305414c80f3186e3d645dc8b970da640e203bcbed10f20bc417a8b5507be105c529924b01e6147c4868901178e2fc42b4867b0b820a5c133846b02f605947bb803d015a424c2c78ba92c821c9c5348a651b1232fc307946900ee239a2e0c67b10f230dc7ac8bb9172e1b4c32f8a511472348c9b5456985e22d5428f890117e224345e38a5301e6105c92583df05ea0bcc5f6887b10f2235440c85c10fde20bc41a8c17303a3df413a8bd3020a04245dc800f245600f43698477163e163c49192f3144e2fec6dc8a510cca15a42a345c1853a206412c887917ca5e845ee974d0e0a2a4c54a8d2315c6386cbee8b0121262ea228fc41707be513428f88ce8b230fbc6b188cf028e63743fc82a7182e162c42295050d8514ce19a82c524b5147e2c5846f08da050c151802e8a0b181c38e86cf1b3e5902124d40f0b16233a063d12921b5027e0638641013e2ae46c2850501222b0c5358cbf1576281c18586070e3a0d8c124809d1676147c5f8964109de182c977821517ba3dfc5f2853316aa0f7c5298f951f2205ec0ce87270cf6409a299ce911156344228fc36301222e5c21c80ad009a3b545dc8d490d9a19f45aa903120fe1c9a124c363013e2ae46c28505012232fc12445058e3a181c8998c990dad092638e8607049113be20284171a8610564558b5484930cdc2118bf12c8209221c8d67d01b9027e18580c700222fb444088850f6e0cfc04f809d07de2c7cb3e83230f8e2f4c0f980dc813f2cec063801117da40cc58f801b0c0e1c74320830b072259045f88885067e2e5c44087b7082a0244050809f2266290c665850517ba2fec277907306060bc45f285f116aa20bc33d96648a0b085475f86ad007913be3db8bdd17f641145f29915105e0794b868786882b2fc43db80111a9248d45aa82f12bc22f745fd904517ca6454417930f2f4e55ac408439188465dda185c0c70c8200445f6871d087202b45f7830b009a2ee464f86cf14862aec307888501220cfc6a98d4907222cea185c71d018e1904ad5816317de181c5cb84f500222fb421c80ad17e2590448882691102221419f8415146a2b3453285f1117a1c9c02d830b076605ec59d8e41065611bc04e82c7858e56e220accbf1b0a345479188e728d2182c899815d0f2e14ca134cab904d232fca3440c7818e0b621bec083281e0dbcabe94f91eb10b661b18b8300222fb458f87cb0e3a181c44082d915722fc46c2804d084641dc36b42d98db20d8c5c1801117da2c7c3e58881157232fc12480911f0909266a48b552dd622aca2340c780222fb4063824917e24bcc5aa88ab276610146a18ae11a4622043db84a90add04ae09581330e4d0926abc80c682af20e425c86bd0b19031e5c1801117da2f743df871d0c0e220455c8d8525b22ee402696411c1d01de0ae8ed8802302b40188bdd00222e0c0638b9702162ee403b86370c922ea45e384cf25ae19f43678a431b123a1c6658a6917a617bc124837d193e1c8c485850102ae1f7ca3090a32ced055e5c1810b17721b3c5cb8bdd0cfa3a1c5e9815709de058a0abcb1f17ba141421c8b971706042c5dc867d099e4b5c5218ccb0bde127424a8d8914d2291c5448a070d9e3a1432f865b0eba048c021891b1246263451382d9082a151c0ac815701f61fbc6488b55193a2124a0842d9806616fc0c587248493031c5cb8011170601dc3248bc70c6e2ea4018810b177219f45ee84cf25ae290c66585ef093a12543678e8717a636245708a69140e3a140568b6d04922fc416c992b0a0a2c7c5cb8bc717522ee433e84cf25ae290c66585ef093a12543678e8717a636245348a4715123a1464f8723321216fc20a84ef98ce4c1c8d04415940e197c32d875d0086248c85b8a2712a61e8c427854685b323f464f42498d9e19f4454865f0cb64ca47bf97cf008628a203bc031018e042c5dc8b9700222e0c03b82d917e218341b5867d0da6334c20a937b17a609243788fd51751105603b836b19a60b645f88031018e042c5dc860d0da62e5c33e8011170656645ee802102fe2ea426793d11d0a362402d8a6923fa03c216cc07711fa368a03bc0770062031c0858bb900222e0c5ee82d9148610545d484cf27a24b5c5f89625178d105603b911885b3332c01880c702162ee45cb8bef0d0e02b4120c75f0be101de03b82411206368a120c0c700222e0c1208ba900622f740858bb9015a2f1c28f92d8848301dc1b58a5700ee10545b687b70062031c0858bb9172e2fbc343816300222e0c5ee817f26f62f4c5c68751094228e47948ad303924a0c70183b31c962cea0bfc0a306d60084ae18ea52d5d01de5f78031018e042c5dc8b9700222e0c5ee80ad00ee0df41208ba9014635245aa8c21178e41040bf87df0042116a0bfcbf102162ee43698b9717061edc5f7868702c62f745e987e9171a16443a8982309424df4110817f14720bdc79488271e220772120cbf10d0e133c3718fa51d0a1d7c52140778f6e00c45ee80111706031c0858bb917e209042e08ba905b22cec5f780a3285e01dc36685e10c4e300c26293d709de16d40e29513102e2f9203bc03117ba00445c180c7172e042c5dc8bf10b822ea4a17837708ba2b7c67c9283076601dc76f45c18dc6612c955424185b2))) (q (q (ReplayFast.packedGroup 6 0x3eaa44ed48b0e4a216603d8097105e1e52405c037086a23d447d888d1fd51e5675d8b6c8ed7205c2ae80390b5e06acad183fb023a1dac33d814b00b61e543408b3324c22d323cacb3124c22d2a3b5cbef167635445aa475fa89e1f7431f84b7003a47b239fcde92eca22fa392c9030e0b1794316d46d086a4d6a2f3c1eb038d179648184ef91ee23d4433960485171774b80407b80f63be4419883106be471c9ae98f929de4da402b954d001e4144248828b08662474bad428b84f200f4432881680f747dc418828b26c241441af8e4b238e01ea163c687172d0a2e4178097106647dc418881906be471c9ae828b18ee5d0c03dc32500f65532145cbef1df20d7c44a891511321924b9e98f92a9a4da403d8091064a0ecc5d98ad31b122ee45f892b71751099ea6c8b9683272ed45c9410788ea0b1c2374097820e025c2778097018e1f440c983712101064e06380970fa2013441781072149025e0638267009a47dc41885df012e179c2f2800f03d6086cb4e96ad26ba071c1ae880b1012597caa98d7f0679025e4178bef012e041c063804d105e099c2e08833106220645f6828b157633e445c81930bb218b4bc04193a3ee099c08380c70bbe2fb440c804d105e17044188833012e0a2c55d8cf911760ecc45c8ab9197e24441ac8193027e5a2c202846e8c5b4eac75b8b5e851718b44424193820e01345e6882f0bb24a3a063c5d9105e041c13381930e0a031c5f98b5717922cf45cc8b030d225fba063c04d105e099c06396ff103220bc0268267020e1c142e0828b2f022d1c5938aed206e22e2145c04d020e417c063c82f020e013406387050ebe0a2c2ef864e851720bc02680c71066099c3e8872505161cfc01e475fa4d6376c652473f842a647cabb47258ab22184a4286ac8e0b064c0088bec8c2b552c053419396760134083882f10fe244406382670b8220cc8fb88310c2a2fdc5e58b5917365bfc178936f17fe351caa585b5007a1c14bb18b050952064c1b08c9719551c165ff84c5042a0d9c6398bad1b1a1014af94615809a041c41780c704ce170440c983d15a6348c30a978116b62d1c5a68e19285622048198b43067e1edc3828b0a8c2b013408380c70c2a417a382c4a91ed518564188833105e4dbc40c8267009a1704083983d15a6348cad58e1b1c322c045b684a9042a1ab4aa595f30079031e026882f020e099c2e091f7103218542ec8bef17e22f1c5ee8b5516765cfc5cb95ab2e0a50841788e1923b62b4c5668ad719562db4c618a391b1232fc5358b01033a031c00d91451e8249148808e970de33b648998ba88c2b041c5f684ef8bb20812083c5d90bbe041c02684ef012e20bc13385c1106647dc41888190c2a2fbc5f68bdd16aa2ea43169705167650841a2834b05e22b4c5b68b011b12348c4e681a111021e54c6186110c8e02447e6462d867e18b4a818b1e8c5b0d3c1a98b6d2e862c0230ac5df020e0134277882f04ce17048fb811f10322fbc5f88b9717da2f745aa8e0711763c841e186991c3a221455c8cbf1e822ea468a90431ebe253a306d8f90bff58e419245c1a5223fb45ac459183ca5e7a277c4ef100e156461d800d0bbe086caa944ef9876002402688332e76099c2ef84ef0b22205c987911f0b8200e437a86792a1a4154b8245c1801a554a2c8c8612f0600f2277c2731fa10e468548884820f179c083421987f6052a083cc390432099c8fb81070bb2042c3e8867707222184aca86ac843320ccb9d91f70bb2177c08587d1072a19e42ac880722c63bbc81182190c8a070401e878b032a53b21cac6f90dea19c41c8c03d2ab63f4210cc00d04320e52133c04d17e2099c8fb810d09de20bc366839117dd13be61d8477ad4a577463743919032202c1d883af080a0ecc6ca430b905e2fba133d1f7021a30ecb52902d02925c7433c42379dd62212063c6470c6a2f1c1858ba8818b068c3238746814f00f44308d8e80fb18b46da407780ee2cec1f780c7246e01dc59d80c707de0c8c0e48dcd00b62fb443d8bc700fa2e5c0538abb199617c433e8bb911aa20640628e6317a607ac3fc807b187103165f6823717a62fec3e380c5163d08de3db8bed03d607c43fc8b1f00fe01ec3e087cb003a003c5ee82371705029e5f6807716760fbc1918881110a1edc05381f303e22c7c1a987cb16020e445c140a797da2f4c2b78bfb0f8e2c7c04e80a680fb01dc59d83ef064637345f6968900fa2c04133888506a62c7c0f1970084cf2f1c03b8b3b018e3734042940f17e22ae465f82670f6e17645dc8ce9080a17043fc8cf484cf2fb403b8b3b07de373404280c70646072443d88d510321fe4a8e40c780ee2cec1f783230392373445a8bed10f621e433d826716aa0be417b84ef178e031c35e8f590d565a24bc5807d2d6e0a0414f81f317722c0458f800f1a062f4c1a9847712021f1c442892317e2398c9c88a9b0da615d49c4882a89df37341f78323121a1642063cb9700ee2cec6e681470cf6016c1f78bed178e17c486c8a35199632fc5008a67157622040638bf1009a240412486c2818f01dc59d8dcd07de0c8c1338b55028e19ec5f6843910f2491488084ef0b8207cc0f88c37005e2c7c5dc856306a61f2c369914328d2031a2e0cbed17a62fec3e38f6b163d13be20284ef19d245b22b4c5df1771099e02d8591121a) (ReplayFast.packedGroup 6 0x32aa0bfc63702fd3446c6c8d5899c31a04669c6cf1d9e4b62563d0d1158e4d32655c4cf1436290c30886e1012a4a4a38ac7151e9e3faa64fc64b243932765a292d91691325eb628c129923068c1b1847296b72d6cac24c7f96b217040268de898f721dc63ac51b27ed31b6355969f270d168e2d182b5129d317e31987d71ad100ce451865f0cb6469c07f80330a8d315e211836108d930e60f78f56986f4024604c1eb051530161bc962297fb1a6c03490d897c7086c0524bcd910a2aec67c8699046e15d47904bb5a78e338470e97211a7623925cfc857173d2ecec019405184d2ebe2078f5e973f10344724b9b8dbe054c3934b8d8dbe4e625c2c7d509524eca120cccb04812d8e0e2881096b70134b684b4b85ea019418a462d91fe13be31684ee9683581447b4b3783e612d4ba144f789ee17ba593c8fd11e92c2610d828a95db1d448f74357913e0d5a574c34d18ad266687b8998918722d44614ae38e3a3f2a0bfcdfd02fd0156026805495a301a45744aaf914e4e22550d58b17c508661458218953723646e94a5782e26332514c00d2c3527be4558f4093370d0c960472f914a416208dc85f101d0466397828682135334143400f8212003a087c10f001d01d603a800e80f301e4007405980b2003a029c053001d0146028800e80af015c007403f807e003a005c00b02310026004811a925b002408c411d80120472055c009015524765918c93170d178e1a6943c8b074eb4941408d8bae178c60185e10b060ce419b9905041a626421194ad2032023498f86350042266c52b8ea48c6b138431a8626811b300c2c18339066e52b448e84350bc610b42118405041a175c496808d13de06a4b5480e701d618d401049ef8bc61784c4c8c030bae01f44cd4943a3ee510248ec583066e178c21683391806641480c94ad084610142f098990bae2474191892d133601f427086270c6a5aa248ec5830672300cc829019066e52b42168423080a178c2f09899038a083410d85d7028a0c9c1fd88b5101624744968b99167a2d5c4a1899baa9e31d24a1cb6f00fa13845e486271a6618d4581492d9fbe082a48ecb3b16aa4094026958505e22f7458f8be50f821d64604480b861651022c1cc030bc601340548583085a50c40e295171f1d160e2c1861b1806175c051943f123a202c7c98aed164e2d1c03590d90bae2d1c0268b4b01461884054861b0d0e19f45ac8b4d14c224b4a56958c901702a42f1804d023a028c3108c030bae17844a188fb28265dc4ad688651676013458082f10696202c3b58abb1772262e5568be490172e4c4058cab1daa60da4a1c5d708462c045cb8943167524b647f892d2481250e5b682f12dd1160e30d8c030bae028ca1f891d0c4202a404885e10bc62c0c5cc8b3d0b062d5c035804d1776250c5b78ed508462fcca0991b9068e2c822c1c04d085a2b442c14943868601ac0268bbb076a0bc4926831317e6276466a897b209217c405e8bc90cf605ec47f8748923b2a9410548339afe10dc16a870e90172cdc5ef8b9315fa2da4abf973316a11dae85788828d0b19f44c5449d8d0a1274776471b807600dc38999008d6f241ca36925a8837020435b8da8812f006c602407b812e20bc40c807b0116173c405876b10662fbc00894df0fbe569c4878b97113a2474343871b11722d045698a39083524765988b630796304c1a1912b15a51c6e38d951a90b32cbc5cf8baf12862bd2419c819105e025c03d808b0b9e202c3b589032b4d1dae392837b28c22274a6f8ec317de22e45cb901d15a61dac51c91af280d202e045807b26f618cc105475f8686227238dc06b1675173e04585cf0c564dea2e7c0110116173c2eec63b26f5173e0458e5b0fbe025c417881910b257045f78bf117ba2ee45c18ba9178e4f447cf8f8a8b4b2f7423bcb8327a22ea2045c91d0116175c3af408b905e2fbc41891f7012e022c48e899b08ee20cc405807b1032175c99185a50dc62cc47968b4a8b4b5d94bd28adf19f22eca23bc63b0d6e176c2eb85dd001e27bc23b87470b9e16942d58c6e88ef09dc23b813b020a0ea438d95dd1b4111deb5284770b5e579a4f7c141026e40b24cdc833105e022c48e809700f6245483d896b8bae1e52419c83123ee202c03d883312d65baa48ec82f123a2fba4b5c365082e5f94aa38137271a11aa48ec07b123a2cea4a1c06b2a3524765cb889d1032025c405806b2a362ee244ec0111601224602d92809017022c5f8476b95ae29ac7e4472580221e5210cd26309164252045c82f012e1c943b586c100f647dc045880b289e1f7431995c11dca4254256800f264a016402b9369111e51b410f833d2bf210b40d58218901701ec105808b0ed61c9439fc0110c9d022e0088725011620bca45809700f61e52045d48b0ed61c9403d809723ee20bc1058c03289e1f74045842d2ba9022e2f1808b003a1b0440c83fb261200e4c6c853909263b0c5f7873f15a628e4b8f476b8bae1c9403d8097105e227432185dd0bb617dc007891d0ed6222c448880b11e623d499380ab310e16bc21695948ed7003c392807b012e47dc418882f103257043c5874d0392070c3b58bee923b219c43294ad123a249eae08794923b222c4488feb11ed2276392882f291601ec04b889d0efe22641b58794913b522c3af80210e4a47dc44e808106d6)) (q (ReplayFast.packedGroup 6 0x2f1c44081a30c7a24dc55c4cd780222fb41b18b8319ae2b8468d8bdd042a4ecca04840525562fc268dd8c31d01335e6c4860f0c16024421e909699a345c401e987b04225d825a0c7db1be50ba63e08aad1cc90a8621183630346324423782a105d2491c79e49b387de041c19146e589ea07421a0c907267e2d02111c34105ba103442986e4839b07340ea8341070622d40b182230d161a348b08e1d0a8626cc1318cab15be2b9c5488935100a34ec207938e995736344a78d3b2075088e0ec8bd303aa07241a0843907061fbc45a816305fa380c5698acd15ae2b644bc8a871a4632fc50089351b1a32ac08f818323ae57ac09a8223044e08a420280f32db202ec441809117da0cf47b487d1043a1e247ee8fb5075932aea9e86630cb603fc373903498430bf402f8bf118b62fbc6108bb91882324e10796ea98b7004439b4c2197ca2f4c633889d0c7630845b6834300be2fc471c8ad3159a275465f91651b1a280465f87532ee62fc42eb91c517521b8c955931728d2214460790790a86247a5dbcbb7009a25ae44e8b5505e22db45db805f178e49945cb82fd116a00444b54bb796aa2fc41b48f2c95d71b3c36c948c800301c40008de4947b1f6c6a349878f6a0cf443496029287349c95c8c9292071b3c4c392a88e0b1a04be045bd8da219fc2de872288af00b441c9450885f23cc47a842f2031112633e8d3687fb2ee4878889c8593099c91641a5928621d20c9c1391b51017e008805f2916240c38281930dfa0b2402f96250fba240c44b835f0349064e481805f059232945ee8ba90592017cb1287dd1706064c2248b5483270ff45f28c670592017cb1287df0fba240c652804d0e3a064c1648bef2d225f3422b4193832634d459d419385e24a140c9445780be58943db8903133a21248a743fd9206017c1648ca531ea2f72164c2c9147a017c48183fd10d621a472b9605007a00e457543fd9206017c44b962505920da43f442c985920ff459d42c99c822edc51e84572c0a219c4358c6717a611241648b54976f017ca454457947a017c4818bb72f3a225c7d788f708ae172ca324bb780be240c5db8cab18b610c42e58011241d32ae481805f1c823ebc5e9870516aa319c69a8b2a976f240c47b4b3985aa5d1a595cb3b05932db41648b1e94c723d4479842f2c0928f648189ad91e63cf4b02499dabf65f2c79e803c8893240c21684492eaa23d468d836b0e063afa06dcc330c0a036c4ce43fd9206017c69a40b595664c7c02995bf26cd017e02f80b5120610cc21a960507f91d6e3a884a102bf335ca85405f8c5e2ea474b8b55016a18ec32286491206108c382843318ce58140af88f31092017cad38369112a48243db914114c619ec3ad8b3b1e660bc48a78bdc8eb72bc45ae8b2b05e20ed41a18a3c80bf02d421996051206057c4798849086a00f42c7870518ce108c74b8b550c761914324804d2c76533c5318bdd00be2bc45ae8b8116561d64178990280bf1d34655887b0eb21d6c5db8aff163a2ce45b58013076a045402f98a715a228f485b857322c226b2655d7cd229d298e5c98b752d4e2cb4178914e82bf02d42198435007a240c38284231d2e18ec32286490e3a057c5aa804d172e2fbc633819317ba2e0c5dc8b011d6e2f920c9d4cf17ba2ee45808b8317ca32ac58f415f8b1e319c5aa804d2b4e0da40c98a4302be595a0c9d68116aa5fcc17888950f6e2e5c5c18bd319a22cea0afc04d14862a145b68bef0776057c5bf8b9303263ad20afc8d917063ccc267861102be2f4c3dd8b971c0a3aa45314ec18206468274bc42d01691796b6b8b1e816b18bc32489030bca3a5c05a88f511ee562475fd6050e020b3cc1795069d77066c237847307d60ba274bcb5512063a5c5fc8bdc9d2f19145c1804d177218ec5cb85e517ca3a5c48187910eb23aec5e987bb1d7e2fbcb40868731c93afe59388f710924e0a75dc5e517ca1d6474b864517061924580804d177218ec5cb8c6712063aec5568eb705e22fbcb918b3a9d772e0c3c88a43150a383c36688f92b4e2124a678d7a9d6f1a1c6658cf9155a0bdc94483c31046230275acbcf1fe2128478e88c09d533fc43438dfe9d2f18bc5d44e5792062fe6aa88b40816b240c05a8bf92c09390632287e32c4938fe3ec8d469c574b9c145936504ee3694af3803d2c6a3da2710c417066932ae0098a851955090634382409c27103c7d64e058f420afc3ce4df5881e5f526f6c35d23e5377694a88bc80f301e4076412b8d9e1a0455d8ab9158633e46c28a6b117a0a4c503860f02561c9c524865f02a2012470e838b2c15376e3468fb09bb3539c7154dd3910a330498b4dcf9802300a6dfc6ed279536e68b894949b6b581447c4d7787b23ff41ac84171a920cd46d483ad059607146cc8d769b5336a40b6892c9b5311a40b6800a9b47241c7024d6b9ad6215493b4da1a7520cd20c7c153031d364e4408cfb07a53636374840f11cd360e1e592829ae717c42f791452401358e48492ec8d9301ac3644d618fae3ad47d74d5f86d231ca6aecded200517fea2787d11bba0d7ca81960731f2007401583f70ba217fa39bc90914bd190e31d8cf688cb0d7c55887a50c8641ec041869723ea008407682a50e6e3b04050802f08ca06a448496c29a870d7c10d8335191a34ce0b980aa83eb07040fa4cabac5a) (q (ReplayFast.packedGroup 6 0x35a446c8235167610e445a805d0c76429211ac439116a004446c805d05fa08d4315863b0f2a24546208bb7112908d602e889906d210e402e974d11322edc6208bb90706236445a8893122a22741a183cb05fa2f9442888531092319c61090231dde131410d90950bae121c5d4803f0dc63e945218d8919f2281c884953b1fc504d65d78c9b276902ee6a48d051aa9017644e850b00ba21bc5b680bb0c565c6a05dc1352e9a1f5c5c1805d0fa20a1c5dc850b10de2db43ec8b1f21c6004c5e98be50ea62144429890b20ae1edc5d4836501762cec0ec8347089e2d5474897731352290c53b823525a2270a437c50b00ba316c09a8be5113a2f1c0c4974d0fae2e0c02e828717721b4c3ec8b1f069a004c42888530a1617ac633889b1752234c04a894f12be25e44d78931135625ec53589fb10de1e6c8588a7500e60f1c70e4979826a2f944298851113a01741438bb92e9a1f6458f87d71706004c1a6818911a6025401a89a50126024436987d117a61e443db8c671fce21bc50e81cf238a08c46988b3a90df29a4570886e91a743f495b489b8bae142a06dc63b1212225c35a90051bd6036c52f486f8da60b7c655879b2165142e5f28135172e226c02e886f167602245aa82f710f65d343e88bd30fae2e0c25087d90f220a1c3db8853113a2ee458f801306be356c1d991e907de158c5b6834d15a223044d489f7143602dc2858a2f1466009c4d08209259d230653c8ccb198a1dea44dcbe5026a2e5cba687d117a61f5c3ec805d050e1edc6338753113a2ee458f8b831492472c00984a11436207c40e889b316a142c344912e90df04d4ba687d90fa21f5c5cb80110a4117d647e805f050e402c1ba96d724a2503c384921b044d14269338bc6844f3d649ab82a31a0504d65f880111092017447e8f3d1e4e406436687b7026a569c79887d91e66089c0fe824397062b645ee42278c4239b209ac05d10922c9c2168b551e4e23f479e90190846101402f8287026a089c1219197167622745c18bdd17722f1c5b68ba9071b4b645258935214d090e79388fd2f963cf401e85b32032017c69a864f186e1fa472f828a844f1f745e9413580ba2124593842d16aa3c9c47e8f3d2032108cbe58c670eca04d43eb8b2b06be34d431f8243285a07dc9ef80ab191904d63b28f2711fa5f2c79e803d0b662c9c216901908461fa472f828b11fa017c143864f1a6a50e205dcd1313661084a51405d80ba326402e910b00ba02ec6208b5481772f9444e80bb1706089c3ec8b1f002601743e88bd317de5a043db8c670bb21d4c5cb84a11c223fcc4698a7f189e0bdc66a8a2115aa4f0c71d8f9d308621ba02ecbe517de089c3ec8b1f044e1f44b6f80bb1706017409a82270fa25a04633889d0fa21f643db8013109250445aa805f0f222f4c5dc8bc70bea2e5c1c6897904be0b042848b3b2ebe4c6c4f18a768a1302b448295c506e218ac2118d531a8623e40ba94bf2e890e3634085bf0da215042d08509143633e45038a91071a23024bcc05f178e1a04424941116aa236442e8aa7006a25e453b8acd271638f446081d7078a252a4bcc84928222d5407d805f178e1b543408a010cbd04d602e82270fa25a043ec80bb0f6e319c5e9875317e2214c428889d17062c7c5dc813512f2313c51d8c970d0e438c5cb4c979706438c6268b9692f35d7c7f98b3b0942488c31d8b96826b2f4cb408bc70d023e2c3698de51cae2b5c53d81d714d638f45c6879b184d03d631d922280bb2fbc5b682270fa239d402f8bd30f6e02ec3ec8be50ea65a04633889d17062c7c5dc8bf1069a004c64b885310a225e45698acd15ae29ec65f938b1fe638f46c68cab039e075c24b89531c3a248c1e7868d030603d402e813492f3017c5f8889d1e426044a5c868d0d1624a46128e1d12ca303c655817d15c225e40394e7597ca089c3e896810fb202ec44e8bef17062c7c5e98bb916da2f1c0c487530bea3e2c3408b9715ae29ac39385051a31089e5f7974d017622745f28bf117062f74026805f17722f1c340822717a639d45b6950903122e5c740ccd31a3139d64248e8095b347bc5d44227ae9a2fc44248e81017621245f7974d17e2089c0268ad912d725ac1af8b3a95b35d345f8805f178e01345dc8681113a2e0c5ee8b6d0312334c0468ba8844f004421695a311ea2234310833681771f5cba68bf100be2f1c5f7804d17721a043f18b1f0fba2f9444e8bd32d021edc4248c671d022db445c8c9703120d345698ad9167629ec4bc893506be4e2c0e483270646016c1d98a75088e089c2028e7501753a06211924e9caf5a045f28bf117de4e2c605cc0b1e4137ce051909326d209dcaf386352bba16bc40b494d92122532274c8492e9a13a48114dcb96aa319c45e8c3f07665b04b9b4d5f809a042c6af8d378bbe346e5dc8637160218ac31986371a3634dc5c18df3116a537c5f88b1f172e1b4c0098de5147226ac94083fd00b60d7ca1d8327076607249418acd15ae32fc53588e70e4e1c8c20280b90a02372c8df4de594d22b4c57088bd11720a4c6f24e4180b6335a6f9cb97116a537c2f78a35199628e465f8a6715a62c0445e88b905262fc46f2cb8d0da64d1a69bc62f178d346e45a862b0c5e56aa66bc3b3287524de1e891ab23a50b6668c902f170600445f6836319ae2c7c01082d90f96) (ReplayFast.packedGroup 6 0x2eb45828d871c5117463c485d10f0d28862af87dd138526e63ee89b8943b173425a8538938763c4ab88d688ba329cc25a84ad0e71157e5f885d10abe2e5c3ee89c313f227ee63380b1178e27ec4feca3907f927ee57090bb11c527e6c8a882f14e61e1cafe881493ef1f7467649c38fba4b7a2afc5d10abd26be78c96ea8ba31f74123960707ee392c3ee82472c0e00ac864801d03d626bcb9185d11ad20d7ca7793690c6652fa4d7c7dd048e07acb0383f7135758e4a1d49a1b22a20bcbd38787262a12d4256803b261e1ce24bcd40d2269255e1b8842112f252fc4ab497986e20ce49b4940d038218fc72584531a55255e0559744924f07247944921a506390494048d380b650ea44dc189069a0302398c5db051609dc39c94410e6102d61af8d43016905be0b7892c90df0a2c13b8c3120591ece487905e8e73204440a85b10ab91cc67e786128e5f4b743ee87d716aa017c8328b2b17a5190e5b68b9717722ea41e586870dc6119a309d5e70751178e1ba8fda8b8702540498c108b070d94a79911109be45c4b288335066e2f8c01e44c3807600dc38984c28a075224ae9450194725c4227ec06b2641072e48a8ca480bb02c402e884918ce22745f8804d00be2ee45e381cb17de1a0427e8b3b0a0257045b681891c062b4c56b8a3914d64abc5cb8cf312d638bcad145019092072c026805f0022249a27ec0b117e201345dc805f178e319c424805d17ca072c5f78681113a0e345b6818909fa2ea4367872714ce33e4503865b0cbe1fc4079872f117e502c5aa44fd80ba35a41af889d01622fc402f8bc7071a2db40c4884903962fbc0268bb90d0233cc3198b97170613f461f8ad315ae28e453585ef0be2499c39685010a06016c19393110392178c58f44fdab4610b430e8d0a889f3a845b6438d86e25e5a0e5c8fd31e223f44498b27080a3c9c44a97cb00be2f1c0268bb9113a004459d81cb17521c4c2d98423085a0cb41b48b6d16aa1ecc5ee842f0c7e0e345c1442f972e19f4c6041cb96762c9c79388fd00be2f1c0268011085e40648638425172e333c5b640b1846a2fbc1438bb9113a01746338caf16da113c79a8bc703121b4c05881cb080a559a0e5c0b1046a2fbc44e828717720174ba68caf16da113c79a8bc703962cec12d8b550da606244248c670bae1c9c5348a671b12281c5d486d71f4a024432f84c51ed203cc116822a8163227411a8bef050e2ee402e974d195e2db42278f35178e072c59d83430da606245f2885110a61e4463386830cfe160c6558d8d11ce28bc70e8035080a0f1c4d290e9163e0b7c0ea8a7513f227f44d589d51b1229ac18c85d717523e9495b872b0162170c27e8fe68b075d342c1851315ca29ac5708d8914f6017411a8bef089e3cd45e38287177219fc34181cb16761b4c44e8caf16da062439585bb1a32004400e823517de0a1c5dc8be510a2214c44e974d00ba21247d293b5098a253c81185371c3a2f4c6ea886c8b072b945358ae11b12072c59d823517de0a1c5dc974d00ba113c79a8bc70da622746578b6d03122f94429884918ce18ac31f872b17521b5c5c18fa5276a024c26284fd09fe408c50e91c517a5096ec5b9378839708d45f7828717725d3402e844f1e6a2f1c3698caf16da2f944288853113a319c0448d6916aa18ac31f840b26f24e045d48b8315c22b9c341867f2922362409a8091012645bc4a78c0f2b9a323448f8e1d163e07f43b0825b05ee072c4ab444f80ba08d45f78caf16da0a1c5dc889d172e113c04498f116aa24245e3867d0da64e02227cb3b046a2fbc1438bb9172e227402e844f27d649cc5e3444f967608d45f7828717722e5c44e974d00ba2ea4371844f1cee2f1a227c0111ac6242444a83692dd6389c5464235846a2e5c44e844f167601ac45a974d1092160cb75973f1d3e5a0410789208b07160c1b28235172e227446c844f167601acba68f1925e635245dc80910c26346c9408ba9146a361495b461380ba22622c1c235172e22742278b3b00d62db41de83cb16aa3c642c18bb889d31a1c86992b6889f5d3446c805d1ad2113c4ad8d36889f0174ba688490f5a0044ba68d43046a2ea422788b52d0213a45f28bd30ea601746b4835f31e22e5c26293fb178e243c3228b83003e13b4250803b2ed22acc6ea805b1c2113a65f28bd30ea601741af8b972e9a212400687ad09be38fc5c18dd51566016c990444f80ba0d7c11a88b500225d3446c884920464d7c0f984c5089e5cf45d484e9090e40043c38a8b26ce50ec1d983ff1f3a3c645698bb91b123e92274c23511b2017445a835f089e5cf45d48d6931e2245432287390e625d344249023098a63e46178b9709da184c685977f19ae13a2309c235172e236402e8c67080a35fc78c8bb90d0e4ebc95544e9812211a4308867914862ee467c9282889f5d34424805d293e0d7cc7c8d6931e208d400898f7089e014cb60845319ce5b740528d8f0c9d113eba688492046004427484df0c9d08d6ba6844f046a0044285cd43051508d644e805d046a2db43218bc717ca2cec2858a6915a6251453e8b8c8a170174ba688d9046a2db4321844f1752590459d8365156229ec6c4850b098a184c7d2809117723524649450b97ca5d3402e88490f66408c10a8bd31baa5d7c58f444f80ba08d45b6836519e508d611a8b3b00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x19f45d046db9afe10dc16a86da98430854ae9835b2751302e6f488b117792f8e3db878717f52efe13b826f021e04142a8802e976f00e43094b3f805a447a598c69920952cae0008cdc962b003c0174ad98d0e17ba350c3350d420cf250ec1a306c2191c3f094c300363f0cc2f80a1143a00bc0a2814718e200f42e5901501892b5655d991c95a34e6c54fc1e318052a161ad87e12a0529fe0f889fa94fb241c21190471b6929d6a138a4b83c60a2a4fdc3ef2d35270e36986669373220433e8e0c935723f40ca495192a236a21ebd91507ae091c41787872f4e26842bd97031eb260621ebc3d71b6d1fde054914a8edb2ee43b0cfa5175119d600083491cc90f068d282011a96168426b439d873a1a34345894a873b22f445c83cf104a252a18bc90911290c3e3ef950280030e745f88cf9284222941e088bd0aee0004178847d061e0c5c1e9876c862f43845dc430f8ec20002075c0e701d6191c01040019a520bc41e083171e5627ec4f28cf9114a2fb4a1088bd069615dc098830f1fe22f4c4dc87ef1252252c70e8965137600040328a4a861f0f046948f2b05e222941ce838305fa5c1419f89e50fee0f0467c839d077e0e0c17e97052842206433a830e8fef0a2c0f289ab2cc51d8667c88a5078222f434694210aee0bc43b6439d99f20f04026839d077f2ee49418b96873b34a467c89c30ec21fdcb3888a5078222f41df94210aee321c1488027153e1c742f58a5516da0e7453a88288edb1db452447f793f62fb2212c90710be10923b0c9c3120e496c3b08be51386241ca364761809a2ee41ceccf9114a0f04a1088bd0aee22941e082f1149222943b088230739109647a88f3084a58121cec9e528ba1fdc1ce49c3809a270a1cec0f7073929d669488a507820bc41a293311491292e9108a489373470c5e9476d8522576c3b641279496049c67c83c113722efc9418b9c9373292c67c88b500be26e2525c04d024e2fc2510c8f520c2219430449c399f2270a4fdc12719f22fc4026805f13872f1c8ab8bb8935709640e28ef1072d049e4d589c321c6049a4e1cbc713560f041c18cf9196e40ba4dec95b2dd526ae4d58cf9116a56ac76449ab972e049c4d5810b1a520d9448782f1078222543ec889d23362c7a093c12716d926ae4d58bb893733b0c76449ab972e33e41e0928292f33ba43c3412785e234a41e081270ebf2e5c700889c824f33e47f1922d0aee27942058ca9024e0bc458a83c1114a34a43af894712c6252c4cf804311b20bf41c185eb00e20d0c643897904425c124bcc76d14911d7e3af83128edb1db44de464b8c96380a4abc68d19f920ce4868aca8f6750bc94b90928de7220455d8ccb228a3bb4c8b91fe8d430d9c6824685877633f2335c7872ef6210a325c67b0c09190e36a86848ba31d5c29ec2f7138112264178ca323ce445c46684890fc2378a274c6f311990dfe05195d68497594429e83368307003439c40b1859202c43eb89c281630b240ca8183172e2fc45b6810b039a00445dc8bef0d0e1a845aa824b109202c41bf92c307c60d7ca1689f318610dfe5cb810b17722fbc0e68bf117520d7c2748ee53179092e5f78bf10d422d545ee8b1f17a61ef400888e308ce2b841d98a8728764b0c9f481fd239d060e0ca8b9717e20b245b6810b039a2c7c5e9889d17722fbc5ee87bd303e1d441a686e30dd21b9c3438ba906fe17044a78e1d0306238412545c1b01a215c206937e86ff209460597fa8307060c1e78ddc84972db41258b5502160d7c601837f281a46fc202952107664b0a2c1d40d106646fa164cc0706e206545f882c90f6e1f5c0858583039a2e5c5e38ec31bce2fbc58f8bd3113a2ee45ee98210ea2608c7658a67150a2b7c5c6879b301a50a4613458387de242ca35956313610b260ca83711d46226432582c912ae14568df89791a150b260ca82c887f745c491342c986e222643258ea301690736a6f8f190b8106565f887dd0abe031c0ca8c67002207341b88fdf31f20fec16485151d8640743338ae115be362467c94ef1aee4da4a5f80912efe183c6e58bac8a2b191465042c9818e07342af819505910fee0e680c70abe065408582c98fba0dc49af81f30592275c2c18585108507365f889af018e0734487819517e227ec5cb41e987fa2f1a0e6d593018d065606381e9039a042c78c819516a9073606381cd03d31f741b898f907f6022c3c4878703e607a21fdc7dd06e24d7c0f998f723320b244eb85830a2a6364430902285931f741b898f903d312d42568c77135600ba0e6c0c70fba07346f08cad06ca1f2448794831a92174468288312fc9065682f87b325d9031e3ee8a21018e06543e4808b021617420e6c7dd011617420cac55f018e2884008801d17e2319c4dc810b16762fbc3a68b1f16025bac5cb8bb916da2f945ee822300d61a1c1e582c90eb2337c56982f513aa07344cd40c79442157c5f880c701625c1478c8bef0c862cea063ca210022157c3ee8a4b02163c6406383fb061e275c9928c3b14e607a4bd384b51cba204401786770cd6143c431814b1ac206540534a4b94422fc4b75855f29be004451087dd1dca174484a881900f647dc24984ad001e015c93c80a708560ec41d58809076605048118179098a1b343a68b9714962cfc5978b310d0e312a525ca4b11762b4c8958b009497) (ReplayFast.packedGroup 6 0xed4178840b11562e5c3af831700d627444ec90e7197e278c66a96ef072e17cc07d80fd0cb206f424a88eb123e001c15d87fb181e21543b144fd97e21f7c7964455809e036c5aa83b505e22fbc397801117a622745c183430e6e2e5c25091e0862f341c3af40db97de02243978b8301b60c5c59d40db81b62e5a18bcbef0e5e1bec18b801117a624247338819129a1bec58092eb09fa1d4c7998b1d27de25b218bc7b71baa0da418b404f97de24240278b6d02bf31041ef8950809f2db430f8bef0e5e2db4027805f02122afc4848cad17a62ea43e887b717722fc43719676809f057c07a922531ee1edc91183ef06e21d9455f8011121227ec22a804f0fd226cc6a1873b18a6584a22ac76516ee3f146ad8b8a82bf00444848a5f16aa2e5c0088b011706017c3b28abf17e222ac48484a108aa34047998b3b00d6057a22ac0110eca115212eca8f13821ffc40082f70a8614fc12e8c1c936f247c49788ea8e5f2fbc32292050fc62c7c3228bef2e36539490287e31212358c037872f29ca2cec322971b16da358c5ee805f113a3e4c5f292050fba2f4c02e8f331212225c19f87b700de3ca45dc8bf10706399c06d8819172e3ab40358a771502321454789c113b65b648d287ff10020bd496d82b70a86248c4db4f938c8a5c6ca7292050fc624246b1806f129a1cba7c8cf1912ea02c4b754eb3948636246658ae10bde17c424d8eb2821f043c1d54f859b1a51a46074e3b841a19a24d3c369263d25d64ad810a812b06243dd86d9069a004c6cd8a65134e25d450c8fa91136030c71d8093012a456485b92f904613dee69d8e1c9eef18fc7bd40df8c7e037a7a7cf4f14432884bce4f4f8846241402f9642908f01344238e4b064e3d3c0a2842d2862342c10f8da92d49211e4f98f5f237e23bc40b88110afe211a7afc1c1043d3d3e0268e4b064e0514b61988507fe4d74432829b286620527a6c42d2025226e009889a991f323c2374f41827636a20c9c19328753cee1d983bb28762d540c9c42d1a8a064c6854dcd80ca01b460e4acba97e5dfa515c8b50e490a7e6cf8bf08137004c203829f013511660fe809123e10a5ec658833159655a42ec8f3b2cca3d641378fb71456116414b8dcc9e772b2c4178c17106a404404294f508b24a1c4f9936c98db55a45f68c6d1e76220455c8d850bb22ee45c18bdd27a2346279dd8cb17e131b6ab487b7096215ba1c4c08107111ce61b082152bbd12c6c6588332ad220bcc8a8787097212c466d8c6d0e7240fc14c8f589e6f086c20280c892df4fe4441464b8d7a3d643558c332a6a3e9a1c4c379071112aebf58338853f25bc4a9425587960c648e9831100b61dec43c84930c95025e050809680f3006c1b38f37005e51642558253041a5fac03c425384a60a7c12a4f378966171c29c4f3586ce3f0a797c3cd27ea2b3a795c50b0fd125461b28d49082e25446aa4f2997e2319ca6f894d203d39060448e2b051620dc10d89b184ee4f9a0a1c90b06e20fbc4d9934d028626c26d8ce411179178e5f88d4905925baa29ac3711fbe1f7cc29801f1b61095ebbd87870a72095c6f8884284af1e1c29c853510624632070c1f10bc6095c00f80e1284918dea27863726f6175c0bf40c7818e1f7431f85d71dbd3c9e539949a8117022c39842c5803e095e0f887df06ea094c12b82c52626392a510d34500be108c510461d80be108c76a8ca7164e590c80c861d05a64bda792d6951c1d34ce4b48d329e3f00ec01b87129e3b42243c44f15a39212e4a7a45a38b46387204dc189069a226c04d80c29e27097c12e953c86f70deca304f0b9ce62f1a779c50504853bc60b383369ddf50547654eebb05e342a774d6e129de52fa76fc4b723d93b5e13b828a91e352b447788f10b710dde1bb8e9c9d9f175cb5997789d975e6c21b40df896e2aa43ee91ed0c0a396c06f4ec38d6a18ec4848f352cb25604ac84ebf8192181275bd32f05153ad662983288d8f00b43634ea99202108c6e897770c423da2751c1e31d293a8621697591a893a760418e849d2f020c1ae8e85ab6a0a2a73ac861102d39ce2828ba89cdb0fbc91b42ed9ce60bb4bb44e6596aa45ac5804e578c0a3d64b79828a9c7f2ec45e94e3d8516175c10d93b69c5f020c1b981f1064d037e06f801c9c233cbcb4e4e0daac20a2a700d7a70f1937ae9538e7f163d37a632086049bcb0d441a78afb14ea2c62690c18906a234844444ddd80ba2fb26e7c8491d3e5d326bcc03b06c245c46bc4dcbaa623bd26decff1117136de5678bec9a630ce419b81fd1a6136d641188211c392eee5e48bab2cce1b3c0268bba9b0f07ac8db447594d211d26bbc3c9301134dec3e8bdc9a67428c3ef8ec09a63101474e93e89a57462c5d44aeb96ca2bac5b04d13899e3a12676d83521822c6266fcb2117aa2f7cb518be699bb4d942be818299af191c9ac4cc58672331419a4ccf867234cc19a462f8c5e34d2662c435015532a6a568334994b205c2d7932a98ff2d5c1c88b488c2b1f6c30a4c0b981631fa21fc43f005d328638c832485870b0ca594c9ba15e2f7264ccb1f22622f4a23ad4691e2244e2134c89f04d10a8e23a82a32c2d120624092d6992f0d846394c9389ca373a1a0c42306810a8648382a0990f191467b4c7186ce36f262dc1f119061e3a627c35f016a44d49b44c4b9716)) (q (ReplayFast.packedGroup 6 0x1ec2f584f91e3214ae02f970489f317aca39810a88bb22d42f5807b00be191422e8b3b0a5613e45aa807b00be2fc40088b01077a2db227cc8b50bd601ec02f864508ba14ac5aa84f916762c7c44e85eb00f619141a3924d177233dc3eb810a8a5701ec60388b50bd601ec02f864508ba3c645dc85158d0e01ec02f8bf1167600445808b6d1c2e353c916445d9a3e02c20b7c54702b503e60b783ae81731c8c83885bb1ce2182a03dc011017201ec07c862500f602e4ae880f888ab578c1af895b1a1646fc04692188327217cb0f8159ac52300a07cc0b900f601345dc8bc70d2217ac0ac80f925060ecc22a8193187d115603d80b90bd605640268a2a81f317ac03d80b901f205661b2948b0c9e1f5cbcb40f9978e1a447858454817301ec5e3869101723c2c290845508ba0564447807b01720044290804d1772228c5e3869130fe4a0c07c83b3032503e6026928301f20ecc21687331a89056628a835f00f602e429081588a2b01ec28a8433017200442f5845d0c9e148479888950fba0564a168f5f198a313a28ac07b017200442f5845d0c9e148479888950fba14540ac4521920a3d3a22ec45d00f602e4a45804d116a1c94280c04d1e762db222ec07b0172522c785804d17722f1c348928308ab2b5c227ca6b0379072e3058a11291d06f6227889c817301ec0de948b002202e40268bc70d2217ac45a81cb2c6205641af8d691a6a50b43db81c916da3cec4618847319e300a0accb6d00f601345dc8bc70d2211544518158839701ec0de948b002202e40268bb9178e1a442f58b6d0396117459d852b1a9e360a22ec369113201ec0268bb9178e1a4479d928315a628e42f8805b1d2a3a8c11d8c8d0bc25b720e5c1bd002202e43f48d6908b506f600880b900f601345e386910bd622d431981bd120a223c0e58dd508b650b40e48b6d1e76230c42386173201116e2908b3a839701ec0de888f120a0044319801f1116643c60141bd817201ec79c8ff10c6601345dc88a3178e1a4445a850124cd02e603d80b9232a18da05cc0b900f606f41bd8b6c837b02e403d804d16022db4ae083952916538459d85a7068e2c7a0c2c34d163d02e605c807b06be02320acce03167502e603d804d1772228c2f58b3b0d922c02053ccbf1402239c47194690cb6197c0ac859d13e101ee5e385eb0172029c0858195178e061478580b9014e072c0de85eb17e222d40e686910cce01ec59d845b117a49f470183b316aa2db41d48f7d06ca35241378057091630f222dc5eb021611520dec5eb02162fc445a81cd0d222cec5d481bd0e76115434888bd24fa380c1d98b5516da0ea47be83651a92388413a83ab043e507468241cb97e2061405385eb021602e45e388b5039a1014b45819593fa2b82053c0a70bd62fc40c280b9039622d4b758f19082e1c92053c0a70bd62f1c5f880b903961f44b75819506ca38843d3821b1a923c645dc80570922517c7c5845593fa2b4a0cacbf1030a17ac45a80b903961becb7540a78bd62fc40c280b9116a029c48a889320da193c7c88724814f22d42f58bf1030a02e40e58365066a086c10e81cd08aa06546f08f910bc62ee404880a7014a137c3d688491e2e2ea2053cd8f014e21247f88f1710b111562f5818506ca1cfc44c41cb916a0da410a896d122a37bc3ec82150d5a45c205cc0b903961f6461041cb978e22d42f581cd0d22072c5708adf147233e445e83b318aa50ea0e5c1850bd622d405880b91e1607341af8bf10022239c6a1864f080a466489a8d0a81730d7c0c28f0b178e2fc445a85eb039a1a440858bb9039602c4a6784552d1610145c18bdd0022227458f8ba9212e46fc6698d13285a004c6cd81fd017207246b744558bd6042c7858bc7116a07343488ae115be557467c8db083970d7c18781851e162f1c3488ba9037a507458091ad178e22d45d485eb02162ee47858bf1039a1a44b4584051a1602448998eb317a506f63488b8317ba3a1c5e94185978e2fc445a85eb039a1a440e582fd06be06f40858bb90da61154571970916aa116c5c1875f17ba50a422e90bd0822104c3939053129e22745e981851c3a209c6ff445bab4e14d4070445582160d7c45a80b11a3600846b48d350fd2245422d930a837b072c5e38bf1116a17ac0e6895b1bfa11543b185df1772346c0de8d350ebe245473792268ec72f1c5f886d30ad1072e5e38bf10bd61d8c0e58ad3147226bc1fe41cb8ec622d40e587fb15b6245494f9482839722d422a820a837b22d40de81ca8ff72f1c5f88691116a17ac0e688bd0766042c5dc86d316762c04bd98e0320922db451a8d5514023aba3b1c3692e12082a091c043024603fa092c2930cbe049432d856b11ce238ca3481590b3a309a3afcae11472499a39dc05d1d7a36f2397c06b04811bee78c87248def339466684b518ed18be165821e88ab18cc6b04395a82224141b297551c4235242db946e862f13249b941bd8fa20d94ae091991abe346a08cc3c5208503f65788af315f62be433e8c2881b71fa46ae9140809f0e5461d4007800e017c02780db16aa1cbc5f7890916762e0c37b80fd172e18bc1438bb917ca01745f8840b11562ea437188eb15be0d7cc7887b72dea2f4c2508753118103f6484863b1a69001e06d8b55009e2fbc397805f17e211543b2811917722e0c761889d0686) (ReplayFast.packedGroup 6 0xe263a88d6b176501e63208389003601e42ed85d72d421ce42794097832e025a233d60512310abe09783d484af0b3c169927907523d0419e42299e820ea20a7c8ff0c5a298c02a88f710d65812094c3b505e20d145708adf15ce275469189e5126a388c1898883072e5bbc223927f088a08a409482af029e272211bc699068a08dc4428575233e2aea0fac8851572227c68a8bcd184d01d61bc807501cd020627c833f01021f4c72d84b731e61e2c23a81f50f6213147b18a730bae176414581c91ab22064233801d04ae18fc31c838122e20cf40559635006e12044178ea9266d120660584fd17e62eb45de8481179513f627e901b167a35445ab4257896e63cc3e98e570c0a539c12b446789f2020472d84b731e61f4c3c5847503ea52d44248f6314e6356432083631cae181433d94e72a0a4d5c42f86132dfe3e845f8976508cd020672d84b731e61f4c3c5847503ea52d47b18d590a2a020406491f7295a30b228ac7d31ab2396c25b98f30f1611d40fa94b50bf213e42fe87b1098a3d8c53985d70bb20a2c00e808720b614e40a283af1a22145439b923707011456545885f0a2a33dc4b58bee8a2b0cfc1c096fb22e22ea419e809124b113f64428acf15760ecc67c83a914e113e63e98b091b4111de19993a888eb12dc14581eb0f15117640a88112f3616c47fa445982ea34321fdcac314d6038488089f0877b348c0708474874f1efc758425d915a292417c825c86af2aec5038cf9115a1a047c5947502550d363a88d4b1c0a24921a3c89f14d22b4c5708f110e4622e445e83570ae254aa18bd76f1ba108d64c0812284634a9c1d342239a0a0eb2100c6291a4d07366cb8b8a83430d4c879412583460d741ec841727b501ee03d8006822f1fe40408e56820f30cc81f8c39322903be6388c0281c32b0c5358ab9197e2e6a063c7b9272e0a2426e40bfa386387205ac07b16d9029e31d937b00be2aa4ac780c6811709dc7be8fcf030501ee5ee808b00be2fc40538f2d16aa01ec03082fd116a1764145873104ee5ca47ee8e7c814f018431d963100c218ec02f8bf100f62e0c2eb8ba9099e0da444c87b70bb22ee405392ab080a2f4c9c983350ea21162053cf071771022e03d805f17e2018445a8ff11fc62b3465f808b041e017c5f88a9b011f175c695408b97ba017c5f8807b1fe23f8c5698a7b30e901ee030863b26f601845ee805f17e23cb45aa88b505fa1764045808f1772227c58f8be50446029c1e5889f15a62b8491688bb00f61a346da40a79b12175c06f8476811f017c5f882350bb22ee41e5867b213a119a03dcd8d21f6253a030cb97009f029c03d805f17e217ac0308371121e489402793bb02162ee40478ad3159a362465f8ba9256e370c955408f8bd6029c030837100f6243c02793bb02162ee4912928317520ecc2f580a700f601841b8890f009e4eec0858bb900be2fc437181251472234c940404f97a601ec053806131ee1edc22e92252e960dc402f8bf1009e2ee4343808f00ba1fbc97e868725060ecc5808b83175212846ad86e30bde1d447598a3525a2524a047c68717062ea42508e99262d013e03080a700f6017c5f885eb009e08d4047404f921e042c6808f192e960dc40278323020e0684b60985d1875013e1f58c7707da5cec2a9804f022e00dcb5d8eba811f17ac053807b121e042c68098f7011e1edcba5837108ba22d47f8883d016a29ecb1981c9064631dc1fd854b0b92601205ac5eb014e01ec487810b1a025d2c45a805f039a2fc45709443244d018605a856900c202fc5698a3917a611743438fd6817f1a1c053807b016a004403088b50bd6017c0e6928330fe0ecc961967b180502d65d4806108ba22d42f5807b00be07345f8801117a62c045c18b6d026a128405a8bb904ce17bc3718a350e763a1c3f79492816b2db40308bd300f6017c5f880a708ba17ac0858f1912ea2d5405a8dd508163fc407040b580420d7c02f80bf016a192407740e1814e0d7c45a85eb00f6017c0e68bf1046a2394a528adf2fea2daa05fc6db1876086c8df40618022029c1af88b50bd601ec02f80610fa25cf49f68bb91752029c1af87d1116a17ac03d805f039a2fc434383470dc64ebc52188e71b864ada030c0a706be17aca1f88b508ba038403d805f039a2fc438e810b299e50b49b48bb90392024458f8b0117062db45ee834d00260d1c4bb89a914362b7c05f9435046243ec6c6806105ba080418b4347814e332c67c892083334aac5d440ef8332028407740a7868e0044053845d08b50d1e22e8011014e01ec02f8bf10bd622d44ba8bb916022cec343806b219e28e45698ec9245a4a0c5aa8b6d0766243c4a841258d0e22d42f5807b00be07345f88a5115a62b840928f20814f2cec03d805f077a14543ef84f909fa2d5444e8bb90d0e117403d805f17e202b40358b1f068e029c1b28d49012217c451a8a3f1b0a25f495b80bf00262dda28ac4f9177201ec30f8514877b13e45dc8b3b00f63e2444e806b16da4eb46c141278dc632fc5008d151f0a197c4c080fe814f2ee4343845d116a17ac03d805f039a2fc409383bd15de2d843718e17014e28d21dec6871b062b4c5668a391b1232fc6c68e170d0e2bd4578918722fe4adc8a2840d1db1049e5dc807b00be2fc42f588b50706049c7fd8adf08160ef49558af489f3))) (q (q (ReplayFast.packedGroup 6 0x6562148256826b362c95540d583d22e5a05cc8b5000e057c04480d51e3204d431b80b913f21f748c44135916a001c0448f191772082c121819518ce04d20cac20b0c66090c45a80070112035478c8195108a300c13b94172bce337412b853f10e9065641b8c3503f6300c2f082770cd23df4af391cd066613843138717194902e645a800701123c645dc8c67017204d609a8bf1178e1b4c0ca866681733c6480b8bf101722e5a06acf1906d20f8422d88b50112057c0038b3512b614fc10c84e90b7a222c06a8f092e12614c00f81ab204e2354014934327b106ae1f3931327b1035622d88b5000e2cd44ad8f190a7e086427485bd111603540d582eb1dca0c2c7bc805685d7116c06a941d0356341404888b5000e2cd44ad8f190a7e086427485bd1116057c04483e106d22ee41fe840528263edc1d582eb27b230cc61a85270a5a1b54a69803d0aa202921fec55f17e106ae22d80d5283a22d40038b3512b614fc78c901d043213a42de888b17722e5c5f888a902be02241f08369066e1014215968b28ce06ac5708adf1472281c1fe86d5182e30d444985f10cbe016c079814a91272ee4447c67d178d1b5646a83e718664c4c9ec85c70a9a149ca6943fd916a1b5206ac45b116a001c59a895b0a7e3c6480e821909d216f44458b9717e2057c04483e106d2193c06a83fc8dab0c2cb87878681ab22d406a95cb041a0ccc7db82eb27b20c2ca2445bd88b622d40038b3512b614fc5cb8f1917e202241b48fdb113258c43db820b203a0ff40488bc71772157c202833503fa34dc7798ba88abf52445d443fd977222a41b48337080a5a2c5708a391b120ff4c91420b8112082a29fc8fd09d204d222dc06117dd06560ca8b96843322d40038bc7172e2fc45dc86d300ba0224454819511c502e60278bef00ba057c0448007177217ac4548219093e1f5c121901d01720da421e80911e2e2bdc5d08b61165e312c90540b9809e0174003801d178e2ea433e931715c22b9451c8d8914d617bc24980b884871f5c3e442198bd6013c5f782190112090c4ad8dfd08b5090e027805d000e2ee45d4931715c228e4284421981121f44903855f04163b9410c415f9216057a04acf330486242c14388b5000e04d480e8c6717e2199c56f8a910b7a022414580f918662ee40e283a1066a223c1b4836b17a614fc5d886050966025207cc05d18ce0a1c46a881901f209644008be481f303e41d44243848616f6325828a84870a1c09a815f0b7a41ec5dc8089119a47947b386d5012904d647e8054812b2fc445488b5000e195c5e98de716762db45c1889d178e34dc5ee8f0f10ba2ea43b682431e06025452182bf238204d4492485da12e346238fc95b1c8107e645a80070cf6318404484e9119a23448f288191ece0ecc2eb907b0b7a1b5432b901d00ba2fc45e98b3b17522db444e9317068659dc57091d503f251f236ac63f0a7e18122dec7b7112a224c1b4863f1ba914fe043828a871719f45cb4385965230dc5af41ff85f22b040ff8ac5126a2aec50388b107720e141c58df90b7a112c16e853e8b7b199438f86628a7f1d4c55d8a0714f216f429f44078ea62b040ff8ac5126a2aec5038a79157206242038447077214fc4e0838b05f216f649185430cca198c36a86d10a36309a29fc753158629ac55d8a911546251c2de881d0a7e21743ff45b1902a20442d8861291bf0d1491943c990f20f246bb831311be45624ecc877322e413470a8dc50522432a4e4cfa90e4e387409883c90625271619c940d26d1074e8f582f5149106c63dc8751068a0bcc97881d3036254948ac90cd272111e63dc8751068a549406381db05ea23849c8891f08f235324d9c2210f820e04c128e42935f204413b8c02930301ac04c44438146300c7b495e91cbd032e9f980ca850747a4b3e8fc68203102c99c844313023094141810093530d748f4967d2c3125de2058cb32676464a386d495295a028c386863492eb1784234476f8ede369a4b6c35d085a59f46a28da9066d25ae17a892292a30ecc407881104ee17f46aa494595762ae467c8cbf128a238a4a6d3412031248648093411a7e5ee2484c215192a45c49d948d387be240420e976711ea311cb1f48c3920220bc6518cdb18ba12d470048c1920242d44809608913f0af44f8486b87b20ca4192836d03ed0106020891e828f051ca63485986b20cd2422cc0304ee51023fdd1cd2b4609d480c46bf81223da2325c6bf0c951f7e60b88c72a911dd609d892c8e2f16dcbcd871689571dd425547b18846240496a8175062d1dd6a5684e70f691d8e10d8c028e77300c10d8277192a184a39bc26f1ead1ccebda806d0eea567a398c1fd25910f1e6d383090ef503a643c8d2921ea332c53c887718f61cc439985f1240603a473183c721951cce2f692db14b51cc6776877b03b6296a2b9c5f125b617cc2b9849b1c3a248c17a90f48e474d8425c8e0c8df71f5471e46f7929e4ac494945178a2e1d1a36dc2751ed91b261ae8d0f0c93638494346458c2618a67a083b08c3f0d8c12546178f8258b43ac8d6b257e3dfc0b089f08bfb09d41378bbf007a15349aa8b148af316142bc44fd882e13f22f1d8e11aa9169e1b686f68a2b243455f8c891cda0a9c42244fd99ce3ff46d48c1489f30d648b8846b2946059ca7b44818b9a5db223ac0211389) (ReplayFast.packedGroup 6 0x2d544528b6d07763ae41b5c1891139060e19381831c9506460c88c2a8307021402680312d860ffc2ed935d0536060cb70417d87c20dac0be87d118be30dcb9a8c02837b2fc41328bb90da600c45aa8b970cfa4e04580417d87c2175c1f0817d06ea18620becbd307c2317c5c18b97094209945b681bd1baa05f458f85df177219f4933889d002609945b6803116aa28ec51f8ccb143e25f449a8a6721d658bc2df809a87c306f45d4439590023c4c3ff436b837a2ea41b5808f072a1f640108ea507c2175c22a43e1811e0d7c5f7804f122a33c45cb4395ad2e023c1af98f119e6115448a436b98be2fbc02781bd17160d7c55841bd86d6116c303836b011e00440de87d11ad217fc32741bd8c0e0dac0088395177209942828031172e19f40de835f1a8629a451c85f124ce016c3eb8ab30a062a821cac0111af90dae01884650c0e142a132c08f178d098e5598ee926d106ae0478bc717ba2ea40478b83113a01345dc92d9148e2a240188b55116206246708bef11fa533c58f8b3b25fe2f4c6998be500ba3ac20bfc08f067e1d3431b817f0fd2131a0c2c08f0062250205bc35f299e023c0188b55163e2db40be889d17060624009818517e202dc1d98e4b039250f457097a500de379a0c2c021011e3a9405a85d708b502d61af88fd19e2225c30d89c4811f001c0278b971a3217640188b5500be2fc431d808f016a33245b696b3177204d620581aa816b023c09a893b016904d62ee808f80be2fc401896eb1a3200c45aa805f17e22db42058185011e18ec6b487d10bb2425c09a8bb8830b023c2eb863b00be2fc401880112dd63cac6b4408f811e2db40bec1851139023e31d803116aa001c452805f17e2098c558889916da102c0be88e70d9a08fc047417d800e017c5f8836b04c62ac45b6803116aa2c7c5e98bdd303e22942e08751113a0eec205863b11321edc5708adf15ce2a1c67c89e5126a38e49d5987f088e17645dc857702fa0e741458ae9137606bc42a82650f3a0e6c26880f684c70d7c13140b5816a001a1b5c63b000e1cf404080b5816a2cea155c2170905098e018852a8417070c6cc41fba1de098a0fcc63f0fba3b7a0cad3171751037e3d6808b214102e65af867d16c9022e2db85ab0e8d01eec51860e806302e42ec8030808f00a409d990c806302e41458047006210b41ca805f0172192c363808b00f6037c0af8d4514ae04f4496415f8292100a06fc031085a46fc0448d0a81173df413b8c7c808f00c42168395008e037c0af8f4d1efa5a9413b8c2b027658d46858fdd0115057e14580b881bf02e41458031008e10b403d80df067a64147c792cd0276295c49640df806210b405c808928620dac06f80f98bae02aa06fd58902ea568a044c1c50c523e3a03dc03100be0e5421680b90436175c8df8724808f10b402f80b911fa2c9cbab853f008e175c434963f0c123da4a64403181720a2c0188bef000e02e4325820b01123e842eb819501be03e455a8277101601ec41f40f986d2507c6674089841602e40188bef02be001c5dc8bf11152022438f805d1f42175c5e380f91c7a2db4008889d11c6333c0c48ae5111a29ac0fc872681f302e40188bef01121c7c10587d7266e1ab421482ab0c8a5f22044c20b017202242eb83690022333a044c031000e2fc45dc8bc70da6022204ac669289655640fd408980622fbc0af8b6d041600c45f78bf1177222a4175808907c20252044cadf152202e4325808911aa03e441b89b087c30fa41d18da906790bae9628666812b082c0188bef01120254816944b0cd102560188bef0112001c5dc8bf11152199c5e38adf15ce2a4449a80f907660fa404a83b1080a2cec7e9889c812b02e42eb809481f33ccc05c864b11aa3d9c07c420b80622fbc0038bb917e222a405c81fd043607141068fa1041638fc17592c508ba2b7c61a8a071efa40b4199832d01e6199429d881710922f746988bd285d738fc5f888a92ce9082e018800701722fbc2eb8711038a070410d864b001a54fc10580df0bf61b1427888c71072184c2ea85610b7100c6175803082cf059c0d342eb86ca3524710841701720a2c0e28f8f076258d41ee892c841702e42e7828b04ee1172018c031116a2ee45f888a90172379c5b68bc7122a1a0483d8b010312082c5d4872714d2299c5328d8919f232fc95b8e032d1602446b68b3a84af0d7c70541e997ca22d45f88bb9299e2f1c3698a9b15c22a1c42e8e52814f2b845728d8914d64aa483840318062029c5e980b9032b1f440408e3c814f02e487180b5032a2cec05c863b26f6438c05394cf17722fc4454835f06ee07a414595b50bae473c5d481fd0dc659d20f4c0b90b9e3b5c145845d0bcd06560188bd280f7065443a40318eca02e45dc8bf1115221fc0f4820b00f600c45d4850b0dc62cec1e58257182636545668405197e4c5c4248ddd20260a2a12bc0b9103238ac7f8407b83d202e4871807b1676082c45a81e904ae2fc41af801117ba2ec469582eb17ca393c54d42eb97620d7c3b28bf101720a2c76b8ccf1dd607f422e81c1080a538cb94960f0645095e05c90e30c762fc4ac5851317062f7403d8d2b0f762cecb3b828b0433078c71d420b8bae02e20f4c0b921c62db205cc45b01723c6445a800702be02245dc8b9716da227459d8bc71ce639da0d5d0970269)) (q (ReplayFast.packedGroup 6 0x2ee4047863f06ca2a940188b551eee2ac4a458ca720be2fc40538263001a333c0e081c51c96114c19b809101563c5c01c979b2656017205bd5690be902d60008a42814f00c45aa88b111560a7a047c0a7006202d405c86332c625c1405c80b70bd603f4085804f17de02d4053808f006223f44fb8f39287102e605b85eb04ca02d405c80fd014e05fc0858bb90cfa00c407b8b548173004405b804f17de02d478483690bd603f408580a7011e00c40de88fd017104564798f3d203103f605a80b70486256c6fe80a7011e00c45aa80fd16760bc439040fd816a37f4053895b0e9a02dc1218265009e2fbc0188b550fa23bec5dc867d01ef227459d88b330c502e60c28403247102de5cb85d7016b004405a808f00622d5405b810b177222c408a82f104ca02e45f8901d03065f3c07b867d15c22b944e68a6b0ea2310c83840b9816a02dc0be80b908aa569a05cc03116aa02d405b810b177222c408a82f1011e03f45b48aef16be02e45b38751141103f605a808f016e042c5dc811500622d5407e8af51716312c1a1817281fb02d41328505172e02d408a80b702fa00c45aa810b177222c41788265011e013c33e8bef241623f457e8f3101f905f613280a702162ee4018842e816f004405b80b5011e193c28980a704ca00c40be804d085e2ee20bec0a7011e00c4c7440b782fa2ee4026895b016d060e5af8b8b15e60ed40d5417d816a09941c5849f016a060c5f7808f0062029c0be88fd31d105f624f80b50062029c1328f31085d05ce1788af516c201ac1da90e6822b029c59d40b5814e2cec0be80b502e6562c1b48221014e0994047803116aa00445b6889d11662e0c5d48f0b212e06240d58bf1009a2ee43ca9031022a4b6447e8f251486291c44a95a70b7e2a243db8bd30eba0d320d5c8ab081642420bec0b517ba05ceac587a5003e0da43ec82ec81ef00c45aa88ab04ca2da45d28afd2e9e4f1205ac0110169036e07b8664816b2db40538b3b04ca2ea428280db016a2c7a06dc26500622d545f897cf211e399205ac0a7003a02d40188b55009a2ee40d588b103f22f7497f8bd2816b02d405bc031014e5c1205ac0a7011e013405a80b7201902d671e87d104ca029c047803107c223f406d867b1752141405a40b791fa1c9205acb6d014e2cec0188b5504ca2f4c44e8b1f03122aacb138726814f004405b85d7016a029c107826517720e2c05a817d02e602dc0f481bd014e116c47e8e690f6e3ccc5cb8b8317a6128449389a6837b175c10840b7814e05f405b803118ce2fc405a81bd1dfa2b846c48173041e16945dc41e9816a05cc16241bd811e3c2a05bc0b506ea029c132808f009a2ee45b680b717de3c2c340830f2d0256f453397b0816f029c05a805d02fa023c0b9837504ca23f47ba8e69112e1edc3278ba917ba3ccc2828ecf1e0102d605a8bef009e023c5cb80b7122a0ff4102808f016a02dc48a817d00622fbc02780a702e62e5c1af81e931e21c5411f40b782fa2f7405a8bef04ca01345dc8681009e05cc5cb8b6d113a2e0c0c48e80816b09940538287177202d447e8bf10da605cc0be94cf00622d54be78ae7126a02dcb3b40b5816a05cc0be98f1186e1fa205ac0a7050e05cc0be808f04ae34d432780b50379095e47e81bc82e705cc3ee825706be63c455489ab08b5095e0b987dd06ea5acc7cb8ce503e23ef422d417382e608160be8bdc82e705f40538f3318ce09940188b55040a2ee419385eb009e19f45f7805d06be095c4e28e3f226a06bca0691bf199e10140b980b5086e2fc415686d32f4a527456f82f91eba281c32f865b01f611fc2cc8c1084af0d7c0278bef1772099433e808f00623cc4b8488fd203a2fc4bd2844f15c90816053817d011e0134102828704ad0c9e0be80a71e66319c132808f00622d541af836b172e18fc69a8d690f6e117447e8bef2d021a0428088bf15a62b3453d8a0117a61de43bb81c9064e392c04283ff0bae0a041458f0b0cbe196c0d7847b0ace03da22ec0a700ba0d7c0be8f3304ca00c45f886d32f4a2b84543879f03fa32348df81730bae02ac131436bad662e5a09ad7d716cd029e053835f02fa04d4008808f06d60844201845591fa116a201c8971e72193a1b5c0a706be05f409a8011287e3be44e294ef08b64624a5f8056842309940858bb917e21b4c0188b970ebe5e92053c35f006205f409a810b17720044132808f08b60dac20184551e6223f45f8901d2f4a029c0488cd91a1608446bf8ecb263e07b488f845d106a50cc40b40a795c2362495b8c4b014d11560858ee5189d100e01887dd13410dae008813502fa0d7c22d80312e123f7c05a89c50152160c89a4183811e013c0188b5516be342456b8a6b04ca2bcc0c48f0b0e4d04d6008817d006204d4b59863f003a175c0fc835f1a6a098c66781c1038a085c1938e4b010a30c47778d0b01565e6c47e8846826b175c0be813503062b1c47e803117e2023c7d097a515c2362456388fd17e23b3c2ec876c830704d4008817d186e0d7c3f48263113217e466781c1064d04d60c1813517de01345dc817d17ba2ea45c1826519c20dac5b64135830600c45aa817d17e22db45d48135205d060e0c183fd8c5634d20c1c08f122a0d7c0be818307fa18ac1f043fd9132302452587e887c301345dc8bef011e3c2c13286810062) (q (ReplayFast.packedGroup 6 0x2fbc0b180b7009605b405483ab1dca0ecc39188191b6d012e026842d011250c405b835d00965814bc995a3038609ac01e80ab0bae186c06b95cf26c2022c2c397130f19035e6a298e1276102de02596052f26568c135804d085a0224a1880b70142033c06b80f5007902de02596052f2627d4ad181c304d60134216808928620cfc5f7810b2b1203e405b410b800e0134216808928620e0400695ad10d257649a487d51d4213b4128815f0a32147422c40b7800e058c5f68885157633e402682670a45012e003804d085a0224a18833f035e2fbc0b1810b2b465d540a1804b01462464a0484fd08be35140798da9023e059c2eb804d13a62ee44428abb1996372459d8885157633e445e83d1140e2f7458f82e9016e198a0b3c00717d9012e0258bee8287001cad6891902da345a025c04d085a0224a18833f035e02440b1804b110a2ae46c28091009a1b5a025c007009a2ee45f38bab20362eec5e4860f1486362450395bd0cbe196c41187f514923c440258df88217001c026842d011250c419f809102c61b340ba901901560d8c1ae810b1756406c5b78b3d1c062914569410b809a058c4428ab91b0a183c5b08b2f228e3862084c45f00dd03de1d48775076103d6045815f2f7e24b46a240b785ea37e205ac23b0f9902c600684310bc23a6c245878d03e249d4a18831b1d41029e40885fd101d023e80c912280df001c47a846711f5018600392e508ce587a02fd2a9175901762f785f100d247fa027c6411dbd00c61a28e1b15dd0046af3833c800f00440038031009e119402e850a809f013c5ee405d8bae001a027c0071a32017427a804f0f86023c008800701ea181c785805f17e224147078a47288a108c5108a8903fa494cb65405f811e004400380f50c0e017427a804f04421e4403087e91e16133c44e801300be1f0c1b880a71b362864283849300de02c4570968b0cce10142e783370f1a07ac77440b180ba023c008800701ea181c058406f80ba013c0478011000e13d4110879100c21fa41b88e8480c3023c008800701ea2f1c02e8061099e023c008800701ea33bc5f7837119e63c2c1c6879117e2013c44e80130f86029c0188b551b362b3450c94e9016a2b849229469129e01bc8d88bb9078632da05ac05d00c2023c008800701ea0dc467980b19e162ada030c08f0022001c1b88cf31751017e02782210f22001c008805d09ea023c29483770fd1013e44e80ad011e004400380f506e2013c02f8905071a33c45899445084608f4406816680bf2c7c047801106e2001c3c8804f17e201845d48cf30f6e33c407a8bef00be0bf402e8439014e00c45aa8535178e17645dc868117a61d441a38f0f139a2a1c17b82f90162299c56f8b8d28d213241a640b1814e00c45aa8cf9140e52c4bcc4061811e00440038371121633c45d4405f8d9a2fc40478011000e03d41b880311e1633cc11f8de6809f023c008800701ea0dc402e8607099e017c5f8804f080a46fc19b81fd012218446c48ae11e16017403087bb15d901865f88791011e004400380a717a6199c78a8b1e80bf023c008890500be1d442f28bd280bf0174267808f0022001c07a86070f22017c5f78f0b1c1e291c54480a714860e343db804d1772281c03086810cb61d740188b550cbe03ec78191ef1c0a16744924061811e004400380f50c0e3c2c1c687b7120a017458b837b17821d44781842324a5017e008808f071a02dc003404f811e004400380f5178e017405398a0800f023c0088371172e013c5f78cef07de001c19187810e11001e5e98011011e2e5c0278bef19de01743db83ef06e2356c3a88753011e0424003801117ba2f942e981428023004402f800780c2001a02fc0b100ba13d4008808f00be174c05a9719034e2e5c39087d1195d02d6047805f00ba13d4008873f2e35017e22d8011816a02c449d85d7016a02c404780312dd62fc402f801106ca03da008c0312dd62fc402f8bc7009a2ee40088bef0d025cba07ecc8f08e503de0478caf0846248459387a70f6102e64a68920816b02c404780b5120a2fc401889bc816b02c4842808e816301bc0588b97011e02e45f88905016a55a430e40b9977202e436988d90bae017427a808f016a55a465787b72ced02d62eb8bef01722ee45ee805d00622d545d492d9016a2cea05ccbc7016202e45cb40d580022cea058c08f009e2fbc48585eb01622f4c67f8ec1009e001c2f5803116aa2f7406a8b3b17ca623c51a40b180ba029c0188b5517ba227459d806b0eb501765c1805d011e0d94bcb948b0fae18cc290405d80ba02c404787dd02e502c602e817d01fa02c40bf80f70216023c22d88b5193e001c0c1818507e20fccad081671dca4a5a0d3c03131dd059e0478365066e059c7664185916a001c0478365030a41a446b82a31ece069c2108ef0830b340cad0802d2d99060e085808f06ca0ce404886d70216290c66580d482ff023c164817d811e1f8c0b9ccaf08b502c604783650fae55bc0b98c21016105ce04783652ade2fbc02787d702e62e3c07e8b8b17e2029c0188b55165a417c000821515be35d46f74173990e023a07ec633011e5c6c22d405d80ba346205cd0e3011d0176047805d0172438c5bd40b9811e18fc1b280b881ef023c0188b55121e241482f40b9811e0cc444b405d97060044303871d0bb2) (ReplayFast.packedGroup 6 0xc8a2b2d54b00c1022e42f88ff2bf6022c97240998b2613645098a17144a25cc04c915f0cbe197445685650a8d0e4e5488a0710f621e440183930cc5187e16e8ed885631d64158962a8c3b1d644268cb48c371f843c74619879a30922fec5fd110117fe3c3878d0fc229ca2fec687181917d643d839e8bcb29844808f3911a6230a1abcabb06ae2084ade45df85e2641a2eec21b1b4117663e2881285a350bc16894948bab2b34a1041cb8d9e072a2e9c6e31d650f063de83c0873b228c1ce453386b214ca2e7c2f3207909a636c826889e3105c27840d98b5e0362113c6b5044d11de01698de814f505c053432f865e11da0a7c42d029d092648082488b8300a4be945bf8cae1b0a004c657001116f632b892c823b195c08e400b8cae002a2d2c6570d81157632b855c8b335b4c5dc4583affe2ee22b7c6a91771159e3588bb88ac319bc5dc455f8ce62ee2086c10d1771044e0898bb88ab719dc5dc45598ce22ee22a9c66d1771153e3558bb88a97153c5dc453f8d5e2ee229ac6f9177114be37a8bb88a5b1a9c5dc452b8d4a2ee2294c6a31771149e2ac8bb88a47152c5dc45218ab62ee228ec5531771146661d8bb88a2722d40b188bc8a1b22d40b18e0288bf35246aa845f083a4a2c19e83b1038a0b2c10f8a5325ca011a285c8a92679072e33e81ca80671a1c019412b914604aa283c8a113d90e564568394878300141e0450591523e12281c00d1e39140643b893689fb229c65544f186c64f6a14fc139053d036632380d882330f0c08c431788460c5a113c8c5044d137616a8eee89a30d8466844c791461c12254c91d0399127e1b18f4a891b649c0b34471914a1a12026c04d12d906863e581a088d30d4c6eb41938c4a064a233c7b909b911960408ede88bb0d743d9445b99ae14ba22cc8a91b1911561b99726889f22040e6441f883e529a141c35d050510de8b8861e885f1f6c281441b8fb61ce2201c35929ed0ff61ad8c1e84930fbc12443e18c82106a1bec90106f90efe3ed9488871b18e47c1438b8fc2617a1c0c6391fb10dee3ea84a886ef23fc4ce41f9ab0e07e21bad52f03990dc6243850c86d74c1c0b1435f80360d7a1b4c67917710d7e3ed835e86cb21a4a56435f842a2d0412992a11ed50d0e45588e68663028c2384007800e26ca193c0070e510c3e0038bba85db001c32a42c9800e31fa162c00717c501de00380768547001c2b7429f800e2b22143c0071cc1099e003981484cb001cb7c4263800e599212cc0072b49095e003954e84a3001c8dd4243800e331a11fc0070c9908f600383808457001c4894229800e2f22108c00716dd083e0038916840b001c32841f9800e2f9a0f4c007122107360038bf2837b001c48c41ab800e2eaa0d3c0070ca506160038b988307001c59e417f800e2c0a0bec0070fd505de0038bde82eb001c3f24173800e2f520a1c0070fd904f600387e68273001c5fd4135815236ba085ce1328d2253a084c60f0092457c4e78a050cbd02de26980b70f9d03de5e081350e5903d63e293bc816f381442d408b809a3c6c0bb96051a720b34a2d8fd1091a4caa02fc05f17950226b029792808f10b40268047006e022419e990505960ea40b983b08113011c01d842d009a19141388c03008e001c025804d007610b432282cf2b465a0416594310c425dd41b38e60808f001c216813907560ecc023804d01ea02dc04582590112012c0b180f717e62f5440d8b21021222ec4248ad32b4629ecb0290190c12130466f9775306503de026842d008e03d4044943102720eac1d9833f016e022c12c804b02c604f41ae86212b462124085952f2d0203da09ec04d085a011c07a808b027904e6026842d008e03d405b808b038636a401581392e1604f6003804b2cd1022e026813d1a8a022c6d4413d885a504c1b386212b46212419f804d016e09640258163076604245f7810b9fe22b3a084c00717e62f9c6348bd481ef058c4418acf15762fa4c6995328117001c216941306ce1884baa95a3009a02246f780b7038605b435097f1027a5af430d808b123103d611580f50451011e216804d067a03dc10a820d0456295c02c8047001503de216833d009a042410f81c501ee295c1d84109885a3da4145842d066e0cfc025804d17725a040b18bef000e1ca45cb81670d0e3bd2025c42d00960cf40848f8f239a35141658fb504161e342458058821310b4025833d0212071416583a504550426216804b066e0cf40a182a9108616240ba8f69042a0424085878a82e704ec0b941438096050c0ba8109885a0cdc19e87a7043a04247624175885a0ec409d804d14ae03dc0b94143885a0ec409d804b067a01340a18215041a295c0b9c00b00b1057e026815e828710b41d8804b066e01340b98a5701ee050a0afc15f02cd05ce216804b066e3da40a1c78902170c6c793404b885a013402586290751012e003804d085a012c07a82cf1d8a0b2c08583ab1ea60ecca1895a30d9a2fbc48c86fd0285057e4428abb19f20efa0a1c007067e0244026816305162fb44428abb157233e46c288bd0c1e0732085c04b009a11a4079842d01ea0b2ca18833f059e568c3668bef1772058c2ed8167110a2aec50382670cbd03e6245878c81eb08ac13d80291b51012e216804d016e09c402540b7ac6a03da025c007009a10b40449431067e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab421982d12b8e01a49a981151e66059c0ac884905a60b3c42c95af067a4db45b6833f01222d6c5e38be516022f745e98b55163e0624c8e8a83103e2aec5618ac5152225ec49a80c1044a112c2268409070e0ee4a9e880482b30b4421988fb02b2188419e4159842e300a08ac0370076219c38740698866571c01b803b10325a044338f3932025df437e81bd24ea5112022c05910322cec022968117de3ce403480ef292a50bc22e88ef16c501a60229681203201a435b81391b3e0454ad18b550bae059c5808b6d172e0d443438470822b0114b408f3902c604e440c8d9f1092219461588ef259202a419b81fd0bae0cfc1ad821f1ebe00340e288150aba00ac77183b3022a05cc4aa8b90822b5e3c0b340699e7206f41338d53015230aa022d0191032367c76a8009008a21c42c7811526a6175c5cb816716da04e44408abb15862b146658a6b126a056427a8bd3013662e49fa8be516022f1c40e867d0e5a565c034938482b314245cb411582ce2064a4a80a30bae18d44778b971706233433d80f781ea2f4a022c1672032367c47d8377295a011405185d70c6a2e5c0e88abb19961422022d0191032002402280f707ee175c601985d1d4503de54f942281372c040c48bc6808b23eca56858f2b462d6c76a8377080a04540b38b6d1e6604e43038819027a007404d92a70bae13845cb88810e162b0c56285b92f7a29ac49a85bb0b8e4e5cc0c867b2cde03dc77690d9023e00a4b56804503ee06bc8ff409b970604e440c8deb158a24d45618a6b12f64a9c5aa8b1f16022f1c009809b1a4239acb1740098bae18b479c90191daa367c0ac8865185623bc9648e9b01520cdc1ad8f5f043e1b2400681c5102a157401581ad001206420acd01911f6568ca5694411806203c987826d0a9a00bcb569818811f4aa45e3408b963e1f2c5c1405981161e4440c8b3b1b3e236402c808f080a108ca568433086a10b42c788692bf62d6c0b395e317ca2ea45e38b6d1e162d540ac8bd30ea6207c40e817917060efc1938b1f11025ef41a78ab9158a0be417b81ff1b0a24d4203926d2552187c22241798ea63d243e28abb15725ef45038d850ba20be48a1916f1bf2036a0acc1212a8630dc58f8b83172e0d3c3e58e7f0cfa0e445618eed14d63d0a047c059014a023c0b340a591fe2fe2047c0a51676023c02c808b103205640bc821b066a5dd475b94bd11aa359c18d8185aaea071a0bccb3b014a0a2c0ac415f9b0a25ec5358be517522f1c5e98b6d1e162c0496b881f103a06243cd89290e563d544b2938509fe01ca0acc08f2ba6367c2f48b97111e2e5c1938881158629ac55c8d851576332c2f8805b15660d745d48bc712062c02052cb3b011e574c02c88191b3e5a4461b85e9014a24040ac89a906ba3a6cb288337119656b4bf5944911f6550c24880f90f6e3ffc010823f229203c433d805b02ce220455d8ccb084d056602c8b3b10320294480808f2d2230dc6cf85e902b2275c25a8493091660648f480530cf60c9419f815f042205fc0c2830f04522de42f7415f910a2aec66585ef070a2e3c5798ed31715056602c8b3b103202944809691186e367c0ac88fb0d9a059c5e38b0116da11245cb41599676206402c808f1b3e30dc2f48159014a2404b4895d30f4e0cd419e833f0122059c4428ab91b0a05e45c18b1f02be2db20bccaf925522bd20afcac312f6226c5e34159986e1e1c2458de300ae23549d18336814b023c64188f711ea1e1c3d3977480b3022c40c8b3b008e01640528bf911ee23d4ae9808f2d0221a4b1f86091d365dd46a98f69066e00740fe87a70f560a2c19f8789040a0724b50815e814b5e1402388191b3e108ca56843510d2350469f85b3135a397cb4081212a860a2c26080a5004208fc196833313d10166045804710322cec02c88ef02b205e4b40835d086a23bc21994ad0846367c0908e972a8617a4255833304b2014c24884e701f223c40f98321037a172421f417991de056421a84330846011c6cf96812a8602945f7848f1032059c0bc90870f6e220455d8cf9187e1a1c5cb82c9051508766678057067105e6247832d04361ea41458053200212ecb618324814b1ed43d681fd042a0cb43db8b09263e07242548167039a220202cc059011f18948da94bd2bb200f202ccb3b011609cc10d821d1032367cb40828b00b2581447681bd011e16946a980570c12188425f80f90b5245247c6405984e6086cb40828b03fa574c023881911f621a43d387ab1fea40043c48e9b0916072400e80a500b2354c19b8179037a0cfc3a087430a6e057e254816702be221445b859398f22aea254c4a9160909ce023881904e65dd414594bd2d020b262f381eb0f1a55d4aaf427397de0cd419f8859008e367c0b3822d910a073655d8cf9058e30fa045c8191676367c42f88110116527c10e990108665944a36822d04ea09cc3db88592bda0cf43668f1f067e23fc262828b01220b240b181cd2de2059c92c8cfd0d0e2e2a0e6cbad07220732045c8190236217c04581551d8a10b40538d0f011d055642f88110236367c6ae808f032612442c994ad02aa157459f97748b27217c408811b0b5e57242a68da529aa606414580292cdd023e0de8267011e354a045c81910be204408d834101165854b028061007a568c2d68da529aa4c3c3da829b065a) (ReplayFast.packedGroup 6 0x4d4c1bb85850bae47448fc874b0e021c0ca5697ba8e1740bc08a83e502ce07b444286f98df22ae237ecf5521b51be665f85d70de90e3e17c838f18ca150c2a08c108dab52ec5f846a5adb22fc20ccc19917e1192ea9c8bc68bf32f1c5b68d211601045675b811484fb2c047858abc822b09f40b388d5204e40fc40c8835010a17e419483250bb607241ad89f318a61bf46cf885f022917e613e9027010a235440c903f158e1b540b381ed041e18e4302828b0fbe124c75181c9064e2f4c65c877c887b369473a427d8daa30dc13e8eb701061aac46a8477108109f675b843d186e09f4192835b064e0ca40e482fd00d24e540b381ed11a2235423b8c5310824f7c2c486051a3217e4799951c8bf30c9c4448ab91b0a367c12188ef1ed210fe048808e84fb3adc2eb843d11aa20649ca8c370daa059c0f686a504fa3ccc09c8889157629e418f801d027a2f4c3bb84930bf247b218fc35b0cd909f6145800d0436087418f81c7053a09f478f9572887b37b421e8f590daa10fc325820f2a211a9e659864fa62e238c3698ba0887b1b5421f843d0c971ad431c8c3705161814aab84b31cb110fe2eb843e84d709ac7d38bb70b7910fe75b843f087914e63278bf0887f059c0f6828b087e40bc61b86a7064e1be221fc6d50d6a18e4145808502ce07b46b38c370c96007419388891572361421f88410b1216141c08d190a72131409e861109c60244384d5e71ed110fe1358fa7176e184cbf885bd0b9610fa36aceb70daa40fc46a8819204e02140b38329064a07241ad81431c7a1bf65ee846717a51b5636a93951bda175c0b381ed186e0a8c4448ab91b0a367c68c86fd0e0b2f1c84b92d68dfb0a2c0068e3d0436050c1ad821c8df70a8c4448abb14f25e3237cc889157232fc37ac6c717e11b5e3db82a3115e022a363c6c716d91b562eb8bf116da40bc0b381ed186e0a8c4448ab9197e3674363864b0286346471e974d262d1b1e5d486c38dc65e8a360d74d03291ac600691dd001600dc7da8bb68d47020c31e86a30c091abe67492ab17411aae04186768d53064c0044115902e36942ae4009822a0022353c1e32845192e1ad94712846078c192864b2dce06b4005902e8d4b3a848e6842d1f1e0b2c7da46a389164c62350c11b10be458a349c1432c0207da0f6c16703da19c221ec20f11a10cbe7b5843d0fb60cba339c663051507b619f866d03da1af404186770ce51a165b9834f164919e68178d191f420ce419a8091080a183ca488a0317b22e245618f488cef12cc6f4467383da30dc041833f1566050c2ee83270d2e00b49ef89f302ce0724015902f1a320ce419a8091080a52445f894ad0ce6305ca20467385fa3ccc0348e631bca2d9a338d8b916d907b60b3833f23d237b41928323010a00bc0f682308cdf083c723466d8bae0a2c53a8663841a333a180ca7b1a4627343bc8301110519760b093c88caf1bec145823d0cab086c667465391521b4c77f43879dc20e1c25c8f592d3d19463c3878d0f6e07244b7464f99d240ba326c6871ede433a2a2c803100221442a2464baaca5b82322c51d102918fe1ec85a925ce5f6c01e8113075518ee290880e8c6f51042b0461f921a187c89b976d0b9a336a2b0c26f222a5f6c2b097168b03160425d4629834618a4bed863307b661ea319c6250a3a551c315c5c7005d18a62938625a6ca14622d4c8610b511836306880e8c3f2434c1c88d705ce3d5a306c51d005d16463bb877d0eae0a3c0ee42a9834620f448682a9108216142c845c7821a40b428c42a985ce0aa4c1c45bb945214622d4c527101d169655c8cbf0da61a041de43f387e603722c8c90d1eae1d3a2b8c33f064e39ec30742ef910a420c59d404f8fc2020400d804e85af02ac7b44217896a17342c6854b0bfe0ec40898599007a55b410b82ef05ad1306b6d97530f06146410d8e5f2532071a1d2c21b098236942f4852b06d223541d28c33038e17248a4453d8cf617c229bd6510a6d0aae19e86270556300a29bca99066d14b672f8c028a131f8479f8c028953300c13897c9042e448405184a889ff06bc60144e186ba2faa1c2cad315c20e1225fc53d2c4112aea3484fc8953179c2c8823c889314a4296802e80a3002c028443f8a5e1d1a219c52b1acd109e0518c030c6a641487c4407896a47a20cec35d31f2117203ac4ad01ba067403a43bf842a54a21dcd53f119e14fc61942b9896a12b463b860d1c2107ee15c81fa870f1f54b8a4385ae424afa11fc567047d0cce61b83e5064a0c8cc7081fe86430a2c2fd800d061f07040f2823d04390b3e1ae808c859315c42bb857521564c0a085ccbf1a2a042a139c0272cf109b6bc896e084b31b4c1a3423f8a7e00ba112c00b0b7a1c620ffc3af2dda082a0d6c03704162eda0c8c3e526da343cc70832506520d6c4f94179981e2894453875318ca38b4002847f1ca634943de892482bf233c466853f19b50566349922e81b70d7455d8ab9199636142f8860f00b60244b95833901ce08e47af406996762064b408c8b16da4d4c5e38167008a016409c8d9f17ca2ea47858bdd17a622b440e881f1c9201a455d8ac115720d745038a891b0a4b5c95484d301220ce419b81fd085a5aac5aa87f10ba2036a034cb011e162f1c0b3843906a227fc55e8ab9158619f40af404580b2206459d8d9f008a)) (q (ReplayFast.packedGroup 6 0x33e0478031012a1bfc03884b70102033c417923102e6445ca2b85ff185623bc7af96350679033e0678095006201c4040808f1b3e63f44428ab91b0a0a2c68c92a9012206120b9c82f02af505c1454071819e00c404798fd00e22e0c4428d19157236146cf92d917b901c601880cf011e2cec1458d191b8e2ae46c28172806300c45b6404385e625aa018c08f006263f404a87650bd62fc410789690dfe2d6c5aa840b02ae0bc41da847d178e14e45708adf15ce275469189e5126a388c189927f1d1e5bbc1cb8d770366077c021899f12ce01c20abc08f006263f45998cb30a7103ee45880fb305502560b38bd302ee023cc7e80951b3e04e44418abb02ae22c4bca817e82af055c5aa417fa0fa2cea0bbcbd3012a05dc047803131fa055c2eb8885157236140bf8b6116ca05cc145417f8bae2f1c59d888515762ae46948d851b3e2d545d48aab25ae2c7c262821528b505de2eb8157011e00c4c7e80951676367c2f5817702fd05ce6cf92d725521314048990502e505fe4428abb1a522b1449a8ac314d62ae46c28b5b16ce2f045d18b4f17a21b3c05082f11c460ed4bb990b9062606dc8b4891b12be01c40c489a3139105de04798fd110a2ae40ab8b3b02db2d54c078be482af05dc0ab828b0bae0254018817f04ee0034047842d1e9a4734b528c2b10ca30cc61a816d09e612cc9b2833d066e51e4106823d027a36420bfc85f1e9905de0b3828b012a367c047803131fa34644428ab91b0a2f1c96b84c502ee1edc09c8c01064d05de2eb8031011e63f44428ab91b0a346404a8d9f05162f1c5618a6b1576055c27a81af07062cec0bb817e830b367c216833d038a3e3c1d883e914ae16f20bfd2d70d9e29e45e98b6d17ca2f7405088ad10da134c55682f512363d1433f8e1c82ef63f44428ab91b0a367c96b84c52552024426181738436261a0abc16702ae00c404a82a3011e367cc7e8d1911062ae46c2870482af059c047803131fa025415188831572361468c828b1b3e2f1c9548091085a3da2050c1870d0636b204acbf1012a028427a808f006240bc2eb81570422060c0b98b55045206ac20582f120be096c833817f0ea207b40bb4157a05e22a47d0828b31fa34640ab888520be2ae465f8d8511ce183c202820d25a5055e81788a9051606bcc7e8d19110a2aec55c8a07197e361468a946911ce238c6df8fa50c1e303c4a98111123e285402484d90f32292208bd1c103a50446001847f20f1036608683aa819f00c45e340a1811e00c404a8bf102ce40bc45485d7051663f468c8885157232fc6c2864f0d5e3e9442496fd098a133c72f974e812b059c04798fd110a2ae465f8d850229021e2a8880e8063023c35a8031272a053c95e930106ee23fc31685d71ea200bc4208145028236ac145800d1ea2098431e85f7061e1e2c8038257030900c62eb8030806f1edc79f808a80631ad404780310c720a2c01b84b70c0a5bcc04383e1022e5b1c01785fb0b9a07040ab80c901b2579a043c0310c721ad401b84b70c0a396c040828b011e1d3411e801d20b6021c6678465028a07143db903f075e059c8178d1917e22d6c3718110806f059c047828b205e00c435a8d19006e02545f88639082a1b8c05081392f4a2b84691824e81431b8c10d81e503da4094b428eff1572212465f87b50f5e4aac28880a0812b00dc68c808f205e0bbc55c8cbf035100de018803717e23464047828b205e1ad445486e3019e4b145708d23012a04e4127d8fd11050256047821b012a07b61b3835e819f1b8c4548639019e04e4ba681ec819f033c5708d2303ca220cb42833f06bd07963db832706ce1772067c21b05da4c5c30288491cbe14443d740379a320a2c8178031011e2fc41778ab9197e22a437192c5019e00dc09c8110819f0cfc3319024806f003410d821d047a1f6c1df803708520b5a018c03102cd02862028ebe8063023c18e902f051600c40678bf10d8e2b84691832106ce08340f28339066a071c0508d7f059a00f2067c0310c7a346418e86b5011e093c1908ab9197e033c5f8424f85160d9c10681e5066a17ec07292a1022e1dfc127432181165a12067d02f0dc622a431e828b001a0bac95593171612101442487b51ed20cd4aa995b70b66033c3a34031a05e0c74018902f011e195c190882f07ed00c65f8808f00622ae465f86c687ef0fdc5708d2300632cec018888487ef1b045f843f5821a1fe218ec2a311022ae465f8d85022a1bd481742ed8dc622a43338f3725550aceba682399b7606520f6d8fd1dfd06a65f886e32f490456817828b1a322fc495588a90dc64adc20286bf05d5039e2028198813722c45aa408f83da059c08a91e907ea0fdc35e8c370136020c355870b05661a5c1ae80e7012234641518889157236140478d9e81cf0cdc19c843527be06a411c80e685671a8c9a9409b8bae2db408a870b0e02026c0f68167022a47a461b870b1b3e1c04176843f11120c745e38ac3158a24d45358ab91b0a13d42b183b3089a2ea4159865d0d9e1bf221fc327085e04e218ec167022a0ecc38587010c950bb608a870b0e02367c8f486bd186e0ecc0b381ed0546222455c8d850ce6050c5e985f9080a0bb441a86a10e0a3462176c2a311122ae46c28d9f05fa01a437d849305da0c7468c843f066d19ce1ad86728e0347a435e83f711fe) (ReplayFast.packedGroup 6 0x2ae465f8d1d1dce2b1449a8abb13ca332c53c8bd309420a8cb3087ef116a2ea40cc923f28aa1bb42ec852b019e016c43d87511bf60ad415d844b088a0e7c0bd83b301e6052c81340d98062003c0878405081e10340d08fb7110a3d5c55d8ac1157229e46658a1f197e36140f280d9105e08446b39317175205fc4228c03095221d4a0b40d997062e5c38e88b505462f4c25080d904b6098443b88a9189a31ec6e2848d2f6a0a4452d42619dfe16542cf94b684b724ac5198569172e2f4c250871d093a1714a5b84c50476028c31882aa84772e5c58081912f862cea06ccb97116a2ea48bf9455262e5ed44a48a590d3e158c61980d9005d07962028fb71eae2e5c45a88492026079441786db207e359c40783b318662cecb8186511f76115c2a6911700d608ec01e95f3160107965c187ef05462f4c2508597006a37ec54e87512a3e3714148882b093a1462087c031001e06840878885105e084455c88a9197e23940cc8849135d043e0d08b83172e1fbc45a82a303a22f4c55d8ab9158a128453c8ccb197e24d408781e483430d3c1a88345163e2c0459d83e505061ae4b35410f97062f4c5608a1f0b2e21245628935157232fc55d8ccb14f20a8c3f7871d116a096c30381df01a621245628935158224c41568857056a0afc5ee844508860ecc58081a1163e085464a95e5007a184c2158277021d096e5c18bd309420a8c3f788b5033248fca2a80cf0ea22f741148e8d049f397c28c422998de1462108c82f038a189428e8c3283cb239443b8c4d2f6a033a0efc4590ad1034e2508885158a24d455c8cbf157629e401a8dfb153a547c063882b18f6127493440cf97a60a8c5c18dc5091a146c14490ca801f2f94007871d01a6033a0e2c52b11a906de3ea8e9f24260b541df40d396b6059c5f88b6d0daa06ac06988e515c2348c44088850116649419f8c7281a72e0c0b388492e9a034c3db8d470115034eba6885310a2212c424860702ce00c45cb8b5516da1d945ad88b511022aec5608ab9158a279450f8cbf126a3a7c58f834f0ad2116427e849d12a6303c4c68a2f152e1c1c2e28a15088a111c26d82df01a60634416839b07321a243fe83928357059c5b686d517e22d6c0d487b70116373c4728ae11a4622141a288af167506a65d48b6d0daa2fc40b38b5b1102598455c86e3197e23948d488490a32003410d8e5f2aa613146bf86bf0881033e151800f0e3a00c445a816717e22db45c18b55172e2f4c37284a10ea62aec55c8a79197e033c71b8ee7103e214c0ca856909fa5ed470e4195972e059c36382652f6a296a007c00f02cd05fe6019213043605fc7b4418591aa3d5c35d826a81bf52540c8400f801e00c45f8856901be2cec07180e701166494b0e8c0281cf2fc459d80e316da2e0cc7e8885157232fc22c8ac115122aec5f288a701ce2f74b6c8aad1ca62e7c0dd82f50991039e4538c032c3a086c07387b51092239420295d702ff0cd4051823c81cf13ac311870881c72e5c5f288a717a61d4c07340df80622e5c5f288a7188a389c071888115762ae46658a91197e037c6b3881902fe5d345ee91a925f615520bfc3e50062300cb9a96371a1e101447295e9012b2124296400f82ce2fc4007809502fe022cc928185175263f4371964d07210616018809502fe1edc2dd808a82ff00c4007809511022b04544817f030a0626ba6975082ff220455c8abb1a522cec5cb98fd197e22a46c28b6d17062ea40cc8baf093a345498b86e3081a373c282916f12a62c7c021905d02fd061690f81851101061e3fc88c701b1061629580951572361465f8031001e2cec5b68b8317522e5cc7e8baf1a2a146400681af026e140c10d83a511aa579caa983b31ed221cc2608091055a19448bb8c0f00ca247a09bc5190a56389c3fc88c7021a04161d595e70a5e36941b4400f82ce0254713803101c6003c5f840e387ca1edc04599252e6a11540f881210c924772007c09511022b04544800f2e9a038c43b88a7170261045ed40e3ae9a220455c8cbf07ca46a420283ab032a01c61fa8432801f220404a800f243e01c2007cabb199600c45cb85e9001e037e7ab853d03e629b2007c3e51ace1fe48ee800f020a04dcb3e9637091e069c06f40718062220455c8cbf07ca14ac219883b0ff20434b738d0f03fe4ec420283232cc2239403886cd1092567472f85ad06d1025638e8031116a0a8c0b3888115762b046658a8901c60f9404a8f33172e2fc4b47818503920c8c943805b0a7a359c6ce808f86ba023a0c2cdc51705038e5f8921f02ce0a8c4408abb167663f45f88ab9197e34a46658bd301c62e5c073887b1f8a1d4c14a86e31a2a2dac28288df02ff43d461240e785465ef45c18dc506121762071cb3b31fa548c1518881157634a453c80cf16da2e0c5cb8dc509420a4413285770e66296a067c48d172d0256151803111022aec55c8ccb197e02547ab852b172e14f402d80e71f0d02561f2803111aa3674067835d012a0c9435885e900a5033e6ce83e511aa06440478325250e11dc1ad832d0d2502561ae83230a3217740f18142811f6174c7091dc80e3038c0d3403182ce2db40478b3b31fa02540678071096e0204018882f222e0b140e494ae806302540188071019e023c59d8d9f31fa396c0408be516aa2f74178876b155a2aea0bbcc9d16a1))) (q (q (ReplayFast.packedGroup 6 0x24d455d8a79172e31d461280c7080a237406f823b2f7a07ec59d411f801e023c0678849022e2f4c3f7879103ca13346fd8b3b163e076489241178f6e34f409c40d988964fc422340cf97e2059c067800f01b22db4130811f1dce2d5206ccbd316da033c04781bb02722ea44408ab9197e00c45cb888115762ae420a87ef01b25e9437186eb16aa2f742e888570ea2303c5248a2505f247ac48f849b132e045cc5541bb819e2ea400781bb023f2b846918881023e0c9a0ddc849001e06ec51e8326837706ec36a92aa8377023c007852b01b21e4442484150fde2d5436a8881232654dc56286cd056a24d451e8b1f069e14642258e5f043605ec3d782430a2d033e0678166832b303c51289530ea229e48e08a4903a6010c24d89970eee045e2b58548819f033c5b641098aea15dc2f740e98a3a1632069c1bb040d033e04787ef0e3a00c445a8b9717a62ea40678b3b31fa221455d8ab9197e042498b930501a604e45ee80e90ea232f45cf811682132ea44428ab91b0a32fc5e99021021204e40698459032904264428abb0fde1c7445a8109115203a2084cba9110a2ae46c29021197e2aec6948ccb23822ebc0ca8bdd10ae1d440e9894f1292254c524844112e215cc17a8980819f2ea4047800f0212033c98b823915c204e41938d23023f09ac44240cf87ca14ac21980cf204e202408683ae821300c45e98b97011e212406788a902121edc1328138819f10cc41b80ce82132ea44408ab91b0a408465f8abb140e332c53c83e50fde2ebc0ca8bdd10ae1d446078a250212206460b87773002047c2518b1f14de3092084cba90706359c219867b0dc6066414a81090a1506563f7879101a637ec2068198811f003c047819502ce02565f8809517a50afe3db813919260c9a04acb6d16aa02547738ae11a463a3c9ee82bb96020aae0778b1e812b5d34272809485132d6c5f28b3b16aa1d4c17897bc832b2fc4047819502ce5d34130c13904b72db46ef8b54832b059c1308ba900622e5c5b6808f001e1c7445a8be517a62d5436a881f103a0a245f28bd30ea62d545ad88812cc25ef455c86ed0dd60bdc17c8cbf1dce096c0ca429989363042130c08f16b6003c0188b6d17ca2e5c5e98ba916aa1b5413082898f6e0c9c13588851a8e2ae442494a084d72db419f835106be2c02130c75311025984bde8abb15721bb437582f705f229e465f87771dce096e24d88531821023e5f8800f04b600c4047826104d6059c5b68b97167663f40b3813911062ae465f8ac115122aecba68f3317ca2f4c5ee81850d4a229c78691c1173e08846b5840f124909ae018800f04b6023c13083832e9a04e4799816716da2f945e98b3b17ba229cc7e8eff11062aec55c8a791522470465f98ab10da20043ff8b9f0b3509862668327050e059c5b68b9716765a148128abb030b34a453c832717ca2f4c58f88a7103e1d4c0ec91c116961dec8ff806d2b3d023e1f2825b011e20640c2408f97a62f943a9825b001e00c404781390d8a5d345ee80df080a10a421586cb2a26120c01e853b098a172c2dc408f84b6098404787b704cb3084193426187ca061621981851805023e7b3808f17a62f943a9940302cd023e1f28031011d096e5d48bf104b622d4018871d001e076c0b38b3b31fa2e5c5b68167110a2aec6658ab9197e34a45f28bd3114e207c40e91c11ae6098491e873300da1dc418c4261914e387452d86e30955076e1c1826103b6059a0fdc49b0085076e5f88ba92e9a04e47998be517a62f7459d88a7093263f4180952708ce14945498ae105e6076c376855503f64afa130c16717e22db45f28b9717a60a1c59d88a70ea60884c7e88852a4e2aec56282f503da332c6948935160238a4035849b2b3e4b6c02183051836271c938425b82ce096c130843317e204e4159426184b600c47b3881907ca2f4c5ee84670392023e943808f0645096e00782651ace10cc33d816717e22db41f2803104b609ac454803117ca2e5c5e98ba904c2174c3719661155e15c4442426582ce2fc45b6803107ca003c12d826504d710149b689f30d920c8a132c819001e09860188be5172e2f4c5d488a70ea6096c1938b1f11025984731834f15762ae456286ed03ae29e46658cbf126a38dc786923f1ef5096e3ed8c20801f003c0b3423d87ca359c39b85b084533b8422b414b980623547ab86bb03ce3b8a087ca7919962924c238c8081a714ac0a5810f0a6a14bc95d80d3007a0fa408696ec801f003c5f841e587ca1cea007c00f16d901066c2916f0c1e17642e880408387043401741a190c6218429b803d06fe08f40548e1e821f218c430810f02ff14d401e414b8a56043c95d80ce821f218c430803d02260da428e88072a81036637697a281a7305c30640cf84521474619862a801f003c01880d916aa1b54067882f21ba1edc4408abb157234a465f8ee7109220444079703222e072414c81c31c463d5c59d98190a3a300c0cc40cf81b21b545aa800f03a22ae465f8ee71092033c1a78351068a2c7c5808b3b01de0a0c0cc88350a3a203a067c8b500621c7400787ef01b22d5436a88ab17062e5c0e88ab9197e34747738ac5126a2aec4f28a7905462f4c0878607019e077c06940cf9dce22ac5c182a32cc22f4c3f788b5056a0aec921856901ea19642fa80ce821f22ac5c18b9703a2) (ReplayFast.packedGroup 6 0x3c3415e93511ad6384c5d48405181e05e406f89b503722cec23c82b6806f2db401b800317e22f1c36a8063020e2b846918e8f110a2c041a782aa80c7038c01b800300c606ac5708d2303762212071c03700062db45f880e3178e1b540738ab9197e041e674856881cf22040e887b70f91038e5b6806300e32b84691888103a23a3c19381ed1601018e5f88f0b2f4900de001820f006201c4031953f277e038c1dc88cf1866161c11489d7006e039a071c003041e018c9df953f0cf61fe49ab856731fa221455d8ab9197e281c5f89257178d018e0388003041e2fc4018806319c663f45cb80e3178e2cec083867b17a62214561897b157634a46658b6d030a08840778b01222644b2083c00304c6018e0388003006220647b380e300c6162c2df856881c70a1c5cb98fd110a2f4c55d8a7917ca1d4c266848c80e30e0c001820f17e2068408388a900e254fc9df867b025101c60d0810700062fc44548383041e038c33d807119c604a6c7e8885167632cc88690d915721abc5b6806d081e049c5d4407181c63d9c2c58070820f000c1078107021754fc1dc85670ff1041e001820f01c6159c29f8c33119e01c6071867b034200c440c8071005e0a9c619832926ba016c19f90d881c70684001820f0062038c6b388d71866158c5e998fd110a2ae45b68bf116762aec6658071178e2ea4c8b8be50db2229c40f810b1c39038e018881900c601c65f88b3b03b6038a031c0030cdd00661a78d5680231ee442588a90dc6067c26a84d30022647419f8d3101224adc03d8d8905ee0be457089b6802322a455d8ab91522292465f85d111d61044209838e801f1a248a9400797222d1c5c58b110f8e1982001c1670252018c00788b50006001c008830b2e0a050400c8c030296101cab04011800e04a4001800f00c6050400840199352117441c84b52ac100465f88b6d16aa2c7c5ee974d1dce0d3c660876a800f000c0948063001e06b4003882f0a11001e0db8bf116da1b5459d974d16b6239456f8be516aa2f743ac8e90800704a4031800f000620bc0e9823d03be5e6c003964f108a21d2003c1070422001c7be8c02800f30cc1f484b508ae16f4b52400380c6006400180712049000e00c80630252003c0a0800317e25d345f28b1f17ba1f043b58ac115722a2465f86a51e1a07f42028011000d000e00c80630252003c2b4814109ea2fc417e838311525d343038be5163e2f743e0876b1dfe2aec56086e70dd22ab454484ff2c5a394c01a892b1312285c00184d68033018c094800f0ad2050427a80311e8e63f45f88b6d17ca2f7459d8cb3172e22a41108607173e13f422c90fb129224e4077897100322c04442806b15762b0c556897b05ea3fe20a0c7d30f9104a60b3800f00c6060c09481bb31fa00c40a0882f067e06b411889a900561ae42e684b52ac2163493a85512fd60cec26e8e328377059cc7e80dd035a08c44d48839096a0b14342974d04b506b63f0931103e263ec0a28fbd0ff2316a06ec33f0fa629748128231048e26a401580dc830704a4031800f035a20bc083823d163e40941288182835b059c094806331fa01c619f83e51e8e0c94191823100fe07fc0f581ad1942002c038412982ce04a45f8414183760502083c82f0fc23dc4083412983f604dc09441bb905e1f4c4eb9915096a12b4bd394ab0ab904de5b686d5037504a60fd841500c604dc417800f006214ac0e280e9076647a409441418a5620bc07481c50fa6275cc8a98b12f4e050428c85591cba143c1b8874682532db45cb8b550daa2cec442812915760d0c7738d2913ca26620fdc063026e20bc0078211047a077c42481a99ba62ea209bcb6d026e10540d4806283cb393499b41a997522d5436a888503522ae43db8cbf0d863b9c8d488490f5e061e10d8518826f018c0078be51752229c4428ab9197e361409b86e3262e3e943338849098a1f4c3d6413797ca229c0318e27001e14ac09b86c5235210140c38d67038a0f9c61985cd096a085c291858c834300c45cb4137826e0682074c5cd096a03a20efc82f257620447ab85ff290240fa0e9c063105e08f400787d313ae645425a8c33020e29cc2d841bb996606620d0c1c52902275a031c06302cd047e0b0889e811f034c04788630905033e27287b4811f034c3fb929c8023028c03e801080c7033c5b68063069e0d4415d406397a62db45f8800f011e033c15f888300c62ae420a86d5197e34745aa84150062181c3f7871d11062ae465f88e51092034c5ee81df0ea2220c55c8cbf11ca215c56289351576332c53c8b97116a49a46078a4f0ba2292417c891f0936547c9cb82951055034e272852c80c7033c047800f0ad222a415f888300c62ae43738cbf258a300a031c0630062023c067856911522f4c303800f09ea220c77f8abb15822ae43748a79151232fc4728405081a037c4a98b3b1962285408f8bdd0ea235349f48a491dee3aac069411f89ca068429640638062033c00784f51092045c4418ac1157224c465f81df023e2f7442b8c0f12a6253c4c68a1511062ae465f81df15822a2455d8ccb172e15a45e986070e3a0a540e98b1f078206ecbda86890936436403189228377220c5628935157629e45e981bb184a02b4537818d27e9074e49e8883158625ec5cb822101de0064580913f03772f4c3a88883158a)) (q (ReplayFast.packedGroup 6 0x55408d95a307ca16bc7dc87128033036c050800300120064b488d9f1576332c0d08bc70cfa17c42f7805b09260144601401981b60064050c009110a220419f87b731f202841189369135220e4a2440a1835a649200ccac314d62ae46c28abb140e332c00c80030012035c5ad96911b3e037433e85f101422d0c5758b610306183a050c0031b3e006406e8abb199619f42f88ac314d60bf43218ba9158629ac55c8d850d9e4aa4050890322d2258206ec00300125a445e3401981b600240188b5f1726037400c8ec7162206b45ba40dd80060024b488031171e367c5c586cf01ae2d1c06d8b932d4e2d7c5ca8b5b15762b0455c8ac3140e29245448d8514d6450c17c82f72f8e4b5c0d684d31622246c1a787c12c5a47ac0c0926d1f52052206bc0032d2200c41f2842d009a47346a280d706661b2410594eb05963c7c4ba833c81b7000c00496911b3e1e44a7881a100ba036c442888101ba022a06dcabb15722b0c6658a071b0a29ac5e3867d01b62bac5b0860f0e4e054403440db9996281c059c64301332ea4034c67d0bde17c436792d72552523c481931d09ee026202ec35b17e901469d897072ac1002602e8051000601a46cf80b30342042c55d8ccb0be2016c06d8f390326002446388c5106e305c19283292cfa0d6c9ef8c532592047451b40db8252068400180b300d20144085871b029604e406d41838e4e197c4818d2c81b72b0c5358b6d1e162ea413e872702f6036a0a5c05d00063574001871b00ba367c018885f02aa17a44638837182e09e440b849100ae58e4ae68eb482930edc70e412980a22f1a059c1a1000601444478d9e80d30144001803100ba2f4c5f28b9702162db45ad8d9f15761d4c5248ccb052a2b0c5358a9115720bf40348b550ba20be45e3867d0c860e4c2a18541097e247c5178c0f04be200442780b317ba53c4739405d800600c41f2842d009a0642028c00311fe11440019353103223fc018956300a22d6c5aa837700ba2f4a052c37706ca029202ec849172e042c55d8ab91b3e332c2e88a7917ca1d4c12e8a49091a008c34482f9087e17c402e8e6300b662a4580410b83a210fc4404051a6a623fc6cf83e511a23d5c14e950f26da0ebc21885bd00a1031e6659145199617bc24d91c120ea031a071c6d311522aec55c8ac301c2332c5038cbf292629ac07185ef0cb651a487d847b2055039e55d8f811571038e347856c81bf281c456865b018e150c0218982818f332c06340d38a7e2352067ca7910da332c3a991c114920bd48ff85f30612594a031c753103e018a063ca070be2048c32f40b3958629ac55d8ccb0cfa4354c1340718bba1462031c1d70ef1000e0018166806f300c10d8e5f019e1ebc31195cd0285000e01b8003041e2fc40188063105e040c65191e7119a63f40a487b700e221240638b651652194c0858b4307f202cc1528488818f000c107803700c601c442491e70f6e040cc7e8883157232fc5f88bc70ca63b9c0734071905e233465181491022203c14d8f6480c72db403180370fde000c5f88031116a034cc7e80c7178e04e44418abb14f22b1449a8ac314d62ae465f8ac1151234a45cb8bd317ba2cec3a88a8300e2181c06f8eff265262340d8887918f654944a590cb134a48ac10340df8ea232f46948ccb14f21b7406f887918f627641e49525184a432c5098ef72a3d037e3a88cbd1a52332c53c91c111ca2e7c8c08479322e41348de40718ea22e5c4418ab9197e2b045448f0b17526234c148070818f034c0018bf100c62cec0188b97006e63f45e3813911062aec5628935157232fc1078bd317ba4d4406397cf16aa13a42b3853f1866437a063c85710aa1b7c46d88e1238235dc063911a80e34d444418ac314d62ae46c28cbf157634a46658a791e162ea47079329209a037c43c9525270a01c206fce130329034e0318139006e000c1078bf10062037c5cb934d0cf60dac4408ab9158632fc535910101a5018e01b8003041e2fc401880df00c6040c8f387b70fa61f5482f80e310923c14073c10b16a9038e4178811101e29ccb81911680c7018c5b640d391022aec503934d06d6034c33d8e1326f21b4c4dc865f046a1412069d34d0ace14fca6840719c621caa031c07101be00c45cb8bd3006e000c5f888b500c6034c0738abb1996038c26683271e0a15a2069cbf1172e1fbc1078f0b1752238c474887710f20dac20298fd167622143f9932d157602446658d29067a413446f8215219648ac58f406381be00c45cb884900c6039c55d8ccb01a6038e933856880c7212406f8031172e00dc3f78003041e2fc445a8f0b1752464c5aa80e31102018c5608ab91586206416489311b0a29ac671860b265263f426290cb0f6a0a4414681fd042a08bc58f40e38f6e351c193406390922e5c5e9879111022aec5608ab9158629e466589311b0a29ac826860b20424ca426287b50f5a07f410a8b1f02860d3c27a92cf184a284c26c915118a100de0b38b6d006e038c0318bdd1102221400c98c331fa06b458f40e396da2ae465f806300062fc401b974d041e3b9c07180de820f22a44e140e397ca2f745aa98310215037e0018bc680c700dc09c888116da000c5f8803700625d3455c8cbf1dce04e455d8a79158a24d45608a89152234a47998bc7172e2f945e986a516aa2f7445397dd1efe) (q (ReplayFast.packedGroup 6 0x2aec55c8ac314f234a465f8d8514d627aca3488e71a5e36fc4f84041800602cc1b1807717a6003c5e38221008203bc0678ba9178e39cc5f28753114e2cec979821516aa0a2474487b7183213149ba40419676000c059836300ee2f4c0078bc701de39cc5d4804102722f744408751026a2aea020c36317a64bcc1978b5505462e0c16c88ab11022e5cb308ab91a2a010449740b397a6000c58080c713f60d6403b80b3163e27cc1a980dd16aa22ac06b90c517c9035e063800313f602cc4f980dd16aa22ac193835900ee0fbc0078bd301f62f743a897bc8167000c06389fb298e003c5e3822103c602cc09480cf8272052444040b38006031c4fd81e306b201dca638bd301b602cc09c8bdd16aa22043a888ab2185031e0078b0117a62f1c0018439116a2cec70d834b15762ae453c8ccb1a5232fc6c280d7064e2c7cb75905f03b227ac0638be5019e04545cb40cf9c362aec6658159019d031e03d80c72131035e5808b3b1c362ae45e9800306c201dc06b8be5114e42fa0a4cbe5114e2ae465f8ac115122aec5488bd302725d345ee86a5020e46a43339429057a05840bc81b91249035e001836100ee2c0459d8e1b15762f4c06b813917ba1d4409ace912f7a2d54454807a81af000c1b08b011c362aec6658bd3065e035c5c18959172d04a661087b725e6574cae694fb042a2d6c202977f09ce330c3da4087800627eca6383ef001e59f46f68c17204e021c4f9812903ce20542be9742825327cc38c81f7005a20542df8520823b0b447af942e81bf037c081d1710495021e00183ef2cfa409c60b89fb298e003cc1f809d0506078c0e8853f0afa1c6455c88a9010e32fca6d8849253e193a07dc35901be45c427c96512b71037e4f99441087a314a01bcc03006e04d48a540dd8006105c92540b38006105c14b80b281b7574cae6890908422b2a06bc00306c2000c10a8909199e0a2a063c003082e0f7c05acf7d051502ce0018c151f6e638443540a58a9e0262050d2d113e101ee03d809980060f7c2e3902680f7000c2b3853f182e00bc137863680db4a6c58f405197ca2f745aa8b3b163e0bc484d82e8801f000c530807b17e22f4c04c800f17ca229c0288b3b00da0d2c84d80ef1601026603d8bf10132003c028974d1e6604e40018bd317522cec5ee8be5114e01b419f909b069601dc580914f1706191c154861e81332fc40018abf013201440078003121a2f4c59d80a521360d2c89b8f572a5a2c0204cc07b0131026e5d486e3035253fc1c887f3058216840ae8dfa81332f4c05088a9001e0144036c003172e2cec5f287530136026433d806d00ee0d8c1b08b01064e3a4a050c07b17a602842958051001e0296001890d067e147c5cb8b3b17ca05b484d834b0ea629dc51a8215160202941518b8309420c32052c003121a1f6c240801b0c3e094c42040a197a60144007852b172e2cec04d807b17c9026e001890d114e1d4c04c806d00ee0bc41b08b55064e326458f83df1576076446b8a79300d02661518b83110e12840878aba80f72afc001406d914e43143a98b1f0ee6016c0358b0103463012028c003002314544fd400f800629842eb80031066003c799902f121a1ad4a268bf117a62f945aa8ba900222f72007c00f205e000c419890d0d6a51345ad8bf117a62f945aa8ba916761d4c17886e300f627040488ab92bc2426c64c403197e22f945d48b83048a2f7200cc32717a62f9458f87530eee3164898400f80061ad473640098af61572001c16716da00240018b3b31fa01444428abb1a52332c00c800f1b3e0684824867d0bde124c03687ef222e0724711803080db000c00498fd110a2aec6cf806d0032262c5ee406d8012000c59d98fd00a2221455d8ccb0032367c17881a1209219f42f7849300da00c6001800f0012367c0188b5517ca2c04216882f222e48c43c380b51ebe3c9c19e80a30bd101b60018009167601446cf98fd0032221455d8ac115122b0c53581a12b2e0c1c3218ccb0cfa412417982f505e221ec562893501be1b343f78bdd16aa2c0473995a3084e2124c928b83197a0ac4264405196da2f1c001801900122cecc7e800f0eca367c45a88ff1c4e59641bb862d01360ecc4248b5505e206845ee8be50eb25dcc4df89cd0bbe28d44e88a9513ce01b418880fb072a0a44084827280332db400194f11b3e0024c7e88851576332c0d08ac314d62ae46c28a070f2202cc5e380a50005003e0b38b6d17a6068400c800931fa02640018b3b1b3e22d44428abb19960a540078ac314d634a409c8bc70cfa565c321910d0bde306c71180a1018e237c02888772196398a063cccb0cfa17bc24d8295001e281c43c8043018e260c51386d102dd0286665800f115a033a04cc1a10006002400c98fd013101464428abb1996003c53c805123825ef417a91ff078d02665b688851576332c5618a6b1572281c6c287911b3e2f1c32194f10131014643d8885157634a4665829511be47043aa804d9b9a0c543b4876e8033059c001800931fa029409c88870006002459d862d029e2d5417880a51e662d6c861400982ce000c6cf803100125a4400c882f02061aa42f4871b00a2014c93a804d07ae05f40508783096a47a430140a19c0243b4248827900ae2044477833c809b0f940268ea080a74c440f880f900a50146354871b10be) (ReplayFast.packedGroup 6 0x272c5058b1f000b0764c0982e3045e082400285cf0eae403c252877a81a704ac4424073802601ca063ccbf012e34ec98b4073958625ec55c8cbf184a251c4c7896301ba01ca04bc0111b0a32fc95593171b7e45fc1608dfa8037006c0b3404d802237d200dcb9717a6025c09c801b167601d402680c71b3e1a1c6e08011027233e48e091c30de62f1a063c34b21360d1409c8bc717e22c04440826901de2ea2026cb3b0272013204bcb9717a62cec03a809731fa426c9798b5500022aec06781d0812f000c03a801b1676031c4428abb2b562db467c850c80372e5c5e9801b012e04e40698d9f167663f44418abb19f201d46c18b6c81a704e459d98fd11062aec5608ab91a462a2465f8075002233e48e18b6d17e22f74c0187511ad660b204bc01b167663f403a8097064e0a8c5b683cb03da0044580806b159e1dc472a4097b1fa0132032c5191efa09dc21e95e680372f4c00d80d300ca2cea00dc0d31676006c06b8bd28037034c09c8b3b21360d2c5808647034603bc04b94c300363cd4048805b053e369c26284930a62172c2e6803d09a200bc0a28d7881af04e406b40e380220e22069c0d317a50376008818e81a7034c59d80c721364bcc1518881157601d406dc00116a9035e026807481a72cec06780c717a5033e20d909a818f2cec4428abb00ea01340008327017f4bcc5aa407580062fba026c8851576332c6948cf925c201d443d804c81730044348830305fe24cc2f84075802201d4442404d8eae1d54598804c8167024494540a58022215cc2240999ca6390c95f82bd23d5022600886ed2cc205747b0407b80224704a028cf92386600c0008a070dc6376c9558e1d176641e448d847f2931019e00887b911022b045448ab9197e50146b58abb19f2470c6c28d292f7a47046df82f523d62ecc308834d1db207641a4806680ef00444408abb19964f0c55c8d851dba133c5608a891a5233e46c9834b2f86024c24a891b0b8638742808e0480cb257403d80650ea200444ae8075110101960088b7f094222046c980f50bb22aec34c806519f201dc91080be80f7000c5c3908d17c21d4403b8abb089d01de008810e80eb2aec8e0801111022aec67c91c31b265ef417a91ff30b24e42028c051110101a600888851572361465f8dbf03e901562d4863b09da093a028c241157500460018162801f066c21084728007059c0018051001e2984008400f80a2000c007940f0492367c02a81470b7d0156001800f00a20d640018c8b281e0df41134051801e01dc034807500a2000c530890108460c5c47a958923ce17940be4051801e01d403480031202367c745805500a101d6007800300ee298403a4069801e000c03b8a6111822cec4808d9f268202e4490842300ea0c5c0a6816b01fa0d8c5e3909b0f22221455d8ab91586332c5038d8514d62e5c03497e680ef0224001800f120201ec02a807700a2367a044c07700f604f4001800f1daa240421188f50b6e212459d909b064e367c35b8f39319651b424f8c99003a08145608a8901320224a3f84c527c22a32044cbc11722022457d409997862e4c57e80898cfa3a4a03dc003001e3b54480842311ea16dc59d807721360d049a080b925ca00f430481711932117c55c816d17a501de001800f00ea411c044407580063b54480842311ea16dc03a80772b1221c4b1f833105ca61847538c5680ef000c480836108463b5447a85b71e72182419b407580060d8476a80b9042a1ec2007c00f17e101069b398da801f003c001804100f601d41f78c37298e27ec4d4805b03d620e438c84af0f0e1edc0698b9713722f1a03ac07b0082003c001807506c62f1c03b809917ca02945c280ef17ba39cc822409981325bac001882f02be02cc11f88c905ce078428c40b3800620bc0af8099207e336c1f884530a3a5f8a04cc82f0006026411f853f018d021e78582d880eb01ec020800f000622a40438bc716762e5c369867d00ea2f941b18077208a2f740598b1f2dd640cc1ef80e681671d946e781b711c6310c5d44075801e2f1c0438b970cfa2cec03d804100061fbc41780e3110240cc58f8075170a649203ac00307161f8400d8f3f0f0e01d425697ea810f22a403d8041001e000c5e38b3b0da602cc84d96eb010e0b6494f80812e9a1a9a059c00300f6003c5e386d30082396c16c407b8082000c03d89fb03d614645808041000601ec53f8b1f06a6531c02d800f178e565c61b8b9680f7010400780b300f6029605296ea80f7033c059800f16022cec70d8ab9197e010403d8be51b9e229c47185691e15033e81780b3801e2f1c5808b3b1c362b0c4bd8ab9197e2aec665834b0082000c21c88a90da6412467488e328d22e5c0438be5020e373c4288081163e417c5c193cf13e102960018a53021a1fe42a9826280f701ec0018361014a1f84c8a81ef047e02ca052c82f0006057c00f80a5207e08fc29f989103de03e425d40a58006336c1f884630c8a147488f97a70499021e0018087096230dc3db96eb014a05cc4248652818f158429385c081670fcc81f4087905e000ca2b838718d901060018bd301660d8c03b804107de27ec0438ded03922f945cb88a70ea637145c1809d064e5ef2020c00301662f4c0078bc7087222d459d8041064e2c7cb75905f213607641ef929f09e244c47398ba902f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4ddc0b781f703de15dc01a8a55139604c4096831305c20bcc17a87c10131077e5ae826316d501de0ef807684cb008c55d426184c25a3212ecb11172a1f0412e42638f7e1d64103811e84c31efc587425f8d0e071211dcdb51c3a1a2c08740e18d022b0c5358ab9197e348c369815903ae03840b18dfb04760d1a033cb4700ce09a45a4412b957633e40958f8a84bb220c5608ab9151232fc117425b957232fc369868119d2075c11a411fa57e3dfc08f8e4284ab20646ca4253882e0ea2128c84902a90446021816680230044088400380060044326424f80221692126c0111ae109260088544848f00446ed4245802217f211fc0112cc1011e00180468097000c025406f800601ba030c00300c1017e001805e847b004417541018022040211dc0111289038600880e0847300441de423580220fea117c0110c2d049e00881268457000cb94422980223cba113c0111b95085e0088dbc842300442e8420f80223bd2105c0112ff90826001866a840f00446b541ff802236fa0fdc00329f907de0088b9e83eb0044ba441ef80222eba0f4c011218907860088bb483bf00443ae41db80225ef20ecc01119f9075e008946883a7000c83541c5802238620dfc0031f9d06f600885548377000c61741b9800640020dbc00304cd06c600893d4835b00441e941ab800651ea0d4c0110ccd0686001965c833f000cad5419b80065a020cac011037d064e0088efe83230044b45418f800639420c6c0032d8506160088e888307000c200418180060dd20adc01102b505e6008907882e700449e34171802234520b7c011258d05b60088ace82d700446094169802212620b1c011220105860088c4282bf00444e0415d802234ba0acc01111c5055600888e482a7000c11541518022197a0a7c01111cd053600181e88297000c5b84149800606f20a3c003160905160018be0827b000c5e5413580062fda094c003170d048e0018bac8237000c1ff411780062f5a08ac0031079043e00888b8820f004445d40d980062c8a033c00316b1010e0218bd28047004467c850d1fc615dc0008a071a522ae45628d23197e361449a9335258e2ebc5cf8c0f129e28945268a4f131a20a401193f505221a740c68a0d0a15010e0028bdd00062fbc3dc804311062aec0338b3b1b3e041c5e380111b3e1ee44418abb19f21d445608a890d0203647c5972d117a04ac1d98ba90ff62124615873127d1041e67c8ff11f16141c5e240d98022209434a8ef480870044002801b00ce367c59d8bdd0f72041c4418abb14f233e469480751bb6470c5b6839d1826269441289470086036468c404387961ee40ec917904aa0c4431c8043092e2e0a083c00517ba2b5403a8067120e13bc0018b3b0002011c5aa407ba05e004409c87511ad601ec68c40d980221ee44418ac115122aec3a891c11492010c2698cbb1c0a081a052c0110f72220c55c8cbf15822a240528abb30061d4453c8cf901fe2b1449a810702a6103c9ea8c2301b1041e00887b90ea235ac05280e3006a0f3c4e5984f19f903fe008882711760a3c3bc40d380221ee44418ab9197e2b045448abb01a60f144ab40d3802233e4c2187b90ea235acc018bb320864b2a033cbf10036001403a8b3b17ba34643a8806680f700443a88a4905ea01ea050c0a12555029e00882f91b7e47ac4958c0f1f4a28b448f8549090900165e980051b3e01d407f80a7178e53741518bc71b3e3fc4412876710be045c0698ba8814f03fc0538075000a2cec6cf8883157633e40008b55178e1a0428692f316d903fe00180a700ea001459d8d9f003603fc3db82a3020e043c212885f2a9618542b287ad2c0a00e40b484df071a157456e410f8006011c5aa816d0ba9041e0018d9f10323fc408d842510be552c30a94ab0aca1eb4b02816909be0e342ae40ff80222cec4418abb19f200042838be516aa109442f8b6d1826206497396052b45029e193801101fe01d40028b3b1b3e220c55d8a7919f2000458f8b55178e5d7c3408f8b17ca33f440c885f0766029c6a240ff864e004403a80051676220c55d8cf90002141c07f8c1317ca10945b640ff800620647f8842510be2d549188811014e01841d08d4481f74bcc5a440f98b5258f205fc8851576000405f4005803640bc5e98bf1110a01d40028b3b15762ae46918cf9000232fc6c280f90022470c6ed8b5516da0f2c7f1910908b25b2440c8825080a10349738c25181e08542c786e7067a00f447180a90b421d8207cc07516762aec00080bf000903d65d480d78022361465f86e3262e34546df94691bf500160028bd2818f361465f80c70cba4aaa002cbf11676006c06b8075064e0012073c45909fa34ec2068fe0800b1e442f58b1f00223bd43468883157629e43458cf92386251c505894b139626946098ab9197e2b044988d290009035e59d801b0bd6035c03a832700222094413879111062aec55c8ac51a4633e46948a07000232fc49a8ddb1296309470e89cb131e25fc07383cb2212143422c840d0d02303c3738eff0b3a03d4170818d22ca03fc33240f580223a0c091866481cf0044413882511062aec67c8ddb128e282c4a589cb134a2ae465f8ac1126234a453c80051619035e193801108722cec3c8801b0bd6220c55d8ac1157229e467c8d29126232fc03a8ddb104e20944a58947134a) (ReplayFast.packedGroup 6 0x325c59d9705253e2c042b4826b255900060008074809f3e2c0878687171d000603680011676012c03d804f2106367c00288850eca01da03dc00129e2012a03bcabb19f2091c5618a6b178e2e0c7858ba9098e3e2c8588273266501b602580011676108c03693b3213501b6025800129e2013c59d8d9f110a2aec78582d90309013e0008b3b1b3e012cabc909b000a020444281851575000659d800121062f1c000804b21360854067804f00da22043db93b680db012c00080cf009e021c5f8400196762f1c03b804b17e2013c002888515760004036801d158625ec55c8cbf1582287c21c825b00f6022c5808b83163e3c2c5d48013029e075c265917d13e101ee21c80810fa606841028131231d01de02788851576000455c8d8500962fc41b18077169a2e846a48e210122086c95b851880ef012c5f8814d009e0014442807700f6021e0568439010e054203dc363087202043e981a1082e352421b96510bba5fac07e84ad01a20334722920c80ef013c4428bf11576012c002800100db4bcc74f80fb169a21247df404f809e417c03b909b303601b203bc88500962fc43c88439178e03842b4404f8096013c19f92f3099a31cc5aa82a31102035455d404f8096325c002404b80ea013c21c8bdd167601dc84d876b163e05840218ac115720e0c5448cbf1b0a01ec58080891752012c5f8822f02de2f9406180a110ae4c5a061cba917ba013c0258bf102de105c21c93b5018614647be901304ee0f740d240c387060ab436d89f104a102265ee8b3b00ee426c3b58abb0bae2e5c131856880f72f7459d807721361dac55c8cbf15822a240b083831576010c58f804f0872068c03d8089172e098c6cf8bf1045e2f9427883dd07b647dc319408997522f7459d909b0ed62ae465f8043009e40bc0258bf105161b8c11e407b967601dc94f816080ef2cec5ee804f087201dc1a58b0100f62874c928b8311022aec5608ab900022a2465f8d8516aa012c94f8bf1175205bc9e8811f02c62f9203dcb3b17ba013c00d813911022f4c55d8ac11572141c5448cbf1b0a2f9435b807b17e101de1108b3b17ba013c38e8439008622143b28abb15822ae45618ccb19f200045448cbf12f62d540448b0102ee2e5c0358263035a367c5f88569175205bc5e68e290322030c3df84cf00ed030e253827f141e030c4ca80dc8323134c92c80910a320834c3941779676221455d800116aa010c027817717e2012e35b804a82ef022458088851572361465f8b3b157600045ee84390bae2ea40b7902f0142215c6e940899676221455d800116aa013c05681a306f202245f88d9f120e1074120846f08e62e5c1ed82e52c0a37620b1c3790c5247dc1ee85c6811302b459d8885157600045aa8ab9197e2b045448a1f008608845ee804f0e3a4a7c50e8ba9324a2e0c0b790970112496437b809110ae3604c3940f38dda104c1a1404f80ea013c0b18b3b02ee2f1c0368d9f0d0206444428abb19f2281c28983b31b3e1a040b08ba91a8a03cc126419180da367c5ee876b1576175c0c2c263172d05de59d804f2106058c211836128262cec6cf88851576098c1458b9682c72cec027908317e2013c21c8bc71602386c595825b15722d5465f85691e1608f428c404f809e01d205cc5c1005d013e02780b902c6108c1b18047253e50c438d8fe5043e30ac8094163809e2cec0b0cbdd16aa2c7c3e086748173013c05c8111a1362cea05ccbc717e202e494f8885015a10e40888151957232fc0cf8f0b0471044694f8885015a10e4127804f110a2ae465f804317ba2c7c78587c10352064c42481c281732fc402796ea80f32cac5aa404f86f201e46cf8b3b0846504c05c804f008e51dc43e8fe52fd630ac01e88fb0aae1b3440788190516006c5cb88312fca03cc1858687021e2b345008150809f01d40888161009e2f1a0b0d92502ee2202027c6810eca013c5cb8b5500023b248ce8a4314ce2b4c51c81cb1751044609c80da8173108c2f0985680f32cec5e3807502c64a7c1c1811100f22fc40568439017264944408ab9049e0a1c65f88492e9a06440e182c1172e1a4411a40b98eca10e40278b9701720a0c4408bdd0d223c2c5d481611e461e5c3c9818482c704445f880ad01de08cc0278163178d08cec9288811576000413e8b5082c72e5c5aa8691000249f45218a6715be2b4c0b19245032228e420891450de1036e06d888082232fc421c801b178e04e44408abb00ea000412d902e80f32fc4088823300f24a7c4428ab9197e09be78581a880f301e403a423382222fc421c807500f20e0c94f888504de0a1c4248bc7038608cc5cb4287957232fc785815884df096c5e341c3882e3db413781c3106215bc25c851d0af216320e1c1c32fc90a0e1348ba8846750ac348881912a208ca03cc079324a220c06dc0db157501e621c87e100f203bc44281a1957600040338b4c82530684091814525ea04a213ecb492f524bd45a242798d022e3a139c6cf06ad05de55d8ab9000236140bb8b4c84d71a1c631426788564ba2119ce070a2507560ea831884074dcc009820304661e8a063c0c726ee08ea131cccb0e5e4a020b5c8851982056208cc687179a2214a7f816915760464c384131896a12b4aa397e504a60434bc38598825b0f2c55d8ac115722b1467c8d29151232fc49a816b0a1a)) (q (ReplayFast.packedGroup 6 0x2f946d196ab02f621240608a7d00262c7a0b5c16f018e0014000814f120e354c067816b1c2105be002816f018d03c6000863d01060dbc0d180f114ea00820b7c0010272241c1ac8423288a354c277853308e607f4048819b1e663244236817b18ee2f745e98b0102d62e0c4438abb15822b0c53c8a8912f6547c3d084fb018105ae35985cd0c7218843a24163910633ecc5740c780ea00146cf8bc70d02031c0b1416996aa11c45b641638b262212063c163000a05a44428abb157236145e38cf9199600046cf83591aa6023404880c682d32f1c00280011b3e354c04885d7110a2ae46c2846082c7001409c888302c32aec55c8cf91b0a05460008d5301222f1c0118d9f1f164aa40228ba8829f000425b80830c8218141458e0d26ae4ec208cc0011b3e354c08c8091178e031e0008cb725520ecc0638b8a8277511409d8d52825b00046cf94451aa63f94096813b009e20647f8871b1856127cc1d81b6827700040418df72dc5005e00b8c3e826301445cb412d8e1a000208fc6872b663a3a08cc2cf000104460ce800081fb03f41228b4681fb083c9d581d281f72aec67c804e810f008c5a780ff07a900160028074806301f469c400597e22f7400280870eca03a45aa803116d903a600087b70f8222bc58f40d7afe21d2a05ec409271d02a64a49545045100c620580bc800b01d45f8800501ae02a45aa808700622f745d48119172d00c600083591d2e404470884b901c25d3407486d7006103a672d86391a3200748f686e30f6e064a070c001097220c470640398a5200ac01c40058002021c1ac902f000a0fb4b3e943f0a310016000808716aa02a406b8e110a520014c92888315822a2404c8039819a147401c91f72dc900e601c852f279a0da204cd92503110016294902f000a1734ba68099103215fc07086cd02d503860008369018a63849b883b302d9026600085cd096a001429495610b1a148c2a584f301c2116c3db8cb3007e5d34b228413110a2b045448ba917ba2c7c5f291a50131038600081f10c35036e0008cf50f1a07c40be40d78872221469180d700d701ac5e340d7800202a44428ab9197e05340438359019e384413791f7019a147440795612b6a5e6c7f785872d6a0da2054c08701521edc000835931f2300a054c001010e220c55c8cbf0bae15a4054835926160356000959b01de11d2054c14d01a610140008359019e384401688591c12339c054939b294607c4a6040d399d22f1a068d2830766031a067c00106b200a41f6813f31f6585a066c02d23ee1474a6d406b804601aa063c89126e102f6441847115762ae456280bd19f232fc49a93ab257e4e5c2bb933281870eec441847101422aec55c80bd12ee33e465f984327564aac4128a54817b102c0d840a784221ee43a88a8930520be40ff8c7513de026414c80a6810f01d45e98bdd17e21ee44418abb14f21d4467c80ff157232fc5608a8916aa021ca0280bd172e2ea403480bf8d360f1428940bd81a640ba05cc02325060abc9404087810e01d2050c3bb110611c455d8ab9158a06c434c8cf9197e24d4c2191931dce01342d18444810f021c5e9408988d217b4971408797ba2fc45aa80d30ad101e68c88bd280ef0f140ec406b8d020962021c001023a1a5a011c2fd0003059c59d807500f201dc043806b000263f402180230102022403c8077000263f4011879117522e0c44281c515762ae43468cf9018e035a044c5d700f2021c03b406b800263f4021806b17e101e66cf8bf1205e15a403b83cb000263f45cb8ba9110a08dc21d81c502da2aec55c8ac51a461a6c6948cbf02e224d4884804d305a1034044402382ce01d403c80770046367c59d808784be2e5a03cc0750046000459d98fd008601ae03c8001008e10b46cf85db05163d347be96a510ca06fc09d855d0171008e0b38bf100ea0004c7e80231676021c035871d00022f745b68b9717520f2c0b48885179a07140b68abb15722b14691869b1a5232fc49a982d03de07dc044c2290522253c4cd939e810f22140008b6d00462e5c55d8cf91b0615a2011c075167617ac035871d0bae008c03b800131fa010c3b28bdd17522c7c3b582650f82212c29286e30259008e2eb800131fa010c3b285eb00d61c7472d9925110601dc55d8ac115122f745d480231706212c1d3407780022db2035c167000263f45f8888500ea2aec67c8b3b00d601dc5f88bc717520004c7e8885157232fc36c97a5047a0a2a03bc5d717e201d459d800131fa221455d8cf900d700045e38b6d24f62e5a025c8310a3a1892002c529106203a2000c167000a00041a0804a800b01d40028b3a803714bc2e580c4800b006c00280010096033c84d92f32106068c03b82a301b5006e5f88b3b00d6001400d80871e5a10e44428ab900f7361465f8ba91602066437192d102e201ea035c01b010e5bac8178885158625ec55c8cbf157634a402580010e3a10e45808b1f172e01ac5e68bfd082e0224612898f01ba02f40488f690a3102261e881d4810f2fc4043801b000a2ea4b8286e306c639e46a4408797e2006c02596eb06c6061c710407b83ae27c200dc01b167501de3ea92f3042a3a7c1bd8bff2be6421c3568487229600f410481831af1006e05f804a800b0014088804b192e175c00d4033a30600ca036cc97028211d2002c04b000a) (q (ReplayFast.packedGroup 6 0x2aec67c8037020e0ecc9b88001010a02bc25c8e10806f00dc00283410002008c00c80370156001400395190116221c817871d0bd610e43c880c300d62fc45aa8b8317ca2c7c580882300e61a3403b40c38fde2ae42eb804e815f383400040ab80020dbc74e4037800240bc00380192a32022c4418ac312f62aec67c8439006e083c7c581070d1a1a2c58b8b4d16f60ecc1e18929132202ac9d8828a8157000402d808315f208042344037804600dc02c800480d720845f24037800240bc00395190116220c21c80c0803720644bc401980363fc400382a311062aec67c9867003601ac00382a311062aec67c8ab902c629e421c803707863fc4665820f02660064110808f80460a8c7f88bd3172e2e0c9e1808e80d7000400382a30036220c55d8a7902c60ecc00285d72d120d64035866326e2574caf096e1084252fa04bc0af1fed021e69d815480d700046f6800119da0d64b4d93710392016c035938b16fa2c644a18afa80d72e0457f8943163900de7f88217020e04cc5a98b4f0ea6146c043401b800e001401b82a311062aec67c801b00460164c33401b97e2001c01b801b000a0a8c4418abb19f230fc3438b970bae2ae43f787911706025c5d44037800e02ac0a18037000a01ac42f87af22c65652035c007006e0a8c00288831572006c3f7806a815700dc003800500361fbc3c880ab013610945c1809501ee2e5a055d519000100de002800106b200da050cb9d015e2b6204ac68704f1006e6cf801b205e2d545f8800705462f4c5cb8b6d0daa028200dc007000a006c0a180de8037000400382a311062aec67c801b1032041c1d9800506da546410981a0811f12842c8401b830e0012003c0050036001c040808f045a367a047c005000e020400d80ab110a2aec55c8cf9197e30fc0c18005000e006c4428ab9197e025455d8cf917e230fc5aa97cf0d9a19ec3e9808f018606ec1b440c3800220640dc8789096a12b40f981eb0b0600ba04ac01b012a04dc055c0050282001a04ac005000e00043e98519043607aca5a8fc10bcd001e000801b012a3fc4003843f30da220a04ac0230002001400d800729e2217c6cf8059087e220c55d8cf9020e005c1d9961501fa000442f828b1bda397c05584e3310d023e00d986d1109001e00d8005022a030c0478ff1012a05dc1938007041d023e0618115003600140bb832711062aec55c8cf9197e30fc00b808f0305030e0028177064e15a45aa801b17e22f4c5b68ba90daa030a08ac01b000a40bc0bb8327017b1be4441406b8f22013e07a8bf0803700040358005003602043e985a70046000402c8359084656c49af95b91b3e221455d8cf9020e013c1d9890708d901ae002801b004600046cf8059087e01ac05e80fa80d7000458494448037001408a808100d6006c40c8885157633e40bdc2c7021d0456002801b00d6206420d8327041e1a1c5cb8189031901ae00d800500d605ec08a406b800a01ac0bdc7d301bf00041ac807080d7000400d800510320d6420d832711062aec67c8107076601ac2b486550a3101ae000835901be0c8a00dc001000a0d640c88001000a01ac00d8885157633e455c83591fe2085cc57813302ee05ec1e18019963e2f4c5cb8be5003207a410882f923fd05de3ed81768037006c0c641a1800214640f1931e80d7001421c806b030d06463e982b913ad01ae4428d230fde00143c8806b011e026e04d8bf0830f00042d49171030e21620c6c001000a0d642eb865505150306691806b80d62fc200dc001000a0dbc04e8103031203040c683271fe2006c163820e831b00043e989d7166e1e2200dc001000a0dbc0818189013a0c9c7f8820f0cf6006c0cf40c1800a02b44428abb018216a20c4c00106de040c2718fe5013a0204b448697064e0ecc1f593df22b6058a0c2c00129ce1aac017418383a61a1c5ce8b472eba2e2a003c1d30d0e001c5ce417b80022d4c5858b4f0f8e5fd207dc0fb110905de6108000800b001403a416f863e0002063cd9f002702b4098400f800203bc0be819c800b003c00980051b3e031c08fcb5516da2e5c08f8b00818f004c0028d9f015a221455d80c184822e5a007c0c1000a003cc928887157236140008bdd1706031c5d498c71db9031e00083590119003e00280c7002603040b78001120e0d6421194451aa6033c299808d273638446d1800f03e23d7c25a94bf00760b4c279873511f105be002816b018d030600980051b3e04e406081cd110505ae00081a306de241c21185331b45030609c8013018e001405ec001120e367c1ac84230d6e14cc0cd846d07662e5c3438ed1110d004e00080c1018e3a5c002801302d664944418ac5126a2ae46c28ac11512287c4988abb19f21c746cf8bdd16aa2db45808b8307764eac05e88190bae2ea426786e104062c7c0f8931101e209b20b5c001018212dc72d801317ba2d545b6876b157633e49d588191c19057e000863d010637b4302818d091612f2060c0130272220c55d8cf9051606bc0028a7915822a240608ab881e300041ad86628183008c6cf8c3f0d1a1a2c09c8d8511b22f4c5ee8b5516da1d4407f83bb275638e41ce8e1d008a2a9c5d4815f0dc20be405b891a802700040638005120e05bc5ee8fe902d603c45c18b01110e2b045618a8912f60d6421194451aa613bc29981fd0122) (ReplayFast.packedGroup 6 0x1d400380290056007c00a8005067e00dc0818fe50076068c028805500ce022c042888080cf17243e984e3096a116a02ac5290a5e148c1b44051ad6a521c075403b800a0cfc01b8103000e007c00a8bf1007200a421c8b97178e2ea404f826911021edc0458df109c64e9a01cc0010ec650ba01bcbf1000e00a401b801f01aa02642e680ad17ba2e5c0748051110200e42948ab92e9a031465f807c8053000470880292e8500de0008007003e005421c8005067e2fc40a680cf1c2200dc5ee8b97178e2ea40748269110100de0009093285e028c6dc845d023a06742028257064612d431a83b30f1a1b3412a4007802a001401a8bf100ea02b400a8327003e04c400f805501aa00541938881157633e40338005067e040c2c7803b172e005419388811576332c55c8d85197e33e45aa8b8317a62ea405f93c3308607fc003803717c900ee01d81a30c8e172c03b87470cf6085c7908819030d019e02a801f002a2d5403380d51751019e5cb832700b32fc44408ab91b0a32fc5608a89157629e402c811700f2051202cccf9017e019a02ac015000a00d402a8439003e0054193888117e22f1c5d48b9704d201d202ac05503a22ae465f8bf1000a0cfc849840501a615a202ac00117e200541938005067e424c0518db9080a18d4366823e803f0054002801f006b2c041a98b1e803f0054002833f003e008401a800103464f4a01ac07508720054002833f003e022c44080c1205d007e0008083029e5a2434b8c7707d64f7c33b8339066a15bc5f88091080a524468c401580ea0004044803500ba00540bb81d1157232fc55d8ccb14f2085400f985b054653ecae98005067e015433194d500b2025c05085271ce901660008015000a0cfc01a808902ee017415181d1157629e455c8cbf00aa198cae984212bc252fc01f8ccb19f22d540488d8517062f4c5cb8ba930864f0c10880bf22ee307202ac0012ba61014af0805d121201641288096802b00040118089006a574c202821500ba088421c8005015a02741aa89e1127e00545f882a311022ae465f8ac1143e055442487b5098a0a8c5c18bd322762e5a01ac0750002029c035803531f631dc0f88055000a0cfc04c809d263d0266c92888115820214544803901322fc2053c00100d600d40f88005067e03bc98f406b800200d4c7d8c7707da0ecc72d86d70972036c40c8075009b220467d8106806b0154002833f16aa04e401a8089172e220455d8ac1157229e465f8d85009a2ea40358145026a045c03cc751014d01ae09c888115822a2455d8cf919962ae41058bf100cf04e465f8cf901e62f740338bd2809b000420f804d00d605d400f83fd180500d60008023044210e4056809d01aa0d545d481d113c22ae45f88cbf02e203cc01a89ef17b90156000805517e20174ae995e1080a05dc1518881047e2ae465f815510923c2c02cd1052c1901560008059029a2fc421c8005067e02f4c92807931f6033c63b80c300aa2204a1f828700ea5d3406080cc8187000403c81f100b2001419f85d7263d02f60008a8500f300045f88439000a0cfc09c8bc7110201e45d4807504d219b45cb407997e22f1c09c888115762d5455c8cbf248a33e420f804d0b1e175c5cb8bdd13de303c03a91b300f24ffa02cc001013a6494077805931f638bc1d9888102522aec67c8bc71c4a2e5a02cc00101de02745f88bc700b204a2057c34f162102ae0a5834f01b1029e05381da811300040028087867e19b203ec6cd02b101de297817e80db2c941a98b0680d70004568807c80cf610c07140598002008c1108439000a0cfc056809d06aa25744ee89df13c222044c98abb15722b0c67c8cbf14d6015403392452366062c0ae80cb129e30944f79843179d01563368000809b000454c8402800b001403a40378002332c53c8359030e206488e8e35209d00664298154800f38748218086800b381c0368023000a01640008005000e006403b8885157633e40268b970d0e043c01b88190242022c0b4404d910a2aec67c803730ce01dc4428ac5126a2ae465f8abb13ca33e401b8055187e2fc40358b55116e2e5c05f8b6d081611140268101088d01560028007003201dc40c803702a60224000856900aa14648a595a9001a558429a95830b0102260028819000e221455c8cbf006e2fc42b480551092063a03bc0370032001c002902f00e6022c05e407380ba0002036d867006f00dc0028885157633e40368d9f02f6008c02c406d806e221455d8cf900da206408782c700da000440c80050032001c02e808b11062aec67c807280db00040038019000a04840458883157633e401b8085030e01b4039c107076600041ac807280db00040038019006e01dc0458883158625ec55c8cbf1582287c55d8cf90e3a10e40028bf100d62d545c18be5172e2c7c0448823017e18044948db5184a0ecc4c8806d26e20374580805b08d10226035808b0e3a10e45c18be5172e2c7c41180bf1c3a30944c78a3101ba01b40448b0080db00041ac806d02062ea42c780f3125e021a042c001157633e466580d1172d01de0118037000a01dc6cf805901f501de00c8439006e22140608abb19f200041ac8bc7032a0ecc039c32303d6146201bc001006e206400c80072a32022c4438abb19f2041c1d9800118125a6a01bc001000e0064a8c808b110e)))) (q (q (ReplayFast.packedGroup 6 0xecc1e683cf151232fc09081ef01c62f4a007c00f027100a602d8013000a00e409180291032000c0008d9f17e201e425a81290a31016e0818038805300e440c8117013e03643c6805b005100e640c8005033600e40418091286210b406f8c2b282e49d201dc001000a01ac01d4083811a00e40cd88190006001c0028ba917e2004c37180370106064c424941701220302046c003000e367c8178ba9172e2fc44408b6d15762b0455c8cf9151232fc0b8817303de01165e98bdd104e2eca021c99105b500e603f819b002600c60028021802e1462001c0390005003ec92811f1935000e0028001000600c400740038ad2175c0008631000a02440778031019a424c051804504ce008469c80ed0906016c31385b50b5a2e5ca2f8002800300040038149000a010c01c8095011a2fc2075c81901f2066a028c42b01bd010e081800500fe001c0a480f70bae025406383b3064e01440fa867b025900060008007000a052404a8042815f10ec5d44095885a5d5476280df2c7d010e0038bf100860004046cb97178e2ea421d8b6c808703dc1d9807f205e010c00280f7015e0ecc0a7808b02fa03ac40c804c808704e45e3868103e900060218569012a04c408e800501220234849811100022fc4202817d017237cc1d9974d280104c6021811d0242047c1d99925033e07d2021c11d022e010a08ed91b0ad204e40094001823a0002029c053000104b63558000825355840004125b1f60002091c4e10001011616880008047008c02240b181620002090cd650001047e6d9800082374d7c000411997ea000208bce2f00010456924800082174dc400041039d2e0002080cbeb000103f601182fa81f75a6c00040f79bda0002079d6e1000103ae67a800081d3008c0ee40df9d36000206ed1fb0001036e01183d481b3509400040d5ab6a0002069d5cd00010346ae98000819f50fc00040cda85e0002065c0232a55031e9b08000818b3ff400040c3a6c60002060cab3000102fe7b98000817b0d6400040838106000205cc323000102ce1928000815f0f8c00040ab87b20002054c31b0001029e0f98000814307ac000409f83e2000204ec36d000102661ad800081230d74000408986e6000203fca75000101c6000835d00e101e6000902f000e220455d8ac5126a2ae46c28cbf15822a2467c871d015a0014270804b00fe01e40aa96b1163605cc1a793a501122e940ff80868113215c034986a80f3220455d8ac1151233e455c840f010e09841a78078810f32fc5d28b9317b605c40f08823010b0f340834079881e10344408abb158a24d45608a8919f22ae4042817300f22ddcc358ba703261874377408596ea2e2cc2a96a71af501fe002838303be2da203cc171015201a201dc00119da0014041863d0d2e37b44f982a507664d84a7386052346162440a803a806300041ae942f2126028c133803080d7000434b8ded054a0f8c0c2405d9e662d9c5e78bd1079a017202fcba7174a0176103838480a30004041835d0d2e2acc0e0867880773fc4026402b80020dcc3db8a5d12b9005e10c8000800f000400283d906de001c5f58d871aca0c940158719002e367c675841d001649240cb82c308d5005e000800507b2001c6b28125000200141ec80071aca005a003c005000e00ec000836f07b2367c675841d249227cc161832b08d601fc0cb8224807700040038005024a001c0028017829a00041b783d9082e11b41618252800f001c03a4015999633e405c4007800202741518005286e02b40988001004602741518005286e2e5c21c838303a22aec53c8cf9000e3fc410b98af0d361a641ea828f2cb5001e000809d000a074455c8d85000e2e0c2b48ba917ba02cc76e400780020f64109863e800b00ec00a8017000e367c08f8001002a001400b8087046100ee00b8015000a052c1a88146802f0054002803700ea000400b8db31c5e02b40038d9f00ba64940984017800200540038d9f000a0144055801700761a1c61f8ad31a46042a00bc00100a20c9c00280150156001c19f80830d2e37b455981e727be07ec08d95af195204fc00b863d02be5814c4f4017802a001c6cf8edb002d014600080ad14ea017c028807480bf01d40008007085e04e453a80c6802b001400a803500ea01ac02f8015000e0a8403c808b11022aec55c8ccb19f2361408c407980be001c7f28005067e01e4ad895ad2a8501e602f807900fb03a45ee4079800e367c009806b8002017c002833f1d39017e0008015000e367c02f81811aa60a8404880a3027a2904091405f802a001c1508001000e017c056801500a2042c55d8cf90259017e00a800702760002028c2a3000e04c46cf40158002001c002833f1aa600540448c4900ea001c00095790272108c02889070d6e14cc0cd8c5700b30ecc02640518272058444040158002001c6a980912af2367c056809d014605acc92801511022ae46c2813100bd00560008d53014605acabc809d324a02446cf8e2f11022aec55c8cf91b0a054402f4007800a001c00a8036807702bc5af403796da0d3c58f4015800a001c3388001000e005407781ed042a574cae68d7f16721ed424784ec802b00040038089002a07c49888db30356016cc92878d0053124cbec401581122d5409c8b9701de01645d44007800a00540038034803f2c441a98af2800f) (ReplayFast.packedGroup 6 0x1a1c94194b9250206642f78293025e15d4b9080da80532db44418ab9197e07dc55d8cf902e60014562893500062ea4034804b05020f34063802f009a04348f1939680232fc4013801117522e5c4418ab9197e5d3498b902e80232fc45cb8027000600545b687ef11062ae455d8a07205e000458080111751009e9568bf1000617ac0138b6d17ba0094001800917c9009e0008005015602fc05e80c50216033c020401f8012001421c80bf0bae007a004c001000a175c00488311806031c06780dd065a3df2012c883157232fc0078abb19f205cc5608a890eb24afc103840f003b253c6078db5041e05b434c8618801b00b405380c2801315a46018845001a04a400493648033001405580010bc6042a00ac005017e004e00280130156000407d80bd082e35547af8d050675000e0018074801f103400c4003800a0054023800f000a005400180471b3e00a442f828b0456404c43784310b79005600a8881157633e40128217058e000c00a8881157633e40128217315e0ecc00e8569000a19ec000802302a6146410d819f020a34142af97f11ed2009c3a495e70b56090a013c15301ad009600a800f8fde003c0028003004a01341d98064804b001400180eb022610acb528518804700140558001017a02ea00ec003003a085400280010132034c068842b297e087200ec003002a220455c8cbf157629e40028099042a034c068947704ce101401e84eb192a5834424815502ee025a00ac0230bae00942eb8023205e00747f880030f22000400283830462220c107816315762ae4346868b14f200541e68e1d17e232fc07380f4804b000400280ab017a03ec20b8d4913e6088a011c003003a3fc42eb8001000a026406980d101e210aca5f80f300b202ca010c0050bae000414582770436195421e86690152184a00ed02f0bae1fbc00187911102013c55c4015961a2d9c00a8b6a802f1a341e781d8802b018c06d4003802a001402380151b3e1fbc0078005002a220455d8cf90006041c1d98007885a02d2001cbd3000600540038023000208c44408abb157236145608a89126233e43f780051b3e236400e8383104a2c7c4138bdd16da1d441ce8aa7175210b4370812b0bb6076c05b8bc7002e03f4024803f24b23df426290970702031a00bd1a5039e449442d4015800600141c180171fe23ccc5e9802102c6089cc89813315762b0455c8a7919f22a445448cbf01fe1ddc28d80db1c3a288c5f8974d03520054bfc8c6b17c900860008034802b00540738bda803f00040028383003e2e7412e8b92802f1fbc00b8021001f003c5cb4021802e000458087ef0006001c1188b6d32262aec55c8a070bae2ea45f880119b0a4b4465f80050706066495b86e31f4a05c420680930a0a00440bc8a250a8e00943458126802f00040018569175240bc5cb801704622db45f88bdd11022aec6658cf904162ae465f81f717a66044034401797e2220400280ab157232fc28c8f7d205a10142ad8155109231ba00ac45901c5001e00280030156094c4f980fa8007001400180470006367c3f78007001f1a1c00283831102003c0fa8eed15760f3c1e68ccb19f2281c940810f0aea009c4948a2d130a056c23d8032800f05bc5cb4003800e3ccc7f8801702de08840008881009a2aec5608ab91a4629e467c8a91151232fc10b8003026600543438699079a009c516802b00ba00843bb849b1cc607e412481b301d100ae0158bd88043005c0038ff102de0084026822111022aec0018015079a33e410b8699157232fc5608a891a463ccc02e805f014a07bc043402b9cc6016c0ed4021800e005c0b7822111022aec67c821700061a1c2b4400782de001c5d48b9700421a1c0184021972e220455d8cf91996082c55c8cbf15822a240028383021e07d45f88109019607bc0b88044800700045798b5f173a2e440018b92802b3ccc7f88005070622040268abb14f233e454882170d361a6400a4017800205bc5cb809d08720684007c881157633e4343800f021d005606d80ff050a2f3c5ec8bd12d0e06f2003c0070009004e20c82750229003e3438005070622040fa8eed15760a4c2ba8014800f005c601400386a20292000c07500061edc0078001000e001404880130042046c080805100e616143c2808b08b656ec0338f5b0495008600187b7001e001c002801300e6048c3c384b50115004e048832706be0a8a001c0030042004a014c85f02ad008603f81030075000e00187b700e2003a001c005001e000404880510006048c28c80a101aa086cb3f80b901920e8c02a4003800a003c02880eb004200048178d9f00061c7400380ad17e22db45cb8b1f006e2ea4440820f179a013455d8ab9158a1a6c1e68cf9197e05c449a806912525c840f782dd00850086007800501120464110902f000e0d7c01580d1085622040758abb009a29e46658cf9021e04cc010808e801f003c03580130002001401481230a52012c0038d9f02a600e4007800317e200dc5f280792e9a149432385cd21fd00a6035800f0026367c0078029000e01ac5cb8003175201344408abb199648f455c8d85197e2b045448bf116da2f745e9817103fe0f345d9406b820600ec01cc03900fe003c0148245172d00e66cf803880b706d40744039801e00a4001800717e22db45ee8ba91102013455d8ac11572)) (q (ReplayFast.packedGroup 4 0x1e002807300060a8c0bb8005800a01f400140058272000e0058005008e002c0028003001a10b442f86db00c1000e002800b008e001c006800b1b3e000c0008005001217a40078831018e0494750862f2399003e216923100a649d4037833d185602c402b400780160014023800b0006001400380e1018d003600c80050016011c20e80ab0169002e03a800b001a000400c86708017003419f800300020014817800f023208c4010800a801f003419f800300020014007800d205e17ac0018001000a02fc036801f00260aca007c231013e049406183b309723e8c026400d801a003c0128b6d17e2005c4418ab9197e2aec67c8be501ce08ec6da8084801b00645f880050872003c000888315720e0c2eb807a80172e1405580bd082e031408580fb001a3524b2880a12b725dfc13d846b075a0594005400f97e2008c0088025000640bc0a980050ad2000428c80a1043603940e382712a521f4c0d3800f089201dc3a28749317e5fc41b4400f804a008c4418ab9197e40bc2b48abb19f22db45cb8173015e2e845e281ef02e2003c00e40238ad2008a012c003002200243f7879101360056002851904360372008c011002a2fc42f5801916da2f740128be4802b2fc40018027002a00444418abb19962ae465f8cf9000a0e0c5ee802921f6) (q (ReplayFast.packedGroup 1 0x12007c6870036043a002c009000e001400a800301161edc28c80a103c9002e0058018801b2e5c005c0050012000c00380810115002600383270005) (ReplayFast.packedGroup 0 0x59c03a80030f6e00040038009001a002c11888851576332c67c800f1b3e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h91 h105 h120 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u27 := (R u91 Z1322 91)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z3620,Z902,Z902⟩,Z1532,Z2154⟩,⟨⟨Z460,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z460,Z460⟩,⟨Z1057,Z3783,Z1057,Z1057⟩,(R u1 Z1656 1),Z2332⟩,⟨⟨(R Z602 u5 5),Z3294,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1271,(R (R Z4028 u56 56) u120 120),Z1271,Z1271⟩,Z1811,Z2416⟩,⟨⟨Z749,Z3443,Z749,Z749⟩,⟨Z1427,Z4108,Z1427,Z1427⟩,(R u70 Z1944 70),Z2580⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2761,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z951,Z3658,Z951,Z951⟩,(R u91 Z1566 91),(R u105 Z2209 105)⟩,⟨⟨(R u91 Z506 91),(R u57 Z3110 57),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u70 Z1097 70),Z3818,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1707,Z2356⟩,⟨⟨(R u6 Z635 6),Z3320,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z4045,Z1312,Z1312⟩,Z1836,Z2450⟩,⟨⟨Z781,Z3498,Z781,Z781⟩,⟨Z1456,Z4124,Z1456,Z1456⟩,(R u7 Z1977 7),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z2802 u120 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z987,Z3716,Z987,Z987⟩,Z1599,Z2264⟩,⟨⟨(R Z552 u44 44),(R Z3183 u58 58),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u7 Z1130 7),Z3862,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1744 u66 66),Z2376⟩,⟨⟨(R u70 Z673 70),Z3359,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1386,Z4062,Z1386,Z1386⟩,Z1866,Z2480⟩,⟨⟨(R u65 Z821 65),Z3534,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1488,Z4140,Z1488,Z1488⟩,Z2022,Z2656⟩⟩,⟨⟨⟨Z425,Z2844,Z425,Z425⟩,⟨Z1022,Z3756,Z1022,Z1022⟩,Z1627,Z2300⟩,⟨⟨Z568,Z3231,Z568,Z568⟩,⟨(R (R Z1186 u8 8) u56 56),Z3883,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1777,Z2393⟩,⟨⟨(R u7 Z706 7),Z3413,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u91 Z1406 91),Z4092,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R Z1903 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z872,Z3586,Z872,Z872⟩,⟨Z1512,Z4156,Z1512,Z1512⟩,(R u121 (R u105 Z2104 105) 121),Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z924 u3 3) u27 27),Z3632,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1537,Z2188⟩,⟨⟨(R Z469 u66 66),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1069 6),Z3789,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),Z2336⟩,⟨⟨Z612,Z3302,Z612,Z612⟩,⟨Z1277,Z4032,Z1277,Z1277⟩,(R Z1824 u44 44),Z2422⟩,⟨⟨Z758,Z3462,Z758,Z758⟩,⟨Z1431,Z4112,Z1431,Z1431⟩,(R u70 Z1950 70),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2776 u56 56),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z964,Z3666,Z964,Z964⟩,(R u91 Z1571 91),Z2250⟩,⟨⟨(R u91 Z519 91),(R u57 Z3117 57),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u70 Z1103 70),Z3830,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,Z2360⟩,⟨⟨(R u6 Z644 6),Z3327,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4050,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1841,(R Z2459 u64 64)⟩,⟨⟨(R Z789 u72 72),Z3509,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R Z4128 u56 56) u120 120),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u71 Z1993 71),Z2630⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2806,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z993,Z3722,Z993,Z993⟩,(R Z1611 u64 64),Z2268⟩,⟨⟨Z556,Z3200,Z556,Z556⟩,⟨(R u71 Z1146 71),Z3868,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1749,Z2380⟩,⟨⟨(R u70 Z679 70),Z3376,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1390,Z4080,Z1390,Z1390⟩,(R Z1876 u5 5),Z2484⟩,⟨⟨Z845,Z3548,Z845,Z845⟩,⟨Z1493,Z4144,Z1493,Z1493⟩,Z2039,Z2663⟩⟩,⟨⟨⟨Z434,Z2849,Z434,Z434⟩,⟨Z1034,Z3760,Z1034,Z1034⟩,Z1633,Z2306⟩,⟨⟨Z575,(R (R Z3236 u59 59) u64 64),Z575,Z575⟩,⟨(R (R Z1212 u72 72) u120 120),Z4015,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,Z1786,Z2398⟩,⟨⟨(R u71 Z720 71),Z3420,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u91 Z1410 91),Z4096,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u6 Z1914 6),Z2545⟩,⟨⟨Z878,Z3596,Z878,Z878⟩,⟨Z1517,Z4160,Z1517,Z1517⟩,(R u105 Z2112 105),(R Z2696 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z2748 u113 113) u125 125),Z141,Z141⟩,⟨(R u91 Z929 91),Z3642,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1549,(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,⟨⟨Z474,Z3098,Z474,Z474⟩,⟨(R u6 Z1076 6),Z3803,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u105 (R u65 Z1684 65) 105),Z2341⟩,⟨⟨Z619,(R Z3311 u120 120),Z619,Z619⟩,⟨(R Z1291 u58 58),Z4037,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1828,Z2429⟩,⟨⟨Z766,Z3472,Z766,Z766⟩,⟨Z1440,Z4116,Z1440,Z1440⟩,(R u7 Z1962 7),Z2594⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2785,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z3690,Z975,Z975⟩,Z1576,Z2256⟩,⟨⟨Z529,(R u57 Z3124 57),Z529,Z529⟩,⟨(R u7 Z1116 7),Z3839,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1727,Z2365⟩,⟨⟨(R u6 Z651 6),Z3335,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1356 91),Z4054,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z1847,Z2467⟩,⟨⟨(R u1 Z795 1),Z3515,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4132,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u71 Z2000 71),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2820,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1000,Z3737,Z1000,Z1000⟩,Z1616,Z2272⟩,⟨⟨Z560,(R (R Z3207 u122 122) u125 125),Z560,Z560⟩,⟨(R u71 Z1153 71),Z3875,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1758,Z2384⟩,⟨⟨(R u7 Z691 7),Z3384,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1394,Z4084,Z1394,Z1394⟩,Z1884,(R u57 Z2490 57)⟩,⟨⟨Z850,Z3563,Z850,Z850⟩,⟨Z1499,Z4148,Z1499,Z1499⟩,(R (R Z2061 u72 72) u120 120),Z2675⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z2855 u120 120),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1041,Z3771,Z1041,Z1041⟩,Z1637,(R u105 Z2313 105)⟩,⟨⟨Z579,Z3247,Z579,Z579⟩,⟨(R u57 Z1223 57),Z4020,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1796 u67 67),Z2406⟩,⟨⟨(R u71 Z727 71),Z3427,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1414,Z4100,Z1414,Z1414⟩,(R u6 Z1921 6),Z2554⟩,⟨⟨Z886,Z3610,Z886,Z886⟩,⟨Z1522,(R (R Z4164 u56 56) u120 120),Z1522,Z1522⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2703⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2753,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z937,Z3652,Z937,Z937⟩,Z1562,(R u105 Z2198 105)⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3102 u122 122) u123 123),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u70 Z1089 70),Z3811,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,Z2346⟩,⟨⟨(R Z628 u69 69),(R Z3316 u120 120),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),Z4041,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1832,Z2433⟩,⟨⟨Z772,Z3483,Z772,Z772⟩,⟨Z1451,Z4120,Z1451,Z1451⟩,(R u7 Z1971 7),Z2606⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2796,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z980,Z3710,Z980,Z980⟩,Z1587,Z2260⟩,⟨⟨Z539,(R (R Z3179 u58 58) u64 64),Z539,Z539⟩,⟨(R u7 Z1124 7),Z3858,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1736,Z2369⟩,⟨⟨(R u70 Z664 70),Z3351,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4058,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,Z1851,Z2473⟩,⟨⟨(R u1 Z804 1),Z3522,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1484,(R (R Z4136 u56 56) u120 120),Z1484,Z1484⟩,Z2005,Z2649⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),(R Z2829 u56 56),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1004,Z3746,Z1004,Z1004⟩,Z1620,Z2280⟩,⟨⟨Z564,Z3211,Z564,Z564⟩,⟨Z1163,Z3879,Z1163,Z1163⟩,(R Z1769 u3 3),Z2388⟩,⟨⟨(R u7 Z700 7),Z3390,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1402 91),Z4088,(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z1892,(R u57 Z2499 57)⟩,⟨⟨Z860,Z3569,Z860,Z860⟩,⟨Z1508,Z4152,Z1508,Z1508⟩,(R u121 (R u105 Z2096 105) 121),Z2682⟩⟩,⟨⟨⟨Z451,(R u57 Z2925 57),Z451,Z451⟩,⟨(R Z1051 u69 69),Z3776,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R Z2326 u125 125)⟩,⟨⟨Z593,(R Z3261 u125 125),Z593,Z593⟩,⟨(R u57 Z1235 57),Z4024,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1802,Z2412⟩,⟨⟨Z735,Z3434,Z735,Z735⟩,⟨Z1418,Z4104,Z1418,Z1418⟩,(R u70 Z1935 70),(R Z2563 u58 58)⟩,⟨⟨(R Z896 u66 66),Z3616,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1528,(R u105 Z2147 105),Z2712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z3623,Z905,Z905⟩,Z1533,Z2161⟩,⟨⟨Z463,(R (R (R Z3074 u58 58) u59 59) u64 64),Z463,Z463⟩,⟨(R u6 Z1060 6),Z3784,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),Z2333⟩,⟨⟨(R Z604 u5 5),Z3296,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1272,Z4029,Z1272,Z1272⟩,Z1812,Z2418⟩,⟨⟨Z751,Z3445,Z751,Z751⟩,⟨Z1428,(R (R Z4109 u56 56) u120 120),Z1428,Z1428⟩,(R u70 Z1946 70),Z2583⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2762,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3661,Z952,Z952⟩,(R u91 Z1567 91),(R u105 Z2211 105)⟩,⟨⟨(R u91 Z510 91),(R u57 Z3111 57),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u70 Z1099 70),Z3821,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1710,Z2357⟩,⟨⟨(R u6 Z638 6),Z3321,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4046,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1837,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z784,Z3501,Z784,Z784⟩,⟨Z1457,Z4125,Z1457,Z1457⟩,(R u7 Z1978 7),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z2803 u120 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z990,Z3718,Z990,Z990⟩,Z1601,Z2265⟩,⟨⟨(R Z553 u44 44),(R (R Z3184 u58 58) u64 64),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1139 71),Z3863,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1745 u66 66),Z2377⟩,⟨⟨(R u70 Z674 70),Z3372,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1387,Z4077,Z1387,Z1387⟩,Z1869,Z2481⟩,⟨⟨(R u65 Z824 65),Z3545,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1490,Z4141,Z1490,Z1490⟩,(R (R Z2034 u8 8) u56 56),Z2657⟩⟩,⟨⟨⟨Z428,Z2845,Z428,Z428⟩,⟨(R Z1025 u5 5),Z3757,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1628,(R Z2301 u41 41)⟩,⟨⟨Z569,(R (R Z3232 u59 59) u64 64),Z569,Z569⟩,⟨(R (R Z1187 u8 8) u56 56),Z3884,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1778,Z2394⟩,⟨⟨Z709,Z3415,Z709,Z709⟩,⟨(R u91 Z1407 91),Z4093,(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z1905,Z2511⟩,⟨⟨Z873,Z3589,Z873,Z873⟩,⟨Z1513,Z4157,Z1513,Z1513⟩,(R u121 (R u105 Z2106 105) 121),Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2736,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3635,Z925,Z925⟩,Z1538,(R (R (R Z2191 u41 41) u44 44) u59 59)⟩,⟨⟨(R Z471 u66 66),Z3095,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u6 Z1071 6),Z3791,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u105 (R u65 Z1675 65) 105),Z2337⟩,⟨⟨Z613,Z3303,Z613,Z613⟩,⟨Z1281,Z4034,Z1281,Z1281⟩,(R Z1825 u44 44),Z2424⟩,⟨⟨(R Z760 u8 8),Z3467,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1434,Z4113,Z1434,Z1434⟩,(R u70 Z1951 70),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2777 u56 56),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z967,Z3668,Z967,Z967⟩,(R u91 Z1572 91),Z2252⟩,⟨⟨(R Z522 u67 67),(R u57 Z3118 57),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1105,Z3833,Z1105,Z1105⟩,Z1721,Z2361⟩,⟨⟨(R u6 Z647 6),Z3328,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),Z4051,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1842,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z790 u72 72),Z3510,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4129,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u71 Z1994 71),Z2639⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2817,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z995,Z3724,Z995,Z995⟩,(R Z1612 u64 64),Z2269⟩,⟨⟨Z557,Z3204,Z557,Z557⟩,⟨(R u71 Z1148 71),Z3870,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1751,Z2381⟩,⟨⟨Z682,Z3378,Z682,Z682⟩,⟨Z1391,Z4081,Z1391,Z1391⟩,Z1880,Z2485⟩,⟨⟨Z846,Z3550,Z846,Z846⟩,⟨Z1494,Z4145,Z1494,Z1494⟩,Z2042,Z2667⟩⟩,⟨⟨⟨Z437,Z2850,Z437,Z437⟩,⟨Z1035,Z3762,Z1035,Z1035⟩,Z1634,(R u105 Z2307 105)⟩,⟨⟨Z576,(R Z3237 u59 59),Z576,Z576⟩,⟨(R (R Z1213 u72 72) u120 120),Z4016,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,Z1789,Z2399⟩,⟨⟨(R u71 Z721 71),Z3422,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1411 91),Z4097,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u6 Z1915 6),Z2547⟩,⟨⟨Z880,Z3602,Z880,Z880⟩,⟨Z1518,Z4161,Z1518,Z1518⟩,Z2117,(R Z2698 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z2750 u125 125),Z161,Z161⟩,⟨Z931,Z3644,Z931,Z931⟩,Z1550,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z478,(R (R Z3099 u122 122) u123 123),Z478,Z478⟩,⟨(R u6 Z1077 6),Z3805,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,Z2342⟩,⟨⟨Z622,(R Z3312 u120 120),Z622,Z622⟩,⟨(R Z1292 u58 58),Z4038,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1829,Z2430⟩,⟨⟨Z768,Z3473,Z768,Z768⟩,⟨Z1445,Z4117,Z1445,Z1445⟩,(R u7 Z1965 7),Z2595⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2786,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z3696,Z976,Z976⟩,(R u91 Z1578 91),Z2257⟩,⟨⟨Z532,Z3129,Z532,Z532⟩,⟨(R u7 Z1118 7),Z3840,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1730,Z2366⟩,⟨⟨(R u6 Z653 6),Z3337,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1365 91),Z4055,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z1848,Z2468⟩,⟨⟨(R u1 Z798 1),Z3517,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1481,Z4133,Z1481,Z1481⟩,(R u71 Z2002 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z2821,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1001,Z3739,Z1001,Z1001⟩,Z1617,Z2273⟩,⟨⟨Z561,(R Z3208 u125 125),Z561,Z561⟩,⟨(R u71 Z1155 71),Z3876,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,Z2385⟩,⟨⟨(R u7 Z694 7),Z3385,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1395,Z4085,Z1395,Z1395⟩,Z1886,(R u57 Z2493 57)⟩,⟨⟨Z854,Z3564,Z854,Z854⟩,⟨Z1500,(R (R Z4149 u56 56) u120 120),Z1500,Z1500⟩,(R (R Z2062 u72 72) u120 120),Z2676⟩⟩,⟨⟨⟨(R Z446 u2 2),(R Z2856 u120 120),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1043,Z3773,Z1043,Z1043⟩,Z1638,(R u105 Z2315 105)⟩,⟨⟨Z580,(R (R Z3258 u123 123) u125 125),Z580,Z580⟩,⟨(R u57 Z1225 57),Z4021,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1798 u67 67),Z2409⟩,⟨⟨(R u71 Z729 71),Z3430,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1415,Z4101,Z1415,Z1415⟩,(R u6 Z1923 6),Z2557⟩,⟨⟨Z889,Z3611,Z889,Z889⟩,⟨Z1523,Z4165,Z1523,Z1523⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2704⟩⟩⟩,⟨⟨⟨⟨Z187,Z2758,Z187,Z187⟩,⟨(R u91 Z939 91),Z3653,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1563,(R u105 Z2200 105)⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R Z3103 u123 123),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u70 Z1091 70),Z3813,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,Z2348⟩,⟨⟨(R Z631 u69 69),Z3317,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1306,Z4042,Z1306,Z1306⟩,Z1833,Z2434⟩,⟨⟨Z775,Z3486,Z775,Z775⟩,⟨Z1452,Z4121,Z1452,Z1452⟩,(R u7 Z1973 7),Z2613⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2797,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z981,Z3712,Z981,Z981⟩,Z1588,Z2261⟩,⟨⟨Z548,(R (R Z3180 u58 58) u64 64),Z548,Z548⟩,⟨(R u7 Z1126 7),Z3859,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1741 u66 66),Z2371⟩,⟨⟨(R u70 Z667 70),Z3352,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u91 Z1373 91) u123 123),(R (R Z4059 u56 56) u120 120),(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z1852,Z2474⟩,⟨⟨(R u1 Z806 1),Z3524,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1485,Z4137,Z1485,Z1485⟩,Z2011,Z2650⟩⟩,⟨⟨⟨Z421,(R Z2830 u56 56),Z421,Z421⟩,⟨Z1011,Z3749,Z1011,Z1011⟩,Z1623,(R Z2297 u41 41)⟩,⟨⟨Z565,Z3225,Z565,Z565⟩,⟨Z1164,Z3880,Z1164,Z1164⟩,(R Z1772 u3 3),Z2389⟩,⟨⟨(R u7 Z701 7),Z3408,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1403 91),Z4089,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z1895,(R u57 Z2502 57)⟩,⟨⟨Z863,Z3570,Z863,Z863⟩,⟨Z1509,Z4153,Z1509,Z1509⟩,(R u121 (R u105 Z2098 105) 121),Z2683⟩⟩,⟨⟨⟨Z453,(R u57 Z2927 57),Z453,Z453⟩,⟨(R Z1053 u69 69),Z3778,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨Z596,(R (R Z3263 u123 123) u125 125),Z596,Z596⟩,⟨(R Z1237 u27 27),Z4025,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1803,Z2413⟩,⟨⟨Z739,Z3437,Z739,Z739⟩,⟨Z1419,Z4105,Z1419,Z1419⟩,(R u70 Z1938 70),(R Z2565 u58 58)⟩,⟨⟨(R Z897 u66 66),Z3617,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1529,(R u105 Z2148 105),Z2713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2726,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,Z3627,Z911,Z911⟩,Z1534,(R Z2169 u122 122)⟩,⟨⟨Z466,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z466,Z466⟩,⟨(R u6 Z1065 6),Z3786,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1661 u41 41),Z2334⟩,⟨⟨Z609,Z3297,Z609,Z609⟩,⟨Z1274,Z4030,Z1274,Z1274⟩,(R Z1820 u44 44),Z2419⟩,⟨⟨Z752,Z3446,Z752,Z752⟩,⟨Z1429,Z4110,Z1429,Z1429⟩,(R u70 Z1947 70),Z2586⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2770,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z957,Z3663,Z957,Z957⟩,Z1569,Z2214⟩,⟨⟨(R u91 Z512 91),(R u57 Z3112 57),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u70 Z1100 70),Z3823,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1715 u2 2),Z2358⟩,⟨⟨(R u6 Z641 6),Z3322,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4047,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1839,(R Z2457 u44 44)⟩,⟨⟨(R Z786 u72 72),Z3505,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1462,Z4126,Z1462,Z1462⟩,(R u71 Z1988 71),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2804,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z991,Z3719,Z991,Z991⟩,(R Z1609 u64 64),Z2266⟩,⟨⟨Z554,Z3198,Z554,Z554⟩,⟨(R u71 Z1142 71),Z3864,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,Z2378⟩,⟨⟨(R u70 Z676 70),Z3373,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1388,Z4078,Z1388,Z1388⟩,(R Z1874 u5 5),Z2482⟩,⟨⟨(R u65 Z830 65),Z3546,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1491,Z4142,Z1491,Z1491⟩,(R (R Z2035 u8 8) u56 56),Z2661⟩⟩,⟨⟨⟨Z431,Z2846,Z431,Z431⟩,⟨(R Z1027 u5 5),Z3758,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1629,(R Z2302 u41 41)⟩,⟨⟨Z572,(R (R Z3233 u59 59) u64 64),Z572,Z572⟩,⟨Z1194,Z3885,Z1194,Z1194⟩,Z1780,Z2395⟩,⟨⟨(R u71 Z714 71),Z3417,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u91 Z1408 91),Z4094,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u6 Z1909 6),Z2541⟩,⟨⟨Z875,Z3591,Z875,Z875⟩,⟨Z1514,(R (R Z4158 u56 56) u120 120),Z1514,Z1514⟩,(R u121 (R u105 Z2107 105) 121),(R Z2694 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2742,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z926 91),Z3639,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1543,(R (R Z2192 u41 41) u44 44)⟩,⟨⟨(R Z472 u66 66),Z3096,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u6 Z1073 6),Z3799,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2339⟩,⟨⟨Z616,Z3306,Z616,Z616⟩,⟨Z1283,Z4035,Z1283,Z1283⟩,Z1826,Z2425⟩,⟨⟨(R Z761 u8 8),Z3469,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1436,Z4114,Z1436,Z1436⟩,Z1952,(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2779 u56 56),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z972,Z3670,Z972,Z972⟩,(R u91 Z1573 91),Z2254⟩,⟨⟨Z527,(R u57 Z3122 57),Z527,Z527⟩,⟨Z1110,Z3835,Z1110,Z1110⟩,Z1722,Z2362⟩,⟨⟨(R u6 Z648 6),Z3331,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1353 91),Z4052,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z1843,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z791 u72 72),Z3512,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨(R Z1478 u125 125),Z4130,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u71 Z1997 71),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R Z391 u41 41),Z2818,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z998,Z3733,Z998,Z998⟩,(R Z1613 u64 64),Z2270⟩,⟨⟨Z558,(R (R Z3205 u122 122) u125 125),Z558,Z558⟩,⟨(R u71 Z1150 71),Z3873,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,Z2382⟩,⟨⟨Z686,Z3380,Z686,Z686⟩,⟨Z1392,Z4082,Z1392,Z1392⟩,Z1881,Z2486⟩,⟨⟨Z847,Z3559,Z847,Z847⟩,⟨Z1496,Z4146,Z1496,Z1496⟩,Z2048,(R Z2668 u56 56)⟩⟩,⟨⟨⟨Z440,(R Z2853 u120 120),Z440,Z440⟩,⟨Z1037,Z3763,Z1037,Z1037⟩,Z1635,(R u105 Z2309 105)⟩,⟨⟨Z577,Z3245,Z577,Z577⟩,⟨(R (R Z1214 u72 72) u120 120),Z4018,(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,(R Z1794 u67 67),Z2401⟩,⟨⟨(R u71 Z723 71),Z3424,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1412,(R (R Z4098 u56 56) u120 120),Z1412,Z1412⟩,(R u6 Z1918 6),Z2548⟩,⟨⟨Z882,Z3603,Z882,Z882⟩,⟨Z1519,(R (R Z4162 u56 56) u120 120),Z1519,Z1519⟩,Z2135,(R Z2699 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z2751 u113 113) u125 125),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u91 Z933 91),Z3645,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1555 u27 27),(R (R Z2196 u41 41) u59 59)⟩,⟨⟨Z481,(R (R Z3100 u122 122) u123 123),Z481,Z481⟩,⟨Z1079,Z3806,Z1079,Z1079⟩,Z1695,Z2343⟩,⟨⟨Z625,(R Z3314 u120 120),Z625,Z625⟩,⟨(R Z1293 u58 58),Z4039,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1830,Z2431⟩,⟨⟨Z769,Z3475,Z769,Z769⟩,⟨Z1449,Z4118,Z1449,Z1449⟩,(R u7 Z1967 7),Z2597⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2787,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z977,Z3707,Z977,Z977⟩,(R u91 Z1579 91),Z2258⟩,⟨⟨Z533,Z3158,Z533,Z533⟩,⟨(R u7 Z1120 7),Z3841,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1731,Z2367⟩,⟨⟨Z656,Z3339,Z656,Z656⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4056,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,Z1849,Z2470⟩,⟨⟨(R u1 Z800 1),Z3519,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1482,Z4134,Z1482,Z1482⟩,(R u71 Z2003 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2823,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1002,Z3742,Z1002,Z1002⟩,Z1618,Z2274⟩,⟨⟨Z562,(R (R Z3209 u122 122) u125 125),Z562,Z562⟩,⟨(R u71 Z1156 71),Z3877,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,Z2386⟩,⟨⟨(R u7 Z695 7),Z3386,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1396 u27 27),(R (R Z4086 u56 56) u120 120),(R Z1396 u27 27),(R Z1396 u27 27)⟩,Z1889,(R u57 Z2496 57)⟩,⟨⟨Z856,Z3566,Z856,Z856⟩,⟨Z1502,Z4150,Z1502,Z1502⟩,(R (R Z2063 u72 72) u120 120),Z2677⟩⟩,⟨⟨⟨Z448,(R Z2857 u120 120),Z448,Z448⟩,⟨Z1045,Z3774,Z1045,Z1045⟩,Z1639,Z2317⟩,⟨⟨Z587,(R (R Z3259 u123 123) u125 125),Z587,Z587⟩,⟨(R u57 Z1226 57),Z4022,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1799,Z2410⟩,⟨⟨(R u71 Z730 71),Z3432,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1416,Z4102,Z1416,Z1416⟩,(R u6 Z1924 6),Z2560⟩,⟨⟨(R Z892 u66 66),Z3613,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨Z1525,Z4166,Z1525,Z1525⟩,(R (R Z2143 u44 44) u58 58),Z2706⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2759,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u91 Z942 91),Z3654,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1564,Z2203⟩,⟨⟨Z501,(R Z3104 u122 122),Z501,Z501⟩,⟨(R u70 Z1093 70),Z3816,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1704,Z2351⟩,⟨⟨(R Z632 u69 69),Z3318,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1307,Z4043,Z1307,Z1307⟩,Z1834,Z2435⟩,⟨⟨Z777,Z3491,Z777,Z777⟩,⟨Z1453,Z4122,Z1453,Z1453⟩,(R u7 Z1974 7),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z2800 u120 120),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z984,Z3713,Z984,Z984⟩,Z1590,Z2262⟩,⟨⟨(R Z550 u44 44),(R (R Z3181 u58 58) u64 64),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u7 Z1127 7),Z3860,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1742 u66 66),Z2372⟩,⟨⟨(R u70 Z668 70),Z3353,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4060,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,Z1858,Z2475⟩,⟨⟨(R u1 Z811 1),Z3528,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1486,Z4138,Z1486,Z1486⟩,Z2013,Z2651⟩⟩,⟨⟨⟨Z422,(R Z2831 u56 56),Z422,Z422⟩,⟨Z1013,Z3750,Z1013,Z1013⟩,Z1625,(R Z2298 u41 41)⟩,⟨⟨Z566,Z3226,Z566,Z566⟩,⟨Z1168,Z3881,Z1168,Z1168⟩,Z1773,Z2390⟩,⟨⟨(R u7 Z703 7),Z3410,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1404 91),Z4090,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R Z1900 u69 69),(R u57 Z2503 57)⟩,⟨⟨(R Z866 u2 2),Z3581,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1510,(R (R Z4154 u56 56) u120 120),Z1510,Z1510⟩,(R u121 (R u105 Z2100 105) 121),Z2687⟩⟩,⟨⟨⟨Z457,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z457,Z457⟩,⟨(R Z1054 u69 69),Z3780,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),Z2330⟩,⟨⟨Z599,Z3291,Z599,Z599⟩,⟨Z1269,Z4026,Z1269,Z1269⟩,Z1805,Z2414⟩,⟨⟨Z745,Z3439,Z745,Z745⟩,⟨Z1420,Z4106,Z1420,Z1420⟩,(R u70 Z1940 70),(R Z2567 u58 58)⟩,⟨⟨Z898,Z3618,Z898,Z898⟩,Z1530,(R u105 Z2150 105),Z2716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2729,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z919 u3 3) u27 27),Z3629,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1536,Z2170⟩,⟨⟨(R Z468 u66 66),(R (R (R Z3076 u44 44) u58 58) u59 59),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1067 6),Z3787,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),Z2335⟩,⟨⟨Z610,Z3300,Z610,Z610⟩,⟨Z1275,Z4031,Z1275,Z1275⟩,(R Z1823 u44 44),Z2420⟩,⟨⟨Z755,Z3456,Z755,Z755⟩,⟨Z1430,Z4111,Z1430,Z1430⟩,(R u70 Z1949 70),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2771,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z963,Z3665,Z963,Z963⟩,Z1570,(R Z2221 u123 123)⟩,⟨⟨(R u91 Z516 91),(R u57 Z3116 57),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u70 Z1102 70),Z3824,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1716 u2 2),Z2359⟩,⟨⟨(R u6 Z642 6),Z3323,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4049,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1840,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z787 u72 72),Z3508,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1468,Z4127,Z1468,Z1468⟩,(R u71 Z1991 71),Z2627⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z2805 u120 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z992,Z3721,Z992,Z992⟩,(R Z1610 u64 64),Z2267⟩,⟨⟨Z555,Z3199,Z555,Z555⟩,⟨(R u71 Z1144 71),Z3866,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,Z2379⟩,⟨⟨(R u70 Z677 70),Z3375,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1389,Z4079,Z1389,Z1389⟩,(R Z1875 u5 5),Z2483⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3547,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1492,(R (R Z4143 u56 56) u120 120),Z1492,Z1492⟩,Z2038,Z2662⟩⟩,⟨⟨⟨Z433,Z2847,Z433,Z433⟩,⟨Z1032,Z3759,Z1032,Z1032⟩,Z1632,(R u105 Z2303 105)⟩,⟨⟨Z574,(R (R Z3234 u59 59) u64 64),Z574,Z574⟩,⟨Z1200,Z3886,Z1200,Z1200⟩,Z1784,Z2396⟩,⟨⟨(R u71 Z717 71),Z3418,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u91 Z1409 91),Z4095,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u6 Z1912 6),Z2542⟩,⟨⟨Z876,Z3593,Z876,Z876⟩,⟨Z1516,Z4159,Z1516,Z1516⟩,(R u121 (R u105 Z2109 105) 121),(R Z2695 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z2747 u113 113) u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z928,Z3641,Z928,Z928⟩,Z1544,(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,⟨⟨(R Z473 u66 66),Z3097,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u6 Z1074 6),Z3801,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u105 (R u65 Z1681 65) 105),Z2340⟩,⟨⟨Z618,Z3309,Z618,Z618⟩,⟨Z1286,Z4036,Z1286,Z1286⟩,Z1827,Z2427⟩,⟨⟨(R Z763 u8 8),Z3470,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1439,Z4115,Z1439,Z1439⟩,Z1958,(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2784,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z973,Z3689,Z973,Z973⟩,Z1575,Z2255⟩,⟨⟨Z528,(R u57 Z3123 57),Z528,Z528⟩,⟨(R u7 Z1113 7),Z3837,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1725,Z2363⟩,⟨⟨(R u6 Z650 6),Z3333,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1354 91),Z4053,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z1846,Z2464⟩,⟨⟨Z792,Z3514,Z792,Z792⟩,⟨(R (R Z1479 u89 89) u125 125),Z4131,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u71 Z1999 71),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2819,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z999,Z3735,Z999,Z999⟩,Z1614,Z2271⟩,⟨⟨Z559,(R (R Z3206 u122 122) u125 125),Z559,Z559⟩,⟨(R u71 Z1152 71),Z3874,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,Z2383⟩,⟨⟨(R u7 Z688 7),Z3382,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1393,Z4083,Z1393,Z1393⟩,Z1883,Z2487⟩,⟨⟨Z849,Z3560,Z849,Z849⟩,⟨Z1497,Z4147,Z1497,Z1497⟩,(R (R Z2060 u72 72) u120 120),(R Z2673 u56 56)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R Z2854 u120 120),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1039,Z3769,Z1039,Z1039⟩,Z1636,Z2311⟩,⟨⟨Z578,Z3246,Z578,Z578⟩,⟨(R (R Z1215 u72 72) u120 120),Z4019,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,(R Z1795 u67 67),Z2404⟩,⟨⟨(R u71 Z726 71),Z3425,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1413,Z4099,Z1413,Z1413⟩,(R u6 Z1920 6),Z2551⟩,⟨⟨Z884,Z3606,Z884,Z884⟩,⟨Z1520,(R (R Z4163 u56 56) u120 120),Z1520,Z1520⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2700⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z2752 u113 113) u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u91 Z935 91),Z3651,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1561 91),(R u105 Z2197 105)⟩,⟨⟨Z487,(R (R Z3101 u122 122) u123 123),Z487,Z487⟩,⟨(R u70 Z1086 70),Z3810,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,Z2345⟩,⟨⟨(R Z627 u69 69),(R Z3315 u120 120),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4040,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1831,Z2432⟩,⟨⟨Z771,Z3479,Z771,Z771⟩,⟨Z1450,(R (R Z4119 u56 56) u120 120),Z1450,Z1450⟩,(R u7 Z1968 7),Z2600⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2788,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z978,Z3708,Z978,Z978⟩,Z1584,Z2259⟩,⟨⟨Z538,Z3178,Z538,Z538⟩,⟨(R u7 Z1122 7),Z3854,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1733,Z2368⟩,⟨⟨(R u70 Z661 70),Z3341,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4057,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,Z1850,Z2471⟩,⟨⟨(R u1 Z802 1),Z3521,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1483,Z4135,Z1483,Z1483⟩,(R u71 Z2004 71),Z2647⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z2824,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1003,Z3743,Z1003,Z1003⟩,Z1619,Z2276⟩,⟨⟨Z563,(R Z3210 u122 122),Z563,Z563⟩,⟨Z1158,Z3878,Z1158,Z1158⟩,(R Z1768 u3 3),Z2387⟩,⟨⟨(R u7 Z697 7),Z3388,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1400 u27 27),Z4087,(R Z1400 u27 27),(R Z1400 u27 27)⟩,Z1890,(R u57 Z2497 57)⟩,⟨⟨Z858,Z3568,Z858,Z858⟩,⟨Z1505,Z4151,Z1505,Z1505⟩,(R u121 (R u105 Z2093 105) 121),Z2681⟩⟩,⟨⟨⟨Z450,(R u57 Z2923 57),Z450,Z450⟩,⟨Z1048,Z3775,Z1048,Z1048⟩,Z1640,(R u105 Z2320 105)⟩,⟨⟨Z590,(R (R Z3260 u123 123) u125 125),Z590,Z590⟩,⟨(R u57 Z1234 57),Z4023,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1800,Z2411⟩,⟨⟨(R u71 Z732 71),Z3433,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1417,Z4103,Z1417,Z1417⟩,(R u6 Z1925 6),(R Z2562 u58 58)⟩,⟨⟨(R Z894 u66 66),Z3615,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨Z1526,Z4167,Z1526,Z1526⟩,(R u105 Z2145 105),Z2707⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2760,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z947 u67 67),Z3656,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u91 Z1565 91),(R u105 Z2207 105)⟩,⟨⟨(R u91 Z503 91),(R u57 Z3106 57),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u70 Z1095 70),Z3817,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2353⟩,⟨⟨Z633,Z3319,Z633,Z633⟩,⟨Z1309,(R (R Z4044 u56 56) u120 120),Z1309,Z1309⟩,Z1835,Z2439⟩,⟨⟨Z778,Z3495,Z778,Z778⟩,⟨Z1454,Z4123,Z1454,Z1454⟩,(R u7 Z1976 7),(R Z2616 u59 59)⟩⟩,⟨⟨⟨Z368,(R Z2801 u120 120),Z368,Z368⟩,⟨Z986,Z3715,Z986,Z986⟩,Z1593,Z2263⟩,⟨⟨(R Z551 u44 44),(R Z3182 u64 64),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u7 Z1129 7),Z3861,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1743 u66 66),Z2374⟩,⟨⟨(R u70 Z670 70),Z3357,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4061,Z1375,Z1375⟩,Z1860,Z2477⟩,⟨⟨Z814,Z3531,Z814,Z814⟩,⟨Z1487,Z4139,Z1487,Z1487⟩,Z2016,Z2655⟩⟩,⟨⟨⟨Z424,Z2843,Z424,Z424⟩,⟨Z1019,Z3754,Z1019,Z1019⟩,Z1626,(R Z2299 u41 41)⟩,⟨⟨Z567,Z3227,Z567,Z567⟩,⟨Z1174,Z3882,Z1174,Z1174⟩,Z1775,Z2392⟩,⟨⟨(R u7 Z704 7),Z3412,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u91 Z1405 91),Z4091,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R Z1901 u69 69),(R u57 Z2505 57)⟩,⟨⟨(R Z868 u2 2),Z3582,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1511,Z4155,Z1511,Z1511⟩,(R u121 (R u105 Z2102 105) 121),Z2688⟩⟩,⟨⟨⟨Z459,Z3052,Z459,Z459⟩,⟨(R Z1056 u69 69),Z3782,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1653 1),Z2331⟩,⟨⟨(R Z601 u5 5),Z3293,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1270,Z4027,Z1270,Z1270⟩,Z1806,Z2415⟩,⟨⟨Z746,Z3441,Z746,Z746⟩,⟨Z1421,Z4107,Z1421,Z1421⟩,(R u70 Z1941 70),Z2579⟩,⟨⟨Z899,Z3619,Z899,Z899⟩,Z1531,(R u105 Z2152 105),Z2721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
