import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2470577 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9445818464107209818288) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 3539321) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187765) (lf 122610379350227)) (node (node (lf 1302673) (lf 140204310388959) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 1572999) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728417) (lf 17248788641)) (node (node (lf 84023517438318590189256710) (lf 3211543) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7084346957107568115856) (lf 136349643374616) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 50033081294923) (lf 66528037642343)) (node (node (lf 2080595991) (lf 3195211) (lf 2080595991) (lf 2080595991)) (node (lf 31339772715033) (lf 704584) (lf 31339772715033) (lf 31339772715033)) (lf 16174948557) (lf 132507057823917))) (node (node (node (lf 1089541) (lf 135255098540210) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 3539327) (lf 100616656707747) (lf 100616656707747)) (lf 7084401006900703232156) (lf 68725718605909)) (node (node (lf 1712273) (lf 141304358904001) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 16644104312) (lf 11611234469) (lf 11611234469)) (lf 14161584323) (lf 15369789635)) (node (node (lf 101715631349909) (lf 3457321) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550856883) (lf 139649252048936) (lf 12550856883) (lf 12550856883)) (lf 5167996997) (lf 132506789404901)) (node (node (lf 8191210140627843104918) (lf 3293529) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297257) (lf 14630469718) (lf 136901614297257) (lf 136901614297257)) (lf 14698569875) (lf 16175194343))) (node (node (node (lf 1630343) (lf 140754200477880) (lf 1630343) (lf 1630343)) (node (lf 31338833174565) (lf 1572869) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405495) (lf 16980353237)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 1573009) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 130307497681093)) (node (node (lf 120407194837147) (lf 3522869) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447603) (lf 12214403126) (lf 103916265447603) (lf 103916265447603)) (lf 15906513101) (lf 16040960203)) (node (node (lf 2886000675) (lf 3391845) (lf 2886000675) (lf 2886000675)) (node (lf 9150449853405433495704) (lf 138553766936676) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 990909030104334484) (lf 9372026984762097385646))) (node (node (node (lf 1417349) (lf 1711436585126035516) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 16643981317) (lf 128105521160357) (lf 128105521160357)) (lf 7084410014100092207262) (lf 14967070927)) (node (node (lf 117108525703317) (lf 3260685) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 16644186232) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 13208364209916567142438)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 126456320278586) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966989007) (lf 68727060930605)) (node (node (lf 55528894308389) (lf 3408241) (lf 55528894308389) (lf 55528894308389)) (lf 102816351084699) (lf 8120868937) (lf 132507192107185)))) (node (node (node (node (lf 548899) (lf 1007699) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 3391869) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665325) (lf 121510733439131)) (node (node (lf 1695879) (lf 1153061708850118878) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 14228185172) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 1153043565163184288)) (node (node (lf 711652314142883974) (lf 3244315) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3691421747) (lf 100066832859176) (lf 3691421747) (lf 3691421747)) (lf 113813212455107) (lf 66527500754985)) (node (node (lf 6375596055) (lf 3457359) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119913) (lf 16107044936) (lf 66524279119913) (lf 66524279119913)) (lf 6107603027) (lf 139104127590573))) (node (node (node (lf 565253) (lf 17114783975) (lf 565253) (lf 565253)) (node (lf 127005875314855) (lf 1089553) (lf 127005875314855) (lf 127005875314855)) (lf 9298010295745849426076) (lf 68725718556701)) (node (node (lf 3422724115) (lf 141304224751809) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 17046757502) (lf 12685025453) (lf 12685025453)) (lf 15235342531) (lf 15504007331)) (node (node (lf 828750302635278472) (lf 3195179) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550824083) (lf 12080185396) (lf 12550824083) (lf 12550824083)) (lf 6241787981) (lf 132506789404841)) (node (node (lf 106113677910169) (lf 3490139) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184565) (lf 16643981398) (lf 136902151184565) (lf 136902151184565)) (lf 51132995624981) (lf 140203907735783))) (node (node (node (lf 684626317392527492) (lf 8389615707) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999397) (lf 14227767301) (lf 57728185999397) (lf 57728185999397)) (lf 106115691372719) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 14228267092) (lf 7449600047) (lf 7449600047)) (lf 954875284410613892) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3473719) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 125356540198966) (lf 103915996881045) (lf 103915996881045)) (lf 8707854109071898132676) (lf 16040878251)) (node (node (lf 11476967587) (lf 3359079) (lf 11476967587) (lf 11476967587)) (node (lf 94905178124558541550665770) (lf 138553901154406) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6376054807) (lf 62129856946225))) (node (node (node (lf 1679533) (lf 140754468700348) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 17046683653) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588483047582) (lf 17114587295)) (node (node (lf 7822122132367603810436) (lf 3211535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124826914795126800) (lf 92369177608216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 126457193447558) (lf 128108608413863)) (node (node (lf 10805813403) (lf 3277119) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579116744491030) (lf 139650460008506) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040714443) (lf 13429788193594314162220)) (node (node (lf 95119098552483) (lf 3359091) (lf 95119098552483) (lf 95119098552483)) (lf 846779546229620890) (lf 1549304248285167688) (lf 132507191877809)))) (node (node (node (node (lf 1597573) (lf 679987) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 3506557) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021021) (lf 122610245001371)) (node (node (lf 927837191354318982) (lf 1148553160883421374) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 14630838362) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 6913040483)) (node (node (lf 1253401) (lf 3227941) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 116559507521576) (lf 3959873587) (lf 3959873587)) (lf 13758980291) (lf 62129454227497)) (node (node (lf 12819112095) (lf 3391829) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719541) (lf 14227783764) (lf 106115288719541) (lf 106115288719541)) (lf 5839151171) (lf 62129856897103))) (node (node (node (lf 1613957) (lf 2039929) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 11274616837) (lf 127005875364007) (lf 127005875364007)) (lf 34638576148511) (lf 16980353243)) (node (node (lf 82814444134824463330082835) (lf 17249018097) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 11275477032) (lf 15906349229) (lf 15906349229)) (lf 1613893) (lf 59930162520101)) (node (node (lf 50031738724379) (lf 3211569) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 125356405981236) (lf 29140480991253) (lf 29140480991253)) (lf 7315628109) (lf 136904835899561)) (node (node (lf 10805813401) (lf 3211615) (lf 10805813401) (lf 10805813401)) (node (lf 106115288604825) (lf 126458467762266) (lf 106115288604825) (lf 106115288604825)) (lf 5704818709) (lf 140203907735727))) (node (node (node (lf 630801) (lf 8255135803) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 14630469637) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117023) (lf 52232909938767)) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 14630920282) (lf 16040468655) (lf 16040468655)) (lf 1026937276964839556) (lf 1062975421309026468)) (node (node (lf 837756402579759250) (lf 3277113) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846776247694688404) (lf 138550679928886) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449747535) (lf 130857723052202)) (node (node (lf 12013854883) (lf 3506535) (lf 12013854883) (lf 12013854883)) (node (lf 105016045559979) (lf 139654083887216) (lf 105016045559979) (lf 105016045559979)) (lf 47834326425623) (lf 13577312605488510992432))) (node (node (node (lf 647185) (lf 69826438225983) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 10201653272) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744829) (lf 14967087313)) (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 12886147096) (lf 132503030849709) (lf 132503030849709)) (lf 5436416071) (lf 8781695141208057757862)) (node (node (lf 10805813397) (lf 3195205) (lf 10805813397) (lf 10805813397)) (node (lf 9076653869361651925142) (lf 14631305306) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8781650092566125297862) (lf 16175177901)) (node (node (lf 125905692565667) (lf 3506547) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504349) (lf 52233044189211) (lf 141303419347153)))) (node (node (node (node (lf 1335443) (lf 2023603) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 3408255) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472877) (lf 999920078253801626)) (node (node (lf 663569) (lf 141304358969585) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 15436144742) (lf 4094009381) (lf 4094009381)) (lf 6644359235) (lf 6913024035)) (node (node (lf 3825410069) (lf 3309863) (lf 3825410069) (lf 3825410069)) (node (lf 12282405043) (lf 126455112319016) (lf 12282405043) (lf 12282405043)) (lf 14698537163) (lf 66528037642313)) (node (node (lf 14966579355) (lf 3424599) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719529) (lf 131955623329876) (lf 106115288719529) (lf 106115288719529)) (lf 14698586323) (lf 69826438291535))) (node (node (node (lf 581639) (lf 136905775456441) (lf 581639) (lf 581639)) (node (lf 8486322024707362447494) (lf 12214255621) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216672815) (lf 121510733455517)) (node (node (lf 14161191059) (lf 9482770506747171700928) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 12215001142) (lf 3288719399) (lf 3288719399)) (lf 55530505183301) (lf 13134568226422339960868)) (node (node (lf 10404224882845128286226) (lf 3391797) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 138550545711156) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738507) (lf 1080992019110461608)) (node (node (lf 1335331) (lf 3162467) (lf 1335331) (lf 1335331)) (node (lf 7084382990303170461848) (lf 139652607492186) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 121510330671253) (lf 17114718415))) (node (node (node (lf 9887797121271134814212) (lf 1711436586065690684) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 15435874309) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866543) (lf 69825364451359)) (node (node (lf 99516339626131) (lf 3211529) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 15436226662) (lf 12819226791) (lf 12819226791)) (lf 56629748359235) (lf 56631493189671)) (node (node (lf 1946378261) (lf 3506491) (lf 1946378261) (lf 1946378261)) (node (lf 34638441930791) (lf 116560715481146) (lf 34638441930791) (lf 34638441930791)) (lf 7449862223) (lf 68727060930661)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 103916399583387) (lf 5839167513) (lf 13577312604388730732592))) (node (node (node (lf 385055) (lf 1720444884026638398) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 12214255623) (lf 11745468587) (lf 11745468587)) (lf 141300197744801) (lf 14966988961)) (node (node (lf 47832447000599) (lf 3178773) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751766697) (lf 119856968712216) (lf 106114751766697) (lf 106114751766697)) (lf 4899512329) (lf 62129454243941)) (node (node (lf 14832345237) (lf 3375433) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 16644571256) (lf 1515577) (lf 1515577)) (lf 12396576851988690042896) (lf 16980484301)) (node (node (lf 125906229469349) (lf 3408249) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810925) (lf 104576584825608357357961242) (lf 132506789224625))))) (node (node (node (node (node (lf 286727) (lf 9445818464106941382832) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 3187075) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187757) (lf 122610379350219)) (node (node (lf 1695889) (lf 140204310388927) (lf 1695889) (lf 1695889)) (node (lf 11745452195) (lf 589831) (lf 11745452195) (lf 11745452195)) (lf 7121298999747529801888) (lf 140752388325584)) (node (node (lf 100615582834835) (lf 3227927) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855234388183685070992) (lf 138548666662936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 50032947060803) (lf 62129454243913)) (node (node (lf 4228112411) (lf 3342667) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136297) (lf 14630469704) (lf 66524279136297) (lf 66524279136297)) (lf 1080978823360118928) (lf 139104396091597))) (node (node (node (lf 73733) (lf 17114800375) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 1089543) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697964) (lf 68725718605901)) (node (node (lf 1204243) (lf 17249067201) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 16912449543) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 15369789603)) (node (node (lf 720660063086346376) (lf 3506473) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282388643) (lf 100067638165556) (lf 12282388643) (lf 12282388643)) (lf 6241755211) (lf 136904835916005)) (node (node (lf 88521357631641) (lf 3359067) (lf 88521357631641) (lf 88521357631641)) (node (lf 136901614297241) (lf 15301640278) (lf 136901614297241) (lf 136901614297241)) (lf 981901281160872082) (lf 17114734831))) (node (node (node (lf 40134926082057) (lf 136905708339384) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 1572997) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405487) (lf 14832803997)) (node (node (lf 1220629) (lf 3227907) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 589841) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 130307766132933)) (node (node (lf 102814874558611) (lf 3359031) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 116560447045686) (lf 103915996995733) (lf 103915996995733)) (lf 14832738501) (lf 16040960171)) (node (node (lf 6644097059) (lf 3424613) (lf 6644097059) (lf 6644097059)) (node (lf 1531963) (lf 139653278580836) (lf 1531963) (lf 1531963)) (lf 120960574849172) (lf 1974385))) (node (node (node (lf 1679493) (lf 141304224653501) (lf 1679493) (lf 1679493)) (node (lf 128104447385737) (lf 16644087928) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588751548590) (lf 17114587355)) (node (node (lf 117110136316053) (lf 3293453) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 16912449553) (lf 62125695688745) (lf 62125695688745)) (lf 98530627489893313900199942) (lf 135805726957799)) (node (node (lf 6241361941) (lf 3309885) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947542) (lf 131953878499386) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040730831) (lf 68726792429645)) (node (node (lf 55528894341157) (lf 3441009) (lf 55528894341157) (lf 55528894341157)) (lf 855787295844221098) (lf 5704851481) (lf 141303419363561)))) (node (node (node (node (lf 9518817198302440767492) (lf 1007667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 3416479) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665309) (lf 121510733373595)) (node (node (lf 1433759) (lf 1153061708850118846) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 704519) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 140752388227232)) (node (node (lf 819738705199775878) (lf 3277083) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3959857203) (lf 102265856147496) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 6375858207) (lf 3178833) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119897) (lf 16643981384) (lf 66524279119897) (lf 66524279119897)) (lf 5704933443) (lf 9298240007367613317292))) (node (node (node (lf 1122437) (lf 17114783927) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 1187973) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808193998979228) (lf 12839352759550854397980)) (node (node (lf 5570207763) (lf 17249050865) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 14161633475) (lf 1859779)) (node (node (lf 828750302635262088) (lf 3244331) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 6863008549520194945170) (lf 116560312827956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315529805) (lf 136904835915945)) (node (node (lf 10805829785) (lf 3178845) (lf 10805829785) (lf 10805829785)) (node (lf 101716973658265) (lf 16912449622) (lf 101716973658265) (lf 101716973658265)) (lf 46734814781461) (lf 132507192058063))) (node (node (node (lf 756683911430455428) (lf 8389615675) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57728186064937) (lf 14228168788) (lf 57728186064937) (lf 57728186064937)) (lf 106115691372703) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 704529) (lf 11879702699) (lf 11879702699)) (lf 1026932878448541828) (lf 1062977070778040516)) (node (node (lf 120407194820755) (lf 3522871) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 126456051843126) (lf 846777897163571364) (lf 846777897163571364)) (lf 1695823) (lf 15235375275)) (node (node (lf 12013838499) (lf 3408231) (lf 12013838499) (lf 12013838499)) (node (lf 94905178124558541550665754) (lf 139653412798566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5839052823) (lf 62129722695761))) (node (node (node (lf 918828892453732484) (lf 139104060407996) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 17046741118) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371806279240076607646) (lf 140202699612367)) (node (node (lf 7822230218758660702340) (lf 3244303) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914660876304) (lf 98966247473176) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 126457663250566) (lf 131407143297191)) (node (node (lf 10537361557) (lf 3309887) (lf 10537361557) (lf 10537361557)) (node (lf 101717107859607) (lf 1572936) (lf 101717107859607) (lf 101717107859607)) (lf 14966972615) (lf 16175177957)) (node (node (lf 99517145063587) (lf 3391859) (lf 99517145063587) (lf 99517145063587)) (lf 855786745484361882) (lf 1549304248285069336) (lf 141303419347177)))) (node (node (node (node (lf 1204359) (lf 1666398938913718322) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 3539325) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138605) (lf 120410684874907)) (node (node (lf 1187857) (lf 141304359002361) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 15301640199) (lf 3288703013) (lf 3288703013)) (lf 5570601027) (lf 6778806339)) (node (node (lf 13745439023113) (lf 3309861) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405347) (lf 11274993704) (lf 3691405347) (lf 3691405347)) (lf 14698520779) (lf 66527500738633)) (node (node (lf 14966595743) (lf 3424597) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974313) (lf 119860995244116) (lf 101717107974313) (lf 101717107974313)) (lf 5839151123) (lf 62129856897071))) (node (node (node (lf 73735) (lf 206716307046456) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 11275378728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705591) (lf 14832853149)) (node (node (lf 10134659219) (lf 141303956250817) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 12080021521) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530236715075) (lf 13134568226422340206660)) (node (node (lf 50029859659795) (lf 3244337) (lf 50029859659795) (lf 50029859659795)) (node (lf 33538930286629) (lf 126455917625396) (lf 33538930286629) (lf 33538930286629)) (lf 100344827939109294114947140) (lf 136905372803241)) (node (node (lf 12953329821) (lf 3318163) (lf 12953329821) (lf 12953329821)) (node (lf 136902151184553) (lf 131956025983066) (lf 136902151184553) (lf 136902151184553)) (lf 51132995510293) (lf 17114718439))) (node (node (node (lf 368669) (lf 2072701) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 14630821978) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309487) (lf 69825364451415)) (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 1892455)) (node (node (lf 981871590655615122) (lf 3359035) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 139650191573046) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 129757540335786)) (node (node (lf 12013887651) (lf 3539303) (lf 12013887651) (lf 12013887651)) (node (lf 105016045559963) (lf 138555109113976) (lf 105016045559963) (lf 105016045559963)) (lf 12617996332616565440534) (lf 111225344864161882050265136))) (node (node (node (lf 253959) (lf 1720444884832075870) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 11274616839) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 17248805085)) (node (node (lf 30238247673875) (lf 3473683) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751783081) (lf 10201137176) (lf 106114751783081) (lf 106114751783081)) (lf 44535120453641) (lf 9076843046387410583718)) (node (node (lf 12684894365) (lf 3227973) (lf 12684894365) (lf 12684894365)) (node (lf 9076626847213796245654) (lf 15302393956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1712209) (lf 16980484325)) (node (node (lf 125906229436579) (lf 3539315) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860085) (lf 51133398278171) (lf 132507057660081)))) (node (node (node (node (lf 1597587) (lf 1859795) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 3441023) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472861) (lf 990912328639266970)) (node (node (lf 1187977) (lf 17249067257) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 16107044871) (lf 7315234853) (lf 7315234853)) (lf 6644392003) (lf 13060754226330580041762)) (node (node (lf 88520954929301) (lf 3375401) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 131952670539816) (lf 12550840499) (lf 12550840499)) (lf 14698504387) (lf 66528037642281)) (node (node (lf 12819095703) (lf 3490135) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 136353669906516) (lf 106115288719513) (lf 106115288719513)) (lf 14295916739) (lf 69826438291503))) (node (node (node (lf 1122439) (lf 141303956185273) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 12214902838) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672799) (lf 139103053766861)) (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 12482723857) (lf 4228259887) (lf 4228259887)) (lf 55531042054213) (lf 130307766132963)) (node (node (lf 10404368998033204142098) (lf 3424565) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 139650057355316) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480331) (lf 1117020816129425576)) (node (node (lf 2617548835) (lf 3195235) (lf 2617548835) (lf 2617548835)) (node (lf 9150449853405433594024) (lf 126459138850916) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 120960574963908) (lf 17114718383))) (node (node (node (lf 1286289) (lf 1711436586065559612) (lf 1286289) (lf 1286289)) (node (lf 128104447402121) (lf 15436128358) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866527) (lf 69825364418639)) (node (node (lf 117108525670547) (lf 3178765) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 16107044881) (lf 16040452263) (lf 16040452263)) (lf 56630151028807) (lf 13208364209916567371846)) (node (node (lf 4093878299) (lf 3522875) (lf 4093878299) (lf 4093878299)) (node (lf 34638441930775) (lf 12482953274) (lf 34638441930775) (lf 34638441930775)) (lf 100949364644900102929465414) (lf 62129722662989)) (node (node (lf 29139809902627) (lf 3309935) (lf 29139809902627) (lf 29139809902627)) (lf 105015911276715) (lf 8120885321) (lf 132507192107241))) (node (node (node (lf 647199) (lf 14093884496544365527102) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 12214919222) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 17248805025)) (node (node (lf 47832446984211) (lf 3195157) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 125354526933016) (lf 132503030833321) (lf 132503030833321)) (lf 5436416009) (lf 66527500755045)) (node (node (lf 14832607389) (lf 3424585) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813353) (lf 16913006716) (lf 31339772813353) (lf 31339772813353)) (lf 14027448525) (lf 16980484269)) (node (node (lf 125906229502117) (lf 3424633) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810909) (lf 104576584825608357357895706) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 286739) (lf 9445818463007429755056) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 3219847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187741) (lf 122610379350171)) (node (node (lf 1302663) (lf 140204310257855) (lf 1302663) (lf 1302663)) (node (lf 12550791339) (lf 1105992) (lf 12550791339) (lf 12550791339)) (lf 9445602264933595545776) (lf 122060556337312)) (node (node (lf 100615985504407) (lf 3162395) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497287824) (lf 139648178307096) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 50033081278531) (lf 62129454243881)) (node (node (lf 6375596059) (lf 3457357) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136281) (lf 15301640264) (lf 66524279136281) (lf 66524279136281)) (lf 1728595) (lf 139104396091565))) (node (node (node (lf 172037) (lf 16712130791) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 1106053) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401697948) (lf 68725718605853)) (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 16912539772) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 1892579)) (node (node (lf 828750302635278484) (lf 3522857) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12282388627) (lf 102266661453876) (lf 12282388627) (lf 12282388627)) (lf 7315497035) (lf 128108608659625)) (node (node (lf 106113677910173) (lf 3391835) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288703145) (lf 15435874390) (lf 106115288703145) (lf 106115288703145)) (lf 1744981) (lf 16175194319))) (node (node (node (lf 79790579942186610048679940) (lf 140754200363192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 589829) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405471) (lf 16980353229)) (node (node (lf 29138736029715) (lf 3260675) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 1187912) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 130307766132901)) (node (node (lf 120407060603027) (lf 3408183) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 12214517814) (lf 99517816152213) (lf 99517816152213)) (lf 15906480325) (lf 15906463915)) (node (node (lf 6644129827) (lf 3457381) (lf 6644129827) (lf 6644129827)) (node (lf 34638710399003) (lf 131956831289446) (lf 34638710399003) (lf 34638710399003)) (lf 6376054867) (lf 62129856946281))) (node (node (node (lf 1417373) (lf 140754468831452) (lf 1417373) (lf 1417373)) (node (lf 128104984289417) (lf 16912449541) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588751548574) (lf 14967070879)) (node (node (lf 117110136348821) (lf 3326221) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 16912621692) (lf 62125695672361) (lf 62125695672361)) (lf 127007486173379) (lf 131407277777095)) (node (node (lf 6241624093) (lf 3162431) (lf 6241624093) (lf 6241624093)) (node (lf 11437233557518980268054) (lf 136351925076026) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 13893198023) (lf 68726792429613)) (node (node (lf 88253503491431971867082756) (lf 3457393) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844221082) (lf 8120868889) (lf 132507192074449)))) (node (node (node (node (lf 1204357) (lf 811091) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 3441021) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021045) (lf 122610245066955)) (node (node (lf 1695903) (lf 1153061708849987774) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 1106006) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 140752254009504)) (node (node (lf 819742003801809030) (lf 3490077) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3557187619) (lf 12886278184) (lf 3557187619) (lf 3557187619)) (lf 13893214411) (lf 66528037642341)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 16912449608) (lf 66524279021593) (lf 66524279021593)) (lf 5704933395) (lf 1957999))) (node (node (node (lf 1220741) (lf 16577781943) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 10200743941) (lf 127005338427555) (lf 127005338427555)) (lf 1564735) (lf 14832853205)) (node (node (lf 1812127763) (lf 141304224686273) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 15235375299) (lf 1859747)) (node (node (lf 1269787) (lf 3309867) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 12080300084) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 136905372803301)) (node (node (lf 12953329823) (lf 3277149) (lf 12953329823) (lf 12953329823)) (node (lf 136901614280873) (lf 17046683734) (lf 136901614280873) (lf 136901614280873)) (lf 6241820741) (lf 132507192058031))) (node (node (node (lf 237585) (lf 8523833435) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 704517) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117047) (lf 9298154428528259072156)) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 1187926) (lf 11879702695) (lf 11879702695)) (lf 1026937276495052932) (lf 1062977070778040484)) (node (node (lf 120409073901723) (lf 3178809) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 131953610063926) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436465223) (lf 130857723248842)) (node (node (lf 15235063971) (lf 3424615) (lf 15235063971) (lf 15235063971)) (node (lf 94905178115550791936065562) (lf 136355548954736) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 52232641470535) (lf 62129722499121))) (node (node (node (lf 253969) (lf 1153060608667254972) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 1187975) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421881) (lf 140202699612319)) (node (node (lf 7822230220957683957892) (lf 3260687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 100065759117336) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453701) (lf 9076870068535266394310)) (node (node (lf 12684861595) (lf 3350935) (lf 12684861595) (lf 12684861595)) (node (lf 7010591510958326464662) (lf 14228652116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040714439) (lf 16980517101)) (node (node (lf 125905424130211) (lf 3424627) (lf 125905424130211) (lf 125905424130211)) (lf 1548349) (lf 1549304248150851608) (lf 132507057856721)))) (node (node (node (node (lf 1335431) (lf 2023651) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 3359103) (lf 56628540137507) (lf 56628540137507)) (lf 106115557138589) (lf 999920078253867210)) (node (node (lf 139273) (lf 17249067261) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 15301927012) (lf 4094042157) (lf 4094042157)) (lf 6644342851) (lf 6778806307)) (node (node (lf 1677910037) (lf 3211559) (lf 1677910037) (lf 1677910037)) (node (lf 3959840803) (lf 119858042454056) (lf 3959840803) (lf 3959840803)) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 10671579287) (lf 3359063) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974297) (lf 125358553464916) (lf 101717107974297) (lf 101717107974297)) (lf 6107586627) (lf 69826572574799))) (node (node (node (lf 188423) (lf 141303956300009) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 12080021509) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705583) (lf 121510733455565)) (node (node (lf 10403094675) (lf 17249018049) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 55530505150531) (lf 13134568226422340206628)) (node (node (lf 50031738740763) (lf 3309873) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286613) (lf 131953475846196) (lf 33538930286613) (lf 33538930286613)) (lf 14027432139) (lf 1117024664621465828)) (node (node (lf 12953329817) (lf 3342687) (lf 12953329817) (lf 12953329817)) (node (lf 136902151184537) (lf 136354072559706) (lf 136902151184537) (lf 136902151184537)) (lf 12544200348022960848916) (lf 16040911055))) (node (node (node (lf 630813) (lf 68726792364093) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 15301640197) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015911309471) (lf 52232909938719)) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 43435608825923) (lf 61029942616103)) (node (node (lf 1286173) (lf 3391803) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 12886425658) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 130857051963562)) (node (node (lf 15235113123) (lf 3309933) (lf 15235113123) (lf 15235113123)) (node (lf 103916399648939) (lf 139654620758136) (lf 103916399648939) (lf 103916399648939)) (lf 5839167561) (lf 13577312605488510795824))) (node (node (node (lf 385031) (lf 1720444884832075838) (lf 385031) (lf 385031)) (node (lf 1342097980676988962) (lf 11275395112) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197744825) (lf 14967087265)) (node (node (lf 47830433718291) (lf 3490067) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849705) (lf 116558433779736) (lf 132503030849705) (lf 132503030849705)) (lf 5436416069) (lf 9076870067985174806694)) (node (node (lf 14832378013) (lf 3342661) (lf 14832378013) (lf 14832378013)) (node (lf 9076653869361651826838) (lf 15436611686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 62127843434569) (lf 15906676941)) (node (node (lf 99517413531813) (lf 3252619) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 52232909905947) (lf 141303419314385)))) (node (node (node (node (lf 1597603) (lf 1859763) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 3473791) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100905971885) (lf 999919527894007962)) (node (node (lf 1319057) (lf 141304358969537) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 16107233392) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 15504023779)) (node (node (lf 84122774184073) (lf 3408169) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 136350717116456) (lf 12148170915) (lf 12148170915)) (lf 981897982156300482) (lf 62129453998121)) (node (node (lf 14966579351) (lf 3539287) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184567) (lf 138552693194836) (lf 136902151184567) (lf 136902151184567)) (lf 14295916691) (lf 13503521126143398363182))) (node (node (node (lf 1237127) (lf 140754200477928) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 12482723845) (lf 1384489) (lf 1384489)) (lf 11732412989545260630046) (lf 139103053766813)) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 12483436602) (lf 7449485359) (lf 7449485359)) (lf 55531042086981) (lf 128108474425541)) (node (node (lf 87421711769747) (lf 3473717) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464594523139899412) (lf 102266795671606) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432133) (lf 1117024664621465768)) (node (node (lf 2885984291) (lf 3342691) (lf 2885984291) (lf 2885984291)) (node (lf 9150449853405433594008) (lf 131956697071716) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 120960574963860) (lf 140203773452495))) (node (node (node (lf 1417361) (lf 14020088513050138345532) (lf 1417361) (lf 1417361)) (node (lf 97318121808009) (lf 16107044869) (lf 97318121808009) (lf 97318121808009)) (lf 140200551833775) (lf 69825364418591)) (node (node (lf 117110136283283) (lf 3195149) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 16107315312) (lf 16040583343) (lf 16040583343)) (lf 56630687899719) (lf 13208364209916567371814)) (node (node (lf 6241361947) (lf 3178813) (lf 6241361947) (lf 6241361947)) (node (lf 31339772698647) (lf 119859250413626) (lf 31339772698647) (lf 31339772698647)) (lf 14027448523) (lf 62129722662957)) (node (node (lf 55528894275619) (lf 3342703) (lf 55528894275619) (lf 55528894275619)) (lf 105015911276699) (lf 5839069209) (lf 141303419363565))) (node (node (node (lf 647215) (lf 141304358887647) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 12483354682) (lf 11611234467) (lf 11611234467)) (lf 141300197728441) (lf 17248788689)) (node (node (lf 47832447049751) (lf 3227925) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 126454038577176) (lf 132504104607917) (lf 132504104607917)) (lf 99135754491495030974873608) (lf 57731273498697)) (node (node (lf 8117414157133615939732) (lf 3490121) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813337) (lf 17047224446) (lf 31339772813337) (lf 31339772813337)) (lf 132505178595533) (lf 139104396091621)) (node (node (lf 6641602578041397330052) (lf 3449251) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11658617006051033448476) (lf 104576584816600607743361050) (lf 9445818464107210014896))))) (node (node (node (node (node (lf 548883) (lf 1007715) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 3375485) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 121510733439179)) (node (node (lf 1433735) (lf 140203773386943) (lf 1433735) (lf 1433735)) (node (lf 12550758563) (lf 14227767303) (lf 12550758563) (lf 12550758563)) (lf 9445602264933595545760) (lf 140752388325536)) (node (node (lf 100615985488019) (lf 3195163) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 98967321215016) (lf 1466419) (lf 1466419)) (lf 1486230763086635074) (lf 66527500755017)) (node (node (lf 4228112407) (lf 3359055) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 15435874376) (lf 31339638497305) (lf 31339638497305)) (lf 5839167571) (lf 139104127590605))) (node (node (node (lf 303109) (lf 16712130743) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 1187845) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401632412) (lf 68725718556749)) (node (node (lf 1812111379) (lf 17249050873) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 17046683655) (lf 11879686309) (lf 11879686309)) (lf 14161600707) (lf 15504007363)) (node (node (lf 828746454143238280) (lf 3162411) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550824099) (lf 12886376500) (lf 12550824099) (lf 12550824099)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 10805829789) (lf 3440987) (lf 10805829789) (lf 10805829789)) (node (lf 106115288703129) (lf 16107044950) (lf 106115288703129) (lf 106115288703129)) (lf 51132995625029) (lf 16175194287))) (node (node (node (lf 79791760533807327459983364) (lf 8523849851) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 1089608) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117051) (lf 16980353181)) (node (node (lf 29139004465171) (lf 3293443) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 14227767313) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 3424567) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 119858981978166) (lf 103916265447573) (lf 103916265447573)) (lf 15906611405) (lf 16040878283)) (node (node (lf 11208532131) (lf 3539301) (lf 11208532131) (lf 11208532131)) (node (lf 34638576115739) (lf 136354877866086) (lf 34638576115739) (lf 34638576115739)) (lf 6376054855) (lf 62129856946257))) (node (node (node (lf 1679517) (lf 140754468831420) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 16912523388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751483038) (lf 17114587343)) (node (node (lf 6641530511650192507012) (lf 3162383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11215841098488869093392) (lf 17046683665) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 113263053914246) (lf 131407277777063)) (node (node (lf 85837127663781805736280084) (lf 3211583) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835849238) (lf 138550948364346) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966972619) (lf 13429734148748914294828)) (node (node (lf 88255274378863047984037892) (lf 3482023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295844155546) (lf 8120770585) (lf 132507192074417)))) (node (node (node (node (lf 1335429) (lf 811059) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 3473789) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021037) (lf 122610245066907)) (node (node (lf 1695919) (lf 1153061708313116862) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 14630469639) (lf 3020251173) (lf 3020251173)) (lf 4765294659) (lf 1859683)) (node (node (lf 819742003734659206) (lf 3178789) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187603) (lf 11274879016) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 62129454227529)) (node (node (lf 10805829783) (lf 3342673) (lf 10805829783) (lf 10805829783)) (node (lf 11511308765289750265880) (lf 17046683720) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6107619411) (lf 69826572574823))) (node (node (node (lf 1351813) (lf 1144050661371723958) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 10201636888) (lf 127005875298467) (lf 127005875298467)) (lf 34638576148527) (lf 14832853197)) (node (node (lf 5570256915) (lf 17249050817) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 8338874188302428700867) (lf 1876069)) (node (node (lf 32437673631771) (lf 3178801) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661834789) (lf 119858847760436) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 132506789388457)) (node (node (lf 106113677893785) (lf 3342685) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614280857) (lf 125358956118106) (lf 136901614280857) (lf 136901614280857)) (lf 6241820693) (lf 140203907735759))) (node (node (node (lf 368657) (lf 8523833403) (lf 368657) (lf 368657)) (node (lf 89464347790445215167578120) (lf 1089622) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117039) (lf 1826911)) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 14630469649) (lf 12819243183) (lf 12819243183)) (lf 8412670172895966150788) (lf 1044961022799544484)) (node (node (lf 120409073868947) (lf 3211577) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 136351656640566) (lf 828761849185206420) (lf 828761849185206420)) (lf 6376005711) (lf 130857723248810)) (node (node (lf 11476983971) (lf 3457383) (lf 11476983971) (lf 11476983971)) (node (lf 94905178124557991190806554) (lf 138554572243056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 52232641470487) (lf 13577312605488510992464))) (node (node (node (lf 385041) (lf 2089087) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 10200743943) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421857) (lf 1144036915530023070)) (node (node (lf 7822230220957885309060) (lf 3293455) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 102264782405656) (lf 106114751783085) (lf 106114751783085)) (lf 4899528773) (lf 9076870068535266394278)) (node (node (lf 14832345243) (lf 3547567) (lf 14832345243) (lf 14832345243)) (node (lf 9076653869361651925158) (lf 1572950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040845519) (lf 16175177933)) (node (node (lf 99517413499043) (lf 3473779) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504365) (lf 1794139) (lf 132507057856689)))) (node (node (node (node (lf 1597575) (lf 2023635) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 3383707) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472885) (lf 999920078253867162)) (node (node (lf 401425) (lf 141304359002305) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 15435874311) (lf 7315267629) (lf 7315267629)) (lf 5033746499) (lf 6913024067)) (node (node (lf 1677893641) (lf 3227943) (lf 1677893641) (lf 1677893641)) (node (lf 3959840787) (lf 125355600674856) (lf 3959840787) (lf 3959840787)) (lf 13893198019) (lf 57731139051561)) (node (node (lf 12819095707) (lf 3408215) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297269) (lf 126458065109076) (lf 136901614297269) (lf 136901614297269)) (lf 6107586579) (lf 69826572574767))) (node (node (node (lf 319495) (lf 141303956299961) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 12080685108) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705567) (lf 139103053766869)) (node (node (lf 12013707411) (lf 17248952513) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 12214255633) (lf 3288719403) (lf 3288719403)) (lf 55531042021443) (lf 13134550210374361710628)) (node (node (lf 50031738707987) (lf 3375413) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 136351522422836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13758980293) (lf 9150666052579048063144)) (node (node (lf 7084274890716363292816) (lf 3514795) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614182553) (lf 138553095848026) (lf 136901614182553) (lf 136901614182553)) (lf 121510330785941) (lf 16040911023))) (node (node (node (lf 630829) (lf 1711436586065690716) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 15301910628) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866551) (lf 69825364451407)) (node (node (lf 117108257235091) (lf 3178761) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 15435874321) (lf 16040452267) (lf 16040452267)) (lf 47833655337027) (lf 61029808365607)) (node (node (lf 2214830107) (lf 3440955) (lf 2214830107) (lf 2214830107)) (node (lf 31339772796951) (lf 12482838586) (lf 31339772796951) (lf 31339772796951)) (lf 7449731143) (lf 1941613)) (node (node (lf 8338730055520019054755) (lf 3342701) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399648923) (lf 139654889193596) (lf 103916399648923) (lf 103916399648923)) (lf 8120885333) (lf 13577312605488242360368))) (node (node (node (lf 647175) (lf 1720444884831944766) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 12080701492) (lf 102816082665643) (lf 102816082665643)) (lf 106115691323553) (lf 17248805073)) (node (node (lf 30238650343447) (lf 3522835) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 10201251864) (lf 132504104607919) (lf 132504104607919)) (lf 44535120437257) (lf 1908841)) (node (node (lf 12684861589) (lf 3211591) (lf 12684861589) (lf 12684861589)) (node (lf 9076653868811560468630) (lf 16107700336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 62127843418185) (lf 15906676909)) (node (node (lf 125905692598437) (lf 3375481) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860061) (lf 104576584825608357357961290) (lf 141303419314353)))) (node (node (node (node (lf 873787397950718084) (lf 1728691) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 3506559) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 1810525)) (node (node (lf 1450129) (lf 17249067249) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 16643981319) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 1876195)) (node (node (lf 88520954912905) (lf 3424553) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170899) (lf 138549740404776) (lf 12148170899) (lf 12148170899)) (lf 1679437) (lf 66527500509225)) (node (node (lf 14966841503) (lf 3178841) (lf 14966841503) (lf 14966841503)) (node (lf 101717107875993) (lf 139652204838996) (lf 101717107875993) (lf 101717107875993)) (lf 14698569923) (lf 13503584176538181550126))) (node (node (node (lf 1368199) (lf 1153058410315186360) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 12483338298) (lf 26940786663461) (lf 26940786663461)) (lf 11732696719070832476190) (lf 14832804045)) (node (node (lf 12013756563) (lf 3195139) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 1572881) (lf 3154468903) (lf 3154468903)) (lf 97926090784102505085681668) (lf 128108474425509)) (node (node (lf 102815008792731) (lf 3506485) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 12886392886) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832771277) (lf 1117024664621449384)) (node (node (lf 6644080675) (lf 3375461) (lf 6644080675) (lf 6644080675)) (node (lf 9150418326558640242840) (lf 136354743648356) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 117112082825364) (lf 140203773452463))) (node (node (node (lf 1286277) (lf 14020088513050138345532) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 16107217008) (lf 128104984289445) (lf 128104984289445)) (lf 140200551833759) (lf 12913148743045081579550)) (node (node (lf 99516339658901) (lf 3244301) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 16643981329) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687883331) (lf 13208337187768711561254)) (node (node (lf 2214830101) (lf 3195197) (lf 2214830101) (lf 2214830101)) (node (lf 34638307581975) (lf 125356808634426) (lf 34638307581975) (lf 34638307581975)) (lf 14027448519) (lf 68727060930637)) (node (node (lf 29140078370853) (lf 3375473) (lf 29140078370853) (lf 29140078370853)) (lf 105015911211163) (lf 8120885273) (lf 132507192107217))) (node (node (node (lf 9961593105864873607174) (lf 141304358756543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12550774955) (lf 1572871) (lf 12550774955) (lf 12550774955)) (lf 106115557105825) (lf 14832771233)) (node (node (lf 84022336846697872777953286) (lf 3277077) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607913) (lf 131951596797976) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 57731273498665)) (node (node (lf 1302559) (lf 3162443) (lf 1302559) (lf 1302559)) (node (lf 66524279136309) (lf 14227767368) (lf 66524279136309) (lf 66524279136309)) (lf 16174948559) (lf 132507057823949)) (node (node (lf 8412490009117514285188) (lf 3473785) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11658900734477227884572) (lf 104576584825607806998102042) (lf 8892402629997261095088))))))
set_option maxRecDepth 524288 in
private def p2470577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x359e61e86b49acb08bc37a4d638c6221a26b0c0f915592fc65f889c29abf10b42198489080e2af26aec4b90d65307e2c888bc917f281445f48c1918212dc60f4c11982201fa6adc0cb0671356646d80589aaf193c3444bf397e627ea6aac4bb0d65302e21683e2917b22f46054d53819a0ce26a8c07f0f3a23bc4d989da9a9f280c4bf4425893e14dc2674423884a0194211436b838e0dac1a74cb18b32185a3c1c8ad1a9e325c3c18cb09a9f21a4433864b19a93536423885b140e235450a8bfa99eb160467a4d4b845209ba64bc41b192d35262a0853d0d95351e3d6822d0ddd35161cc836e9a87350c322878710c9350e65d8d4190ca219c3238c969a7f310c28e4d3d8a86132269dc543099d34be6978d399a722c3c3888b849a731c743878b169a6f1eb44014d2f9a5e2ef269ac69d0d9d1e1669887850f06306c0358d33883621a2698c86510ce106460d4d2f97121c5c58d4d2d9a562e1c38b8b189a571bf437f8b0e983718f460d4d29889a2232693c417069934963d086ec928327fc41948d39282234c4194d1f85f209c2671c2070de9289e156806a92730ebc42048cf94c2233c68f83791a4a1bdc6938827104a28e45268a5906ba289c51a837b14621cc449c8a54944f29346718a271459349e1bc88409a4b0de44224d2190ae34766448a0698c729244e2cc63149924e6522869109ba31fc68d86de919f298468f8d1d146a338c5168027004a34946938827104a28e452c8309067624e449e88cb119e24744e288450dee31fc52a8731148a34845184d2799c628b4692884098931e8c6244d1f9a3e2982692c3b51481348e50b89be9a43009c01182110e1609424ccc9fd133134765268ce3145a347c68e4995942e265268fc8b5148134761d78841144f289c5248c638baa2912513c819144e00840718c63069a0ab41a74d1b98ca26fa68cca5918fe295268bc07f087a25a647689d912d1257e502895e9a2b1db44324d1389ba1b6a688c69f1041343e3b586cc99b7153c66d4c9f874a327a469c8d31401343618d84010695342e1d282ff090523c64da88c980fe23244784d0987e60f2a683c81d0e9d3416184833a9a070e5c4214ce399c62932680c40d10d533fe0a783ea99fb1dfc035492591a6249267dc79910e5247e4fe891e99f333cc42d4cf7926e0cea63fc029004e31fa67ac77f100933563c18cd499e72fc449d4cf18f1e33be34886da99db1374675c6910dbd33a6348878f0df21b72662c4411989339e11486ee99cb0c8422b83e499c717745224ce185b2024266fc727107933761cb884099b715444394cd98752210266bca0b1271270650589c099ab1e140354cd39806246a646cbeb0f1e3232668c78f10e9333e46689fa920b280c4824cc98c9e33222acc8770ab221d2483ca05120d33363ac86f918b9332e3ca88729993235450a8876998f0bfc2454cc586420dc2661c6670f722222660c9ff186a1b7265fc4c700d524864678920997b204c49b8a1713d132ee3c4806a99731cac65bc3b3107d32d649b88d5142a21ca659c64f10e532c63248864995f216c656c9f91957282c5044ca9916a20f2653cc89126d329660189369947111c5fe4ca186320e441b84c7d98fa248264fc2ff0919326e2cc8c9a993b146c30e4c9b8c5a185a64cc8d31281325e20c806a992b27e450589390675324e45488409323282c4c84c91875a210a647cc2d1279323643a8c8b93ee322650b8a14990f1d6452a4c8598ca27da641c9fb13fa278a640c4db0db531fe34886b698fb279c4ff491793ea245a63dc39d107d31e63d086ee98ef0f244a9c8d512a531d601380250675248e1ce884091a32344491497d8e4620f2468c8d112f931ce3b9886698e30ea4459883e91d301fc47488c1125209d261dcc3b127131be18c8827072e0dca636c8b1107931ae20b886698d30c2c1f9833698cf0c241bd821106761b7c49b8c65942e2722631c819102e16f42df834d02f631862a1806a98bf12ec35b4c5d8d221ad262dc8231136210262cc41300d5310e29c8c4298af1b3c36685450f0201aa62ac6cf0d9a15142644c4b8ada312a629c2870ea93146111872b0de5313e3d08754989b20944104c4b85ba0242624c82311322222623c53b054a01aa622c53b0c35310e29d88649883207c1eb8616987f1a8c4104c3d938230ee50589f897f303f407d8bf898730d8436e8c37929230d64f389ce986707643684c3187ca067c30b4c2f829e185a616c8cf138930ae07c8362985308441b04c278a8e1d32612c8cb12720ce2611c82918431a944104c1f917e002a60ec6d10d961cc40fe4c1b8c7601aa60cc4111801305e3a78755056214ec0354c15896216fa609c2d903ad30464748c0f80b2237646088dc981b22f40648c0b9176002a604c6ab0a361d4a603c00b00b222ec50188da980b0d844fb8c03942e250a600c77b0ef201aa5ffc5190cd618525fec31b08020f925fdc43310e92fe610a821717ef002c03f88bf140a23a25fac8e900fd2fce42b8bf1919a28325f7c81317ce27a450b89f697db128c24f874c97d71c044194be984521bca5f3c70d10652f9606e85be97c707ac1a74be1972e1c045cc4bdf9682176c5a24bdd967e0dfc5934bdb97b62efc5e386f917992f6e5ed8bbb0e022ef25edc6fb0e1a2f125ecc02d016a05ac0a8808100d5) (q (ReplayFast.packedGroup 6 0xde41bf8a08927727f449d4e3f8ca62e4a71ec1f70d9938de4e488b317322dfc3818e37172d38ee0b484869973209465c4e398dee210a71bc9c90dee0ecc7064e3583320f92719c5810d1138c63b7877100d538be60088669c5b09fc1f148e791ce01fa715c50d0e9938a62a186d09c4f22dc5cc4e2587f6216a711c2c9058e0d82065c0cb07f60ce2710c1f704fe0aca4e4c9c91bfd37860b18338942b278c4ef89fd142e27344fd8a15106621d41bf8359165637847018b9491c701644d988e29c3f0ecc4224e018ffa15044014a099c062caa4e4c3b3116a21145258ac9076622d470f8b9d17222dfc398872b0e662e545cb8b9909ba38845cf8cf1139627245058a171412277c7004e2189ba1a445258ac91c3e2e743ac882311161e3468d86db1392285c4ef84f50f9d270e4fe89c3139a1acc2768cf09c3f101c4338869090a121c155854702ea01aa6f5cdeb0f9d38764238858917f22fc0054e1b8bbe2e4246ec2e700b223744984d079a0e0f8a4b9c9f512e5386615d82b906c1385e1f683e29c2b030c19c4971940a25c22a8c5510fb1384e0e881cf07c538463ab8e0f8d3e1b32706c8251085382e15083e29c131ecc4484e07842a1a6436e49698f221e4c03f8969087d381614383e29c0707e46864e018f1e211c3ac87d110b20b841f684849bff37cc5cd4dfd9722177c57a4dfb8e6620fa6fcc731107d37de3ac88589b5736ac4e44df58bba2dfa6f9cb911be3176c5bf4def8b1e2e4a6f6c7d11bd721646f4ccab13c1379e1f583e302da305a6f2c7570e9d33f63c08cfc9bc71ad435c8693097d3786348878f0db9377e114836e9bbb0c4421983ca9bb72fec59f4dd9845e0dda232c5990c6e21a465884638c2a0ac40b68c4300d50dd6232808b08c50db61ba881906d9339e4168ce69baf10ec32e8876939f36bc5fd480b8dc227344e789fd13ce286c4a4880b10e9375661d83369ba7192c324806a9ba31914323806a9b9f11f4238836e9b9b019c0348420990b1bec4198c850dbd372e1a7834b02ee03a26e4c44b020a0dc262acc5500621b3a4f5c9eb1025371e0f686cc9873084461c4ce1807e33826e2c02d006216fa6e1c30b06122cf26dfc1e11b7e364a6e0c8231751239e50188e69b7f323c19b4d1b8db6346c3594dbd805a00c42e04dbb86160cda6dbc84710ad36d637c86b29b63208c444499393fa264a6cec3e1104136464fe89c298cf07846334d7f913a21026b8c6910dfe36426b5c8470eb233c46d8885692f727f44bd494b92de252a6b0c74b07d502fe05f81509abf0c644104d558d221d646aa4cdf8f1a1d3a645c1e106752fe66458872957b027c04e842d157a35ac2454ad9904a337a55ec09f013a357a4f2cd7f10e525fe28e874c928710b41b748eb8636344242ecacd00b6028404e868b158222d442e48db991620ca46aca1d0fae23364f389e49197229c41e4881863e208243fc69d03f21c9436745a3803200742d1486186c62fe41b047a991d601fa339c7a3111d090e39086ca8107016446d8a0312fe141a040c8290f66222202ec28707d5016e560808111022b846ce8ab9113a208c0418ae5159a187c02d842d088e2af4425831100ba33b442d8ab507da0ea443f405d940e23544a1884106f20ed46b0836280b72b34040888115c2367455c889d104619cc56e8083013e027402e805b091612241bc83a907660ed41f68429156a2ac4556888b061203e43c687a9140e282450688d5119623344a189e112760d9419b821103b20784121823f15b22b543e887230d3a1d5c36647a981020fb46b8867315ba020c572861f10b6218442487570eb22b4456a869f0c061ea41ea87529b3b227404f809d089a0e74245487f813e0274241887f091933b642583f310b522066da8acc8f531664301882111021d32339c67301060204566861f0f522b0242ecdb515c1202e40583608f532b94050809f013a36ec55c87a91b3a122c2468887088e0fb44018801157a1bdc3ab884b10ba281c46a89c91b6a2b84393872d0e662b6456a8ab1158a08446764d9d87520e9c57085df15591ea657280a1013e027402e805b156a1ea44438885088e200455e84290eae212c1f9848d10be28346da88cd15c2270c1d98d9d15611ea66dd8ab9156a0c24572809f013a122c244837907da36dc5038db511aa2b844a1882307660ed44458ab1155a1ea407c8ad904220d926dbc0a1013e36dc4304dbb905611346dcc7a3111536de3ab87a3100136d62ed8ac4810719046b840819ae2020c040862d0cdd2fce5f3875917e536ce6bf86e09b6331945034daf8f9e36b650a8dab942e277a6d4c7c10e99369e18d83e49b4b038c0954da39a3a216a6d0c8571a3a21ca6cfcbf310653676050809f107a1bdc39388010e5a2b643ab8d9315a9366e18483369b3304b42fc4d97885a222a60ac0c31829365606e835087830eec07183c09b27078462e4d239a46250a6c8c1e10d6d363e3a483ea9b1b08fc3e84d8b8e461f026c4c7570d65361e066833a9b0b084436e4d8386c2360650d894793fa251a6bfca1b1afb27f44e64d7b83c20cdc6478c5e89f713ec3ec4d798d4a1d326bbc76d10cd35d618c869d104135c65648d71159935ce3d9888a99bb209c66e4d718baa2b126b7c99513ed329665283629adb16840a84d6b873a2ae26b4c3a106e5) (ReplayFast.packedGroup 6 0x1aac4104e57833a043a72ac6a70dd9026e04d804a9ca7298c570806a97b3166434f84c50a3617043a68a170c361dd45ec4e51963a2d9459b8a99177d393e5a48a751645393657c80f9168d392e35586ad003d376601884c5152936fe2df81790b75350e18f859d104129c602d863514e12aa6424884b16b92a9604f82ab053e1d3a550c49f09822a02536c019063e29b254ec84b19da215c3ac8b3095330fcc425875914ea33cc42c4a95865600f401f836c9523019c0a84a8d805e00b41a94a89808200fc37a4a85934a1b7c2e8c5d106c92a063a68a170f1529f63688a0b8392282a53dc71b106529de34f874f0d9a074c5054a7583c231a2538c6030c72285c0354a6d81ba299e1a7834d055a07fa515c5990a36144c30184cb0b75289628d84ae942f1d34152875494170a840fe497f97da1a7c263897e940b1bfc6df4a03915e350a00fca5f003d27d652789f493e7292c4f949f1948627c24f7ca3b13dd27b653389ec93d7298c4f549e994d627a24f3ca4713cd276651b89d8937b28bc4de49bb94b626ea4dcca57137126de51989b6936728fc4d949a994a626a24fec82d1bb1011e4128046812328ac048496d945625b201dc02b0075012e015804a809300ac0244023812a008a022c0950089008e0198022808b00cc0224091944a024200bc0170121005600a80908027004c048401f953a007a4faca8d003d27ce544801e93e32a0400f49ef94f6007a4f6caa5003d27ae550801e93d32aa400f49e7950a007a4ecca77003d26f6538801e93772a6400f49b9952a007a4dbca75003d26ce53e801e93532a4400f496d94da007a043c087003d0216042801e8083010400f403f807e007a01dc03b003d0226044801e807b00f400f405992da016203fc9b300fd002e4d9800a934326cc4d048e193b22382463c9d9118d23164ec88c4918727d4461491193ea2442481c9f5120523f64fa88fc8d37281434d4981940a2602494ca05125123ee50288fa91eb280c47a496594062592493ca03124d26164fe8984934b282c4f549a3941626924aaca0b12a9243650b890c91df285c477496f942e268a058c96f0161256e4b7895a82cf26dc0b348ed936e23b24cdc9b7135126264db899a8ab7279c2ad453393ce14ca409c9f31025261e4f88812930b27b4409490d93d2204a47bc9ef10251a6e4dd869a91eb26e434d48f3937a1a6a2adc9890ab523be4c3855a8a6726142994167921a059a058c8f7016123b647a80b091cb23cc058407f91de01fa470c8ed00fd0166472805891bf237c02c48c791c20162005c8c700152316462800a9187230c0054e478e021c1c5c44c538d5a314a6b5c6f91ad525a63c789689af71c5c6bd4d1b8d22346a6aac7031aa91e1645687849177009c45d4c858d2232121b5c32306d532de3988cb69bb30c8c6ec4ddf905a391a6e4c82d1bbd364e1cd8dc89aeb20b46ba4d478dfe364a628c6a91a8d040601a810085d3025c1744c4f8d4a313a175c09705d5034601280d097f7213c5fd42e7812e0b9a0f2c02703c9079e01381e681ff00d407f421b806e086a10cc0370431087601b821c89c700e427144bf805212fa2bcc0990af1011e3548c508047008c023404580460112724c84710e9380e1d48d0c9a7b0e947014d3b806234f22c1c0311a75139e02084e689d3010427444eb808213aa266c0310999012e01d804a860702842c140e7805a039a075c02d01d503a601680e881db00b4076409f813e0c0a180c09f06010c1604f8304836f02740db404980760122625c0411895042601e8108821b00f4086410b807a042a11cc03f047108ce01f8232821f00f408744c980621322077c02d01dd08160178204846f00fc11b423b807e08ea11ac03f0469133e01884ce899700c426544d180621342101c02f040507fe01781fe840300bc10041fd805e07f2212c031084922ee34886970d32002c0f388bb1406243a723c3211bbd37fe034842a9387270c6ff4cf18a3218524e1c3b31386273645989c98e6621124e1c9c9088e2e7c45a89c3108e21345ce8b93080e358a4e1c8b5138620945cb89c9088e2e7c5cc878f17220ecc2168875143627f44e68b7f108a1c0c26e873119e22e52722c7311089270e4e18dfe9c8706d43464e419b5a21d271cc1af091938de2b7856110052f863fe85631009270e4e18a1587662102276c4ed0f9d270e4e18dfe9413146435287b50e99270e4e48475138627ee39588429387272423884411686111c5cf8a891592110c2228091085a22d45cd89c3172a282445b8b971592292c5cc8be10f1e20cc4fd89fd143621d4423884d173a2e4c34f87730a321d4c435827f1835270e45b8b970d2222d45cd86fb139211d42208b43088e2e7c2168b990f1e2dfc4578b9d108e1d6443a8a151436270c3e74e278e62210a6a4c37d185527265bf8d49172e389c4e48e39104a38da71ccb7f1a922e5c71389c91c7238de5cd87191c6d38e64e483b31c7135264e486f71592292c38187070dfa2e645cd8b9505fe0ecc4598df9090a2054202840300d633f46a488049c6f1e845cc4e2793921bdc5648a4b1c4e2dfc71b8b9719722e6c38c871317322e5417f87fd19fa10140d984889c6f272437b8ac914961c0c38386fd17322e6c5ca82ff0ffa0ecc67e84050909389e4e48e3717362dfc38c8e269413))) (q (ReplayFast.packedGroup 6 0x3dcc13a4fc7848a1f5a7e2c599168a2e8c413869f10420c9419189f51bb229f46044fc385ca1d843e84fc1804a009c19e4fbf8dee1c147dc88429f7b26642e94f3584e61e343cb8275125a238c79a8ad69f77238c0f0815f93aa1d9a0abc0530616057c0ab8f7106793ee641288271695356e1c38d5b1dc2303a7dbc0f917553dce18583ef1ee53e967d286149f6b1dac3654fb385461d3a656ccad19d93ec63688faf94161d4a7d6ca0b0d993eae2d0832510413ea66078d5917ea22f43ca85050ab530fe1918c3e8a4717e429185fe9f4f141c2ff4fa58332186a7d1c3231f431ab44104f9f84560dba7cec16b016a039a7cdc16b0b813e5e1858f969ee33dc41e64f998ee621aa7cbc3f11bc13e560ed833a9ab70c2c1f88d5a9e773cec1e64f93800609d27c8c3f510b20a441e44ec9886e10d45fa4e9386223b22602c7090422301441943c7941a281c4b785f90bee04dc1e385531d26261255acab50026005c00a89d894ef29dc4104f8f8a0617da7c6c9f913ee255464483cb0be221da7c5c9551f013e260c080ad02753e1e676861f0b793e1634886ff0d6d3e0e0c18f609f03029c1e68f7f858209d27bec30b07e633b442c853118ee26b40ae816307960ce449d8956935b18ac46389ac9ef700544db4ca5802a27aa467c8cf18ea329451c4c77861631da756cead01a13de60de828f04e93dde5f888589eeb1cb463d4f6d91c23db447f800501a13dce0ef833c97b32e6c2cc8ae114c62efc7b5869f17b2038406b85bb0e9e27ac263827d00d53dc60ed82749edf29fc53c8a6f104e3a8a7b6cf1717e93dae5cd8f698b3216f27b3cdbb1dc23d960ed8c069ec713142dd4f6186163b8419c88c7014e242c09d4f5f86162834503893b130a254c1e583c9038a09d402981df02763d76064833c9eaf0c2c1f98f5b0ab2286c50c893b1956255478d8ee119da0f2c3138f57120a35627adc30b07e62384473890b1eb633b442c86270c52356463bcee1052231dc49b4f5b86162834503893b12a63d5c1e54f59819e0cf27abc30b1e360ce47aac0c902753d4e61a88f69ea33acc5764f4f84ea0f32732c63710ca21a42cc8e6508c53d3641286f49e972cd43c78b328f1321a44338789183523067a4890d0d6e0c544604f498d2a1a4c45f458b8b16163445f4ed38f1e084476988749e8f073c1444f458b0e2eb27a1c90d137e1ad27a0cc2d0d693cfe191832513d13cf604a809704a93cee139874e858f0af4163824c92070d8c711890302013ce61f688689e6f248c51d4f358d4a1d3a799c4bb0d713cc63c78b749e5f2dcc77a872d0f1e2dda491c82712453cb634f86d09a6718f46994f2b9d662cfa794c77314ad091e3e782470fa93c9e3b988649e4b290c6004f238d5a3c8613e874e9e3f209441f4f1d81f22ba278dc30b07e2033c19c4f19802e004c01f4ee38d9e1b2c0e38ee29e2f241c4948275079a3c56053813a9e1f1a743b58f0e9e271a7c3bb86d09e231a74787c7210d993bbe0f086911a8e1e6c77748d383c21c544698dba9e1b05dc2de4f0b83c21ae2732c41b192e310c2a2861b1cca1702784c93b06723c1e06185bc88c721a443284630c2d350674e863b0c7a3502781cf030795119631b886910ca0ac42cc8dbd08ca3c140bb806b1886186c732c0b51cc93c162cc86370b793c0e4ad8a209e031dcc3684eff87123b861858ee08b5720342d586b69dfb1e3c5fd4efb8b16163445e4ef9907a21047598ef7076a2bec57687231daa2bf277bcef51daa2cfa77acb730e462dd2779c0cd15d13bc62cb88c29ddf1adc5fa852f181d275e5218ac110ce21a4325c64b18011da63b4805913ad3bb656b8a97182130560f08c149dd71c7c5c24c159382335c35b8c1506753ba62ca89a49dcf083c1058bf697f32fe44194ee58d9e1b2c771c2af03f93b0e7618b6a9dc30fbc0ef83369dbf095412981bb04393b663b98ed91ba6219276ec5970b2a04d45fb4edb96d60e745a04ed98f121a7c43382ad05461b443a78753098a15a469f4ed7846600740e38c549dab398c219837b04223b4e6c08e869da31cb43664ecf886630a2766ceb316893b2e1da884498f7209c63d4ec988660d8a763ca1910e53b162b684e69d87291c5628ea89d831a7439188250dd93afe07085c29d7b166c26284ae9d771a743654ad594ae2b547544eb9886e10d46084eb794c62b847544eb58e4e20fa759c82710820e741d18af09d63209c1d188409d5f04dc6034ead91fa237a755c0ad0bfd3aa674e864b0c9235066008d409d4f0c2c4d24ea5904a3a8e1da88409d43208c4464e959d2a04e274fc84f10a22ee274ec86510d2106c600490392061ea274dce631d33269450c4e978d222692749c6931d253a564838bf49d271a545fb4e919302141a747cb0d07122c9a746ce8d07060e245914e8d960e0dfc5844e8b909e21345ae4e89909e399a743c31106c13a1613c87509d070a1c6f34e8181ca10541a64e7f8332054a73ec38d0086095273dcbc30e2a2c8273cccfd00d6131c3684e7785ae0b6c0eb4e75845a1bd2739c2871c621d3a738ce310e9939be04785671cdb1d5450b82889cd715ac2b384ae9ccf399c5aa4e6988662cfa733ce63167d39960cc81509cc710cc43b4e61805e00b41a74e5f8d5a0c744104e5d8fc61fac3a64e5b9096211c5b44e598b36) (q (ReplayFast.packedGroup 6 0x3ae446186231f1d234618580cb0f2a1e3c3c68435086e0fcc19c80c31dc231d454c884f19da216430f86230eae1f143e487c70b7a170c776881b102e16742cd8031151223445498ad31d7123462588ee1086a10dc1858c751dda0444219842d205e356c75c8915007200cc5418edf11a213f2817cab712fe27f40468108a05b10d421b884f176a2a3c5678a7b1d9227e44aa8f16897b12f45d35027993228044198a338e3e2e2225ec5db1711027604e84bd14662c7a812c653162530360da8686946728cc5864ab1914e19042e1868d0d0e158429e83029467229c51944bd813a12f45588b7b114e193c1e18c0d202b2dbc3298b70a00b2ecc7dbc653174d3036318868710ca21a40b982b108412ac65588bcf181a2eaa79cc49d09953c964278bf51d923fb2606c653176e196c32e88b5181a2f045328ae31546193c427830b12462d44219837b1e7224dc6018c8906c6407c7924f398e2207845328ae31546213c185833b01863b4c5ce8587019a4094581902717e93b4e2cc862d0b793036427892312fa2d445e4843306f63b4a558cab1116a248c7db837b116a248c4188f39181a22d402d8a4f1d3923c6478865e9f6f016c51d8e9c981b016c327830b0ca6303421988cf1f6e286c49d8d3114a607841f68dba9f6f10cc329865b0cba213c185901f1a6207843888a5307da36ec49e89371242300c79e902b06c63c965fa85cf01f63d244864a539d3a21a43188a529a63295c74e4c0d80b628ec5a386311a6221a43418541192d25f6412897c956322d455844bd813a12f46068b7a9def12942b284e6981b290c453884f0786016c6068b7303c23bdc7598e67167e286c1bd893b1b760fb4717864710d13bde5bb8c0d16e60784453884f06160f0c1c38ef7143624ec6dd833b07da03344eb8b6c9def0e1c38881e1114e21cc5b580431dee2db406684bb067624f461689211e161f2412a4ef780b619044eb88651b9a3c940b98edb8d0e1a342b08302981b229c3578c0d109e2cfc77b8ed5107a20945ba4c0d914e2b761aa882710823acc76d85dd16dd12f604e8add097a22d4427830b12462d44219837b1cc63b5450d8bc9128e20941b18841076a3edc5814abd8c7e132a25ecf391a5e22d455e8a1b097a016c74e44bd948e295c0f08a291446008449d8d91116a248c80d8a3b097a317c1bd8c0c957b22d442788771cc62af479bcf371d393ce645a8eb794061dcc42e886495bb22d45e78ab195ba297c74e409d813a2c3404e8b1f115e28ce5198ab11d3b3a743239014813b402480290191ffa3adc04e8f391751409e7f681b50ae61a2a812c1e106163b8478d833b181e032425e8f49204730b447b4f3995c2298c3298d411769027604e83890e3629ec4ff89212046404c4fc884f1e72409c812502b806600dc549902983c20942813c5e1172140961858cd718ea27045418b8516fe078425e833b0b5630344d24f398712190479c5023959a280a810c099012e1f5a80fc84f086a32ee3cb887481431e1c65d409d813a176c523409d8c9e194c04e85db0141404e79e81e115a5399657a8ad1836a0e6c24340a18ca60f0c5c18e650bae2dfa04ec09d01422b4431886889d6f404c75b8ba8a03b05c43464eb7a0262e2c75b85d51735404e427838914f627e44ff89f71382335c4908c8910ee21cc3ca901300b6280c7548eff07120c2c63a871b17223c6c78081e1097a3cf45458eb89e0317845c24a0394061a7c780501380b637c4754c5a520363aa26f8c5d71be1016e02d9012a03700b40188a4b0c82170a02dc09d0142016c3464c0d8d261a546065019974e405e5c485db1799405674e8e2f08323742780c02f00623c02809c09d01421a2a808c64110d1235e46b8022a01f095412882b905d13d6618583f11eb130361858ee11e360cec6068d58897b12f43ad8f0a940731cc20d8a029e732b5479c88d2a01b2e642eb8ba6a01706b42445005a00a40265bc900796d6176c5b75005915e3ff2801cbab0bb62e32800c5990c5a185434285191fff144c1814ffd97562e342ed8bd29ff70e245bc4fd387963f4c1e44ff98bbe2e9a7fbc1c104e93fd63eb83ed05c2120a7f9c5df17553fb63cb82e31fd93e7e1918f9e9fe30fd47f7c76110b1363667487591b1a31724eec2e9052e0fd442c479d93ba1e727f6c8d510e93fae1088e8684171a6410586dc9fd316ec7f3c49f1fcb14dc2654f21902a3c827f1c6370b75012e025812a9c531a7c714869f0da21b343f18bed09913f8605281009e0f0784783833a9fbf0aec1294fdd921624b434f8c090ea6144c7e881d9067a03242d4813b130a01e47edc1c504e93f6621b843511ce262c31386291d723f0c3b082e50e3a15e43ea4f5d83c23d747a44fd78c4e18a475c85af1ee53dc6471892d07e60c2c7b84fd587e6213c49b8c991912284c4398ced10b21e5431386290ec23ae26ecc69f0b3216f42dd882101ae0c8c6ec44d5886a10dc1f9830b070e356c0658c6906723b244d688df03b603142ba88c309aa3ea27e9c55910ea076c0c282c311d13d7e29b861a8b1b32ac4a2458b8616281c4a983c905860f2c506893b1f8201fc4708bf5125a242c7af858d0b1604ec0ed8f589fa313243684fcf99e633b26a9c3871aa53f3667983389f973c5c7644f8389b61b827b8cc691f063dc27e4c005014e) (ReplayFast.packedGroup 6 0x24ec5d4865309aa2f641c38b011ca2281c4a98a0f119a28345bc81b510e22b7c54f8a610c9e0fcc427830b176a2ea432d8fa91f96161c4868e5304961d7c3b08fc79d723d641248fc69ca7161c54f8adf1d922ed44c98435086e213c2b986850c6618bc729828b1fae3fb621a843711ce262c2ea85789faf241c18580550a4e16d40648f17027607141e6424b8f9e092c3ea4fcb973618b479a4fa996f22b7c54f8a610c3e3f6479a4f818eb21f3a728cadf153e29844278e509dbf13545ec8adf153e29844278edf1932284c728cced1fe239445da865712b1394630f8b7915be2a7c530864f1e6a39446564f3597363dac6588f9d036a400276fcbd907e631a40ed8edf140e3cd47a7c65317513cd64a9830b0672030c7708435086e2b7c54f884f176a3b4c5cd8f1b1752196c7e54edf9dc22b7c54f8a6107e6213c67688591f2e1d7c75c8e518cb62ea25ecc3f3109e0c2c1c4871b14f627e44ff89f71956335c4aa88cd191233b442c8ff11f820cdc80f8f970eae1d7c0ed8bd9079221d43c78f3497b33e5c18583f31f82213c43890211ab23dc449385f11e9d135626a8bcc91a30c2c1f985af067113561c49027201a0e2418583f30672030c769900481ff027407f84d48f8f3e5c34dc53102bf238c0af44d5909e3fec5bb88d116f22afc53d89f7191221dc26a887281ff02741f9884f0616406407f869b10ee286c50c891f1276333c655895519da21647f883c907961d5c3af87c702ba0c2c1f98fc1109e0f0c634833914f607640ed8adf1ca2303c6ac88c70d3e263449388ff0d9a09d437b807900fa0b8c7f682bf1ec215e41298621008640ba34dc69b0f8f0e245d4469b8d36286c6678a7b17511a6e468884f10e62b2c5d484d58f2a1e3c770830b18ea10d421983f3109e1c6c53d89f913fe32ac4908ced10b23e5c3af87c911be3ae4019c91700663b7a07fc09d20320fcc427830b09aa0e241c3837b14c22a7c56f8b01036a1a6c43b8a1b14322664655895519da21647f883c907961d5c3af875904e605746078d59177e240448289270d3e03fc4d68f890e9e161c2e987530ad2261424c81c511ea09d436982b50f8103fe4cc858f026a04dc4c280ff038a174c24c88bc8d3713541c4838716022b7c54f8a6107e6213c1e1869b126e32647ea8c89142621cc67688591fe21e343ca861f0eae1d644ac8bd917691a6e21a84d507120e1c5808adf153e2b84530837907e6213c18587c71736161c34d8a1b143228744cc8cab12aa23346768ff11ee618a43138795118e238c485892d0b5e188419e830b0492076c12282750fae0f342a68f890ba51a6e2c3884f10e61e3c3ca8fa90d353dce4278ced1fe232b234dcec907e6213c1858f73067a076c0f08cad19da28344c989850b6a125434d4cad8c52189c75c47c7885a13541c4838716022b7c54f8ae114c20de41f9884f06160f0c2d287c7176a32b450c8a1d195625544668ced1fe2188c31289591ab2231c3ca892711fe3f5c19e80d1000a3e027ebc249048a1f5c2ba8b8a995b163c42788730f1e1e546568fa98186012a656cec907e6213c1858f73067a076c0f0895919da2834503898512de1a6c24d85f692b3188c3128eb88f8f16941c4837b169e0e1c58083791da6166431680c301c2035c2dd833d03b207845df84c5098e27ac72986a30f8e286465588590eae1b3439e882d1bb11f1e5df88730f1a1ddc5ec44d587e6213c18588d1067213543e38877143628646678cab14f633b42d78b9a8f8f3f5c4ac858f195a1f1c50d8a19199e32ac53d8ced0c422e6a656cadf158e29ec3108cac8f8f213c439879518d2076c770830b07e60ce463a8a991d921f1c53d8b9b1e3603243108eb9117e33b42818f3b940e25bc2fb47c7909e21cc3ca8ec912521e3c21a843706160fcc19c8c7513f227fc65589a519da216434d84991f2e188c3e38f8b1f51256621a8ee1061631d44278959143628646678cab12aa29ec6768adf173618a43138f7092b310d421984371fae213c4398f3b0f1e25627ebca9f0bae2a1a4accc6903b63b8456f903314f608744fc895912293cee42788730f2a10d421b8c6903b63b8418583f3067231d4764895913f229ec5cd8f1b1fae3c5c6768d6f92b6284a4acc30b07e60ce4655895519da3e5c78b48d187e6213c18583c3126e32644a98c891426280443b887319da21647f88a7b0f1a1e543ab875f14c22a7c56f8e510d3e3ae40ae8f3a89ab0fcc427830b078631d419c80c31da6135443b8a1b1432333c655895514f633b442c83c907962a7c56f8e51176a187c7cb86230eae09cc09b85f30b7a170c7b389851036166c26386970ea61d3c5e387b50a39135618583f3067231a40ed8ee118ea169442788d11436286450e8ccf195629ec6768a9f15be2ed47cb86231ab2231c49388ff17163e2c26a80d091a310d42198c6903b63b8418583f30672169454c884f10e61e3c3ca88d1205a163c4ac8915043a40cc7648039006a2a7c2e98d6f14f540ce04a809715be40c638d8a7b18fa094a4acc8fb125209d481783cd12ae25644c2899b0d36126c2ff502f826e04c4068502d98d2076c770830b07e60ce45da902d14f63e5c65648d1909e21cc3ca8435086e31a40ed8ee106160fcc19c8c7501960314816858f11a228345038ccf12de29ec54f8adf0f52)))) (q (q (ReplayFast.packedGroup 6 0x1f1453c8f730cb62dbc45a8923168912562198075006612541c38505157e2aac24c8ab68a0b10cc1c385ed10e20fcc427830b0a0a0784388875910b237b45068a0f140e0b946c8893b119a322435a8f0b1f820cf41258cdb0a4e3b2460780c71e91141621983870bda0de4438864f07e60c2c3e587671f7e17145068a0f12762334281865311d23b4c31680c3067a09143eb85730a0a22d434145c588661d9c53c864f07e6213c67688591fe2187c3af83c70c4a23a42828533916a3032282c42d07862dcc73488271bb112560198435086610dc03a883107e6213c1858a9914f21f1408b87670a0a2834507893b119a31a419c81db01863b4c2e288e90cae194c76488e7133e140c6ad875f0929140e5b788b51d99125606288bf0a0616544c285e9092a15dc29948e996e213545a345c59dc231a44388f97078e1d7c29482468a0b10cc3b381170f8a29e421a83f3109e0c2c67688591fe21d5c3af83c70c4a3e5c0ae893712a60f34282865b1d9224a413a81c50b8a24323e6c8b51d451f2e57888b51ea11d9e5b684d516851416219842d07862dbc5d08b45073a3f121e3c9ad0cae3ae203ac0331ca22b6c52e8a9b00ea2f641f9884f06160f1c1f9884f061633b442c86270c5231dc4718c0f13aa1d9c53a893712a632241e483cb10ea15640c282c317e901d65ec8074893322d4758407595b62a6c1f9884f061601d41e3ca0d140e24ec4a98c8918d23b847e9407595b629744278fb71ef900ce1f9884f06163b7c01988771436286450e893b1afa32ac4aa88cd1f8233b442c8ff107920f2c3ab875f0eb205741e388c711c6303c6ac8075121624b44c6837b0f8a126431085050ab609d477d80790f2e0afc4c2813b000e23d438286e11e4a13c42bc455b9276076c0e2833d0b522612282c07b00fa3f2409d449986f61f140ae83c71ab235f4427830b093226b4382878f041614121e3c84f00da01bc0388abf022e2b4c45a8ed512fa3bb203ac93b06160fcc19c80a718d2076c0ec815d1f82251c48f884f118e238c60788ff125a263413a807900ea01f43cb82e3057e3d847b38e870c4217cc81789850d1e1a5c7dc83c70dee1f5c12980430af10f1e366883d116a2dca019c433022e00ca120c7590fb100ce76f84330f8a09041e3884f140e3224439879506160fcc506893b1f82364421a843717ea00cc0f087110eb23d7435a40338482213c5038c8910e61e3c019843309310f1e4278a07191221cc3ca878f141e23340198387086a10cc21b83f309321c443ac85ed078e026404b87d8878f28346c8871103c21ad4349880d1e1624ec185833d1f82281c4b78953141e23345fa855b11f626041e3902f0a5a3e9a2f6ca7f116a3dba2adcd910e22078435a86930d2a3c2c49d830b067a3f0448f8bf50f5225c47a48917018e08747b6805705ca12fc3ec84f7049d09060198379086a10cc1f9884f061633b442c8ff10ebe1d643e28a79022e0904312895911c635643ca892d10e63efc24c8a1b143235f44aa820b04ea0f34282c1370be622f4124c69713090906219884f07e621643ac811714f21f143af8ff119da00cc21a8437049218a46568fd5118e238c485892d109e1e544398a1d119a28644aa8a1b1afa0de41858fbf0932082c13a83cd0276032419e8241048a1b842a687d68493045c53c87c506f2213c18589ad02c605747df84990f1e21cc50d8a19127635f44aa833d04160f3412488e889333ee41c38379109e126477c4249848a076c12483871062213c185879510e6286450e8955119a0f343eb82750aea24b44d085ec8933210c45a8ef4806710d4219843707e6213c18587c514f2045c0198a0d140e24ec4a9896f191231a419c8ee110e6076c3ca8bf5125209d41e68159014e303c78b88bf0c463b747c74117957e135455b4033909e0fcc42c875f19da3fc42198a790f8a10d418580331d72231c46f88e30f2a23fc48b892d10e6286c50c8a1d123e24ec4aa8c6906723dc40ed8f8b0c42230c06885950a0a261424c86970ab608743e587cd022e094a53cca390f93135452047c594fe135453c4033886a10cc21b884f06163e5c0ae893d126e24844a98c89079a21cc3c787950f921f1479a8275125a24ac019807e9e6b076c0e0824c9dbf0fcc427830b14ba2b6c728887714362864655895519da21647c883cb1dbe2f661bd8bd89dbf057429888e313aa24ec53a87669ca310cc5eccb4d16ee135645a892281ff027407f84d517b2394476f8f4f09aa2f6456f8a9f0c9e0fcc427830b176a2ea432e865b1e6a281c4a98c89079621d4096858b19362e6a79acbb51ff60e1c58081b515be2a7c53083f3109e0c2c67688591fe2187c3af86850ae63cd431488c7181e242c5fa8f25203e092450d8a191276255419e8f5507953b7e72884d517b22b7c54f8a6107e6213c1858edf0cae19645108a0d140e24ec4a98c8918d23b841e4901f03b623a2510c6590cae0fcc427830b19da3fc42f886230c4a0f2c607895b17ea288480f4edf89aa2f6456f8a9f14c20fcc1858bb51dbe2834503893b1ca60ce45cd8f0381863b4a76fc4d517b22b7c54f8a6107e6213c67688591efa1d7c3148e53126e3b7c32e8ba89dbf0fcc427830b1eae3d84781901e9ca70fcc427830b12a632241e5901f0ab206147ad4e5189aa2f6476f8e51141a) (q (ReplayFast.packedGroup 6 0x140e64b802b005a28ec51784fb836a0e6c09542458efa22ac432409d871210cc216824511a6179427d88ab013a0fbe5b98b4915a22bea122c433085a09142f284fa85cb22dc1728cfc848b213c3e18433086a0fbc122850285cb06cc172424587120c2c35781e10e2a20cc4fc89ff13ee270466b892118ea0cec81580c90b5623044d2891512621a5434882448a0722ac02d809d1a622dca04ec8ab18e5024e03a809314c62b845e98b9b0f062de2049c0750126027428145238b021a0a281cb9d11562db45258ac91d3902761c4809d11a6140c29188330e3e2e32291c389061627e466b852306710276219842d0139148e0618ed30a0b2edc24cc653175502761f683c51fe613ea049c075013a28a40498ae3158e1e0c55f411793f220ca04ec38900ea027446981170712234c219842d00ea0f0c24c850316a22dec45b8ff3160606d41cd848b055210a432180e10d1a1a1c76981250afe041433745039156190480d805b10ca1e0c3be8b72893310cc2168499078a13ee5a88b7b160622dc56844998712234c2ef850482cf0bf4400409d871210cc216830b07da12642818167199e20cc38f809d1c3613ea04ec09d0c822e32282cbab11561904436877d1745027604e8b8c8a070e245328a4918ea22ac3208c9910da28043be88330e2a295224ccaa3150e0f16455901085cb12243f9868c82cf0fb41c48433085a126427d816710661c7c1724167885a10cc1f6849909f6213c50d8873134e0f141f783f107120c2c4fc8cd702ce140c7648eb911f6148c2cb859501a23e5445f45038712154c2ff85fb0b0a163c30f8f07175622ac4eb886d0efa2b5227dcb9d15ea2d0c5b688ab15a112560da848682cf0fb424a8b9102ce2eaa24ac5db092912662f3849596fe0b965c688ab1d85091610e82e90499059e455805b14a6275a08bcb9d15922db45ca88ab14050276455886880eb02740198b1b022e29cc55783f3109e0c2c0b38075163a0b9443b901f10ea15643c6878f163212545068a071276254c1e482450795125635283f3109e21643ab8759162e1d3c3918fac85cb16945188aaf07e60c2c50d8a19127632ac4aa8ced10b23fc41e483cb0c42189c31487570eb209cc58a88c711c63f7458b4245830a2fd448389291ef20cf47ac80c9204a04ea0e2cc3b067101d603a816794e628c455783f3109e0c2c58880ff163a059c24a8a19203e21d42ac878d0f1e2c6441281c5141a281c49d895307920f2c0c2807f125a3de46348379108222d458641c5904a1a945398a31155e0fcc427885914421d5c3ac8b15162e16643918a7682cf28c455783f3109e0c2c43b8a1b143224ec655895519da21647f883c9079605743af8759135a231c47185f311fe244c4c281c503ce31a419e8119205d045e2198b09161a135408b4157837e079a08bcb1d01ff2c4c2ed8b0e819f2c4403ac5d7162500ce04e80ff006601d4067815706f629e408b815706f20e1c1bd816707e6213c185824503c21c443ac8859141a364449d86b90b620cf2122c15706f20e1c1bd816710620fcc427830b0f8a09145068a0f140e247c466895319120f241e5901f10ea15640c2878f0b162fd447387a90ca61624494899f122e26140e28275043a077c3b082e50bd61c7427d824e848b055c1bd87c506f20e1c0b383f3109e0c2c6768ff11442189c31488c700b2303c6ac890b131e140c32e865b0b0e2fd43cb82e3203e286c50c8a1d1afa26144aa88cd07920f2c2ad82bf0276001c47a87050fae1b8426e857882cf213c24c824502ce2afc5558fb90f9912665208a2d093228e2122c5ed07e6213c18584951432407c43a8559048a0784388875910b228345038d911276254c35a833d07920f2c0e28693030a029c5fb4245848a1f2a24ac3f3109e0c2c655895519da21647f88a2107961d7c125c15d135909163c78fb90f9a3cbc42141578496055c24a83f3109e0c2c282824502ae12542e289370a6517166768629109e3fc431388e3125a0fcc310830b12a6322472983c9203e3e4a299c15711a233b2282c84f00f601dc03e86571ead055e24a824b02ad1256418830b0f92233a125ca99109e2b4c0b38ad712fa091e45a8abe82cf1c143c78e412041055e1f9884f0616055c0b38245941a281c49d894712a632246348ee107920f2c80f81db030a09d4496807f006a0d8c3e24167909e3df43298a8b1441055e42786570ab234747be40cf806601d424a830b07e61414506893b1f82281c6448953141e23345088247070e10d42198831109e1f1408b87cb048a1d7c3b0824b0a66195c7648eb91252033c0ab813102cd14ce41882470a0a283450788cd140e254c64484330f8a045c12287610ebe0c2c1f9893b1f820e1c43885330cb617147e345338866140a125c433022e1f14438864f0c3e3f6432d853316dd091618583f312763f041c38871086a10dc427824b19b63b24473898b133e171432985e90af21c746f68fc3048a3d6460745e98aee17aa2e2c437086a23244da830b07e624ec7e088711fb23b244c9884f0cbe161c4c28fed00ae3f5a123c871086a10cc41883f3109e0c2c53c87c5022e14145068a0f140e24ec46689531912354c78d8c6906723b840ed85c5048e1d7c75c86571ee1171621a8437109e336c76488e71d72267c2bb85eb0ca63c5a282c433022e) (ReplayFast.packedGroup 6 0x20641838011001e00341bc834113b2018c52b85d9145e0edc41e89b70dee078419b893d185a291c25d8f0a995b17644de4c8f8022003c00689e70c82292c2ea8a4e80c720740088063005e1abc7948fd0951b1ee40484061888e2274446405f80c2017c18d83af084e2a3263bc90d140d31862b3861a98b31eec4454c3b903e3712612c81910812f663bb877500d52b96108869706ca03ec4614ad5875e2b46071834c9593137c2708bf69563107420f806a9547219c432841d083e3182513c86710ca1b340bd8a2694ef103c2088a7694f3252c4094a779ba601ac2a2886488cb119431b886910ca103c208854500d5294e5018bac9463051c30d4a2d971e28ae5be8bad076a28862ee8b04942317645824a03960a17745c749dd984a25124ebc3b316f9275640c83e507d60a8c21549b587ca0a8c1f5496986121be43488d47042226fc6328c030dba0d941b0818712d126863e78c831065267e0c6868492ef07e436649719b2224ec483c6b511d3203c19b48d38b323b4c3168f9d0c2e28ac30d48cf8c82219443482b1119e01ac2a086830d1a11ec468c193036d233e0b981771561230681186b290bb07e43bb877506960d3c0bb806a8107268c4d285f90bfa126c32b85250105149e3528d2489db0fe43b2885889c71a5418689a4891f211c3ac86910df21e3c42e848f0db6346c6b589cb1afa00a429689c11956278c62e885920421f3c0b2829900b2336c4c784f50af1123e3c7884710ba21cc37c86910eb213b42aa852713c627846c88cab0d66215c24788c112ee171c27148c18a5a25c42d684be8fe70e5c1b747c980721f22293c8470f1e2174439855509da00e443a87f303161be4348875920421f3c473898b0a4e1acc6168a0f10ae14a42bc45278aaa149c2bc485d8f1e1be434888470eb2286c50c8a1d1b2235f465588cd18ba1acc63f8ce91b1a215c42c90210fa20a6429682b902ca2372276c78f0df21a44423875910ba21cc50d8a1d1b22233427686b290bb1374565878f0df21d6442e84f10f9d217601c878f0df21a44423875913c627844ef8d911956322462e86b318fe215c42c8875053212e40b287f30f93303c3e447f38f1e1be43ac82c5057633a46d587d08f970e9c68647c98aaa1f1e0c58bf48f8b0d8c16283648ecf08a41d0826c8bdb031418783388b8b22cc7ba458b8b7a16fc0bd8cbe8a073a0462c43c7903a39b2172c7151065024e00a80170079012e03a83c30126214c1728423116e0fcc219842d00b60f1c28183ef00962d3a281c3c700ea0f0c049885305ca108c45b805b07e610cc2168b490097140c02587668a0717141e3c0750786024c42982e5084622dc02d8433085a140c1e38b4f00962c021e3c50300ea0f0c049885305ca108c45b8433085a0f1c04d85e11682162c57943c78712140c03a83c30126214c1728423116e0fcc219842d0616026c2f683c7141a24ec66783390efa030c5a084fb15e51e0e0da812a8bdb108c5a18af50b170e6c0da848b02560aa42f643c7909e0fcc42c875707120f0c429842308660f1c64c8a010efa2d04579858b073606d4788812b055a17b60bb8428878f33b442783f310b214c43ab861f071222dc1858fc118d23b8419c8f9703b2030c78885bd1036167436686f7106627dc64483c70bda06d4343812b02460e6c72b45eb8cae33ea172c2e5086610b403a87c50bd62de445b87828bd710cc21680750bc22dac45b85ea8f8b0b942f285e317151d9e5808afb07df0e2446943c7909e2b0c5418b871d720f1c67d42e581260fcc03a87c3109e0b947fd8abf16f229044698b6b0efa27e46558cd719da216477087c685cb01d445b809307e610cc21682e50b8a0fbc3b388d30f05171603a8093086a1f0c2e2838707e6213c185893d126e326449089531426280467688590a621f145308adf17162efc02181e10e2e1d94128825513ba24bc4988927181e05747fb83cc8f8b0fcc469877d170917161c38a75177e177c5d142e580ea22dc0498433085a140c2e285eb0ece1e0c3be89f91956335c676861f05c91e0e5a78ad116011df638f88328ecf0de41c48487036a2c02172c30b07e610b42f482e5116e31a419c81d9018616f440d86cd0bda06d424487f90d1917b658085db15ed17ae5a08ad115e517a601680310b8517167328b428a07140c2adc5e70ab5162e5c58b870e1220ca2adc5dd1751140e5c583c58bbe2e02172c8b700b633f432182e4812701d404983c5116210cc5a8892316f50f162ad83c50a060fb445884330616406c56c87670b1639a45ba88271d6620f41c3872d16e628143ab88648b633e1425885ba8b1722c402d8782878b10cc1e2855b91620c2c56c855b1cd22dd44138eb3107a0e1c066872d16e62dac0f084bb0676323c7c2455b9162016c2198f36878b0f143b34243898e090a281c6410c8a21745258c9716d902763298ba2812701d4049809d17a62de44558ae114c63a72122c90d19ed0276219842d078602742f2824515ca2d445bd8b03116e012e0da839b09160aa42148177009509161c483ed0bca234c21982451156016c5b98a5715f6106428181b51ba214ce2c0868c848b22ac02d830b07121794219884f07861df412286450c6205ec2818b710842162415182ad1e222dd4384883313f226943478f130ea61d3c2b4849f1a7d))) (q (ReplayFast.packedGroup 6 0x28be1cc836c93930e844e44341945e27aa010c5d513e90036010800d14c60d041ce8a4286830084413834110813c1e4138ee18e6631b276fcfcf18d139b635287b719ed395e0ca81089ca706540a94dc58fbe1a226dec65910ed35de32d8cfa9acf123c00f4d3189661a4c35b4ce9909a194c43b47678e561d9a56cc6970d32230a535c61514bf15bc3a64a5b8f7219ac448495d846a0b6c4ae4a5791221f8c4464a4f85b208d2523c4e70de928fe1cd81b5090500464258858801f06b4342400d801e00340088a471477176c4fa4933922e24ca51bc6311a2928be51789bc94531884424885a944722c456c4a018d4a1bc24d4c91103cd262e2aa86da92bb0b4c3a744f7922e086a12ac2dd08d10606142845907d5045630f868681632094610409183be3d92041c1270256017e0c7810e80af0a141f540218042290a018c733077100be420883d0e620ee2010c02114c60044007800d030226f452785dd148d00b67e688588043045402f802d005e008451b840106a100ae11986f4804328ec0488a6b022a0044007800d005626dc02b8a57010627b4423837f061228a451180310022003c010800d005e02c441989f913fe27dc65588cd1912300c0c4825514b634d434e87210da2291c00f8757151a215c42c861f07f628fc3ca8e2317ea303c3118627135236f44f9425586fe02c441989f7180632244ff8c3513f232ac4238309145200c4008800f00420034017821106c210e434f86d10eae1dac42b8859003e0fec1fc878f134221cc37085290f9102c6018802f0dee1c2473640838022003c00689b700ae295c7948031005e3cb202bc3c30022003c006808313da101c058898b12ba0034007801113da078438a837f061220cc4fc89ff13ee270466b88cd1242322419d833702c20ffc02b8295053a09546ad8f0b100e0044007800d115e35dc00f87d919b613dc2bc40b1801a003c00889ed03c21c541bf83091446008441989f919ae0cec19b80b11ab61a5434988bd0192406a249c5530bfd02c60b0800d001e00444f68a2900421d5c14e83ff12c6238c3ad8a5f115a219a041c1e10e2a0dfc18483c314520084423883313f227fc4fb8a01138232ac66b89211912300c276833b066e0fec2f48c0f1ab2237c498890512e6062404180cd018a04e4058880d1ab61adc3ac8493097e39f470c82e8831310ec1b1818910ed17a63b18f0b0a5a215a041c37f03c20c2438a883313f2335c19b83fb06760f0c48285e9010632fe05381388107211c1bf883313f232ac27680210612335c19b83fb1452215c3b188df11fa0cec6748a29006200b4008800f004200344f980d10156020c4d4862d12c117a61bf81e106121c5441989f919ae17a419d40b18612288c01089a509c61a4c45e80f3018a02c2546c3f91fdd292e21d80f706c528fe38c88471452288c01088731c921f3c0c584390aea15dc608402b8022003c006802b137a0044007800d145f177c4fa402b876200aa4b0c5990b81240e1ff88c712c1045608a89030022003c00689eb13da349480d4903801a003c008811513da406c007800d0022060465f89bc83030ed40154115947e024451d8115146e06047298a62830328ec0488115146e29ac72b81808b93189c42b418180be00c40168011001e0034017818113ee20cc37b834f0b920e9440d89b70d9e1c5452b45c980be00b4008800f001a00bc1a78dc5074e34c45254181909e10cc1888011001e00346448c031cc60d8c2e489f4822b29ac4278433062228a4511802107e628bc08a8339126e24ec6448c0312a628347248e630ab20d8c71183cb1f2233b442c818911ce14c40ae8d58822b0fcc4278433062228a451185e919da35345068a07128e32244a983631cc615641e580a5022a06042e489028bd30044007800d0c3e16bc2f489f2805700b40158782945f00b4015837906fa28ba048cedf0122228c006800f00222a3477089eb1116205c6b34ef992960d92770c823113a222a048c44f08a2024276fca8d1146003c00680111d863b7c41189eb1acf359c5274edf9146222276ac4730d0d3b361da8c5a9d87205c4444dbd8b3236f2759c8c712c20ff2546c011001e003454689f49cdb34d452d4e658cda1852546ca8d0022003c0068e6513d611444518669111a205c6b3c031005a0044007800d0bae359a732c45110462274334888c9ca7017c016802f1ca52a363dd8a8c998308441c18cc114f53986223840707c5395e02f837906fe398451b4e5387520d3a728c40107c53906168809e9c370f5414440918cce02426ecc819088e228c6d5c66311193636112844906d928be3c18a2e9ad710e471188749acf16fc4f94cf7850a1d3a02fc011001e003440f805f19ed356e38a81e11a7f359c4194d318bca26f202fc011001e003402f89eb1a4b175c4fa4cf79b8a27ca674c5d7149d33663498695117930ee1db8840868322d45214063908e1e3c6f6405f8022003c0068a4f1876292c656805f076a290a02fc00f001a004402f89d900c627b440c802d0056210462d812b024e210c4588a6b0356007c0878321147e0d0403a405f80c600b40158cd9145e017c1d7878299b330ec5258cbf8bb2293a647c6f30f6e08ca49ec8b519b10d06398872b14ae123c4dd40639032229c42088a7191e21a41f688650eae207c6de8a4b149e) (q (ReplayFast.packedGroup 6 0x2c2285bcb630eb22d7a85ac0bb02a142ce37e86f9171142c659a8b2b1666355459450af80b6004c0494db58d2236d2856c177085542ae1f581cf046942a622e8c5893bb277461550a780b6005400b801313d942960cd8c4aa147226c44450a185b63c6602d8f18a0ff1d643d18ba699c70c44671404b865a012a019c23d006501d643780749ddb1aac7764fed80b605ac035404b847a012a019c86f00653e364278f8c99831c246604ac980722b2203ac32d00e93e464258f909c531dac7144ee7806e3b9a776c5091fd9356e1c48d5a9543128c5504e8994b23bb26edc3c31d111dfe4278dda84871dfc1214ff190963fc2737c56f1cdd39f638f8e7ca057212c83f454f8132153a2f5c84d0bd539d63548e749cc7213c7314ddd909e37727eac6ad1fa93cbe3d98f2e9b1b0e646c64a2d904628b27edc2911fb53af63508ebc9e8f0b4c7a346c18d8240aa23ec1d308f93d3e0e48f4ea13f016c00a8013002e26ea84ec05b002a004c00b89f09caf02ec72b509b80b6004c00b80151511338602d8ce09e33005478c5099803a07f284bc40710d142561888364a12710cc7435091803207cc6e5508f864e2082846c0c506752b167db8ac4a11712ac28e508990560c8422b836ea10f006c0a84c718e5a31c2016c84b07e600b2842c0cd06fa0ce2841c0e321030eac1a7507f87e6216283ec1f9074a0d2a83dc299052a093283cc1d104653be677c89d29c1b1c8c706507791663b2a83ac1c903fd41ce143874e985b038c1a84941985a2502838c59d021d41be110836e920f270466b890692d31d644b4506d8f462284223888aa0d70c241b250698d2a06ec35a5067889a3512832c8e720c71e6c72482c515c1334e1b28cd304a135261848d48a0c3132c82fc01b01cd41766d188749867209c6814ae18d221b723f9c3190fe51d763ae8d58958b1e5c3eb405b80b62b12566c75718652b0618d882080b7016c56088b515c2176c566505b8c4a188c6074aa1898a2a8282cc7c10e9d415e00c8150a0ab18a442d50538746210a828c5f710ae13fc3ab874c9a5320ac694504f8e4620fa826c469039e0faa825c59f104141263cb84391c91411e1cc8dc8985f1684617504583e60d42821c79b1c9141064238872a07f03a41a8503d8a3618525f4c72517d140ee0a783e8a06b1d6481a86b2a073128c2675037829e186a81acc2d141e215a819c4a3099540b61bd8a04a057128c3255027934a40964a28c2aa047163c74c8ce8a0371664410487988721e5c43c50198b363d8a802c12b025202cc0875001905a20827fbc0e30b793fbe35b880f06753fb63ba84c30e9a15b42574feb88823f940b58bfc9fcb0e441a64fdd85fe1ff27b7c7251edd3f6620d8c009ae720a46b945d1902217427ebcbed1fc9293e1b98a4f06e13f5614387529f930d3c1a581771f913f4e18d834b1f9f1024205806a9f970c74351834f06961b3436781770a8a3f26158806a98271ab43a082af1826379a7e3c459050a1eec4488fc5902a1d3a7e0cfc10c2a185c28c814d15723f0e14283e305ba1d3a7e0cfbf050a3f04308851907ca067c55c4fc18e9a186c2b7814d15713efe1f486110ea53ede15d8cba9f5b1cac6484fa990ae216c3af83f71ab13e9e40c83e507d605ec151806a943f266c50f4f958d461b427c9c5a10b3e27ba7c7c54702f601aa778c5951de13e2e18d8ad09efb05a40a94f759eea191c6e88cd5081e219a74ac5ff0bee060c0ae8e949eeb21a4432841119a9107e600841f10d13dce11386ee9abb1d8c6ae4f7188a2223255ccab9002a004c00b89ee90ff0c7c3528819063a2a2418c831b078e14ec24f84a50dda1bd4119887f1edf1ca43c54f6d8052009c35c4ce388662fec1b0878d19c53d9e06e80e502a531862cc8c6119612ab65568015002e004c4de4f65903e205c1b78373033604227b0c0b901d53d767ad836106c6084407c8afc9eb72e947f58b5a95470d3c05c8dca801b00345514465801a119253bc00d14ed140e0068502956300345584093801a024a050c00d01412f660068bd89c5f0034717485d801a2172513c00d144d162e006858a919f00344674463801a118a3c4c00d0f1135060068d409e33003478c4e79801a39e276cc00d1db139ce0068e729d0700347414087801a021a738c00d1ce129c60068a70810b0034042403d801a00f254ac00d152902260068088807f003401f4041801a0102544c00d1511374e0068dd299fb003467e4dd1801a37426f3c00d1bcd38c60068e309b9700346e54cd5801a335264bc00d192d1e1600687849837003460d4c47801a311a62bc00d18ad30760068c1c80d700340354c17801a305a600c00d180130660068c189eaf05ec0b783e692d30dec4b4464b8a8a132a20bc417103e192c2dd854509961dcc20b496d909a194c439464b801a105c4b6864a882f19044358865082e27c270dc5370a3911f61518e1a882f003420b847108fa101c54a4f5582da05427a8c2a30ea53d3e15082889e4b00347924f37882e05d44344f3582e212226eac16f02a51f1e1bf83091baa20ca2a7c54f0f8d3cbe35288290de93cb64f589f51e53176c4f34f258f1a1e3c54489ba9e370d341a883ad03fd377e0068dde9e2f070410d4e9d912a2192378c6a50f421bc26efc8af1d39298e1cc84411bbd290e0ee830d0675) (ReplayFast.packedGroup 6 0x394c89c89f9195616742cd89f50b322e8440f881710363df4208817b02da05cc5d583eb109221640e487570d9a227c44587e50d193df64fa8cfd229d394e2ce859b13ea166440f88171036019c03482431cf22e940ec81c7039207cc89e9151165a0fb43e38b4508ae0ddc72983ea8e3f44e44fc8cab0b3a166c4fa85991742207c38f8f7d175621248a1875710b20fb48a4c287229145461f183e908b6054a8a1c817103e16642ce859b13ea37dc5d18ba70e3e450c40d86d1098e453e143874f1faa1ee428e514b880a100c035514383b2071c0e481ed03e62c4c596871b16de111c1f183eb07da10140a987c7032a0ddc5a24f7d8e3e37dc7be8ba2a0f71044207806a9efb2254320886910ca10440504e618e322e0238fcbad0b322e844268ba71bee2e8c89c89f7191227fc49089f919563e2c2ce859b13ea2b2c5458a4d103e205c40d82871cc210b443a855910ee1e343c787970cb2314c3a78ba511ce1d5c5ec87730eea05545d590fd10b236dc37a8623040e088c38f8d5920f62c4a730c9f5050e0f8c1f58de707da05b40a98bd9011a022c0ca8fd50f82386c4fe86d10d962d140ec81f30dee1f1c5964df7a27227dc64489f9195616645d086af228639845d6884d1efa2e9c8a583ed16de101c6fb8baaa29b206c629874f18320ac429d878aa2972e9c2cc8ba1175a21342ce859b13ea207c40b881b07d20f8c0cb842d02a621d403380650f1a1e3c5d28c530e9e43f43c586f51cea377c11784689efb39845d68599174221348a1913913ee32244ff8c3513f232ac2ce881f10363dd45d5906507da37541f483e3032e10b47be887510ee1e34327881b0fe21d3a832c84d15962a2c526885910b61d5c3b287630c4a1d3c6ac878d0f4221d44398ba50316195c37d9064a0ff030c2e14e61a286207c83f8bab1cc22dba83fd143227227e4655859d0b3627d42cc8ba1103e212483f8ba70eb221641f6914987c6451e2238b6ea28b12c42e1507f9742212440f91450f5e1ec483f801510b2116c70b514590361d3c3b78c530a3a159c44f8ec2a28716742cd828713e90f061a583c106a13dd64558f74a27344e48a0c6f7227a2e9440d88170e3e1bcc2cd8ec50ddd1c7e89e8ba50b3a166c4fa822316261c7c5c0513f850e075a89ec707170144e64198f8ba2722d141bf8f8b165944e61bc859d0b3627d440f881722722cb41c48b1316de088489dc44106dd44e61bc859d0b3627d440f881722720dbc2208b6ea2730de40e38d0d16dd3e2e1bc838516de2bdc2008f8a9aa321d42ac8d50a26f300443551358f4a1e9c0095133a2661aac35689b6a2671d343a982d70f4a3dea898d131162e1c245dd51318df61c5458c4fd997821c5458f405b80b63f62609c05b18253e3e02d8f8e9f4f016c7d34fc980b63f227e9c05b1fa53dd602d8f749f97016c7e54ddf80b6377a006c05b0019119602d846494ef016c53b450380b6140a558c05b1561024e02d80928143016c0504bd980b62f62717c05b1c5d3aa602d8ea890bb016c42e4a2780b6289a2c5c05b0b15233e02d88ce88c7016c231478980b61e2273cc05b1cf13b6602d8ed89ce7016c7394e8380b63a0a738c05b1ce1005602d80148027016c009401780b6005a6e9c05b1ba533f602d8cfc9ba3016c6e84de780b6379a718c05b1c61335602d8cd4992f016c64b478580b61e1260dc05b1835311e02d8c4698af016c62b404980b60122625c05b189501ae02d806a982f016c60b4c0180b6300260cc05b183144be14e8eb29bab0fa41f181971ba944b602d8f190026005c00a8041140144ae34886fb0d6544a602d86390c6a01aa893c81f0b3616741a781eb00794496071817302ea2b4440f85bc825f237c09787a8a2470ab41015121855e0d42652c05b002e329288fc81b223b15142a385c0a237016c0fc89770d9e15147e4453f8d0e1a2c29f83029f9f016c7e75119855a05ec213511785620abc1a9511580b630043a74dc58fba37127bdc05b002e3dea852c05b105a0dcc37990a50ddd444e6f487cea22305bc85a4e35833e38d2887c05b0c7e190c035510d8c6a186a885d10b17ae21245dc510b908e21345db5109979e211c5e84d3f8e1a34fa20ec05b083e107443351078ea61d3416b8288a20b016c00a8013002e26ca881c74d22061d4220ec41d1ba1440e35682d50511440602d863b0c7a2ac4717441f80b6107c4324d4180b622a46a049fb904a27ea6bfc8231afd43fe108870b0dbd27361d989cca1fb1594252851ca1f7016c289806b0c66050430b50f986520c9c4ec50f78036042285ac19521691fc634387f10d0943d61ef8752a1e705c40db50f185ba0b543a750ef8c4236da876c14707d143ae13f874ea1d3177c59650e7a1c22cda872c5db1651438e45b8fdca1c32ca42ed8b2c83cb084410a81e4a1bf06d43454cbf924e35620c2c5fd0bee061465f50dd8f5e222286dc451089e2ad286cc19b0181435e50c8bfaa1ab10cc1888368a1a70c0c34150d1835a1a1a6d0c8471b41433e2478b34a19b016c33c81b31c622002865c2251a894326111826ca18f08c437750c58cba21dc0c385d2a187016c28d8513028e053c0358c13010d154e644896f10ee21cc2fb82c90aa63542860c4bb217f137437e8d1aa17b2c941888b22a17731dc42b50b996be07845854e4f9c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x14f42a1868ca34711242454f0397aa0dfc1f68b8f0e3220cc4fc8cd71e060ce2793c6371e4d468640087fb05960a7c3978300a33f20547388e311fad46760358ec520c9466e57685df16894666397911a862f0c5c486519790420c7418f8040a32b20741a7517b8d3a088c8bd51938d3a1bb437a8725046546460f68c54a31f07d41a950519956268c828518d8d3a1c943774eaf82623aba8c5c3f3205635bc1e55189864602128c3c39b06d946160248266a307117422f8016a30304141b6517f8bca17845795173a2de45ca8bed0a10de52fa634e8be8a2f71c94379517988820f928bbc3030d1945d61678800a2e7067c2b782dd22e3004c00b89e8a2df15bc0cf82dd002945b62258ce106320e4422490af06e545ae3db87b5215d45a63d587ad215d459e48888dea2cb146c883516386320e4c6e45161802e004c00a89f4a2bf151c035515d80d6456e26385baa2b30c0c34251578d521a9c01e5155854e027a8a9c55f09cd454688785bca29f07cc1a75149813604a28a3c1fb1f921b4287dc66521f5450e1d89141836a049289ec31f063a27a289cc2cd013d07563a8874d03aa0a22874c39b1989419606f834ca0b708a441683729d8b1054209806a9cc3398430b4e7f8b3232c4730c615028e144c0354861928e261434b88609ca7206c3aa8a171e8d37de2078e2c9b9f0e8442148d18d1a2344341471f9eca088401f46d783d60d2a2dbc6ef1d8a1bca291c8a91d51140e45a8840870b07cc368436b8b322e8438f8b5b1ca62eac73f8bad1b9e140c1c2836b16de2d1421690e92272398459645039b9e27dc64489ff186a27e46558df7174e39fc5d68e5317561c7c5ad88310b3a166c4fa85991742207c40d8b6f0dae073c0e3850308662d141108b1300962cb41c8834b1d020fb420990651cf22e8a281c59d0b3627d42cc8ba10e3e2d6c7298bab1cfe2eb46e789f719122dbc36b81c7040e300c6fb8ba710a2207c43b91391d0e193c5968b45116e0e441a5834f0a0616dc29146d79b9e27dc6018c8913f237dc73f8bad0b322e8438f8b5b10a22b2c545881f102e161482d90e9168a0c44219818906c2388c4d286d71aa143a66e789f7191237dc5d38e7f175a394c5d5859917421c7c5ad8851106216742cd89f5103e205c874842d0892112c43b80150c9e15fc45b9139165a0e4486f8f64a27327e465583f306163e3467650e993f232ac5d6836f1a8a0e445898b2d07e60c2c676804b1f19416e5d6883110ea2fec2168b4506de35141c88b1300962cb26e7cdcf228220ca6e7c385168a2dbc1b584490b3a166c4fa844b002a10b41bc8df7174e39fc5d6859917421c7c5ad8851103e373c5038c8910ee193c45b857f0d061a2c2db81b508de2bdc1a6838b21d1373e1c28b4516de0dac224859d0b3627d422580151bee2e9c7298bab0e3e2d6c6e78b2d071633b457b861f116e3e2e2bf8e429b9f0e145a28b6f06d611242ce859b13ea112c00a83791bee2e9c7298bab0b322e8438f8b5b10a2207c40b8e611eca2b441f68dcf08de140c42d857d0c3e1a32730c385168a0de42ce859b13ea207c0e38221069e2c4c071838d15ed0dae1c28b4506f216742cd89f5103e205c1b54df79cfe2eb47298bab0e3e2d6c2cc8ba115962a2c5268e6112b220cc6fb8b6e92b321444fc89f71956322480f8f8b12b21e5432b887292b310dc7f8885112b2239c7d44f8b93ee322480f89f919563fc442888770ab219644738bf520b63ea26fbc7c31cfe2eb47298bab0b322e8438f8b5b10a216742cd89f515962a2c526881f102e206c1bc8385168a37dc1b78f65085a112c22480150a963e2c59683f3061601d40da913d079209cc0eb81d903da44e45d1812b0eb2030c42c8cf3067944f6428895512b62864509901f10ee3fc442d86590c461894608513983da098c5d190a5091e2e927c5c817103e0dbc1b9859d1eca1f0c73f8bad1ca62eac418859b13ea206c071834f224e07cc5d1848f174a1cfc8524df7870a2d141bc8e7f175a1c7c5ad859d0b3627d440f81c704422c4c03a838d1bee2cb21b5c36f06e208845898389071a2cb457b80e306d50e161bc859d0b3627d440f837f070a0e0c5968af71626038c5f14e7f96de16742cd89f51f16113c228801511461ee473f4f8b96de16742cd89f5102e228c73f888d0ade19a43dd80149eeb0a0c00a4e7f902e3b0c445819f0cce113c00a4e539bbe2dba44bc8971d5137de1a780e315ed37963df888a9b3708bc110873c8e3f16645d0881b227227e44fb8cab191237dc5d1871f1ca62eb4426913d07da366c21683d110ea3dd43c68bab1bca21626cdd13913ee32246fb8ba30e3e394c89e859d0b3627d440f8d9b02da01726cdd13913f2335c4fb8c891bee2e8c38f8e53175a44f41f68599174221346558f8b0b3a166c4fa881f102e450c1f58f7502a639fc5d58195031a216c30f914703b2071c0f98377165a366c5a251479036315c3fac6850fea1a1a8a1c81b228d44f62ce859b13ea166440f881b227a450c1f19147839209ec73c5143850e0fa40cb8152a27b16645d08bad109a16742cd89f5103e01948a1842d10ee193c887828707d2065c0b4913d002a110c5b751438b3a166c4fa881f1c0944f62bf86849ca716742cd89f5103e394c8a44f7d903e03941a84e53a28e0fb46fb8ba30e3e) (q (ReplayFast.packedGroup 6 0x208293cc31b2501496e39684ca9107220c93c84a3093e167c3a990f117da0f7c30e819f24b54a265a4837f16614a1e1909000a50b09fc3a952838e5e132a610c82d18414a061938200a4ff2eac59c8b511a922c0a8b9c31b22e549f6878827f24f71d3c3a988858a321f02441c883110a1af48789279003a3d7c737819f002d49e6441862d1a76220a93bd26123de175c93ad22d175949ce301874d0ade1f02938c62d1a7549be5b28ced166d49b60098aad24d717644f950798d7a20a4504872518461ecc90b90790de93d7e2cf8f5ea4d3208472f831f0109499e4158d5e9ebf006c28d8f5ea4cb2c8459d8d531609498e319806aa4c32d645cf80751655497e0bc817b06a14076046901ca4bb0e4c91144759d8a46a2239c47308ea1a2a8f1c31923c549660eb8086a1bf228c86f5245872a488a442c883110a067c301924524b22fb492dc56f002d496644192578a86132a442c8851105486e18c921aa4a30fcc593524d81820212442c54309a23f9c26585990c72187400d8884a4933b141a6517585ba45d28fbc2290de943d64598166a03b023c2354f5f94be18726c5c31111812a4634584731081297e0b78885832e0542441ca5f15223d7c35e86c721e2362c262859923ee131c4418885248202244f3924f0e5a1c8c18187c10e9e09fc1ed806b241640742de4885910616648788c2f1cfe32c4044827f07a60f743a782b31a221f9c37187c0910716644418887110a1d3c1ed88209107166473f8cb104fe0f743a788831a21362e87a819f15223d7c35e90f12482492452f9239249a15bc00b89e71b16493a924cf5f0d7a2a4487a8887110a49343a7860d07b6344287aca911ebe1af4363903d21ea144c7e851739f9e0d427afca91249216648b9886b081e10441e98f5f00d545ce92b92491522494492c8a5f0dee47dc920864f0b3210b47f3924d0c361e342b7917307be005c85388470ea6279c34786a5213e21ec50d8d7d1a26458292bca9124a2221c92b525995220b7492bcfe7249949565d692538bbe2c12928d2490b323f9c30a52499522297c21291e9206e43d4924924d0ade005c266524d8e9a1d4440d83df0c35492616e8bed010d43d630a8619103643d2548ca912492131452f91f70d7a43c48ff8e6f0026279c926846708d61354927c0131475493692491f72497198c8ff4d8b8e5a362a924ca910d7a43c452f9249033e39bc00b8fd6a4932a4435e8a5f207a3f5a678c5a119e2004a923c197010a168430b4fd7a472491c2644a919fae297c54891f70b324924009921d18c1492652f8a9123ee16647f3861b02a2019c0329033220d47fe2cc921d0c2d3f5e16e8fd72489440e5df8bd517a647fc5e34a91884a47a49228a91240e1854737856f207201a48814a91884a2a4400b861b099e206c923c069220d491616e8e852205490e4f58d259a4a27ca920c0130ace40de2d09036a47f2f5490f88329b2b3b1418f8d94a47b0c2c8c551eda3da47ba906c661002e004c8b085d713e547be5b28bd523de2c726f9d20d1be548ee9158b9e9dab11d476a52398a6e127c264523796c21e3c5b1523596ce2f5c58f803316713d6e5a28f5b162548ce7628350a4632d9459b830b079548be9068b6ca45b2d6c03a8b2ca4572e3c2ea8baca4532d6c913c5df15dd48960478460a4470c641a750b9a1722c92910c599243a186290fcb5306fe2cea90ed1df0b79346e26e8d1aa4370e4453352199166248a90bc49d09cd485605d8108a4270804159402b8e5620940155211807a293a907cbdd16f148362eb85e11701482e41a8820a4130c6469352078b3e16840444a91802e004c54884cea40b22b440051df816a477a901c59f0b42021a900c84108e61a328ffc48f179947f65ce85d7175547ee29e84d0a3f3019c0348426a3cf364435941ef83de0aca8e4c8010a7a132a52fca5f239247dc8f38014a3ef067c0cb8cb0a3cf1ab487851c994be00748f391c90d461b1c8fb8015029a067c30c8513099147de19382d923eb0a040eb51f388b2116c00a51c9a392479e52f91e6a3e3396c4278b66a3df00cc59b51ed9d1a20ca8f5c8b7100146b68d68b9ea3cf007426684c90d461b1c033853723ce47a60cf81970c31479e00c801519c2054416a861b103e075a8f2c45f08ba005252fca5f0b321ab428c874d22de18528efc16b02a134261858d08a3b720a437a81d11041297e28c8a5ea3a32e642c38ba694bf47448ed86a314be477a8f1cec523c30e441a551df811a007400c861923bb054403384c8a3b74744046842500320074267806702a201a430c856f220547661d38ad08daf0eb436b51d7875a0d2a8eac6a91899474e5e284dd1711474628c8fd4a39f08840eb51cd905e20828e5c34b06a20eac07451c9884a3f528e3c53d09913c96792878f0d4a26ea8e2c37906fe0dcc55c4a3b811228ec65251c3908e1f443e788591b6e15dc0b282951359470629489aca37f051c0bb83e8a37b01940ba8179002e004c01d90af02462ab42f2910f13e5359e6b389b8a37701ac2898e70a1db3f3c87651b9833606541f551b7832a02ec08751b5979218845d851b380ce01a421451b18256389c04d51af86520faa8d6c5d7175940f62cf903ca35710bc2188bf4a35307e41d28352a34f0c741938b3b07e62da28b8c01522e114ce45b8532a34b) (ReplayFast.packedGroup 6 0x1b1c35e88830dee1cf497884c70b324acc9559317196220bc41091c30b3220bc410864f14d64c7419592b1002a1e341688d9b00d606cc8798483018603841bc91a7262b2e2c5d492db8bba2c028d3c30725b64c548d38bd6a63b397c98cc9e7010e28ea98bc59924394ace9558599260e20bc41092fb23861664195909d03a6074495882d105664acc035930d81c2454296ec8b90d054aae2cc925c94d714645354d9b84f20bbc1594c0586220e0c6024d759eea496208dca5723f61b1c35e88831aea4bc408d8599098e1cf4983925d261a4aac1918d9b1eea075a955c03d007e28ba6baca5723f61af44418725105a4aac2cc8d751a894aae4168a0924723f5c97c8753064627f4955819d0c314b46112836d017600f41918e772561473619180869e633cc45bb5189a5a2477a08dca57117247ec35e8883239a282441692dd0b32131c41083032312046a96eca0909923f5c97c853d13fa19940c78688a39b295c45c91fb0d7a220c9788599098e4c1c92e8303023543ce975861102fa01ac13c82ed0565046e2de868d21e6048406b811b06da366c01f4a9586320e4c1a5424b94ae47ec35e86f7152a4734125872514124c5c2cc84c71d8a0c0c8f691ef13ee322498c8cb10c9e4b742de531b855210a298cca0902da10a4151874f0f6e003c947531789924be429e800e8497473454a8a5723f61af437b92f1098e092a96ecdc307da030c0bb842905461d3c3c6931525ba487a98ad2db038a2cea989c0370dc1092e762859924ba20bc410824b238702dc2de50e79cb6216442d8531135a1d8414d8b4d0f8e2cd2125d30b1962193c2cc93070b4a0fb42f7832b25621e348738a6115be2d945c58bd317aa2f345a7884b10e610cc6a68a19143a32ac4aa88cd1fe2470c91885310495439e6e183ed0b7a030c5ef90e706fe0712988cf9713594bc691c84c91fae1d343a992eb00ce0064978808d0f814c2e0b680bea39b47ec35e91f90846473450484c90b324bec985530f9cb6399c5be52fb90320c7418f926925f54c2e2cc88210dc61d3c151930580d603948a851cd884647e454a8a5723f61af42648599239a206418e831f24d2022497d51cd8b32473297dc08721392a5652b91fb0d7a220c9828a950e4a20b497d8ec506320e4429b836f0dce1d3297dd1b3099216646a2d30b10412a569828a5723f61b1c35e88830e7a35148d984c90b324c1c92e930d25f620641918a94a61b0e6400982251b1a0bcc0819184a4bb4c1c33292d10c2d351676284130632497429b92a50ea6441c40b81cf1a894c2e79f8323064a4c264d9807513b14c1e28c86610c294bee92c8f7505464bea92cc74f214249643e0400f8cca003a982d1fb23f2108c9828d750b321322982c423063247e452b91fb0d8e1af4264873d0b324974952817701ba146421382a325ae416297fc3c9030604ea959c049077a099a951c81f102e0ddc78c92ff007d47762ee8afe852f1f5c14b87ce94af477452b85990b424aca8bfd2a31bfb45fc6fe4f7f879a3dfc1e552b3899248e4033853d2585492e42592b29ccb13743704a57a3ba19b430b8e650a6e295c0c6808d22b1295e336888314ae205c73286170a6e1e8c79151dda4964772966c013028a4b340355303a54e16f2980cc7514692a566af832507322a5271dc16d1c75477633193010b42477491c8618a603198c91c8614a5ff207c40b822b06ed3cd60bb8f34a5fb01940a292fb810e0a2297cd2391fae4bac00a52f786222d3a97ad09b1cea2a220e2c1c510654a8e5d48b9b0bb22c02059c0b3007947ee951881b0b3216842c184cf23f6109403380690e9a1d4c88392f12587199496152f3874a0d3a978c1511eea15bc30c52efa5ca4bb659685df15d54a9e975851325621d3c13c92a6a5d71d3416b8752a5d31a943db92b10e9e09e4973d2a70b794b961bf838b15d94b165af8bfb16914a8e95192c50e694b8e50c8e62a5c34b7c3c78b4d1cc62d8a96fcb611cc62d2a96ed1f110e5359e0098d66a5b747c45fc4d67a14e427c00a8d6722e14b5e13c92d7010d4b663dd8e84a5af087c0eb52d58026429c84f80151372007c3ac912aa5a707a40eb52d181161f0479152cf81161f02966c7bb04f21d3a965c14b010946261929188a5931d6481552c594121a949628fe709964a543a6910d00ce1edc0cc928ea58f4b1c704c8291c114b1e3528a091ae619b443e8f2f10521d3c169909aa58b1a945048583099e109403487531f4a3dd488352c38c321a140c681508127024c90ac22506de0ddc1cf9214a58307d41a552bf8bb62e3a95ecb49091e2d3295dc48f16ed4ae61518350a5474a8c2cc84cca56f3f9c7d252b596d22f5c59d8e5b25670fcc1e64c0588663012958c6ad1eea1d3a951d25725454abe356827d0ea54a8e95192830a6e1334956d2a50b793c8e0a0814b1e4601aa955c19502960ddc0e78084a55330f47c252a780d60a2406d8086a54b185494e861aa5473f9c39d87a11af13c8e7918084a17b477c1a84dc39b8642f2950c37106de00f411590aea53f10cc5a1529d8332477a94dcaf72533176c57940938026024c78c837694db2d9c2198b5080bf04ac536805f024d4a5e30c8685031a488294acfe70996150c30a529383c22ce2948c2f710014a3e0098150a51b18b42c1528b87520d32940c321104e))) (q (ReplayFast.packedGroup 6 0x74c441831b084a02c42a185b922523f3c70591728163074c212859906820c6c058842506823b4c06e80e5110636ac2cc8ff703a639746808fe7099601a429e8fd523ba1ccc45881ff1c06234272ec31b0d7a1b1c263882110723f4a3fbc31b080247621a3c78d17f10d0621285990b7a03740728ff703a6220c8e5834725663f9c26592951f4a14f41a086611cba00543fb82f711a14ace44181d3084a0d1c2cc85bd239603747f3873f252a3e943308f2d06361aa40f5822323e90d1e2cc85bd239603747fb92b31fce1cec02492951f4a1984796831b03d60054140821f05ea0f8c1a38266a5671cd48e5c0e50636131c7e78e2d00d5109669d84250999397618d86a9002a08b414082df07d61b8c30788208f972e5c2eb8ba4884b074c44184250d7a1f2c3968723206e36ac92e47cb8d8e074c4418425206e340472e84c900ce14f43e591cb0d8e3c4445c86bd0d06469c33092b2a3eb47d400a52b3a5d64272956c84717f1472e3318e089cbb074c4418425239640dc36384c900ce1f2c29e80690d7a3972953cb87207f176c5d24e5da376397497587a5234e42723e5c31b08021f2c81f52718f4646ea8e5c1d30d7a220c2129037239649767ea808923f5493e33091fb8e9a4bac3e051cb83a613240338883084a40dc39e86c70636472c35e86630c3247361ec8752884b0c6c29b84251f9e1b1c1f18da722e609fc7f641d383a6003c8e651dd810e02240428d669407206441c8a03055a0d328c4c48f16bd08c6118836e816702cc52741d3899a003e00781d323f6229c79341d3a3f618b40e94d4580ea2cd45998b0715d62c8c108878f070210cc6c18bfa9407206441c834e83a747ec263800f0e621c8c39686c70d7a465c92781d30b32351450185bc9b372e248ee8ba69407166453591891962193c0618303116a497434681b3036a01ac0738013254e366c3c683ed246a370c72d9275140621cc50d893b084601d419c8b0b06f62cf2211cb290657177457541d3a49e47ec263800f0e621c8c39686c70d7a465c2cc8d4514d6108c2de9271016e0cac0e9874f0f820b44159806b01c249d45be8f3f16ae4aae2ee8aeea4e3166453585bd0606482c2cc8a6b24ba1a340b881b701ae35d498489e89a8b209c6a2524fa3f6131c00786c7249e0ea4762834b103224f2927d1fb0b32003c391872d0d7a465c9278da8a4430c0c0468561244136a69758a6b1b51493e00786bd0e5a47ec26385990a320c0c92788350b7a3fdc07288d0a49f350c72f89f0a3f7003c391872d0d7a465c69d92f0a3db166495651cd8b323f9c26585432559470e18c8397244620840e68a66a32f220c6d5800ea0030d441a583af01d136ae411889b1b553f5e72d885a9ef7396c602885a9e8b0e9c8bf4f039e8a2d62602d25116a9003e938800e94af0414857400f980a47ec392872114ae003c35e886b10ca22bc7bd84c715623c0c5aa8f3f80ea2c9a781c59916d22f4459d830b1e062d4c79f90009ef7282491c84c91fae4be4033853d00324b0a602d1fb14ae003c43586c70d7a220c37b8f7b0e5e4bc42638c9716f243cc6028f0596ae176c5ad4c058b3221ac64b925d15623c146028b749e0b483c4178833104227dc9858c890c2e193c6ed4c058b3229ac8cb8833078a0de478280e101ae301403591cd25ad465e64b8ab114d608f41f689f913fe27dc66b8c35191244f432786171eaa05b494792d1014601ac13c8379051644543c68b6f14fe2dac5938d13117636ea89ec84f226b3cc443950f3971e439e2ed8bac9ef7219443586c70d7a1cf43f18e5d0e9e48e41518e7902ee3c127a2c5d716b53c263fc848a99c7193c34343c5a536156c1e24c059e3242bc1b648db96c601d459a40bb817600f2372c8171f490f067a28b9e82374b84439400f94ae47ec36386bd1106003c390872f023616642638a6b19c60f043728c050e9e4ac446d8cb1116e3c22602c7a7226a2ae400a909f220a45c47bd8c0513d51b961e091fb0d7a046c372800e99c747ec35e811b098e295c007872f0d8e220c1e0859914d61b9445b91e319c61d3c95888db19623c26973816705460bf46cac6790911338e3c687a7226a00548829171214e3dec55a89eb10960c2c1c483f300963c2450d88748dcb166453586e5256216f495380131367493c4f348dba5fa39e413c928e8dcb1e9c84e43c1a3f6046c263800f049719946588f23031a1f8c3f28688823747ec00786bd247213247eb874d0ea6397429e87a5234e3dd2007ca5723f61b1c35e824b023643cc3928a092386131c00790e70dee1c9450483030782166440c88db23da47bc4fb8e8d1912300c372930321351b963db86e515724414671917091b720646ca8e5f227a465c97a89b313d626dc4f7878d0706236c5fd50e78dee282418183c10b3216942f788210dc61d3c95882732556370c8f6923523de27e44fb8e8d1956335c4aa8c8926024acc658864f21ce4ad49749104a56b01d47318b22a1cf370c5738b6916764ad41f98ced02ba439a959d2fd00d6366c94752ab9b2a4c6251dca3b13cd003e37b91fb0d7a1b1c52b824b023643cc3928a092386131c18183c114120c0c00743c18b320f048f6923513ee322496e864f261d0f0697d83c0a38748e426492f90a7a003c45c91a78cca18640c68688a1e7295c08d824b23f6) (q (ReplayFast.packedGroup 6 0x3c34058881d06521d4c97589eb010a09fc894920c8163150c3028fa70c020fac058827f2252160a3f9c8270fe536763308665002d35d65cc8ba70bb22bfa656c31b08020ea41f182cb0909310617b8488987b2e04535c5e315ed28ee2ea85d915e527b65c28b950bc62bea4ecc81907c5275666b833693773d5485e40938126128c24f83ba936f20a46f248d196560784588487d9f9e0f8a435c22505bd1f9e0f08b1c8e6f2cfc1c18b0c87b315842b788008777167c7d28a6b068f4bac00b40b18d7a2082049c09311a2074c4418347016230bc30a86171cc24714620814d07b20ab41dd8823111a22443a3920a877714dc92d851903a60eec3568e0b1ae90eee29b925b0a32021c39b874f0d7a21aa058c09301620c1645388648163220c0e98f0d060a0d1c0498dab1106074c78688d101620eec81b87e710d71a948ee43bb9fce02c644181d31e1a024c46880b10d7a1c8c53587e7247230f429b861107d634448a5827f13aa05dc2c54305868e024c46881d30e5a3f9c266861b07b21d443d187e308ca0c121a3c09311a2074c4418dd9068e21ac1dd8c2f0c2a3984043808904fe341c6d587378f821c8c7f343bb9106024c6d583471106074c6ec809311a20eec7f390370c36477441286a51b3a1d4a1ddc3471106074c6ec809311a21af4391873114d636a491c85370c220f941f3832904fe0a14042806b013e427476988b51e690d1e44181d31bb2024c4358305104622646dc430581261cb40e98fe7206e26e439989b70e4e26ec25880b113b207847c289c7124a26fc64489ed0112021c01e803f11a24a543278fa524b601a403388830dee27a44238e0510e6205440e878d06ee27bc84e821106f622cc12682e12391024e1dd88d103a602c444184b10dee024c1a38f0d14761cdc1828d61206e186c7d289eb13b2021c4dd801f01120f641b68beb0ea227e43e089c110fa219496a4737877628ec44181d301263c3432780b10dee1cdc6b0886b206e198c656473791a229ac1dd8a3b1106074c0498f0d01621bdc43587369477220c0e980931e1a193c46880b10dee39dc51d92830a6e40dc30d89eb13b20f641b687510f1a1e8c3f189e910ca2fe442389ec9e1b3f54308805c9ac320743088d609cef024c32788d103a602c444186f71bb228ec941806700d214dc29e90371f4a21ac4f589d9010e27b4044836d106627dc6448e05103a0f8c3a489f105fe47aa702d271237645c43c690409bb30c9c7024a3b87761cec1a3c0930776234405881d311061bdc35e86c714d60d1c3978a3b060b1f9c29b907b0cc61f9c308805d14d6193c61e83eb04fe0a140358177195a0c149204cad93d627644dd801f13d227b41b6878f255930f619483d517bb021c82c4a3b9f322f7439bc6630c9e47ec30883e510320ca487c89eb003e27a44f6836d1e490d1e36386bd012623440e980b111061bdc1a38f990e6e28ec5eec327050e384c0eb4a3b8cc6193c5ee861107ca0f9c1948285010a28ea5eed0371f4a1d3489989eb13b227a44f6878d20f10d1e35e809311a2074c05888830dee198c3f385370c2248e402e907b0c9e2f74194832107aa27ac4f489ed1d1a1d3c423834697bb1f9c30883eb04fe26ce786806a8fcf473430d473787761cf202ec32700b90c160ce80c081270eec46881d30162220c2588c2f0c2a185c73091c50a6e14640a6827f060a1cdc941809307c60c9c87c89eb010e26ec00f836d0fcd024e13f814d185e310420182ad0126496435691dc812705347e38015194a427c049801f17ba1f9e96a8c3d17d51cde18280b103a62344730827f0c2e053430a85190776220c25886f70e6e26cc1f18d0724f21f9c15949b3985e310420182ad13661ab47418e77002926ce4f589d9137226ec4db8cad03c24aa2182c1d311a2398413f8c2f11061af4363830513660f8c1938f2c9367185428c8617029a398413f874f214230bc62092d725a626ca182c1d311a2398413f86bd0e9e1b1c30a85190776220c94883e305661f9c16887c11bb20c12948c1d311a2185428c8617029a398413f86bd0e9e42843638c2f1882100c68089f0843f087c16f4cad9d1e20ca208c7b111424a42049c82b01250db601e803f06f20dfc1b689ee8777074c4418a091cda0eec1938287002a05341f543bb87761a9446881d3110632b4208924d099a105c41044118d4a2064371886b1bee1d34208853700d5471646881d31cc2103c4354cad995a0eec0e98e6d0d4a282446880b10dee13347f384cb252a443481b8fa50e9a1d4c32789eb13b200fc01e89e913da1e3437183e1238a4ab2926c329104141e6423838917f132b6504888309ce4b1a1ddc6a511a2074c44183bb064e3a0c3718d10877723440e98e6d0d4a4a1c392809b141202c483c8f9910ca101c207841107763984035867b0cca131c9209161200a32b44f9507991a2074c73686a5250e41e43928721141202c444186f72526193c95985370c224ad440c83e507d60a8c035840502ee42740ce924ca56b344419489eb003e27a44f68e8d1e4b3c9495652b3a06e1d344f589e913da1e3474692aca527074c6178f2ca3eb0dec02180f919a5472e2b5856f0de939761938e0b8d5247d411680149a0309ec0eb48d18b3216840e992391faa0082212d293163d0d0645b8682804327cc01089e68163) (ReplayFast.packedGroup 6 0x21cc43b8e630f1a10b45b5824b16810ace987828305662e1c34886f7043e33dc41989f91382462e6c48e7699ef49e45b58321088227ae8a592e685671664963912905661dbc98542b3a2524c24876806b07be3e4c8e6800e850737cc7cc424b87320bfc10f88b7091612140d981ad036a01ac97e8049055a15fc13382251e31087e2c092f881cf039c5e988470c9e4c3c997859924b22cdc1598b650616092c89491bb207a185409685130a3201ac0a08145194a27ac3d382f50506087c970842d0eae462a125c64f0ee2092a159c64f1cfe1dc417d8cf70566100c5bc525981ce49645c5532f81ce3e62968c7ed25a14c7657082c510e94b1e3b8931c856709fc81d82b313d5349620481f506360d2a1fac76507ea3872073c0e70ee21fb43f5864f258d039e07380930c9e34942cc932da25246ec30a85131fda2582993c4ed1ab14b863568f4524ef4cb400a5165803a1aac8b24d2581ce024c32792e11f8e01ac69285a124ed34963278fc7207a024c970806b1a4a4c9c3568f452562069c3fa532d8f4e4ac2995c8b7193d48762cc85ba81cf193c0738df304971664034862d193640f4125921ca6532ca42f08b2a856707a413e82b2a64f1f8c3f28682a6430ec40da848ca393035484040e78c9e039c3f587ed1bcb1dc471881471f8e47240b9868884c3144c7ea40e7a61e37cc2cc864f19ee18b464d9307185e39840a3814d264227c43168599263a0bec13f809325c222dc2018de504c212340da80e70b79436621683eaa0f30ca483c90d900254c9687685130ea533de355851b1e8a33dc7145323828e1872876c31b21da01aa990c6ad19ee005298fc81b0c0e4a12970c58125c14c7620482fb04fe07d415951cd86363f3c8e64e838d5a0c9c74153199faa3764289914aa62f0ca483c44e18f32138436d530fa49e1cea73fd1291cfd07be13e81eea617024c2dd530986363f3c9735303812639da2a6c54d0db54c0667d8eb910ed4bf67188882a5f7175c56552e787ca0f8c0a392e685770b1c72482bb058a093297cc76f01264b82512c6ab14494bc6107879b15c14ba629886b2a5cf09fc03552e18ede144c3178548a5bb32ac4e08763225614b46db52d9807200dc36f48ab8c6222ac68a52d58a26152282ac3fb20a94b4634187711f8d362637b84b11b12003a83ac2a120e94b1e7e386829ddf1e6477752c3a2da0dc28a3c069228d4ad606e8960a5672d8c5fd8b4ca55b2e3c873d0e717a94aae2eb8b9ea4e318a43138d58a49f493c5c5924324e22ea2899c69f0a3644cc81e92a98c3a05bc5ec485d83f21a7c42e86d0a527040c01e48f195962a2c47840b386321b441a788150d421a8c05952918bae2d62946c6c50eea3f2293dc0df06a5498e34b86da84572574931822b24f5493e921924ea50736fc5ec4acd99ae32ac8158acd18d149e6594837f168142f6595837f16853e4e2cc90bc93df3e4c44089eea17b039485e5277828a185a938c5d51cee2e6a34dc1630d35498e0e7895ca4b70fcc18583c895cb1a64572438d87120e345754fdf841e3f7a92ccba90ab617545808b9b0b3218b47fb524f9cee37ca921c6c3001d49061f98d4ca41b452c8bc51cd87d21d1481b861b103e167c2cc83e9050e490a8e4ce610c32207c3a283e8a26b44d44238b7aa38b100c15283e2a2f30c848bc51bba25232c28cec7b105ee0b7a86ec66b21b9465e5c684dd17551ebe3d788009837103c60d518788aa114c00a503b865240ea8b8c59f2267146c257874d0ada47ea87ccfd5050e075c28c874f05b61f02690cd2110e942f689485c08a1f167c30b8615028e143c0355079829e30bc4da8fc69c27100c7098d00a0b31a0c24086848163282c05881fca0830e9c8ce4ca580263292794c015002e004c794916099ef1e9c67b4fc78c5e498a7a2c5190f4a1d32792c441230d31062218c409cef166431685ba9b73239c49782e89107059c0354601855a10aa058c2ad07cd024e00780b10126150c3168db88163003c05888831c121802714c59f002e053430e46018126150c30080930c5a003c39087250d7a02c40498543110648e4264801b0b3e18740b7806b1e4a05440c68c0905460a7c7e384831e8a49da007ce77001e024c2a184d0801f003c4418dab1c5140e641a853e9e5b39a45be400f9e5a003c24f859f003639dc05880930a86220c30e816f02a201ac0c68e2918120a8c14f8fc7114612227e3d22f1f332e6c5c585d5175138a6796800f093e167c058861d0036024c0b78151011a1af48fd8f2d001e127c2cf80b10c3a006c049816f02a2063473b86c71c522fb43f2868a8c13207c30489b49eab0a7c2424f2d9cee024c2a19239016213242cf861d02de1af4792d28500d53c365888211168539de31680929c1707d41a7487da2e60c6c150887c9c0b1a446894de585fa452c1594db98e461342267c72d09a10d1e8a583e6816302c4336866b0126180c2a18db91bca40e41a384ce9bcb024c2a180b11b7219b433586030d7a1b1c1a38fd09b7302c404991290cda19ac44186050c0636e48cb92d9002d36e64da881d2509074e244883b090502c605880930c06074c94640b181621c8c35e8db90126180c9274db9812602c439685430c0318b4268458396ae128e9558b5a816302c4049860303a7128c9758d9c8163024c44181d30c06)))) (q (q (ReplayFast.packedGroup 6 0x4e1c1d68c5b1b154e3e5b587590976346c5b753739ee24dcc00b8015002626fc00f89e71aaa27ca6c5c5b31b164e349c5c48f16f9362e2d991890e6a4e1c37b938b1cb61a449c68759091e2e7c1e08b8f16a612ec6c5538d974e2e642ea8b88a71722d41d6882706323ac438f8e5f10421aac8ee938923c649240fa80d900d54e2603380690a2618bc6788d6ca227444c42b53878b661ce28c4d18916d14e1695d8b7ca707208c44e8ea11112113c22887b9269f004c9a7537f904622747508889089e11443dc8013002a458400b89e70baa27ca8efc89d1a5146268c48b628b67477c2d99367970e2e5c2ea8ba48b67477c39a8c492476477c2d98b9d0e6a1cb45e08691171a2d9c62491f10e661bdc10f8bab0b0e4dfc9b38b7aa6ff2ce4212830b26fd16ce8ef85b280bf038c1d7805ea6ef177457445b38e6a1cb42d98a6b970a2e542ea8ba28b671cd462491f10b661fd65b58b6f0baa2db22d9d32d0d221cd410f87330dee4d9c3fa8b0f16fe362459489bf140e24dc18583f303c233b42d9833c8feb1fd47848a6aa3eb2c445a18f0d165623448fa8af49e1322c4399809b076a06d4094868b200a066c78447f58d221ccc3fa937716262e4457b8b2d06160fcc9c0c3871af54dfe48689bf18bd1fd61ce8733013606d4094812b0fea040c9bec63301d94d9e34888b101360ea4762936726ea29ac5798b0f16fe2e045a080f90b0e0c441088a7921a929ae9bb8a6b17214dde2ea85dd15e94dd60da8129200a066c2435367904e24f29abc1c7007d4cb65ad8b59265317545ab530f941a38728efc5990c5a326c3fa91df0b794a7e94f8b588f0f0a9c15684888c771e1c31d496192c2223a947c37b166d48967a990fea2231854888861c912b0e041b247358e6a490c987932d112a3e62613c81b0c0e309c5404ec3889e11446524e9d811a48924ddc08d003614540a8861c912b26ec00788950c621a1c76187b90f764a3c30c87411d393b0e31888951d86118a974c52d25d14aa65988691166547f62b68569095e02228dec8a31a51258631689609ee3228c7b84dfd97b21d0431991bc93771fac4dd873c99e33f1c87d86149377003c39a869f24864dd47e3903d0fd64aa44dd8cf10b4237f43dd8f29010a07b43688bd90e8246f60a086189bfb33c440b800f0e6a490c9ba8fc70fd64aa44dd889126ae4ddc3ba83031bfa06c43424cf1801e1cd492193751f8e1fac95489bb0c2a185c289830326ce01aa4ddd243011a023c3dc93070a3246f49858cf1103e186444887570d8a04b421689bb23fa3c0c91e9328a553490c996873ca2cb146c81e92a922c94cb62cc9375265946f640b808d011e2ffc98591bd17b14c2e34f930aa59b4ac49668086a6f707cc04242a18c7244a45ec8f1305421d3a9bcc519142d4dde5ec9356a6eb07dc78947358fd61cd29b9c2dd08a2441484f8017002a45840098ab9109627cc4dc83110b0e1a4448653718a322a02213cc170546109a9b7cb7310ae1d645bb536d874a07ac1a95249874a4922613c513184d4dae31691fea6d30be4241536782d21a1291ec84b24794d9603385471ad94d8e5ce85d917554d863d8844f111d4d7e22d931701094d7630b8689251f06340b4928ea3bf06348ef535b96b23c347438b42956b2ad41f99104a6b31e8c3b59356a4b7212c92d4961996225840cb91dea68f4d1c65853578d3e43c4985c74f1e9e1b4286ec51926151fae3f5800f26ae228486e86630ce543764508451089e329486e88150afe4d2c7a2502d86220fcc8164f459c623d129abc7eb16f14d5618889a4950b27dc60189ff186a27e41c1821106222a129a9c42d111d4d461c48a74a69f005400b89b89b132dfc5c08b290b0e36229a6c45d111516ce2d986b6a697198c31981b30d114d261d8848aa37b05bc30e8519002a46f2968c4591d06021a3f5d3490fd6003c33192d0a15320ac8544011a4a200429a4d3031be54d1e8ef896087771aac28d83baa68b1d3c40e83ea9f2701947c9534390320d328cec44f233928962cf8a24a683116c8f98017002627ca99fd2a512c118f6600863d183221a299ec27f20754cee16981cf04753b1e4278ea71d8d4ce60a780889d4f213c753463b8c76219299bc51b010d4cd6289907aa667038476953318bae2cb2997c0df035e04aa880d101083d4c2e50b8e7ea5fb187c7fb52f995fa177c5d2524f8ae61a1290ac44924291c7e2cf85a10e3d003e007924f0e694b860b8817306994b1e5cc848f17394ab65d3848f17553f8e2cc8fe2a4b302ac068400f801e4ab290ec2fd03dd0c5e77d8317117907360ff81cd03924c92680c3271a01473619383e8a0df0b541f24d8986162432285c50b1b121522742c2f70f4e43326b6c6151ada18626c4c7db0ae122ae71887a71d090ace8a584430911099e1d281f504cd003e455800e84972d6c1858b2c81cf0c8c837400fa61e0acc0738bd3108e2f1c9278bbf0d220a0c0078b650496286c6c8918a849721cc43b8e630f1a10b45bc824b169d0ace92782b319ef2e142ed8ba285670a0c1598a1b1b2218b495386911b110ace00791f101ce0acc9878877085a21cc3c685db16b6398c5b7824b17bd003e141924f0b3218b490e800f1fce28c471842b38506039c9878b8d0566211c5c386910c5a33dc50d8d911b13362490e4cf796ae) (q (ReplayFast.packedGroup 6 0xbb45b949b9928e0c446ee898507923e247ed821721a90bb6558815105da2d84695918885db2db42138ab105da226c9c242ed96da2ac40a88e0b108a0edc1d78b771a5e26e4176878d1b61382e6cd848f0df2294c41188890f1a4e3a6aad1d1091e0f02695c823113620f2558cd5506f234ac705839d07520ecc1da8f531b86402c5588f64a01728ec5d24ab18d2228ec5c08b2d15622c4a7c9c5d915f93dee0a8883c9ecb2d6c7aac5d915dd3d4e5d185d915f5382e6aa8b6f1a5637f62ea8b6a9a572e5c5ca8b6d073a0ea41d983b51b862dfc69591f5172135564588d549b974e045894d8b86fa2bc26c4d2c7172935ee156806a9adb0c642d0859f1eca4d5c6e54d5582a22112074c0b502d603a2699c82720a5346e7a7875299a32dac2f18af095630fcc6bd49ef875221123c4c70b162d1cd64e78b2c8b671e2431d8ab082a31cd40a885b3114e18c46b18865056227bc2108a6b82e61a1a4f7cd630c6234cc64b8c430a82469c6b645b382a21cd445386311ac62194558853b0a82469c9b24461914e44020a8c15108c2490c73b44618b6605443168e771fce024c2a29221252d05460a89366884f2e942ea8b8682a305449218e770b661cd40a88427248627bc39a88231136222492187b909d628946d58823113622243dc82dd14d61182613c37b070e2bb2535c8231ee23b3452fd161002a49b24f7c89b1d62208c44d88891b56117c62582dd0f7228948b091e524d9109e0a892431cee16cc213873502a21cc49309275139e4ca439880752475273e2ea8b288d7f3d4c68941518d7e05423a3c4e90ae11afe2cc862d1cee4adc8ff4151a72e16cc3a381510e6a208c35f93831b56226c74e88890f761186230871f832214fa35fc1510e6a208c21385b30dee273c38f87590d7e2d6c5ac8b57097627bc68d46bf8d7e2db238fc8230e3e27be3c690a2939f05449bf87348e8f054439a8823084e16cc37b91df1b56226c3a3888893732dbc2c3884b24a21d6434880111bda28346c88d7d130a333436e830b047e2c1a3a3d39708be11743a387b92306479400989b88e8f1e345b6871f0eb21afc5ad90c116ad1c7e3488b63174e47445c48b35109638141858f528d7f1d643488011109628345038d911aaa36220a8c71f270e16cc35f815113de3f1a0a8d3870d7e4e2426881508e3f109c2d993971b861bdc9c686d79cb629ac348848f0eb22e7c5c783c10976230235fd03d0e6a16cc52f86bf272e4e349c58a6a8d7f0e8441388b51d621c7c9c48617260e0c0c9ae808b24290bb6251923523120bb45be44a391b62f42176c48f04b701d459841518c3e109c2d98735270e096c25183b3270e096c2d984270c3e1cd425188b50c660bb435f8151102a2102303c2d90475128e2518607270a1a065e7878f17ad181e5de878f1785128e9cb91891ef6281c64486bb0efe119e9c58bd083d3023496741518c661cd47e385b3116a0be4281881902a214643059039035a06d46b3810d01de03048ee81e925ad0546319862f1f8e187436b84a305620542176cfc70c3e206c2c2881f0b42167c613860723ba1e340f492af25ae1d5c15582b10f82407417693971b86396c7bd90bb140e1a4464486ba85db22d4242425b8e6a4e1c30f84270b66209c1d089cf1f8e18cc4f786bf14be208434786ad23ba096c07784670a32182c3a3874b0182041c6b3822505da0b7c21693971cb646247bd8a0d140e364464489bb061626148e88cd10781119e888861d06e20dcc0a5822508cd096e1d0882702063ac41b9868104b604a252fc323064a47724f7c81b103e16842cf91dd044209f496949cf8e6a4e1c1d088270a0526ee8588b30910b4d8c58148618a8e1e2a0a8ca5f2016054236bc61d1502052c25182ab0562121416e846a894747ec3a9901d05463d52213c4a30b32109c92185bb084e490c251912903f63c4a213d387084e1cd41d68c5a884f4e1c2518735075a16642d984271fce4a54049861509821e2c2dc9116884f1cd41d685990b663e4c35f886123ba1ab418e81eb0dae16ec31a91291d8a3f2496b92af110a109a430d2b5063e037470591288d7f28944dd84ea8d774b145e140b38d7e1aec05944a390c2128c39a88231b16490c34f8dab113622243dd87b909d628944e784611bfa49a436885a126f5273e4118ecd1ee20054440c01322c22ab42ee89e690c3128c39a88231b161cc41cb831924861a7c9469267016616842cf81f32421128e39a8d8b248616cc89984a311022eac5c68bd90bba451c58144a38e6a16cc6c59243226622045ec914714a61cd41159133248622045ec91471b361e3c3bb8fc7207a1d5c72d869f0dee128c5ab8b41139e2dac2b981b30d09128e8a384a30f1e451c39886f713de10cc18889cf17f602642b9857514361a140d98b6f161a2db45208a7f15e2161c1c0886093df2cfc4f783a921230c748485147875e037c0d891b0a2671cd4115869f0e62026c9218817103220e48999147251a1b440f991070a32144c985806b0116021c97080d9028a401408680c091031a7c368917103f607cc88385192616480c4408086a6171f04985422b8d3e1cc49218827072e0c646af928d0b42167c368822b03e600f46375399854e0aa41a84d8b9b164e5e5ce9395975617545c64d8b9b1629aa9c9cba3272317545c24d8b8e6a) (ReplayFast.packedGroup 6 0x2caa70fc84f06223a6a6e7c1f9142209c413682cd0475372e34f8fb495af0ea44214ab9939643fa51bc3ad1c4d2266192810888bb208c22e889893e71cb48594807916e0bdc3b587a70ff910868e18a37265a198c33086650c9e10849b38d410d1e201c196869113e648ec55c8d55272a0fcc03a87311c1635d43c78873143232ac56b88589aab1a449c94ab9865a2ae2210c661065a355431888a71ac621941588dcd084205cc68a91769aab2dd4327866316da1a3c330832d0d222ae491d807527261cc49ca913d143232ac196801115af1d5c365923923f52ae66e79392946f470c33186610cca193c51b8b75157235045e44ab9972e2e942c3832d15ae2ae47c94ad796c20fcc5e5884f061624345038ea714322b5c52c8a97178a40ac7638fd720aa2a3443b85310f2a3ae2653c733226528de51b932c948b1e3c6534a37a38619845228d41114e18c4432886905620cb46e6842102e628dc8bb4cbda3fe20f21dcc83d108a209c1dc4ca78e06344a51bc8a7146d29168e186630cc2199419687f513e64e5419686650cc2198c32787f513e629146538cbd1aaa2e8c39892749aab161c2ea923b20462e2265ec8b51c16387c42583f306160cb403a83c1197a4992653c84b0616355448689a5140e28646769055205613b431387591536297456d930117a129161f9832d0fea27cc55c8a4514760c2c5d68af7174617145a28e63194e421255cc8b51c1606d41da8733013640140958129020642bc07682f708923cd2522c3f30616291457b8b81139a372a522c84b0616161c2ea890d134a281c50c8ced20aa13b43138b8f15862914541930093e727cc5ce8b9f172222d49088d8924c21cc463d8e0b1571484617b88b51a92382c0da83b50e66122c04d8449200948266fe8b6ea3ff28b44224dcf8e5a373a8facf4f0e9d31662278c58a3e3347473149f38026005c4f9489991321ec444549e78026005c00a89e693e700544f951e58d3e1dac87851df83561a1a8e1c2ed1f31408e3c78ec69ddf1bfc7774fa99fe23ea279bc827238527764269022919f229c46746bd86122772059c6bd0165304e1938c129c0b1bf47024d65905a3592793c40b1e6d3b667938ed8a3b71ecc411889b1112198c35286671116067c6708f4d21360b543aa90f10a7643f22a9c84d0aa53ea64258fa8950b1c245425079829e41e26f1cf6d1bc5012e437804a81671a740594f099e12382a6dcc0971b71384e1938e129acf005c6b351b18d52476a8a6c2872299430e3a290c2a19b19ec8664c13850e304a831c6fb20c500ce196803284271a641094e858cf63a12150c69f054132b62218caca34f1bfc978487d80d221f28c1c19f248d00b6185802ca2cb228c9a548ab80ca22aa8a7c7bb25a13dc63348f7084cf0be41334231905a08c2886c30b24953d7e7af903c9a13212c6844d658d523592833c82b20cd3fae2cc910c9e6f0c647f5447988f23cda739c6ad1ce5436e4509360a1630cb490750a3872248221e2c83107892fa64168be89f970c748a742438d3a090a75bc8af1d6d3e3e43791f09c37127c70d4f5b85623e3a109c79304261b727aac79117e9118e0538f7e85db054417688a70c62118c40b883c9beb36c43664d819036167c62a4c37986e1b8236bc6d70e161c0c58d46d797121c1458742ed82a21b5c1768d5f8752353645a88449a932e446fa8af4983f164c60f4ab58d3e357a508c1f31f950bb636b815105da209c1ce884285db1b5c17681511c1622140a88e0b1b8635345088ba517222d6c5d38b45165a2bdc1f980cd06fa0ce449b8c89180642c445a88231b5632dc2168f5a942335340a88e0b156a2ae47aa81511c1622d46e18a111c3e3512508ce0b14212ae672d8b97173e2cac5a18b99253e2bd43c78d491b0221d255ac1511c1622d46e188231b563dc4444842d089e1ee486d801500262ad400b8aad157227744f94d4d82a2373a4eec0cd06fa27724dcc78f086621d450c89551956286c1f98d4d0c52189c4dc4a5f802e297a36bc6d716f53b2e5c685dd1605373e8518fae8daf05446e78c3316aa05441768dcf0dae45945ba8b7716de2cfc5be8f3117f6286c4a38d7d1d962c34382821121aa45c62e586e09d970eb4765516582a242ca888cb6f15e217745b54e69875e21126e7c1511cd234cc5b78dcf15de17645ac4dcf8dae05447348d3316de44446e78b2b228f17645754dcf904e34cc5088dcf00e928465088b9e9cd3444436b8b551cb617bc9288b7516ee2db45208abf16de2cfc5938b7d1e62161c734877f1a9a286c50c86290c4e32ac4aa89b9951a40ac6ac8905124e26e2888d11105d93ebe34f876b0d961b3491c8faea22305448885133876e2112888cc6d102e20543b590a327121b2c36684c914163022880cc5719fa0a9c40250b38d3e1dac36586cd247207ec0f99106a1633bf45d650a38d3e1dac36586cd247207dc0f69106a0a748e43654ecb83f21a7c7654f6583e63152765d11b12ee315440f877722c936c691c8d1ba5d6346a558ce9d11210bb617693968daf054469542ed9562054417688b51b622eec63d8b85177a1c0c5af8b4906224e0c36b4db19b622e5c1768ba502a228ec705c8b51d9536c617688b502a231ec17688b515620544859884507520ed46e18d9b0dae208c6d58889089e11cc2b1937285db))) (q (q (ReplayFast.packedGroup 6 0x1d4a31dcc3b0e7220f2266c9f10c76180433286610c9e18f46b38467050a4e549158b7f13760c6c2ec8fa7075e133440a867b1f9e43b47e982af1f7d19ee18d80690a264c943aa875704aa385c8a044cd8c02193c31d89f10c7a119c9ca922b13762dfc2ec8fa7075e0c6c3328d6d099a24e433b867b1086401439c826323ae3f4c1f692d50eae45024ddd30b08ce44d45bf88471436161c6c889bb061226146aa8b7493e30c84413863b0c0219846b6863d256e430c6b086ad206e477231ec8a70c7918ee4f888271032205c40a863b0c021994327924724da48e4308934108d243c4402875707da48ec8a0d135143232ac70e939693e3180433289f10d3e430a31dc8a70c7621a24f8d1411a223e8493683290a3627c28a0c59f0b42183c30689f118a6095402e50c38c021994330832125023eac6b6860f2545304e96986cb0a7601aa304c3b5228118063008c1b1826430c23393950c3e18bc7e3914b267a182422284431ace47a440d86ad269547a6216846724fa4dc43ab878d263e43e64238d208c133f1c99e8dd90c124d2a861cc1b1826119c9ca8601116a30bc81e91dd0d5a430c22284431ace146492e8c530eae1e342b1931f0d1206d47d385d916ff2dfc5d250c3985e40f48ee832713d64c646ec854120b1421618490849f4f2bf457f848f15f5304e30088b5248e2f74609851921a5304e81e8c2f0d3e4974934861897bb491c34f86331f8e2f6413f927d250a182c1a34601983647a45ee88270c02206440b8815182618bc7e3827f1f4e0954234927d2652430c5404fa7903220549738fa71eb6182c3a94c13985e18549838e61269600546098fc3055a43e2300cbdd104e206440b881523d2306c300846921e21ddc984cfc71cc11806923931725ce4c2499189f100ba051c5ec86011fa14c8e28d903d1f8e3d6c9424bdd98362f74991534ba3ba1aac28d903d0c5e13445408a2523fa13aa98fcbcb175a2e3c8608bc29faf3f5c5ba4bdd8d3e2f743198fc717b24c7c942827f24fa41bc28c860b0a364d1498b80870f812f7634f8c2f207a2f749a581470c262f6492e534b97ba207c923903d099230bc34f91e90c32146418192a3268211a4878880517b205cc34253418d3e017498489b507d630763a28c1ca5474a8c8c389f0a547017401e92a297bb40f4617869f260e185c730906f1a220f843bb8bdca65349f413f8f5b07d14b4e36782af0d9547a660d92d326453ffe0c8808d23d23ffc3425323a412119a985cb53148a2d2a969d2d322214c065a185d915d93b2e7658baaa5e34b7c0a6931700ba021296fc08b011a38a2969c1ab25a54b5e1db8e26a5a7023404587c1029a1a7c92383030d0a18cc7e38bd904fe49f49a24c1b914e18c46b18c1b20f6150434152d197a21d645e150cf96662cec59c90cf16614b3e03380650f154b1e52a8a9315a630426c3c37d1b0d37ee1d988b31bf54b161d98e2684df0bd4112826ea11f0844586506f8d46423a402d06f07d10c0640287fb05a20c0295ec2f504dd3e861938fa09b9f3a4c5aa471d8e620eb46e746d78dae2f1458c871d170d37e61d08df8a56f114c22a8d66a56b0ab410252af855e0812956c853108e368c89a5297856210aa622c2b1188949ce2a284d0a4db1a7c6d492690c35360e6c188749f9b3f3442d52678a32481c30d4faf8e5a27347d75247a4ce491a934c14717b1491e34f87750a26491c90391faa4cf1dd41305265880a2f62233c467172d31163c588611889498e34f831b03e644fa928c06503f6315a4f4d03713d1492e1d79214a48f1a7c3ba851325d647ec6d492731dda18740a7925ca4431cc41d6911aa42b0c6c7e78fd3069a07ec06f806aa4231b4404986cca097060452d904b213947fe3ab81d91c1d470e190836ea29f137c9315133904e0e8471350d58e5a372a859c66d08b6223231dc63b20f518f631e8c1b90ca306c4334f4588b6412a0c0cf450652053c0c0504b829a0174045866d1c524d7a7c9c45908b64272714c51b1c513d163dd8285229e1aac70fc51b0ea937f622c93409b1321dc439842d0f1a3a0a6b6c6ab20952ad628c93231e89118617686650cc213546a083a9116a198c32784611ace2ad45cb8ba517962eec5e48bc50eb24b7c50c8cab0bb2387457e83ed036a12341678486956b350491d8ab516ff4ab45d14ab5948a119c2c38d551c3d291695e8b5088cf36245cf446185da199433083a9116a11842d9909e88c30bb426a866308c20bb433083a9116a199423391610b670bdc3d38e85091a3b1410f8e0088cf0bb4331864f24763e4c348939088c313545ca8b7f173e2e443278b4309ba1bf47318a1b1afa33ac4e68f0c84574cb44e7846108ce08ac5ba4467914e16ca115c2ed0cc627cc1158a4513e60bb42338b6d16de198c5bd8f2d0c9e44f450c89551956286c4cc8947101e3e4434c8697148229fc55f8b3f16ee2ad407d88bd11863ea4313862911bd2ad640685d30db24352522c46705da193c4f9913d143635f49048b91173229145bf446785da198c5cf8dfd175908ae413839704562ad46998d6c88c32dd44e7846116de119c811c69116e53ed6425884f17ad119e5b68fb508ce17545c68fd7a5762dca233c2ed0cc62f5c2338bc29f6b2db417686630c9e22c466e8b7d1f27161c70f8e9b8baa2d024e7cb2d139e) (ReplayFast.packedGroup 6 0x198468082ed13e6198416840418042018441281cd0e4e18440208c51156a0052020c061104a00840e687270c221e8429386651a02010489646118ad615bc37641cd8c7a0732177cbd117861c3c5c741cd839a008403082ef103e167c30789eb0c220a06412801505020fac16e84e71ce927ae17781cd0042480c4f542ef80c21af41774ab5829a18460cf805c85df01841778723039a00844f5850f9cda1edc14287550c22146c622850e93d7199484e49cf85a60b5c7a648858eb22dca177c061039a0084412866505da3404168c2cd00831edc142875505de146c02042cd8cca36740098c7084c30b4416686ee84570b4c16b86ee839b0084030882523960734047808d103e481c307822f209907360308d5500c200842b5856f104a1bb404792810055008603086a500c200846aa85190f6a4de49038fc70c2900860308a230041011e13f87710e9d008603088250042006400e84e7008e00543db92f4808f018401082610d7a1c8c3958c1b0456461c1438327003a00640a6844507d20fb48a6878d0dce011c0eb8cad0812073235ec32723a909860308c1b004208ac1438327104a340422a8445029a0fa41f689eb0f1a273c35e8cad04c23f3a35ec061104a340400e8019008f06440cd842d00c2011c04d86bd1ffe4df409146bd910a2df4423887514322ddc6558e1d0eb22e545d18b3116921af457d49cf80c2209400e8019139d27ae412801d0c13139c376422ba5e227ca010c22b0b3e168401046039376297a115c06113d61c8c60d88250c064c2455a830300ca08ac6f380ed1a5a37943db916b0c12297a6f3cc2f267a004c7ad8e6c9bcb34b43db909c9a5b2a2428d8a8084574b7c115808503220ca4905868a93d7306c03088251a5a180c9848de51a024c5c4f58c710eee146c00b87b71501379603088251a5a4b7c92680849acf019c6ff4d558a321ed462945658ad215946b24d3d89ca12ba696c59f0b4231c2680c2ed19c2312c3774cff900a41e2638c03f00821bca55ac31b18992a965988309169127ae98b92f11cda005c00a804113d527ce74187b7002927ae8be92f485db1bcc85086ec808f1cac41284e7008e0bb24e7c69d09ce273c62a49d98ad21594376456d8dde15b437949cfa6ae1bca176c4e7007e1bca10fc7b91f25018610f86631892087c33182ed18360184411889b11121e346d587b908b611644f391f31bfa005c9a78013213e429c8b0801f0eb24302210c3af18b5018610f866305da198c6d5845708b2208c030889b111220f4398924304723e4c2b186831f8e108440d920703e23402210c56920de18740a7842123f926f68a584868f1322c4653460380d218bc73045b39f4e2c0a287c80520760c9c043450ba5762dd2274c3091d3111868a38b2c88431a84351808885df0ca467f42778f1e360a115c66525e1087e41882ef1162087c21082ed0456273c3308665075227cc23085b32209087e17788b10fea087c18d8e0308020ea41a68277088213a428580e907d2273483a450b9c16180c399809a89d322c41d48277088211147018c71137a07ec40b80e91f8e186c91c90d484ef10045fe8487036a03a210fc7f505de22c410f84450882110c4e6809b13d6297c69e857f0f4a3794274857f0cc2200c17e84771f8e1a2210fc2ef043e1e9c13b44cf9a5a1e245c2427785de1fd410f8faf011e13ac26782f711623804401914b056619e433f883d04ee276210fc2ef0fea22c410f89cd0136359c4f58d3d25e22a9210fc2ef0fea22c44e68d551ace087a274c57f116243d40498fc70a1e1a2427481b30a1601aa4f5cf090cca26ea10fc9cd0136087c8a589eb0c06207440f8d3d156a4bc452f4d67904e0c841ce8eb1198a0dbc72b90aa9aab22c47058d3d25e2297c2bf8de50ff534f6330866514bd32b67e783d31eb614ec30c47898f122eea60ec3ed17bb211c43b8d1d1c39134640c8815050a379a267c285043e13442679345029e2f72268c76f1c6213440a391af17bb3a0c5128086954b1e9452f49f5908e41724f8cb451d362d0a38ec2af040519d66688b6c8c0b4c045a244cd803a3b9213bcc2f050209dc287808685df20c417784210456273c26a84cd08c23504300cb5f16c22da45b1848f16cd133641884210456273c1d488b505da199433089bd0092424438e869f099a180430282cf21e212340d98bd88c0b1a7c243848503660b441658bd90e9d180623587c1154a1212266c69f1d8a104c2898775220d0bbe30086610cca133445a86050cea18bc3188fc705de2f746b342ef85de0aca302c6010cc2199426684d5116a425c3028d6708ce110c9ca922b16fe27c42ec8fa693e322d470583b5036a401439c8265091526f670583b5036a4014398809a93770ed40da90048c0b133445a92472296181418d8e03075234f465681fb22aa0d3403581710919181626686010c0a491c8a5869f0cca198440b881924da27ac91c861108860fa400a827f1839181626688b5248e452c34f860109aa32dc04d86030c0a183428d882120de0ca44de926b13e91816923914b0d3e198481b926d23f603ac3078bd9036605f2301c8b5076a4dd2266c6010cca198432784cd0c3e18143188fc70c06359c2339395245627c495689bb07da0c6c40249f186424adc4da4603899a3f1c30086330c0619ee34f827f17b2)) (q (ReplayFast.packedGroup 6 0x3d6c0bd86ab1ea143d67ad817b0d561b447a8c543093e3d4403550ed8b3613142e08f5b0da127a61dd89e89a832b3c0158ae697e3151464b466d8cda39da52fc19d025125c65f88f0a8c1325c4987414b9a82052c4ec860882971aa452f814b011244b21e0c3c10056161a86ec7571c3943561f483e3032e09526f7c42d07c63cb22c3cdef0b0e2e42796cf2d16a939367268ba0a18718846904def8b0e37ba860cb7b20cf18845b64225844a419a859c02d16a942b64da90ad07c929de3208a76a15f211c6db885b0a4a056c897477f8efe2d523aed2c100d50a862ce82a08eb71d6c3ae50ab90d21dec6e850a783f601aa4e3c4d909b62fda089c309137e271c6018925193241ac12881130675427e4338865081e374284dc8250e5620fa84bc72b0c1d312e34e8ce717d2112c625508d903a207c257400f8056003a2c3c5890b0e2e8283ccec5231e01aa82ecb7f1759413600d810ea0970e2c187908ca07732f481bc8b516f93ffe43285410d193fc62b1856f0d15294e7f88fff14a540d607283971a06488c1a686c702f6170a7f8c815103248847f8500187523a027f8cff114a53ffe96b8ff181363f8e07283af224a04aa7e9c5dd17591076453841c9f7f0edc4fd49d793ae27ec0304faf86360d347e980e5055e01aa499c1bb05720a4c10d893305cd3806412869d0e4615b47004fab903220748fb4fa9903e3d8a7d3cb3d20562c8a0e8c1d11032207c40e856d0dde1edc3a08fa500293e6634f8bd90da207ec0f991071ef714e403540a182ee02820e6ce17173500ae01581cd1ef600ac7cc4f9585560ac42444f9383f61b327bdc02b1be525de39289768b931d7c2e44f738bae3a627afc1a926913d3692f90009e8b12942734f238f021ffa78cc13b037a0f3277ccff124e23ea2570c79315c119ce45086729d37073c1194e99968a0dfc5964e7f82760f3273ac6a914cd2b8610b8ae09bff0c646ff4e47845246326ffc1051bfd38a638c871b161d2ac65388bcd177a1c4c5c44a71956229c45c54e17971612ec5df4ab18e1a2ac2704cc5703ee01aa700c69d148d0bb6391869d05d9379e242848b22963b14158817308513406415934c99e3379c5c38713177533be7238b870e322f1264dc2fd0ff932568988832984725148354bff9566404c557486b85ea21aa4b0cf5b22411fae5e08cef1791198e0f98f9483033254419414b8d4e1aa4043402b8fd61e8c0c0814b0cc600ac2cc862d19364e2444f8bff207a38a44448961194a205494a876b2599267e1658f4e8fd7198c2cc8181271218b45ff83031936267c331859903024e243168bff060600ac0a58c9b207a32943dd87eb0d3e4b345ec916516f11fae015814b0b3218b4331903d03024a544b088a316f106060a5802b030234047a28ca48297198c611802b0b3218b464d8bff207a1854289814b0f46227c3f58e29111220546788e170ed64b347004cf1808e39fa0a5ce090cc618b481e8c9b1846166473a81511d3233c40a587771bfa021274cc66326d639d6331862d0b322ffc64d8181029a3ca2704c5990c5a2ffc33186150a260c0c64d899f0cc616643168e090c5a16645ff81811e5139867a792b89c5340f430a86170a2605047188f229c2f1664704d03d252a4d1a700d1f50d9934063dc851918a634026ffc39506e137f635181f10d99379e37d87071709379607183529b570bec13882af0ffd368e1d5911a9aab121c98d848a94ef29dc4344d2597822ce46ad8b1e98471664316866319362ffc81e8e09032e139c6708f2e95631c645c24a718e1e2efa52fc6a70d5202124e7ce8f038919b636180928cd71a74262906f10420ca4638450f8e261c54587445d844e463210fd14b07c500ae10f8a5f1046166422e86a50f663494015866b0cda143c84d9217139e3b04360874e80571ecc35288231c122ac47af84e71e5e1bb48d882d90055143e692821f0b32308c3d986a5104619ac3368a710a1e426c2e092a5016e4cda692c21f0b32308c3d986a510463e840c083291a022a246928e289a83129472a4ab18f7a2ac222ec21f1046166469b86a50f66308c7d592811512146c1e38a1721521174894889315424cfa69bc32323a934b672b8376843f226c10f4d258cd619b400b4d018b3219ac3dc851921ba18743559338988b17745c44a5b8e2240d2440c5dd15e10a8606b85be843f0a8441185991f420604859821f1876198c44487b911010a8641186631ef5087e41182a114be412c10f866311110a8652f882314b6208c41e8151188a221c2cc883d0e72490c15085ba94b722344458a5b0cda1eec84e4cad9fce1b043a84c458cc63122360cfe70d821d5260dc3ad1a492ad65ba8af116de2dac58689f3167d11962328fe2936f113c4db4a5f8c5a198c6d58ed518b5220600b888093e71374108838101f23be487f49eb8f6e3dca3dfc4e705d9183e11483a1214a3722301c7b70ea9143e00e801509ce1efc73a42cd808207368ed80608083018435280210cca01844128021039a1c9c02088b305990b466288014859b1844168801505990b463d682f71a6e380433c82b2839b008433281cc8503211c6d18872839b010401081cd0c1e16842cf881f00c2198426a8281240600ec30141cd808200840308d41104a19840e6872b0e46143c04d8f19215e297c79289ba839b) (ReplayFast.packedGroup 6 0x1c745e08bc906ea2dec59c8b5117922f040c8842d091a0de441f8b1f13ce0ecc5e949e7885a2f045e48b5116720de441f8b1f07623fcc581483f8612351c6918c2886eb1a445a88bd70fb60dd45b38c9f163e1bfc6c28c35091a0ea44a489e717a51f6e18d83e88e3b1e8c3d0876d0ed61e9c3d2801323ea47dc0c881970fc21f743ed87430f1a1d5c2168dc517862f2c5a986910e3a0de441f837516d20c447438c9f16421bfc61c4e8796d20dd45a98bcb178610b459d902d16420ecc72d91d3205520fe3d387a30f4a004c2228b7c8e3b2f2c5e186910eae12341ba8ee907d208ec40c831b107e1c7459d8bd504d2356c5904dc58f4e1e9400988471b8929e61888a791d0d47de2258b7b16fa115472d8dc58322067c3c68757085a348430f8dc4a3eb06440cf91f39eb637128f8c58f1755474e5068a07199e322443a86bb17aa2f2c37d923ea39b206c8e5c74f0ad21d4a29dc74f0eaa14ec28e516d833e004a8b1cf9d07c945762a185be80af114c02b514181c205ec2de4127875e038c0934c5f97122e345c2848f170d0cc66c88993130a317c19885b4a23b0fa41f1819708d1428e3c7896c9bf3209c6fc507988b6116400950598f72004a7fcc3e5238a05bc0354f63954616f47b18faf81b6021a6c3c3091b0d30be81e8c2f010d3ce624791d319d532762cf8c9c9dd30a1c8e64d278f3610d443a4d1f8d2e3ba2687cff915fd0b7e009822d1eea1edc16f4be589962f940434c71878a4c52551d10f22b92a260c78684948f1b3436581fb098e01aa512c0e513d7190c2de4897a2d61d34736850d002521fe15781fe8ebb207c55146f58d4a1ecc8a08f2e8dd74acc5e844178d4a14ec87e84168dd33db452a46e395522162360c819069512be22283e288f31ed43db8012878f111400941a583360492042c5a10b3e021a01fc03f00b615142a383c70a820694042801d044607ac35481d70e8616ec40b86f509ce472c82c446b8e520bfc13443c781ba16742e04267905a45b48b141a5807e0e941a6834b01ba07ac042c087007e016c2a285470b3616ea02dc3a51d023b143ae403f810a00fc0d28d0f00b50696392854509961ca47b78aa100b61b9c071804904cd00fe01f8547068900fe395831f06320c6c18e88190eae016c07280e3180201ac0248267044e1ba401f8a25211a145c00981a5068b207c2dd41a58c3e3dc41e28bd3176a2d3c5b28ba917aa36dc32991f0810b016c1a2831d1032039460080e301ba1a941d28c71078e02140d244178e821bb21e3c545034b01ac0248d1e810b206435289eb103e01a429d887f095e1bac024826c80b71a9404283c7082e20644f5805b223a069220bc3a5069a49247ad85450b810f1e40b881f0b3a166c97981eb18e106961d2911708ea49243c587a110fd016e04283a5222e1a943b98c0100b61de46e98d2706a64d0c9b68faf103e0c7c20b8f4f0b82127436086f30f6a095c85081a502fa065c2414085874a445c23c83c7010a225c600805b0ef2374c851835302fa3ebc12f8483032e11aa042c4790e4a1ca41d291170d4a21843c58a890a8a1ed437185c10026350c40f859b25e607ac04244798e4a1ca41d291170d4a023c3db822708f221843c585450b82205c2cd8a4688f3445c352805b0ef2374c6939343103e1bd479c85c0878f1ca43929079074a004c3da8a891802016c23c8d2702d24db46d3831f082e145c1e34a898e4a1ca41d291170d4a21843c5887f0a8a4bcc2e081eb102e16742cd8a88a0f30e9488b81a5180241e443085450b8538ae7158012a3d30fb471a51dd81ca17028ead14b088a12228d8c82d04521ca463c51af973618845da47ab8f5a1eac0094c798d4a31e28becaf71702178c5c8516597a60a045ea5161914626da8a6c29f013d451e32891aa9d5b188c42f4a4383ba0014521833702c23ab28a0cf470ea90b2643982c910ed44be393872b00e9331e1d88cc6a24b24a445f81371efd42ae2c786bea13f208c7b8889b18b2330e6618012a13b2d4c4b68b449407205c7348ff701c6280c8874a278d3e1dcc43286cb0a86289a7d8c82b111538be6ef85e316d5191e43486471c5d3d3674e888b0ade22326eac5450b7534560478468881b14743a84041914e01020e4c6c90b8502262dd85bd0a8a3fb2020c40d10d20724044802b0c6e01020e4c40d10d2329418d80191c5e01940bc8f1a8113103443388690a8e329418d8dd5054a374c0358f4d02f2072478d40878112021c04280129a1f03946004ca5881a31ca556c5b7094e1bca481c33b066e058414e890293cf0e0c10890928aab33ec3cc85550dc124fe407830d061e230c77387a90f361b7246bc7730d3e3ec2105c9f7180608441c189ff186a1c2436e880f06ca0d840c386970dc2082c49085db01f203ec56488bd11ae3f7a476c8ed213d1bc639486f091db3064855403b91da24fa00bc72d1a1d00563208d148027279c6528017002a004c01d9125104e45842ee8aad13764272896d1a522ed44968928ca513ce45842ee8aad1d464272892cca5116a4272890c0e10362048a794c6410b7932967948ca493df382c45a89ef1f39235642686530f1e235443950eb8eee43aa88dc17b0c9940e629e85430d11323e412869d191e3b02784c8271c1606d478489bb011a40e2882c36b0b7932be65788329ea3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49e8bd919281270b3c8aa401fa71a007c5bb40838d0e1a343338302803f1f347058ba70a46020c2588b891d4a2f1400f8bb30126490c3ab8bbd2052040e3c690be803f2e9c00f8b350a46020c0818b4d06123a945e2858f024e1a445de87310543026c131c3b50745049e37b8b89178a2e9c26e881504c61afc4d2878d1396392c87f87311635020e0418bcf0a462dda041c12701360a84081835f01860c7c041435f86be3b345bb43a3836a26ec52f8f0886bf0d7c0818b4d003e2cd45e88b771d46205c2dd861f076a3094093885304c62c6c1bd809b0612236c7e689bb23d23c221afc35f106a1f345bb435f87462ddc1da8843102a205c94186ca863f0ed45bb4127824e16ec6df831f0c820d7a1d1c85306bf098c7cf431f8e624b5c40a92d322be1b2a131cbcf109244240158bb2824f0edc40b85991082389c5d98127179e21247cf412791522dda00fc10301c6017c09382630b7e207c2cd8be3003d098e081805f024e038c1d7831f103e206418e8ff71922021c2a182631ea20d4a131c1f504c63f8c035431f81c60ebc8418ad117c607d404384a10982450403541278032006c18f859d054247247fb81f90a862f9202fc0e3075e026c7f18da5024e063c1af810f00be0c7c2638ad11af60d3a1afc127075e36940c782a1021d040e75288270746210c08182a106be2cd407183190d8616fc2cd801f03e62f8c39c435f865a040c15088270746210c62d8bd116ee324c884835f0e62236c1908441149e2f641b68ebe98b70e8c62d41038746316c41383a310863ef436386c3166a1cc45e8807502062d8a361c0e32489040e75288270746210c7de86c30e620c840818a4e9f7b0d5491583a318b644247cfc35f16ed3ce67de8a1a86bf148c1af8e0a9c973f9c7cf435f9d4a0d7c45a8a030c750d7e5e78ecd17a23a945e28bbd0d222e2437e8b351c960c243e68817106a2e9c26e81b5225a2ecc329858f13ba26944cb89cb0ba60d7c79c512d8c5a39dc983912ca053024c550864a9f3f2a84325874c9c9713545a64c1586121a441bd86ff182936e637f8211123a25144e58a19049a06248d385551b71374e108837b0dfe40a2527c3210746209c7528eb11cb2374a081c0190206293a6e9c321104e392c043920b050e47343a787c1230e3e7a207d011081e30646e988649d4b2ddc45a8ea516ed3d0e18481e11e85491e2b38c52a09f111c2434f77904a413a67cccf9066d362e7bb86b89a971eac50042038e560e8410147679b162cfa101c7671a960a9c1014fad904a3eb291fc3a113f52f8e1d68be285b30b6411c522b802a279c5a65223a36611ec88d9176a3fb3f5c5bd51f795d2178c58741b78e3e06da84bc81f1036425a2d9c5b3160914fe03a8aee836f14fc7fc81b6806320f40188840a3eb1ee43dd8012a3231a8c8c84d8b9b162c9a467c015119e21028e9cb41168a468e2ee8aeca3032c3c9bb8b128c8b191464b41d5988607528b4c5e315f9455e58a85891621454e5c185dd15f127ce408880d0b1e2e0c58a8af9168e27cc5d85149975a163c5dc48a5a53e2e7a00acddf114a00543fa5139a2fa28ec6a440c18182021a083c451091100f6083803ca1d3386c3a950d3974a194c5d8409d813a2eba7fcc53f00ce05d48694f8b88a2004a2bdc1b5116e12322b8c2f7089e122a1b6c5471eb63fe2140cb0707162ba47478e8d06f206d47c588af116e228c58f8b1b22922c8403a8b0b16263ec41f684052296100c1b68815102e20b458c878f091e2c5c2b88b150ca60a043108aa3162115c65908b1b1632123c58b8fc70a262f646d4436d960e3a3c1bc8e8d07163e2c45b88a3164201d4585914915d20c840da8fb10806452c2028d9321d20dbc081836d02a615c41908d6d254115c67e3857b0cc21a121b6c3eb039e0b4c11a836d00261a948b584e50a1a15ec44b85710a8a39ac2cd80ce9f630c842418fb1053e0f8a7d8c321013e0b2c1f14f8b95d206d45838f8b2292122c24391490552027c720913922a63ec45905153a29201d4585832109a20dba8a4c44d08822c8403a8b0a9f172ba40da90f51f16033c88782fd091a122c7ad844b002615fc1ec868a9f1706d487a8f8b002604140da9148a1eb0bdc8d14eb5905634a47b88eb4a0cb0eac93d502d87023e661088d8290db22bc4364f658ad2386a75ac66700251de63bc8eb4994b00743518f64943f287c2fb441f863a0c7c043400d994a1dcc20f8c73001a05ec7cc40d981b2021a743c6671d0d3fce40a88192441323e24e8c8e9fa30ebc83240178d3e005a79dc487091a0b3c04f4eb58d3e1dcc639886502f601ac15690f51fa11de63bc88651886235e2a188d69d0f19a40094dab8e46304a194c329010d09b611487291b92416c0cd90a522d2455c3548a010206454c0248dab040609b26e2c39f2301348e00e86a90b6d32f64588cbc9a2b1a7c36586cd1a36282c4cfce1b0ad21d3a3f1c69f1f4234447728329098a021a335c66b1dc91bce3fd87fd0afe386c4cf8750899b15b437985b7242e13320c9c7e50fc61a340c98682993f1e943d38012987343ec7d249e7914e3ac241fcf3b10ad153637c87910a9a1f3a3f0c6910d2a086a3eec08d1a291c764128eb4896b22fc25a8c0e86eb1dac3b687570f1a1e9c3a187a50f421f743f087a30026065c0c891f523ee) (q (ReplayFast.packedGroup 6 0x74491a81d316f507460e4802d0ee6052c017910b01261dd43b5875703a22cd45978b331e962c1c595862121de34843828a0f085a23343e88b2705c20e7445a8de683a300b401780930eee2f643ba876b03a249845b681d3873a22d40d9914b1e7507463b586d7039200b43b9814b005e442c3ab81d103a618848778a0d141e281c6be88cd1912109c2f1878f0b1a25b458945e3803e2bfa2c6c78f06aa40843e882e30b1a13545ba458d8bd601d46908873031610f44b5807f00724c4a0e9c4d516e1074601685e309aa2daa0e4c02d005e40dc4918b7c805b00b4454802f0ee6052c049877717b21dd43b587571376442c0e481d117962cec5dc8b2116a62e7c310830906f6215c2c68c2883a3442c0e489bb036622d40e9807503a22e5c5c38b6122963cec1da916883a72cbc7a590c31655074688581c9137607443c785a683a322d48858d210c3e22e20e4cbd716722f245a88b1f0d02221a016c1c914a6293c21688a9005e024c0a58bd90ee61dac3ab88b50366074c452910b0c1a074401641d38eee1dd43b5869f229637642448ee5013e390416592390ea907265298a4f085a22a4017809302961ddc5ec87750ee61dac3ab81c9229606cc0e9809f059622d47ab88b8839310b445a8a5f0366074c04f808f06063fe4346864f0c3e442c306802d023634740e44a5f916a446c0b98a5f0916488c34685610d0d297e04f808f22ed294e04d842d11522f640d783b5116a121c0bb878283a307442ec922c949f22a45ec87750ed626ee45a8643117306cc76d48a9805e2df43b5814b0dae2ddc5ba8b710f1e2c3459f8b6b04222dbc44ec96d09ba36ca443c30906f63e6241dcb710b122db2362c89d10463164444888d0f723e2a33ac0c30c3e170a017c82311361684017845fa152117c661402f8efe168484f889b1046052c5ec87750ed61a7c7a6802f0362026c7fc80831d0e19a4443817905aa1d54091904d0a3900be049909f1136208c01740938eee2f6404986c5103e0c7484f84210cea20de3218f628eff208c44d85a108b6116466146c581262f643ba876b0efe1b14946883b24be020c0b9817106a120260f981d68eff34ac04945a19136208c750888b04ef1eec74341c99552215a0d3cd431cb2021a049c093034e1dd49258bd90cea039432181c922e5024e34f81a7063648843ba8fcf17b21dac1d48e0325c2024a0d3cbd90eea09dc07281a720020ea4762881f06a61b246df41a784ee069c0a58bd90ee6168418c90348b433cb452980e50eae190c2e18a2516f61b247be83ed0dc6281c6448b7119d22dba13bc7730296442c3b5875704ee0c643bf8f2d16fa2dec2d0906716e11dfe3ba8ec50752069c3bb8bd90ed62b5c39886c506a605c445a8f3a84ef069c3b9814b0ed61d5c34f922104ee4a34421460d97ae2d9c5e48b1f160629b45a883110d0240b213bd10b06f20ea41cb8f2d16fa2dec2d0860d04ee18845b842779e1a09da306d1b5172d16867988d20834f1dcc0a5910b17b21dac3ab88171032209c0d3861f1eb605e492f834d0d920ea47968b7d1b7e169c5bd85a11a421e3c86941a79032205c0a58bd90eea1dcc3b58757034e3f2436491dd10324b847f9860d1d8a024e45a848d0126121a306c8271e5a2df45bd85a10c9e434c34285730b4e1e3c3bf8a1d119a1f3c3828b0c8b4f007c6ba45a190322f741f68fd10ce9069e7f98827102e1dcc0a58bd90ed61d5c34f8379075e0ea441c88371e5a2df45128d7516f616842b986830d1a329473781a70cdd16865ba878f0efe286c50c8a1d128e32ac466935b0f9e43bc3828b1481b7021c06d85bc805b2da45cf8b0516422cec1c380cd0059052e5ec802102964ccc638459f9f8e30e20a2c145010d14fe7da8e5b16cd09de5ac8b99173e22945a18b971f6a0c4413b41d18a7e2baa0a5c28300431ddc7e38bd90d3e008400c801b0b42051430b93071ec6199403088250e461efa010c7771f8e1a7c01080870b3e40f428d8d9d1ec6018441287230456180a010cbd90042052c0e8806101ca3b4a0e8c1f3063a1a7c62687230b323602010c7771f8e00845ec87750d3e3fb40a08ed300c2209439181d11042184c40487b51ca615b20a5c7771f8e1a7c2d388170b320184391860d0c321d040a5460d8cca1984306880980263dd430145a78eee3f1c5ec861b0c2e4c1c87d87410c9e004c40488a900c24ccc2d38ed2915300741168e008b4f2f640b880c30eee3f1c983802100561dd43b9876b0eae03ac73b866d0606485c3468ec1116a40ec2d38b269013209c61f45a79f1e046c7968767143642cc4a3927e804300842d382cc804300845ec814700561ddc7e386650cc2004c14288a90a360ca48df880917aa2eb42eb8ed3173d202601086650cc22f640a387771f8e004c454851b06520a148df87730c9e20245e98bab0bae3b4c5ce48a9906a480c30d483580ba45bc62948098eae146c3a2832907d60fa437ac42d1839169e5ec81470eee1664894861b0a361d1419483e9237e162a010cbd9028e169c774817b00561dcc3b58777237600843ba914b117229aa2d3cbd9028e32741948777185e169c0438f5b02f2168467f45a7985e481c28c861d02de053c0358eed010d0ca619383288747203440488570b4e1aca1afc547090e12140ba82ab00d50c7e3528a170de9) (ReplayFast.packedGroup 6 0x442c5ac8d2b914e103a680c321250239640758fd5050e473428e8d6718c131be6d687d688cb11940304c6187c611542298012860301a42a3830094ef021c1a64121914e21043208a772022233c2e1812120f531262c7837d0612409a618cc6f1e6d309e41383211ada309a617cfe723d91a063408bc8984f166441392811f4630bc0a780570c36318400991831ac12f961f99084956b1c8c75d4a538f421d3a4dbc9b7100a185c30d8567002526de0a68c3091db11341cd81b516ba121c154809f1c82340238fc829114626dc529458b869e07ec2c585bf069a131420f434f869e1c7c1a9446381a20014231489b8a0e17da445c2cd104a406a3c9c84d0f2a195c5fc477f89ba2daa38fc81d21da107a362c6a317c9168640e841f08bf13143684421a25e160a13bc8a711d906de31288de82e709dc44d81b71d62208c42083b512fa2fc43bf85a102e61a7c7a690f1084106de84f8277113625f44118bf10efe168422f81730d3e3a748788e87036d14f63c98f5488e701ac88786830a7a16ea210ce8708e6004a13bc42104ee108444d8ea105ba312482c8473811a1c7a22cc3ed07e60f8c2c1442188b2226c2398cdd168a108457685dd16811166239889b104621041d68cdd084224f422c86c51116476c3bccb870ef22e92445c58306221b4c3488ab48ef3177457e4473a3b61de45ba91db1a56226c411847310811de644d8823108234ac8ed877908e70ecc39c84730b411de6593889b104634ac8ed87790e6618ec88847798d8a226c411884106f234ac3bc91db08b200ac4458aa980562dc42c78b6e91171a4439c801516f62aa42c1890d126e29d458647799046226c22c87791b851166445888908b23a1a3dfc8891a023a1a362c5a116e6113c74386c488e7113c22880131d0e15fc2398d7e824304847ff47799136117a006c00d0ef113365c18b4110a24d52176cc2715d60e04591422d899a396c047808b045a1efc176849d1dc9396e76b84cc9c4b2be40668b9293fb160c26a8f3e8acb1a9419092811cda03ac7ea82870aca461c00991b913f936b66d6896c95a30e545684e03861207846dc89a50b0a3052700c6251c49379e8878c0c9bc31ec439d87fc9ba715fc3d74db39d0e22223f4c1ad116e1fa42c091d49b630b3c0094da98e5208a45004d9d8f56338450047af91421eba6c0c8b30e3935ee224844b002535e618c92c29aeb22dc7628487090a06cc6a1c2fd00d5349e743888e817702ec0ca8018817702ec0ca815299f7205c2dd4107835a041a3adcd590eb6078c35c498b99f61e644c54d21a14a0dba67fc37f06120622640c7991901332e184837f07f637846574cc38e52438a197c691138232ac4d28ccd065e216264ec1b5116e331a577c64f0d15183e395860f1a660c8c18c82038092080a2c1c58315de20943e68b549927443c2e14c918d9a291c0fd81f3106d2b561cb83191f7e3ac43618ad501360ab47f18da500d6120445391f898db0e5c18c8825045e31b2637c319104a34dc41086a7010d31b61b78c6f18b7066c0844c4d9cbe021a61cc8250f99309632d8cca983b1c14614880f1b092d9e0ec801695df2d9c5774c1181e2174a22fc82708be16825f8c72d18d92bbe5aa858315de026c13187cc95df2bbc1d98b5495df2bbc45a8b5495df39145774be58d42021a577c58315de3b345aa42a1939a0a847514aef95c22bbc4e68b5495df2d845af8b0b0dfe4cb45b38b3d16b61a445ab84dd0bba43fc57789cb13a6017c4e08925164a42e46e984f90d6d2d9e26a8b5495c32d848c48ae116cd2f8e4538641102e16ec4348bf110c92e2645888448db3203c36c836496bb06d41cd848a96b32b845b3853f00562aa2581c17718012b9606e882095c3377c5aa4a6d8e4648446d886ca94d74b748318c10911b117c4464a5f861e032419d4a539d0e223225acf490d6a1acc0ee84b4949f40ac6b7925a93d316f480c80d693af03ac41041138702044a4e7c80f15c91536348854c937700ac4f4496b865a273a491c02b1b5122a60758f62910f20c4025483781d620da18fc7b3063d202600e91908df3213c69346e38056275a2cec31d1011166e37c8ae080af0c8402b43258f6635e2075c59b0649037619180ea810f037404341438286021a09ec13d010d05260a4808681a7034c04340d781ae021a06ac0d5010d053e0a78086816f02dc04340b98172021a192c59d010d02d605a808681d70c9404340bd817a021a051c0a3010d006e00d80ea81db006c07641538036054a085c01b0215006600c815282130064084410f8032043a306caf515f228a4581458d962a18845884427a1822dc20e9c8a303a342a475a41c982961dcc3b58757005a00bc0b993970e6244e400f8e0b24762dd43c78b7116de43043298da082e700b43988d2a81270ca4688402f805e1ddc5ec930d17b21dd43b589bb222100be01688171c4e0ecc96b9110805b074c3b98b7b0d3e1dac3ba8bd9029600bc01681d102e6074c3b981c92216024c3ab9275084e194c597807516b9109e6028427143232ac371442790e644f491b41738c86209c19092811cb21674043816902e61a14181855d0ac6314a0b9c287064205cc0b6813f07c619bc8b7924682e7017441a8567230d05a60b981691dd1074e26a802c83a300b43b9802f01261ddc5ec87750ed6))) (q (ReplayFast.packedGroup 6 0x21bc4aa8cab1096214c40a8817104a16f42df930b0c3e10cc42f925b0eae09cc4cf42bf82b222d400884d5013a21bc4aa8cab10a60cb41bc88451082205441282bf261610cc1be925b0bc609cc54e902b0c3e1d5c3a9874f19f64c0c7b242bf916a0de4420884509aa1cc404d826304b5056604e801119ae32ac42583f3065a2ddc815885b0eb21d5c30f8b7320321a7c0ac837900ea1cc471391330d9a205c3b381ed1d4105661968c6903b21b343988f3e813b004466b83f3061622c404e815916e61cb4422837918d20ce40ec80c3057d05660088a23013a2dd44588cd710960fcc1858691134a05645868a75070e0dec795415991620cb43c489c90ece2dbc19c858f01863b4c5b8409d8022288c458860f12aa335c42583f306160cb426a89cd0542096c634833903b2030c769858714ea0afc5d781591526393c6ee8433013a496a15fc72d17e2205440b89eb18ad056668f80171775027666b84d5139a22c4150825b0672029c0ac81db0186076463a8cab0122230c311892b10be1d5c7bc82bf05860d844a38a1b10f617d44d2868f1da23b4c04e458799ae0fcc185825b067231a463a860f12aa32ac4258b0915d229cc58c8b151bba10cc0628d1f24b60a3c0de8eaf117a188c487885f0ec6079a12dc32d05da2c241be8ae8845b01e409d40118022161c0308825065a22d412d858d172a32e4391869d18f608b22c6c25b0022161c0308cd719564b245cc87271c16273457a871d070e2c4212dc0110b0e0184655825b2592335c2c688b506160fcc78f87270e56178c6a98b1a84b7004445a858700c2335c2c68f77065a3534393872b04b516361f9830b06f20ecc1da839d18d20ce438e81d9019a20ec57d40118b0e018466b8cab07e60c2c1968b6d0b1a4b245bb8727116221141bc833914ea0334586801115e1163603086d319560f0c5b98ef50d3a40ac3ab8df51569161e65588530b0e109c67645878b0e335c1f985ab187216341bc83b3073a31a40ec871d0b8a20ee391869d1a6a315400e8c8e8e3b0fcc185833918d20cb453a8ef311a1163665585870b5622d41f98f770b8a4b2438e8cab10960fcc5cc858d14ba2a6c310883b10bd17166558a29172916ae45a8cd7195616ac1da8e0b1eee1c9c5d792c9176516ae5c983f306162be47128d5306722c541bc909a8b0f183c66b83f3061616ac2e28b93175e2ec45b888b50b0e2be45f28d53168e37e458a4587916a29445c9884b1d62382c5a3872d0b0e26e45d945c58b56335c19683c3197e2db45ca8d7f0e5a17145a18e0b15ea0df45b34d7f90de49843988e0b1a9132fe65583f3145116ae65583f30b562e5c5148bb090771d8c3b2860f12aa335c42583f306163a9c27186930d623abc7bf8f59197d16ae42583f30616123c34889a5107616345c98bb30b5627348ab45ab99ae27040f086ff0b560cf22c6ccab0b122e6467688b30b12255466b884b07e6214c185832d078617cc1e589cd085a23442c68d7f1b760e1c57a4e15908616f41bc8e149d9b1a94529460f8c1e2afa5b3cb6718d1183e7068adf19ae183c7e88c69139a2abc0f08ad30e5a41dc5618acb0bba2aaa307cecd0186383456f84d5156e2b6c3078ac71c1a2b7c66b8cab10960fcc815885b0eae1d6430f8ad30d3e3f8c63481d90d9a1cc403a8ff382e62b9a7f1c37b06fa2abc55592d71fa7205c2de4ecd9c1a2b7c038806f00da0144026804f19ae32ac1f9830b06720cf41bc81d91fa22b6c26a8ab706f60df45578aab1f7e3b347448ae7091e2b4c81587311c4e1d5c40a86cc9fa322cc26a8ab705420df45554fc992563dfa6d9cc591b653ef63948fdc9f6b030c19e81d91d4b1a7c9084e0d958635b62ed8aca8c1f32ac67685a519ae18845678d4125f62b7c03088250c1e030c0668aab1ada2b4c5f892d700e935b666b8cab065a00445578a7506f235b455f40118e561e247058ea50eb20042307c5a500c201c4037806d00a2013402783f306160ce419e83790c1e2aac70692c703c22abc3958e0b157d183e2d28061104a0e1c5f28aaf156e2afc96286a50c1d055e35881569f3f14bc296885e9f331894657464d80d201943264f8f8c5a00ac3718e9e85670acc00940ef9cda004a076c0ef01da4a4c06e83709f173a7c590838917a93df6390800e9ec71ca40074f55883e20827a6c3f11efd3d2e18c91e09907320c3ec4f3b8d3e052c9084315862a243252bc82d0462295c1b84cb18c5a05343328cb09e6f035c2df4f0d803a1ab46b04f09855a05dc0354eed810a053c30d9335136d3b6e80a8872976f417404e90d30ca6123c5db4a5b9b6e20fc503896f0bf21d646db8a07191228344c9887310ee0b243ca818317ea260452d8521096e141a52dca5b0b6a029c7a4453fa2160b3429f4d1d9a3a43ba71fce3f1721267e4cf87529daf0ca441041f183e201aa75fc4c50125162e071858a9d3f40dc74f4eb597861c8c81d4ea181ae16f274fcb8f175a3a7c7588a209a03209c6804e9f971e2eb404d8fd3160a2df45c782631d462882006c8a71db20032081c4b10d5e2e3c40a88251c96040c5e54e9d835a4752737c4b10d5e2e3c1428cad0f1a1edc85f8bca9c83065c00c4dad8636069c1438c171dd135fe1da81b50916121c8d982a900d605dc6b6c09b0f0535863a787530ad214725acc1731d3e) (q (ReplayFast.packedGroup 6 0xaa408a85c50c1e2554196822d177e2a4c5e1815f07124a241488f91050246c41e68bbb014e1a6434b88c50016242c47f892d0ca228a4068422d9956212c1f9885b02c640ac29880250c1e255418584ed09c6231c471890b11fe24b42318f7f0c4208b2280c2a9174e1714154901682b3206c40b881f01d607b40ac91ce8553183c4aa8cd71956212c1f9830b2056216c54685310a0216943718625055236ec19e8025118e238c47f892d0232118a154c6e312aa32ac1f985c5022a1f0c4258a8d10b640ac298860f0c4a009c471892d055217cc48988c711fe14042d28cd7061626940ab823d00663e2c19c84630e3b156c5c746e38a021694655884b07e6216c8158531151a183c66b871d0dc6009c38f838926211c7e38e86e3195640ac3ac884b07e6216c54689550f611c7665585c520561d5c3ac884b07e6216c30f85010b4a335c1858bb5177e3ed47b545019956183c2e2871f14c204543e18b9b1df2249c482884b20aa2f5428083f310b640ac4aa8cd7061600cc38e833d0b52032411689a50ca20f2a38fc501195604543e1902b0eb2212c54683f310b62554371871f173e00cc3d8c71d02ba443415481bd135224aa38ec027195640ac3ac884b07e6216c2988a8d0c1e255418588c711c617d44858913125a26940f382a9015e1c7238fc6e3004e32ac815875910960fcc42d8531151a183c4aa8cd70616415477c88e3120a249c48982a9045a0ce41c481e7000a1c760de92fe845b32ac425905507e6216c8158955061616a406489a50276060c11646e39956212c1f9811510b6187c81585310eae2a34307895519ae0c2c1968dbb067a0de41c4838b004a058c14088c711c6237c48588ff125a118c2d480c9134a08b42168651154e2ee490f83bb01ba372456c8bca8ca310d421b8fdb1cfd08b692d8d09045a3f6a280ccab10960fcc2e281150f86216c8158531151a183c4aa8cd7061617bc5148625235e2e7c5248a87118e238c46f88ff125a00cc0df8dbb067a0e2c23141bf9956212c1f9885b0c4a40ac298860f12aa0c2c38e81be83a33de492d4115822a401c0e842a990960fcc18583cb221a0b047bc41d18b8a04545bc41bf8bea26920bdc8a318b225fa08ac5c5022a228c4aa8cab10960fcc42983c3037e074c5a7837d160205ec2278ec31d0e1ee43d8875710be187c606417b86f2228c19681b50916121c154842902f60744743868683a342a41798b4f06f62c720dfc115114617141e08bc703a206fa1e0c8a310521ecc6d941bf99ae31a401585c5022a2ed45d4858f10960c2c4d281bf169e0f045e68a61153e183c4d1895519560fcc68f850110be0a6c3af91251d5e0f2c8a385f88a0304542e2802b176a2ea42c7884b061626943488bbf19ae0fcc19c80c3114646bc5c58501011e113c3dd8c59102e250c96d45018b8a187c4518e87181a31c208ac8a3078200ac30789a312aa335c655884b07e60c2c38f8c7518d21b8c7438d29010225fc40a897d15362ecc5a68bc5174e347c2c789a5037e1a445de81150f72223c21687b124b634243ab828f1d5a3aba08acbb30b1e2a6c0ec884b002606b408a885f0eae0a6c36891251c361d4c13983c9079a46ac75786510a0217da4bfc8a31b663dc482c497d99ae0c2c63a884b19562a3430783f310b640ac2988f9700b226bc015897d0c56175c5d0497d909632ac54683f310b640ac298860f19ae0c2c63a8f9711c624b446388ff0c3e0ce406185c512aa28a423181110bbe44148bf46e3811e335c1f9830b109632ac38f833911461eec62c8815102e216c2d786e2928706d48a885bf1f2a25fa371c3c100562554655884b07e60c2c815885b0eae187c3718e1b0b762b34468cb990eb22e5238fc8a3065a0de41c4828110b61c7c743844f05e6122c0da90a925c91c7e30f88a31a52303497243c1995640ac3ab83c1155232ac42583f320561d5c44f89550616269434787a30e9e09cc38f935307911c7e18583f31096255444f8cab20561d5c3d1885b00561b8c42984270c3e199c33492b11c3603ac2dd4679953e29845fb43c18782227c2e289550f461ec438f8d270cf20bdc6f08889876231c23d8c42d089e496c74382731f8a222233cc7a3113e19cc6938e850ae10f0644f832d11a20f02338c69f0f461d3a1e0c89f0782114422780131d0e374c2bf84770d150f06339889f10de335c42583f30616199c74387b108220bdc338867909160de419c80c312861b442e1868f078226924a1c02b12aa212c1f9830b1c361b8a468c69f0f461d3c50588438e5e3f7241dc72f05fe0e64138471d8be63bc40de910c8dc71d443a68273102a365c1e445c582e617122fac29b22ce055a2e2c09d002232ac5e18e9f20561d645e885ab8e6632f22c6c587002232ac1f98173177228a45cf4587802200ac74f86e3002200ac74f85870e5620947c78cd707e60c2c2cc8e148b0f02740088f8f078601842cc8c2f0b75056613981cf12860f2204eccd7195602740ac884306f240ac8ff8c6882b300443988158857f30a41088c3682b305cc74f409d8022208c74f87312075004666b8cab07e60c2c00882bf0672030c04e88171f0d02760ac84d5116a161c4be830b013a0cb47518cb71a89161e0ac88b5013a161c42083b300e9161e0088cd707e60c2c15f833901863b4c0ac84d5013a) (ReplayFast.packedGroup 6 0x22dc0da842d1aa9000e007895519ae32ac42583f306160cb442d8091000605747cb81db07960a0421682ff08c60562039c0ab195640ac14d884b07e6216c298860f004e238c49688c7121625541858f7f015e04ec03c818303a1000e0558027195640ac42583f310b614c414d860f118e242c6ac8091001e2554185832d116e06d40ed85f5000626941408cc7085a496c68481bd015e17cc4d6813b00e63bea048ccab2056212c1f9885b0a6202ac01382a90c1e0c2c54d8033036e02442d290550bea47444d2409185522ecc54d8cab2056212c1f9885b0a6202ac14d8757004e183c4aa8cd706162e644d6815d221a2e9c0de800b177a01de7da8ed280170a6c013895510961ac47bf89a5125a164c2c8800a801f0aa42e2800f179a2a6c57f8033036e1794655902b10960fcc42d853101560a6c013860f19ae0c2c1c580cb1359003e05582a90b8a183c42583f3061601dc148800f160232ac0ec81e1177e335c6a983870bda032c0488e1110be188c5da876b1d4902460f08bbf03be2a7c01381d91956024411689ad02be217a116cd1f1e1e2f1a007c5c505222c0403b800f163a08b45a7837d079908b645b839904590f3614885c51602335c1f9830b067203342f680cb153e01dc00780ab004e183c4aa8cab10962d3c6ee843324b606f414783cd10be10d446f89ad1222230c2f981e70d26269221accab07e6212c185860f0b8a02ac00780770522335c58080cb0bda0ce40668b9b12aa2d3c6ee843324b606f414783cd10be187c06186231ed22ed21e6cb1d05fe2a7c45b81d90eae3f74024826b214205fc1e687631c1e2efa1e6c027118e237c2fa890b118626942ca813a852301dc0078cd71956212c1f9885b03b60a4415acf9700050a4645b832d06f24b9411682808007212c185860f0156009c65583f310b640ac29885f5134a0a6c471892d12aa335c19c85a9135a06dc2f980031efd076e0558cab20560a6c42583f310b614c401382a90c1e335c14840778156009c154860f19ae32ac42583f303b640ac42d8531053601dc148d35107123e5c0af40778b8a01dc5378ae9036e3d8c57c41b7815632ac815829b10960fcc42d8531004e183c0df81b680ef02ac655902b0536212c1f9885b0a62009c3078cd706160e2c2f280cb086a26b446f8077037d076e37b800f0156009c2e2860f12aa270442583f306162a7c58083cd176a076c58e872f0e522efc5c58bc703c6077468f8691134a35747788eaf1f91076e2e280ab079a2ed437b860f19ae32ac42583f3061607841c38bbf019617b4390829117162f1c7cf86230086217c295852503b6136c32b879911de25e427e41db8b8a02ac1e68cd706160fcc0f08bbf1956212c5da860f070e032c2f682910c46217c3ab81d90d3e1b4470d81df004e2a7c0ed8721178e347c461892b12aa3dfc09a88bf1716010c37b88b71d923b9c33c925b056a0adc3cd82730026094c3a881ad12361f946448aef10f50f367be8f630fce2efa148ca9f004e07840488bbf0e42347c5e3400f916e15fc14883cd0b8a023405580270552183c655884b07e640ac42d87570a620a6c0078bb50c4a057c64f81e110020bfc58e43cd8dee152c0558027055217143078cab10960fcc815885b0a620a6c00783cd0b4a10d45378af90c4a057c46f81e1037d10d60558cab20560a6c42583f310b614c437b80270b8a183c66b830b0716032c41989ad13fe3e3461a843700963ae421a85f525b229cc3948e88879b02ac655902b0536212c1f9885b0a62009c3078cd710a60c2c306838b0bca032c4198a8717263ae47c6400f8eae282400742918afe22dc655902b0eae1e943fd426f81d6454208cc1b5023215ea116c2ff1af6122c0d68013009209ba08cc57f17c2200c71b91f28157335c18583f3067a0094154860f1956212c815885b0a62058c08c86af02be335c18583f3067a32ac425885b0b5e02aa0acc32d07120a041bf86e28157335c18583f3067a212c4aa8cab20560a441e680a7025a3e440c1842d0156046442d81630eae14040618dbb06f20cb4116838906fe0e2c4d2828101a21a3c47c8905027617bc0ac86e3967e3274972415982b22bd45b6865185fe118e45b8b5c82b31cbc1e181590d9a1b2c0f684c501ba0304949803d15e2327c45b86f2845b335c18583f3067a212c4aa8cab20560a441e680a71f22216c0b18dbb022a17145ea8b9b086608b406888fb129e012c1c7422d8a0232ac81587570232171434f830b12aa3e4408a8bd516f210cc5a7843519ae0fcc19e884b05220f34053812d030602ac0618dbb06f2183c088838700922c7441d872f236205640f686cb04de2f1c26289a50d321a5c06e86790182152c01e80128157046466b830b07e60cf4655884b10b6058c30f902b018636ec15485c50c1e25542d480ab045a0a447c883cd030617cc09d890911fa03441c58f6b176908b635781630a6200940af411999ae0c2c1f9833d1956212c42d8163004a36ec11685a90156118c08c80d088c732ac42583f310b640ac29881150c1e255418588f911fe241446384ed05223e445e183cd086e17cc09d422d99ae0c2c1f9833d1956212c42d8163205614c40128dbb0b8a183c4d2822d0716031454f8bbf19b24c9a116c84b06162694655902b19ae0fcc19e885b02c614c428080251b76)))) (q (q (ReplayFast.packedGroup 6 0x75c49089ff123a32ac352820115be222c5678e1d14521d5c2b28ac684030e2417241df83c208120a2c7a11566074457181b70d4a01c4037806d00a20134027822d258e07840ef814507da08040eb820718f20816412882d15be2adc38a87c6840324743078abb182e101455f41df809e0144036806f00e201340db822d258e074457188190a4e31e462784a5040e0ca40eb8abb001624720a2c04f00a201b40378071009a06dc11692c70f422acc0e88ae30d4a051410381d7123a268c3078abb07d2313c09684ff0e9e38c40ef814710522b3c8858ae71596163c32985fe83bf38c40a3841683af078404b8095049e1c5c5614145809e0144036806f00e201340db822d258e1e840e381d115c62acc352823d18f228040eb8817104a20a4416874f189e2b7c5738e8d0eae1dbc71890fd094a1c544238d9f028a056430f89b71575071e55986a5047a01c4037806d00a2013402781d91416077c9638201040a4ad40e581c7055e09045298ada8483074457181b70d4a025c04c87590e22076c56f88250dde15b43c687b70fa6004c4f085c5157e12bc55d41df83be2afa116c76b1d99077e11e8a0b156606dc0ef822d1b962b6a116cab3047a282c0ef81d903a22b8c0db86a5012e02640ed8adf104a3b9455a8ee303961d5c377856d0f1a1ecc3db807700261f544f08cab0b8a387455d83ed095d077e0ec86c91d9a2b6c0ed8adf104a1a9411e822d0056032c604875303be166491c41df9dae077a116c6a50e9e1d4c3da8e1a83bf01d455d41db87121c6c53d8c7d1e7907466ef8abe836f06fc0db837903a2091c42041b783a2383456f81b7127a2afa0dbc23d1c1a2b7c3938adb009e0144036806f00e201340db92c70dee1a945ff891f13c6076c57181df012e026481087d90f1a1d5c3a78305054637420fbc78d2041077e453864683b7025c04c824083a320940dfce0d15bd06de56187231ada2b7a0d2cfb705cd060e96586650c2d057e34f8f9282b3002c1c481168277021c2de411986323f9208ac41f00b5040e0d6867f193e47aa066c6ab0a360eec9428fc681972e3c03b90e6815f0724366407780ee48ea055c6cb0d9a131c0f681f7106e01aa03bd037171e01dc515884080ef01dc0578b5901562f445c78e9f102a205c4138825145a2d4c5d6914917962114381873117861a440658b3b06121afc3c6874d0e9e17747f38b050b76443c151829f0199032e4128bcb17861a440578bd1171e1c0c5d680772292209c5a9881716b202ac74f841d17ae1d6408a8103062216ec5b48c1b221d02be2d58e9e815701dc5ac80af1d3e2e3c03b80ab0d5e0bbc5d6914901962cec1d68bcb0d2213743ab811916a6209c66e8319114e2f5c09d8c6519d617741038b051ad2038c893911722a104ee4df8a070d6a21640ec83ed23ad046605586910d5e1d5c74f811506222da413b8c1b10c21e2c2a285c301c6288208ac90d118226fc25886b50bba076458280e32106207c2df40cb81562f2c34887571d3e032c81b8841104e2d4c18488c1096233ec2ee910f1eb62c1415580cda6422df2065ce9f076e2882057ce9f104a1cac6548b7c81572f0c75a81c880ef01dc5e180211d3e18b4752809183da07dc45440779cee166431686af1fce4c1c8f68fa500262eb473787571faa26ea039c51b0651003e67e87812619002e2e2811500062f540058cd707e60c2c7c5833901562c8477f9351004e0aa43078cab109640ac34d885a801704540018b7d022a0aa40018bd105fe002c2e28bd50156183c4aa884b06160cb445b800f06f20e2c90f8b050ca235ec216811924b634247b181bd051e2ee409b8076801f0454154800317a217145ea80ab03b2335c1f9830b0672030c5c780731786024458280cd173e003c2ed9104801f1cbc321800e81230454154800317a201cc5e1872f07e602ac0ec8cd706160ce406188b705fe02ba039c11500060fcc42580ab03b217141548bd119ae0c2c19c8073014e030c45b82ff0016183c0f181dd00ee024458280af836a0ec464e811904d2069467040918b8a0454001871c80e70fcc18581150552000c5e885c512aa212c1e5842d00e501de11e8aa7004e270437b8f630e5e1ca45dc8bc300ee2e3a039cc9d00e501de5e588bb1a3e357460340738e3a2c12007c69f18ad002e08a82a900062f442e28bd512aa335c655884b07e60c2c196885b02ba3e5c1e5838b16fa487c21686511609000e655884b000608f40059055001d000e0488cab10960fcc001885b19ae0cb474781db0569002e655884b07e6000c42d902b0eae02ac4aa8cd7061608f4007815d0c4a44345b881bd16da29fc5b7800b00ee2dca007ccab000640ac42583f310b614c4055829b004e183c4aa830b118e17d448589a5001e10dc53f81b700e6001478c400f9956212c1f9885b0156255492d8d09037a003a048c5c500062de2007c5f300e5000e1548003001e02ac013860f12aa32ac42583f32056216c14d8531012202bc92d81bd1f7632ac815884b07e6216c29880ab0536009c30788df0b8a2a7c18585f5037e01cc4d240af8156009c655902b10960fcc42d85310536183c00780030122231c4a888ff0b8a044466b830b0866012c2fa838f067226942d49258812317141548bcd12aa335c42583f310a60c2c19683c302aa05747cb83cb06f2) (q (ReplayFast.packedGroup 6 0x27616b8827104601dc7dc88530f8629143c78847104a206440b832d013a2d1c20e8ed31cee19b480c84c7060221d4439864f0c2e27bc05a8fed02d63cb413d8dfd252e37ba180c82710a63ee441180770f86291416b809d168e39dc2638ed3104a107440c8817102a28642c3858300423a947848fc0813b0b5c413882300ee2d147dc88530f8629145a08847102a17bc329858f2146177450c8aed134602740fa858300d21ddc942827f09fe35842fb861f20310b5e4138b41104e2d142ea8b42857f15bc337417591621cb41dc812302e605d47f8866f057d05d640a867f02ea0c04880806a857f22c439683b90246211400a88151fe21a2c00987df05ae1b2c36682bf0c9a426469d42bf83b205cc30f8b6b06f21e3440c910f055a43546f78dc30b060f2c58f8b511792465c38582be87970de476f8b268247026c13188b1002a05cc3c68815011a06ac1e683cb1072048c34586870fbe10748858419002e1b2c50590e8883b18b4030441982e601dc5b98b6f16d61e345ba8e05186a287476d44178d222c9c6338b0c824720bc04d8263035601dc40c864f0cca067c0ce81992216048c8568f2d10f6286c6be8b6f16d6105c0168d14882f2dd47028b72879706ac4588129079621121e6c1ab11620ebc734812907971f940ce868a86e7143c7758b1686873f5429c8f0c85df0dcc62d836e856b20ac3d187be85534bdc5b242a38eaa159c29d429f909e046a148c8a10ae109c6165914c849f100482741d1849e175c0e8424f96261c6c5d34247803a441a120c3c9079e056c7c441d583aa2c4c53d8ba683ab175c41981d196221c6c5cc41c7809a00d43108589108e1d6452d41bb836a107c40c83a7038e36cc0928ff1068606ea0e3c8191ee241320ddc81911463dc42468db1090d04f67d7813d02f900d65418035153e176c545403595062a2c01a8a97104a177453787cd14fd00d601a8a8a823f07e41d282ff0e5e28441388269037646a454a86070092047c68541bb874a1cbc0fc82ff04e2284420a8c570d42465406a804881331b142df4097898a037201bcf39214500d601a8097153d00d601a80368073229c2324035806a382c53f403794de177454140358da600dc01c86f701322a4c3488ceb1396270454185d5150e00d48c58a8e806b025c54f8039006e1bdc04c8a9319d627444c480350b1e174c329817300ed026604b8a9f15061cb454d87310dee00dc01a803902e63a7c3c786e113a226242ea8a870cda2a3c2c786530ba5025e2ed8a82812b12447484071850e09fc0a4813f0a2201aa037c07100de1db445688670f421db4352874d115a310c64b40718eda22b46358015177e21946398a27192e1cbc29c88d680df00543b688ad1716219c00a88ad1d522e6c25d8bc70d221db46358b370f86101c5b28785061601bc2c48851012a01c417f890d163a26fc6b840958b02325a038c04d002a101c5b287c3192e1e140378851115a3aa45cd85890eda31ac59b830b0a3e0fb45e386fd09761a445308a9f00e248145ea878d1d4e243440989cb137e256c64086db0dba1adc26c81bb03c63abc8928ec9079501c620c8c97080e22b43b687a308220752037cbb3002a2ed2036c42700a322146db404f8d9e127462a404d9586071c5558e0d15be3fcc0e88e0d15be025402688b115b50136036806f009e01c4026805104820264744409583a2383456f8095155e0edc4228ca70dee025c56d41d19c1a2b7c04a8aaf076e0744571806d00de013c038804d00a209047448d41048e21146538731049d091e706824715bd026604b87031585025e565806d00de013c038804d00a20904744809701322352127d2c7091e2b6a120c095155e383456f89fb012a2abc7068adf07662afa115c63f0a65080640d8aac83ef050c03541f5902e45440f5c0e11545077e1d8849483b7040c24441b7837e06da0ebc72f19e906fe84181eb01d506de071908303ea45420a2c321227502560df8acb036e2b6c036806f009e01c40268051028a3a243828ac300da01bc0278071009a014474484dd012e025404c817315ce1e3c8108c6f13c62b3c4bd80611cee12c427e41c78bba2b2a0dbcabf24322b0c56588b30bba0a845554145847a06dc0a28abf038e2b7c561809b0bc2179c5638aab074e073e0da8da4838f209456b414583a22b8c04b807100de01b4028804d0132013c0a28adb038e4b1c3ac87110fb207445718ab3028a2b6c027805100da01bc038804d038e4b1c0f081db15be209438881b70d4a025c04a89e313c2247c3079013049e2afc55d837906f6081c55b856d1af6470a0e3c1cf028a2b6c0e38ab3036e1a9404b8099104a1b3456f875707121c6c6418a7a839f051456d8ab3036e1a940eb8adf07121c6c53d81cf13fe081c46681f70ddd075e0db8ca9157d073e04b8095071240c20a2c1c7028a3c3c569414583be0514559823d0d5e073c4128adf0e2a0e241008c7d17fd073e0db86a5047a31e411581cf04662afc0e88ae3036e31e410381d7123a183c55d8321124227fc352844122f2080456f888b073a22cc66282059c7602ea0efc145038e2acc0db86a500e201bc0368051009a013c1f68f0f258e077c102822b08f9081615183ed036e1a9411e81df18f208ac7a381cf04660814573906d157d08160db81d115c60fb40ef8c79040e) (ReplayFast.packedGroup 6 0x442c3e18077139a00d458940af814222c404e8827104a205c2dd84b1015e2e945d18b6f165a0a844e68af7162608440f086ff02263e12057c825104e027405088170b7a030c45880af0f120a845ba8b73099e105c5b540af904a209c411809d0042028400a910b102e16f406180f30b1e3e740578b75164e2dcc3b38af106121a4407c8459102502be40b85bd1f3a208c03b8021014216ec06180f3116202bc4e684230b1e2094122829f15f90916413825b013a0c244118021002a442c2e580f915d22bec0f086910489172e04e83091046008400a910b08b2267440985d30d2213745c24459813a0c244118077103232644a5833906c63a4c1f6842d07ca160a079c0a11162008404e8827104a205c5d78bb116e22cbc15089cd04b6393458a82110cf102be32786530d0e1a0c5b881b50366160483040a1904601dc41280af014203cc8fe435d902e443c6ea806a81e7205c79488a70c82219458188688143205c0798f29114e190463980a110c903ce412881501e61cc4129c1c9015503ce0578b6f104a1b5c05788230042442c04e807716ea03cc00f878f1db6286c6be908f0efe1b82079c8250dae208c010910b00ee4604282835c815f20945f180f306f220e41d483b3076a094c3bc882300ee02bc3c78ba7188a178a057c825104601dc0109181013a084436b910b10323b2c15f850517022bdc59680430612360c21680af03b2282c128845913aa2472057c825102a02ba129c0f307662f8c4118077104a094c58c8b171636123c58f425381e62f8c1d48823104a433c1bc809d20ba0ed42d980f904a60a7e2ee8b8684a702741848021104601dc40b821106ca25144a38c1514362ebc8518bbc81e70a7c11e88b5108a209439c829f047a208c0108be3221622d441388250392026c1318779108a1bdc010809d104601dc40a821106ba14145268ba1174e2e0457b86590f1e0e0402186f30b961b74703880f1b0610b421c84330cfe160c07986d919a625240ec89210da2094c26382e1229612122e5c09d104601dc40a89d3186a24944a58a1d04a2094c849887503b20b842c1842d0b951bce04e8211104601dc40a86e11016274c2168433124a160c128825303b20b842e5c6d1090a131c8a545058ca6454a1aec09d104601dc15f878f1b350afe10888731436251c6be86dd1c0e1b8440782bf149a2e0457b83811b06292c36c843901e619fa15fc21109ba2bcc2e58894853f209c14f8b1301362c3c2ee826315d10a7e45a88450dee208c0108be3221601dc41287310a0a0b5c14f8bc517762ec43ac835d0f1a07a44398da1057e287430f88cd0d0615cc7c0435d904a208c82e858f00ee008416b910b102a392c67d861f221e20fc27f8a1685af41743298bb717650a7e4118077104a22d45f188450e62317c82e82d70f1e0a7a16bc82300ee209445a8be3108a1cc462f905d09ba008437b850522160274413881910e6286c50c893b133235f416b8cab1a261b840db801f036a098c40692a904ca174c546848d01f60d741f6803911d114168858bc90a0a1a048cb89e50fd519e660a8c2286cf03e41c08366882f137420b404d809a19e22fac04d0be91b9602691c08dc701343ad4035806a380a29ec035009a14f225ac04d006a12d2364c0351b711afe01a804d1a2d1ac6026803514d51a6e0268a428cff00d402689c6841700d4026820a8cdb013401a893e8ca30134857464d809a240a307c035183d183602688dc8c0f01343b44317806a0c5a2f9c04d1d6517b602680351aa1179602680352355171601a804d1d5d16be01a8cd88b57013401a8958825f013401a812e8aa700d402685528b5300d40268e948b3f00d4778454f806a153a2c3c035139d15c60268ac88a6300d402689688a4f01343e44525806a3d22287c04d006a3bba280c035009a3b2226dc04d006a3ae2257c04d1359129601a88be892b00d40268edc892300d4461447d806a22f2232c035009a2fd2231c035009a1ea221ac04d006a239a213c035009a232220ec035009a238203fc035009a01fa20cc04d118d0f3602688e280b3013402c43cb809a237a180c04d181d060e0268d58824701347734039806a22ea010c82500c239dc20e8817102a048c01080391fce248a01cc0210246209420e8817260e018473b8039104620642a2878b0562060c3e0874105ba4b9c8f641838246209401c802100c239dc40a8e4a8043048c412841d102e4c1c0308e771da6208c03b882710322054010866d098e02ac7528c910136282c784874f0f823f0c2c18dc300ea35141318b26824720940308e77083a205409180210cda40642638017015632440c14123904a018409187890e662e241d688d2824720940308e7706024ccc091919e860320940308e77083a205c40a88d31fce28943728c9f1ce10b5e6be85dd1c0a2bea14fc5dd0bc502764138825013a2d4401c8827168a208c03b8b470ca60b5c2c18fb9013a2d4400a8b4d0f1e209414f8a1b1afa229c5a08e050baa2d2476c8b4285af209c04e827716a1060e505818284f7205436584c7098a060e4128817102a35843a7841d193e060c6fe859e813b209c04e8b4d11622d145a091a305422cfa091c827104a048c64f416b8e5a33f4523409d85ae214c4138b451f72208c03b8819102a1f0c5228b41013a2c8c910805f2345))) (q (ReplayFast.packedGroup 6 0x214c2d281730a7e01dc00b8b1316de22d47518b4504a609421b8c4d52411044e2d28112860b160c03a807685b705cc34186210b4a01dc2d382db141a36dc3ac8f5285b718842c48993127609dc7a982db0ca62bdc5898b4503c2361a16dc1c723ed0146190817300ee169416686830c421624429853f00a2281c644896f16de194c674896d0bee17e4216878d0d4a13fc096874d07ca4b3c94b42d98c4216240288a0d132609dc5b78b730ca6071c5864239846e08e416c82db1d05081600b839d088208141b8836f080a02ec02e8057046909de01480250b6906c609691788227018434e811282971a441fc8b3f161a0c241bd81e1134a1b22089c2cd029629b200ac77f001b00344538017119e00540068e2f022500566a4800d82e601dc4538015002e24e44f3801f187621041bc83b5001a10840d886830e16290459f8b0d164e2dbc18481e10b1e194c323827707da160c7968dbb126e3224601890d10f6373c3cb879501fa03ec35b41b1914e005c42083b512720054318863d1ac60c146e68c0103621a1c346866106050036453801718760032210c8a7002e05cc00a88cb127201dc31d8b3104ee10823c4c14907c908363cb820d1b051ade2928464897f12fc35b47858af201644c7477f9d96005c3e68b7a8d7b005c3918ca885a70b4c74d431d863a4112335c6bd002e1a74391866a8ef337a442d476d88a23d7a079c3a71bc901ce2cc8637226e051c518807301e51da62bb860c8eb7030c8a24181871206023a0c81b0b791c5607585bc847708ec99d87a70e9d060638a81e103011cce2688d268e5b005c3e6472783c20c241bd8337140a335c3b286c88e3f47ac2bf85811d3a004a38ec06905fa09fc7869212840b005c1ce8cc5088208148bc4711802e24f2385c077221609dc745405f95aa017a384c79508c9080e84b8d3704051bfe21c8cba8de7386430646838d0622d45b846d99d0603aa36bc3010a9d00b634f802d1a011a0e5b880171d462be45c185dd174115ae8468328863f0c6c7284081810235cc2238ec30ace15ac18f421988c6245c10c467f992e21b2191c8b119b90bbe19182ee8cf3005c18d828713ad19461d7858a88e711cc283464181d617022f1c3191841176618c8ad08b970eac8c7445788ae34b467244f98d4a13e22c5c0e30b163f2c0754505986231b407544f98f6a1d52266c6a5250d11fe0758f54837f207c0df44739302119222cc82d01d608bc100442381c60eac0fc834e882f205c1d680ea87b3005c5f843b997021c2c5d243ad8446348a153c0651e460a9c62b43a9a14e478a1c2c05b074a131c42e438390360e1407543678e122c3a1abc0e102f90d2e3568752857f1e3c4ff89f7119a32247db87d085431a8435180d4853f20b4723427d9f9e201213dc165095d098e2cc8ebe848b0aa4486416b9d1a2c749478b4e81e716644db40a1901e27dc60183830416161c7118462813b09f40354021965a163c59740178142377c010823d0136091400b809d01e6044e51d8af681e717648be409d804208f40794021822602840108017013a208c03b816b1c7e2e745958b111386160c2c692e282d7028445a8823104a05ac58983b31c8a273482e416b8142208c03b88250baa2c3c2ec8af31c161e243988c5e8227044c0b5809b048a28ec0b5809b048a30f408942538a0a30f2128cba5174e1e3c15f42458142209c1314175934e283450d85f90bee398c328416b902a206491081131046028403b8825139a41742ea8c5e8227208c00b80a1104a206440a80f32442273423340f3802e0284413809b04c63522057c435030502863fa80178042209c4128817102a028445880af0e5a03cc00b81130f12003c0fa86cb0d9a37f426282a701ae1ff40ba85bc8227005c07980a1015e1cb44588825102a094c1dc40178142273407980a1015e1cb4412802d002e282c13d40f3815e028440b8815144a05aa057c825014202bc07988b114061de2079c0a1015e044c4588a031046008400a910b013a209c412881901e6357c1d486f7048a0844150928b0696076483a825117022e1457989f30d220e0414f824d05c21214246842d032229e47b383e90b050a7e5c08021013a209c40c891d12361334601858318160d9a128c0a1015e044c40c80f307520a841a5907503b2027412282111abe1bdc4588a03102e289400a8815053e2e8c57b869100860e04128891b18ca1b747188cde8543205c51280a1116200844118ec5082608ac239835d035a11fc1ec866e853f027410883a9104600848858077104e20944f984dd0bba2be457d86530d2233ac91289cb13a2274c18889c1131224942c185d31a1a0d5c0ec8f8509f20942122c0a1015e044c4588a032301044e39983ad171103ce05088b1015e280c88840af814222c44138825015e1e241508b7316de2dac5ba8b2709ba02745868691102e305455c40af904a1de4057910f0516028400a88230042442c04e8827022609144e680f30b1e108c184825b053e2bcc57d8ae909ba1a44912429f861203e414f86911026252c1b285dd04222c3a14fc5dd1709091605080af221e0a2c0899023104e1d9c057910f0c3e028400a88230042442c04e8077103203cc5938af10ca6163c1849027130a10b479689a71b3226d2089cba3165a2bdc5b7809d06fa1a4400a88230042) (q (ReplayFast.packedGroup 6 0x16342b188b5152101ce0068331088e00b42918445078e03ac02080170652024c76b83e90d1e1a9413f874b0e9201cc060872d021901ce88583bb085a3ebc06b806b00e615848878017116a4802039c073219e16cc624905c80e715f43a34041802e0c6c72c804108024a2c77480b91899010601683bb00821dfc4248017085a0034039881b01d619e477483ed1f9e102c6d6878d22de080c0c8845b00ee21d450c8cab03360d0c7ea85350d09066e86e877e80e7005c18d8e59001a3e8456088eb189a03040cd80730406081413f83d11e3508163ed8751223e3f3a101d1f504a901ce3a587db1f9e14e429b85c0805b003400b802b0b3232c47d0807308d200b416a87db1f9e144c7f540738b320f1c93385190c6a44a430e914b04fe16341f4881d26f100b600b85991f4201cc3bf802b001a18b430d851b01263b5c07686a5006a0944867400d801a00b43168c2683d3224c207418fa52e0b62016c173005903b60758ea0817b3efc101402f8d5a0c9a016c01509aa02f40168b73001a48fc00b8723186611643f1402d801a135442980ed226600b4899801717e20e5c68180b3001a0c8400b802f0cf2275c0f4859c81db13545b980bd89aa01dc1dd80bd11622ddc285800d247e1d6435784d500ee0c845b78653099a206c075822f01da2c9c28287f30dea2b42076c22f0d5e00341968565255e0c9a05ec6af001a13544298077002e210466e883d06f20e8459386f7161a00d40f08a2316ee1d6430483ed099a03ac2b28dd91dd24b3c72040bb89e2174a006c017059a168c0b9800d0efe007c39c832116da0e740a28cc5017a4a4c35580bb040a257445981c908cd02ee00b82cd0b4600343bf801f16da0e7466280bd25260c843558821094e12ac6c9844101761ce46c0916b01363b043a692cf01da1e0a05ec017001a1dfc00f8b6d073a33140a28441059a168c39c83211cae015c1f582351842360405e827121ee063c45a848a8b47168c7d14739801a3c1c899877f003e05cc91f84668e6b160c5b2473180ee2f522b4cfc30ea61d3c88e856918c102a6356907280c302a4030445f8d42117a385c30f09211ade0f082ba84833c5c120434d8872410a0ffc40106360d441a683a503fd1a2e0c684888d070e4418c836e8cff0a1c8e646779bb201740cc816d003119b62ba87910f9d191e7a78f108c8320ac44641f39f9e131c36881f30692190231ec6e10d32086231dc3950b1518de18e826e87771a0c1dd8bb4884f109c3ce42b5913e0ad2318c2f50eae18163fe86770ffd169e1cd832114ad163616e819f0ade004a2b8c8b71c6619fa0ebc2ff03ad07de1848d6a80e30a1413f80710026143428b81f6878f110c1e3444f916e15fc2c080131d8a436c22782f71b2914fe3b183008a1f1c7c0d98e3085b720a445182db22c23dc43de80128177328479380bb17f9104e07181b7103e454420985ca89ef06d41158da51d8a4cac04d44cf8d22262c35844bb8d6a11de199885888c30bfc2bd445181f615c2210c4f708c50c4e834831306c10f66834821a87772e842ed8b82876f1a642484327864e44fa0f4c7530e9e07a42b490a0876b07b439290c886e30674544413b81d604ea039c40f0c6e01cc1948eec80e718dc039886307750cc68e980170f9a2cfa150c2a123290bb6227845105da004c0d984770afe38c43d742ed889e1144009857f113e3a1c34542db903236ca12dc2fd23a9094e03f893483570ec471c40b1872216042bf8d7b1ae902ae17f9320806b0cb4429817300ee06ac01a80ab23fa44cc12d40ab806a22c456e403582e601dc5ba81ab108e2cfc0558b0d06f602c43e183d916e61a4439383f9006902c659f80ab161a0dec5ba8211061205cc03b81ab108e0cb400b885323fa3cc403a8d830b0610b4129802f0d3e0b6407589d701263ea42628643221e1b4413f80b10e9e07a40a942d9850e37646b38f0c815706ac0b9807710a6098c05591fc84c7005c77040ab8e6200bc34f80aa84b701d42c1802d04a7005c1318e768357007c5b6414b9a6219b2089c9d91e89041635486a701aa39d200fc01f002e24f4904406d9a3a33a2030c0a506c5014614290d8806306ac0828128803f00c400f84d519a1007e018811310a605cc03b8eb11162007c91f8c5f0baa2dfa00fc0311d6222c400f84d51a66044c0b980770e7201444fe4031802e00c445a8ea3006222d400b8a1500c2044c2d2817300ee118403a8583059a0b6a030c031139a0184176825b160d01860308683022616940b988530a7e052c506806d0b1216944c28605061211820a5c1130062273403086830b12214c2d281730a7e01dc8778a29053a052c51184610b4a41547a986050612261448688f71026286c4df8c35129606248fb84cf201631fc2878d8482971694089806d9446402c34889ec80c3169451180608063005c03688b1006201b445887c30e6a044c42985a502e614fc03b8a23194e01842678b7516e61a0c34885890c42052c42d8b6b141a12ec198406d8226214c2d2817300ee2ddc6688253059a1a0c03682d9140e0edc64489fb05ae44d2129c1130e6a334442985a502e614fc03b8583060a16341db8a1913f6399c03082d684a3005c45880308227005c5f88113002e20f445a920882270dc408980170dee1c8c39882510baa28ec3e68b6a84a3) (ReplayFast.packedGroup 6 0xb640e81048023005400f8b6d001a160c0b98077002e004451188b104c620f44208379005a0c8c1d78f2d006a251c50d8ddb0c9e054480a4035801a160c19883111eba3a4c78e8b6e805b004400a8a23006a2c9a008cb6f002a214c0b98077002e01040088a371f5a47f2008c04102e601dc00a800d0b06017c01680bd13f63efc1988f2d1b860de40088fbf11a5017e020817300ee00540068583002e44cc96b83311e5a370c3b3805f00230eec6748a1b1432251c0088c2b15d5017e31680911e7501065b5804102e601dc5b7800d0b063cfc3288880808305cc03b8015001a160c5b78b6b1fae3cfc02f8880805b00544298173006a433a010c3b91625003600a801f001a2db400a801f0e5a3522006c021001a03ac02e85991bb205b400c818d00e619dc00b81210d0a1a1c45a802d1f9e150429a8fd4805b01746ec816d031d00360168021001a005c7d080c101120ca40498ed7016a0524352874923ea0f8c0208121221e100c43e80b88083005c7d080c10112010476b40898182008400b8e590d560f840448753093e03347ab8f9a819b030400b8e5907c21aac0448753093e0c6c06685be8113030400b8e5907ae0f84016878d00421d5c0448f570a8e300403582ab01da05a476988b50d16054a0b4c77f0c3e05cc7698077202a3682076c0210182005c72c83e101123d5c18d802d0f1a030c82f85b90e5a39dc0b840898b76005c72c831b098a02246008e310b7a030c82f87cd0efe00b43c6817300ee2dbc0b78cb1260e004c3db8fd6811303041f080210111030600b802d004203b4060874307ce0ac47ad85bb098226ca060c017004200b40768e5902d205e42df84c1018201aa0bcc017004200b407681691cb20c6c066c0c320be005c72c802d0f1a03343e6817196de05be1dd8017024205cc88580770ca632d400b87cd002a0c6c183800d06622c9c01a8fbf0cd62c345b9837b191505a600b8021005a03b472c831b001a019c4f5817702f203840b883e7050a050c009816906061a3445a911082d3005c0c98ca904a1050e2b785630d0903b61948d8f1dad030640e8329093e4a12044c0651eae0222016c02d01820ca440e80211d0609fc07580ed021b1d345f685111b7e01aa076c0c10652043424e80211d0603ac07685ba821b00b4142814300261d1408680c107c20f54194831b103a09fc0068ebd211a13040358d2b1c96443c12881a306ad050e0a1802d00423a0c13f826e8287005c090802d0e8a043406083290636207400b80211d0603ac006877f02862a84735856b1122139403b81c91fad050e40e8e7101c20942086c02d01820ca418d80211d0609fc0758523002e443c65488b50f9a16ec2de905f15422fb43f78f348183005c0108e8301d639644eb8d1101820f94076813b0b7640cc6958d67021a22d48d2410d802e11ec240884081db00b413f910e818300b400b80211d0603ac72c827f028602d4035915d002e008474189d71cb2010605a8740805b00847418017005a010440e8e1f0651010672c814f07d500b60108e83002e00b40208e59016a0faa020c04100423a0c075881d06521d5424f85ba808300b41dd8021002e187c7ab85b9008201ac06082b118020f8c1f3877f103a0c6c7ce81730eaa1f3403b80ed164d03067418d070e9e3f3c83d914b103a1aac05a90ac805b030401680418a8e14e43a8402d804203047ab8e8301d600b4291914b07c6341c1948e31008103060108e830e2900b60108e8301d6005c035802d1dae44540238041954216fa016c02100d621f4741800d103a1aac352869f1bee05cc05c4021801a005c01083dd07be065c72c8041029e02d44eb81430182080c3a0802d03d2300432487dd081900b600680c1005a0304006802107be005c1ee8e59008203ac0a780b50286065c10189d70d4a34441e99079021a1d4488f806b055e0d4405c410d8a3a386c29c85c08183005c01083dd0082275c352868f1cb2053c1dd80eb1a22050c05a83df07a610b400683310a460f1c223928b018204346fd8e31195a1c743a88f7b0b81043603b90cf20ba0c244ee40c18a46442c03b83bb085a1e343d282d720ba433c43d858f09d1010600b802107ba39641ef8fa10d5a166472080671ac2010429183c701820dd43da81c9259d030600b8fa1008216640108e4107ba0f1c0b781690d5a39641ef8c5305461574342404180420f7c00b8fa10b320f7472c86ad032e0034101853b005b05cc3ee4021802e00b40108fa10d5a0a1c774807300823c347ea80a921e2473429a916f002606443424041805a00847748073050e1ab4020840508e2452c2378c170a8245bc344404180423ba460c8041252e05a46b3802d00e60a1c356801d001a05cc3ee851d0a7620d41ba915880e70a1c7ad83428043005c0908017018239641ed86ab00e603ac216800d0efe00843aa87530f1a080c3ab8375011a06440cf845b00ee43e430f85bb09824562010c77f002e030472c86ab00e603ac020802d085a127c28b907900ee0d146df861f09fe0eec42480ed165a00843298a1f19d103b627f8849006a288c6d58b7316ee2dbc3ac858f0ca620fa060cd2b02e601cc006801701d63b5c3528093008202e63bf80eb006a433c12880ed157a3cda039c017017201cc238846d108102e61e380171cb21aac28b83db0eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x1942c1818d06fa05e409384530c2201b40fa818e824f1ed40c8869f00ca05ac0938a1919d2114420785f50b71049e3da800d0b0606341be8179036a05ac655800b1b6e1cd430f86850aba157c62981270b6607d403683068c0710b4219848322961cd22fac81708f517be207874c8b7304341d68a17010a158423d45b38ac2021425445a788a611ea2d1d14b0b32131c07581ed0da11676817833c8b33100c2028aa28ae313c43704407a0fe0cf2195c8b7192e106c2038cd50c8a160480e917522da15c2193c32b064d16366ef800c8b070c9c0d1832b8bb60caa2bec8af1ba21a322b7c147077515ae38287010469159e1968389050115960c8838b15ed158e0da913885bb053c23842cf859e0b743024317872a485218ac315062d1586227845100d5156e72180bc8a7708a451741d7916e075a29cd239182514d645b845721a114ae2bf84530d11148e0a6845707ca207c238451d9882004a28dc72f116e0bfc0d68cf523a914662168c9c88d717540c942f586fa05e2090c2ff024211aa16bc7250d3a1eb411382f514021ffc16b86ca85f70bec79145158d46371a289c6a1098a1b2a285c69d0e4a38f20a9c3911d02456c1d4401982a6006406a4387870e05e2136c47b253a0eea135c59f079508de0c6837904d608dc13682348a0b02f4281c63b1be513de7148a33163500b635486a706320e54949905b005913a632090a91d0d1396310858920a1135659690e50319028607e80a0899b162463b8a2882ef0ec42468177024900b634e802c896b20b4354822f1a4112ae3e8852b0fad12a622984a7881e11ea175c3e9082211ea0d2c1a505d50f7642383dc80030c3400043d788820f5a1e8c82b07a106ee45181ba811302a4044412788ba049a24fc0650cf512062f7866e803317bc00c41538bde054a1ddc61b077511ee30a83ba88e3185c1dd414f829e0eea237c515077511b631a83ba88d318e41dd44678c160eea0a0c1410775051e0a383ba829b05341dd445b8c260eea22bc6650775114e33083ba88a318cc1dd444f8c5e0eea208c62d0775103e28c83ba881b146c1dd440b8a260eea042c08507750fa62cc83ba87c3214c02f885a87bf214c02f8bf287bb123c393400180021a6a0fbc37f03ed083621c820c87b73db425a43d787363ec21eac849107d0f4e07e845087a30c8422b41bb863206ea1dfc06711710ef63528896877334940cb43b38e5e38221d7c7030cd9025629780948743228c4764127853e049a1cec44921950e5e6bd85a686f70e9c27b4375804e17d2100c8170401041e451810686bf0e446bc43519eb60d7a1a2c82d218d0d0e3928c4a85371a943014071850e01c20abc29b02ad057e3bb815e819700ac06543318d3a25da195ce9903210c9e93c819286474a240b44307a17a063a182d21f0e610bb67ec819685b339ec39842d7893a471a140c28104690b563d5826c859b18641dd42b58c3a0eea136c729045220b46d4918d19ce12a440e826c855f1c0436e42ab909e21da001ce6300062862006c00d241d05ae006816a848b00341224081801a0202154c00d05510136006804c854700348b24291801a2ac20e6c00d03990a0e0068e1684f30034538426f801a3b0a135c00d2161098e006910284ab00349184251801a49ba11fc00d23dd08de0068ffa809700340254235801a2c72102c00d14c1080e0068b7883d300341de41c9801a0efa0d1c00d169d066e0068bcc832f00345e94193801a2e2a0c8c00d1751063e0068b9a831b003459b4179801a2c020b9c00d105d05c6006873c82df00345e34169801a2efa0a8c00d0e7d0526006873a827700345ed412184d60ec4024411381d6021c09d92570b7d043608986ec820b3bdc797402b801a00ac80440ed801a4a9c5e340cd8bb62e12060c00d17be2d3a05ec00d18e100ae17680bd113e1e8c6d98817102a19cc6938e8505ee122401588ab0e9a39c47ad8f350182454493940c1801a1704141402b801a227c3d18d270ce63a141488667017a0f0415a802b01821dbc3a2851d233a007444482368183003417b889f0ffa222439d40bd8f4600ac34f876b017a1d3444f80c1108603343398d270ace19a42088e1b089e29f2066c2ed0183227c34f87a30ed61d3405e802b234215fc70d80c123ca004c22d93588183003444f87a30ed602f48d0857f0d3e1d340158581211614746938279021a0a0a05ec76b0ce102e674391bc816b1a8425086d08127443c80c409186521e22044c74f00e21d32039c8a31a4d017e03983bb1092017a03bc207005d01ce01580cb108e017e0068ffc803f0a14229886a802f177c5784015801a156a008c3ed03b23d2a006c0110e22003400a8017003e05cc0398011116a017c65c926080e7288c02f4041847e24ca00bc05f0022005c020872b1951010602f8a23008220c400688db02e61cc2020c011002e01041bc8502808300340208089160d0106008852300ee00342c1877f15322cb40208073002101de03b800d166202260b9830480ef017c35e801080bf017c45a801080bf0104008805f165a01ce396832a80bf05cc03b800d0b06005400589450616004400b8ea309aa21041988379076610cc7ae918080832e04008800d0b06005c0b9801509aa22d43e6893d00ee0cc44208af31b862ca421983790016409201ac02b0775) (q (ReplayFast.packedGroup 6 0x1c3c080426983da088c1344101832e490439a805f061208141bf80ad10e60a8c6d08a1b14320fe41fd875f1346106402c890b020100be0f68223005d04064c180ad0322163c2fb85f9130a126c28388f300f6001409c40ad8ca6064203cd2410e6a06d41028111047a444c3ac816906fe01e40568a19143a32ac4668ff510b502b637f88730cb2195c1ae4079a2261d640b4869f24821cd43b0875f0612081421683c710ea27d42a58a1b143228741fd89471afa268c466830108320f2c02c87d71202242c4c1860d057201e41b491cb050e04043a687b502de084c68f859f0922141c05685fc820313fc28b80a3027204042fe85cf0bf50ed617c84031c410dfe34f81b506e20f1c1bf840326d10dfe0da856106fa102c8a580d300d50df69758fd50026021422b847a86e3103c24f8fd50b650d7688987610ebe01fc232893506020b9c1fd87790fad0d4603e865e85eb39b435280a90e9a103c206840b078e004c8a5809085631e5c38442838d4a1ed42f7419f8e9a011c205806a821f0fa4289851505b902ee6f58a070ae601b66448cb30d09013e1328379001a05ac02780bb05fe15ec7ad88b700da32740da85330fe21a34035819f0afe1fb40bb8ce104d2043c891426f81c238c2132c58325de0bd40c641af938206ba12eca1b143236440d7ccab08ee1ae20b6c0131eea0a6a08ec5750f2a36bc61240bb801a0c9c0b6830502d608f42c1804f064606340c880bb18021dec0d7811c81770a440c98309033608143ab805f032e098c24786a504ae09746448c03132a375c61286ff086a118c232892f122e099419981dd03c6387410d81a5141a283c6f688cd0fb202ec4c285910b26013205dc80d0a4a03ec1b488710175099602f819b184a10d44978465032e0a440c982050eae09946c586b907f20fec4e081a5060227842bb87d884cb10d44d581970522064c3ab84b1039a0a0c25c84b304de014c315826484df10d4102818307f638745068d9112761ad419e8695018f081421a804d018e060a132c05f0eae065c42b8a0d12760a2c1fc8861080d09764df8a0709da36dc42c83330d723ccc25c827a84b31e5c1734257832e017c184819b040a06ac311862504ae26fc50389df09da216419986b904b21e5c30684f50fb1096627a8f8084af194c2c78c89132a33a46eb8c2510f20d6c21a85d3030613bc1fc81e31b1506ae329858f032e017c0cd88571b4242ec1ea8a070f1a1e5c3ca869309fe32245408dd70a3e11ca0b6c3270326013c0b5800d0322163496788a302f601b41ae81558baa0c1a0a0c58f0321049e4e08cab0975034e0a38ee902fa02140698125881a0eea08ecdd1115e15f41df854100d5013e0a08307023a4bbc027800d06f21dac3ba8bd90eee06bc0708303221e049c1b881248283160c08e837f266104763b58773032e06ac02f819b060a160c0c6837d02f2013c3ab816b001a0de40da811d00260bcc0aa8a1902da120c216814117b105b61bc800d0eae06343b9805f0356065c2c1837d02f206d4027811d002605ac17981551432066c18282b102da1cd42148433028105b6932800c82ab32ac00588590e6a0fb42218482828321dc43a864f0f1a1e3c0b7872508ba089c0c888171402194c77b845108f504762c1818d06fa05e400681b50ee6065c0d5805f03360c14184804f0eae05ac11e817f04b204741f68e1d141a281c4a38c890eea2f648a5816d0e6a10cc52782ab203e3bf42ac864f08c6068448b80f11e2e0da208ecbd9001a0de42c1818d06fa05e40da816b009e06ac182819b0ee6017c0cb825909061d5c0a08a19032204745fd896d0e6a114429141418b0606341be8179001a06d4655800b1b6e1cd430f813f0a460d5c8778306823b05540bf82050f1e1e5c3ca816f08ca047450c8cab00162a346db87350602187c3118522823b1c943c681910d3e047421988710e6a04fc6c483e50122206472a918d242e095c367411d90ee33a43278451028211c40be81a1010a04741da425982fe0c243ab842d078e1cd400583f3205648f45278a1917ba28342ac901f127610742328bd9121624a40aa8f7903220cf43298f1483570034027826f0b0606341be817902d60de40da88a309160d4417980131d0e477a027c7570b0605ac006804f006a13541bf830906fa05e46ef805f032e199c451806d1bce0c1c31087b9111e10b4223873507e6217c5038953079209cc86f855d0d3e1d52036c2f905624c82027c08d001a0de402792ef036a01b45ec812780ca03848a89071024901b60278f73060d013e0278bd880c72024042404f801a160c0c6837d02f206d43b5819b060a02343ab816b06f201940368eb7032e064480282e104ca097412c8193009e05bc3c7870300c61f441f989df0e6a322401790a30b65013e34f87b50ada28040fa804e806f194c2c784dd006d01b62c1818d06fa05e40b5800d00da22bc20d81aa80db0de4006858300ce06341be8179036a0c14301806502aa1dac0cd82050eae05ac11e805f032e01b437b8f6f032605bc3c788751436286450e8d7d1956233454687d10f9e15dc30682170dc213740c8406d86f200342c18067031a0df40bc81b5060a180c0aa820502d608f40c8806d02de064c381878f09ba21d450d8a19143a35f465588cd0dc22a343e887cf042e1da2036c1910d3e) (ReplayFast.packedGroup 6 0x113c2b08ec505fa1dc4081848c82db207435686ab14ed05ae68d826d06a505568ec881f1fed050e205875280df07e42d08384809f10041418e6d078e004c0a68da6808b051c09a8e73029d003603783270322064c006841102a90036193800d008a0de40b5826508c206d40378035193a0cac0a1914b203a013c0c988b7032205b4421813509961754343818f08ae170c95880d682db0c9c006804506f205ac1328461036a01bc01a8c9d0656065c0c6814322961cd40058a1900be10b445b83050f1a338c43d4143916e113c8d9852b078d01be193800d008a050c037819682870c9c0a18735001a05ac132804506f206440c985d5036a11840c7822b2295050e19381910b060634022802b060a05063298002826b1034355874c824f3fc438f410f8016435a022c58d00890206141840b220e0eec23d819902d901e613f9285078e119c1a34073881e0f1a029c17b1b822054040816f006a017c223807900e6121c2458e870f1a452c85590390d2205a4087825f0da101160228327032e017c0cd804f04ca00341bc8053088e049c19182790eb206d4451817b0916121c40a82e107da01cc3c68dec824f0114029800d009e09940b58379088e1a7c03c8127036a228c743848b090e097c8a590390da1049e34f807323ea06a4087c69f00f2111c4518e87090e452c05dd0390d9501ce03c844700e501e614287bb0e9d014e0228053064e01e40b48197031a1cd400589cb008a00d402f81930336160c1848205009e05ac11e800d02de1c0c05d875f0ec21a7c08781270f1a1d3c139910d12ae256c09a8a131c020dd44c2817b0b1e3702093c7350016272c1f980350612081470381271222079c09a910d1a123dfc1608359086224a47c18464826b1cd41f9803512ae256c49d8a13067a33b451480c30c3e063c7e9817a824f0fcc49583cb1efe35bc700410f8e0604d4098813706020f2c29e8e0709221a5c26c86da81770c9c0cd819302de1c0c0cb818d0e6a002c4f083f3008a00d402f858306120814132811120560ebc50680bb149e48f408782c3056e37b2087c137026a24ec1f9846508c623ec0878699037a13342ce40bb864e063439a81972056281c4a98a0d0336002c4f0819302de0ebc381807902d20fcc022803500be160c1848205009e05ac11e842f086210d4231869f125e02ec8868137021e1a640a08244821f167c1248490817709cc3a7878d1bda0a341734079864e065c0c68735001627844e58045006a017c0c9819b040a160c3ac870f205628345038d9100f205bc2cd854d0d2231746da824503ba12cc2cb8495009a10c491e4079808a014e1e0800c808b0c9c0cd8583031a013c132816b001a0c14022878d0f1e05bc0298323032e1a940cd875900a601e40c9823d0e9e09cc0c8825705ea1cd42198a4e80a71a94392805280f31a9437b829100a71d3475d923900f2142c8874045860a0c9c0cb805f0326066c02782650b0605ac006837900a6187c02286f70e060a440b78079060e188405d810f10e902ee0b58265009e0c9c0cb818d001a0de450c800b0175043e0cb8621086602ee1bf873480f3105c2de850b03d501b634e810f00c6414c23d404580a6187c132800d036a0c14193819700be064c0cd818d00da01141fc8a8d0ec202ea022c61f04ca00340da8305064e065c2c1818d06120814027816b047a0de40228a1b143228744a3800b119a1cd409380790f9e1f5c3af82e10c1a1a7c1bf83b508720ae43108369031e03c480c85a303ea450c2418ed701ae19fc1e34127864e065c0c68305008a286400587350c3e099400681b5009e05ac2b9835d0c42063c80c868506521a7c1da85a303ea38d476b848101d6050c05440458c3e099400681b5064e065c02f804f0b0605ac1bc86ff10e621d45fd864f08761cd4927864f085a049c1028111047a01e402241278c3e06d428f86270c46452c0c7936903ea40641f4906f05b901e6312837e808b183429383010fae236423289e3008a195c4bd84fd0b5a12ba036c05304ca00340da8305064e065c02f81930336160c0c68309040a05ac11e83230eb201b46f587cf066a0ccc1fc83fb13c627844ef88cd1b2206bc0938c891e6634c425c880d0d2a21cc43a827b079617c41ad88e5092101b60cb87590c3e017c0c982050ae615d42bb806d00f20fec180810109ea0972080c6ff10e6153c43a407990b237b45038c890dfe21d40d2843b04a501b60cb805f151a01b45034053860a0c9c0cb805f0326066c2c1818d061208140b5823d00f215d42bb8101064609e43ac885721f2283450784390876364449d88cd00fe10d43e8893505ce014c14583f905261b8c19e84b1039a030c6494101864e160c0c683050336013c132816b001a0de410b87030201085e193819b060a0efc2bb8575032e017c2c1818d06120814027826502d600341bc821710e60a8c50d8a1907f20fec6be89a302020f2c02c8e071a3e260c2cf889a842f0c9c0cd8305077e15dc2ba8583031a065c132800d00be0814027816b06f2196408082170ae2272c61a8cab143a2a3470086ff0dae21d210bc359042e43e44fa84650ec20fec18041018d5e04021dfc3270b0606340cb92410e6a0d76132800d009e05ac1bc837e80f30c9c2c1818d032e0c14132800d00be064c0cd804f02d60de403c87030522))) (q (ReplayFast.packedGroup 6 0x10a460291b10f423cb4152864f08ae114c5ee863100250a96208825e8547042410e424d82122dcc0848b770012042487084290b4a0874126837304eb017c4198d9f13f227046558f6d09da216458685e904f5093602f842908220fa42d287570eca1d8c35287a102b204d4602824d1b860dcc657896b038a0094257424d905a2b92053c80f014d087612e8b7a82b31e8414181351cda02a418382dc821333dc0ac8009021243820fbc05f0866424c2ac83130841042602f81f708c610a420883e90b4a08744fc89f7001632246018b6314c62d341848d6b19fe0a4402f825d195613b452e800b16c609346db885904f6147c1f689c10da611bc2f6868f041210b4967878b0a46376408482a508f2053c2068754843b0a4441941f788c610a40c0805f082222dc05e821d193a3034503842d19910566214800921c207dc5de825d00be2c5c5e083e9082222dc5c283730efa05644fc8b5f1956093442c83ed0bce2bec0da8c0d0a563104183424d8eae08220fbc00921c207dc12e805f0852002420883e921c216946978bcf14ba128c58d883303c227e44e08cab19ae13b42f482090eae36dc0b184ae84130bd4736847908ae0d2a0fbc05f085210442d28373106627e44e08cab19ae00a4231800b09da07dc6db885904f617a407f41f788520fa43ab86a50f421d3417a8fe7161603742e08dc30545002667b80090197032c5e84009801207dc1048832801307dc231800910661c4c1488181043a281c6448b81017a1464674421d80be22dc42c83ed015602f20fbc1f7200d08263898b6a83ef118c00489f9195612f402f82ff116e060442c83ed264202f20c0c7290eae1e84871409189a63042021c0910025002667b825d00be4384214800917ae2c8416c81e10086356c6cf8249101e187c053c4b120fe0602021c05f04ba2f5c59082e513f227043528bd10f421d5c3a684ff195617a42768a691c020f3449a89ff124207842d2900f171e000602f82e513f2270465585e909da380420c890b0796268c66b815903c234c402182b90002060419b859f10aa0612004d0e1085207dc10483730da6169407f805f1b3e189441989f913823db43118cab09da0f2c4b983cd126a24640c1830113ee300c64489ff1242268c66b81e11ab6002415d880d0b5e33fc6828465014e195c2498bf8841309740fb90e105da2c7c21283b910660924406880f0d2a1a4c4fc84b10302268c483824d04ba030c176883313ee32244fc8955163e0874104424d80be09742968521067d0876214828b1925082612e805f02c229941e68183125a258c23e83ff014e221c1e78875058609d20fbd0e10da610a42d28373106608744fc89ff13ee270466b89211912300c014846303ee03fc02f8765106627e46558e010ec60f3449a82e9079625cc48c830113ee300c64489ff1242335c4e081e1001209343e38cff04122154232859f0cae154a10ec05f06aa438436984290b4a20cc4fc89ff13ee27046558cd71242322401484631c021d943b183cd0796246449a897301fe00260f082bb05d2093410e800900021a5473e84be88c70974801433f893217da0b1c16302ca0cfa10dc05f07be1d645f389f9195621640b2870d0f26188c10d805f07be188c5f389f71912412460189ff119a27e44d187590e1a0a6414a8d3f0fa2203440786930312119c23189810a4a245c28387e106c20d944388eaa884f155c21343758afe06cc1ba421b80be20cc4fb8c03191227e44e083010be624541888433212635ac189821a8047177c011446f82ca1ad49748299095d071e17b8012815b02b40e3446780be11941588cdb1f0111860c08507014e19642ff445d80be01f47db83048897017c26744299be60c8a20dc05f067233cc42f43f987f2078c304440780be1e6c98e43e780be138c8318cab09da4b7400589a30ca6380467481830d6216a423e84972189071602f83fb195e058c0e243c9828e38c402241f780be07dc35b8b0881bb0a0c09a84e701ba35940428c20877f0b5411a4375880a0dd216ac8b705fe0e641bb82d4876f053429a89b50ac1017e12e805e875b158c34643858d2a1ad21bbc1ad0896122a1bac3c709110dbe6c68b5d11310d761d3932e839703cc8ec81cb10fd02fe05f82b480f31a7c03c840f093d0d6e6bd8a568483213c77e90931d260c44219824086b3103415a434b894e11c40a6801286672d3459a8bc506123a5a198c0330666424a12ecddf04b90c9668f83b71349041634f87b3064a0cc43a782d3020900a60148025004e3fbc51a4335829a115c238412382460aba199c1c304350c1625583048657064c193c5d5031d0c8e0c78193061b17540c84125903e049406e405780ae004a183c45700250c163c287d685bb021416e42ef864246e41bb42c18e4a0eb215cc30d0e150ade185859f0b8a24ac7a683ca8547030c0c04293800e125c2d4428d88160eec022c045029a327a111c72904462802132c69d250d095e12b8ce9109a32345d2425f87d23fa423d425da00e080a12bcbd119d22e9a124c9410d71088623785a6842f170c2de84a10c9507ae19287b30219073611082ee837b3f9c2a2834a835f06d411540d1888206d45ae84fb04560bf47f6920c80c3018406841998bb62d5a084c3bb188e0f9a00ec01d06521104416822f06de0ddc1cd81088207) (q (ReplayFast.packedGroup 6 0xf7c1978ccd10b24ba40ee816504d609ea053c329043d014612e905d0bb6317a011c05f04ba169409d883313f2270468c800b0c0232ac27689f7191227fc466823d178a2f2c3ac83df1fae21640b28023095e11bc372851f0d1e3e043ec878d034a2a04497840d081e16bc1e38e830145008e5e28bcb0b4a40fc065401f88c60024214801f00461bec41989f9138234645be805f0df620cc4fb8c8913f2029c1f48411164e002c5aa8335079211c41dd864f08a6103443b801306520142053c05f0df620cc4fb8c8913fe30d4348898b13f2265459380a716dd008e00f800916e9007e87980230df6000417f88b708c60024214883313f2270468c801f07d21044870800b02123c1200fc05f0df61a4441989f9138232ac0a589f7191227fc61a898b132a300c07f81591c02029c358817f0cb233fc64f8877085a0bfc45b8b5b168a0e6400f850f0915056607f8b2500524bb20a5c05f0eca216414c86b481ff017c37d883313ee32244ff8c3513f203fc1fb8f9881ff017c65583f50df61a444c592dd0d62136c6de4023804603fc4fc4109866a0f2464f847107764334229840b056503fe231800916660004214800b16c24be4014c8b7015606bc8a54023801233c44194001a1c200a4004842900022df464a89f913822f2c59081e1199a2f446a387572262002c5b48d1913fe248407f8023175903fe1f48411066a0524022402380be27040f08f85199a1a4465585e909da163c70089a506020f2c15c88d9126212cc011900e8003097421485a5001244c401490e1192a27e44e08cab19ae346400080ff091e2c6c4fb8995191227fc61a905d00be1a444c589c11a32029c1f4841103c216c207fc05f09da2f1458c875907be07842f48163095e060c3c98109019500060048c9513f244c44e08d1913ee265464489ff186a10a40008b7500be1a444c58b0d138207847c284b102962dba022c8b7193e1fec3fe857f038d000607f805f192a27e489889ff124227dc64489c11a3203b496e8691186a262c45b87c3001632ac2d281e11a8e1d5c0ac836b16b605245c08d3100021044022400180be07842768e0103060c046a789310a0e0004807415993f227040f08f85096244c468c89f7132a32244ff8c350297029c0a54045866a011464f84710ffa114c0e3414b88220fa42dd40a780be1a442c789a5061e0f9a020cc9b00d500a612e805f00122f243488bd7163e2ce48988c95077227e44ff89f71382335c61a8c89132a101c4c58029179e00cc3408c8d19822fe40c586be8053097459c8b1f179210947c2852f0f8600a4532864d04ba017c4088bc90d22262c58f8a651756465c5c690c5029500a612e8a6500823bfc3034009805200241e08b728053017c00484d5006a10a40ac870d17ce27e44e08cab19ae00a4231875907be09340058a8d1c02216430f83ed17ce27dc60189ff119a27e44e0870d10de1b4c1e08b55014e2c340c38253167d061e1149089073e0f420acc00900560f045bb404187e20fba004c25d00be1b4c21490e1001205645eb8bc30e1a1d641ef8be716fa27e44ff89f7138232ac00588cd18062a3442c8b6907f609d4294852d0bd24ba47c087d90d722c8440782bd0082298c1738b53125e0d848358965030e10fa13ac05f04ba2f5c5f389f900162da46558a8d13ee300c4ff88cd138229a438683df0c3e2df43ac86d3014e2c845318b5304a70c24104c2090de61f42104c3cd13b6388c30685510f3d029e78580a71ab5065602f8ac482b3002413c805f04a6295421481590822065411e846307d2002487085a5106627e44ff89f71956002c4668c8918062a345af833501de1d5c6cf885916e60fec53186e516922a944d082090fb1094e12e805f02b21a940ca823d08c600243e190e108521694386875907be2f9c4fc89ff13ee270465588cd1912300c3748a8d10b211bc1fd827b0dca147c2968f810fb21ae43c687970f2a0b840d281d9150224bc206840f086a16bc0bf8cff0146004c72e82df180a11247d342098f2e1e540d2818904a5065612e8463085205641f480090f8643842d284110d4a0654206822108f60eec22b847900261d343aa92cf050a421a0cac05f04ba1a9469c883313f232ac54687c300ea082452a8b5f066a0ca423c80ef0eae367c42c8b7304f6147c0ca420980be09743528d39106627e46558a8d13821f0c03a875907be3db413a885904f6147c29485e913422c2c3c6820906520656540878b081e0f1c8e240dd850635ec823853b024a03740ca847882b333dc02f8159047a00243e1829108c60934870883313f232ac5468e01001627dc6018c8913fe23344e084290b4a1d640658f6d0bb60c0449881a50fa20ac467f8b6f04b32d6c5318b4482b3118c00487c305224384214815919ed093602f875f0c46367a0acc05f106627e46558a8d1c0227043c985a50eb20f7c0658f6d0c46060c2ed8b130213017c6a7883313f227047b689f7191227fc49089a303c2356c15d8d31101a203c2d784610869032e386805f106627e46558a8d1c0227fc46689c10f261d641ef8f6d0c460f3418083cb126a26344b985791bc63e043ec81e104b10026065800902122dda077c28301dd0026126810900120a8c394842907d2104415283350f561a940ac8e310ade103c0868ef70026367426842a58e52) (ReplayFast.packedGroup 6 0x3d0415941258b1e194c3ac880f05721ad44df89c1191226544b789e108ee33a4164846705260b82084c15902d2066c3ac83f90d4a123c102823d14c6068c18481ab0c461894180891501ba286c50e8d91128e233417340dd92da09ac15840a78d4a0fa42088335095211e400983c709a20a6a019c00102b205a40c687310046066c3ac83f9091e098c0c8820508521cd411f830b2592002c1f98033141a281c4a28a190c1236444a98477203e077405381a3009a163c67482a30a02149449480d1826e0bb2026c3e9082212a402640a7831207da026cd7b01ba11cc823853b216a0492011c001032206340b4815908521f0c02686d30d4a1e840118653014e04bc39a8047221e060411a809b032603440d181b10c4612e44b881088363163c1f7830902b2078430483fb07f208140c185af01f606c44df89371e161d6c19d41b18b1e194c644899512da0b2413584270ba506063d088b705fe1ca47de880306ea38c2097c18d02b20fcc0018bdd0346012c1df40a78f421a9445b816902b208143ab8181046a026c05387351cda011c054874d0e3e443c77b80d1046628043fc855a81a322dc0684023800206340b481590852008c39a800b07e62514097860903b2078411a872905aa0c94090412f8f421a940b481590eae06043a7823504e629d4025893712a6496a026c001032206340b48159085205bc348804d025e1cd401186530b1e06c4311810907aa283429091e6836300040c8842902d206340b7804d025e1cd4011858f02b20fe43488205036208d40f08d4707de18244df83fb191231944ca828d079633a416c840705721afc26f82e0836300040c88169031a05bc026812f04a21cd2011c411004504be0ac83f90d220814185800b07e640ac4e58a190c12283450384e1080e07746c882a312a61acc2c88593032612e4248892b025e0bb2026c00102d205bc34887c3032206340ac84290eca1d8c02686530b1e070415b8251046a078412a82a504f20fc41ff899b03460fb40d8820884ab0c2412a41db916e443c17e840303b509461288428856f05640b7885504a208d41ee8255834622dc04d80d181a202f2128c029017907062c786530d2206340ac82050e6a09441858ec70c4a27743cc84da809b00040ac81690ec61d94348818d0852169420880230e6a0c2c00589cb1432138420381c1046a078453a804b1dbe24dc155804d051a173436f41c1800205a40ac818d0852104401187350016272c50c84070d2213841f9830b0ec61d943ab85a505fe064c70284dd0f1a1b7c09a91eb0b02132c026907f068d01360ac818d0e6a0fcc1858205095e3e5c0ae893712a60a3488682550b22164c0e084370099029e0f0800b1dbe012c48e8a190c4a0aac10f82bd014e1964163846484a306340ac82050e6a09441858edf141a281c0ee82a312a6165415b44998cb20aaa1ecc16902de1bf40c942e792620f643e88e1905cd0f663cb82b107b210ec1b0429b850a0a6c2068ed6892f002c4a2810f0daa424a24acd911aba1ad435983cb03ba12cc2cf82b905450c960d182072125017e02f83248203017c080431580be1bfa149c05f05250ade02f82b684bb017c18a411d80be04720d5c25d0355014e12e80528927017c700448d80be1332245c05f09c9083602f820c88ef017c61242bf80be0afa239c25d259d05d602f8174848b017c122446f80be367a0d2c05f0349118602f8c8c8893017c6b5442b80be33fa212c05f1315108612e91188837017c66543ff80be33e21fac25d1c950fc602f86c887df017c7a143e780be347a1e8c25d18bd0f3e02f85548773017c65742c980be0b221cfc25d20b90d2e02f85c8868f017c7e6433f84ba2dfa08dc05f02350cce02f8d88865f017c542431380be4dba183c05f20a9098e12e826284ab017c12a42f580be2fe2176c05f1efd0ba612e91f885cb017c2f642e180be43120c2c05f03090b7e02f90ba8313017c0c442dd80be2a3216cc05f1aed0b0e02f88c0857b017c2ac42bb84ba2a02159c05f11ed0a9602f89868547017c4c2429980be204a146c05f121909e602f89a484eb017c733426b80be375a129c05f10e5087e02f88748413017c2fc419780be17da0c3c05f0bf9059602f85fe82c7017c43b415984ba065a08bc25d0855042602f8856820f017c42c40cb80be217a053c7650a7d01ce1f4841105d60d2c206840b050a029a000c00119ed008e1f483c9004601cc1dd402380460f248a5834707ca09fc194806b081a11a41dd40518b7616fc30f80c30835008e236876f0519007e2e88c848003002421485a50002135400f86fb0046014441989f91382346408380cb16ed041e10e80518002002426a801f0df6045c02880011146008c214800909aa007c37d80350b4a270468c84e9020e163c0658ba6820f017c1998759065d014600080230012135400f825d09aa228c0838bcf006a47c4028410784ba0c242748b5080a3017c3488bee804700ac000401f84ba017c01a886f17922964015813b178a20cc3ac83df049a27e44ff89f716ea1894655800b119a300c45184ed10b22d841f6844709d205ec5a5881906120f8c104828504fe08f4693809f020e47d2000c25d001210a42d2800108c6007c09d90cf106627e44e08d190046032c0288bd08197017c348883313f232ac27689c10eb2)))) (q (q (ReplayFast.packedGroup 6 0xbd432c843d032a083c22e8fdf09e61b8203cc7010f1e41240194071866a12a4009406d836a00d41f484110b3227a41eb817320dd01761d881b506fe1ddc5ec8561080a034a02cc65d086e0aaa025c00f0979011e1e683cb1226079c8258490808b0854703836501ee14f2021c4f30fad00ce180860d02021f5a007c00f0066011c0218044808f00cc007800d05aa0a040238049871a0e1c0c64047801e003401982d5116e0de40da842921ea06bc04d812b006203843d5801300d615fc17e81670d1a3d6c2bd40458f4208da019c0bd0086080c0218191001e0de400680450066026c19588b7036a43d40d780310256004c070857f1fe233f44414045836a00cc007800d06f210a404d8149006204ac1378044808743840078567200e0f14019c8b705fe003c0068c9d015606d46bd857f1fe21a347ad91ea801f00ac0078203008e37ca007c0472272010c007803300f20162021c04700861fd2023c033001e0164019800f04861c8434e84170766190c08480bc808333f402040438066012c007403ba13a25b45fd8b5a80531a744168459187e208404b8ee4801f010c101804303220cac0078033017a00a4024809b0075010e80390f3001e01746f980330a3603744fb8c89013600ec222851b035a22dc34f876b008e076c0218d56807706b445b803b035e096c038405d9be6003c01980bd009322dc01d8029036a06bc04d914b00e231043c082fd024e004a021c445035a22dc2c087e922960224243920d0391003e024820300921cd40ac818d0016265c4a2830b02de1cc4021800f006622dc0d681930322194c2c784dd0baa174c0c780bd01e208ac02e82ff02ee01b2024d00721e643840218f050092118a036c69f07650126046800b13f220cc06e80ed017a327438384971af62d02021c0490e6a080c0c9804300c70c340c740438066003c0c6819302b2002c4cb8945061605bc39881910ca6163c26e85d3008602f40788643036a33f402e872f01ea450c28980d680bb08d404d812907363b3c0d1404988c64384024861f001e00cc782830b07e633b476f80ed1be60ee450381d90e0e190c37b8b8118ae163c347828c8093003c8038043817a22dc2ad857f09023032007c03300861c8434e805d001e115c0a68063066a0ad42088120801f003c39087ab00c6012420884510ac201b467e808f025a004a031c721102e02141f48c5100c5012602487ab01b61c8434e808b00260d140f48059044e4af2045c7210d3a15fc229810b08e2090c0a382a700d5003e390869d001e045c0458457029a018c19a82b50243114429c406380c6048208bc00f0e421eac036808f0026049408b84510ac233f4096c2f10ffa19f43ff4125902e0b4404241178f561a743908013068a01b406d810b022e051c2b7810d1dee20645008d9d05a60faa08bc7210d3a33f430282cf04c20bc41658819022e0f8a047c7210d3a023c2bf84530242042c153856082431a7440b8085040208bc72d410b8d3a11c423d81470a7101b63d5872100c601b4009822705ae352c67e8ef708a215ba036c7210afe114c03682fb0ac101b6390806d08e2051c67e40db824a036c0d68457088a05341db81a106520c8408540db916e1c843d580db03660482092c8b70e421a740da80db024a113c12d8560824b053422b833506820b3440b87e90219036e45b87210f56036c090ccfd0ff61ff42c08d4281b722dc22884050a56147203cc8b703ae452c055405d808600cc05e8721018e003e12183e90822003c2de8f1113d203840f8404b8e4208b43b588070c8d010e06d8203009600cc34f876b07920dc41e3804300ba327c0428335089e015e03c85608097015c91d805701b61cd410180330ed61a7c0c688b702b2002c50c804b043e1e34421874f0e9a282c91c86d0809722dc219804b034608d439782ff07320ddc06240db80ae37ca063c76b0d3e37d46e54057818e080c01980db08220fa419a80570d3e1dac64f8173026a3b5a06dc0c701b60374870846313f2002c5aa40db81b600ca084c00f01ea27a206dc72f08220fa434f876b1b9603d428984c701b60eca07ac72f0a29031e063803281bb20cc010c02101da176c1b340c7916e10441f4876b095202f460690190b7a115c93b80d6818b1dac0224059845a282c7874043879201743a7874d033e04d4142840f080a010a023c76b0d3e094c0b18333085a1e34023808903fa117c73c8329080a0f92019c02b018a008c0008731040600040b480c700b2000416a81a3116e00cc0c840c7846a1c5c0c940c580020f64011c0010046080a02bc3e908220cd41e484a900ad01c688781b5035e452c0359121236e0d5a02cc1810e6900ee22081b5035e0e6c4de40338002063421483090e520bfc0ac800b086625141b083631856081c0788179024206bc9908f092285008e00081910e6206340b48159040a10a42d280230336098c3ac86a507f200cc053858f021208d40f0860907f600ec0d18309041a0fbc0d586950d26188c180818300b203742d78975143603ec6c8893b128e378c19d8363023a10ec063403b82b205a40cd8759021208d40f0860907da0f0c352820508820c848bc83e3025a09fc1388071147e05e401d851f057601ac09f847880771d6430483fb0b1e0fe418081830796049409785af01ea031401d833a825f) (q (ReplayFast.packedGroup 6 0x5bc0c8873109ba1c0c3c7805d008a428c01b910f143603c480c8d7d2286035c37081ed00ed012e398800f033605bc3c7818d02b208fc39a823d0016043c0c989cb14321c0c26e8d1300b2407c23b863c808b1ddc1da4025880a452c60b8bd9098e29f200ec4410db20992004c30b07e60d1a000c00907820002004c46321e64384004800d001e00042b38a63008a011c21484bd003a01342c786530bb6298c5c28b570eb2002c1f98bdd132e28642168253208e14ec3c680911f550076007800114c612f4148842906aa293412c824b17022e8c00583f30eb24b244f08a19141a281c80f8d911276254c026801d08ce24a4025802502620bb40ee838480970a2c0f1910f067a1d6c35c4025925236441f9849507b61a54068401d886e1262004c0bd00be0004004869d001e01cc0128a35166a2cec5968b070b1e194c53d871b05ea27e44fb8ccf0b561e346448b250666122c595801d01d627a4591861f02e9009601290f2806306d4416839b07ae05142cc822f01d50096039805f009600c400784f7004900c6007805f00ea06d4000882d073600740ea89f9195600c41908cc507ae364c1f6914b020e1d5c1de4031801e01d4782401d873606d40008009001e026c0188f0507ae0074075859880e74384879805f00e637cc00784f7106627e466b80c1013601d40da800100121a741f484110b7a16ec4f480c301c2131c682806b03b23c1419a8e13200a39742298ed480e7003c02f807500023c141cd882d036a33141cb83d7028a452c117844f25260214110405f80be02f2030c7250d3a20b4114834317d216dc51782011dee395c87b84570569017e87090f300020024023804b00be01846f98001001200be3928417005e27a488787770a15009601280c080c301cc38c802514720182039cb41170205045ab4061906600942d58b3c80bf00040048df307621c9420b841113d20b0413482f903e9011e114829f0686010e6e28478804b0c2441981c513f227dc6558cd71912300c16e8025062a10ac021404587164a642b240438f2609340574033842227e44fb820b04f2300c3c880a106c9000623180ed21c20004006808900020034019838b0ace0de4021929b08820c840da80471be21a7c02f88170089017e07389d6808f06d46f9836b1a2201162cc936903e9010e007833f0bb60f42019c0010ace003401990f3114620ac22680b91ee20894179836e806700cc000838900961c0400683550f1e022c4e589e11432094c85185eb0cb22d6c37c8b81086a24bc02284f10085011614b81a50fad00ce01a90f30002003401985670096123c02280470882175c4e183e90822166480c91791bb2053a023c05d0ac901160078035019a0e7a019c03521e600041c4804b0e0200341aa878f008a017c32e865b0b8e011c4e58a190dc21b6c72482c50065017e3c782531432011e0058198808b003c2b28b5b036a002c5c08a190bc2094c5c8864f07d2104417586850952102c18140438dc21b6c019c1c30431009e3b087d1052a041a000c00121c100162068ebc800303b404783c300021abc025870117d627e44ff89f71956335c4d18c351912300c16e8033049a124c0398097004a060c1e580ab1a9e010c2c7914f0572017c13c8079008a00142c3909d02f6205c40c89f1088e16646ec83e3014609fc0494005800a00941e582b9083223fc1e689130602259c58481e70bae011c07d80271a090116002802507960ae420c88ff079a244c180896707861abc11e81e70bae011c19d80a50bb6009c5a0404397d627e465582dd0e0209342498cd7004a0c044b383c300e627dc60189ff186a24844668bad168a0c2470383e7019e47d40bf804504223074370843f00fa38647ef804300f501161e584910612106447f83cd12260c044b3890103ce01146828a5f1fc2009e03087c5087d009601280271a0a28e2055c033011e012c00086af078601cc3c680cf0f1a023c05592be819f2eb4055c8a3088e1ccc0bd409780021abc1e180730113074c879407b88ca0b8c18240798b1e01ec32a81330a0e0592039cbeb13f232ac2498701049a0b744fb8c8913fe30d449088cd1346335c3c7846121461e4c129818b149a0c040c183cd0796259c23289051a9e244c82482bf04260b14044859f055e079c4078697066e0cec2838855030900ce07a803300962fac4fb8c8913f2335c04783c30f1e1184129842d0c9e025c1aa830918ea01cc067820b00f22e4204bc3c301b6033c63189f719121e3c129818b13fe30d44fc8cab0e02025c18381c51722203c18782d9229e048a04bc9f719121e3c129818b13f232ac16e89ff186a233404b80ab06022e443af82d9057e1afa04bc78f04a6062c4b38097087a0b14732845c8067012c047803301eb00d48794033847a2fac4fc8cab05ba27dc64489ff119a335c380878f08c203d4184834d083631d4019875f069611bc37287ce81eb27dc644878f04a627e465583c301b6270c4e280ab0bae025a06dc9f719121e3c129864f085a01ca022c30906021c04022804680f31184380878f05ea062c5f589f919560b744fb8c8913fe30d44668cd706960c1c06d8309087231d4478807904220f3a06dca39012e02ae16e834b060e0c0204bc18b12ce26c41a8843c811f438402580ed17d627e4045c00b1e090226380878f08c2) (ReplayFast.packedGroup 6 0x2f642059106803748e412384c8802f00041d281f9069e03945ec806e80233a041d4846d02a5003e20f80872465002e00083a70b150026004800b0439003600083e908220bac206840b260a16f43b88c4d1e42021a005d0f300122dcc0048b7500121a4437d883313f227fc4fb89c1195630d46448d190296002c7818b6f00b2112c0078b6c8017000400486fb106627dc644869113fe30d44fc89c11956052c68c800b01fe0fa45b7805908960fdc1dc861f1fee005a005cb550013118c000800d00122eec5e18b5f17462d242198461177a177c57d837b1be50026001800d00162f2c5348bad16d22d4c34886fb062220cc2eb89f913ee0cbc5cf89c11956255413c8c031642052c2c285930b1e164400f82150c1e1244487892b03ca317466687570ec62f44004818307da0f840ae82ec801700443e5800b00221bec41989f91382346407f932c801700443e58011001a1a4437d883313f227fc4fb89c11956255461a8c891a32052c212932d002a016435883f7001e0f840058b42802303b400080110df620cc4fc89c11a3203fc570801b16b5004600083e908223fdc97c800107d210447fb800d0d221bec41989f913fe27dc4e08cab12aa30d46448d1902961094008801500b21ac41fb83e102ba37748cd4015802a2d12008c0011fee48a2006ccf7254e00345d692ab0002003437d883313f22704655802517a21d646668011020d00960008023975a0dec929400d8df620cc4fc89c11a32008c247800d201a000407f8391116e02c408183ac801f18a41fb83e0801b000437d883313f2270468c80ff25ba27dc644800d091e0fa42088ff7004a343c00083e9082212a41c8800f1aea0bdc205801308ae0baa012c42d1af6058c32784a680472b845ad92910002006e1bd9226802b10cc1888c891806398c22482bd031223c2007c001016222dc1c883770eae327c400400d8df620cc4fc89c10d2232ac0a589f708de041c89583f704f612dc0c183a304b9002e0ae8ddc801300041d2816d00122064360805b0816346a004c001074a05b417f88211cbe107c11d840d1a3603cc8c24003865a000600080030405001e67788328007401c000c00f0002000c0068009000e0b6c00a823507420122003c0bd001600040c8800f0012000c0068047047e00c4003400b817a10a40078003001a00244168379000204440da800b047e0f5c1cb8145198a452c11792930982142407586a71a79002e0008159001e066c0b4875903221cc40048003001a0d540c6823d14c60e3c39a819305222534005811d1432407c02c84348013000c00681d3006d000e00183c1001100562269046801300040018009088e05bc00a88a3001e1a7c0bd8819003a006c89c81b500460094743809f091205c4202914b17b202ea012c7bb09a1008e000818d03a6068c18484471146003c0cd81b50762077c202819317b21c0c029401b8012000c223800102f6206400e80150322003c00d401d880638b200dd10f003500260008735000605bc0e9801d031e00040c6830b02b20fcc0018191006a18840d1800b128a003c0cd8205091a28a476f80090d2e1a645068a07019212944a98023046a15ac1088c29085e10c429e804480471a6400082050d2e11f448784a5034605640c6800b13c2003c0cd823d0072055c0c9828f075e179492d401d8002000c0ac818d0016251418580150322003c00d910f009a1ddc0e981a30d3e228c0b781b5003a08d4614842d0f0e05c4366401d91460be43b6932123ea3eca00dc17b1146064c2ee8179036a07d40348082802b00040b7800f085205a409d800f0002066c001818d002a1cd40e981a30d2200d40c8858f061205643ac82c3096214c411a8447114605ec40b881900360a8c50682df020e187c1f691630b81006e40b81df07da014200ac1590eb21a4401a830b07e606442c782a305860a6450684b11932032c33a8338800700040c88003000f063c000846a8007006c0008731005e000c0118037004a00040ac818d032225b450c8cab0926003c0cd82dd1346286c4cc81930ca6163c1e186d3003a068c1848015054605e40038da1032e1d5c27f849f1faa443c02140078b1e1abc10281590c3e188c02181830372241447a800709ae126c2e9816501fa04e200ec82d08820074014826508f21b9c075828705dd00960178023006e026c001869d0f1a007401290eb221e02f402180a91dd22f648db9120808703ac4f4402f8006008c01b80010322064c05e802f064d000e00d8023006e003c0008731031a056411f8735001628640c8865312da000c3c6829f0345006e01180370086029c025914b00360dc407783c700ae148a00dc04b22961ddc5ec85610366051c0be80d30035010e0008191004600dc369800f0e62066c0c68159047e1cd411e830b0016251450c8059203e11dc03f841d1232242c02181a300063a4c19882410b9e0a8c4ab4043853e0d0c114804300c1008e0078291004500de00080370645012e227869f0eea102c1b8837c808b251c6be906b07a61b8200dcee91ec2006c05b880500e100de0008731001e098c0c8804b008a00dc000804d82f217740c94037801e00040cd816f0ad608d40c8806d0326428c50d8d7d0f1e137401b86e101e2081c1088f250345011600081910096003c131819b032601142ee8178808b))) (q (q (ReplayFast.packedGroup 6 0x3f3c31b4003800200c4003831b0082003c01d800302e600f6000831b0d3e08e493181a68007008c39b800316d900ee0008503008100c60008007008200c434e872124a200ea018c007008200f40b98031000100f6000800700960c5a018c031010a23aa007c001075607e4150800e800720cc011800313f232ac8778a29053a1624310899104ee27dc64489a3199e001c1e18b3f16ea00f40ba834d0bd6015432c846512be0ff201dc561007501066f980010046010400380e3008a000418d910f081225849cc827f03de44742b48113095a22aa022cff70b8603ac7f384a10c963f52021c00108220fa47fb4041804e37cc01fc001072a001c18d80e30d8617645339075055a3f3c88781bd0b8500f6001829d000e0f0c5b68b75167e17cc2c4834d0bd605d40b0815b0cb216d40c3809508c900ee000831b079200c401d40278002001c18d8026807702141dd8071081609f2018c00107920a1c77486ad1f9e1dbc0a1401980020e9c20080351946111c18f907504e20d4c24180df03520062011c001000e1fdc6f94007817a00c43fa8001000e00f401887f5000200ec0038031004500f61bc858a80471cdc36180230bb100ee0148031245d00a600080e3037e00a40db4031806237ca01cc7b5081e285a018c3c5000e0de4018809b006f073c00040319be60f14017c413000100a620f8ff722a216fc7a885ca804710840114027836e37ca003c00708c5009600080e3063a010a003d007000e37ca00dc1050001001e003800d801602f2003d0071be600a400d8151000e1a9400688290f6607ac377810d07ea394c15d85470b7500360008029052220cc4fb8c03191227e465589c1001a00bc0138037004a11bc083861f07da00c40aa925480630004148883313f232ac4e08037004a041c1f6846f0c3e05540184037990e1ba2017c0010052006c0a8800706320e4425a921b01c602f200dcdf3000e0f040008007003608f40148291106627dc6018c89001a009c0178bc324aa0f7c0df92fc805f0a4441989f7191200dc01785ab086633a452640378006001c3698a3d16be086c59e401b800200fc416831904ce0e7402d87b500d214343a88f4f05121b0c00d4027800e1b4c5e8802716c500a66f9801380020dec05e400d800e0034148883313f227dc6558c8900260c4c30f8df3006a0fa401c8b7d04ea193c12f40139be600040068291106627e465580130eae00a408383ed039602f2014c0010026001c01f8df28027004c6f9402780762d32009c007002600d40068291106627dc64489ff119a27e465589c10b4a00a4020878d0d761bac1ef87591f02009c37481070a5209ea014c001000e00a476283e90d4a0e9408a8411006d00366f9803d008a0dcc41989f71912001c3d0803507d200e4006864f04ea2df2022c0071be600043d083e9008a38c43b880e508d217043258cad093a3d1c378404580021e84352874d0e9e04d477b841f04461bc404382271cc23d1a01ec0071be600043d0803d008238c40728469042d010600086a500521d3c09a9075083e48cc072809d010d00f600087a1007e330a01dc311086611240c482e4802700041c8831900260a0c1ad40398bc60002019cd2f08dd00c62d5922880530fa4352806908da0202009c00107220c6441682831af60d7c34182311cae08bc0098085007a06741ac4025a16e1d642d58bc2800f37cc00390068047000407185d91fee170c17484a10995006e00083930399001e0038015817a000407183a7036a06ec09581b70135004688386cb0a6e006a007d1990001001e0039006801300041f484111fee02f2003c4630012001c5b4800f002246b45e58bd117d629a400b8b21003e2d4c1888bad0b1e00ca008c007235a00040038022801f001c004800f235a05cc002400f800e0024008923a800f3c140078015004a001c4fb802f191210cc12b4025802a003c7828009003e009441980ed0e024032012cc630b56403200fc00107220c6474083a9098e1a7c3ba8024802b003c0048015089e019c00f401580023c140078031001205cc0028015074a07e4762803b08a241f423a90650eba00e420f401583aa27dc60180150bae00a201dc001001201ac0fd8ec5001e00c40b980050d3e2f640af8f130dee20cc4fb8c890236193c0b89239099241f48fd80b5011a02fa018c031001100e6206826c806f0004206816a803f1a7c00f840b006e2f648fd4037811a114c82b82cc8063141400040258002291c36881f902e1003e0128df30002002408f80dd13ee3224018803b0f1a00dc0d9841501ca190c18e80eb0b821314007813d018900de00088b719fa00dc2638ec5008201ac90e800e806f000467e83830132000467e866307061b440fd910f00d617042c080870a221522018c001116e0c641c880b11d0233f41d484c70c7e0e0c33185c10a921b1404385090da235ec1a48487090a06b40e34025801200940b980051be5003e00084c7098a1b1c0074005800210441f4869f1cbe12a423f84eb0009009600083910012047c008809b006202cc3b58037212200940328415220e046420680d8806f00041ae8001075233f41c88319003e102c3a686631f96327c2a1826d102e364a018c009018e0046000839106320fa4008402f947216ac5a64029972e22949ad402580020ea400fc0690d3e) (ReplayFast.packedGroup 5 0x8d40b88067003e068c108819102e61584002805d005202140038070803f004c00182630326064400f83268057004c001819304c6005e00b80628053000c01381a30f1e1cd41548efd0866286c4a38d7d22e20da2013c0130006066a012c00303461cd4154909512960a62009c0030026080a011c003064600a405e40138006004c19140218006081200ec00302b100063528007008a0074000807106da158401c83c6803b010404282871dd2376422d84f9078d006e0208065088e03a400e8dd900f5000e00180bc800f110c14280728007118c011801b0dee00840018007008a009434e805903a1009600d80030521008e00d8003000e011403584f68037008c013802b0036008c0038045008e01ac39b883308de27e430f8cab0b86041c25883ed0102009402d402b807a37ca00dc021000e1d5c021802d005600cc34e803b003600843ac92ab006100ee023803f00d200ec029403f80f2443c03e4033800e000c01080430eb200b401580310eae4b4401f803280631d5c5d1801b175900ae018802a8067175c4684031805a010c3ac80330042008c0038045008e01ac39b883313ee32243528b7316de194c4b683330f1a03ac8759150805b001c010882d009e00b43ab8031010e39b423c8e2a806300f401880438046000c5bb403f9052011435287b30152275a01ec007008a01ac03b803e8063000c01888d08067010c6f9402180460084013cb6d004600f2010c02700ae00840118007008e00cc03b873708de187c01285c3098e0132019c047004e015c0108023000e011401f80330e6e187c64a85c313f212c4655810707da020402dc1d904922dca02bc00319dd00f62eb8b6e80430084015c0230fe9008601080570006001c03b8171007a019c0fa402180ae1d5c0038045004201d401540578046000c4428b7680631d64780402b806201b403f802b00ad00ce01180030e6e00ca027c45500b500ae368923909863f5403040038056000a000c04f0001021e18b800081070554000402d805a0002040cc2d000101fe150800080fb07cc000407b83fe000203cc637000101de31d800080eb108c0004073863e0002037c24f000101b690a800080d706dc000406782be0002032cca30001018606a800080bf1b04000405d994a000202dcdff000101666d1800080af420400040558fee0002029d173000101468208000809b3f3c000404b94220002024c3910001011e0718000808b0c6c00040418802000201dc1fb000100c60fc800080430eac000400f874e0002001c46321e60004003831b0082003c00180310041000e0038041000600c66f980010d3a1c8492880e30486)) (q (ReplayFast.packedGroup 3 0x187c1f680830179001e02480370179001600182030026000c0028017000e1a7c0c8819302e217740338179001e012c0bd88a3001606d440c806f00a21dd40084007800605bc00381a3002e08d41088005006a05a434881910b1e05ec40c8015003205e41c080f90036009200cc0270026000c00e8005006a05bc003801702d21a440c88015031e18840bd858f0eb215ac00c800f055209140978a0703b2032c1f6805e802f000c0c881930baa063c01780bc800f074c002c013004e000c00f81a3000a05bc0c987030e621e3c1318007046a084444e8190800f000c00b40058026009c001816f03261c0c13187310056) (ReplayFast.packedGroup 2 0x6080c0018323001a001400180010782080a000c021000600740138169004608d43988001000e02b40c740078006080c0038055017900060038003000a0004101400780060c8c0018203000a009c009801d00060024011809b0e6a1cc40b487590d4a0644329800703460aa421981ab17ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470577 : (runProg 6 (evenMask 217) (s2470577,get4 s2470577 0) p2470577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h64 h100 h107 h112 h117 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470577 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2909,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,Z3864,Z895,Z895⟩,Z1508,Z2303⟩,⟨⟨(R u71 Z301 71),Z3254,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,(R Z3954 u32 32),Z1041,Z1041⟩,Z1629,(R u112 Z2477 112)⟩,⟨⟨Z496,Z3424,Z496,Z496⟩,⟨Z1210,Z4029,Z1210,Z1210⟩,Z1854,Z2652⟩,⟨⟨(R u7 Z697 7),Z3663,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1383,(R (R Z4103 u100 100) u107 107),Z1383,Z1383⟩,(R u112 Z2051 112),Z2792⟩⟩,⟨⟨⟨Z35,(R (R (R u121 Z2945 121) u122 122) u125 125),Z35,Z35⟩,⟨Z926,Z3886,Z926,Z926⟩,Z1528,Z2335⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3299,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z3974,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1675 65),(R u121 Z2522 121)⟩,⟨⟨Z565,Z3512,Z565,Z565⟩,⟨(R u121 Z1255 121),Z4047,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1912 6),Z2674⟩,⟨⟨Z735,Z3730,Z735,Z735⟩,⟨Z1410,(R Z4123 u107 107),Z1410,Z1410⟩,(R u121 Z2109 121),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3101 u108 108) u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z953,(R Z3913 u32 32),Z953,Z953⟩,Z1561,(R u112 Z2367 112)⟩,⟨⟨Z417,Z3320,Z417,Z417⟩,⟨(R u7 Z1124 7),(R Z3990 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,Z2573⟩,⟨⟨Z610,Z3570,Z610,Z610⟩,⟨Z1296,(R Z4065 u100 100),Z1296,Z1296⟩,(R u70 Z1947 70),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z804 1),Z3776,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1426,Z4151,Z1426,Z1426⟩,(R Z2168 u122 122),Z2857⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3184 u58 58) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z3933,Z992,Z992⟩,Z1581,(R u112 Z2410 112)⟩,⟨⟨Z460,Z3376,Z460,Z460⟩,⟨Z1163,Z4010,Z1163,Z1163⟩,Z1763,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),Z4084,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1993 71),Z2768⟩,⟨⟨Z860,Z3827,Z860,Z860⟩,Z1471,(R u44 Z2237 44),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2924 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3874,Z900,Z900⟩,Z1512,Z2309⟩,⟨⟨(R u71 Z310 71),(R Z3258 u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z3958,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,(R u112 Z2485 112)⟩,⟨⟨(R Z522 u107 107),Z3445,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1220 57),Z4033,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1879,Z2656⟩,⟨⟨(R u7 Z704 7),Z3684,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1390,(R Z4109 u100 100),Z1390,Z1390⟩,(R u57 Z2070 57),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3036 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z933,Z3901,Z933,Z933⟩,Z1532,Z2348⟩,⟨⟨(R u1 Z376 1),Z3303,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z3978,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1682 65),(R u121 Z2529 121)⟩,⟨⟨(R Z578 u108 108),Z3519,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1261 121),(R Z4051 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1920 6),Z2680⟩,⟨⟨Z771,Z3739,Z771,Z771⟩,⟨Z1414,(R Z4129 u107 107),Z1414,Z1414⟩,Z2124,Z2837⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u57 Z3111 57),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z966,Z3917,Z966,Z966⟩,Z1565,Z2372⟩,⟨⟨Z431,Z3328,Z431,Z431⟩,⟨(R u7 Z1130 7),Z3994,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1741 u100 100),Z2586⟩,⟨⟨Z618,Z3577,Z618,Z618⟩,⟨Z1312,Z4070,Z1312,Z1312⟩,Z1952,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z824 65),Z3784,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1450,Z4156,Z1450,Z1450⟩,(R u44 Z2177 44),Z2863⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3207 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3937,Z999,Z999⟩,Z1585,(R u112 Z2418 112)⟩,⟨⟨Z469,Z3384,Z469,Z469⟩,⟨(R Z1187 u32 32),Z4015,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R (R Z1796 u100 100) u107 107),Z2630⟩,⟨⟨(R u70 Z661 70),Z3610,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1348 u59 59),Z4089,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2000 71),(R Z2777 u53 53)⟩,⟨⟨Z872,Z3833,Z872,Z872⟩,(R Z1479 u125 125),(R (R u44 Z2244 44) u48 48),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3878,Z907,Z907⟩,Z1517,Z2317⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3263 u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z3962,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),(R u57 Z2490 57)⟩,⟨⟨Z527,Z3491,Z527,Z527⟩,⟨(R u57 Z1229 57),Z4037,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u117 Z1884 117),Z2660⟩,⟨⟨(R u71 Z720 71),Z3708,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1402,(R Z4113 u107 107),Z1402,Z1402⟩,(R u57 Z2078 57),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3052,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z942,Z3905,Z942,Z942⟩,Z1546,(R u112 Z2358 112)⟩,⟨⟨Z391,(R u112 Z3307 112),Z391,Z391⟩,⟨(R u70 Z1103 70),Z3982,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1693,Z2548⟩,⟨⟨Z590,Z3546,Z590,Z590⟩,⟨Z1277,Z4056,Z1277,Z1277⟩,(R u6 Z1925 6),Z2688⟩,⟨⟨(R u112 Z778 112),Z3752,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1418,Z4134,Z1418,Z1418⟩,(R u44 Z2132 44),Z2841⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3124 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3921,Z975,Z975⟩,Z1570,Z2393⟩,⟨⟨Z443,Z3337,Z443,Z443⟩,⟨(R u71 Z1146 71),Z3998,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1745 u100 100),(R Z2592 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3585,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1320 u122 122),Z4075,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1968 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u65 Z832 65),Z3791,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1456,Z4164,Z1456,Z1456⟩,Z2185,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3231,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3944,Z1003,Z1003⟩,Z1617,(R u112 Z2463 112)⟩,⟨⟨Z474,Z3390,Z474,Z474⟩,⟨Z1193,(R Z4019 u32 32),Z1193,Z1193⟩,(R u44 Z1804 44),Z2643⟩,⟨⟨(R u70 Z670 70),Z3633,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1371,(R Z4093 u32 32),Z1371,Z1371⟩,Z2005,(R u117 Z2783 117)⟩,⟨⟨Z878,Z3840,Z878,Z878⟩,Z1487,Z2280,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2938 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3882,Z919,Z919⟩,Z1522,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3295,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z3968,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1656 1),(R u57 Z2503 57)⟩,⟨⟨(R u44 Z543 44),Z3505,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1246 121),Z4042,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u117 Z1892 117),Z2664⟩,⟨⟨(R u71 Z727 71),Z3719,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1406,Z4119,Z1406,Z1406⟩,(R u121 Z2096 121),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z949,Z3909,Z949,Z949⟩,Z1552,Z2362⟩,⟨⟨(R u65 Z403 65),Z3312,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z3986,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1705,(R Z2567 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3564,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),Z4061,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1940 70),(R Z2696 u100 100)⟩,⟨⟨Z792,Z3765,Z792,Z792⟩,⟨Z1422,Z4139,Z1422,Z1422⟩,Z2161,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3180 u58 58) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,Z3927,Z983,Z983⟩,Z1575,Z2398⟩,⟨⟨Z453,Z3352,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4004,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1749,Z2610⟩,⟨⟨(R u6 Z638 6),Z3595,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1327,Z4079,Z1327,Z1327⟩,(R u7 Z1978 7),Z2764⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,Z1462,(R u44 Z2227 44),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3236 u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1034 117),Z3949,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1623,(R u112 Z2470 112)⟩,⟨⟨Z484,Z3412,Z484,Z484⟩,⟨Z1200,Z4023,Z1200,Z1200⟩,(R u44 Z1814 44),Z2648⟩,⟨⟨(R u70 Z677 70),Z3652,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,(R Z4099 u32 32),Z1375,Z1375⟩,(R Z2033 u48 48),(R u117 Z2787 117)⟩,⟨⟨Z886,Z3859,Z886,Z886⟩,Z1499,Z2299,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2910,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z896,Z3866,Z896,Z896⟩,Z1509,Z2304⟩,⟨⟨(R u71 Z303 71),Z3255,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u117 Z1043 117),(R Z3955 u100 100),(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1634,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z503,Z3425,Z503,Z503⟩,⟨Z1212,Z4030,Z1212,Z1212⟩,Z1857,Z2653⟩,⟨⟨(R u7 Z700 7),Z3670,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1384,(R Z4104 u100 100),Z1384,Z1384⟩,(R Z2060 u100 100),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z3026 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z3897,Z928,Z928⟩,Z1529,Z2337⟩,⟨⟨Z368,(R u112 Z3300 112),Z368,Z368⟩,⟨(R u70 Z1091 70),Z3975,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),(R u121 Z2523 121)⟩,⟨⟨(R Z575 u108 108),Z3514,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1257 121),Z4048,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1914 6),Z2675⟩,⟨⟨Z766,Z3733,Z766,Z766⟩,⟨Z1411,(R Z4125 u107 107),Z1411,Z1411⟩,(R Z2112 u107 107),(R u117 Z2834 117)⟩⟩,⟨⟨⟨Z161,(R (R Z3102 u108 108) u122 122),Z161,Z161⟩,⟨Z955,(R Z3914 u32 32),Z955,Z955⟩,Z1562,(R u112 Z2368 112)⟩,⟨⟨Z421,Z3321,Z421,Z421⟩,⟨(R u7 Z1126 7),(R Z3991 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,Z2579⟩,⟨⟨Z612,Z3572,Z612,Z612⟩,⟨Z1301,Z4066,Z1301,Z1301⟩,(R u70 Z1949 70),(R u117 Z2730 117)⟩,⟨⟨(R u1 Z808 1),Z3778,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1428,Z4152,Z1428,Z1428⟩,(R (R Z2169 u108 108) u122 122),Z2859⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3199,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z993,Z3934,Z993,Z993⟩,Z1582,(R u112 Z2411 112)⟩,⟨⟨Z463,Z3378,Z463,Z463⟩,⟨Z1170,Z4011,Z1170,Z1170⟩,Z1768,Z2625⟩,⟨⟨(R u6 Z651 6),Z3603,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1345 u59 59),Z4086,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1994 71),Z2770⟩,⟨⟨Z863,Z3828,Z863,Z863⟩,(R Z1476 u125 125),(R u44 Z2238 44),Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2925 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3875,Z902,Z902⟩,Z1513,Z2311⟩,⟨⟨(R u71 Z311 71),(R Z3259 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,(R Z3959 u107 107),Z1057,Z1057⟩,Z1638,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R Z524 u107 107),Z3446,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1223 57),Z4034,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2657⟩,⟨⟨(R u7 Z706 7),Z3689,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1391,(R Z4110 u100 100),Z1391,Z1391⟩,(R u57 Z2072 57),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3038 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,Z3902,Z935,Z935⟩,Z1533,(R Z2351 u48 48)⟩,⟨⟨(R u1 Z377 1),(R u112 Z3304 112),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1684 65),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R Z579 u108 108),Z3521,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1263,Z4052,Z1263,Z1263⟩,(R u6 Z1921 6),Z2682⟩,⟨⟨(R u112 Z772 112),Z3742,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1415,(R Z4130 u107 107),Z1415,Z1415⟩,Z2126,Z2838⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u57 Z3112 57),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z969,Z3918,Z969,Z969⟩,Z1566,Z2374⟩,⟨⟨Z433,Z3331,Z433,Z433⟩,⟨(R u71 Z1139 71),(R Z3995 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1742 u100 100),(R Z2588 u122 122)⟩,⟨⟨Z619,Z3579,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4071,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1958,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z826 65),Z3786,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1451,Z4157,Z1451,Z1451⟩,(R u44 Z2179 44),Z2871⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z3938,Z1000,Z1000⟩,Z1586,Z2422⟩,⟨⟨Z471,Z3385,Z471,Z471⟩,⟨(R Z1189 u32 32),Z4016,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R (R Z1797 u100 100) u107 107),Z2639⟩,⟨⟨(R u70 Z664 70),Z3611,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1356,(R (R Z4090 u32 32) u100 100),Z1356,Z1356⟩,(R u71 Z2002 71),(R u117 Z2780 117)⟩,⟨⟨Z873,Z3835,Z873,Z873⟩,(R Z1480 u125 125),(R (R u44 Z2248 44) u48 48),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3879,Z911,Z911⟩,Z1518,Z2320⟩,⟨⟨Z315,Z3291,Z315,Z315⟩,⟨(R u6 Z1069 6),Z3965,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1649 1),(R u57 Z2496 57)⟩,⟨⟨Z529,Z3495,Z529,Z529⟩,⟨(R u57 Z1231 57),(R Z4038 u107 107),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u117 Z1886 117),Z2661⟩,⟨⟨(R u71 Z721 71),Z3710,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1403,Z4114,Z1403,Z1403⟩,(R u57 Z2080 57),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z3906,Z945,Z945⟩,Z1547,(R u112 Z2359 112)⟩,⟨⟨(R u65 Z396 65),Z3308,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z3983,Z1105,Z1105⟩,Z1696,(R Z2562 u58 58)⟩,⟨⟨Z593,Z3547,Z593,Z593⟩,⟨Z1280,Z4057,Z1280,Z1280⟩,Z1926,Z2691⟩,⟨⟨(R u112 Z781 112),Z3756,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1419,Z4136,Z1419,Z1419⟩,Z2135,(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3158,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3922,Z976,Z976⟩,Z1571,Z2394⟩,⟨⟨Z448,Z3339,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2594⟩,⟨⟨(R Z628 u69 69),Z3589,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4076,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u65 Z835 65),Z3792,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1457,Z4165,Z1457,Z1457⟩,(R Z2196 u59 59),Z2882⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3232 u59 59) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,Z3945,Z1004,Z1004⟩,Z1619,(R u112 Z2464 112)⟩,⟨⟨Z477,Z3407,Z477,Z477⟩,⟨Z1194,(R Z4020 u100 100),Z1194,Z1194⟩,Z1806,Z2644⟩,⟨⟨(R u70 Z673 70),Z3635,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1372,(R Z4095 u32 32),Z1372,Z1372⟩,Z2011,(R u117 Z2784 117)⟩,⟨⟨Z880,Z3841,Z880,Z880⟩,Z1488,Z2283,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2942 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3883,Z921,Z921⟩,Z1523,(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u112 Z3296 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z3971,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1659 1),(R Z2511 u53 53)⟩,⟨⟨Z554,Z3508,Z554,Z554⟩,⟨(R u121 Z1249 121),Z4044,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u117 Z1895 117),Z2665⟩,⟨⟨(R u71 Z729 71),Z3722,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,Z4120,Z1407,Z1407⟩,(R u121 Z2098 121),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3096,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z3910,Z950,Z950⟩,Z1553,Z2363⟩,⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z3987,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1707,Z2568⟩,⟨⟨(R Z602 u5 5),Z3566,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4062,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1941 70),(R Z2697 u100 100)⟩,⟨⟨(R u1 Z795 1),Z3767,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1423,Z4147,Z1423,Z1423⟩,(R (R Z2164 u108 108) u122 122),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3181 u58 58) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z987,Z3928,Z987,Z987⟩,Z1576,Z2399⟩,⟨⟨Z454,Z3372,Z454,Z454⟩,⟨(R u71 Z1155 71),Z4007,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1752,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3596,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1328,(R Z4080 u107 107),Z1328,Z1328⟩,Z1979,Z2765⟩,⟨⟨Z847,Z3824,Z847,Z847⟩,Z1465,(R u44 Z2231 44),Z2886⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3237 u59 59),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z3950,Z1035,Z1035⟩,Z1625,(R u112 Z2471 112)⟩,⟨⟨Z490,Z3413,Z490,Z490⟩,⟨Z1202,Z4025,Z1202,Z1202⟩,(R u44 Z1817 44),Z2649⟩,⟨⟨(R u70 Z679 70),Z3654,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1377,(R Z4100 u32 32),Z1377,Z1377⟩,(R u112 Z2039 112),(R u117 Z2788 117)⟩,⟨⟨Z889,Z3860,Z889,Z889⟩,Z1500,Z2300,Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2911,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z3868,Z897,Z897⟩,Z1510,Z2306⟩,⟨⟨(R u71 Z308 71),Z3256,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u117 Z1045 117),(R Z3956 u100 100),(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1635,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z506,Z3441,Z506,Z506⟩,⟨Z1214,Z4031,Z1214,Z1214⟩,Z1863,Z2654⟩,⟨⟨(R u7 Z701 7),Z3675,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1385,(R Z4106 u100 100),Z1385,Z1385⟩,Z2064,Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3027 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z3898,Z929,Z929⟩,Z1530,Z2339⟩,⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z3976,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R Z576 u108 108),Z3515,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1258 121),Z4049,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1915 6),Z2677⟩,⟨⟨Z768,Z3735,Z768,Z768⟩,⟨Z1412,(R Z4126 u107 107),Z1412,Z1412⟩,Z2117,(R u117 Z2835 117)⟩⟩,⟨⟨⟨Z162,(R (R Z3104 u108 108) u122 122),Z162,Z162⟩,⟨Z962,(R Z3915 u100 100),Z962,Z962⟩,Z1563,(R u112 Z2369 112)⟩,⟨⟨Z424,Z3323,Z424,Z424⟩,⟨(R u7 Z1127 7),(R Z3992 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2580⟩,⟨⟨Z613,Z3574,Z613,Z613⟩,⟨Z1303,(R Z4067 u107 107),Z1303,Z1303⟩,(R u70 Z1950 70),(R u117 Z2736 117)⟩,⟨⟨(R u1 Z811 1),Z3780,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1431,Z4154,Z1431,Z1431⟩,(R u44 Z2171 44),Z2860⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3205 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z996,Z3935,Z996,Z996⟩,Z1583,(R u112 Z2412 112)⟩,⟨⟨Z466,Z3380,Z466,Z466⟩,⟨Z1176,Z4012,Z1176,Z1176⟩,Z1784,Z2626⟩,⟨⟨(R u6 Z653 6),Z3606,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1346 u59 59),Z4087,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1997 71),Z2771⟩,⟨⟨Z866,Z3829,Z866,Z866⟩,(R Z1477 u125 125),(R u44 Z2239 44),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3876,Z903,Z903⟩,Z1514,Z2313⟩,⟨⟨(R u71 Z312 71),(R Z3260 u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),(R Z3960 u107 107),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R Z525 u107 107),Z3456,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1225 57),(R Z4035 u32 32),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u117 Z1881 117),Z2658⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,(R Z4111 u100 100),Z1395,Z1395⟩,(R u57 Z2074 57),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3040 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3903,Z937,Z937⟩,Z1534,(R u112 Z2356 112)⟩,⟨⟨(R u1 Z379 1),Z3305,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1685 65),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z580,Z3524,Z580,Z580⟩,⟨Z1269,(R Z4053 u107 107),Z1269,Z1269⟩,(R u6 Z1923 6),Z2684⟩,⟨⟨(R u112 Z775 112),Z3746,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1416,(R Z4131 u107 107),Z1416,Z1416⟩,(R u44 Z2128 44),Z2839⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3117 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,(R Z3919 u107 107),Z973,Z973⟩,Z1567,Z2380⟩,⟨⟨Z437,Z3333,Z437,Z437⟩,⟨(R u71 Z1142 71),(R Z3996 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1743 u100 100),(R Z2589 u122 122)⟩,⟨⟨Z622,Z3581,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4073,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1965 7),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u65 Z828 65),Z3787,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1453,Z4162,Z1453,Z1453⟩,Z2181,Z2875⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3210 u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3942,Z1001,Z1001⟩,Z1614,Z2424⟩,⟨⟨Z472,Z3386,Z472,Z472⟩,⟨Z1190,Z4017,Z1190,Z1190⟩,Z1800,Z2641⟩,⟨⟨(R u70 Z667 70),Z3613,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1369,(R Z4091 u32 32),Z1369,Z1369⟩,(R u71 Z2003 71),(R u117 Z2781 117)⟩,⟨⟨Z875,Z3837,Z875,Z875⟩,Z1481,(R (R u44 Z2249 44) u48 48),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2936 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3880,Z913,Z913⟩,Z1519,(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u112 Z3293 112),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z3966,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1650 1),(R u57 Z2497 57)⟩,⟨⟨(R u44 Z531 44),Z3500,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1234 57),Z4039,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1889,Z2662⟩,⟨⟨(R u71 Z723 71),Z3716,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1404,Z4116,Z1404,Z1404⟩,(R u57 Z2081 57),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3083,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3907,Z947,Z947⟩,Z1549,Z2360⟩,⟨⟨(R u65 Z399 65),(R u112 Z3309 112),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,Z1699,(R Z2563 u58 58)⟩,⟨⟨Z596,Z3550,Z596,Z596⟩,⟨Z1281,Z4059,Z1281,Z1281⟩,(R u70 Z1935 70),(R Z2694 u100 100)⟩,⟨⟨(R u112 Z784 112),Z3757,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1420,Z4137,Z1420,Z1420⟩,(R Z2142 u58 58),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3178,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3925,Z977,Z977⟩,Z1572,Z2395⟩,⟨⟨Z450,Z3341,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1747,Z2601⟩,⟨⟨Z633,Z3591,Z633,Z633⟩,⟨Z1322,(R Z4077 u32 32),Z1322,Z1322⟩,(R u7 Z1976 7),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u65 Z837 65),Z3816,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1459,Z4166,Z1459,Z1459⟩,(R u44 Z2225 44),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3233 u59 59) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3946,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1620,(R u112 Z2465 112)⟩,⟨⟨Z478,Z3408,Z478,Z478⟩,⟨Z1196,Z4021,Z1196,Z1196⟩,(R u44 Z1810 44),Z2646⟩,⟨⟨(R u70 Z674 70),Z3641,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1373,(R Z4096 u32 32),Z1373,Z1373⟩,Z2017,(R u117 Z2785 117)⟩,⟨⟨Z882,Z3854,Z882,Z882⟩,Z1490,Z2289,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2943 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z3884,Z924,Z924⟩,Z1525,(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3297,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z3972,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),(R u121 Z2516 121)⟩,⟨⟨Z555,Z3509,Z555,Z555⟩,⟨(R u121 Z1251 121),Z4045,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1900 u69 69),Z2666⟩,⟨⟨(R u71 Z730 71),Z3724,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1408,Z4121,Z1408,Z1408⟩,(R u121 Z2100 121),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3099 u108 108) u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3911,Z951,Z951⟩,(R Z1555 u32 32),Z2365⟩,⟨⟨(R u65 Z409 65),Z3318,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z3988,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1710,Z2570⟩,⟨⟨Z607,Z3568,Z607,Z607⟩,⟨(R Z1294 u58 58),Z4063,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1944 70),(R Z2698 u100 100)⟩,⟨⟨(R u1 Z798 1),Z3774,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1424,Z4149,Z1424,Z1424⟩,(R (R Z2166 u108 108) u122 122),Z2849⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3182 u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z989,Z3931,Z989,Z989⟩,Z1578,Z2401⟩,⟨⟨Z457,Z3373,Z457,Z457⟩,⟨(R u71 Z1156 71),Z4008,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1754,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3598,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1330,Z4081,Z1330,Z1330⟩,(R u71 Z1988 71),Z2766⟩,⟨⟨Z854,Z3825,Z854,Z854⟩,Z1466,(R u44 Z2232 44),Z2887⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3245,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u117 Z1037 117),Z3952,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1626,(R u112 Z2475 112)⟩,⟨⟨Z493,Z3415,Z493,Z493⟩,⟨Z1204,Z4026,Z1204,Z1204⟩,Z1822,Z2650⟩,⟨⟨Z682,Z3658,Z682,Z682⟩,⟨Z1378,(R Z4101 u32 32),Z1378,Z1378⟩,Z2040,Z2790⟩,⟨⟨Z892,Z3861,Z892,Z892⟩,(R Z1502 u32 32),Z2301,Z2907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2923 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3873,Z898,Z898⟩,Z1511,Z2307⟩,⟨⟨(R u71 Z309 71),Z3257,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1048 117),Z3957,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1636,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z512,Z3443,Z512,Z512⟩,⟨Z1216,Z4032,Z1216,Z1216⟩,(R (R Z1875 u5 5) u53 53),Z2655⟩,⟨⟨(R u7 Z703 7),Z3680,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,(R Z4107 u100 100),Z1389,Z1389⟩,(R u57 Z2067 57),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z3029 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3900,Z931,Z931⟩,Z1531,Z2346⟩,⟨⟨(R u1 Z373 1),(R u112 Z3302 112),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z3977,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1681 65),(R u121 Z2528 121)⟩,⟨⟨(R Z577 u108 108),Z3517,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1260 121),(R Z4050 u32 32),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1918 6),Z2678⟩,⟨⟨(R u112 Z769 112),Z3737,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1413,(R Z4128 u107 107),Z1413,Z1413⟩,Z2122,(R u117 Z2836 117)⟩⟩,⟨⟨⟨Z163,(R u57 Z3106 57),Z163,Z163⟩,⟨Z964,(R Z3916 u100 100),Z964,Z964⟩,Z1564,(R u112 Z2371 112)⟩,⟨⟨Z427,Z3325,Z427,Z427⟩,⟨(R u7 Z1129 7),Z3993,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,Z2583⟩,⟨⟨Z616,Z3575,Z616,Z616⟩,⟨Z1307,Z4068,Z1307,Z1307⟩,(R u70 Z1951 70),(R u117 Z2738 117)⟩,⟨⟨(R u65 Z821 65),Z3783,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1440,Z4155,Z1440,Z1440⟩,(R u44 Z2175 44),Z2862⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3206 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3936,Z998,Z998⟩,Z1584,(R u112 Z2416 112)⟩,⟨⟨Z468,Z3382,Z468,Z468⟩,⟨(R Z1184 u32 32),Z4013,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R (R Z1794 u100 100) u107 107),Z2627⟩,⟨⟨Z656,Z3608,Z656,Z656⟩,⟨(R Z1347 u59 59),Z4088,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1999 71),(R Z2776 u53 53)⟩,⟨⟨Z868,Z3830,Z868,Z868⟩,(R Z1478 u125 125),(R u44 Z2243 44),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3877,Z905,Z905⟩,Z1516,Z2315⟩,⟨⟨(R u71 Z313 71),(R Z3261 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z3961,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1644 1),Z2488⟩,⟨⟨(R Z526 u107 107),Z3488,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1226 57),(R Z4036 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,Z2659⟩,⟨⟨(R u71 Z717 71),Z3696,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1400 u32 32),(R Z4112 u100 100),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2076 57),Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3050 u107 107),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,Z3904,Z939,Z939⟩,Z1545,(R u112 Z2357 112)⟩,⟨⟨(R u1 Z386 1),(R u112 Z3306 112),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1687,Z2541⟩,⟨⟨Z583,Z3545,Z583,Z583⟩,⟨Z1274,Z4054,Z1274,Z1274⟩,(R u6 Z1924 6),Z2686⟩,⟨⟨Z777,Z3749,Z777,Z777⟩,⟨Z1417,Z4133,Z1417,Z1417⟩,(R u44 Z2130 44),Z2840⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3118 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z974,(R Z3920 u107 107),Z974,Z974⟩,Z1569,Z2382⟩,⟨⟨Z440,Z3335,Z440,Z440⟩,⟨(R u71 Z1144 71),Z3997,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1744,(R Z2591 u122 122)⟩,⟨⟨Z625,Z3582,Z625,Z625⟩,⟨(R Z1319 u122 122),Z4074,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1967 7),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3789,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1454,Z4163,Z1454,Z1454⟩,Z2183,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3211,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3943,Z1002,Z1002⟩,Z1616,(R Z2434 u107 107)⟩,⟨⟨Z473,Z3388,Z473,Z473⟩,⟨Z1191,Z4018,Z1191,Z1191⟩,(R u44 Z1801 44),Z2642⟩,⟨⟨(R u70 Z668 70),Z3620,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1370,(R (R Z4092 u32 32) u107 107),Z1370,Z1370⟩,(R u71 Z2004 71),(R u117 Z2782 117)⟩,⟨⟨Z876,Z3839,Z876,Z876⟩,Z1486,Z2276,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2937 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3881,Z916,Z916⟩,Z1520,(R Z2325 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3294,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z3967,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1653 1),(R u57 Z2502 57)⟩,⟨⟨(R u44 Z542 44),Z3501,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1235 57),Z4041,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u117 Z1890 117),Z2663⟩,⟨⟨(R u71 Z726 71),Z3718,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1405,Z4117,Z1405,Z1405⟩,(R u57 Z2083 57),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3085,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,Z3908,Z948,Z948⟩,Z1550,Z2361⟩,⟨⟨(R u65 Z402 65),(R u112 Z3310 112),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),Z3985,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1701,(R Z2565 u58 58)⟩,⟨⟨Z599,Z3563,Z599,Z599⟩,⟨(R Z1291 u58 58),Z4060,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1938 70),Z2695⟩,⟨⟨Z786,Z3763,Z786,Z786⟩,⟨Z1421,Z4138,Z1421,Z1421⟩,Z2150,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3179 u58 58) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3926,Z978,Z978⟩,Z1573,Z2396⟩,⟨⟨Z451,Z3351,Z451,Z451⟩,⟨(R u71 Z1152 71),Z4003,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1748,Z2607⟩,⟨⟨(R u6 Z635 6),Z3593,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1325,(R Z4078 u100 100),Z1325,Z1325⟩,(R u7 Z1977 7),Z2753⟩,⟨⟨Z840,Z3817,Z840,Z840⟩,⟨Z1460,Z4167,Z1460,Z1460⟩,(R u44 Z2226 44),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3234 u59 59) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1032,Z3948,Z1032,Z1032⟩,Z1621,(R u112 Z2469 112)⟩,⟨⟨Z480,Z3410,Z480,Z480⟩,⟨Z1198,(R Z4022 u107 107),Z1198,Z1198⟩,Z1812,Z2647⟩,⟨⟨(R u70 Z676 70),Z3644,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1374,(R Z4098 u32 32),Z1374,Z1374⟩,Z2023,(R u117 Z2786 117)⟩,⟨⟨Z884,Z3858,Z884,Z884⟩,Z1491,Z2297,Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2944 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3885,Z925,Z925⟩,Z1526,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u112 Z3298 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z3973,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z564,Z3510,Z564,Z564⟩,⟨(R u121 Z1252 121),Z4046,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1905,Z2667⟩,⟨⟨(R u71 Z732 71),Z3725,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1409,Z4122,Z1409,Z1409⟩,(R u121 Z2107 121),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3100 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3912,Z952,Z952⟩,(R Z1558 u32 32),(R u112 Z2366 112)⟩,⟨⟨(R u65 Z411 65),Z3319,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),(R Z3989 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1715,Z2571⟩,⟨⟨Z609,Z3569,Z609,Z609⟩,⟨(R Z1295 u58 58),(R Z4064 u32 32),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1946 70),(R Z2699 u100 100)⟩,⟨⟨(R u1 Z802 1),Z3775,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1425,Z4150,Z1425,Z1425⟩,(R (R Z2167 u108 108) u122 122),Z2850⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3183 u58 58),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z3932,Z990,Z990⟩,Z1579,(R Z2404 u48 48)⟩,⟨⟨Z459,Z3375,Z459,Z459⟩,⟨Z1158,Z4009,Z1158,Z1158⟩,Z1760,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3599,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1339,Z4083,Z1339,Z1339⟩,(R u71 Z1991 71),Z2767⟩,⟨⟨Z856,Z3826,Z856,Z856⟩,Z1468,(R u44 Z2233 44),Z2888⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3247,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u117 Z1039 117),(R Z3953 u32 32),(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1627,(R u112 Z2476 112)⟩,⟨⟨Z495,Z3417,Z495,Z495⟩,⟨Z1207,Z4028,Z1207,Z1207⟩,Z1852,Z2651⟩,⟨⟨Z686,Z3661,Z686,Z686⟩,⟨Z1379,(R Z4102 u100 100),Z1379,Z1379⟩,(R u112 Z2045 112),Z2791⟩,⟨⟨Z894,Z3862,Z894,Z894⟩,(R Z1505 u32 32),Z2302,Z2908⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470577 ok2470577)
