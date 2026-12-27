import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (lf 12819243183) (lf 16040845519) (lf 61030076801067)) (node (node (lf 18143619768329) (lf 3449251) (lf 18143619768329) (lf 18143619768329)) (lf 855784546461073558) (lf 52233044189259) (lf 140203907735759)) (node (node (lf 35736342749209) (lf 131953610063926) (lf 35736342749209) (lf 35736342749209)) (lf 69823216672815) (lf 140202699579551) (lf 206716306915384)) (node (lf 819750800968704162) (lf 15503909063) (lf 130307497435301) (lf 3547567))) (node (node (node (lf 148439304618014) (lf 3424599) (lf 148439304618014) (lf 148439304618014)) (lf 11215908654132681343016) (lf 6107586627) (lf 9224444023324234301610)) (node (node (lf 50029725442067) (lf 3441023) (lf 50029725442067) (lf 50029725442067)) (lf 66524279119897) (lf 122610245001371) (lf 62129856946281)) (node (node (lf 1335331) (lf 1867876) (lf 1335331) (lf 1335331)) (lf 17114325151) (lf 123710025212121) (lf 16846250203)) (node (lf 128105521160359) (lf 15637979273) (lf 13208364209366475784230) (lf 3178773))) (node (node (node (lf 14161240211) (lf 3391845) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 12617996332616565440534) (lf 132507057873069)) (node (node (lf 6241361941) (lf 100066832859176) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 14832844956) (lf 132507057856721)) (node (node (lf 29140078338083) (lf 126458467762266) (lf 29140078338083) (lf 29140078338083)) (lf 106115288670369) (lf 9445746397716005126304) (lf 141304358887615)) (node (lf 129204361715875) (lf 129207314800843) (lf 66528037642343) (lf 3162407))) (node (node (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (lf 12416622757) (lf 66526963769369) (lf 69826572574767)) (node (node (lf 4228112411) (lf 119858847760436) (lf 4228112411) (lf 4228112411)) (lf 12819194011) (lf 69825364418591) (lf 2007251)) (node (node (lf 56628003282983) (lf 128658296356966) (lf 56628003282983) (lf 56628003282983)) (lf 8338874188302428700867) (lf 15772475619) (lf 141303419248833)) (node (lf 15906250925) (lf 6376005711) (lf 136904835915945) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (lf 16040452267) (lf 62128917192781) (lf 13355929156955920744490)) (node (node (lf 119307280507029) (lf 3187075) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813337) (lf 12765570287955624935450) (lf 131407411994799)) (node (node (lf 53330676293657) (lf 117660629778496) (lf 53330676293657) (lf 53330676293657)) (lf 12953575607) (lf 1843297) (lf 141303956283609)) (node (lf 1035927981531652258) (lf 1035945575865442498) (lf 9003056068993060733092) (lf 3178765))) (node (node (node (lf 13825851550) (lf 3342681) (lf 13825851550) (lf 13825851550)) (lf 106114751783081) (lf 14430134419) (lf 62129722712165)) (node (node (lf 10671595675) (lf 98966247473176) (lf 10671595675) (lf 10671595675)) (lf 66524279021593) (lf 9224371956933029675162) (lf 62129856716849)) (node (node (lf 3422871587) (lf 2031736) (lf 3422871587) (lf 3422871587)) (lf 1581121) (lf 123710025179297) (lf 3113068)) (node (lf 8560118009301034123428) (lf 1044949476048404616) (lf 131407143526567) (lf 3211543))) (node (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (lf 1482931) (lf 122610110881943) (lf 131957302050988)) (node (node (lf 1286299) (lf 119858042454056) (lf 1286299) (lf 1286299)) (lf 136902151184537) (lf 53332690034767) (lf 9445818464107210014928)) (node (node (lf 55528894308389) (lf 139652607492186) (lf 55528894308389) (lf 55528894308389)) (lf 5033746499) (lf 6913040483) (lf 1153061709118423230)) (node (lf 1417261) (lf 128657491869899) (lf 62129454227497) (lf 3408169))) (node (node (node (lf 118208171548823) (lf 3441009) (lf 118208171548823) (lf 118208171548823)) (lf 34638307680295) (lf 136904298930391) (lf 69826438324271)) (node (node (lf 10805829787) (lf 128654940913716) (lf 10805829787) (lf 10805829787)) (lf 1581213) (lf 123710025195679) (lf 2056371)) (node (node (lf 10846928735012546469922) (lf 131957099724906) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 15369543875) (lf 15772442787) (lf 1157561459784024256)) (node (lf 1433647) (lf 6375989319) (lf 132506789388457) (lf 3359031)))) (node (node (node (node (lf 11342651529) (lf 3195211) (lf 11342651529) (lf 11342651529)) (lf 8781505959783715651750) (lf 16174948559) (lf 131407546245291)) (node (node (lf 119309428007061) (lf 3416479) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023607) (lf 122610379350219) (lf 140203773452463)) (node (node (lf 123708011454623) (lf 126456722931776) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372703) (lf 53332690018337) (lf 1153058410180968664)) (node (lf 57727649128487) (lf 13356277897) (lf 57731273482279) (lf 3293453))) (node (node (node (lf 3422724115) (lf 3195229) (lf 3422724115) (lf 3422724115)) (lf 132504104607917) (lf 1761367) (lf 7315742765)) (node (node (lf 10671579283) (lf 117657945423896) (lf 10671579283) (lf 10671579283)) (lf 136901614297269) (lf 1810525) (lf 13577312605488510795824)) (node (node (lf 15235063971) (lf 125358687682646) (lf 15235063971) (lf 15235063971)) (lf 1441187619047669792) (lf 123709890961617) (lf 2089087)) (node (lf 8560118009301034107016) (lf 1663051) (lf 1071984270166999206) (lf 3195163))) (node (node (node (lf 98966516703378) (lf 3211625) (lf 98966516703378) (lf 98966516703378)) (lf 12282388627) (lf 999917878962176150) (lf 62129856929895)) (node (node (lf 14832378013) (lf 128654135607336) (lf 14832378013) (lf 14832378013)) (lf 9150449853405433594008) (lf 53332690001951) (lf 9445818464106941382832)) (node (node (lf 125905692565667) (lf 131956428636256) (lf 125905692565667) (lf 125905692565667)) (lf 13624713411) (lf 6913024067) (lf 141304358969569)) (node (lf 7315267629) (lf 7315497035) (lf 132506789404901) (lf 3162411))) (node (node (node (lf 118209782210711) (lf 3359091) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835849238) (lf 136903762043033) (lf 110621361578709332567638062)) (node (node (lf 10671579287) (lf 105565330604086) (lf 10671579287) (lf 10671579287)) (lf 12953493661) (lf 140202833862863) (lf 1126034062429536434)) (node (node (lf 127004935774371) (lf 139654083887216) (lf 127004935774371) (lf 127004935774371)) (lf 56630687948871) (lf 13134568226422340206660) (lf 3219847)) (node (lf 7449485359) (lf 14027448519) (lf 16712081641) (lf 3277119)))) (node (node (node (node (lf 147339658756124) (lf 3211601) (lf 147339658756124) (lf 147339658756124)) (lf 35737416605737) (lf 1728595) (lf 129207851638955)) (node (node (lf 7969822186296669536392) (lf 3539325) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 121510733439131) (lf 9372026984762365821102)) (node (node (lf 864779649745649816) (lf 139650862661696) (lf 864779649745649816) (lf 864779649745649816)) (lf 12819292335) (lf 12986944728738600517664) (lf 1153058409375531192)) (node (lf 89464347826477860678582280) (lf 14564253833) (lf 13208364209916567371846) (lf 3244303))) (node (node (node (lf 10403094675) (lf 3408225) (lf 10403094675) (lf 10403094675)) (lf 1080969475564880044) (lf 12617996333166656897094) (lf 7315693645)) (node (node (lf 1286173) (lf 126454038577176) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 6510321741) (lf 141303419363561)) (node (node (lf 15235113123) (lf 136353804124246) (lf 15235113123) (lf 15235113123)) (lf 141300197744801) (lf 141302345375905) (lf 210015244501054)) (node (lf 11611234467) (lf 12175256455500821782594) (lf 1908841) (lf 3211553))) (node (node (node (lf 47832446984211) (lf 3457387) (lf 47832446984211) (lf 47832446984211)) (lf 1387139475112869924) (lf 1777753) (lf 69826572574823)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (lf 1564827) (lf 52232909938719) (lf 679987)) (node (node (lf 1026915284316102818) (lf 128658162139236) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14161600707) (lf 15504023779) (lf 141304358772929)) (node (lf 1417387) (lf 7315628109) (lf 136905372803303) (lf 3211569))) (node (node (node (lf 963870386419859607) (lf 3252619) (lf 963870386419859607) (lf 963870386419859607)) (lf 855785096552530086) (lf 16711884953) (lf 132507192090799)) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (lf 35738356211743) (lf 122610245099679) (lf 136355885383860)) (node (lf 100617059360931) (lf 14430036163) (lf 13134568226422339960868) (lf 3350935)) (node (lf 7449468967) (lf 14966972619) (lf 9150666052579048063144) (lf 3440961))))) (node (node (node (node (node (lf 141841429446674) (lf 3178821) (lf 141841429446674) (lf 141841429446674)) (lf 16040468655) (lf 8781650092566125297862) (lf 13355938164705535475786)) (node (node (lf 48930482233367) (lf 3473785) (lf 48930482233367) (lf 48930482233367)) (lf 1515577) (lf 52232909905995) (lf 140203907735727)) (node (node (lf 53328528793625) (lf 136351656640566) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672799) (lf 8265145767599913156766) (lf 1693419987324829752)) (node (lf 1035923583082487970) (lf 127007486173379) (lf 9003074085041039229124) (lf 3383707))) (node (node (node (lf 1433759) (lf 3490135) (lf 1433759) (lf 1433759)) (lf 11216124826914795126824) (lf 6107586579) (lf 9224435015574619766954)) (node (node (lf 50029859659795) (lf 3506559) (lf 50029859659795) (lf 50029859659795)) (lf 35737953443865) (lf 120410684874907) (lf 62129856946257)) (node (node (lf 2617548835) (lf 1884262) (lf 2617548835) (lf 2617548835)) (lf 140200551833775) (lf 123710025212113) (lf 2056427)) (node (lf 97318121808009) (lf 15638143185) (lf 128108608643239) (lf 3195157))) (node (node (node (lf 7748434236364146507923) (lf 3424613) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405347) (lf 119311441748167) (lf 130307900350637)) (node (node (lf 10478164982626875818004) (lf 105564391079976) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 136901614280857) (lf 15034196124) (lf 141303419347153)) (node (node (lf 55528894275619) (lf 128657491050586) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933327044768) (lf 9445746397715736690848) (lf 141304358756543)) (node (lf 15772016811) (lf 129207314768067) (lf 62129454243881) (lf 3227943))) (node (node (node (lf 100615582834835) (lf 3309935) (lf 100615582834835) (lf 100615582834835)) (lf 16443187381) (lf 1549291054346977304) (lf 69826438324327)) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (lf 1126004372394033306) (lf 123710025195735) (lf 2007219)) (node (node (lf 56628540153895) (lf 131956831289446) (lf 56628540153895) (lf 56628540153895)) (lf 1613893) (lf 15504007363) (lf 1157564758855909568)) (node (lf 1417381) (lf 7449747535) (lf 15638257833) (lf 3424565)))) (node (node (node (node (lf 13020446866) (lf 3227975) (lf 13020446866) (lf 13020446866)) (lf 12819226791) (lf 1513262256791076940) (lf 13355938164155175485482)) (node (node (lf 101715631349911) (lf 3219847) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136309) (lf 12765561280206010400794) (lf 140203773485263)) (node (node (lf 10625756950164884652056) (lf 119859653066816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 12953575583) (lf 53332690051161) (lf 141303956283577)) (node (lf 1384489) (lf 14027382981) (lf 9003074083391570215076) (lf 3195149))) (node (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 14698569923) (lf 7584194667)) (node (node (lf 120407194837147) (lf 100065759117336) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 9224371956933029609626) (lf 62129454063665)) (node (node (lf 6644097059) (lf 2080894) (lf 6644097059) (lf 6644097059)) (lf 35738356228145) (lf 141302345490641) (lf 3113052)) (node (lf 8560081976655523119240) (lf 1044953874094915720) (lf 127008828350631) (lf 3277079))) (node (node (node (lf 1243008891927830546) (lf 3408231) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12148170915) (lf 122609976631447) (lf 130307833233580)) (node (node (lf 14832345243) (lf 123156577386536) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 69825498701915) (lf 9445818464107210014896)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 5570617411) (lf 7181475939) (lf 1153061708313116862)) (node (lf 3288703019) (lf 128657491845314) (lf 66527500738601) (lf 3424553))) (node (node (node (lf 118209782161559) (lf 3457393) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579666835947558) (lf 123709622509721) (lf 69826438291535)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 1482925) (lf 123710025162959) (lf 1859795)) (node (node (lf 10847144907794660253730) (lf 136355146301546) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 15302435010) (lf 8634112179769926238370) (lf 3162371)) (node (lf 3288719403) (lf 7449731143) (lf 16712016101) (lf 3408183)))) (node (node (node (node (lf 11275534473) (lf 3260747) (lf 11275534473) (lf 11275534473)) (lf 1450033) (lf 132506252353743) (lf 130307900334251)) (node (node (lf 101715631349897) (lf 3441021) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136297) (lf 138003676373211) (lf 9372026984762366017742)) (node (node (lf 123705863938201) (lf 128655746220096) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117047) (lf 53332555800609) (lf 1153058410180968632)) (node (lf 57727649128485) (lf 14564335815) (lf 61029942616103) (lf 3326221))) (node (node (node (lf 5570207763) (lf 3277149) (lf 5570207763) (lf 5570207763)) (lf 132504104607913) (lf 52232775721043) (lf 7584194661)) (node (node (lf 14698143899) (lf 119856968712216) (lf 14698143899) (lf 14698143899)) (lf 106115288719529) (lf 6510321755) (lf 13577312605488242360368)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 11806208975238511067168) (lf 141302345474265) (lf 69826438225983)) (node (lf 1400875) (lf 58829979623499) (lf 1044962122311188646) (lf 3277083))) (node (node (node (lf 98966516727957) (lf 3359083) (lf 98966516727957) (lf 98966516727957)) (lf 1466531) (lf 972895731106496662) (lf 69826572574827)) (node (node (lf 1286293) (lf 131952670539816) (lf 1286293) (lf 1286293)) (lf 9150449853405299277976) (lf 69825498701903) (lf 9445818463007429755056)) (node (node (lf 125906229436579) (lf 136354475212896) (lf 125906229436579) (lf 125906229436579)) (lf 14161584323) (lf 6913024035) (lf 141304358969537)) (node (lf 7315234853) (lf 5436448837) (lf 136904835916005) (lf 3195179))) (node (node (node (lf 819742003801809042) (lf 3391859) (lf 819742003801809042) (lf 819742003801809042)) (lf 105015777091751) (lf 16711950553) (lf 132507192090855)) (node (node (lf 12819095707) (lf 1490998) (lf 12819095707) (lf 12819095707)) (lf 105565197271196) (lf 140202833862815) (lf 16712114405)) (node (node (lf 100617059377319) (lf 139654620758136) (lf 100617059377319) (lf 100617059377319)) (lf 1468220762757849154) (lf 13134568226422340206628) (lf 3227907)) (node (lf 3154468903) (lf 14966989007) (lf 136905372803241) (lf 3350935)))) (node (node (node (node (lf 1417373) (lf 3342673) (lf 1417373) (lf 1417373)) (lf 62125695672361) (lf 6107619411) (lf 9224444023324234498250)) (node (node (lf 7969822190145161576584) (lf 3359103) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023605) (lf 121510733373595) (lf 9372026984762097385646)) (node (node (lf 1008911880453079196) (lf 1753174) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12819292319) (lf 12986944728738600452128) (lf 17114816747)) (node (lf 89464347826477860678565896) (lf 14564335813) (lf 13208364209916567371814) (lf 3260687))) (node (node (node (lf 14161191059) (lf 3490145) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 12617996333166656897046) (lf 7315693613)) (node (node (lf 1946378261) (lf 128653061865496) (lf 1946378261) (lf 1946378261)) (lf 136901614297257) (lf 6510321693) (lf 132507192074449)) (node (node (lf 8338730055520019054755) (lf 139652339056726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953526449) (lf 9445746397716005191888) (lf 1720444884026638398)) (node (lf 129204227498147) (lf 12175328513094859710530) (lf 62129454243941) (lf 3178789))) (node (node (node (lf 47832447049751) (lf 3195245) (lf 47832447049751) (lf 47832447049751)) (lf 1387139475112869908) (lf 66526963769431) (lf 62129856897103)) (node (node (lf 2214846487) (lf 105565196386356) (lf 2214846487) (lf 2214846487)) (lf 1466523) (lf 69825364451407) (lf 203416228479026)) (node (node (lf 1026919682631049378) (lf 131956697071716) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 15235342531) (lf 15772459235) (lf 141303956250849)) (node (lf 15906218155) (lf 1695823) (lf 16175145191) (lf 3244337))) (node (node (node (lf 963870386419851410) (lf 3375481) (lf 963870386419851410) (lf 963870386419851410)) (lf 855785096552530070) (lf 1117015867454570648) (lf 140203907735783)) (node (node (lf 14966841503) (lf 125356540198966) (lf 14966841503) (lf 14966841503)) (lf 69823350956087) (lf 140202699612367) (lf 2039929)) (node (lf 127005338427555) (lf 15503777987) (lf 128108474425541) (lf 3416479)) (node (lf 7449600047) (lf 16040714443) (lf 1925227) (lf 3473729))))) (node (node (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 1712209) (lf 13355938164705535475754)) (node (node (lf 48930482233365) (lf 3506553) (lf 48930482233365) (lf 48930482233365)) (lf 35737953558581) (lf 12765570287955625001034) (lf 140203773485287)) (node (node (lf 53330676293663) (lf 139650191573046) (lf 53330676293663) (lf 53330676293663)) (lf 11732417495893667069982) (lf 9371954918371161129118) (lf 1693419987324829752)) (node (lf 1035927981128999074) (lf 127008023044291) (lf 9003074085041039229092) (lf 3178761))) (node (node (node (lf 1695903) (lf 3178841) (lf 1695903) (lf 1695903)) (lf 11216124835161333678124) (lf 14698602707) (lf 9224444022773874507946)) (node (node (lf 1270031589472165906) (lf 3539327) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 66524816023593) (lf 9224371956933029675210) (lf 62129856946225)) (node (node (lf 6644080675) (lf 1917034) (lf 6644080675) (lf 6644080675)) (lf 140200551833759) (lf 141302345490653) (lf 2056411)) (node (lf 101716168319113) (lf 1044953874766020804) (lf 131407277777063) (lf 3227925))) (node (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 119311441748119) (lf 132507057823917)) (node (node (lf 10805813403) (lf 1376296) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 1826911) (lf 141303419347121)) (node (node (lf 29140078370853) (lf 131956025983066) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 9445746396616225063072) (lf 1153061709118554334)) (node (lf 15771984035) (lf 119860593516738) (lf 66527500754985) (lf 3309863))) (node (node (node (lf 118207768879251) (lf 3375473) (lf 118207768879251) (lf 118207768879251)) (lf 9002839869819446395028) (lf 1549304248486510616) (lf 61030076833871)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (lf 1581237) (lf 123710025195727) (lf 2056419)) (node (node (lf 56628540137507) (lf 136354877866086) (lf 56628540137507) (lf 56628540137507)) (lf 55530505150531) (lf 15504007331) (lf 1157564758855778496)) (node (lf 15906218149) (lf 5302214727) (lf 136905372803301) (lf 3473717)))) (node (node (node (node (lf 17716936713) (lf 3342663) (lf 17716936713) (lf 17716936713)) (lf 16040452263) (lf 1513271052884099148) (lf 138004750246123)) (node (node (lf 101715094462601) (lf 3375485) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558569) (lf 12765570287405265141786) (lf 140203773485231)) (node (node (lf 106113677910169) (lf 123158187999296) (lf 106113677910169) (lf 106113677910169)) (lf 17114341567) (lf 53332690051153) (lf 141303956185273)) (node (lf 26940786663461) (lf 14564253893) (lf 9003074085041038983332) (lf 3244301))) (node (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 14698569875) (lf 7315742821)) (node (node (lf 10537361555) (lf 105563317338136) (lf 10537361555) (lf 10537361555)) (lf 101717107974313) (lf 9224362949183415074970) (lf 13577312605488510992464)) (node (node (lf 11208532131) (lf 119861129461846) (lf 11208532131) (lf 11208532131)) (lf 35738356228129) (lf 123710025113761) (lf 25502253148)) (node (lf 8560118005452542083208) (lf 1044953874766020744) (lf 131407143297191) (lf 3424537))) (node (node (node (lf 86321931657363) (lf 3424615) (lf 86321931657363) (lf 86321931657363)) (lf 1499315) (lf 122609976533143) (lf 131957302001836)) (node (node (lf 10805813397) (lf 125355600674856) (lf 10805813397) (lf 10805813397)) (lf 7084382990303170461848) (lf 53332690001999) (lf 8892402629997261095088)) (node (node (lf 10773348923201055662114) (lf 126458870415456) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 6644392003) (lf 6778806307) (lf 1148555359906676926)) (node (lf 3020251173) (lf 5436448843) (lf 66528037642281) (lf 3457321))) (node (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579666835947542) (lf 16711885015) (lf 69826438291503)) (node (node (lf 12819112095) (lf 136351522422836) (lf 12819112095) (lf 12819112095)) (lf 1482909) (lf 140202833862871) (lf 1859763)) (node (node (lf 96218610196643) (lf 139653681234026) (lf 96218610196643) (lf 96218610196643)) (lf 1630279) (lf 1876069) (lf 3187075)) (node (lf 3288719399) (lf 7449862223) (lf 136904835899561) (lf 3424567)))) (node (node (node (node (lf 368669) (lf 3342667) (lf 368669) (lf 368669)) (lf 35737416622121) (lf 16175079633) (lf 130307900137643)) (node (node (lf 6789122479188201341064) (lf 3473789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 122610379350171) (lf 9372026984762366017710)) (node (node (lf 123708011454621) (lf 131954281152576) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117039) (lf 53332555735073) (lf 1153058410180837560)) (node (lf 89464347826477860678582308) (lf 14027382921) (lf 61029808365607) (lf 3162383))) (node (node (node (lf 3422773267) (lf 3318163) (lf 3422773267) (lf 3422773267)) (lf 864788446912544936) (lf 52232775721031) (lf 7584194637)) (node (node (lf 14698111123) (lf 123155503644696) (lf 14698111123) (lf 14698111123)) (lf 106115288719513) (lf 6241869901) (lf 13577312604388730732592)) (node (node (lf 12013854883) (lf 128657222615126) (lf 12013854883) (lf 12013854883)) (lf 1441187618644951072) (lf 141302345474257) (lf 210015244632158)) (node (lf 1342097980676988962) (lf 58829979639883) (lf 1071984270166769830) (lf 3522845))) (node (node (node (lf 1237015) (lf 3391851) (lf 1237015) (lf 1237015)) (lf 1466515) (lf 999917878962077846) (lf 62129856929871)) (node (node (lf 14832345237) (lf 136350717116456) (lf 14832345237) (lf 14832345237)) (lf 1564851) (lf 69825498701855) (lf 811091)) (node (node (lf 125906229469349) (lf 139653010145376) (lf 125906229469349) (lf 125906229469349)) (lf 15235326147) (lf 7181459523) (lf 141304358904033)) (node (lf 11879686315) (lf 6241787981) (lf 15638257893) (lf 3309867))) (node (node (node (lf 963857191877664914) (lf 3424627) (lf 963857191877664914) (lf 963857191877664914)) (lf 101717107859607) (lf 15101272217) (lf 140203907735787)) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 122610245099727) (lf 16712114357)) (node (lf 127005338443943) (lf 1468229558850871362) (lf 13134550210374361710628) (lf 3260675)) (node (lf 4228243499) (lf 16040730831) (lf 16175145129) (lf 3375425)))) (node (node (node (node (lf 1409180) (lf 3359063) (lf 1409180) (lf 1409180)) (lf 62126769446957) (lf 5839151171) (lf 9224444023324234498218)) (node (node (lf 7969822190145161560200) (lf 3383707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 122610245066955) (lf 9372022478413690945710)) (node (node (lf 1008911880453079192) (lf 1785946) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 17114325175) (lf 12986944728738332016672) (lf 17114816731)) (node (lf 101716168335525) (lf 15638077637) (lf 13208337187768711561254) (lf 3293455))) (node (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 12617969311018801217558) (lf 110016382146554406048989228)) (node (node (lf 6241361947) (lf 136349643374616) (lf 6241361947) (lf 6241361947)) (lf 136901614297241) (lf 12839366271999406604316) (lf 141303419363537)) (node (node (lf 1351717) (lf 123159932829786) (lf 1351717) (lf 1351717)) (lf 17248559289) (lf 8302034753247350751392) (lf 141304358985919)) (node (lf 15772000427) (lf 120410416439491) (lf 66527500755045) (lf 3227941))) (node (node (node (lf 10256632915856673923090) (lf 3309933) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11363446580124630417428) (lf 53332287348761) (lf 62129856897071)) (node (node (lf 4228128799) (lf 1474612) (lf 4228128799) (lf 4228128799)) (lf 1400987) (lf 69825364451359) (lf 2056437)) (node (node (lf 1026919682631073957) (lf 136354743648356) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14161633475) (lf 15369789635) (lf 141303956250817)) (node (lf 11879686309) (lf 5436465227) (lf 132506789404841) (lf 3309873))) (node (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 1794139) (lf 132507192058063)) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956079) (lf 140202699612319) (lf 206716307046488)) (node (lf 127005875298467) (lf 14430101703) (lf 134705812644037) (lf 3449251)) (node (lf 11879702699) (lf 14966972615) (lf 59930565173323) (lf 3506497))))) (node (node (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 62128917192783) (lf 13355938164705535279146)) (node (node (lf 84628054252200188107210760) (lf 3539321) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772813353) (lf 12765570287955625000986) (lf 131407411994831)) (node (node (lf 53330676293661) (lf 1572928) (lf 53330676293661) (lf 53330676293661)) (lf 11732696719070564040734) (lf 9371954918370892693662) (lf 141303956283625)) (node (lf 1035927981531660455) (lf 127008023109831) (lf 8707908163813707907236) (lf 3211529))) (node (node (node (lf 1695919) (lf 3211609) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 14430134467) (lf 1941613)) (node (node (lf 1270064574955216914) (lf 92369177608216) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 66524816023577) (lf 8191345281055680184474) (lf 62129856913457)) (node (node (lf 2886000675) (lf 1966192) (lf 2886000675) (lf 2886000675)) (lf 9371810785588483047582) (lf 123710025179345) (lf 25502253148)) (node (lf 101716705222793) (lf 972891882010476680) (lf 131407143526599) (lf 3277077))) (node (node (node (lf 29138736029715) (lf 3539301) (lf 29138736029715) (lf 29138736029715)) (lf 12282405043) (lf 122610110881991) (lf 131957302051044)) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 53332690034775) (lf 141303419314385)) (node (node (lf 55528357437477) (lf 136354072559706) (lf 55528357437477) (lf 55528357437477)) (lf 5033730115) (lf 1859683) (lf 1153061709118554302)) (node (lf 1053937981860438178) (lf 128656686538946) (lf 66528037642341) (lf 3375401))) (node (node (node (lf 100615985504407) (lf 3408241) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 15101272279) (lf 69826438324303)) (node (node (lf 6375858207) (lf 126455917625396) (lf 6375858207) (lf 6375858207)) (lf 1581229) (lf 140202833862875) (lf 2056403)) (node (node (lf 56628540203047) (lf 139653412798566) (lf 56628540203047) (lf 56628540203047)) (lf 178125984538690) (lf 15772442819) (lf 1157564758318907584)) (node (lf 1941677) (lf 7449731147) (lf 16175145189) (lf 3522869)))) (node (node (node (node (lf 17717067785) (lf 3162443) (lf 17717067785) (lf 17717067785)) (lf 16040583343) (lf 15101206735) (lf 131407546245323)) (node (node (lf 119309428007063) (lf 3391869) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558553) (lf 122610379350227) (lf 140203773452495)) (node (node (lf 123705863954585) (lf 125357211287616) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372719) (lf 53332690051105) (lf 141303956054201)) (node (lf 31338833174565) (lf 15637995717) (lf 1892455) (lf 3260685))) (node (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (lf 132503030833321) (lf 981902380672499858) (lf 7315742797)) (node (node (lf 14698127515) (lf 1245208) (lf 14698127515) (lf 14698127515)) (lf 101717107974297) (lf 9224371956382669815962) (lf 13577312605488510992432)) (node (node (lf 11476967587) (lf 123159664394326) (lf 11476967587) (lf 11476967587)) (lf 1441187619047669808) (lf 141302345490593) (lf 25502253148)) (node (lf 8560118009301034123400) (lf 1044953874766004360) (lf 1071984270166999238) (lf 3162395))) (node (node (node (lf 85772108734610) (lf 3457383) (lf 85772108734610) (lf 85772108734610)) (lf 12282388643) (lf 999917878962176198) (lf 1957999)) (node (node (lf 1319069) (lf 126455112319016) (lf 1319069) (lf 1319069)) (lf 9150449853405433594024) (lf 69825498701911) (lf 9445818464107209818288)) (node (node (lf 125905424130211) (lf 128657893703776) (lf 125905424130211) (lf 125905424130211)) (lf 13356277955) (lf 7181492323) (lf 141304358969585)) (node (lf 3288703013) (lf 5167996997) (lf 13282196226605860028456) (lf 3522857))) (node (node (node (lf 118209782145171) (lf 3539313) (lf 118209782145171) (lf 118209782145171)) (lf 11437233557518980268054) (lf 14564384921) (lf 110620845065368920025317422)) (node (node (lf 14966595743) (lf 139650057355316) (lf 14966595743) (lf 14966595743)) (lf 12953493677) (lf 123710025162911) (lf 1728691)) (node (node (lf 100616656707747) (lf 136355548954736) (lf 100616656707747) (lf 100616656707747)) (lf 56630687883331) (lf 59930162520101) (lf 3195139)) (node (lf 4228259887) (lf 14027448523) (lf 15638241449) (lf 3506487)))) (node (node (node (node (lf 630829) (lf 3178833) (lf 630829) (lf 630829)) (lf 62126769446959) (lf 131956429430990) (lf 131407411765419)) (node (node (lf 7969714099905612644488) (lf 3506557) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 121510733439179) (lf 8855513644349823500462)) (node (node (lf 123708011454617) (lf 136352327729216) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117023) (lf 12986944728738600517712) (lf 1121530463204868280)) (node (lf 89464347826474012186542088) (lf 15638143175) (lf 61029808136231) (lf 3211535))) (node (node (node (lf 10134659219) (lf 3375457) (lf 10134659219) (lf 10134659219)) (lf 1080961229026328744) (lf 52232641470535) (lf 7584194605)) (node (node (lf 981871590655615122) (lf 125354526933016) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184567) (lf 6241869853) (lf 141303419363565)) (node (node (lf 15235080355) (lf 131955757547606) (lf 15235080355) (lf 15235080355)) (lf 17248559295) (lf 141302345474209) (lf 210015244632126)) (node (lf 11745468587) (lf 58829979607107) (lf 1071983720075411622) (lf 3178785))) (node (node (node (lf 47832447000599) (lf 3441003) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 999917328870719638) (lf 62129856929839)) (node (node (lf 1810589) (lf 139649252048936) (lf 1810589) (lf 1810589)) (lf 1564843) (lf 69825364451415) (lf 811059)) (node (node (lf 810742502202319010) (lf 126459138850916) (lf 810742502202319010) (lf 810742502202319010)) (lf 13624729795) (lf 7181459491) (lf 141304358904001)) (node (lf 11611234469) (lf 6241755205) (lf 128108608659625) (lf 3178801))) (node (node (node (lf 963870386017198226) (lf 3473779) (lf 963870386017198226) (lf 963870386017198226)) (lf 105015642742935) (lf 136904298930329) (lf 132507192090831)) (node (node (lf 12819095703) (lf 119858981978166) (lf 12819095703) (lf 12819095703)) (lf 35738356211759) (lf 140202699612375) (lf 16443547829)) (node (lf 127005875314855) (lf 13893165251) (lf 13134568224772871192612) (lf 3326211)) (node (lf 4228243495) (lf 13893198023) (lf 16712016041) (lf 3408193)))) (node (node (node (node (lf 647199) (lf 3408215) (lf 647199) (lf 647199)) (lf 62126769446953) (lf 5839151123) (lf 8781713157805590528170)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 122610245066907) (lf 1974385)) (node (node (lf 1008911880453062808) (lf 1835104) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 17114325167) (lf 12986944727638820388896) (lf 2089211)) (node (lf 101716705222823) (lf 15638143173) (lf 13208364209916567142438) (lf 3326223))) (node (node (node (lf 14161207443) (lf 3375461) (lf 14161207443) (lf 14161207443)) (lf 3557187619) (lf 12617996333166656798742) (lf 132507057873125)) (node (node (lf 6241394717) (lf 98967321215016) (lf 6241394717) (lf 6241394717)) (lf 136902151184565) (lf 123709890977949) (lf 141303419347177)) (node (node (lf 29139809902627) (lf 125358956118106) (lf 29139809902627) (lf 29139809902627)) (lf 17248559265) (lf 9445746397716005191840) (lf 141304358887647)) (node (lf 11745452195) (lf 129206509461699) (lf 57731273498665) (lf 3309861))) (node (node (node (lf 10256777031044749778962) (lf 3342701) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1387139475112755220) (lf 66526426882073) (lf 69826572574799)) (node (node (lf 6375612447) (lf 117659824472116) (lf 6375612447) (lf 6375612447)) (lf 12819259547) (lf 69825364418639) (lf 2007267)) (node (node (lf 1368103) (lf 139653278580836) (lf 1368103) (lf 1368103)) (lf 15235375299) (lf 15369789603) (lf 141303956119745)) (node (lf 1450157) (lf 5436465223) (lf 16712016103) (lf 3375413))) (node (node (node (lf 18143619768341) (lf 3424633) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 52233044189267) (lf 132507192058031)) (node (node (lf 1318945) (lf 128655075131446) (lf 1318945) (lf 1318945)) (lf 69823350956063) (lf 140202699579599) (lf 206716307046456)) (node (lf 127005875364007) (lf 15503843527) (lf 128108474179749) (lf 3482023)) (node (lf 11879702695) (lf 16040714439) (lf 61030076801099) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad25a2c5bb0ae12d0e356872d10cd210e44088428f5b22043d64b4186621fa41364b3f91261fb41364b3d800e00f456946198c320b8a59dc4250de12ce65068734966f2be439a4b35866e09e2599c55b16631c8c3784b2f8ba616c2435c86d10d52cb63148b2c885f0014004842e965b152c2b947998f320082595ca270df92ca605d80a4964f0c743a4483d8b721bf241dc83d10752c9631587269647001c05a8ad293c7278c3024b2194ba09623c1c4390f06207258fc5eb0e211dee3bd888f14ed2c7609981c69637196439a4aa3931a18cc55149f793ee223258cc72b02921f9e44c87e704b1219644e8864962f1a6c30d4b15913629a2589c727162329b439a4b0f95461bfa586ca270dfd226e44d87838f062bba585c51916131cac583ca2310712c16328854f0b312c0e11e825a960308f412c4aff829227ca57ec3810bbe11b41d64afb82c6166a3f6c8810fd92be64508af79102213257ac1c50c452bce2b0861a904701ac04d47ef904620f43f7456b800a001c2b54af1861a1d1a577c88d0e552bb60a4825e95d7087c0cc483780ae042421d881d0f0620dc28c4ae982121462573ca6510f52b9602b843a86bf0d7c1e24ae384921bc2570c21f0d5d2b7e329873495bb0b0438941038206147256dc9d10ae52b660be85b695af05f42d94ad5878e1292569c3c7095d2b462b586f08fff0cc43c0c7810ffd2b3e1e384ac959b198c2cc4acb899e1cd2564c71f0e8d2b1e553899b9336210a562c10905460cd2561c5bd0df92b06331859a957f06341974abd883a1db255dc2fb157309ac4fe87ec956f152c31485c70ae11dbe445876e937b26f40104ab586da10f2559c1cf06692ac602b826e955f08f41364aad8c1618141e883b894e7198c5394333820a0be419947898f120062555c17715312aa61508700954f18b43944aa590fa26d63bd888f0e511db63b689b4954721f4396c77b111e1cb24cec571133a210a519c721084a28ca337c0210cde1e7441a8862901f22244074aa186a20daa54fc2b3153b05dc0d74a9b8cfe05ec2d84a99856609e253ec38714f92a5e0048385152b16bc2d9867f03012a4e33f86d090a715642c444838e5a22343c1885310e2180c24186da95231a0c3a54a8f88ea150a546c37f0b5d2a2e14d870095131b4c10186c8950f21f44c54a8590fa1bf2541c16f04f92a06450877d0df929fe275837d08a929f633e85ae94f705f413e4a79898e146253bc4b10e5529d6008809894e70bec39b4a718ac216ba537c72714db282c4464a6b899e29a617d873894cf27fc21c482191022082532c89d10390c1601083050f3621843f8479f8e3e1d221f1c3e107c51de601087790f3d298e05a82e28f9f1e043e74a618cd61cd23e5c8810f95297e505883e94bb1cac52dc99b0fc529662a4859894af15242ce47cd86121f3252ac1770b61294e267873894a31a3c3a24a4f870216ba526c20b0051292e2ec871094930ac437a871487c70f8c39a4a4785d22916173801c8fc322443f04a4388ce1142520c38108a521064488840941f264c32c8a0e93fb27f439b4a3f8be21c4243fc6630b411fa63f487f5913a1fd23bec77d10fd1ebe44487ae947b0cc443f88810ff128ee44d87830fea0cc251cc73907da1cda51bc6e708a11ec644587b0946b197c39a47cd849a09ea3bfc77f0f9928ce27a83c1095d28c61bc8452945f17841638712945b17dc2368718945719ec3a34a298e02289e3958a2590fa288e448888e944321f42598a1f8ef6223c3954a1d88d21d7c3884a1b8702115250cc46d0e21285e2fb8a10942b13142284a1391361e0c43d87008fcf1e043f34a118dea0b0438b47e5908a1f92507c737141b21ec505c89d113528264fb887a940f13dc22b4a0589661caa3e1c8790f85280e15b871294030adc38a477180421e5c3b887b1014927fe41089fd9102228215fc2bf0eba1c4a405c8791015273e4e787e093f717644fcc75b0e211f7e11e828702c609742ce87df13ef227442449f581ae00724f9c5490ae501fe11e889b11421e0c3be87df0fea1fb412d833100fe09b20f5c1eb036927c62c289ef8c8a00724efc3ff13bd27b634883ff005127ae0e2862493d305c42f085b293cf1bd437849e58a9618b430149e3911a278644e885293bf083c01449dd8e9e1d124edc54b0c1527660df82e293af19444a647c7832a212444e87c693ab1bbc16d84a893a7157c37849d19082273e448887c909f21b442749cd82ca059c4d0c9a10005272e16b874c93930c84280874c938f02d425448458efe21124e2c05704d9270e0b1826a9383158437849bf8c3a079c00e49bd8f2e26ee00c89b98ee21e2a4dbc6510b3526d63b580029367159c1e186229363000c00c876b11121e224d7c26b10f626b644e87e893570f0427d84a493531bb44c849a78c661ca24d2c381089d0dde1bb89a3877a0d824d0c0210ede222c3cb499f8f2e00824cec72713371df4449499986aa0d4430d499782e216ca4cac06b08a5264e2e086fe932305dc2d9498f849a1bc24c6c5c70dfd262e14887009313170437e498791ce17044754985853623c24c1c8f113030a94460497f92461704493497d92f623c414d88d892f70a2c14888da92f325e44ae89650b7625ba4bcc97912ae17044ad49798b7a171c4b14977925225d648d845b123d) (q (ReplayFast.packedGroup 6 0x31c62ea8a4e98df0f644dd41478c76051a636c30f005131ae2128c4c98d3116c49d4c67924619644934c6581ce13344cf4833897a1ddc4194aa988c22aa2631c89710761462630c6f30bca280a62fc13f1361317621284711861316e475865911cd3166474865311d5315e2ed8a4e98ab2544329894e942b1fac44f826d0e72015450a4c5388f22c7a628c79b107e15ca627c24f04a2002a626c06b148311bc5204c4b870e00a2624c4190f35311e2368c0e988b19644884c4392b6194c4ac4c35859230d2620c479181d30fe23683ae837715a40dd8b7687a318141e8860a987b15642e885848af305242bc4c3b87f22d3261cc1e302ad30de33985ae986b11c438a4c3388461dca618c06b08a130be2aa8c2d88422002615cb390dfd30a62c4858303ca055a613c21f065d3096035827a9847087c5624c2182c62b0260fc3fb078930764ff873498371e044524c198bca161260bc5590ba616ba60ac6ed04f5304e02587750f4d30462ec8712981f177c3884c0d929624c4263893e98170b2438a43e5849e060a1bac3e506ea000c4064c09923e2474263891a980f106c21d4c05980a0a9414d88be980b230c14f88da9807300c149829f11b1300e45f828b118130066008c03127a135c4974c038996133c4964c0192aa24ec263894897ff254c259894697fb13fc5fdc50100512fe61f983fd07590d6e005835b08a52fde0e28b7a97eb102420389bc97e70e6c1cf86cc97e32894553443f80ae10fa5f7cbef11820aa44554bef852a0a4c4534bed8412083409d4beb82f616da5f4c1c5176a18725f3c5db0b5d2f96084851a9583153c5604be3929e12cc4a14bdd97ba2f864b6862d12bd2f7e328860297bb25b45eb895e97b72d3c5ecc62d0ae12f5e2a5857097ab2c8c4b4862d12b52f4e0118506910303e403a4877910221da5e6c5630b5d275e4eb894e973b17242e6895c97332e64460828f114d2e66151828d11552c8e315863312b122de4a58461116d2a5e4a584b3127d2276459805711ed2206440892f08be22d2448c3c50c49222e037827a9113075430e488188b6118445848798c66239243bc9531272117445e41d7825e075a43ac5cd0dfd21ce13281e302b121c62ef871690c30f0c1b0485b8bd61c5a0edc61b03b618920ebc1d702ad1fa63f4832e828f051c4f947e58b7e1f9241ac563152d20c63928b228fe707f45e640198fe60062001c7f30005008641a80208f1f21843c7477790c21dda3bac8610ee9204e43088128ee721e43b947bd90f21ef23d2c8790f4920b6445885a9057222c4184811911620423e9c88b0fa51e8e44587a28fa322243e847c191121f0236dc8810db5200644888728f6b2244416479b913a1e6a3cec89d1055030e40080c28db721d436d479b90e21b6a3c9c8770db5030e3da80c280431e74010478f8f36008200cc79300311e363c680188eef1e3c00c40038eee000a3bac77500051dce3b9800293d715a439189ea80ff0a2403f4b7b8e462dea59ec42d16792c8e2168b2294131524504487f8a9e21fa5bac5bb16e92dbe1278b6e96c30b2c5cc4b558de62d5257fc2b516c12b762df8afe95371bd456e4a8b8aca2a6a4f4c45b151526ae39089aa93ab15944f446e98dd227525c7c5eb171d27260eb8b9c83d71c7c4e441cb839607aa4d9c72113652d7e3928b5e97a317b45c64bcf8dc2113a55ac27104da057c36c8ab50b691dae2a485510aa6000c0a6876b11121eea5e6c1d504712f2e1268b729793042414c8330978f035c2614bc5870e16da5e1c3c10c352f06447889e95cb2b94457486d8c4a186c0de864c90b321b442c4bbf954a1c025dec01101392eee32485848fc722043f1485589ae24723cbc89110a91e2e5b5866700421e5c445878b0e5218c4317801897730da41b04bb78836246a5dac64100391e563ca8020976713b43a44bb183f607e41354baf8606135439c4bad8182096a5d5c88f10f91e4600c88350f212ea626b8ba7883610e25d2c0d50a792e8e3158728974312cc48e47ef847a015c144826f0fde10fa536cadf14da2c924dcc54912411f663c3876f8ede000a110c221003226e43ec4805911620125cfc36d087d031e01c80c700a12e76097815a9737004404a4b99802211e404d4b9789661c9a5cac057115d2e4e4da889e911f224444789a68b1b05942a9859a8b0f161c36f858c9723198c39a4b8f88da2e36379871697170da42c14b89898a113a5c3c4f70e99219637985ed0e2521264328848970b17dc38c4b83883624725c0c761082a1b425bfc6af16fb1ca4511886696f70b8c06489be96f30b9446e4b778e4218725bac5490cb2166a5b9c17704f12dc62e48ae096df05f4140481d86fe16ca3fac28f02122b9419887f510392db64498b6b89761caa56bc4e10e7127f62b28ad6909b27f44264b698636277a5b3c9cf04b12cd619e8b3496cb1d3c3884a098b7a1bfc504859c96c70994069804e96c30c44033827a96bf1c7c4a44add8be62b72439c8730db52d760a7858496b71a0c18f874696b308ac34186d096af11b451f4b558bca16323f2c1490fca2bfa5a9c0f708ad2d4625484ab06ba0f1a5a7c5490a9625823cac8890f291f963f28258969b0d441e347ab8e9a1d14186876880bb008402e879b10c21eaa5a5c31d05012d263168726968f189c39346b5843e) (ReplayFast.packedGroup 6 0xa9465a484d85f615242df8163109a166a6f8c149060537be5c987369bdb12cc5378deb899629a26f4c4290de1379e3b387109bcb02fc1984de38e72038c21d4de185062efa6efc72d103d377615e87169bb70b0c37a88709afb085c6be4dd98c6e087435743e584f60f9413f4dd786261d226eac5d30e25374e09982e29ba310ac3784dcf857611cc5e84dcd8cc20c0439b4dcb885a02d439284a89b930bf433687369b8f119c29e4dc585f627126e1c3c3094926462eb89909b83087c19a4dbf84ca00dc5b141a18502068413d4dbd8dfa27442ba45158a2a0cd26ddc101066136e65138ac29b6f18b42b94db58122014a6d9c4b50e5d36c644d8734933b18cc4ce4daf8fe20cc26d6c35506d536ae05a84ac9b5312b416e86229b4f027404d803700f536961a7836a9b470eb41c483ae9b4308cc3654d9f8be6367615d87129adb1c6c6b64d9b8c52180a6a2c27d1a8a09ea57ac72315e9366617582ed0039365e1298d9584aa002a6c9c5e1142136462168c338856002a3b8c421186502f6246848501c202f43b84bc190861f8c5e085749b1f17746c6c1750b61362e34883150e8d36263a98a2e947b15742af800a8a2314443958a398a1e142c51e4511912622643be87810e02144419841f18e6e28e406f81f1133d361e20a87610a8936162d885af06f605f4005485f8032217c31e4d838ade2f0255bc98d13a22ada409c3bb10261eca440c03f1101360611e828504d535fe377827904fa03dc03a4d7d843a26f26bdc6a5066933461438cd09af3135c39a4d778f020cd26bac1df047135ce31989f299770f8465d4c0f88e6303a6b8c07104f535be15d85f30e31341639185610d1234126b6c6850e8d1c162e587049ad703c403a4d6989ae2b7a6b3c5dd14a9359609481689ac712dc3954d6180e20a026afc04904bd357626f8a609a53060c1068d289ab3106c6ac4d5b8cc61cda6acc4d70875355e23a83a69aab0c745644d5389ae1ce26a8c41b098e10ea6a7c4a51a9b100430d4d4b8d1613ec3a640df81ba037c39c4d49840208e26a3c74d0d721d2269dc2b51a75351610581829a87087c5bf4d418e521fc651187f6860f1fc41834d3f954a1bfa69ec0e7060934ee03587cc9a6b2a944c941ed83ee07b2094c1291a6907b60f6832e9a7300b44d84ab58fda208455a4a3f8eb628fa69bc14504b134d609182589a6709640e7c1cf065d34c60ba85b499cb025c67284509a5f070c1714d2d8f7a0532695c3e90b31287e50f87f69a53081430e4d2783861892692c20f064d348e0e1831f05c5348617d823d050a228445287e30fda1e0412c8abf04d5016e11e828505f2016c1364c5f828a317a51eca3d0e01347e2f087169a3b01fc5344a5d94ba096a68dc20905c533560b18cd49a331d742f8871896cf06042db4303851608f45b386fe81cb0c0c13680e50e7115e631c85791a2f0f5c3934d158dce1d12689c71f0e99344630b82e29a1f0c5c3ac84f30e912cb62e48b2c9a1b0bd4685c4c50e99342608383309763085c5d886ae9a0f139c3a44d0583861872681c2fb04d5340614d8a2895b7172c0a48adb0dfd33fe10f8cfd8cb22dfa67dc75b19f317c467bc4730e2133d612d8cf38fc63372678c1490b92087c61b87f9065d33be04e809901d6046a1f8c3ab07e20eba676c5df0b612c1e583851e99d70c343a9874899d317dc38b4ce78f362232294c11f023214a4076874899cb03bc08d4ce38c860072670c1630aa209bc02c87728c97006c3254cdf8be20eba4d0c36f06e2268266ec8930e51336e20a83ac87130d3c1c44cd9882a151266bc4b10e5d3356425859a99a707641714cd1847a1f92093c1f3024e06d20aac6f702aa1612667c21f0b9a1aca666c297029230da59fc2fb047a2cfc3944ccb8b92152c329857119932dc464fc84110cd2cb62a58c9f165930de42187e30ae62f0636b8258879f0f3c1b34b7d993e15c25bac6e10dba27d425449b58ac230da406c63b0e5115362a6823f10010f4e31985490b7619641e98599136a212a1e9c63316fa0f4a3bcc2b104f10f4e32c8bc10e6a0fa439b8b7501ce16ec2a486330d5a1e543bc8817101a0f4c2b88845112a1c9c1ea850d08150f4e1f4834507a60dcc267840a998f26ec65e4b758cb216ec31981f703de2dd442486ae998b13fc347874c99871d645d94cc181e201ca65fc5630aca002a65ec3e91977039c4cf4cb984da07dc1374cb7808e090412d4c618eba31824dbc54f136d32d62e586fe9967136c5304cb18ce616c2657c2310d9d273e4e7825a8b8f171c4664cad824a0532655c6f3124132a63af8a00994f22343ce8484994b1724596c1491659328e27784eb0051328655b8a5f15bd327e4228792993b194c39b47858f2a1e140064197801a066c0cb81ed0449326e2a7880098e3156463849a588ce269264cc24f18e5325e31b8728960f2c1c3934c958c621ca2636c31118d9324e2128c9188de30c22aac5550ee5323e0228098991b11e442d4c8b8c6a1ab2644c6f30bd61612643ca5b04b532165118a148437086c31b86ae971b174c5c6485b8de6216a641c5df149d3206404837290e311e44384c7f88da26921f8c3f1082d31d663a84a498fb18fc2c14c7b885a0944378450587fa141263cc24f18ef15a43784c7581ea12b2639c17904f129c649a8a711265))) (q (q (ReplayFast.packedGroup 6 0xc6c0144f099c7216ca4c8c559132136d602180d31b693c1e1c285b69e0b034c0284f0381a6014a555ce4115553a9e2008ea69e031a2434380289dff19f433f80289dfb1b4436481e104693bee3de878c9d6f1404038832500462dbc2d68eb708ae10a40054ef982fe312c22b4ef78d560cd25c3c71d170d3bd600983ac9de706bc0d681dd04713bc638d868b0e9905662b1800a809f2d8c027801b02b13bbe2d8817f15193bb6347869100513ade5fe842708ad344e18e8d129a6713a475b41f38cf208ac36641f1824607cc0e681f098df0ad43e647bb96b61d1c340802885e305dc13e42ef85e20bbc00e4595895207b6057801c831b07b419782591a6606340f8c16b0f760532094c2fb0b2a154409441d18ff2224c450832f06621ca439581d103e202fc6374b578eba2d5a153c2bd0576004a14ac295115a0a444554295854e0a544784d399afe05bc0054129850a08f439b88a1113e22943f187ed14461e04135826d0e561ca4699825b025203041ec8d389dd7043c192806701f93ba60a78588966f198c59b8ac0838307040144ee78dce34543a380fb09e20c540144ee58baa2a32771c3b313793b8637386eb1dbf18740f3864c9dbb152c553862d13c53b6e37386eb0d1e1d341fe85b69db33b6446685c512ad3b662de85cb119d26be2e28163135e1bfa76bc5db0cfa3b561bf85b49da715242de857090470ae44114ed18536264a6dbc54b1b6d3b3e14c8cb69d9b1c8430d4ecb89f63b2627e80289d8f1d1c71c82809d8b25c417d89149d871d6c5ab4ec18f461ee275fc5df07520e9423c80129d7b113c22b846f00e5390613e85b31c8216c275dc6ed0b662f3475cc20d03011cee17d873a8f531e8c3d44eb7803a12fc05584a89d6b17842d84eb380de0a02758c14f17d93abe00380749d5b1a443a64eab8ba216c2754c5d50b613a9e1078ea581f600a2751c5f51c751f065118b968f771f043dd4de5910e1e0443e8a231bca1cba750c1170a853a7e34087449d3b17d43694e9b80220e9a74cc0f7008538067008e97834e004a74ac0f101ee0b8a749c06100153a4619087489d1f1b8c07c80fb04f53a360ea82348a5b14b408a8bb50d9d397e72f84ae9d1711a42274e8982fe16c2588cb1116913a1e07d86df0b6216bc1fe8a4c9d0b138439c80e308813a0e44f8e8194462a9a73fc31f00512136331884c8cdf282c3ce87390e6a12140fd83e70cdd39f637186df02f604ea73dcbd50e512f662a58bd89cf3079c0ad4e738be211cc1d24e69864200a2724c6f511b934461c08bce98e7339c39347078de61bd437186e10dba1b7c5e784511cde1c1c7248e631cce39a41fb8357075e34443a680f7149a38fc0148207040231cc0328011001604ec0ae81e51ce60f1a639cbcf06ae0fdc36e86e108a239bc38587070de61bd46398013198200140d484a902b639de00d84c29a231b743708bcf08a239bc7248e6906ae0fdc37187411cee008c0788d110d2d21e643c88ea9cef00a434683c69cdf1d2472087449c932f3c73b8e6f1c9139de5e78e7587ee0d5c1e24e738dba1b7c3a6861d01ee081c0144e6f995618cc4934e498dc21bcc37186dd1cde191c7398e751c9200a273ac45101ee03c43a6861105c539ce36e86df0d1a1d3410386249ce31a340144e6f995639a4735872f11262bdc1b686dd0dbe248c49385490b761664582864f0c362492736c5491cd92d162a48b449cdb16642df85bb11a539ae5d0891e98e700a400580730dc638fc6394e698dc21b747304e679cc239961f784169cc72a84730c4af094a397e06584c29cbb033c08d4a7582e609e208ec11b023a033453a4e5b8dc61b7c0e18b7a9cb3034c1794e578286096272ac2bb05c604cc0c14e5381f238e2728c3231c95393e27f8e4d8d161d12725c68d0e8d392627f8e4786fa2f3a722c36b0755390e3a886dd17661b8436e846909da11443a28bcf1c8303dc4ef4e3f864a0c8c0144e3d802206c271dc011035d38e610680289c6f01c42284dc597421c9a665c629199535ce1478dc497b717ec5ed488b8b7635ca34ac25111151a4e34980270d2933c614b8cf08feb11743fa4e358c662dfa59fc285167d2b6e14f8ada9b37152c6cd4d37852e34da1bac34906e92b362a78acc86b71bac1ad42bf8dea0afa0a3c5bf028d363e33f8d8e9a971c846a54d238e46348a629c6f318a52fae2b28bea96b71c7c5ad4af58ad22bd21e7c347079d330601e8cc0951b2a3401449ed8d1e27b452685b29ad700f46b54e33857a3232580c285160138c612986f09c5f096412f824100950976023825c9c5b09543784d77849a35da715c219065d36fe1238b631b7e00146a24e2989a628d2713c2fb1a3938962698a609c471c7c3784e2185f6360270fc24d166538761658ce89c37071430e4a07884a281a70ccccd19b9385e0b78278939f273c37f4e1585f20cc2685c2f51a161462709c10903df0cc419a81ef0445384633a871b0eae2bc2707c005025a2d8a706c00906d5382e1b583ae9c1308f4137431386262a626bbc31d04f121be3578d7710dd381e336873703ee37da61ac3810bb626d2500ca01186a01ca702c89b0e6d369666f8da50759380e2ef85ae9c03337c1c483ac9bff074419a4dfd89aa37ee17f87389bf31aa419a4df78a92166a3bcc2470ef137d6212898e9be7) (ReplayFast.packedGroup 6 0x24ac48d888310f60b544278a0b15963dc26a7c7210782353a6a6c72107823532622cc4512293ece0148fa900153ec638e874d17b212aa611c8af118a308c4834faf92523eb648d845f115d3eae33a874a9f531bbc7d3c17905013e963778bed1b213d467a889209f47186c10486229f2f05b409d4f6582e609e414082b91ec9266637189989e6726147994f51924e0f4c4914bd987f62d324ccc17f05010e864af896d17ba266c5a44339873e0e7429d42cf9ea210ac1aa82cf0afa3e5a16ac2d50cb2194c4b042d592c6198c4b442cf8e4a3d441d0842b17b20d44167833909620d8c2dc85f10bbe266416a4f9d89ca100a7a8c2cf06d615ec187c57f19110b565ea82f518650b3e167830f0afa1c94215835505a9266621587251f3a31a2187c2cf061e0e861aa835108561c94311820713320b8425780fb1ea10c3e39282cf08562f6419c83a1073e0e741aa834f06a20d8c1878fa294bf25744b5854b14bd3e8e215872518d13e865ea89211f3f15c44228841112a219c3578b4912d10c3e1878f9d863e13ec0144f9b837a188a634c2d9095d0c3e07d82f50b7231a4187802897b303ec5ec4f998af61bc27cbc72505ab0b543784f9589ee289c4ef8744944f13dc7a442cf867216e41b5857b0baa17bc2f382cf178e12fc00e8a271f271c9410381bd1f232ddc3118f8f87821a6a513c4b105ea36647c78af9144e300a7c7c3091f1b3e2c7c2cc0516192be64b9896b11aa25944b78af912051d0647f862b12010b3e19c836b0bde0e741c783a10af615f41cf8f85063a0c7c18683210e4a2f1c27384bf05aa1bc4216849700f6366416780510232150c3a0840300513e2e4b588d512ca25bc48b8f898c563e1e3288d429f0b13dc1cf838f1e913e0e25f801c9eff24944958d5b12453dee10787449ea3100401442ab848e0aaa665cc051732245a5f7cbd50e592f6601280f3169a12ba52fc95d133a25ba261c8cf1996255a187c201041e009c07d84c5061e141c29286cf19410c3e100820b041e131425882f50b72138c2db84c301aa03446198a5f17b22f5414185f50d9e02743b2830f17dd30ce4eb8727112622344218a0b17ba15c47a08736867330cc3908f510af6081c19c8f7f01f63dea7c0c36900153dfe61987210672370c4e3800a9edb240446989151a4223aa7b1c2910dfd3d76079800b085a12a27aac95d12e63d744b24af99ec22be46ad4c3386723d543928f6d18663de47b48f63001530ce39289c718663df639289c71ed212927aac725004e36445a68f549ef70da40058f7980520fe46d5c725085a36aa6fac7251be93dde4928ba3124d3dd622b844f08e233027b9c4e50051316662c88ee9ee325444a6894f11f23d844654f6f92da18ac4b84f6d804a2d347a74f6b9226356c4884f6986a2002a155c2ab10e53d9e3168bbe9ecb00f403a4f6388563d525b3c5e116cd3d860b189b69ea31c9455083391b223d524c2c98512060a1448b498592f626125eccf5117ba1ce4450877d0dfe2f627afc4fb1b221292634c4c509ea139463489770e7222843be86fd12513d761e9896e99a32e4c39c4be192be23bc48288d712ce2f846684e0d91421df4601433986721c94706855f0afe3d5c7ad8029016603ec2538b4d038a18742ea85e70d353d6e129820b1eb306fc09d4f57863e39a27aac2d9095927464af89d11ea93086466895712b223ec6ad8af91841332e4b18961199624427aac8d71be62462103c20f040e1872601cc030dfd3d4e3b086ce94bf297c4b94f51907e211450588830e721bfc4b94f4f81f603cc253c4a70dce12aa066c5b7026a1bc2028c099013603340284f4d8a9e166a7a5c9250a9e248a7a4c425089d3d1e38e84fb09553d162ba8bdb11d205244684bd992d62f644ae4f438c5a2b6a52fc96b12ba25946ad8a5f17b531a64b98c690dfa27464e88bdc9e83256433189569e7f1d5429d43398672179c7064f399e7224c279ac5650de10ce619c85eb1c192cee4b88963166e25a24ebcb4f12b2153c4ab43399c1a3cd417a85b9067213d41fc84e515ea17544eb43399c1a3cd417a85b916760e7c1c7839d0baa3cc41e0833913af25dc48d892712521bf443d8a0b12561cdc52989d69e632bd43498402967715f42af82530e4a2cea19cc53b0a7a0ce47984f3d9272133c4a94f3b92d2234c4ad896f11d6152c56d4c6992aa31a44b94a8195021ce279cc4cf12953286490892b124a249c65089289e6f246c457845d123d3cd679a857f0abe0c7412980270baa17bc0c382d7027526be11e89ae9e6b13ec39282d9154212aa799c8ed11b223ac47488e512f62ada798c0090dcb0dac2f587628c4303c401e807a8c3f1884372861e97d31c8c5f44ea18ec23a826e1c7210856370a4e3c42d138d3cbe11985dd035d2a3e20a8a8e9e4f1a147934f2d94462e8a795c5590b5e16dc2eb81809e5315843428a4e9e4f1c6c3a64f258ab2175c2d84f2395420ea2790c5af03d6312a78fc7570e8d3b962ac8ee49e3b32943148cc89e3703d41268f0785c607640e34beb8a0213fc78c817f17d61bb41278f0697d705fc1408f11089a2faa78cc251005205fc7594f1782e60a024d4c5e306f626a276ac68f1da93c56033827e9e270e140054f119ac23acc7768cbf1e0f3c1c0054d61864a3582787c24d04f13c361c38f0b8632)) (q (ReplayFast.packedGroup 6 0xf0433b8ecc8937366447742258f2a1f5c112448f877a002a1d0cc051fa621ec3be8a0b03a23daa1cec1e305e50e3e14989ae865710ac01480b3095d0c3e392832b061e0b3c24784b106c616e45508dad06d6176c2158e63097e00747cd892517aa1c9c449884317ae2482195c5d5059f126c1b5842b091e0b3c195838f0e3a341c731438f861e126c19585f70be20dac215839d1b5a2a841c7848f09620b3c1b185b90e4a398c25784bf016600747cd8693080600a40db8a470d262f544eb83a117de0b54261884b10ce166c0af821104263e7c357895a86571c94167830f09360dac215848f1cc60e3c19584bf003a2a842578dad09620d8c2dc80b31f3615c45238d990df2263c7998a5e8ae315f43aa8a9100510cae187849b06d610ac2478e63097e00745508dad09620d8c2dc8f9b13ae36547aa8bd517de0e843938c3310fa0b5444986ff1f42210c1958571148e243a6caca47061e126c2fa8dad15420dac215848f1cc612fc00e8f9b09620d8c2dc8d9919433e147dd4adf8e4a1bbc24c8cd28af72ecc2998a26893717ac18789f5059e0c3c2bd85e706d2126c6cc85ef096216e45238f8c956323140b188f28e971c746a3457d8d021d2c363840289371c947cd849b1e8236546694523895e3d0466982551ed1124e46289251242241c78e88dc891f123c16784931a0e2f1c187448f861e2f1c247852309260c3c24884c509620d8c2dc836b06aa15f455885df07423dc45f7889e8a4717c4249c30f178e3b14262836309ce124c2478ca089270c3c24785f50afa149429184bf003a089c367867f1d8a139c24a849309620b3c1b185b919a6291c56f83a0891f0da42474ec5891e0c3c4d981bd13e9123e1878493091e0dac6cb8ec49e83094c0dc82e297bb13d427c8028908b100434c457d89ca13a4014430f861e0d445ee83551e8215f41b483630b72177c4224f418e4236a25eec5f10af92b7e126884d18412ac63908fa28afb0c3c215857d00123df24ecc8f3156222ba4e8c8dd029223122bec30f08561c941a884ad13a215f41aa82db1b321be4378457d86aa15f44ec49d1861e0d441aa87251b5210ac25680af1e822f7452385b906c63f7c1aa801d0bc627446cc872508561be44c78ade9fbf1c941aa842b0b7215f42eb898f003a36644958adf898a3f7c476896b11aa240c4b78adf1a420b9c48b4fdf898a300c43d8a0b05ce3e6639c8fdb15be15fa5eecf41061e0d441aa87251b5213141b185b917ba0c3c1a8872508563e642564fdd82e608424c1c9831faf0a4414988c29e83176c6cc830f06a210ac39284ad06aa36a47eb84c506c616e42fa892b148e3d027edc91314d223fa7ebc72508563e6616d8ec49b5310ac6d44f318e9e2d6a762c57d1f311ba647788e7166e23a2187c2cf1e621ba47eb8fdb061e3b127ebc72515ea12847e84ec59fae3b1430cc6ed0e4a128430c4fd795423f5a7eac7251fae12847e88d9505c606f40e1801d01a6002c7ea8f789fb715ec2be86e91e620c3c39282cf1fae12847e88fd99b2a2cca7ebc7251b513f461298fd09fab03e402146e99e621c941878595095202cc25283c1059e1c944e386e903c6002c2b48bf717da00a27a0cf411e8a2b1c4b54f459fa621f442089d71e8a3d027e9cc050dfd2f7673d8893111a210c5058bdd1ee30b5439a4f339e663dc2798cf3106d53eee4b58ac712b93dc65ea8d3e9e631c942be830f0af638c47984f4d91fe0bec4894f47980a30aa798c30f1efa30ec762cdab0015388e05a800a9be302cc1714bdb92d6256447488d11be223fa5ecc3fd080216da522c2530aca3d644f1c17b0051276616d8e22861f0c3c1b5433f847a240465288c0861f1bac187833e873f18ac4f18ba2867f0dac1cf833e8aab15543cc46e583a224522bfcec5120112ae48882fb11f90cfe2ea833e89471bbc3758bda867f15fc2bd82cf0b720e3c1ce85ef0bce0cfc216800b084a25dc37786e51256248c2518af51ee224a425586fd098a3eea255c72509563cc40598fce894710944bb892b0dde1c941d884a317b20b8c5fb81b312520b5437e887d124a1e5c2a7860a8dcb1bbc39286e5093a127c57a8f4705c51b9639287490f561da45ec84ab015e291219fc42d0016179c2f7839d0dde15fc2bd8d990e4a0b3c2dc8f4d067e1394274849f13b200a219fc39d0a7a14ec19f86e49e9b1bbc39284e70a7a1d243a680ff0eb2193c5ec8af5095602bc00e81b90276057c7c58c050dfe21f444188871446213c3c08dc117463d344b14dc192d2244c6e088d097b31bbc3928bd909463f460e282e2984323ec48782fb18413f1e3278c2a97b700a40b68f58908b275c5ea89210ae2211444a8e7a958f2b1c5ed4f4192ba23344878f411f8d3f3e01481791eb1213649188c5120e249442688f293a327444b94fb1816613a42534f4785ba06fc7d88f471d913f364498af7136d3f2e5d189629f93194c4804f599eb200a27e3c2a518553cfe2738f3e9f8b2bd40054fc39d9a3e8c34d4fb59f6a01d25e9c02717a5353e0bf8278962f1c847d18d4f162d341e38e87511a0d3f0603380289f7f109427184a49f7b02fc19a4fbb90f63ee65058735124a198c4914fb78c561aba7d9c42d1f6500f601e800a9f6b03e47da41d983b204ea79ecf3d12e53ed607884a69ee310944bb89290dfa) (ReplayFast.packedGroup 6 0x7b62128b48822b291c4e3811512e207b44af863312ce3d5448c8d9911de2a947684b79929a116c4994b49885610b469c4b3b85162aba4f0c1c50275276e31a84b90e4d271e08a81ed1ea100ce019804a8d271b7c3494115822a24aa0ecc25303b114b611686790a5915ae2b58e2c910b093c70b41158bea04523ebc56909861f5a430c5670786076a41fcf83019e150206ac0d50039206e12a8b3b1d3200a240bc0af095d1f5e2b487d700510f4640c83d0900b1c8405a8255167628cc17184f90aeb070c01444a18ad2094c5fb4115822a24a2206c2551675040e00c89bb1036040a1b8c66b06e21662081c99f081a040a1e8c99f081a041428d42cf8ace0f0c6014115822a248a149c3df0b31063e0ef8234822b07b449088c5022a06ea0a3c8170819045608a82930d3e16e46f9887d110621ec4428a23109e282c41d8161123e203421a8a610e720bfc4cf8795102e0b3a08ac115054a0a7c5bc8906822b063c14985b9022a138c0a381bb948e241a0a3c6ff10f6282c441884f02c221f44208721123610d40a38d5d18561ce4534864f05ea0bfc479899f049a26ec05c8bb5003a06f466984a10c3d04562dc818f052606ec4838fc702290aa66cc88da837716e437f887b1416220c427816110fa21043908435028e30ac530873914d2193c17a82ff11e6267c12689bb01722ed400e81bb19a606f405a89b300150a4e49188c50b720f4415482930dfd0aa61e8857518410a4e14982a9098a247c47988af099e324c48d47338ace21822bac87d1082051c21a85b91106213c0b08a23123e10de26984d5133e2dac4dd43d1984213140c785b907a237cc37e8459120e10543b081150a8619dc33c811100510f46610818f1b320f420b0c1610cda37da08ac4150ec204543208cae886b288c42086391a2e3b4a1e8c87b141616e4441884f1c0e21f4420877f14461df420a8549098a1c8446e89d1053e2b6c2bc85750c4e2014327873303a2241c3b083d11ea632bc1098f83186606542ca89c7022e0d040af8d7f1561045608a8c3287a31d8420a8467169214ec3208f82877312e431c8726859f26ec20684bb020e146a0c7c925059e07b40c788cf12ae3a0443e8df305de24420c7c1ed0b72198c610818f07723a0c39a43b9898a2fc437e84591d02212c566836d086a3d24463418f886e0ee43318735166e22840c788431b6d0ee614982a50cc6275c23e8e81109621f444f8acd0dfa356c650883f13c20fa421a8cbd03ea276c1e8834906e60ee44088808997b0fa469e4ca19582063c6db443797e21bfa1a5c3e9086e0d2c1b94c2183da248206fc0df06612e2607480c502312be620a84670a750b3e16781ed0b722be2402c6ff10f6282c441884f1856166439b8cbd068a20141b34af995f224925a4c761082a119c2718caf1f0614ea57cc9d715f2233c4738f4312ad2be63318af912423a0443e889f0dfa1cd422c89771f5e131420a8ea095f3198c21289e5109621f444f8acd0dfa1cd41b68459171127965118aa712410e860a48db686731e5c5118b4915f22792167c1ed0b72308412685b903da3f4c43e8a23124a220c42783391582057c3318f4718420e8417a82cf04f20a04169806b154e3ce2167c1ed0b723f4c43e8a23124a0ce46108883109e0e8417a8415059e2b04566815f06da09e414082d3011a355a19ccaa712ad0b3e0f685b906c60b3c6508f450d7e12c4262833898433f4c43e8a23074230845538f4c83db1c940f6408780aa021a766c06f06f2002a08ac1150039383601284e916a134a67c78b7680c7018c0054cff8aa2166252fcd2914be05e47c8439788ae0e5c22840cb819612ba5a3c4b1168d297e0998d2892e70a7c15488a883db16e40f686270bce366452385ef14be25944b7897311aa33fc48b44ab8e721cd42bf8659095535360f3864894bf301469f449d878e36aa247c48f1ebd124627d8e9e83db0c3c2f381ed0ab6297c248849c94bf156c1298af5038a38341e08b7702a2007434d80af040e3f4224ecd911d8a297c00544919a9a12441038ea4892335347e183c3093a12447ea4a5f84aa02d459d89c7095e3e4c10383c1003a297c0144ec587860d8476683ff1f85383657a81c502760f045bb820d0d35126e1e1800a83db07b42f38973093625b44b88f2d0b7221f437f829f0bde235a537ca6f0e6d07b66cc81ec98070de41b041ed8bde07b25ebc42b0b292be625883b1094907b62f382d50b722be40f685470dda157c51e80b516760b8c66984c50366071c7b8820511421df45eb896f073e25aa5ebcc2b18060a0c13c4b3b816a271c6698f83178d1ba62ae800a83db16e42f3830f03da1314374858b03ae2be40f1815704a60b8c0578a4707391ba67b8889f14462be4374896f174625aa374c6e31ee222843be8af705aa30ac601828304f2057c59d86e9053e233c4db88d083db16e42f381ed15f30b545eb8af91f1507b60f681e302ae094c0eb82e31b5b032400e4c339f0636521bbc377001507b62f3830f0b72162c0f68a471f152be617a830915f107b661981ed16e930ce2dc8c329b2b15041d1853e98670b9c7e98bef90fa288c7bb4bd785ea0e8439b83091c192a4637086e30952334c4fa4a5f81ee035402149af8dde0b8a3ebc67903862dda349c2070ae115f60598bc7095115c633c8e5a8987)))) (q (q (ReplayFast.packedGroup 6 0x3d9673b864c9ebf16ec31989070a9232bc4d3889310862bdc666888b118a050c74188f3063a0aec6bb815f02e626dc7af8d4b12493d7e370802909fa15f2741caf70fda08f402d86db083a107c4d087730b32196c3cc44c391ba130c48d47d78e4a0f0433b8dd113d6002a261c4c31d9224ac3eb8725124624842a48e831ebe0f0433b824d13d637440058bc71b551f5e46e8ec90fae2f4c28380f501f203ec7b24f7984aa334c72c80429cab093413d8e5505013d96495891b124624842a48f791d323d7c126827b05020aec0c14f5f920e247c4798f5f047a29ac17d8bf700fe12ec450841d083e1f8c60947d78fae237269ec7390e6a0bd432784a097ef08f417d82851a791f5e2618ec912561c9448d8923123e24842a48e831eca09346e88bf7113e288c394872b0c4e12c46e5800b0fae071418d8df097ef294c56582f50c9e3d245fb4dd18ace37427b2c91b123e133c48388f31ebe08f453582fb096222846688dcb1b861b6c313800b083215f43eb481788f217c438b44c392363b2440b8f6512560fe437086df0e4a3e1426180af178e12b27c2c9231ef32484741c91f197a24947418aca902f246c7648f650dc21b7c40b892b0dc21c947bc48178e4a0f0440b84c29efb08f46394f659d921b8c37087251efa141c5e980f501f203ec5e382e319a612b417980d300863d927becec90dc21c942be892b00523dc448d8f799246247c4908cbd124a2b2c19c889e9ee31b843498641178e16527b5c919120a0a1411e895f12ce235c5f087e50c4e1a4a2bec7250af93d967b083c70012071a7b0c3c3038a002a7afc91b123e241c479892b113629aa764c7251e621d3c2488ec90e9e3cc4734ce690e9105562f6815498fb11cc42d47438ab631f213fc5f71b3a0aec38b8743005211e40b9827f04f2094403a4c638212318a725c3231eb921262dd8b7110922bea5c2c2c7170904a60948d0299b311cc66c4a898eb617c420a8a88862b0c547254d19859211e468c4f5d8e9e1a0c3a34f59853222aa609c2851602096c0a18c129eab19444924d9d8bee36727a9c5f108f22d925efc4bf19c51e2e36a8bde8cd319a43c54ce18aa6338240dc72510352fae1918bea9e3703ec78d46938dba1a4a5ebc72517ad3d26392840c9e8f170c7b04d178d3e345a728c71b1ca13ace1288eb29e8b1cc47cc481b816a206a3f4c2850fd1148e3928522907f006c41f47ab8e3e1eaa657c5bb195d3d0e0118f6497d71a445f540cd8aca0332770c1c51dc13c6e0118f1a8e0f390c3834e078b7a381a296c52f0a5902ae27480aa8d731c7c35c40cb89f6032a1bbcd9106ed05862df81608af71c742bd432b8e4a0caa79fc0fb1eb93ce638e8f949e6710ac7d94eeb849e3f3a773c2531eb1165639185949d77002475d41db8e42076a601c68d1805345e2c78d1695231b7454842cf88560b3a247c71d091d3b4e38e8f5e9d9b3de46e54eb189e63baa754c7591dcd2b662b28ad89d4315647544e9b8abe3ac2727c71b1c9d39ce20a8e72989705fc6254be98ad22fa26d2c3291b493a663918fd0930b095c4c24e3d8dd63e92440c44b110138d61a883c493eb079c4fa4e2d858a38f270bc4d1020a1462700c65b133d37ce23684509bbb11b42288ecd089d375e2388716972b2e5448d4ae592363cdc5724abd883e2af26dfc7530e2536a623b8da89b6f11dc6ee4da985961c626d2c289051e22a26cac2c31919355e1658c8c8fbf16fc3ef4a8f8eb610546ab87188d3b1d6c2398719151e1a726bfc75f08ee0b2438c4d57951e150c29d80d101d60462547c75b082a2a3c0498da48d3b1d6c20a85430a7603447c18119004a008c70086d30da2190434e4289850a0a244564d3d8db60742314c8e50c5223a269cc2b11b7d327e4b6862916e2327c4f947e98fd2360268bc2d50ca225b268ac12d001532f6492866312550c5e18b8028995f085c32e8e349943253c08488ba9927248449186511b35319601280230d2d30ce3ac8dd6984311ac0394bf18f72042a055cce30c1e12fc0554bc38e3a1a2c5e140ab8156129a5efc5510aa61dbc4d08c6508712f6e2a78bde83b70f040ed49e593ee37da4d5c0ed01ee026a3ddc4591d363eba08ac5e70229124638e84908e971c741908575881a002a24ac49519a5032e38e83c10986032c4d54115822a24a2294cd9911d9130e5da84c2822b248408a85290aea139c186874a8aeb14a408a85b90eae308437e887d144615d455389248ef70c3456446b9863a1eea294cd99022a1ae42ba85b90bea3f4c43e89e50ef614a24f2c6b9022a15d42dc8c2113c91ae608a86b909ee1d542ba85b912ee279649286fd13ca21f235ccd99124204542ba86b90bea16e46898bdb17e23f4a294c41509ce365479f84750e3a124429480c516a1308638e845912ee289c21284f71cde1142360c2c5068515d62ba8641176a1b0435f81151842139c41f4c21822a15d435f8b5b0cea1904765871d1a2a2f1c2ca4c03863e2fde250800a8c33159c1e18da88aeb186408a8675003a02bc6108bf709f6300c08a8c2117ee13f427d86750e3a1d0c2ba8b770dda0b8a610c71d0fae0c847e84c039eae2b225fbc1150e3a351c7ab83c11b2212ba30cc1150cea06f45bb861f07823d5c38e86191a8d1cce2158732969301940054a3b9476356a4e3c461123d) (q (ReplayFast.packedGroup 6 0x3c43785f308da28443928a5f13b227142628a6b9246241c4798a6b05f629d2396c00f10de11b43968a83155a1a4e26284f509f21a4a556c4251ee2391c2be8028950711b415d8a83155a217472387fb80e200a2396c00f10de17cc2368a110e4a109452f872d155e1fec26284f91462201417a873911e629d44834a31801601cc51847fb8e4a1fec59ec7cb00152c7e3948b17924a18b44904b07884a3dd42574ac5954e0bec11e828519091a4e48388f300520bec349862719a12abe1298c76955b2a0c2128df295070aec42e8bdc94eb22bc03f88dc938b109422784510ff60df44e241918de6064459983691b2d29ae5c88fda94bf0b2c6eb4417882e0eb2516c907115e0a3c4794851920e214446e49d9857633a2437c00f08da21ba432c2bb10c927166608ad28fab1c9421284511c8e2cf43ea486f8ece21bc7a84957857628b2437c6f3163d124e249892690d3259c48c895f12e2235c4b68d170b763c7464f88ef027a34e21adc35b026e0a021aac3ab06aa391242ec24d063229d242dc8d911fe23c44808f1d118118a631488ea90a30a145574815816a109439d806f0f7d1fee212844f08a20d5c66084ae8ff307143928a5f15ea187478783c1041e1a6a3f8c1e502b91f5621284510afa01ca3e5cbc71b951efe78180428f5b080c0d741e783ce0bca3c5c06b15051e160f1815c8e77093462e82bd184a13d4785472d8e4a09346fa82bb1ba215a40058695016a01bc18d8a330c33293413e45cf8ab61c9458b85970959003e523800e8b2f02bc671451d85923232061c725018514563a78a9a8a1f087c3f88ac48a1b244c6508dc089a3255c48788cd12b213362e18f86887f09143b94371936e173a13fc5c31a85085e00d8648842b156c124815313c1003e6cc800f1235016602c843c83330dbc67f41918de617943a14129815e0b8a081c23d050a04a45fb40c389fa3a42007c27f0de6248c48f890711ba040c00787f910d2224c45081910ca2196c32c89251256156c10a872f097612e40cc85c3018623120ccc91f097212ec0cc88c5052e087c28a86b483331bcc061cd57115e030c14c8109179223cc19a82f91af90646483891f0206064446285c315c2066471988f3042a24ac0f6c4cf0e750666611891e8323247c46e8acb12562e8c49289b71aae22bc5e482f51a960dc2053cd57115d003e13f89230206237448386f30f961fb4410800f0ca21964492892b0ab606642e188c51aae064405341999246196449582150cb619740f68907118a087c48f8923042e01f446282971c6623cc558805b0f0a066210bcd41184507b60c889230cb224ac32889250ab6241c3798d57014f193c39288af0532030c47980a7047a34344e240c38e4a07b2053c8af11e608f421f859713b1021e462829711e62ac411e8d02801f09fc49181030fc6003c2f5892b120e247c34f88dd0de61d9c565889f114a288c3c087291eee189c2ad8585027a2c044798e331b3a308a007c907123e040c46e847d042a003c26684d1010e170c4628d57032222bc14c8109014e1aac58384bb097235f2053c3350fee1fec511886b0e5e14343584087923e134426687e3010e22bc6ab88c5052e087c570886f10ce143c3964087810e0a640848cb710de085c6be899f09762dac02487b11132029c061400f842a241c48f800f0b8623140c88d57115e0a640848729112e226441d87811dee14720f6c98f057607b2007c215120e003c6a188c4842b189c3158618801f247c0c88215001e041c25d85191072288c3978ba30c4e1866492855b136e2f0c2e7cf5706e31d2c0144215843a18dc5bf400f801e18d4043419188b23cdc093c2cb10b5021e20484b91685003e0c587ad0ada26ec3c887870f7e003c09388f3049a0c7471982bb115e09ec14c8109010d049e57b87e3160216340a6410391ba241c48f86f30e4a249c764892b099e040c44988a10e561ca45358acb0962189c4798cbd0c32156c69e8c7b0015040e4938ec90bca1bcc39287e30206193c65e855b0c7e161430d861d027a3d84580842d131e23ca081caf710421f8c48f89271d9224ac267847d1596227c45188a514461e5c41d87810e561ca45b584b906e2231414b8d2111e6049c71988af1e6e042465b8ac5179214746ff821503220bfc081878b07be1682093caf7099e15b409382191c662b144574371924e3b244958acb113e288c39584b909622dac39487e30bca15b439283710b9e189c37981d30c622c0449288f30ab6186463d8585029e002a2e7c18b0df626ec42885ce86e3249c764892b1596227c511872b09722dac394879715ee1f8c26786f30ada1c9423e812703a618c4580892511e6156c15d8e3303da263a093c79100321f5442e88150c7a153c59b8acd06e2049c1b78aac8987332456e427f91ba130c13f8f50999b0c843a5427f9ebe130c13f49b7936e095405a8d228e9702cc74c802309fa0cac3a54caf88f23872195c3c3065509fe4918907124209fc49349b78e4a1a340e18c030ace0f0c312464d8e4a13ec6a583c10d1627ac6c88ed3095e39dc32682e10c3d09fe2dd86330a92246c4d38caf1126210c57b8ccd111623140a18e8311e60c7415d8d7702be166c4db864f124a344c6a584fd04fd3d7e2618f5f1ea33d444954ce7847a339a7afc4c31236248c4908f5f124d) (ReplayFast.packedGroup 6 0xcac34d842d0c4e190c7c18d331f623cfc3778615029e04ec0af892b0e52224c44687ed14161cdc62d8c451b0223ca216c4e91f263e0c5f0409d88e6004416589ab064e009c04e421780a20bd4007847306360c644ec85230a5e00a42728217098621a210bc31b063200a412682f50e4a374455683c1042e1bac2168d9104e63f140e287f1027514be007852308e62764028831906360bd42f5852f0a6a259c4b8891911ae3dbc68b827e8a6b004c16a889f144614d439384b10052139420783ad0a7a0fdc5c484a68a6b249431589268a5f0934392855b1ba231ec29786431f0600a427283c10b2d14be2ad85851f8a075c6944523801e11cc4ec805106320c6c17a8e331b6e0af42dc802909ca085c5ea84c312ce25c448c88d71a2e350a261cbd514d5085e55683c10dd636444f587f90c9e189c6f7896712e224644af88ef0986235a04ec4730bee00446d482cb1b4614e46d340519ea2003c23985eb00a2085c0098711013a009c6d185350a56372c291409d842e014400785eb0b9e02740c38c77005213947a4852e813b1c9404e86e91ee61032374c09d0e4a11cc37480751caa3ccc5c48499093e103c29e409d89d202722e7cc5d001d085e028800f0bd611cc4ec8217004601e42e7816d82da10b412a80b50f7d05b651e8023004e1d2c005816d029e3b9a3a5c3690c93160c3a5864892c33f2c4b045cf8e4a070c64f8d910b9e298c00545cf8ab61c941e183691d8a2f7c2e74c9f84a63a6c2504217801e11cc4ec80510bd6317463b802909ca3d2451e81e716ba32320f3c21703cd32367c0837698ef17ac392847309d202cc7a4807701fa1c4429b8e0c98bb1c9403d802909ca31da03dc4e90e0d014600785eb0e4a014403d8c8d004e327c291800704aa02d466982e31f060f1c62e45238e4a28f465b8253037e0b8c29180af03ce161264fc0270e4a156c0e18c9f041a328465b8a6384aa298a65bcf811851327e0e1855b16f6095464f4ca184a6148c7734c9f8386156c25086251ed230a2646ce33030e17ac392807b005213947a4852f18ef0f042cb84bf15aa3e0a297ca3d0a5e16242c18217073914be1b48d970016148c2c281d90c91148e39281d7025304a41ce407b89d202cc3838f4909a228f47c18adf0a461d2a028ce330bd6003c23980111b520b2c63b80231b4e14bc7a4807b00a131de7798189029e35d40d84c5d8e4a06fc16e83419b2212b2118c75b04623e0c2a083410e25021e4918907010e237261fcd6b05c52f8605987251b963ec470684a91ec21bac30e4bdd8c96079a59fcb95167d2f5e7c18bd6935f1c940db89af09512f0e01180270e4a082471c82e3035602bc1ce4b7184021b420dbcdcb037e06dc5eb800a93e30e744f84b558e4a3d2437480751e652b562ad81bd19c6188a2cbcdc31b963f142cb84a6958f3e0c2ca4aad8e4a09346e88aaf001602d420684af07823c2a16ac2d50e6d29ae16a8dee90df36640f346e995061ba44c7474b8b1207942c1470d847a0a1452e4707865602cc7a48e9900150cae01180250655134605987251c190ce63778cd31f06383204ec0b300461c94126831b1caa0b8c6698f4900ce3e0c7da8f611c19003e0078425013a13dc38e8ceb0e0e11b4513845106da0df41bc8e6f0e9e399c3a58029063e26dc5c38f490c9e38e400582531506398c5ea870d00e62054268886f1222258c467896116e20ce4433486f9cda212c740892489a32f54268895a902b17dc52f470d88da0d6c4ec8d7700261c3461f4707801e027427b871d084a1c1c2be874f08da3ce43a4470789ee11b438347df895e0b645c3474b804a07ac190874b18c91f561fd8e608e771c4419e87168d2732f4491461984aa02d46da4571858e1d742f98712875711b4674409d948e02721adc06b057a18646124191845605cc0d7409d90de003c04e81911c921bd4379835b075613d427c87d50d2629aa1d5c35b03221bcc37a800f08da02744378aad14d62f821adc1910de61bd4371886f0be2003c236809d0e76004c2b887df098a2f7418c8815158e0de41d5836315aa259c46b896d06b6257a56acb1f1f722232563ce45001611347d347df8de61bd436f846d084a3774723857d0f0a3baa2b8c57117ba2ab20c8cd9903210d6e2df8ac683230d6c437800f08da17c438b809d059a06443ef8be1109a24823efc5f108da1c9421282cf09ea1f7c541800b0aba0da46144a838abe38c23efc42504aa02d40328043009a27bc5e3839d1b562d345aa42cf88a2113c0328379147a38c40054191801e11b443785f10e2e0d6c04e82cd0e4a10940c88aaf059e1314541800b04aa02d403286f108a6010c2a3836d008a2b544b388d711de24144af81490fbd2b5640282f511e61ce448388c51a422372541c7250ace0f0c5ee86791a4d0b3e2128e6308a20b3c5a4435b801e11b443785f10e2e1c94212824d1bea0ac41538bc315060d542b5837d06f23c2c1ad8bc7089a2b52541c24d0aba157c5414bc3849a003c3928425155e3744541c815001529ae4268caa8fab3dac0144571863215c2396c6d30d92080c11a409d9256003c43785f308da28443968bc315061f5426284f914d617cc2368a110596004472e8b61013a019478247d588da10943ea8e47089e1144165857d06f20194014800b045605b47514bc38e5a))) (q (q (ReplayFast.packedGroup 6 0x3c2ef8077001e3644563832b00f60c2c029432b8e4a1fa47a4869d0016190c1e180290d1221b2029c0771b221c941bb8ac7003606f4011832b00f6002c79f881b05ea03dc07682550962014c37889bf1c921bcc3278b6103db38144b8891911ae257c08fc63319e101de0078575001e07b42ec857d151601dc012811e80ef01dc0f6800f0bb21fa4059850d10d31c945e38b508a1b15f40f6800f0bb201dc17a87251b3219cc0e2874b0b6218743f48f0b02be05c4313863f06161434212892b12361ca466888f311261fb4267890d1b02238a3fccd210e6d15f600781ed0bb21c946c8857d0cfa01442d784af0706388a2bec1ed00ee003c2ec857d0fd11fc62ec88530b06067435b871283db003c0f685758ac6159459e41ed83da01dc17a800f0fe20c242ba85df001e109420c86e1004e0094546864f0ff20b2616488708ff324ac48d873711422084479891f099e2b923a5c3c10e9515d62ba825303da1c940078f350de6177c7318e67001e20740b887be8fe315d40f68027004a01dc007832702fa177c40e474b8d0e27aa2bac1ed004e01dc007857506121d2c1fd805107ee2d9a3a5cd910e4a39822bac07703da1c946c88027004a0c9c4c786f30f961d2a0f6c00f03da1584418857483db003c2ef81ec8a1b1c9400783770afa00a452287f11a0907b603b87f905ea003c3f4830b0ece15f437087110e260a0c0f686050b9e16c41c68171025a11e44298bd50e52249c446889914161e042868c9d10bb246461388d683db003c3f4830b00463c2c39281c51aea07b47a789f50c4507b63b3800f0dc21c4422c8425083239946cc885d1dc22a84327886906da07b4483486993aa3afa42ec7130e22314c16689d502e2053c1cc81aa8ff31fe442dc5df001d1fe603b800f0fd236442be47e9885a29344ef85b08c0b083c34c442b9f92216a0dbc60511fd01de392800f036e17647a48077084a32fc53e842b04a62a2c79a802901662a4203bc1b71e92003c2ec8cbf00ee0094013811f8cfa2a3203bca471e92003c2ec87250856094c545852f005219cc0598a9119a60b8c097813300ee035c5a8407785e61de43f482c300ee047c07e47e9902e2d8a215cf49001e1764005842b178e0e9e39284a5095202cc1d3842c8f7f0dfc75f474b8aea003c6c8800b1cc61ba61c189a28aeb32fc00743778492279a0dbca47036d0c3e1ce8a44836f1c9400781b70ac615942ba41b7836e009c012830f0e4a003c2ef837f151a0fd47a4837700121ba21bbcd911cc60dda374c9d506d63afa302c8e9122625a47a688d1043e1fa22cbc8e5047a23ea0dbcbc7001e177c3028a91015e1b8437a857d1e921b7c2cb80290b9e06dc1bd800b073a39f2302c00f1e9232fc7a4830f0e4a003c3028f650bbe1a742e7837b1b2e002c378852f0932346c34c469d8e0e1a6e68280288c0b3d243b38725001e165c2ef87130b9e0dec6cb800b0de214bc34c8e3d135e02bc130839c8b9f16cc2d7820d0d31165e7a4800f0e0e370c005859589421a2401445398ca6249229acc5512a914be39285b102f604cc6f8802883db246c48f892b11e6133c0f644a385762f2a0f6ca6703d910b62d98e390b5d0c3e392800f0de615642e9830f084a37d454186f104aa002c78985b30b5e2c1c75d817507f60f0c34c430f801e174c2ac86f30ece3d24389830f103a0dfc6298c8d13aa05f424a430f8de6003c2e987670e26314c187842d092b3664166442d9e92174c2ac86f316aa361401187070d310c3e5e38f49001e174c2ac86f30e4a0c3c5a880b30052128c0ba8a83094a16cc1d3c35700150c3e7a487071b8600a464f800a80a30fec1fb85ae801f014418786e1001e139c683871d0ea21d147ab83fb18d10c3e028800f09ce341c190871d0ea21d144ef8ceb08e61c4438a85eb0be23d5c207868b0a76150c32384bf061e046404983a685bf36947ac409d895e02d416f8a3d0de101465238051001e027427186e108d21144379842d0be22a3a0d3c5f7059638ea04eca4700a21bcc37a86e30dba003c216875b0a5e1394274853508e617c420a87191b4605b404e82cd0126336424a8f82813b02740d34535801e14bc272842d0eb611cc2f884150e320a9c6d1452f885a0144379800f0be21a72261c75b0be636a2216c0510de63d4210bc2bb10b9014600780511d86003c0288f510e4a10942718e8b08d22a0c16783791bba3f644e242078e4a298a028ca47001e11cc51f8050834f17c40d38bdd0da505b66928b71064d02762f881a7005219e436840878a9e181203cc5c315c101466cc8f51042e014417a800f00f205b404e82d511421fb4043416d92ce25c448c890511de235c10f81630fd102762ad82f50e4a05b410386270c863e0c6688729098a224c44688990b2a1f8c50587811b221cdc63e8f5b18b63114141813d013905b62ad82f50e4a0c9c0c3802509d20cac34d842d0c4e190c7c18d330b2e3cfc377861518fa04ec3948283027a224c44688990fc6282c3c0873718b6311404ecb01065e240410f88c080f3003c2f5821700a20bd404e84c3125614bc25884d1064e01e40b6452f91360b52261c00f00a20bd4392855b0986081c313864319c63e0c05784a309521314291ccd11255128e01180271b22053c25144c38ab6003c02882f5042e1c94193802509d2) (ReplayFast.packedGroup 6 0x186219bc50717a6060476b430f82da003c03b85610aca158c3768725197e02d41ce8027040f2f1c24e41c98ab21bac36f838108da0d542298717011a004a0b6ca47001e014c13985d900ee1b7c0e4875b09ca05b41878029040e07f4549430f801e32fc03b4273801e01dc2b085650ac61bb43928273061e0c2415b8d4f001602d4783430f801e177c139800f00ee15842b285630dbe014c19b84f5061e111c39d4337874e09cc00780770ac215942b186ed0dbe014c392850717a6002c1fe8401016a16d47838181066e28ba1d3c00f0bbe05ea139c00f0bbe09ca1cec3271e0d09ce03b86df00a605ec13983fd0a0e111c6f3427382f6003c03b85610aca158c37686df00a61c9418780270802002c2da80b51e0e0c9c13987670e250c3e1878a4d0c0a16d2187c30f005216d40058205040d0c3e4228209040e002a0bdc00f00a601dc36f817b09ca15842b28563093a002a185c023065508c6545802880ef291c02984c50e4a003c03b85d9025208c40048253151600a427480b301f60b8c74c852f025e193c18586e112561cd444f8a23163e1ca43138c3c86171c945e38ace8463003c02980770bb204a43928d9106ee08c4339811f003a02bc18584e907b50c2e3f4830b005108c6007872500ee36441bb8053046213a4059839d00160c3c1ab83a6861f1c94007805300ee08c401180b301f63c1c3718f1b0bb2364427484c50b5e16cc5e3864f030212b461d87f112561cd444f8a23163d08c639285d91b220ddc09487e90462002c01481b7040d08c62ec8129085a001c014834f061e363c33f81ed0eb601ec5ee86ca82530ff420085ae80ef01dc0298725001e04a4377849f0462104c01180fb05c63a64099869919d9104e01481bf05c6177c3f442319b2204a603b80530e4a003c1bb82310bbe094c0948023016603ec74c86990a5d04a612987250fd200a452281bf025108c600785df00ee1c9400782310de61bc412a800b06f60da439985ce861f141c789842c846308c403b8053001e0c3c2098507085a1fa44028f1288270c3c118872506ee014c05983db873a002c1e183a7978e31d21cec0f901f63de2187c23100ee014c00785cf061e008c5e981b70fd2081c789430f8e4a01dc02984c5005202cc78d80fb12563d1444f8a23061e0cae6cb8f06861f2f541ab8cd718e90c2e392868903861894103849a8463003c03b805309d21fa42168029036e081c18541ed840607fc2d841c98a4e14ac38841b7840a08242d8417b8a4214943884077801e014c20083fd1c05014e03b800f00a615842ac85650ac61b7c0bd875f145e06dc418800a836f06dc007417b801e014c2b0817b106232fa0bdc077001e014c2b285630dd61b7c3928025004e002c05a840d1b9612bc19383fb07ee177c2da82730e2614cc38b405380ee1c94007805302f617643ad867d0826014436886c903c23e0c25285410a76129c370847704622e220bdca4702f5069656f8f8282f7003c2ef81c90dc206941298009001e01dc029817b004e0094392881d02e205f40968133064e0b8c24c81ed1b320b6e0f3858483db11cc1bf840f0e2e391429e80930025076e29c89268393003c2ef800f00ee014c39281a504a63cd43798009103a05c40dbc36b081e1efa0d2ca47034906d66bf875f08e60eb45c28012834b216c03b800f0e4a014c6c8817b07b6207402884a5095e12c47c180b50392002c1c183610b5e193c1b1837705b61bc472486f309262f540bb872b112622344218a0b124a24842a58edd0aee050c4958e051e8a07d407381b50fa6267a0bdc7250e960f0434381db1b223e0c252405380ee1c9400780530bb21d6c0d281b700122a2c01480b302f62b4a0dbc00f00a617646c88077034a20c41d384b100162f5c3ad81df13ea1b2c369864f0cfe14c4014871101662a4417a8e05125506963ad85d90e4a19cc08f8ac702f71b8467b411f837a190430e405380ee003c0bd86e100a61d7c6074053801e177c0bd86e1001e01dc19580530b9e11cc38b830f1b322f541418253000a06943c28a4500461a6429785b11b0a0bd40af811f0e5231640f6889311321fb43c081b710ba25c20dbc1b70ca610ac6c08914834b094c0b88eb50d32080c5f68605034a2f0a187c07708e636640f385850b0605441ce838b1f06033c29e417b8656094c004807700a61c9400783771e6a1bcc56980b3148a05ec2f0878482f71c940048ad3016600a40bd8a4504a63cd437983770b9e1fa42978203061e078c3af815d058e06bc1cc8718861f002439283c7094a12bc25f80b3061d0cae42d8053001e173c418830b86f6002a0f6cc4312bd01ee3798c2880a7003c2ef800f00ee014c0f681c504a601ec37087e906360c2c195864f092e366400782f508e61c5c141850d023f047c477857d11c9047e2ba857d12e2246408f88d68afb1cdc44f888f1ed915d6487895f11f61fe4466450d82e204ec09e892b0e6e228444f87e314461ca443c82590b2e08f43198900892f003c0f687e901da1b84055847315ea16142c18497025a14f41c585b2865707b43f480ed0dc227ac2d785b11dc2125c096885308e60e2c29e41ed8e0e165203dc053038a094c03b8725001e2b1c79a801b1c921bcc03d82f50fd20c2c05984a9096226fc0f1864f027605c40f6407b8e0e1a740f28a4480a7)) (q (ReplayFast.packedGroup 6 0xb863158291177d045608a807309ce1c742934115822a24a213fc42500e6139c38e84a90ae214cc227411580e61d5449380730eaa045413f84e70e3a0c8c7568497041a35dc141824d1d6624943158ba3177e224c22c877d144e0de44c986ff10ea002c4bc8e9b119d09fe49280730eaa249c03984e70e3a008c08a831f081a09941b6827f0b822c14796884a84ff01cc273871d10090996212807309ce281c610844e822b1c7403984e704ca125c104864f064604543ac8755049a0b8c7a182e112d625944b7891711aa18ac13f42e1924a248c483897f124e3e24462426584ca24a216cc23d0a51099603981150eb21d54098c92511e6241c4bf89270c560a4469f411580e6139c27b40cd821a1b02039c07700e624a2065ceb71ac1027632286cc80e71a740658425022a1c7403987d51a2501ce34e80cb084a045438e8073061a1f545c3407381960454212807305b2113c22c8a0700aa1a7438e809d170e1d243408768813b0bd404e86f711ba25f4380887b135a2cec479409d884a045438e809d15060ef43e940898ab217442d740738d3a032c039868b078228cc6a5864d13d602bc05a82e100162ed44d940738d3a00940658425022a1c7416c8073061a103475e407380e6366437c40738196045421282d9089e281c34e8025019a1c742b580730112023c22c82eb04a61bc409882650f7d0bae38e800b091e0ef472f42d98d3a032c21281150e3a0ffc1fb87de819b1c740658425022a398c34e80250a5e33141c3868f0a421f4c06686f905d60b645ba47d3822a2cf23d5c85111e51a762978029199a21e2288c9c7115d143632e886889f71d5c7d5417b82660602065c17b022a1c7427d868b07821eac4f58d91019612bc36f86ed016a1f5a27dc4fb064214bc01444fb8e3a04540bd874d0e9219d42864189825a06220bdca47125213ec29781150e3a344c18e87490ed21a040bd44fb923625dc3e98845124e045448388f3052221e434e82f51116241c48f82570a2213ea445cd9911b91a76340869c90f314bc0bdc17b0051211642289770e3a045433d874d064214bc48388f30522081c33d8ee48fa725dc43c869f0fa521e634f88458e3a1da408a87450a5e030c422486982ce37da42ec1771e49216e4008a8490a715940b8881c85a3171c4b782d112b5171e5ce85c711a9211634780288a5f01dc29747f9800e1fe2418c923120e23cc49085bd1ec5206e2ac8eaa8a5f14bc18f881b0d062e1c48d481b822a0c7c38e850d0e91201618789228ff30de475e452f8a5e24a23f8c94d0b822542297c71d022a0c7c4db84310a5e25dc3e986830e991f4e491892717de26223e5c2911301174e7328f228a5f045427bc71d061d0e4e2e985590859045676589b7022908062b085e107390456523871d0a5e1a0c08a800f1eba1d3c2ec820b04023a1c52585b507262a4a08ac92909ee246c6cc852f09ee04544bb869f098a13ee48f89251e96241c49188dd053627a45df887d10f6221c3be86310c5e1f84532878116da1ddc3c887890f4e1f7427d879b0872090411f836f0ed913ee36c841f157a096412d813f1c26012a19bc6f715c5081e49489251ece248208ac52f09f604545458337000e081a3dfc9290f5b2494483892111ba0a6c7b3452f80ee14ba39dce1d02ea1b7c75a452f9b3224a449384f70e7614bc4c385c11266253448889e910fa288c4b0452f924a13dc4bb852f0df91e162f18d308e771a4439d474b929e252c4718ca511951cee18f876915911cce36281fd0c391c1e76c86fe8dd305bc140469d8e3a1d3233fc1771da915c62b884ae8ca70c843a64649802206aa08ac5db022918661918179049e0a02302c2b9002206422cac22b1fb90b462e588d283530b440d4457d930a25f447645778bde3ba22bac3231e2d15c61fb835715a503ce63280f30e99150638e83210166334a29cc9650a9e19441cf45258baa1492298c5e3035114be5128ba28a57157c0a885848a4f0c7c3a441e5845e06c40f286cc8a4b15640288b4d0c9114862b186e900511436523876889fb25ac316895c895b05d4792449f86f60e9224ec74f1821126e33d89dc882708f420944999ad63c1a1c4c389082d125e191874c88930a5c4534447849e274a215c8431115104e643872e87b700a471c87ac874f1c7427d8a50873b1a246c6438382ee0aec7208b7286ab01441ab842c809f013c43941598d12189203bc00f00ee056427e83211e4e341c0bdc0b309fa00944344159801e177c03b815909f605ec007838306aa001c01489b7040d0b0e16188708707159412980291eae1a44297435580ee056427d800f00520cde348800b06f62f320acc17b00ee1c94007830f0f96177c0ac430f863e3ab20acc00f02b2159403b80290d1e2a32139c91f1846249a0acc0770e4a003c0ac800b04e61fa4756802884e71a3c1c185ae82f701dc392800f0ea2139c6838a511cfd05b65288f5680ef1c94007805300ee158c2b2856102da02cc07d830a82db01dc36f800f04e617640b6817b057f1d74501417b82f605b4139800f0bb201dc2b2856300a60afc27a8cbf00520c6478c42bf8a0e2f4c00583fd07e6100476685b51cee05dc11a89f50d9905ee00782730bb205ea0b6c00f04e6176403b85650dd61b7c029816d061e1d742b882bf0e261c4465f83370892) (ReplayFast.packedGroup 6 0x7044d94a038d1639c2500ce3f070e2b62214c75308521b9c3708d0f198611a42768ea91402280a518c4270012001c1d5846d06f20aec227845301f228c2144cda50512236a522c923010e249251fc3b51dc5227644e891c947b23d420d88f68087010c005406d80da002a519c36b074928be23685df070231fc2bdc4010af528a638f875315e1289e5238c04937f193c4df4a2588d21f5a50fc2350d99286e258848693cf13c44f34a11885e2a0a503c4010451280e4ef84548ffb22bc483891f021209cc3b387fd00e620ec48e8e6b14f10cde4d7833693ff156c31f8c1893cf13cc014453187fa03e401442f182ee17745b982f101ee390477f856502ee17742da8ed7005208ac0c88531072a39e436649dd85723c524ecc2f513a7032474c46798012001468a85a50b0919de33b86790051271e07680eb05011ab6389871708e61d9a149c5bb0cb60a4c3564327804a0c9a1b2c76f06ca26ea0d4c5f50351271622c83a4936f1a1c5e249b38dd6109c2128890935f10a4213800a93471d143a38b5b1d49261e15987cc930b1c8c18c8d2e84ab09546f4498385820eaa409ce170a2e02941ee88129303094c4bec42f1e6925e62fb8a1892d3132c58949619b86372c005411b818e046a4afc2470562351401180f703061de24aac18713c124ce2598ca7172d24565bb8e750c3d243e2a88c2c87b73bcc01183da8af7114c2bd844e91d303ac29e45118a2224a2472c02903022f62466c5590baa10b6094842c8c1f158473a860e913b132c48f488f9e2616dc43c8a4c8d3316c440e869891130e0422b487981f62d4a307c60f0b5d21ce0bb85dd0c9121a636e8f1e90c30dfc5f343d587aa1ad2324c5611961143e02788b1118e143c39542a78e2e0a9c5fc423789fe14041c08785005106a632481a883ab075411b4853855e3092428c15f157121162598a28904719ec62b46bd88ea004435e467f9aa627fc6ac432386460c9433f8028823b0044618806b104603bc08e48378e6a07ec39c48058de617b46df47fb805213c472647df8ebe1c623ebc7510e211f5622f87008fa73d544934327804e0c9a3e5c45d106d1f1e45d894311fe117420d8836882f2fe420b47bf8c662e5a175c4ed05d50fa6530866b07d2167a03cc65100f11eee67087988d3b175c34e41e183c208e238ec41b09ae02f421c834907751b0614d81d08d7b10542fa83ac8d3b15642d94665846617d45c046539ab2135c60e4131847a04c2326c4c7106d191623985f119b5190638a87170be61d9a0c4c1890361180e2338a1a8b9f035c260457b889a03e4216457188da0e042ef8c47179e1b7c370856b825210b407c84528a830e0457e8c8307ea173a29bc559182e3ae42d945339482315c0348efe8a5f1b64150825a8a4f26441c281770bae156440e885d1d66002c1278b6f1d361fea292c65916722622290cda3004a2fe408cc53b0a86034408c450785762f42281c3b50cca180a27bc75f08e62e12273c4cf098e241403988f689a330dc66e44978e362bca248ced70051013e49784b3125900de4398037009d123e2b1834f15291036495807307ad0fee479891b12562e5448e8d5913fe1cda1ebcb8312350ea644e892c84e323cc5ca8270874f23dc17d890a870722c44978ae9121107b60f68a9286e3241c08488ae86271d6c234871085df17cc508417382e60c4a08dccd31cb103a606780e902350b1602b845d1aa1078e0a485c90c6630da0bac5571001056e2f08712821b1b8c36f85e10705034e02883c6819b03e4114409586f60da41d4406180220b140ba82331c5a00a40f1801105de08cc1628f2f1c5a05c40868a9f02ea00740ad80611a2a0dec1b483a906e2033407b80d301290dc635e8f2a80c30b1402680608453140c039850682eb05d411481ae867325144a88d51126d0186030810d17350976150824104b90b862ac85d50b050a561fa84010a8509fe14681630f8e2bea132c21f143e0cba0d2c2fb0e56074444c87e30fda1e0412c8abf1a0504c614c82fb1ae6036e3f681d08187037406d826c80e701dc03940b58c8222243654073816a030c1e0868b00e6139c38e89eb1b222b1c25788611c450456346849681870dc405ac929022a02d409880c3005212444934131834a1c7403984e7164e291c34f8130834b030c1d38028816b069413f8115016a02cc014829506fa099214ac07309ce1c741fd41a5924a069403987590eaa248c493897f026218ac69a82831aee057c7e68ba2834b069408a807309ce1a3c6898295124a1a3c38e807309ce1d3417a80250eb21d54284847d124e241c479862b05220dfc2078ee51f3a2484550898d156e2a8c3dd88871bca0f5c46287811c5620ca14ac1a500e6139c3478d13004a1d6417084b10a6e14cc5148283052a369c19c88f100223f5a19cc0110f950b8603984e7034a1a3c689875905c2260c08a80251d9a123c2f1885285c304540d280250d1e01cc3aa870110fa288c7728e7a834b01cc3aa811509ce1c740d286970ca600a20d2c0730eb21d5408a84e70e3a00a419080b315220b847d68eb109a212c47c181a50a8212bc124897d124e2a8c292892085c30454014871d00e6139c190840d197e02cc54882e10672263a170c0730eaa1d644928927120e0b8447943fb863a344c1fd83ff0af63efa175cf7b1765))))) (q (q (q (ReplayFast.packedGroup 6 0x1238bc03d01e2001a345ca610cd634aa145ce4104f10396145823d01c9198611e828b175a2c3232dc2fb0d81195e26e8dfa8af71b7c52783810dc215ec6884655857a21c2326c2b70fbd185620d861489bf137c51a46438b86270c36b8afa8bcb1bcc2f289f88c130aec32046038bea2d622c0c4ef00d2180a2aac4351c0e26f2291c2ff15ad143633082fd0e6d141614d8bab13190d6e37186e1057a0d6c238806b184a003c28284528a0701546a8411d857211bc08e450193ce1d2224bce431449123e30386090cae19542aa446b9ad23cb444f444788d630c206dc28501b5109e11e8b408527152414944138a9221221c4c009091d03ce07a80f2862b153c281420384061cca185c4270ff1093e127878a85ab02c4185413b849604ea163c5bb0a190a9e126898484cb091c42940b78d0a125a056c9a9189d002e056800a816302c4005406f80de002a026c04d00150106020800a807700ec00540398072002a01fc03f001500ae015800a800f001c05b4005800a02da03ac00500e9070622a84530a0213fc0e0423981fe14f20c4c9930dfe17144694115881e0df41d240538e36009c01182290229011e0298ce30c8618fc3138d990152011c13281530bda1bcc1538477059635fc6db81130022369c011823903123bca153c47309ee141c46e892b11e62cfc48341538c4e18fc02980a9008e054c132c2651cd62474483891f12361c9c26388971076355c79b8ae9115d09961638805180239ac393888d1416249c4958b1b1245011e054804704ab11b4283404781521bcc2f68a5f0c4e18fc0298d9904aa099418a8a31051239ac0c5892311ba247447988af120e111c48f8b97047a0424209888d1132011c3c08ab30ed6312416f42658de609941638b8e84cb1d9c4bc425581521bcc2f68ce30c7e189c5128a1d08d2141c4958255135e27645c982d484ab1bcc05485ed14be28c416f40a9815218fc31389271246231432c85c31a8606ea054c0a91255094651788d882af00b470440a98bd60a9c12881530e363664379805319c602e431f86270ab61c5c38882830ea6249c1c486f1083202a42c4836902ae241c12a8e6b04ca1cbc46e889510d6224c3f6891b1246231447985c3028a148c11e805b17622fd2132c8e3129a23e4465892f0e5608f42e182651a86224c63982f905ee196c3f687ba84ab39ac22341578e361bc412a89af18062552054c71b0de6014c3218ce30c7e16040ab8a1101521a2c1be89eb1cca0e92054c0050012300c0148f570151111e46e881d11e50e266cc855b04a6365c1b4807a862f2ff473443158e361d4c18a83171c9e2fea153ca47054d0c5e38d8753062a1d143a4868b062d0a9e23684790bd61164128805302a63664379863f059a19343fe871284a3014c38d8d990de6156c15385eb08da0e24614836900160944378803f1a8a1c3c728818316950a9e7198013054d0e262178446854f17ac3b181530e36366437980530c7e156c18e8a1118520e241538ef08ec7338c3b189af063a274a3b1c6f31c3d02a60548e988c9b24dc497850f1211185622e864c82a71c6c3a8857706420c7c3fd413b82a604ea2bbc7510e361d243a3868d13cd14fe26b88f505f62422291c5c30d690b261648c4087470e743e4439b87be167a1a0c14f1f2d014e03b80731256014c2918ce3015e190c7c18341098a0e6a1a0c72107460d02291c9290c7e366402984c500e6189c49388dd1256148c3948893111a1df450587350cb2248c48f807312562aa44578a47120e0bec4f488f318d6246a291c0730a450e8e74c8ea713d50e6e3908627078618546cb82e305ea334216fcd971665014e6cc8ce3015e1c84039862700a6258474c82f5148e035c25484a7084a0f04785896919c602bc4b08e9901ae129c1e08f0b00e618fc3218053148e1d8c0678b751b32189c2ad883f0a7e11641cd83a308ea15dc2c48ccb027a2efc4768917120608f416f496992ee24ac6688f3d09ce25ec5df496193ea258224fc369093d1f26014868715190fa62338a7e8493092459842258e46263a0cac4b312d105862df81630f921fac425889f032a03940b083e904491f6e3ed81ee8fd30a343f440db81b63602447c71f1aee0c743a88749159213cc2788e38868f121c24280bb068e26c2164c2c90ecd214611e814918a1207611e8b2090071bcc6ea47e9847a2c6234ac5df14822754032c065197d174e2ef8381149e16cc327885086b70af4035835b0dde29ec4d7435b857a11c46188995070e174c07d87e90dda0d6a2e9c6950ba51fa62388995070e30c407d835b13be093c128888e8fa30c6c3f4881d025209dc77c45d39e2611345b741c9870207244fe89af13a91416618831b0a0907860d881ad0fe607fc0f086231cea174a0e5c8030fa2072a531ce8119a9294677f85b485130a2445588d9053223c2517c8db05f623ba273c8f909ce23d24eaca2f149d0eae15d810d07551f9e2d8819f0da10b7e39482df0fcd26ce15d810d1a3d230e165815a82db05b43a4420b8416061a221c5e516c9069614b81a483c70a5c4d381e311250c9e4d786e113aa110c68f41e783ce322216ac9af0dde1b9c37582d50e6e071432789b3064e2dea224c63719f90a8e15188ad089222a2151c2a3053a0a6446142a391b60a8c45f4a4b89fe3a7a0e0c9af0dce) (q (ReplayFast.packedGroup 6 0x4241478dc51e6e225c44c883b0f0237e428f40578d2a015c06386830aee249c2b9864f00e60cac1918059059603a447888f7115612cc38540e98c9e15cc2bb80c700b20b04165832b00e6249c02b858f03b603a420b845d05c20dd41618912882f01cc32780e91742105a074c8bb116622a431584c701d1105e30a8b5f0b2d01662b98577018e0c8c03980570d06163c49381db0c9e1034735853500b2105c7248caf0e263cdc39e848f0932131c4598597851e180229ac5730aee031c327832b120d105e0398e6b081a0c8c2c7864f00b239246578f37091e126426284c716be1d3202cc073081a0c8c32f889311e608f436d892504ae18ac02c854b08b22e342cb4057818e1a0c2bb89270ae614d402b83238646128a02bc0730c9e0cac4868417195e22d449e841b129e23e414780571cd63cdc59288930e3e17fa20bc93d0836253c3798e49021a252c32f88f90a96339a195c7530b123622170c577124e076c2b9864f0c4e3dbc3158bd512261bcc60b82e10ea60e3438840c7818e076c1954375929228a4485432b8c9e241c514892a8587106c1ba40c78aee249c0ed85730c9e031c46888d7119618ac03988c9098e12cc16188c1064a1954453845d0212146441c8a231b890b0e25984c70c5618544538ddb117e03a611e87fc818f249c34185770c9e105c34a80730b56376c06388e303c6252c3798ea10e3e0c3c5088180818f249c063862b1249031e34184170d2a01cc2d585771bb611e449383290ae6193c161859706561bcc2ac8c171d4201ec31080c7072203a404b432b8d2a01cc34185770c9e165c3798c1706fe0dec7ab871f061e284419542c383c6392416188dc8b2f24fc60685970ffa2562385c45d091d1806039845d00ae042430a8943164a224c44b8ab51076342a2ffc8210e2916ae20b8695124e1a0c2bb81db123e01cc7358f37081a163c2478499098e247224cc7c70f9618ac1ba88b2861f1c7c013802304520c3a247c8ff09ce22ac6318b24882f076c495831d0e3e15dc3278573064a195400986830e8e1d3424786ed0aca105c06680270d06126220bc6ed050230542d5870f082d123e32785b11d122a340be8f1a864b1b7c36e85891d122a3438583251d1e1d3202cc62b0c9e197c11e8893112a1b6c3f6882110b2151c2ab85ff0c02016c2d7848f06da01621bac4c7172e1ff44998893048a090c410837508711c5621d8d0d15691aee3158b968b131b743a38e870e8901ee2c4812d00f51a0e2bb864f0d061bac64146838d2a15dc3278683046e31fa341c6830d2a00342bb857300260e04236841718fd1a560ed892a8d07193c24b85768cbf1cac5d18be28cbb1bac4d785af0b620e1c4f1462986da2ea22bbc7d3124515ce49389250bbe194449145018bc62a72279c7591b161402278c2ff1b75133632f84db1855125e2ef8a4f0dd61a52214c1b71d1a1b3219fc71f05c50c7e520846f00d2233422742eb962e2e5a14ac9e71cd109fe49280ed1189066e11e82fb190a1ca2006c473001a1bcc2f587d681db18ac26640d18cba3802006cd99063e03444f3869109e20034175883f148e1a34341864f1242236446d88e711d622fc3148412801b03b403983d712420cfc0a4847305d61f5c2dc8a47063e03444f3868d0d22275c341864f00e600344a089451216087c13f84f111ed003619f829510ae095c3a8847305d61c5414187d70b7220fc523831f01a2279c346869113ae1a0c327892109e20b3403e892717aa0524428857311e223fc423821f165a366c3e7819b048208fc1db87d900190cfe19f82eb107e0c7c06889e70d1a1a0c4688ba311a50a56490847305d61f5c2dc883f063e03444f3868d0d22275c34180ed00e610a40a488c71192106c14a433f88e60bac3eb85b9107e0c7c06889e70d1a1a444eb868301da248403988930852052446388c908360cfa214c84317aa15ca19fc89312420bac41f831f01a2279c346869113ae1a0c14ac4f105290bae18f80d113ce1a3434889d70d0603b43988e49081a2f5439488930db608f427888f2852b210c36d833f047a23fa07bc04115a1034618f84730ea201cc07b820f064200a420782950a76034426040f78ea21e7a076c31f08e61d442768e430e2a03b4012837d081e0fa414a844f011610a408c40ed89da11cc3a880ed146e3d5c3a440ed892e177c3a88473063e03b407b80290e3e0baa07bcc6501ee15da076c4ed0d061a0435d80290a8603b40758a3717650c7e3a8871f15921d1418f89e689e31d4438f831d111e2c9c5648bb3057a13cc4f384f104122122125c6f5049625f2424c71f049a30fc763483f88e617dc3eb481d88d232a2402c5e114a91ffe44988a1175e19a23fec4b3083624cc2ff8c728da70c2478745218be2105423986d30e323a5c290459989de38da0fcc59d03f2166206fc2ff01bd1fee6d7872a8ff31d3c798871f062f292c18b47df8ec208cc20a8e9c82db1d3c38f816d07e6268a3eac67b0f771d5438f8b5b13ce1d123c5c7371c0a229405f87fe8f0712dc58645b795b201bc13b85630b6d056e086815a88b7116c5098aca8ef71f545068d788ed70c6c13d4763831e1b32216c41b09661e0a0bac24302e901963998453089e01a4032842c8e671bac4cb89ae8e5f11d46c344e189c2378a38bc7570cf61dea078c71701e2) (ReplayFast.packedGroup 6 0x5a229fcc4f00de351213bc3191931076607580cf05e600140ec82771e810f760138681143d0f465f283cd07ba26ec1e84275989e09d402145379692025a29aced9161d14ce58b87268a3f2a9c4ae450f8c6218bc3c444c792a624e479e84c700e6251a09ac0470269139e1a687750f6512664dc8922892f0a140e887ed0205123e239875b0be2024c160871888bb22bc09888dc8883130c68c8092874b17d41d2443f8c4a0fe444843a38bc615841d1442b8b9a17144b1442788de14cc1c0883508a615945a441d583fa075220bc6fb0e06171c469870512b50f6e46385cd126d0ebe37f88c50b9a249a08bc1170e5d0ea62778efe874f19e42d9432b9dfe3bba144c3810bc61ccc4d240658bc60e042378064849f0ae41274201848610fa04cce7510d901ee1d485610bc202642d7864f021a07844da8927125601ec44f8a23074d02660f0810d0dea3924379892b0ac2178404c83a9040219240af807707ae23cc483823d051238843f58a230fc220043948d831241080649589270656193c2d8815f0402224c3f689071c4223ca195c32b124d0ea637085610bc227521d3c6f304010cae03d82a9913e288c100c9a7124101ee03b807a81330b2c2f0801106f60dfc04c86730b5a0f6a04cc011059611e42f082010ac21f244d586f50dc61b742d881711d26046c04c41e185520b2c43882a90bc21a14165839304020cac38d800d00e61b8c37986f50b121c242b080110f9207844d589c916f50e4e3a7858909390e0e0b687e68553109c00685e10d0a0cac2b088050b5e0db42d8815f04020e9c03982a9121624f449683a911ee0e0c6cc88e0870704241d78393098a0bd479342a9884e00342f08685065615844028201074e01cc1548a3d09ce23c447c88f50966042422e85191072288c3da848507622e5c31380b68553109c2f085610d0a080419585b1074e057c2d7836d001a0e0c4868909082e0aa21c1c00d123e109c00685e10d0a0cac2b08201074e12cc30a8f3708560e0c2628f2706421f22215c4b31611109e00685e10d0a15842d7836d04020e9c03988b1116a22cc2638f370859105e26383af88ba1fba1d3c5610d0a3c820f0c01103c10e4e1428426863f26bc1c0831e87231bac37089af025a161214ac71f0eaa1eec5ad86810529079e13c81e705010e265fe8a0686eb1d7460843719dfe31c21b5c29f19690a3e31f8561051d09262b08248869f1cac25b84b50f210c963ad85f30e210c8e20d8908859b1c6c2ad86750c390b262f48da085470fe471a858a84ff074c77d856f195908964d78c4c83cf0ae46b541db8b9a25c20ebc4070992145a0c0cd4f1f8209ea03dc73500f61cda055c6591b6102a64938a6d1249020e52380598bd600ec6cc8059171e0b34041855b015227541c089fd135d020e02c803b002602ac493890704fe248a02cc92b00b201dc48d8927124a11ac48e405980ee156c02c803b1b3217ac3798225049a1c8c21781351852189c0238ce306d2002c01f82a70f920c6c1718611019e305c07e836d098a0f5c1518927120e231448d88af043e1ca4449889910421e0421c844101060cd202ccd99007617ac37982cd00ee01643918135008e200c63e8766826b156c2c281d70b0501666cc803b059a24ac63e8058815717ac2ac854080f714fc1d3405983b61d9c735832318023d1444f8a23064a249c592894e80a3215448d403b9b3201642ad85eb0de6079c164803b081e04a4028837f0d0e100a01dc6f303ce38cc1a782c900b2156c2f580ab06f600ec597807b05be1b9c2ad86f300ee284471a8d27030100ee0f385eb1c6601641a786f3059202ac1bd855b08f21a24014810f00ee0b7c217803b18523a4c1c880968157156c37985370b66305c1c981350cf21834055897c869f01642ad85eb06461d9c24b83810b021a1c78441e780b202a62ad85eb0de602a400785850b061c8c0ebc1d706d2079a192cf370e6a228c41d83710a310c8e2f586f314310b0e16187be85c31c8c6cb86f0858710ac449428f8ce624544da424b8ac208920dac5df08e6024c20a8d190bca06d400981ed86f6382a0f3c61d183e188a049c1ed03ce11cc2f8875b0e3210541258cd90a76024c087811317f21914014834f151227bc1b5424b88e60a3c4fd824a851f07b423985f10eb61c640f382bd0de60dac1c4824a83db079c23985f10eb61c6420a8e7319be024c2a2854307fa33ec36f86f3051e07b477e80290ce613a4260801b0c961cb2147c5f10eb61054239871903ce337c04985450497003c2e741e7882a17c423980130c8a0ebc1a7836b01d311cc2f240598bd6016448f8d7f1256249c02b8e3311e6249448380c78c560bec6f740599256249c02b8077123a2494315819480af015c0ed800d1255015e02b868303b624ec039892f0aee249c2b9864f1452242402c88f5064a1954191850e80b31a0c02b81db127615dc2b9864f00b2031c38f830f01d216c476a85650ac600a419082d481d3099c0c080730e3e092a063c68300ae242402c88c7051a249c49781db127601cc49684b30aee237c0f1823d12622c842ac813d03cd01663418057121224bc0ed893b00e624b425989270aee15cc327805908f2387416580110e761b7c7248ef30b5e2a34386817106f63a4c6474059921224bc49d8073125a12cc49a862b1162))) (q (q (ReplayFast.packedGroup 6 0x95603b891d0576093428384591b9e39ac48f872b112620841d5892b063a095413d850312350eae6e78077113a1cc4283845910ca291c48386f300ee0aec735891f0ece2c2c0848817115d07262ef83ab03910ece6be8285066909f61db83b31361091e123827d1c1e35121c2c29b1a021c045df84bb097221ec3be8631141607444dd8dfd05fa1912198c73706623812136c5691c350246035824d1862115c1c28f0d184a0a045b7809104ea02c46254031806209b21afc0270386187c1af861c8c9b09043b946458c8a134c4cf464590fa21ec5118a0b0cd21cd22a8c59b0b3e15441b946438812322a170c56900120b8231bc0c90009188e07a85aa888f0cf43b442238446111a304c5bd161d17ce0e1855b16f517b612685538b160b8a2a1c4150bce1b22290c9e70ed10a3e38f831d049a1a0450380cd01ea0a3a205c5530ee5094e12989e087c317542ac83e1064227b21f6c9af08ad0f9e4948d01120d0f8625683211dc90d8677f881a86ab17542ac8381135e01c4037836906aa0d821efc6730d990f5607c88e883f3152452b81f902d1051e3958a5b1642097c36c823f090e12146d880bb07ce051a147cf1b1ba60a020b3c16705ee09aa10dc8870f0221ec4d6862281a31a9406883ed065d048e6ec859b0f1a048c69641fb8ab20a3c339842881bb171437f4081854a21d410f88870f020cbc152821f10ea221c3c08fbd0b9a220c43583d5174207ec10d8ccf1376020440c83e108150206152821f10ea221c3c0888310d617347de81fb066a03741ea877f043626ec3dc8ba1021601f407f8789199e21ec5328c2b125614841eb891b1f5a10e421d83df01021e540fb8aea8a43101473584b109da371a0fdc5cd054a21d4441886b07aa087c443878103f60fb606e833484cb2374132891a87ab18d41ea41fb83f60bd448e82a510ea221c3c0887b14ca220c435887d1446173473585210a8601f435a86370c561e244dd89250f2a034426683ed07d6248c4958f2709da0f5c48d8fad087114865d0891d096a12dc29085430d6a18dc6bd89bb17e1150e35187288a43087c10d89bb0f721226085833485230a4417d8331147229a2198c8a1114a1df43c087010a260cc2230c94d08c22de408e88b887a31a345fe424f847a32e208ec11d0447093c4d7414187c61e8c3d8872b112e20ec446879d11261f8c39c82ff106e051c000823f014a096c12c8489009605041e841478e5622343ce873905fe20dc1f187990f621dc424385eb14ba0904052400f9256061c483800f002f062c6558077123e248c45783d31cd6227408482990e5636c43fd888d112e2264336866b05fe282c41d878100422f9419a87dd028e005c111400f9256061c4838609001e22bc479889d1c4d040608082ff147513ae44988a10e561ca410584b70a1d11263918ad4830f003c4918449030d130e4798ab108ff0bec06d4449920e112423f8093124d11fe006854288931bcc006892b0bda110449386590892373c479444984ae0bec24b873707ae297c53a44418bda1bcc006892b04ae1d6c2618d9f062623cc22e891a830f061c006892b1246003c48e890712423d442a48441098622bc22488f317ee0bec23f8d1c88931d6c2398d6e888300340498f508417195c6598794830f0034483872b1446112431384eb0ada3d443ad8907001a24ac239844119f21484370820b030e23ca275c00d12561cac4468a0b1246248423985e5124e020c32c850709d61cda224c72b12461124490800d125611cc2f2892701061964537850709d70bec479444991261fb44218a23001a24ac491800f0ada2b747a888c50eb617cc2398cf90e321b8415d88f30206061c1eb421d843a1122136c02d04d9085602387230429046601484eb0231026e0878067013517c623b8c0a89ef13dc2398ca9049a193417385df05d1082e23985f10eb61c644ab82b70125061e11e82fb050a28520c2c185030e082c10684a085d30adc184827b04f20ba40788e99054e060a173c6e30dba0adc184827b04f20b9c17480f105c6081458e433780ae279429941538e3e1bd44c18153042b156c19b81c5042a1874106818685af0b5c30f4623818638522b8c71f062f2d6c18b42378bc215c423683810e66113c39f82368c431d3c515461197d62ff22b7c74f0e3e15bc208460d95de1806505879d0e721cd441b8485090e03841f383048bd700bc594413580e617ac379871b026917fe5148753056e104436987cd0802394a2e7c4eb1c8d0f8e32b8837133d051e1f18795028d171e01784868b6316ec425886714b21634149876f19010dfe2dd854910021e4c5be884b10ce21642c6808682f716c42d7837f06f62244102817a8a7325ac29c896e8b571c7c01183211e0d0c1e3c783068b2f01dc604458b819203c2208c71f164d0f3e039891c83bb177c54641cb856602b40bb8aaa832f1e444dd87dd0f0e065a062c097018a010a0d7c37f08220eb2001c143079e000c40340878ca22f6c04386af03960f3a0d6c1ad03ba06ba077cbf9019a08a4077809a8b13196432145779bfe2efa143c0c9054d05860a4823d050e09643f287e10c760582176c72305da26fc5bf44d1850e13422b9cd2101b61cdc0af864f10350b7e01f82de8adf0c7472586b901f203d472a45438d3e020a2a0c027004608a20b4c7990f86) (ReplayFast.packedGroup 6 0x183c0ac400180021bd40178907002e23cc016828d145a2054462402d8002033c00b802f0062054c490892311e601dc48e8e6b0e56225443587f9124e224c57b86330526210c5a2891f058616ec1638907005a090c122805b05f209a43cc8a57068a080202dc72b11321e043fd81cf020a041c1b2899e8063033c01785610d0a320a016c077123a39ac395889510d6224c57b87ed0002033c01787f9124e10c4483801711e6163c0b38153018624842a486330b761b6c149842108461e644e6880b06e6295a000c0cf005e1fe44938431120e247c03b891d1cd61c8c00b88f30df6237411e872b050a1c344498895111a225c44c8b210fda2bdc435879d10761e0402d892302ce030c01882f500be1314264874d0f32267c32787bd10161ec42f58001005a1b5421089cd06961682016c6db091604941a6877280031fb4142823d0002108c01686db1c1215242c881631bb2053202fc05f0846171a02fc2850176017c5f281090812101c1d9405f80be012a05dc1070176146c19a8487080e1aa435586d5084227342cd405f8f421e8c3ca882708ca075a018c90711ba0a143d58d0900622f2402587a900bd030e06182f90ff5016e0f0868513a231c4490402f920e01dc48e8e6b002e23cc1eb85971236366446e823d0e560a143868893111a2c843f686db0f3a016c0928487090a00bc27385ea819f241c03b8e6b002e23cc495889d162903365b385ae815710041fa853c81531c3448340a18b163c1a049c0d705e501e6099858b067d018e2b48252807f2abc0374037972635e200bc077002e241c27b8077002e241c2ff892b007e072402883d7123a099c09a4017807e00dc00b8cab118a392437086dd0dbe078c49380a90bb227544958077118a078c49383290b1e0f5c0288093123a39ac48f872b0142223450586570cdd00fe01b86f5002e32ac4e888c500ee247472489230b7e018c483818703c639ac493872b1c32224c44686390c761f8c3ce803f052e2c842b78bc115da0d6c36c8241047e30041a3403f806e018c4838077123a39240c38e6b0e5622343ce8a0b002e231465581e3124e1bd44e888af053a00fc3fc892b113a051a031c037002e01dc12682e905cd00fe01b8cab002e231403b8e4903c6249c067856f125500de03b810d1256046c028803f0652018c0758923006e23740c380cf1cd602aa01bc0eb00c601dc03c87230236033400b824d0562257c1238eaf05be00da067c9230652014448e81871cd6247c79b80ce81d70434495803f00ee01e4391811b00a20f5c2fd8017123a163c2b080eb0d3e19cc2ec85af1cea186c313872919a2223417f866f036a39aa075c329118a249c07582b111ba078c02c892081d7177c19486ac80c70af443882bd021a00fc00b8817065201647a8403f80ee01e400b824d120e0ba403b80790e46046c0668907056e1f3401f8063049a159c378835906ba2bfc1ba8f01182e21b201fc907056e1f34369830900ee01e4391811b019a0434495805107ae247400b824d04ce35ac15382e3030627041ba803f03aa3abc07583430ebe04d6735860c8237043409a811b120d04d609a8d99065223740e48186826b0ca4086892b00f2005c4628077123a39ac44e8d9911ba0a5c395888d1132282c3ce8781028e04d409e89d1124e27fc490410d80f21c8c03b8017001a17fc18e8e6b0152249c39588990f020434218813504ca09ca09ac907123e23140f189211c66308a086c077001a39ac2ff89070e5601e439180a9124e0c7400b88c5019a014c08681830ef204d446e81e31241043600680790e4602a42ff801711321e0432a827281530c740864079802e231403b824d01521c7c00685ff063a39ac483813f00f2249c086c6210add01e6006859700ee0f5c48f871f124a247431586bb112a2234435879d00f2121c491809f061e0434783413f801a17fc483891f124a005c4628077123a1fe4493862b0d76225443580790392248a054c01700ee02a40a08329027e11a410b805903923d4210bc75b13f629240adc18711b904fe4958e6b113a24ac0e4813e828302a4495892500ee241c40e82b70da639ac44e815f14da249c15f83750b722cdc491411b856e07245c78b571ea102a603b891d002e24ac054891b124a33ec2358926815324ac02883d7124a231448e8e6b123e02a408d80a1111504fe3498db08237099c3008907111a318429940a194da1cac14b888d1b62282c3ce86670282121c242814707c602841db813f0edd043603b8980819b10bc63c40178576093412a80cd002e36641784017948e0334086891f00ee39ac34f8907123a0aec126856f124624ac44e80170c821164067872b1126223444b8821141620ec39c851905ea042413d88af00aa356413240cf8e5636c4585888d0cd6041c5058141065a1ce200bc077148e0334086856f1256227473589070576093436f86dd0dea392439580171b62223432786931416047c39c847905ea0bcc067811b177904363ad8a9b1b3e23740868186819b0954066800d1ea211cc4d940cd84aa24844938633148e01dc15d8e6b0e4e224c421882115ee03343b3815b1ea1033612a89210c660c7425189230a9216ec5a283630576093418e827b00aa128c4918d7702be247c10b8077123a166c2ce864f06da344c5fe80cd12360fcc2fb89c51aa1)) (q (ReplayFast.packedGroup 6 0x1cac240860b0c0e153c315894d0cf60ce202bc00100e624744b5893917fe131c4a9841b180e207c41087b50f82121c24286310bfa20045b6803504f90146000897680930934039831d00f235dc38f80f917fa00a45038075056a0234047800f0bce2fe2021c63705c500ee04980aa806f161c2c186f7187100c60268042802f17cc007c001159214843a6400d800235b42908f268007070c18c85948003291c4838003006e248c000892500ee24741eb800f169e15b400b88f3162e00c402b89271ea216ec006891f1cd600ec3e0804880630004007856d162e00dc491892500b201dc48e800307ae2d3c00b88f300b624ac34982fb00a22c4424b8e6b1c9200c4192405b800601dc1eb801711e6003428a8e6b1efa237202cc077123a003c2b68037002e000c00088f300b20034491891b123e231455885bf1cd62c5c70c8615066e39247a988ae80b3000401b800f0652005c426892a80930dfc44a8867133a090c42c8086801f012401b800f1256248c4908927000601cc0068c09123e246c000892507ae247400b88f31cd601643e580a711890126007892b000601cc006891d002e23cc7358cab1242246c48f84430c2a11e4457400f802e23cc17d800f11421fb40248001162e005c47982fb0e620ca4001803700ee249449183d7020618ac46e8927000200dc34980770006005c2478d951e6e0fea024c01711e60bec5c9800f8e6200dc0008f7e800700040078049006e005c3fc800313ae23cc34989251246231449085bf14c50126523800100ae000c0078037002e23cc4938923118a24844838b230825000e0078037148e000c0068469030e23741778f508007291c483800f124200dc4918001124a01dc48e8431002e23cc48f804900ae249c59185bb08da285c46e823d06fe108421185b110821e5c5a289f30006324a024c00f0002005c47987f912562c5c6f6400f948e003a01dc9270d76247a007c03b00ee247437980370002005c4798b8f08da0a0c02d8983124a3d2c46e8907115e061c11e800f1cd6247c3fc8f77164202a40848057124e225c02487fb073e18ac41d82f905ee07342418bf517c9016e5c7803b002e125202cc6bb13ee3d1a01dc51d007611c40938077006e000400b88f31b2a39ac4928923118a2374483823d034a03b449587f9124d00ee23881270de600342f2805b0075011e48482c5115900de52389070002249403b891d002e23cc01b8047001a247c735805900ae249c31586bb16862254446840510d61e742ef8fb715c2084c462823707ae246c2cb830f090e1f2c04f88af195e0b2c23c8011034e1b7c37181b1075a04b42d685ab03b9016638f85d90cf6126c3a78f31134605b477e83930da20ff40cf85b4808f291c4838077123a005c479892b008e247c735889b1bd5011e00b88f3148e241c49582fb0002249403b891d0062011c6cc85d90bca237458b805900a2334202cc01711e60c4c3708ac51955011e00b88f3148e241c000892500ae031c4934037948e241c000892500ee247400b88f31b32237414280590a9618b401b892b17ee37b420c83d7123e11a40cd4037808e291c4838037118a16e403b801711e61c7c006867b093618843a787f9123e131417a8e8711860f5c48d87f5115d01660238d9911ba00dc46285b9148e241c03b891d002e23cc4908cab0ab2110448f8e6b0e5622345058deb125619ec24e874f0705011e00b88f31b32237411e8037118a16e452389070002249402b89271746031c449888d12561f8c580813d008e2484655855905b5011e000892500ee152c11b83d70f3500de445818b148e241c0008925002e23cc12b80370c5a27446798b00806f291c483801711e608f414685b90002249403b89211956156401b892b0e3e003448f8e6b0e562c8444a8899027a05140c9886b0f0216141998335065e189c08382f505ee188402b892717ea1ac201bc2fb1a4215cc64e8926805f2c441d088430ffd00065238001005e00dc074855b001a24ac03b891d002e23cc48382fb00622e3414180591b32355c46e845d047a174c48d4031801a24ac17d845908d200c201bc02f002e23cc000800d125601dc4918037118a2ac4023821500a20b9448382fb051a29a445087ed15ee09c42c484770bca249a023c037000200bc00688dd030e1d7c023808280b71d7c2f840478de633e201bc02f008e156c0008a4702aa056a017c001001a00bc52380371ea2061c3ad8a9b11b900de00b88f300020034495802f148e241c17d85610bc200dc46e80db02be3ad432786490e6e0aa449340378002291c03d801711e60034495890705f601dc48e82490582364c1938459006311dc48d8b950cfd00be49088c5002e1c8c03b802f124600c449385c90c66158401b805b05ca241c10f82ec80b7231400b872300ee00c449385c90c66016c4794037805e248c49088c5002e1c8c03b8031124e1724319856111e600dc1bb805b91ba27442684037802e1c8c03b8001005e248c01881c500b6193c49089270c660034495891d135e00dc48d405b802e1c8c03b802f124600c42b0805b038a070c04c80cc80b7005c3918077005e248c01885611dbd00c62b086730bb205ea017c0010b1e00bc0c3888a805f0004006892b12420f4c462801711e60ca4172816111b900065238000805b158439181c31a0a) (ReplayFast.packedGroup 6 0x204a01cc00108b200e443b405f8002131c49c895300e624742d7836d12ee10b202dc0010c4e0a540398bff18e6016616c8902809f38444834049896636e2020c5f5002211d46d1403b852a00ec33a863f0e3609b42ad861b00e60c343ab82c905ca13ec4348c39054500ee38d867500ae0104024803b13961c6c0398e6b0e620104206805712ea156c33a863f0c360ec448e84c507f2121471a882f0e861df441e404992ea1bdc00080731cd60f9c46e40418cea1c6c01d89cb008200ea021c00100e6247449c841b098e2ffc242404183862ff201dc63f059900e615c85f5002203ba013c00100e6288c14a8bff0e55001e0008037000e1be41268073063a009c38f8039014201e46bb8263000d00e60138007063a1c7c03985ed040a35dc1318001000e00dc37c4027800200dc126831d04f6001c13186f8800f00dc18e824d0e3e01cc01c8023004e0a0430c820502fe001c1714027807200dc18e824d0e3e01cc2f68205041206fc6bb8d130506009c788806b09da015c7358b170a6614d444981730efa010a013c0011252000401c803700e61c7c18e85ed0412344c2a0829517aa08146bb8283004e0ae47d78bbe804f1c7c01c8073063a17b41048d130a820a540138759040a35dc1418058804f008c013831d049a1c7c0398d551d8e08242f64039807200ec6aa841101f2279c1c4403b849a01cc18e80390e3e028403c8d77009204e4378803b006e013c15788811a26016c020802880b7000400980251db61a041ff83f500ea17e422283ac809f00041268073063a00e438f80a100f235dc19e804902721bc401d82d300d610ba01dc31d110a0ae444084111a260ab4126807300f22a6438f8049027204bc0dc81d9012600ec020c071085d00ee0008ee700ea111434080ab0ed100e601b831d049a1c7c0398281007205dc0b78f07007603cc003c0f70192001a01dc71f049a0c7401b827b055a261c140816f17ba067c0d0829500823c6c5fe828f007608a2020c987052a093418e827b05720a040bb8283006e099c689864f0d0200a406c8b170e52224c3be804100871c0437f88b70b7a1182020c00100e62474398896b12ba13f44b2891712a62ffc45e87291dba042444a87fb10b207d418a83068073093418e8281006e1c7c03980390c8e0104099804305c603d468986b70821010601b80390c8e192c126831d0502060c38b886e80730004126831d04f60a0c14080370e3e01cc48e80410de204dc78381830b46158c2d482d50072344c01489e717fa0fcc0278bd505a2003c1558c6f1e7621dc02d841710fa21043e0874a80b700044b5895d11aa254c47686bb13360e82027c7170ec50106000824d063a09ec141828102be00dc38f8073123a01040c1813300860b8c07980f5052a344c327804f12d625744b288d50a3e16fc4498843074214a2027c9d70e0e3b6443e88831446213c2cd82eb12990106126831d0e3e2dbc78389af00820d4c6d68001063a2dbc1268281006e1c7c039801b000e188c689864f0cf616946cc849309e631bc23d801307e100ee1f986cc806f093418e803b05021c7c01b8133040a0b747834037809e3534027803b006e016c126831d04f60a0438f85a502fe355419e800e80b700ec027824d063a00dc0d0871f05c609ec141828100e603cc0218183004e3b1c19e805a806f013c126831d0e3e0b8c064803b04f60a0c1408073006e15d40bb82b9130e05bc079800f000e00a420083ff0082115c0008faf00ae2fbc3804037809e093418e871f05c600ec13d828100ee00dc0798ec7067a093418e803b00be09ea01bc24d063a00ec14080770e3e0b8c5b7855902fe00dc0148369016101de18e824d0e3e01cc01280270086060c34785590252344a027c24d063a1c7c17180c900760a044f7807700f6020c0408bfd025a351c2c38391009d020e01d8077019227bc126831d04f60a0430c820d03fe26bc04185e70d9a161c5f9838b08a5020e1308c3880f70a54126831d0e3e0b8c04f807a81031c7c0c1867b0112344c1fe8f1b005101de06489ef052a027c126831d04f60a042ba81a102de06742c3807700f701cc48e87311cd61034395888d0f3a3024243407797fa26bc027c451071a115a01dc31d049a1c7c039855300760c74126871f00e6013c01382091a2601dc3dd854100de112c226855d07922ee203bc001049a01cc38f831d0076013c1048d55040a2cd46bb82831a2613140d980550e621da4276805f095a0ae429c840d1f5e1c0443d8a650876246a02fc28300e6016e02b8059875e21f4511872b124e2314040890680af0004494404f9e0e071c00d80f080770c74126871f00e601240df803a80933a54021403b9b321c7c0d9804913ce30cc68981b9049a01cc18e80791aee013c033808b011e00ec014404f800206cc02482950e3e279c61987f31a2604bc0dc824d00e60c7403c8d7705060b4c0278001049a01cc18e80791aee0b4c776869d0bae06ac049839507320f52027c0010c9e157c63286970a7201d41ff804f08b22f3c2f78bba809f1c0443e89250f2e249c3158a44809300041268073063a01e46bb80491a261044027807100521a04223404f8092344c028824d00e60c7403c8d770506048402a80570e0221f443d8a230f2e299402c804f0e550166327805500e624746038d51129e)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc33b40479e6e23c4486870115ce011a099c133027104ee2658c2a8013002409d89ea833715ac2274135815e066c5f481348337040c08a85670c35053e6e6873519761cda0a5c14f02e2018a08fc723023e052c57a819a833f1584343819e834f030c00e41a58d2212b20d0c0110bde103c23a8bbd17f22e920cfc11f0c35067631a89ba8337064c086811f027304a409c4183948e01ea02dc5c30b82016a0bcc257053e026a0a3cb6f07d905062f78183135e114c0418b8b00dd029e0828135026d01ae37789af037e3ea40bc8c9900d6029a06dc1410805006e00d8146814f029c06d805e8327049400e416d845a083436740cb82da032a0bdcd97020a00a411881b702f506460bb8698830f15646c74185845e02720c1c55f16b905fe2ac85d5063e31c41c0857b074d05ee09a82e282e7041c048806b1332046a0b7c5db01e9046e097811b005105862ed816082db38fc3478611070e28042db83ec81971844662874d1d5a032c01440c7818e00320b0c38113fa08920adca4d06c105562b2817d05150326064815482b3044c092853c82ab328c1114153847e395a07bc5d101ed03d662680f48297006c224414788fa1302002c47d0009050623e83ca827f11f41e4413b88fa0f1209cc4a5123904de254891c826b388c48e4133877a2472057c0af123902ce059891c825f13e448e412d89d22472094c4e51239049e271891c824b12fc48e411f8782247208dc4f5123904561e1891c821b364448e4107884a2472082c7251239040e390891c81f70bec24b40f988de0b3a07bc63f03f503d6032842681e70a642784031935e00c2013c02700a103c62b087c880c3178c030403989fe00e2077c5db035d03b62f181ca81d70a1458140e98baa127a06dc55f0681035e2338114819f19f443040cd8ac226da04ac5d5012903262fa8604818f15841ce40c38e46047a05dc72304d902b623385ce815719ec40d40a987b600d2053c55f027501663f88058814325fc02b409b944e016a046c01108ea026c04640879dfe021a046c1770022023204fc4a71239026646e829b120d02362f1808d03221242047c4af123902360bb80ad0a0206b46a48b72810f17740bb8f2514aa1bb417840838aba157c03740818b82166a018cb490061000600083e680f700042be40798002144203bc001035101d6000820680e700047d7405f80020b4a02dc00111a901660008952809f000448b40498002240a021c0010ec900ee00086f8806b000449c402d800223b2005c0011179000e000803b052a00d4001892900e6247400089771246247c024892080073664001800b006a0a54027803b0d3e010c43e802c80870004194857d00e624745118053008628144a64053940a23e2021c073123a288c39487e10e6217ec39584b3096e12d454b88e30c76360c11e834f0f1a218c2de86ff10f626b4441884f1002059c3b881650b1a28241f58670804f000408e851080170004005818b006a0a54027803b00e6247434f895312ba2ffc6cc80270fee000c00083290e56224c3f188ed12ca1524481857d047a2c0436d81430296010c3b881070fb5000e00586751a26000c5fe403986fa11bc227400b801619d438d807306be19d438d8bfd0e9a00e41be8f5680731c6c33a8bfd0e9a002c01c8f5705ae002c02783290cea0fbc36681df07b900e638d867517fa1d140058295009e1b1c13685b90e362ff43a682f500e626bc1cb844f10f2116423780291cd6100c1df806f165600045cc8953117a04243fd4035801619d405b856100e639d45f3402d865220c2005cbb50c4e013c01d86750e3601cc01a805303d60c5c01c86bf0d8a1b0c016805b00be3d5c01480590942070c376856700160b8a02fc1eb09fe11641be830b1465016622c867503d61c6c0398f5700521d340e18211087e18940c2835706a20e92016c5610059014e01a8bb50c4e0a54027803b0e3625d402986ed0ad2159c2b0861300160b8c18e805a80a700d414a89750c4e013c01d805900a6016e552898b11f62b0c47e4053806a0a544ba8627007619d4039891d0bf60934689831d1aaa014c26286bf00b61ca444988210efa1c04141827b00aa301c4988ac314e1016e18e824d0a6201d202cc035052a25d4313804f0cea1c6c039891d061e01642d7836d00b63d5c014874d01f2131402f824d00eb378413d405f92ea39ac6ef8ba7125e23d43e08a8680b719d443040598cea1c6c2ee86bf1aaa1d144d1874701f60fe44f588e4806b00045da8627052a013c01d867500e6247434f895312ba2e5c5ff889311321f8c3c08059006a151c2a4896500b6176c33a829500bd016e000803b12ba1a7c33a804f052a2ed44a9807317fe24743138b9711261f8c44c878100b200d42a489650a8e1c6c0f583170d7e00b60168a7d0051016600080b900e6247420d893900720162021c0011206108421186d90652010a02cc0011206108421186d906523664021c8ed0afa1fa45808c130286052c08487710fb500d600080730c4e0a545ff8bb50cea31cc01a80590073344c1438bfc806b000401d8627052a013c0398bff18e608ec48e8953172e225c41d888d0f3a224c410884312ba2ed405c86750bf624e42638043090e027c01a805b1a260c746aa833f0d7e366430988ed00be259456e88d50072145c21c83cd06de) (ReplayFast.packedGroup 6 0x1f8451188dd1246241c000872916d638941c28dc91bfa12e43ca885f0f4215dc0e981091c5d009e483802711ba248c47982fb08fe0a44198859316190056511872b0e520f643da87e110f6221c3be8a0b14ca1e043608d5d0a4637244cf8795102220ac41687b70c7a00546ff81d3097a042c12e845f0e3903be37f887b1416082c3c1878881cb07c40b586070f8a0ed401040cd8bc60e8c19080c680c7040c2b08177131e018c0668f0100520c6472d4075820a01d2070c14f0d6502f631a84b5161d02d626b887d10f6288c5058d63192e1ca426f819d07c502be081806100eb067c34d4065921a23e417d81d080c709340598071025e0c6c4e380fc80c304140dc405d8c3a02d436581fd046900be2b08673005e187201fc975108900ee00a8145043234dc12f83350482042c760804a805f10542ed84288013015c00488dd1242249c28281ba8013015c004802b948e0262004c009123e2374490802b00f20144017892b079e000c0e584b3162e1824491402f80a201e448f802f124616f437f887d110621ec511884f141626b44068b6b1c4a15540728dfd11e634ec483402f80a201e422c891f0bb603d40328161186a0e0408388c511e624940e784b30b9600ba015c009123e248446e803b0e0201d443e887b0efa000c5118a0b125620341dc8b6b1376291c00089070966196c6fe86c111e60bf40ae8437133e298449140098012015a00ccacd1582356c0fb89a08013248400489230932237401d8063003224ac3aa857111ba002424c8063007624844918019125600ac22c8003162e1d5420a85bd00e602bc25881170a76241c4f38e190c062312015c00300e9006620a85bd0a1200ac37f887d110621ec4438a230fc23a0421a884f141626b43c0880d124a1a2c391803f08321b6407880190f12155441480d901ca23cc126805d1236118c4c780f305c2159c483806f0ec2018418483e9050227d40b6802880bb054c55e403f8b7a1bfc43d8a0b1106213c345887d1d0224940158459100208f412088f300ba00fc7038e81124a288c40684350f6a358c3c485550416137448380e10e7101762de86ff10fa1534441884f10f6282c7038a23101a299421a87e1123601cc02e8b0d0a1212c441980c1022e2bb44838523134207e202ec54d1c0e288c40684350f6a135c6b18d530f12155405e876d06923a12015c5bd0dfa21f4441887b14463a0421a884f141626b440689250d161c8c02e84190db203c42aa80e511e604d448d8467131e0b842b3802b00de03bc2108110826b107420f80ee80bb16f437e887b1416220c427868b10fa3a04492885b00ba08f448d88f308ce04d401fc107007d04d62de86fd1106213c43d8a0b1c0e21f474089251446203421a87b51ac61e242aa820b09ba241c54080e18ec201840708a1a80c7237403181d481e32c3406089ce81df00643c488070eda0d9c09c405d8b7a1bf4441884f10f6282c703868b10fa288c4068a650fc2216c2a684e1047a09044d08555087a07e402e8149053e357a057c003162e23740398063161d02360578bb50269021e083812708ce105457c853d026e1d845c44063813205e408b89f50fbd0186233841515f215142968ca2807f06c4088810306f200fa004c0570faa03c4076806308b22374043892b124203c403e803b0bb6105403081bf11ba1a7c46289d10b960dac43e88830efa210451187e10efe20342bc800911e6198432d819680132034339856102ba033c5f38d6300120dec3c6802b0f4a012c57640619236116449081c3162e2b6c462808d002223cc0778061120e0bec5fb843319a1018e49588dd010e2484078803b00ea1c043be81ad118a27442e5817d1236018c18188f282fb237404387010efa21f443d8a65144605f20d6c873148e060e479865b120d05f633985db082a05f4479865b120e1d8408b8b470d9105f6339856102ba18a45f3415d820619cc2b085db17ce19241bd817d189e04344e04111824e041c22840878132060c0438178811b0ae404640ed8b02176c0b78eff0cb90236076808c81e31f5402b80f111ba30d449081c3162e2b6c0d688c48187049c0d740638ce61584439824b018626bc0ae817d00c503c607888dd125622bc48d88f3026206ea078c11100ae0774439805f0ce615842ed8be70c923a241bd817d01e2313c036c06d0ed5077603987ac8223077402b40878ec208cc1598111010d07760ee86730ac21d842ed8415019e2f9c3248e890da231b41bd817d01e2313c036833b04f507760768073162e0772076c5db0ec208cc0bb80ed0566199408885a714a1077604d8bbe822304441888342839b1b8423381cc83b3253464d894e83af041c64841d5915e0a8446e41cf898a132c083844e839b16640568028813725cc04d41cb82de1bac41141c183820f4422a41c9921e102c40041c780aa222202cc90d12a2253402c8f631312037447c80271195037615280dc838b359c0bb864f1dfe0a044ee805500e6194a0d6c289075206b20e1c9250a9624820dfc01103da1af20dcc0b3025a04da0dac0110a6d06ce2bf890111a60e3c4b14083820e049c4c7808308a106c60838127089d06be08389a4835b0e043c28ca3051106ae2ac85d710ba149c1078190814f043405341a987ee3caa0a1c23f0c99032e12680ca8273050c6de4135826a)) (q (ReplayFast.packedGroup 6 0x8f413582f50e9a13145d3892f0016242200ac009000200142ac8822800b291c00088dd00060f3c004800512ea1c0443e8a23002a00dc03e8053008e08f468084b3125e106c0ec401592ea1c0443e8a23079e00643948d63006e18c4317805302121ddc11e87a7002a108c51081d8802b08f461787e10eda012c0ba80eb064500160028a47000223741e78079003a241a002c00500020f3c491891f118a12cc07a4005924600540008003124a153c00288f2803b247c005c4b31a010016008846f00021c7c46e823d001217a45238003079e247c259872b14ba2c844498045027a1fb436d841900723d5c01186df0dc6002c4f78ce519de00742c380690116334c1b480050369002e210842308320114237807d017204fc019800b0f421db409080c5007a00c2011c01108de000438f88dd047a291c00480f915062ff4115807702be09bc02a845319ca0de46cb80c4803325d4422894e802b0004001800680170de45dc40019256015c5238001003200542c7800b001215b4009cbb711ba246c48388f3030608f426b847f17ee0bec3f18a690256306c0c640018032005400580010012291c011891b004a017c009824d0ba205542ac8415065602540364025849a17442ac8a5513222da40e2892a8047291c00a80090002174400d824d0ab21054067847501ee03a4195806706362dbc140818105aa02c436e86e704ea01344f8401b8ab229544c882b916d22f2a00cc009002a1744000801909de03b400d4021863635c200dc41508ce0e041448ef480330dc4004401580ae0064523800b0002002446e892b12461a7c48385090ada006c483891b118a009400a80dc80372edc284856d0d3e246c07d88f3003601cc4578701002b1dec33180148037179c20a80410d7a004415c83ff03ca007408981a0803324ac49188dd0002002400c8a470016241c010801b00be00d4011807106360f9200dc467082a13bc087853d0036024a010c4670bce1054010802f005a22bc479847f05f6164c03f8736805b00b437f402f849a1664038831b0dd226ba010c46709de043c03480110a7a006c06a8096803324ac46e800108ce00242f38415148e002c01089230032017c00983ad06fa0de4014802f006b130c483402f84ee14fa00cc019120e22bc492802f11e60bec03f8a72805f10542f38467120e00b438088af00322494080818b0d3e099c01781e9063201ac27587e315ee3b3c01a889f114a288c3da87811ac61cac3948c95096a143c51f87910f5e1e543ee80a509b607bc24680850a5d00d66598b910f3213143e1844f06da359443f402f88ce179c20a8029194604640e6837d01ae05041b486b701b5006623385e7082a156c31f8723003219dc0f9861b0d9a00a41fb81a3075900b643e887b110e288c50587811ac61cac3948dc9041612c425a86270a1e1e244928dff03e603fc651853c8043248c000800b148e008403e8509004b241c46285c501ba2c3443e887b110e12d43f08a0b0f02372432b803b01dd008603e84310a12032449180210e02241c479846301f611fc4128423084205943b640218efa060a00cc5e7082a156c31f86770b0a150c36686dd015a080c014400b8002002400c803f005a24ac08280c3148e010c0108035009e002c01280b3026201241268f0b19a6064c017403f8012006400080430042002452380c300e61c0443e8a2314ee00be059812d020a17442ac8061013e04341ae80d30c7e052c017402180863bfc52385d10ab2105401f802103260274113822f031d00fe067806e8043105401f8013012a008201fc03f020a3b5c094813302e2029a021c043021e02cc0968025020a174420a847501d2056429e89ef0326077c1ef83c7011e1b84295810c80df08c40864043882a11d407480218ab2033c010403f830e00a2010c5d10ab2056c0bd401980ae24ac46e80010012291c021803f1246142434f89071236249400c870101ba116403988c5082a179c02086bd02520ffc0ac81850039006643e888310f6221c51187e1109e282c3c087290e5632546ae8dc90a460f6401088330fba030405f825b03de08fc12085c5003100fe49180090002291c02189070d2624940838127020a1054233803f05f623cc0eb8599010606c408880870dbe02b41bc819300de0544775403f807e3812021c0431245017674c810c808700040048a47008615b42fd863f023e142434f89071236005438080dd00e62314020c4150081005600a887c808702342ad8105024e041c09b808f024a064c08a81a7037a365c33b8e95148500fe51d84b10471000602b891f00020024021803f02062112021c92b000203f438080e3148e010c00485d10ab2041446e887d14461ca4313805d124a0e14483405d8ce60172071c92b000200242e8855901e6237407e800901c61c043be81ac8213143c6d9878881e7363c08d80f282071164495807918e205fc32786270329038e07e870110f62994505887d1446249448d845b099e294c32786690112038c5cf40fd80a201e4083816e81e7041453e8107005202cc5e381368003015c4958a4701e600242b6869f123e248c4838001118a03742e2887d10f6221c5868a2314161e0425d84b90a16144c3948b911bfe217a07ac5c5161903ce02b892b123e1a7c0048a470ada009c000c701110e1e0443d8a0b10fa) (ReplayFast.packedGroup 5 0x1f843da884f0f02246c64b8729174626ec3c4878d003a1ee440781990286200412c81c904fe3b3c00a821f091100164918031000623740dd8a4701320f3c2e08ed1017a2c3443e8883110e12cc511884f0f02247c64b8729063a1c7c003824d09da00743a68a031ac201c40af859f06da119c0e0400380ae0004523800b00f600242b6800311de259c4b88919120a1704768823d10fa220c43d888704362c3418180f1144621ac42789ad0f02325c39481670c6a00743c689bb0b1a1ef44cf814d02c60e6c6674003948e241c018800b148e01ec01780030a12248c523807b0b823b4410e8a0f161a21f4441887b110e0bec511884f14161e04002400b801624aa00ecd7b01a202fc4dd400b948e02641338001003a237401880030a12248c43e8a23192e221c3c0887b1416220c427800a803b028437f400b83761cac002c72907b2037c28686590b8203bc0028833043e3ef2002c0ef106603c436b823f01021a2c0b4400380ae00044958a470132001400180590efa0192001c92b148e0264002802f11e6002c0c580270e021df4016865b00062442005c0011256291c04c8005005e06cc005887d10f61df45118a0b192e12ac0328b6b09aa00746e6850d11e100be523800111ce094450788ea805b291c000857f0dc90016016892b005e062c12689230b8a2374523805f00f20264380887b1416220c427887d1446099c0188729192e196450785250c6a0bd413c815f0102167c36b80f1198e1434002890c805f24ac4918079148e0264018891f0007283c29280e70e0221f45118c9710f6282c5b580030a1a007a016c92b005e00b44958001118a10ac5238099123e00cc09d8c2b098a075a019c00118cd00b6495802d005f291c04c800112ea1c0443d8a0b005e247c6338aca80630004493402f800224dc523809912ea1c0443e8a23192e21ec505892f12122dac2868dfd003900b6523811c804731c4011864f098a30aa015c5d50ab231c41c08f290d2216cc5fe815f0c4e1d041c881c71c11009638f80ca80470e042ea89fd06aa051a00fcc9716d60076714899f13b626ea00cc4cd017a26f200ac41b003e136405183bb0919002e43a8993119d000e380887b1416220c43585c10cb2283c00586430602000a002c09b0cb2116c04d800100b6062432c8a0f10fa220c6158a2310d6213c26a84d3192e2dac321800480171c0443d8a0b1c52220c427886b0b821964292864308b61354002c9bb060a20240fb8550800726ec11080e08003015c015805700020a54523800111ba000c00480050cf602ac044815f06da00544ba870110f629944d6887d14460f3c01b871f00a6))) (q (q (ReplayFast.packedGroup 4 0x231200cc1bb148e026437f8b0d10fa21ec44384b71446282c3c08c9701be143400c401590ba26445b48526800b00041e7801d000a00540ed88d6800b0414126801d0b7200141e78003037600242ac800110ba05dc4c8801b16d20a0403981e71a020b8c25881b7032214c430b809e802b007400280310b9a16e40dd8a4701320024001891b118a21744c8801b0c9e2da4039845b1a022efc25886270c56005200ec3cf1256005e52380990dfe21f451181bb00622e8c58687290c4e221c3c0887b141612c43be800303a2037c28682f5003e0056492891f00ea02bc059805c800b002400280310b9a005c4624005820e0f3c0018a47013200242ac86ff10fa288c3948627003a2e8c1268105002e263c00a805f004201d4002896c803b291c04c8001020e0f3c0028970801b003405d81a91ead005e08383cf0006000403181aa802b041c04881730632046a002c003001215642ea87d10045000e02b8923000623740dd8a47000a01ec004856d079e00c42e08ed1017a2c3443e888310f6221c25b8a230fc221ac42789ad0f0223cc64b8729160203ac11e801d002a243c62f816302ad005613f812280171c6c5238001002d001602b81bb000a248c0008003079e23744938731081a291c04c85c11da202f4586887d1106221c25984b71446) (ReplayFast.packedGroup 3 0x2c00987f7113e23cc17d87370d4e0cba009c00b000e00c400281bb148e0264004856d0006163c511872b0e52325c31a86a1002623cc17d82910f1620ca005c0310032005a003c007006200140018a47013200242ac85d50702002c380887508b2066c39988c48017000c000887d10f6288c4d68729005624aa003c003000a06ec5238099001215642ea8c710702193c2d9815f11e608f455d40058012000c002824d12560c740038685001500160008005037600544938a47013200642dc801b075e02d4054401b8012000c42e801b0c9e246c3bd88ae802b005400180251255005601880050012000c00c85cd002a)) (q (ReplayFast.packedGroup 2 0x4411e80c7124a18ac5d18cf51126225402287e30db6216458085570e3e003c327868f00520364087809700aa382412780e48027000c0008a4714462e8c49280cd118900360008927000a291c04c800900061bfc43e8a230e522e8c3138013124a1a1405b8d050019004e495800b800a06ec52380990062) (ReplayFast.packedGroup 1 0x366402b88dd148e0264004856d0006163c00081bb000a001c005840d124e00342dc85cd12560f3c00987eb10fa1c041d7845900e623cc02881a507c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  intro h42 h58 h59 h61 h62 h64 h93 h94 h100 h102 h106 h123 h126
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1144 71),(R u71 Z2004 71),Z2713⟩,⟨⟨Z532,Z3861,Z532,Z532⟩,(R Z1374 u123 123),Z2278,Z2840⟩,⟨⟨Z745,Z4073,Z745,Z745⟩,Z1552,Z2427,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R Z945 u67 67),(R u100 Z1780 100),Z2586,Z3339⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3719,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1184 u8 8),(R u57 Z2081 57),Z2750⟩,⟨⟨Z587,Z3883,Z587,Z587⟩,Z1391,Z2317,Z2860⟩,⟨⟨Z792,(R (R Z4116 u42 42) u106 106),Z792,Z792⟩,(R u93 Z1576 93),Z2462,(R u121 Z3148 121)⟩,⟨Z986,(R u100 Z1841 100),(R Z2620 u59 59),Z3412⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3776,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1226 57),(R Z2196 u59 59),Z2783⟩,⟨⟨(R u6 Z651 6),Z4033,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R (R (R Z2380 u102 102) u106 106) u126 126),Z2897⟩,⟨⟨Z850,Z4134,Z850,Z850⟩,Z1630,Z2485,Z3246⟩,⟨Z1043,Z1892,Z2652,Z3498⟩⟩,⟨⟨⟨Z501,Z3823,Z501,Z501⟩,(R u94 Z1306 94),Z2242,Z2815⟩,⟨⟨(R u7 Z700 7),Z4054,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u93 Z1468 93),Z2401,(R u121 Z2933 121)⟩,⟨⟨Z905,Z4153,Z905,Z905⟩,Z1687,(R u121 Z2525 121),Z3310⟩,⟨(R u70 Z1099 70),(R u7 Z1967 7),Z2682,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1152 71),Z2025,(R Z2725 u61 61)⟩,⟨⟨Z557,Z3866,Z557,Z557⟩,Z1378,(R Z2300 u61 61),Z2845⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,(R u93 Z1561 93),Z2435,Z3090⟩,⟨(R Z950 u67 67),(R Z1798 u67 67),Z2591,Z3372⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3732,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1194,(R u121 Z2106 121),Z2754⟩,⟨⟨(R u93 Z609 93),Z4016,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1395,Z2325,Z2869⟩,⟨⟨(R u1 Z806 1),(R (R Z4120 u42 42) u106 106),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1587,Z2468,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨Z999,(R u100 Z1848 100),Z2633,Z3424⟩⟩,⟨⟨⟨Z433,Z3784,Z433,Z433⟩,(R u121 (R u93 Z1249 93) 121),Z2203,(R (R Z2803 u102 102) u126 126)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z4039,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1420,Z2384,Z2906⟩,⟨⟨Z860,Z4139,Z860,Z860⟩,(R u1 Z1653 1),(R u57 Z2490 57),(R Z3260 u123 123)⟩,⟨Z1057,(R (R Z1902 u69 69) u102 102),Z2660,Z3509⟩⟩,⟨⟨⟨Z507,Z3828,Z507,Z507⟩,Z1333,Z2255,Z2821⟩,⟨⟨(R u71 Z714 71),Z4058,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u94 (R u93 Z1510 93) 94),Z2412,(R u121 Z2941 121)⟩,⟨⟨(R Z919 u3 3),Z4158,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u100 Z1722 100),(R u121 Z2532 121),(R Z3316 u126 126)⟩,⟨Z1110,(R u7 Z1976 7),Z2686,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3663,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1158,(R u100 Z2043 100),Z2730⟩,⟨⟨Z569,Z3875,Z569,Z569⟩,Z1382,Z2304,Z2850⟩,⟨⟨Z775,Z4096,Z775,Z775⟩,Z1566,Z2442,(R Z3099 u123 123)⟩,⟨Z958,(R u100 Z1829 100),Z2598,Z3378⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3743,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1204,Z2170,(R u62 Z2762 62)⟩,⟨⟨(R u93 Z618 93),Z4022,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1405,Z2329,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z828 65),Z4125,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1610 u30 30) u64 64),Z2472,Z3211⟩,⟨Z1003,Z1852,(R Z2642 u123 123),Z3443⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3794,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u121 Z1258 121),(R Z2219 u123 123),Z2807⟩,⟨⟨(R u70 Z674 70),Z4043,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1424,Z2389,Z2910⟩,⟨⟨Z878,Z4143,Z878,Z878⟩,(R u65 Z1673 65),(R u57 Z2502 57),Z3296⟩,⟨(R u6 Z1073 6),(R u6 Z1915 6),Z2674,Z3517⟩⟩,⟨⟨⟨Z519,Z3833,Z519,Z519⟩,(R Z1347 u59 59),Z2259,Z2830⟩,⟨⟨(R u71 Z723 71),Z4064,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u94 Z1519 94),Z2416,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z928,Z4164,Z928,Z928⟩,Z1763,(R Z2562 u58 58),Z3320⟩,⟨(R u7 Z1120 7),(R u71 Z1991 71),(R u100 Z2690 100),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3690,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1174,Z2064,Z2745⟩,⟨⟨Z577,Z3879,Z577,Z577⟩,Z1387,Z2309,Z2856⟩,⟨⟨(R Z786 u72 72),Z4101,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u93 Z1571 93),(R Z2458 u64 64),(R Z3103 u123 123)⟩,⟨Z976,(R u100 Z1834 100),(R Z2615 u59 59),Z3385⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3759,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1213 u72 72),(R Z2191 u59 59),(R u62 Z2770 62)⟩,⟨⟨Z633,Z4026,Z633,Z633⟩,Z1409,(R u62 Z2343 62),Z2890⟩,⟨⟨(R u65 Z837 65),Z4129,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1623,Z2481,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u93 Z1035 93),(R Z1874 u5 5),Z2647,Z3470⟩⟩,⟨⟨⟨Z490,Z3806,Z490,Z490⟩,(R (R Z1291 u30 30) u58 58),Z2223,Z2811⟩,⟨⟨Z686,Z4048,Z686,Z686⟩,(R u94 (R u93 Z1457 93) 94),Z2395,(R u57 Z2928 57)⟩,⟨⟨(R Z894 u66 66),Z4148,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1681 65),(R u121 Z2516 121),Z3300⟩,⟨(R u94 (R u70 Z1091 70) 94),(R u6 Z1925 6),Z2678,Z3546⟩⟩,⟨⟨⟨(R Z525 u67 67),Z3854,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1370 u123 123),(R u100 Z2269 100),Z2836⟩,⟨⟨(R u71 Z730 71),Z4069,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1540,Z2421,(R (R Z2998 u106 106) u126 126)⟩,⟨Z935,(R u100 Z1774 100),(R Z2567 u58 58),Z3328⟩,⟨(R u7 Z1129 7),(R u71 Z1999 71),Z2695,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3632,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1146 71),Z2005,(R Z2721 u61 61)⟩,⟨⟨Z534,Z3862,Z534,Z534⟩,Z1375,Z2287,Z2841⟩,⟨⟨Z746,Z4074,Z746,Z746⟩,Z1553,Z2430,(R (R Z3076 u58 58) u59 59)⟩,⟨(R Z947 u67 67),Z1784,Z2588,Z3341⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3722,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1186 u8 8),(R u57 Z2083 57),Z2751⟩,⟨⟨Z593,Z3885,Z593,Z593⟩,Z1392,Z2320,Z2862⟩,⟨⟨(R u1 Z795 1),(R (R Z4117 u42 42) u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1578,Z2463,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z989,(R u100 Z1842 100),Z2624,Z3413⟩⟩,⟨⟨⟨Z417,Z3778,Z417,Z417⟩,(R u57 Z1231 57),Z2198,Z2786⟩,⟨⟨(R Z656 u30 30),Z4035,(R Z656 u30 30),(R Z656 u30 30)⟩,Z1417,(R (R (R Z2381 u102 102) u106 106) u126 126),Z2899⟩,⟨⟨Z854,Z4135,Z854,Z854⟩,Z1638,Z2486,Z3247⟩,⟨(R u93 Z1045 93),Z1895,Z2654,Z3501⟩⟩,⟨⟨⟨Z503,Z3824,Z503,Z503⟩,(R u94 Z1308 94),(R (R Z2245 u36 36) u42 42),Z2817⟩,⟨⟨(R u7 Z703 7),Z4055,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u93 Z1480 93),Z2409,(R u121 Z2934 121)⟩,⟨⟨Z907,Z4154,Z907,Z907⟩,Z1693,(R u121 Z2528 121),(R Z3312 u126 126)⟩,⟨(R u94 (R u70 Z1100 70) 94),(R u7 Z1968 7),(R u100 Z2683 100),Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3645,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1153 71),(R (R Z2033 u8 8) u36 36),(R Z2726 u61 61)⟩,⟨⟨Z559,Z3868,Z559,Z559⟩,Z1379,(R Z2301 u61 61),Z2846⟩,⟨⟨(R Z761 u8 8),Z4093,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u93 Z1563 93),Z2436,Z3091⟩,⟨Z951,(R u100 Z1826 100),Z2592,Z3373⟩⟩,⟨⟨⟨Z368,Z3733,Z368,Z368⟩,Z1196,(R u121 Z2107 121),(R u62 Z2755 62)⟩,⟨⟨Z610,Z4017,Z610,Z610⟩,Z1402,Z2326,Z2878⟩,⟨⟨(R u1 Z808 1),(R (R Z4122 u42 42) u106 106),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1592,Z2469,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨Z1000,(R u100 Z1849 100),Z2636,Z3427⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3786,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u121 Z1251 121),Z2209,(R (R Z2804 u102 102) u126 126)⟩,⟨⟨(R u70 Z668 70),Z4040,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,Z2385,Z2907⟩,⟨⟨Z863,Z4140,Z863,Z863⟩,(R u1 Z1655 1),(R u57 Z2493 57),(R Z3262 u123 123)⟩,⟨(R u6 Z1060 6),(R (R Z1903 u69 69) u102 102),Z2662,Z3510⟩⟩,⟨⟨⟨Z510,Z3829,Z510,Z510⟩,(R Z1344 u59 59),Z2256,Z2823⟩,⟨⟨(R u71 Z717 71),Z4059,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u94 (R u93 Z1512 93) 94),Z2413,(R u121 Z2942 121)⟩,⟨⟨(R Z921 u3 3),Z4159,(R Z921 u3 3),(R Z921 u3 3)⟩,(R (R (R Z1744 u66 66) u102 102) u106 106),Z2537,Z3317⟩,⟨(R u7 Z1113 7),(R u7 Z1977 7),(R u100 Z2687 100),Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3666,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1163,Z2045,Z2733⟩,⟨⟨Z570,Z3876,Z570,Z570⟩,Z1384,Z2305,Z2853⟩,⟨⟨Z778,Z4097,Z778,Z778⟩,Z1567,Z2448,(R Z3100 u123 123)⟩,⟨Z964,(R u100 Z1830 100),Z2601,Z3380⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3746,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1207,Z2171,(R u62 Z2764 62)⟩,⟨⟨(R u93 Z622 93),Z4023,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1406,(R u62 Z2332 62),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z830 65),Z4126,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1612 u64 64),Z2473,Z3231⟩,⟨Z1004,Z1860,(R Z2644 u123 123),Z3446⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3801,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u121 (R u93 Z1260 93) 121),(R Z2220 u123 123),Z2808⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4044,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1427,Z2390,Z2911⟩,⟨⟨Z880,Z4144,Z880,Z880⟩,(R u65 Z1675 65),(R u57 Z2503 57),Z3297⟩,⟨(R u6 Z1076 6),(R u6 Z1918 6),Z2675,Z3519⟩⟩,⟨⟨⟨(R Z521 u67 67),Z3835,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1353,(R u100 Z2266 100),Z2833⟩,⟨⟨(R u71 Z726 71),(R (R Z4066 u42 42) u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u94 Z1533 94) u126 126),Z2418,(R u121 Z2974 121)⟩,⟨⟨Z929,Z4166,Z929,Z929⟩,(R (R Z1768 u3 3) u36 36),(R Z2563 u58 58),Z3321⟩,⟨(R u7 Z1122 7),(R u71 Z1993 71),Z2691,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3696,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1176,(R u57 Z2076 57),Z2747⟩,⟨⟨Z578,Z3880,Z578,Z578⟩,Z1388,Z2311,Z2857⟩,⟨⟨(R Z789 u72 72),(R (R Z4113 u42 42) u106 106),(R Z789 u72 72),(R Z789 u72 72)⟩,(R u93 Z1572 93),(R Z2459 u64 64),(R u121 Z3142 121)⟩,⟨Z977,(R u100 Z1836 100),(R Z2616 u59 59),Z3386⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3762,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1216,(R Z2193 u59 59),(R u62 Z2771 62)⟩,⟨⟨(R u6 Z638 6),Z4027,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1410,(R u62 Z2345 62),Z2891⟩,⟨⟨Z840,Z4131,Z840,Z840⟩,(R u94 Z1624 94),Z2482,(R (R Z3236 u59 59) u64 64)⟩,⟨Z1037,(R Z1875 u5 5),Z2648,Z3488⟩⟩,⟨⟨⟨Z493,Z3811,Z493,Z493⟩,(R (R Z1292 u30 30) u58 58),Z2229,Z2812⟩,⟨⟨(R u7 Z691 7),Z4050,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u94 (R u93 Z1460 93) 94),Z2396,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z896 u66 66),Z4149,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u65 Z1682 65),(R u121 Z2519 121),Z3307⟩,⟨(R u70 Z1093 70),Z1958,(R u100 Z2679 100),Z3547⟩⟩,⟨⟨⟨(R Z526 u67 67),Z3858,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1371 u123 123),(R Z2272 u106 106),Z2837⟩,⟨⟨(R u71 Z732 71),Z4070,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1541,Z2422,Z3052⟩,⟨Z937,(R u100 Z1775 100),Z2570,Z3331⟩,⟨(R u7 Z1130 7),(R u71 Z2000 71),Z2700,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1148 71),Z2011,(R Z2722 u61 61)⟩,⟨⟨Z540,Z3863,Z540,Z540⟩,Z1376,(R Z2297 u61 61),Z2843⟩,⟨⟨Z749,Z4076,Z749,Z749⟩,(R Z1555 u29 29),Z2432,(R (R Z3078 u58 58) u64 64)⟩,⟨(R Z948 u67 67),Z1786,Z2589,Z3351⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3725,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1187 u8 8),(R u121 Z2102 121),Z2752⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3886,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1393,Z2323,Z2863⟩,⟨⟨(R u1 Z802 1),(R (R Z4118 u42 42) u106 106),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1579,Z2464,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z991,(R u100 Z1846 100),Z2627,Z3415⟩⟩,⟨⟨⟨Z421,Z3780,Z421,Z421⟩,(R u57 Z1232 57),Z2200,Z2792⟩,⟨⟨(R u70 Z661 70),(R (R Z4037 u42 42) u106 106),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,Z2382,Z2900⟩,⟨⟨Z856,Z4136,Z856,Z856⟩,(R u1 Z1644 1),Z2487,(R Z3258 u123 123)⟩,⟨(R u93 Z1048 93),(R (R Z1900 u69 69) u102 102),Z2656,Z3505⟩⟩,⟨⟨⟨Z504,Z3826,Z504,Z504⟩,Z1319,(R (R Z2247 u36 36) u42 42),Z2818⟩,⟨⟨(R u7 Z704 7),Z4056,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u94 (R u93 Z1508 93) 94),Z2410,(R u121 Z2939 121)⟩,⟨⟨Z913,Z4155,Z913,Z913⟩,Z1699,(R u121 Z2529 121),(R Z3313 u126 126)⟩,⟨(R u70 Z1102 70),(R u7 Z1971 7),Z2684,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3651,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u71 Z1155 71),(R (R Z2034 u8 8) u36 36),Z2728⟩,⟨⟨Z561,Z3873,Z561,Z561⟩,Z1380,(R Z2302 u61 61),Z2847⟩,⟨⟨Z771,Z4094,Z771,Z771⟩,(R u93 Z1564 93),Z2437,Z3096⟩,⟨Z952,(R u100 Z1827 100),Z2593,Z3375⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1198,(R u121 Z2109 121),(R u62 Z2758 62)⟩,⟨⟨(R u93 Z612 93),Z4019,(R u93 Z612 93),(R u93 Z612 93)⟩,Z1403,Z2327,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z821 65),Z4123,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1593,Z2470,(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨Z1001,(R u100 Z1850 100),Z2639,Z3434⟩⟩,⟨⟨⟨Z448,Z3787,Z448,Z448⟩,(R u121 (R u93 Z1255 93) 121),Z2214,(R (R Z2805 u102 102) u126 126)⟩,⟨⟨(R u70 Z670 70),Z4041,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1422,Z2387,Z2908⟩,⟨⟨(R Z868 u2 2),Z4141,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u1 Z1659 1),(R u57 Z2497 57),(R Z3263 u123 123)⟩,⟨(R u6 Z1063 6),(R u6 Z1909 6),Z2665,Z3512⟩⟩,⟨⟨⟨Z512,Z3830,Z512,Z512⟩,(R Z1345 u59 59),(R u100 Z2257 100),Z2824⟩,⟨⟨(R u71 Z720 71),Z4060,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u94 (R u93 Z1513 93) 94),Z2414,(R u121 Z2943 121)⟩,⟨⟨Z925,Z4161,Z925,Z925⟩,Z1746,Z2541,Z3318⟩,⟨(R u7 Z1116 7),(R u7 Z1978 7),Z2688,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3670,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1168,(R u100 Z2054 100),Z2736⟩,⟨⟨Z574,Z3877,Z574,Z574⟩,Z1385,Z2306,Z2854⟩,⟨⟨Z781,Z4098,Z781,Z781⟩,Z1569,Z2450,(R Z3101 u123 123)⟩,⟨Z973,(R u100 Z1832 100),Z2607,Z3382⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3756,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1210 u72 72),Z2175,(R u62 Z2767 62)⟩,⟨⟨(R u93 Z625 93),Z4024,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1407,(R u62 Z2337 62),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z832 65),Z4127,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1613 u30 30) u64 64),Z2475,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R Z1025 u5 5) u29 29),Z1866,(R Z2645 u123 123),Z3458⟩⟩,⟨⟨⟨Z474,Z3803,Z474,Z474⟩,(R u121 (R u93 Z1261 93) 121),(R Z2221 u123 123),Z2809⟩,⟨⟨(R u70 Z677 70),Z4045,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u94 (R u93 Z1455 93) 94),Z2392,(R u57 Z2926 57)⟩,⟨⟨Z886,Z4146,Z886,Z886⟩,(R u65 Z1676 65),(R u57 Z2505 57),Z3298⟩,⟨(R u70 Z1086 70),(R u6 Z1920 6),(R u100 Z2676 100),Z3524⟩⟩,⟨⟨⟨(R Z522 u67 67),Z3837,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1356,(R u100 Z2267 100),Z2834⟩,⟨⟨(R u71 Z727 71),Z4067,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2419,(R u121 Z2976 121)⟩,⟨Z931,(R (R Z1769 u3 3) u36 36),(R Z2565 u58 58),Z3323⟩,⟨(R u7 Z1124 7),(R u71 Z1994 71),(R u100 Z2692 100),Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),Z3716,(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102)⟩,Z1178,(R u57 Z2078 57),Z2748⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,Z1389,Z2313,Z2858⟩,⟨⟨(R Z790 u72 72),(R (R Z4114 u42 42) u106 106),(R Z790 u72 72),(R Z790 u72 72)⟩,(R u93 Z1573 93),(R Z2460 u64 64),(R u121 Z3143 121)⟩,⟨Z979,(R u100 Z1837 100),(R Z2618 u59 59),Z3388⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3763,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1220 57),(R Z2194 u59 59),Z2776⟩,⟨⟨(R u6 Z642 6),Z4029,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1411,(R Z2351 u42 42),Z2893⟩,⟨⟨Z845,Z4132,Z845,Z845⟩,(R u94 Z1626 94),Z2483,Z3241⟩,⟨(R u93 Z1039 93),Z1889,Z2649,Z3491⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3816,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1293 u58 58),Z2230,Z2813⟩,⟨⟨(R u7 Z694 7),(R (R Z4052 u42 42) u106 106),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u94 (R u93 Z1462 93) 94),Z2398,(R u121 Z2931 121)⟩,⟨⟨(R Z897 u66 66),Z4150,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u65 Z1684 65),(R u121 Z2522 121),Z3308⟩,⟨(R u70 Z1095 70),(R u7 Z1962 7),Z2680,Z3550⟩⟩,⟨⟨⟨Z527,Z3859,Z527,Z527⟩,(R Z1372 u123 123),Z2276,Z2838⟩,⟨⟨Z735,Z4071,Z735,Z735⟩,Z1543,Z2424,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨Z939,(R u100 Z1777 100),Z2581,Z3333⟩,⟨(R u71 Z1139 71),(R u71 Z2002 71),Z2706,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1150 71),Z2019,(R Z2724 u61 61)⟩,⟨⟨Z552,Z3864,Z552,Z552⟩,Z1377,(R Z2299 u61 61),Z2844⟩,⟨⟨Z755,(R (R Z4091 u42 42) u106 106),Z755,Z755⟩,(R Z1560 u29 29),Z2433,Z3089⟩,⟨(R Z949 u67 67),Z1789,Z2590,Z3352⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3726,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1193,(R u121 Z2104 121),Z2753⟩,⟨⟨(R (R Z606 u5 5) u29 29),Z4015,(R (R Z606 u5 5) u29 29),(R (R Z606 u5 5) u29 29)⟩,Z1394,Z2324,Z2866⟩,⟨⟨(R u1 Z804 1),(R (R Z4119 u42 42) u106 106),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1585,Z2466,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨Z994,(R u100 Z1847 100),Z2632,Z3417⟩⟩,⟨⟨⟨Z424,Z3783,Z424,Z424⟩,(R u121 Z1246 121),Z2201,(R (R Z2800 u102 102) u126 126)⟩,⟨⟨(R u70 Z664 70),Z4038,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,Z2383,Z2902⟩,⟨⟨Z858,Z4137,Z858,Z858⟩,(R u1 Z1647 1),Z2488,(R Z3259 u123 123)⟩,⟨(R Z1053 u69 69),(R (R Z1901 u69 69) u102 102),Z2658,Z3508⟩⟩,⟨⟨⟨Z506,Z3827,Z506,Z506⟩,Z1322,(R u100 Z2254 100),Z2820⟩,⟨⟨(R u7 Z706 7),Z4057,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u94 (R u93 Z1509 93) 94),Z2411,(R u121 Z2940 121)⟩,⟨⟨Z916,Z4157,Z916,Z916⟩,(R (R (R Z1715 u2 2) u36 36) u42 42),(R u121 Z2531 121),(R Z3314 u126 126)⟩,⟨(R u94 (R u70 Z1103 70) 94),(R u7 Z1974 7),(R u100 Z2685 100),Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3661,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u71 Z1156 71),(R u100 Z2042 100),Z2729⟩,⟨⟨Z563,Z3874,Z563,Z563⟩,Z1381,Z2303,Z2849⟩,⟨⟨Z772,Z4095,Z772,Z772⟩,Z1565,Z2439,Z3097⟩,⟨Z953,(R u100 Z1828 100),Z2594,Z3376⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3737,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1202,(R Z2112 u106 106),(R u62 Z2761 62)⟩,⟨⟨(R u93 Z616 93),(R (R Z4021 u42 42) u106 106),(R u93 Z616 93),(R u93 Z616 93)⟩,Z1404,Z2328,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z824 65),Z4124,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1609 u30 30) u64 64),Z2471,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨Z1002,(R u100 Z1851 100),(R Z2641 u123 123),Z3441⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3789,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u121 Z1257 121),(R Z2217 u123 123),Z2806⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4042,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1423,Z2388,Z2909⟩,⟨⟨Z875,Z4142,Z875,Z875⟩,(R u65 Z1670 65),(R u57 Z2499 57),Z3295⟩,⟨(R u6 Z1069 6),(R u6 Z1912 6),(R Z2673 u36 36),Z3515⟩⟩,⟨⟨⟨Z516,Z3832,Z516,Z516⟩,(R Z1346 u59 59),(R u100 Z2258 100),Z2829⟩,⟨⟨(R u71 Z721 71),Z4062,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u94 Z1518 94),Z2415,(R u121 Z2944 121)⟩,⟨⟨Z926,Z4162,Z926,Z926⟩,Z1760,Z2548,Z3319⟩,⟨(R u7 Z1118 7),(R u71 Z1988 71),(R u100 Z2689 100),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3689,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1172,(R (R Z2061 u72 72) u102 102),Z2742⟩,⟨⟨Z575,Z3878,Z575,Z575⟩,Z1386,Z2307,Z2855⟩,⟨⟨Z784,Z4099,Z784,Z784⟩,Z1570,(R Z2456 u64 64),(R Z3102 u123 123)⟩,⟨Z975,(R u100 Z1833 100),Z2613,Z3384⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3758,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1212 u72 72),Z2181,(R u62 Z2768 62)⟩,⟨⟨(R Z628 u69 69),Z4025,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1408,(R u62 Z2339 62),Z2887⟩,⟨⟨(R u65 Z834 65),Z4128,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u94 Z1617 94),Z2477,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u93 Z1032 93),Z1869,(R Z2646 u123 123),Z3469⟩⟩,⟨⟨⟨Z484,Z3805,Z484,Z484⟩,Z1269,(R Z2222 u123 123),Z2810⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z4047,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,(R u94 (R u93 Z1456 93) 94),Z2394,(R u57 Z2927 57)⟩,⟨⟨(R Z892 u66 66),Z4147,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1679 65),(R u57 Z2506 57),Z3299⟩,⟨(R u70 Z1089 70),(R u6 Z1923 6),Z2677,Z3545⟩⟩,⟨⟨⟨(R Z524 u67 67),Z3839,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1365,Z2268,Z2835⟩,⟨⟨(R u71 Z729 71),Z4068,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1539,Z2420,(R u121 Z2981 121)⟩,⟨Z933,(R u100 Z1773 100),(R Z2566 u58 58),Z3327⟩,⟨(R u7 Z1127 7),(R u71 Z1997 71),(R u100 Z2693 100),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u7 Z296 7),Z3718,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1181,(R u57 Z2080 57),Z2749⟩,⟨⟨Z580,Z3882,Z580,Z580⟩,Z1390,Z2315,Z2859⟩,⟨⟨(R Z791 u72 72),(R (R Z4115 u42 42) u106 106),(R Z791 u72 72),(R Z791 u72 72)⟩,(R u93 Z1575 93),(R Z2461 u64 64),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z982,(R u100 Z1839 100),(R Z2619 u59 59),Z3390⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3775,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1225 57),(R Z2195 u59 59),Z2780⟩,⟨⟨(R u6 Z648 6),Z4032,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1414,Z2359,Z2896⟩,⟨⟨Z847,Z4133,Z847,Z847⟩,(R u94 Z1629 94),Z2484,Z3245⟩,⟨(R u93 Z1041 93),Z1890,Z2651,Z3495⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3817,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1295 u30 30) u58 58),Z2233,Z2814⟩,⟨⟨(R u7 Z695 7),Z4053,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u93 Z1466 93),Z2399,(R u121 Z2932 121)⟩,⟨⟨Z898,Z4152,Z898,Z898⟩,(R u65 Z1685 65),(R u121 Z2523 121),Z3309⟩,⟨(R u94 (R u70 Z1097 70) 94),(R u7 Z1965 7),(R u100 Z2681 100),Z3563⟩⟩,⟨⟨⟨Z528,Z3860,Z528,Z528⟩,(R Z1373 u123 123),Z2277,Z2839⟩,⟨⟨Z739,Z4072,Z739,Z739⟩,Z1544,Z2425,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z942,(R u100 Z1778 100),Z2583,Z3335⟩,⟨(R u71 Z1142 71),(R u71 Z2003 71),Z2712,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
