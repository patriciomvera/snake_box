import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438324271) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 3408215) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 126458065109076) (lf 140200551866543) (lf 140200551866543)) (lf 121510733373595)) (node (node (lf 1302663) (lf 16711884985) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 3252619) (lf 58827831894059) (lf 58827831894059)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 118207768879251) (lf 3293453) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288703017) (lf 1105972) (lf 3288703017) (lf 3288703017)) (lf 15906513101) (lf 128108474425509)) (node (node (lf 6241361947) (lf 3457327) (lf 6241361947) (lf 6241361947)) (node (lf 3825639465) (lf 117657945423896) (lf 3825639465) (lf 3825639465)) (lf 120960776315076) (lf 109411845445267746617638954))) (node (node (node (lf 1089541) (lf 140203773485231) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 3342687) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441185969645944864) (lf 125358956118106) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 12839352759550854397980)) (node (node (lf 1204243) (lf 1720444884832075870) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 1105925) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1044949476048404616) (lf 53332555800657)) (node (node (lf 48930482233367) (lf 3227927) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691405331) (lf 15436144742) (lf 3691405331) (lf 3691405331)) (lf 14027448523) (lf 13208364209916567371846)) (node (node (lf 14832607389) (lf 3522871) (lf 14832607389) (lf 14832607389)) (node (lf 94905178124557991190806554) (lf 15033172008) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 122609976533143) (lf 1071985919098699946))) (node (node (node (lf 1368199) (lf 13577312605488510992464) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 3424615) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235375299) (lf 131956697071716) (lf 15235375299) (lf 15235375299)) (lf 139103053717661)) (node (node (lf 46730922074131) (lf 16980582625) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 12483338298) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 15101272273)) (node (node (lf 7969822190145161576584) (lf 3408159) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93091568025198314593337380) (lf 1187892) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14027448525) (lf 1908841)) (node (node (lf 14966595743) (lf 3547567) (lf 14966595743) (lf 14966595743)) (node (lf 1548349) (lf 15704342580) (lf 1548349) (lf 1548349)) (lf 15101272279) (lf 139104127639781))) (node (node (node (lf 1679505) (lf 958547) (lf 1679505) (lf 1679505)) (node (lf 57727649128487) (lf 3342701) (lf 57727649128487) (lf 57727649128487)) (node (lf 15369674949) (lf 2064632) (lf 15369674949) (lf 15369674949)) (lf 69825364451415)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 91277957943850287122169894) (lf 16107217008) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5167996997) (lf 15772475619)) (node (node (lf 102815008792731) (lf 3375401) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091735) (lf 15436226662) (lf 105015777091735) (lf 105015777091735)) (lf 1744981) (lf 16712016101)) (node (node (lf 87046200935750735069642768) (lf 3260747) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228341815) (lf 139650191573046) (lf 4228341815) (lf 4228341815)) (lf 52233044189259) (lf 9298226494919463764140)))) (node (node (node (node (lf 548899) (lf 132507192090855) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 3539287) (lf 15235080355) (lf 15235080355)) (node (lf 860289795624386718) (lf 16913170516) (lf 860289795624386718) (lf 860289795624386718)) (lf 999920078253801626)) (node (node (lf 1695903) (lf 8523833435) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 3195259) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14027382981) (lf 140202699579551)) (node (node (lf 100615985488019) (lf 3244303) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494582086001678942224) (lf 12483354682) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8707854109071898132676) (lf 128108474179749)) (node (node (lf 4093878293) (lf 3309873) (lf 4093878293) (lf 4093878293)) (node (lf 136901614297241) (lf 126454038577176) (lf 136901614297241) (lf 136901614297241)) (lf 990910679573102740) (lf 131407546245323))) (node (node (node (lf 565253) (lf 9372026984762366017710) (lf 565253) (lf 565253)) (node (lf 94569074278532) (lf 3473761) (lf 94569074278532) (lf 94569074278532)) (node (lf 4765294659) (lf 16644784218) (lf 4765294659) (lf 4765294659)) (lf 123709890977949)) (node (node (lf 3422740499) (lf 14093884496544365527102) (lf 3422740499) (lf 3422740499)) (node (lf 3288703019) (lf 1187845) (lf 3288703019) (lf 3288703019)) (lf 1663051) (lf 12986944728738600517712)) (node (node (lf 84628054252200188107210760) (lf 3424537) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12282388643) (lf 16107233392) (lf 12282388643) (lf 12282388643)) (lf 13893198023) (lf 13208364209916567142438)) (node (node (lf 2214846487) (lf 3506491) (lf 2214846487) (lf 2214846487)) (node (lf 103916399648939) (lf 16107044904) (lf 103916399648939) (lf 103916399648939)) (lf 999917878962077846) (lf 62129722712109))) (node (node (node (lf 9740061023700435124228) (lf 13577312605488242360368) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617059360931) (lf 3211625) (lf 100617059360931) (lf 100617059360931)) (node (lf 55531042021443) (lf 128658296356966) (lf 55531042021443) (lf 55531042021443)) (lf 9298167940976408625308)) (node (node (lf 46731190542357) (lf 139654890127584) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 14362386518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314784459) (lf 7181475939)) (node (node (lf 50029859676187) (lf 3211553) (lf 50029859676187) (lf 50029859676187)) (node (lf 93091568025198314593222676) (lf 12483436602) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16174948557) (lf 62129454227497)) (node (node (lf 12819095703) (lf 3178821) (lf 12819095703) (lf 12819095703)) (node (lf 33539064504365) (lf 17046683700) (lf 33539064504365) (lf 33539064504365)) (lf 14564384921) (lf 139104127639725))) (node (node (node (lf 1679517) (lf 1007667) (lf 1679517) (lf 1679517)) (node (lf 57727649128457) (lf 3408241) (lf 57727649128457) (lf 57727649128457)) (lf 47834057990211) (lf 69825364418639)) (node (node (lf 30238650343447) (lf 3514795) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 2064517) (lf 11745452199) (lf 11745452199)) (lf 6241787981) (lf 15772442787)) (node (node (lf 120409073885339) (lf 3506473) (lf 120409073885339) (lf 120409073885339)) (node (lf 855785096552530086) (lf 16107315312) (lf 855785096552530086) (lf 855785096552530086)) (lf 48933972254741) (lf 61030211084387)) (node (node (lf 1335331) (lf 3178833) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 123157785346106) (lf 4228309039) (lf 4228309039)) (lf 52232909905947) (lf 69826572574827)))) (node (node (node (node (lf 1597573) (lf 132507192058063) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 3440987) (lf 1351717) (lf 1351717)) (node (lf 1144019320927797406) (lf 125358687682646) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 53332555817045)) (node (node (lf 139273) (lf 8255135803) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 3359103) (lf 129204227498147) (lf 129204227498147)) (lf 15638143175) (lf 9371954918371161129118)) (node (node (lf 6715326495144419672198) (lf 3424531) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 131953275011216) (lf 14362402902) (lf 131953275011216) (lf 131953275011216)) (lf 6376005711) (lf 1044961022799544484)) (node (node (lf 10537361557) (lf 3473717) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 16912678936) (lf 1531963) (lf 1531963)) (lf 52232641470487) (lf 131407411962059))) (node (node (node (lf 1613957) (lf 9372022478413690945710) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 3375461) (lf 30239321546787) (lf 30239321546787)) (node (lf 6644359235) (lf 126458870415456) (lf 6644359235) (lf 6644359235)) (lf 139103053766861)) (node (node (lf 10403094675) (lf 140203773386943) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 10201636888) (lf 7315267629) (lf 7315267629)) (lf 58829979623499) (lf 12986944728738332016672)) (node (node (lf 101715094462601) (lf 3162395) (lf 101715094462601) (lf 101715094462601)) (node (lf 837769598262853778) (lf 2064519) (lf 837769598262853778) (lf 837769598262853778)) (lf 16040714439) (lf 131407143526599)) (node (node (lf 4228112411) (lf 3309887) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 12214255668) (lf 105015911276699) (lf 105015911276699)) (lf 48934106603545) (lf 62129722662957))) (node (node (node (lf 630801) (lf 132507192074417) (lf 630801) (lf 630801)) (node (lf 819750800901554310) (lf 3391851) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758931139) (lf 139653412798566) (lf 13758931139) (lf 13758931139)) (lf 69825498701915)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 15033475168) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 6913024067)) (node (node (lf 32437673615379) (lf 3522851) (lf 32437673615379) (lf 32437673615379)) (node (lf 93694038668630720082395158) (lf 14362484822) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6107603027) (lf 132506789404901)) (node (node (lf 1318945) (lf 3342661) (lf 1318945) (lf 1318945)) (node (lf 11658617006051033448476) (lf 119858981978166) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 123709622493337) (lf 139104396091597))) (node (node (node (lf 385041) (lf 13651140117477859147826) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 3506545) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12027736546106338197510) (lf 123710025195727)) (node (node (lf 47830836371475) (lf 3211529) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 1187847) (lf 16040452263) (lf 16040452263)) (lf 7315628109) (lf 59930162274341)) (node (node (lf 120409073868947) (lf 3244331) (lf 120409073868947) (lf 120409073868947)) (node (lf 855784546461073558) (lf 2064529) (lf 855784546461073558) (lf 855784546461073558)) (lf 102762974726248130400632852) (lf 67627280850987)) (node (node (lf 2886000675) (lf 3342673) (lf 2886000675) (lf 2886000675)) (node (lf 8523341855) (lf 131953878499386) (lf 8523341855) (lf 8523341855)) (lf 104576584825608357357961290) (lf 62129856897103)))) (node (node (node (node (lf 1335443) (lf 140203773485287) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3178845) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228259873) (lf 16644751446) (lf 4228259873) (lf 4228259873)) (lf 51133398294557)) (node (node (lf 1187977) (lf 16980353213) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 3473791) (lf 129205167055019) (lf 129205167055019)) (lf 15638143173) (lf 53332690051105)) (node (node (lf 1253401) (lf 3227925) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 15033491552) (lf 3557187619) (lf 3557187619)) (lf 7449731147) (lf 57731273482279)) (node (node (lf 12684894365) (lf 3408183) (lf 12684894365) (lf 12684894365)) (node (lf 94905178124558541550665770) (lf 12482723880) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12617996333166656897046) (lf 1071986469458690250))) (node (node (node (lf 319495) (lf 62129856913457) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 3506533) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624713411) (lf 16913268832) (lf 13624713411) (lf 13624713411)) (lf 123709890928797)) (node (node (lf 12013756563) (lf 17114833121) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 1089588) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175256455500821782594) (lf 15101321425)) (node (node (lf 6789122479188201341064) (lf 3391773) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 10201735192) (lf 33538661834773) (lf 33538661834773)) (lf 62128917192783) (lf 1071984270166999206)) (node (node (lf 86441664369572614550798358) (lf 3440961) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855787295844221082) (lf 14630469684) (lf 855787295844221082) (lf 855787295844221082)) (lf 123709622509781) (lf 132507057873125))) (node (node (node (lf 630829) (lf 16175145137) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 3539307) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840311491) (lf 139653681234026) (lf 125907840311491) (lf 125907840311491)) (lf 53332690001951)) (node (node (lf 702645114753925252) (lf 3252619) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449468971) (lf 15436128358) (lf 7449468971) (lf 7449468971)) (lf 1053962173263995074) (lf 15504023779)) (node (node (lf 10404224882845128286226) (lf 3162407) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835849238) (lf 15033573472) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5839151171) (lf 16175145191)) (node (node (lf 6509830175) (lf 3342663) (lf 6509830175) (lf 6509830175)) (node (lf 138551150198956) (lf 128655075131446) (lf 138551150198956) (lf 138551150198956)) (lf 16711950553) (lf 9298240007368016167116))) (node (node (node (lf 9961593105864873607174) (lf 7852564533) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438613270563) (lf 3424627) (lf 32438613270563) (lf 32438613270563)) (lf 14430101703) (lf 140202833862871)) (node (node (lf 84023517438318590189256710) (lf 3178765) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 26941189365801) (lf 10201653272) (lf 26941189365801) (lf 26941189365801)) (lf 14832738507) (lf 107598678058756990325784612)) (node (node (lf 1286173) (lf 3391789) (lf 1286173) (lf 1286173)) (node (lf 31339772813337) (lf 10200973336) (lf 31339772813337) (lf 31339772813337)) (lf 121510599237829) (lf 61030076604459)) (node (node (lf 6644129827) (lf 3473749) (lf 6644129827) (lf 6644129827)) (node (lf 96114251522628260181950494) (lf 117661971955796) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 104576584816600607743361050) (lf 69826438324327))))) (node (node (node (node (node (lf 286725) (lf 69826438291535) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 3424599) (lf 15235063971) (lf 15235063971)) (node (lf 140200551866527) (lf 128657088397396) (lf 140200551866527) (lf 140200551866527)) (lf 122610245001371)) (node (node (lf 1433735) (lf 136904835801273) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 3449251) (lf 58827831861283) (lf 58827831861283)) (lf 127008023044291) (lf 140202699612367)) (node (node (lf 100615985504407) (lf 3326221) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672361) (lf 12214255623) (lf 62125695672361) (lf 62125695672361)) (lf 14832738501) (lf 130307497681093)) (node (node (lf 2214830101) (lf 3522863) (lf 2214830101) (lf 2214830101)) (node (lf 3825639449) (lf 119856968712216) (lf 3825639449) (lf 3825639449)) (lf 120960776315028) (lf 109412288176133265261412394))) (node (node (node (lf 73733) (lf 140203773452495) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 3375457) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441185969377509408) (lf 126458467762266) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 123709890978005)) (node (node (lf 1543675923) (lf 1720444884832075838) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 1089543) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1044953874094915720) (lf 53332555800609)) (node (node (lf 48932092846103) (lf 3277079) (lf 48932092846103) (lf 48932092846103)) (node (lf 3959840803) (lf 15704342535) (lf 3959840803) (lf 3959840803)) (lf 14027448519) (lf 13208364209916567371814)) (node (node (lf 8117414157133615939732) (lf 3359035) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105016045559987) (lf 15301640232) (lf 105016045559987) (lf 105016045559987)) (lf 122060287959238) (lf 1941613))) (node (node (node (lf 1630343) (lf 13577312605488510992432) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 3457383) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1017924579749298371) (lf 16644866148) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 8265136760400524181660)) (node (node (lf 29139004465171) (lf 16980517089) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992677) (lf 14227767301) (lf 12684992677) (lf 12684992677)) (lf 129206509478091) (lf 8302034753247350751392)) (node (node (lf 7969822190145161560200) (lf 3490079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93091568025198314593337364) (lf 12214255633) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101206735) (lf 62129454243941)) (node (node (lf 10671579287) (lf 3391811) (lf 10671579287) (lf 10671579287)) (node (lf 4094124085) (lf 16107044916) (lf 4094124085) (lf 4094124085)) (lf 136904298930391) (lf 130307900350669))) (node (node (node (lf 1286277) (lf 958515) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 3285391) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 17047683198) (lf 125908377247941) (lf 125908377247941)) (lf 52232909938719)) (node (node (lf 17044108140563) (lf 3416479) (lf 17044108140563) (lf 17044108140563)) (node (lf 11879702695) (lf 2031621) (lf 11879702695) (lf 11879702695)) (lf 6241755211) (lf 15504007363)) (node (node (lf 120407194837147) (lf 3408169) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 15704342545) (lf 101717107859607) (lf 101717107859607)) (lf 51132995624981) (lf 16712081641)) (node (node (lf 1008894837821505680) (lf 3342667) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4228341807) (lf 116560715481146) (lf 4228341807) (lf 4228341807)) (lf 51133398278219) (lf 9298240007367613317292)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203907735787) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013887651) (lf 3227993) (lf 12013887651) (lf 12013887651)) (node (lf 1144019321196298414) (lf 139652204838996) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 120960977551514)) (node (node (lf 1695919) (lf 8523833403) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 3219847) (lf 102816082665643) (lf 102816082665643)) (lf 14564253893) (lf 9371954918371161194702)) (node (node (lf 118208171532435) (lf 3260687) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849709) (lf 14227767303) (lf 132503030849709) (lf 132503030849709)) (lf 1695823) (lf 130307497435301)) (node (node (lf 6241361941) (lf 3375413) (lf 6241361941) (lf 6241361941)) (node (lf 12416630936) (lf 128653061865496) (lf 12416630936) (lf 12416630936)) (lf 1761367) (lf 131407546245291))) (node (node (node (lf 1122437) (lf 8855513644349823500462) (lf 1122437) (lf 1122437)) (node (lf 125355399856260) (lf 3490145) (lf 125355399856260) (lf 125355399856260)) (node (lf 5033730115) (lf 16913219674) (lf 5033730115) (lf 5033730115)) (lf 121510733455565)) (node (node (lf 3422773267) (lf 17114718431) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 1089553) (lf 3020251173) (lf 3020251173)) (lf 43435877294147) (lf 106389051217826615441096736)) (node (node (lf 84628054252200188107194376) (lf 3473689) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12282388627) (lf 2031623) (lf 12282388627) (lf 12282388627)) (lf 14966972619) (lf 13208364209366475784230)) (node (node (lf 4228128799) (lf 3522875) (lf 4228128799) (lf 4228128799)) (node (lf 103916399648923) (lf 2031656) (lf 103916399648923) (lf 103916399648923)) (lf 122060220711062) (lf 59930565189709))) (node (node (node (lf 684626317392527492) (lf 13577312604388730732592) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338427555) (lf 3309929) (lf 127005338427555) (lf 127005338427555)) (node (lf 55531042086981) (lf 131956831289446) (lf 55531042086981) (lf 55531042086981)) (lf 1826911)) (node (node (lf 46732801155093) (lf 139654621692128) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 14630469637) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 6778806339)) (node (node (lf 32437539397651) (lf 3277089) (lf 32437539397651) (lf 32437539397651)) (node (lf 1499191) (lf 14227767313) (lf 1499191) (lf 1499191)) (lf 16175079633) (lf 1621353597059760168)) (node (node (lf 14966579351) (lf 3195205) (lf 14966579351) (lf 14966579351)) (node (lf 33539064504349) (lf 102266795671606) (lf 33539064504349) (lf 33539064504349)) (lf 136903762043033) (lf 139104396091621))) (node (node (node (lf 1679533) (lf 811091) (lf 1679533) (lf 1679533)) (node (lf 89462576903014139050622984) (lf 3441009) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687883331) (lf 69825364418591)) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 17046683653) (lf 12819226795) (lf 12819226795)) (lf 7315529805) (lf 8634112179769926238370)) (node (node (lf 102815008776339) (lf 3522857) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096552530070) (lf 2031633) (lf 855785096552530070) (lf 855785096552530070)) (lf 51132995510293) (lf 61030211084363)) (node (node (lf 2617548835) (lf 3211601) (lf 2617548835) (lf 2617548835)) (node (lf 4228309023) (lf 125356808634426) (lf 4228309023) (lf 4228309023)) (lf 52232909840411) (lf 62129856929871)))) (node (node (node (node (lf 1204359) (lf 132507192058031) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 3473755) (lf 29139809902627) (lf 29139809902627)) (node (lf 4228358193) (lf 126458199326806) (lf 4228358193) (lf 4228358193)) (lf 53332555817037)) (node (node (lf 270353) (lf 13946306040904549089338) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 3383707) (lf 129205167038635) (lf 129205167038635)) (lf 15637995657) (lf 9371954918370892693662)) (node (node (lf 7895918115861830975622) (lf 3522835) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 14630469639) (lf 1466419) (lf 1466419)) (lf 7449747535) (lf 1062975421309026468)) (node (node (lf 12684861595) (lf 3506485) (lf 12684861595) (lf 12684861595)) (node (lf 34638710399019) (lf 139648178307096) (lf 34638710399019) (lf 34638710399019)) (lf 47834326425623) (lf 131407411962027))) (node (node (node (lf 1105927) (lf 1974385) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 3391845) (lf 56627600613411) (lf 56627600613411)) (node (lf 6644392003) (lf 128657893703776) (lf 6644392003) (lf 6644392003)) (lf 139103053766813)) (node (node (lf 12013707411) (lf 140203706269886) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 327685) (lf 4094009381) (lf 4094009381)) (lf 58829174300739) (lf 12986944727638820388896)) (node (node (lf 88520954912905) (lf 3195163) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638579237) (lf 17046683655) (lf 31339638579237) (lf 31339638579237)) (lf 16040845519) (lf 127008828350631)) (node (node (lf 6375596059) (lf 3350935) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 12482723892) (lf 105015911211163) (lf 105015911211163)) (lf 53332287348761) (lf 13429734148749316948012))) (node (node (node (lf 237573) (lf 16175194321) (lf 237573) (lf 237573)) (node (lf 1035923583015338118) (lf 3441003) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295802051) (lf 131957099724906) (lf 14295802051) (lf 14295802051)) (lf 53332690034719)) (node (node (lf 117108257235091) (lf 3195139) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 15301640197) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 6913024035)) (node (node (lf 50029859659795) (lf 3178789) (lf 50029859659795) (lf 50029859659795)) (node (lf 11437260579666835947558) (lf 14630469649) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5704933443) (lf 136904835916005)) (node (node (lf 53328528793629) (lf 3162439) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021037) (lf 123157516910646) (lf 139100906021037) (lf 139100906021037)) (lf 16711885013) (lf 139104396091565))) (node (node (node (lf 647185) (lf 1859763) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 3539313) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13893165251) (lf 140202833862875)) (node (node (lf 47832446984211) (lf 3227913) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 1105937) (lf 16040583343) (lf 16040583343)) (lf 100344827939109294114947140) (lf 107598678076773038304280644)) (node (node (lf 837756402579759250) (lf 3260715) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 17046683665) (lf 1515577) (lf 1515577)) (lf 102762974708232082422267924) (lf 59930564976683)) (node (node (lf 3422871587) (lf 3375445) (lf 3422871587) (lf 3422871587)) (node (lf 69823216705591) (lf 16644522042) (lf 69823216705591) (lf 69823216705591)) (lf 104575551798932480008470554) (lf 62129856897071)))) (node (node (node (node (lf 1597587) (lf 131407411994831) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3277149) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094042145) (lf 16913186902) (lf 4094042145) (lf 4094042145)) (lf 53332555767885)) (node (node (lf 1319057) (lf 139104060407996) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 3506559) (lf 129205167022243) (lf 129205167022243)) (lf 15637979273) (lf 53332690018385)) (node (node (lf 18143619768341) (lf 3277077) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 15301640199) (lf 3557187603) (lf 3557187603)) (lf 6375989319) (lf 61029808365639)) (node (node (lf 14832378013) (lf 3424567) (lf 14832378013) (lf 14832378013)) (node (lf 94905178124558541550665754) (lf 14227767336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12617969311018801217558) (lf 1071986469458690218))) (node (node (node (lf 581639) (lf 62129856716849) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 3539301) (lf 30239724199971) (lf 30239724199971)) (node (lf 15235326147) (lf 139653010145376) (lf 15235326147) (lf 15235326147)) (lf 139103322218701)) (node (node (lf 801725406134829203) (lf 17114800369) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11611234469) (lf 12214255621) (lf 11611234469) (lf 11611234469)) (lf 12175328513094859710530) (lf 15101321377)) (node (node (lf 7969714099905612644488) (lf 3440925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 29140480991253) (lf 327697) (lf 29140480991253) (lf 29140480991253)) (lf 62128917192781) (lf 1044962122311188646)) (node (node (lf 10805829787) (lf 3473729) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844155546) (lf 15033172020) (lf 855787295844155546) (lf 855787295844155546)) (lf 14564384981) (lf 139104396091627))) (node (node (node (lf 9887797121271134814212) (lf 8892402629997261095088) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174565) (lf 3178861) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377182403) (lf 16644964464) (lf 125908377182403) (lf 125908377182403)) (lf 69825498701903)) (node (node (lf 954846693886673028) (lf 3260675) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228243495) (lf 15704342533) (lf 4228243495) (lf 4228243495)) (lf 1053962173398212802) (lf 15772459235)) (node (node (lf 10404368998033204142098) (lf 3211559) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107957927) (lf 15301640209) (lf 101717107957927) (lf 101717107957927)) (lf 5839151123) (lf 16712016103)) (node (node (lf 53328528777241) (lf 3162443) (lf 53328528777241) (lf 53328528777241)) (node (lf 138551150198940) (lf 131953610063926) (lf 138551150198940) (lf 138551150198940)) (lf 15101272217) (lf 9298240007368016167084))) (node (node (node (lf 1302673) (lf 7852433461) (lf 1302673) (lf 1302673)) (node (lf 58826892337187) (lf 3473779) (lf 58826892337187) (lf 58826892337187)) (lf 15503843527) (lf 123710025162911)) (node (node (lf 84023517546408279781031942) (lf 3195149) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719401) (lf 327687) (lf 3288719401) (lf 3288719401)) (lf 15906480331) (lf 107598678076771388835266596)) (node (node (lf 2214830107) (lf 3440941) (lf 2214830107) (lf 2214830107)) (node (lf 3825655849) (lf 100065759117336) (lf 3825655849) (lf 3825655849)) (lf 121510599237781) (lf 58830516477995)) (node (node (lf 87650737709102135901454371) (lf 3490133) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911309487) (lf 119860995244116) (lf 105015911309487) (lf 105015911309487)) (lf 104576584825607806998102042) (lf 61030076833871))))) (node (node (node (node (node (lf 286739) (lf 69826438291503) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 3473751) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833775) (lf 131955623329876) (lf 140200551833775) (lf 140200551833775)) (lf 122060556427466)) (node (node (lf 1695879) (lf 136904768684216) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 3162491) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023109831) (lf 140202699612319)) (node (node (lf 118208171548823) (lf 3162383) (lf 118208171548823) (lf 118208171548823)) (node (lf 7583703085) (lf 12214919222) (lf 7583703085) (lf 7583703085)) (lf 15906480325) (lf 125909316706469)) (node (node (lf 4093911069) (lf 3178801) (lf 4093911069) (lf 4093911069)) (node (lf 31339638497305) (lf 123155503644696) (lf 31339638497305) (lf 31339638497305)) (lf 118761551593620) (lf 109412288167125515646877738))) (node (node (node (lf 172037) (lf 140203773452463) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 3408225) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441184869865881632) (lf 128657491050586) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 123709890977997)) (node (node (lf 1812111379) (lf 1720444884831944766) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 1106053) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1044953874766020744) (lf 53332555735073)) (node (node (lf 84628054252200188107210772) (lf 3375385) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959840787) (lf 15704580202) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 108202919607636519910162470)) (node (node (lf 1302559) (lf 3391803) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 15435874344) (lf 105016045559979) (lf 105016045559979)) (lf 122060287959190) (lf 62129722712165))) (node (node (node (lf 1122313) (lf 111225344864161882050265136) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 3506535) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 16913301604) (lf 1613893) (lf 1613893)) (lf 9298167940976811278492)) (node (node (lf 46732801122323) (lf 16712081633) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 14228168788) (lf 15906218149) (lf 15906218149)) (lf 120410282221763) (lf 1859683)) (node (node (lf 1269787) (lf 3522847) (lf 1269787) (lf 1269787)) (node (lf 93091568007182266614972436) (lf 12215001142) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16174948559) (lf 57731273498665)) (node (node (lf 12819095707) (lf 3424579) (lf 12819095707) (lf 12819095707)) (node (lf 4094124077) (lf 2031668) (lf 4094124077) (lf 4094124077)) (lf 123709622509721) (lf 130307900350637))) (node (node (node (lf 1679493) (lf 1007715) (lf 1679493) (lf 1679493)) (node (lf 57727649128485) (lf 3342703) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 17047715966) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69825364451407)) (node (node (lf 30238247673875) (lf 3449251) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 2031749) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 15504007331)) (node (node (lf 102814874558611) (lf 3424553) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 15704662122) (lf 105015642841239) (lf 105015642841239)) (lf 46734814781461) (lf 1117024664621465828)) (node (node (lf 1008894837821472912) (lf 3391821) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228341791) (lf 117660227125306) (lf 4228341791) (lf 4228341791)) (lf 51133398278171) (lf 1957999)))) (node (node (node (node (lf 1204357) (lf 132507192090831) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 3359067) (lf 15235113123) (lf 15235113123)) (node (lf 1144019321196298398) (lf 119861129461846) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 122060489179290)) (node (node (lf 927837191354318982) (lf 8255266907) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 3342715) (lf 129204361732267) (lf 129204361732267)) (lf 15637995717) (lf 8265145767599913156766)) (node (node (lf 118209782145171) (lf 3293455) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318457409680) (lf 14228185172) (lf 97318457409680) (lf 97318457409680)) (lf 5436465227) (lf 1062977070778040516)) (node (node (lf 6241624093) (lf 3391797) (lf 6241624093) (lf 6241624093)) (node (lf 16644513974) (lf 131951596797976) (lf 16644513974) (lf 16644513974)) (lf 52232775721031) (lf 130307900334283))) (node (node (node (lf 1220741) (lf 9372026984762365821102) (lf 1220741) (lf 1220741)) (node (lf 125355869642884) (lf 3514795) (lf 125355869642884) (lf 125355869642884)) (node (lf 6644342851) (lf 139652607492186) (lf 6644342851) (lf 6644342851)) (lf 139103053766869)) (node (node (lf 82814444134824463330082835) (lf 17114718399) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234859) (lf 1187973) (lf 7315234859) (lf 7315234859)) (lf 58829174317131) (lf 12986944728738600517664)) (node (node (lf 84122774184073) (lf 3490073) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824099) (lf 2031751) (lf 12550824099) (lf 12550824099)) (lf 16040714443) (lf 128108608643271)) (node (node (lf 6375612447) (lf 3195197) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 2064424) (lf 103916399583387) (lf 103916399583387)) (lf 1777753) (lf 59930565189677))) (node (node (node (lf 237585) (lf 16175194349) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 3342697) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953868503918561476612) (lf 16644882534) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 53332690034775)) (node (node (lf 46732801187861) (lf 138555110064352) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 14630821978) (lf 3288719403) (lf 3288719403)) (lf 129206509461699) (lf 6778806307)) (node (node (lf 50029725442067) (lf 3359011) (lf 50029725442067) (lf 50029725442067)) (node (lf 31339772796951) (lf 14228267092) (lf 31339772796951) (lf 31339772796951)) (lf 8855446076609906966672) (lf 1621357445551800360)) (node (node (lf 14966841503) (lf 3227973) (lf 14966841503) (lf 14966841503)) (node (lf 4094074925) (lf 116560447045686) (lf 4094074925) (lf 4094074925)) (lf 15101272277) (lf 132507057823949))) (node (node (node (lf 918828892453732484) (lf 811059) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582308) (lf 3457393) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687948871) (lf 105784551419033653416149022)) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 17046741118) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 1876069)) (node (node (lf 120407194820755) (lf 3162411) (lf 120407194820755) (lf 120407194820755)) (node (lf 828762948696850582) (lf 2031761) (lf 828762948696850582) (lf 828762948696850582)) (lf 102762974726248130400632900) (lf 61030211084331)) (node (node (lf 2885984291) (lf 3244369) (lf 2885984291) (lf 2885984291)) (node (lf 8523341879) (lf 126456320278586) (lf 8523341879) (lf 8523341879)) (lf 67626341195803) (lf 62129856929839)))) (node (node (node (node (lf 1335431) (lf 140203907735759) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 3490139) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228358177) (lf 128657222615126) (lf 4228358177) (lf 4228358177)) (lf 53332555816989)) (node (node (lf 401425) (lf 16980484317) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 3408255) (lf 102816082649251) (lf 102816082649251)) (lf 15638077637) (lf 1843297)) (node (node (lf 7896026202252887867526) (lf 3178773) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691421747) (lf 14630838362) (lf 3691421747) (lf 3691421747)) (lf 5302214727) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 3522869) (lf 14832345243) (lf 14832345243)) (node (lf 34638710399003) (lf 426024) (lf 34638710399003) (lf 34638710399003)) (lf 12617996333166656897094) (lf 131407411765419))) (node (node (node (lf 73735) (lf 62129856946257) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 3424613) (lf 30239724216359) (lf 30239724216359)) (node (lf 97322144410151951708749891) (lf 131956428636256) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 123709890928845)) (node (node (lf 10403111059) (lf 17114833145) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 1089576) (lf 7315234853) (lf 7315234853)) (lf 58829979639883) (lf 15101321437)) (node (node (lf 101715094446217) (lf 3244315) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579221) (lf 17046757502) (lf 31339638579221) (lf 31339638579221)) (lf 8781650092566125297862) (lf 131407143297191)) (node (node (lf 4228112407) (lf 3375425) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 14227767348) (lf 102816351084699) (lf 102816351084699)) (lf 53332287332377) (lf 13429720636300764741676))) (node (node (node (lf 368645) (lf 16175177961) (lf 368645) (lf 368645)) (node (lf 1035927981061849222) (lf 3457387) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15369543875) (lf 16644915306) (lf 15369543875) (lf 15369543875)) (lf 53332690001999)) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 15301910628) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 7181459523)) (node (node (lf 50031738740763) (lf 3227941) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835947542) (lf 14630920282) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5704933395) (lf 15638257893)) (node (node (lf 2214846489) (lf 3211591) (lf 2214846489) (lf 2214846489)) (node (lf 139100906021021) (lf 125356540198966) (lf 139100906021021) (lf 139100906021021)) (lf 14564368537) (lf 139104127590605))) (node (node (node (lf 385055) (lf 1851570) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 3359091) (lf 1400875) (lf 1400875)) (lf 14430036163) (lf 123710025195679)) (node (node (lf 47832447049751) (lf 3293449) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 1187975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 107598678076773038304280612)) (node (node (lf 981871590655615122) (lf 3309867) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825655861) (lf 17046839422) (lf 3825655861) (lf 3825655861)) (lf 102762974726246480931749908) (lf 61030076801099)) (node (node (lf 6644097059) (lf 3391829) (lf 6644097059) (lf 6644097059)) (node (lf 69823216672815) (lf 16912957498) (lf 69823216672815) (lf 69823216672815)) (lf 104576584825608357357961242) (lf 69826572574799)))) (node (node (node (node (lf 1597603) (lf 131407411994799) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3342685) (lf 55528357437477) (lf 55528357437477)) (node (lf 1441185969646010416) (lf 139652339056726) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 53332555767837)) (node (node (lf 1450129) (lf 2089087) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 3539327) (lf 837765199746654370) (lf 837765199746654370)) (lf 1044953874766020804) (lf 53332690018337)) (node (node (lf 13745439023113) (lf 3162391) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959873587) (lf 15301927012) (lf 3959873587) (lf 3959873587)) (lf 7449731143) (lf 61029808365607)) (node (node (lf 12684861589) (lf 3473719) (lf 12684861589) (lf 12684861589)) (node (lf 94905178124558541550600218) (lf 14362001448) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12617996333166656798742) (lf 1071986469458493610))) (node (node (node (lf 1122439) (lf 62129722499121) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 3359079) (lf 56628003266595) (lf 56628003266595)) (node (lf 13624729795) (lf 126459138850916) (lf 13624729795) (lf 13624729795)) (lf 139103322218653)) (node (node (lf 1220629) (lf 17114800353) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 12214902838) (lf 12684992683) (lf 12684992683)) (lf 12175328519692063703115) (lf 15101305041)) (node (node (lf 7969822190145161576596) (lf 3490077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 64325524299813) (lf 1187880) (lf 64325524299813) (lf 64325524299813)) (lf 12396644407632502292496) (lf 1071984270166769830)) (node (node (lf 10805829783) (lf 3506497) (lf 10805829783) (lf 10805829783)) (node (lf 846779546229620890) (lf 15301640244) (lf 846779546229620890) (lf 846779546229620890)) (lf 136903762043093) (lf 132507057873101))) (node (node (node (lf 1286289) (lf 1007733) (lf 1286289) (lf 1286289)) (node (lf 57727112241189) (lf 3195245) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295867589) (lf 16913399920) (lf 14295867589) (lf 14295867589)) (lf 69825498701855)) (node (node (lf 954848892909928580) (lf 3293443) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7449468967) (lf 15704563818) (lf 7449468967) (lf 7449468967)) (lf 1679437) (lf 15369789635)) (node (node (lf 10404369013426501156891) (lf 3227943) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101717107957911) (lf 15302008932) (lf 101717107957911) (lf 101717107957911)) (lf 6107586627) (lf 136905372803301)) (node (node (lf 6509830173) (lf 3195211) (lf 6509830173) (lf 6509830173)) (node (lf 138551150084252) (lf 16644489270) (lf 138551150084252) (lf 138551150084252)) (lf 16711884953) (lf 8855504637150434525356))) (node (node (node (lf 1433745) (lf 16712016089) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 3506547) (lf 58827831877675) (lf 58827831877675)) (lf 15503909063) (lf 122610245099727)) (node (node (lf 87421443301523) (lf 3244301) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688745) (lf 1105960) (lf 62125695688745) (lf 62125695688745)) (lf 14027432133) (lf 107598678076773038304034852)) (node (node (lf 1946378261) (lf 3522861) (lf 1946378261) (lf 1946378261)) (node (lf 3825655833) (lf 102264782405656) (lf 3825655833) (lf 3825655833)) (lf 119311307415701) (lf 109412288176133265261609034)) (node (node (lf 11208532131) (lf 3539285) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309471) (lf 123159530176596) (lf 105015911309471) (lf 105015911309471)) (lf 122610379350219) (lf 61030076833839))))) (node (node (node (node (node (lf 548883) (lf 110621361574202983892762670) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 3490135) (lf 12013854883) (lf 12013854883)) (node (lf 140200551833759) (lf 16644735060) (lf 140200551833759) (lf 140200551833759)) (lf 122060556427418)) (node (node (lf 1433759) (lf 8523833451) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 3187075) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486466157489704943750) (lf 140202699579599)) (node (node (lf 118209782161559) (lf 3211535) (lf 118209782161559) (lf 118209782161559)) (node (lf 7583703081) (lf 12482723847) (lf 7583703081) (lf 7583703081)) (lf 15906611405) (lf 130307766132933)) (node (node (lf 6241394717) (lf 3260721) (lf 6241394717) (lf 6241394717)) (node (lf 3825541145) (lf 125354526933016) (lf 3825541145) (lf 3825541145)) (lf 120960574849172) (lf 109412288176132714901618730))) (node (node (node (lf 303109) (lf 9372026984762366017742) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 3440993) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 131956025983066) (lf 1597507) (lf 1597507)) (lf 139103322218715)) (node (node (lf 1812127763) (lf 1720444884026638398) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 139269) (lf 1417261) (lf 1417261)) (lf 1044953874766004360) (lf 53332287299617)) (node (node (lf 84628054252196339615170568) (lf 3408153) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550856883) (lf 16107044871) (lf 12550856883) (lf 12550856883)) (lf 16040730831) (lf 13208337187768711561254)) (node (node (lf 2214846491) (lf 3440955) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559963) (lf 15704342568) (lf 105016045559963) (lf 105016045559963)) (lf 118761685827734) (lf 62129722712141))) (node (node (node (lf 9739988966106397196292) (lf 13577312605488510795824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 3539303) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412128323) (lf 139653278580836) (lf 46734412128323) (lf 46734412128323)) (lf 9298154428528259072156)) (node (node (lf 29139004497941) (lf 139654890193120) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 14362001413) (lf 15906349229) (lf 15906349229)) (lf 129206375243971) (lf 6913040483)) (node (node (lf 17044376608787) (lf 3178785) (lf 17044376608787) (lf 17044376608787)) (node (lf 93091568025196665124454420) (lf 12482723857) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15101206733) (lf 62129454243881)) (node (node (lf 14966579355) (lf 3490115) (lf 14966579355) (lf 14966579355)) (node (lf 4094124061) (lf 2064436) (lf 4094124061) (lf 4094124061)) (lf 16711885015) (lf 139104127639757))) (node (node (node (lf 1417373) (lf 1007699) (lf 1417373) (lf 1417373)) (node (lf 57727112224777) (lf 3375473) (lf 57727112224777) (lf 57727112224777)) (lf 1630279) (lf 69825364451359)) (node (node (lf 47830433718291) (lf 3482023) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 2064389) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 15772442819)) (node (node (lf 120407060603027) (lf 3457321) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 16107044881) (lf 105015642742935) (lf 105015642742935)) (lf 51133264076821) (lf 1925227)) (node (node (lf 1008894837687255184) (lf 3440973) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8523341883) (lf 119859250413626) (lf 8523341883) (lf 8523341883)) (lf 51133398212635) (lf 62129856929895)))) (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 3391835) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019321196232862) (lf 123159664394326) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1810525)) (node (node (lf 1187857) (lf 8255266875) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 3416479) (lf 102815948431523) (lf 102815948431523)) (lf 13356277897) (lf 9371954918371161194654)) (node (node (lf 118209782210711) (lf 3326223) (lf 118209782210711) (lf 118209782210711)) (node (lf 131953275027600) (lf 14362001415) (lf 131953275027600) (lf 131953275027600)) (lf 5436465223) (lf 1062977070778040484)) (node (node (lf 85837127663781805736280084) (lf 3424565) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16644513944) (lf 16644243480) (lf 16644513944) (lf 16644513944)) (lf 48934106488855) (lf 130307900334251))) (node (node (node (lf 1351813) (lf 9372026984762097385646) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 3539297) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 125359358771296) (lf 5033746499) (lf 5033746499)) (lf 121510733455517)) (node (node (lf 10134659219) (lf 17114587327) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 10200743941) (lf 3288703013) (lf 3288703013)) (lf 50032947060803) (lf 12986944728738600452128)) (node (node (lf 101715094462613) (lf 3522841) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824083) (lf 2064391) (lf 12550824083) (lf 12550824083)) (lf 14966972615) (lf 128108608643239)) (node (node (lf 2080595991) (lf 3277117) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 17046683688) (lf 105015911276715) (lf 105015911276715)) (lf 53332287348821) (lf 62129722662989))) (node (node (node (lf 368657) (lf 16175194345) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 3359083) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512599404548) (lf 16913317990) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 53332690034767)) (node (node (lf 83418980732527781374738436) (lf 3162371) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 15033171973) (lf 3288719399) (lf 3288719399)) (lf 129207314800843) (lf 7181492323)) (node (node (lf 50031738724379) (lf 3391779) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 14362001425) (lf 30239992635415) (lf 30239992635415)) (lf 5839167571) (lf 1621357445551783976)) (node (node (lf 8191210140627843104918) (lf 3293509) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094074909) (lf 117659958689846) (lf 4094074909) (lf 4094074909)) (lf 136904298930389) (lf 132507057823917))) (node (node (node (lf 253969) (lf 679987) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 3482023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12027664488512300269574) (lf 123710025195735)) (node (node (lf 30238650327059) (lf 3178761) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226791) (lf 139271) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3195179) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552431766) (lf 2064401) (lf 855785096552431766) (lf 855785096552431766)) (lf 102762089264516544363790356) (lf 59930565173323)) (node (node (lf 6644080675) (lf 3293521) (lf 6644080675) (lf 6644080675)) (node (lf 8523341871) (lf 128655343566906) (lf 8523341871) (lf 8523341871)) (lf 50033349713947) (lf 69826572574823)))) (node (node (node (node (lf 1597575) (lf 140203907735727) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 3539291) (lf 29140078338083) (lf 29140078338083)) (node (lf 4228325409) (lf 131955757547606) (lf 4228325409) (lf 4228325409)) (lf 51133398294605)) (node (node (lf 663569) (lf 16980484285) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 3441023) (lf 129204361715875) (lf 129204361715875)) (lf 14027366537) (lf 53332690051153)) (node (node (lf 7896026205551422750854) (lf 3195157) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 15033171975) (lf 3959857203) (lf 3959857203)) (lf 6375989323) (lf 1892455)) (node (node (lf 10805813397) (lf 3359031) (lf 10805813397) (lf 10805813397)) (node (lf 33539064422427) (lf 12214255656) (lf 33539064422427) (lf 33539064422427)) (lf 103366625961301253300994070) (lf 129207851638955))) (node (node (node (lf 188423) (lf 62129856946225) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 3457381) (lf 56628003282983) (lf 56628003282983)) (node (lf 13356277955) (lf 16644833376) (lf 13356277955) (lf 13356277955)) (lf 139103322218709)) (node (node (lf 12013723795) (lf 17114833137) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 425989) (lf 7315365933) (lf 7315365933)) (lf 58829979607107) (lf 15101321433)) (node (node (lf 119309428007061) (lf 3277083) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834789) (lf 10200743953) (lf 33538661834789) (lf 33538661834789)) (lf 1712209) (lf 1071984270166999238)) (node (node (lf 6375858207) (lf 3408193) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844221098) (lf 14362001460) (lf 855787295844221098) (lf 855787295844221098)) (lf 1549287205854937112) (lf 13429734148748914294828))) (node (node (node (lf 630813) (lf 16175177937) (lf 630813) (lf 630813)) (node (lf 1035927981531652230) (lf 3506539) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747289283) (lf 16913350762) (lf 117111747289283) (lf 117111747289283)) (lf 69825498701911)) (node (node (lf 117108525703317) (lf 3227907) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 15435874309) (lf 4228243499) (lf 4228243499)) (lf 1053962173398221003) (lf 7181459491)) (node (node (lf 50031738707987) (lf 3309861) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437233557518980268054) (lf 15033171985) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6107619411) (lf 136905372803303)) (node (node (lf 53328528793625) (lf 3227975) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916332482716) (lf 126456051843126) (lf 103916332482716) (lf 103916332482716)) (lf 136903762026649) (lf 139104127590573))) (node (node (node (lf 647215) (lf 7852564565) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 3391859) (lf 58827026571307) (lf 58827026571307)) (lf 15503777987) (lf 123710025162959)) (node (node (lf 84022336846697872777953286) (lf 3326217) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 10200743943) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 107598382910851810972958756)) (node (node (lf 981886983818403986) (lf 3375405) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772813353) (lf 10200875032) (lf 31339772813353) (lf 31339772813353)) (lf 102762974726248130400518164) (lf 61030076801067)) (node (node (lf 3422904355) (lf 3424597) (lf 3422904355) (lf 3422904355)) (node (lf 69823216672799) (lf 139650460008506) (lf 69823216672799) (lf 69823216672799)) (lf 104576584825608357357895706) (lf 69826572574767)))) (node (node (node (node (lf 873787397950718084) (lf 140203773485263) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3318163) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441185969646010400) (lf 123159932829786) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 12839366271999406604316)) (node (node (lf 1712273) (lf 69827243532351) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 57349) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 972891882010476680) (lf 53332689952801)) (node (node (lf 31337759301653) (lf 3211543) (lf 31337759301653) (lf 31337759301653)) (node (lf 3691405347) (lf 15435874311) (lf 3691405347) (lf 3691405347)) (lf 7449862223) (lf 61029808136231)) (node (node (lf 14832345237) (lf 3506487) (lf 14832345237) (lf 14832345237)) (node (lf 94905178115550791936065562) (lf 14630469672) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12617996332616565440534) (lf 1062978719843958954))) (node (node (node (lf 1237127) (lf 62129454063665) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 3408231) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235342531) (lf 128658162139236) (lf 15235342531) (lf 15235342531)) (lf 139103053717709)) (node (node (lf 29138736029715) (lf 16980582641) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 12482723845) (lf 15906218155) (lf 15906218155)) (lf 113813212455107) (lf 15101304993)) (node (node (lf 7969822186296669536392) (lf 3522845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93089501971846011145191444) (lf 426001) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 12396716465226540220432) (lf 1071983720075411622)) (node (node (lf 12819112095) (lf 3522881) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 15435874356) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311441764505) (lf 132507057873069))) (node (node (node (lf 1417361) (lf 958563) (lf 1417361) (lf 1417361)) (node (lf 31339370061863) (lf 3309933) (lf 31339370061863) (lf 31339370061863)) (node (lf 15369609413) (lf 139654083887216) (lf 15369609413) (lf 15369609413)) (lf 52232909938767)) (node (node (lf 954848893111279748) (lf 3326211) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 7449600047) (lf 16107044869) (lf 7449600047) (lf 7449600047)) (lf 5436448843) (lf 15369789603)) (node (node (lf 10404369013426501148690) (lf 3309863) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105015777091751) (lf 15435874321) (lf 105015777091751) (lf 105015777091751)) (lf 6107586579) (lf 16175145189)) (node (node (lf 6509830169) (lf 3244363) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 16912924726) (lf 1564735) (lf 1564735)) (lf 1794139) (lf 9298240007368015970476))) (node (node (node (lf 1695889) (lf 16712016057) (lf 1695889) (lf 1695889)) (node (lf 58827026554915) (lf 3539315) (lf 58827026554915) (lf 58827026554915)) (lf 118211393151171) (lf 140202699612375)) (node (node (lf 100615582834835) (lf 3260685) (lf 100615582834835) (lf 100615582834835)) (node (lf 7583703087) (lf 425991) (lf 7583703087) (lf 7583703087)) (lf 14832771277) (lf 128108474425541)) (node (node (lf 4093878299) (lf 3440943) (lf 4093878299) (lf 4093878299)) (node (lf 31339772715033) (lf 116558433779736) (lf 31339772715033) (lf 31339772715033)) (lf 121510330671253) (lf 109412288176133265261609002)) (node (node (lf 11476967587) (lf 3359063) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866551) (lf 125358553464916) (lf 140200551866551) (lf 140200551866551)) (lf 122610379350171) (lf 69826438324303))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x36662d68d5094672a3c5194d938fa601b26c3c353190e2582496ca2d125935ee0708d7b1b0e364c6afcd5f1b2f360c5754d939576364c5634d0f8b6a343a6c9c37d15c6364c5734d958ff21caa6c9cd79118222fc5758acf15be16d45618cfd19da119c23e864b15ae22943f78a9711ca266c520835310da1caa6c8c45d0b01363e4cb8d8d952626d26c3cac7157603846c34d8b950e24c26c4ca831371361e5718d8599f22b5c11c8ab29b0735e45734d7b95760df46908025004635ec0954d81839a10422bbc8a50a3e228a2b7c56f10c215da6bdc92911ca26e449288ed152206bc5738d7915d60fb4451842305a635ea6bfc07902b6241c6beca8b126535ee0298aa700022a7c45288a30a3e01e448388d51266056c3288acf11822b8a6bcc8b515c5345602980011a2935de268860a9aeb165428e88a09ae71fd44504d7184d62aca6b7c32706d535b61378ab29ad700a40128d689a3b2b3c68e8ae29ad3153c2b94d6791ce259a6b2c87113162a4c53a4d638cfa133c3064d618fae01b26afc1af00a6000454f83e707da056407d89331516247a6aec6d90ea61cda6adcd27131535662de888499a309bc6688a909aaf231445187ef15bd355623e85a89aa71d4c4424d5188fa169a6a7c027004a0c541a283531a9b321c4c54d4b91c628fa6a4c6511149351e32585a49a8b1a042d54d4389a218326a0c6230c0d265647589949a7f2a3c4c683449a7b23a44fd4d3b88ce169a69cc5731a6f28dc53789f89a6b0d14699c9fb1a6328b44c94d2f951e27d2696c5c7110934ae37c8d29997a2642693ca931521349633f85aa9a471b1c37c4d2195c6077c68fcacf1a3b23045734d1b86560ca400f4d19954e000c54f8d1780f2091c484895d950225721a4c8c5159d0cfe19f8863069134560ac889102b5268e47689a29a270c9c1b88aa915420ff41fd808c9a230c5c013802507860cfa687cac31a1b11f467e4d0b88ce33f2684c75f08c2129a683c46d0b2a147c3904d0594062a0c54b4d038db2340623e873a93af2a044eb465f8aae197c236859499ff1654233873b0d8a1b64438887915a533f62dd85a699f71d5439d4cf988fa171c2d34cf7926e25ce531897299eb0c541bb8239068a1c9c679c98b19e32a4c51e4cef8d8e1bd2676c5bd0b4933ae18a8a91152e23b4472898b136a266c1a1841f02360d52674c2cd0509339e21584e10972113c4ed8a871391337e2988cde99cb2094298808c99c70a6c3d04ce18d921e943bf4a4f9526293a66fc2f301193376372801e99b71b243c34cd989f60afc0364cd786ea1d0c43283070472087c3918cd584da334e51e8cd195262582667c3ab0c0d333614583ba99971b9443a4cc98dbe21d2663c0f501e63282662cb8501962eea661c3530e4632b64ce8ca394de290a650c23f048231ce639800a9907320c6198c39110e328a641cc831959326620186891165320e61c8c8319320a6414d829316b22c6456888891942307c26884cf0992007c046806d02e20cbc3198cc1877207343034cbf82e2181a65ec8e7146d32ee0768354997308e41a94c9d993e27fa641cc9905320a4c5ac8b1915a232746418c3b111230e460f816f02e205a40468c8f190201b43cc86310a661812652c5ad0b4631a264ecc99052632746524cb5875e21d264ecb5915a2182c61c8c9d0c6601b2654c6e110e9327e47689f29917002c1108c8a993b18c43054c9996b22b4464c8c9f10e60ef46548c9d1876222461c8c1f07aa0f4c3058cb38c6201b264ecca91932327c43983bd077e2d6458c8ad10806327465c879c9953326464f8873077a0efc5ac8b1915a2328461d8403080202342618cb2993f32645ac8b1915a2327c61d8cb5193a1e8465d83bd07760cb41978ca9003d32ee58c8b59193e30ec65a8c9d0f362b4465c4cb5993e30ec64c8b5916322b4420183bb077e0cb4197801f196a1e7c65ccc39196f0f546404cb596b22b442638cb398720f541e9806c993f32645ac8b1915a2222461c8c1f193e134465083bd19630cb4197801e994330e41ea8ca0993f1e7c64086330c1532665ac8b1915a232640c98ca502de05c46478caf193a30ec6508c391902327a657c79b0f420b1c27d806c993332640b88ca4995b30ec641cc831871326664c8c36994f17242d34c9995a22c64653832d003e32b45ac8ad102d232646484ca795a22c646478b59076e0714653879b0f4213ec654801f195a05a4267806d011a0b14177820e995b307c4448cab987622d461c4ca996b22c6426884cd183e023444484011875329e0e28b5916322b44179808d103e14b461d8c9f111230e460f81691901329660f8c391112328e6418c3a99432d6456888891872307c1e984c900d9327e5ac8b1915a21e7c3ce86e70dd2007c0b8816b183e222461d8c9d9042207c0464c9b920e23ee02d88d511f532666408c38992f1f9c3914c9591a20314649c8cf0015324637384d10f3d323e37386e9003d32360058c8b80b6233c54388f899132a1c4674c879526265a642c905150e27a2641c8b5186d32063e487c700d931fe2678c7d8d06181263dc3f3114531e623e85a298ef11cc63ac4cb088531ce03c88d31516241a638c90700f131be21d84390f3131b608385a698d7310c626874318b531a66038c190b5e30da633c02d016206440b9807b00d9) (ReplayFast.packedGroup 6 0x258c51b8d190df22b7c569875315ae355c5594d4f9a9e36645714da58dc21cda6a7cae3120e21a442e8001155e009c0128389156e2aec5598345131623b45488da515d6221c1f68ae715b6353c460822f04722b3c56b86e10e761ce43f288a70cae11f45634907920e368e55b8381156536660008aaf1a2717744424cff8b962212554c7410ec21d6c689490795c62adc0008aaf15522184431887b10f22b0c5698ae70bae22fc45a88c115be2bac5678907158e33fc68e4d898e1a22542c04cff8cae009c011838910fe2aec5598d8507da0c1c5488a95152e23b447188e512c226d45338a771406355c135842315ae08bc36c8cff0e72118435387e50e1a347e3d18846920f000455785d7120e34763b08884920f0384676864b00022abc1c48abb1566360c54888ed12c2355c4834aa995c62aa468f8001155e17746cc8abb1b122adc0138025110a2b9c45a8aeb1a3a0c4c1938345157e262c1f388ed152236e268ec0e11a3a0db26cdca8f12c5366655b8027004a0c541a2898b11da2a446c28da69b132adc0008aaf004e00941c4887f15762acc18a8345131623b453a8a911b4a2bac6c183ed0b22353c4518871045e08e43f286c50e722b5a6c2c6571b052aa65718ac71b12000455785cb156e03844428741004e00943b0875b15522b4c56b822f1b0a364c55d8a3706da239c18989910689365e694833e9b13000455785cb156e0384013802507122aec18a8345131623b454885a50c96369c6c1c3ed114935e668285949ae32a0c5014d6f993a16526b6ca9313fd357e64f88a09aaf009c0118747060e09ca690ccf1146134761178aa98e821d843ad8aa91ad934663a087570eba344e6898ad695532b5c5548ad2800300045714d139b262b4a4d6ca8b1359243e36d88748a27144428949079a1a2b5a470c6d90e71014e03c88e1121d000602989070001343e453842310761ac2000cda90001259e09088a08003014c00080ed01d6259a553c5570c9a17d254fc8791b25259e68f81df12cd27d6439879a92cf008c012812b1256239c4b3892911ca289c49288ed1522009c55b8da315ce22fc45a8adf15d6195c45286b111420fbc20985390fde34646b8400180a60004483cda9120d24c60b8860c920f21a442e8d1f004e009401181df126100066d4800091b336ac2b7412393ea2a3c512400181c2048c000888107be2b9c45a8aeb07ce0fb455f8d6f157500066d38123036a0f7c56380e1154e000454f83e707da0fbc55f8abb01f60c9c4908371156e23641178ab31212241c03c88ed1a8e2a444b28ad70b4e1ccc43a496590062282091cac70b8e369c563805301c2347c012802303be04ac690892480a7347457180e1158e014c0918964955336dc6c949658b5a2aa455080211b062bac4458889110e259455f8acb15b60f7c1f68abb0b4e1694193852f0d0221d41b8808d191e0ba44b5c171077d25966cc8ad710d221742d68027004a2b9c45f8adf0b4a1fbc32588a7152223b44c58d9a80a7014c57149338f9a01b246ac8eb12d50d2654189648243349c518405392662aec56381230242014c0708001153e23540da80fb124223644848d97156e16b45538a9f07de0f9c03c8abf0a16344c1178ab3120e23b45488d471142200c3fa8ad715be343c1a44907804e00940118961131609ac209833e91ab365c55988d515ae343c68f48d5956e009c01188d5159e16d44838ac3062e33f423c8ced157e344c32588a5152223b44b08ae7117e08bc137874715bd34864768a911a8e2292499cac70246014c070893307da365a499c9331b2d34566c4896492672adc18a8d1f120f16b401380250b6a2b0c676864b114a2a4454a88ed11c6262c507834510c221e45738ad308c21604307862d0bea2b2a46acd57118a2a4456f88ed060e26d421140539a42014c46a8da910d221740138025004624c246acd1d120e06bc0298d151266235448f8a9f000203ec434885d1a42009c012802306fa24c6095892711c626346cd490795c6014c07081af1a42345449888d1130a24cc46a8907158e247c54f800101f6048c55b8d5f10d2009c42e8025068a263447189b7131623b45488d9915ae2a9c54f8d4f048201e4120823900aa2a9c21183090fe22b9c6bc88c115d62b3c6e2c65b114d014e0298ae29b2700a40138d229a23118438643958fa2364a029cd211a2234740768abb00a62adc1ef81450706368c1e08395157e370e19383b880a706bc6908d111a3a014a6e0c7ef1b7f1b1c39046fd8d8e1c9a37bc6f710be1bf2029cda900a536f636387ef0e861c8a029c025004604ac492892911da239454889b900a536ee19383ff077136e632b88a480a7108c6d38053154e000454f88a5114619a433082d31afd34762d98d1c9b6f28cc4b14db588f233f26d9c47d0e6d36c64508daf9a4e288a6d1c027004a008c095833f1af7367c4934d119abe014c0d78001153e35ec1a580fb123e235449981591a42368c6884dad85de02326d5c9f70d6623945134d119a2236a61c38ab29b4f2bac6d2c8b515cd327e64f8a909a230094011812b124e238c4c68d11156d368e02981af00022a7c6bd834b01f6247c46a893302b234840918ab71a220f0c4c78d89083d36866cf89b68a27144c4504d6d804e008c3a08d6c9b3f2a3c4c64d9d8cde16926cdc345156d)) (q (ReplayFast.packedGroup 6 0x3b1c5b087430fde3704764ce6511413b1e1b98ec58eb6221275cceb916e13ade3b08eb68e031c0443a496787be0fb41f389669d733ae45b64ec387be01ec02e83ed07ce2d145a48327077205d405a85a49d83119c2ca4eb98ec23ae275fca991d7b212475dca6f14d93ae6713805d00c223043218eb788c2027c04c84a69d6b32c414e4d3193f634c41a14ea987ce228a713ce271d513ace3d28eae9d6303b41be8e4507da396c1aa4eaf8d921bd2756c355198e0d4a484c90900f13aae3a8870c9d53017403086430ba62db2753cdaf0d593a963598a2b945a28aa751c01b02e23802750c4d119220ed43064e9f83be39143568e8f9ada288a472c86906a519e65b8867911ca01fc03d862d0c6e1a32644c00b1912251a33cc6791d1e2dc274eca911d372a4c5334e99905e1e6274bc8ed0fde2d946548b609d2b23541394e93813602640838e9187120502747c8e500fe01ec31686370d213a363f386cf0e413a2e18a83409d0705142fa4e2d817a3a0a33cc05d00c219e433f8e2d0c893a261a48a269d0f041c6d54e8583be2ce2741c4450b09397672c88749ca721e410f8cee91cb018402e8e5311ca19e433f864291cb39744728e739c462da2737c21f0df138e63c983be9b872284453888b07be0fb44b3cb491b862d12472c06100ba1ad432185fd1ca639747378b4511ca2db2476c8871c7123965ba8833169a192c04f809900fe01f457a8061155a171c73d8b61105e1fbc4768b651ce62d743a186c712ce119424f84670b421c8452088e5152e2284453888b07be2d24193887506e21ba4129496780fa017c00e86e70f4221d4193829c91db1fbc44386cf11422a4454b88ed11ca299c5208e830e821d843918b5d167a21dc3d2896704b2210a741c09f0132129423387210e8e2cf2739c07d00be1f0436d879f10ea0c9c194829c9cdf2dd43258e7316da2dd44458b49110e2d94432885d106601fc03e8af5155a171c73d8b61105e1fbc7378475196221d45a08b3d0db6335c5ae4e6f813e02640308aad093e129422287411cde1d8451e8b5d08ca23b46378a311d031e8c3794e7f99e227ca739cb6d1ce639f65b08e7b813e026473cc47d0eb6171c2524e738fde228454b88e5148239cc5b68e6f1a5939ce7398b409cef16d473ac1df0d5939ce1b983151cd608e459e4e7181960d12737c7410ec22d7459e86c71cdb08e43914d4b847221c43918d4b14ed39ae1f68d831cd30d4c733ca9713372a0c4cd4e65952e398e5418a409cc32a6c69e856c9cbf0d142b486f89cbb394c030805d0c9219bc3234e5b940e28b44cf4e598032006c3754e5794022a3c53b4e55813e026403f8af500c22ab424384650941337657a8aad0dc63372729cb6d00fe01ec030805d0d6a1a4c45a86489ca3189c5b84d6f9ade38ba727c21f067d348e3a08467013e02643b0849f16ba111410f8d229c9b0c1c1384e4b88ce127a724c0cb1681391e43d8de69c8b03b42cc4e3d9c7a0d0a70bc3071085380e7018e169c8723045b84e0396ea2d944438e030cae259c7194e418a9e15b271fc20310e9324e43e8c929c7b35b44c54c93992638ee45a8b70992717645ac85d3169a16b45b28b75110e195c6498e3516d238e63f488a09927153c04f809915222a5c47688e513e6280c6494e378c5a18124b3c6c90f4a1fa44b386f49c6b22fc5b84e339c422dc26fbcdf7167217745b64e318782226a717c54f0ae1075e0eb86b09c5b22d45b64e2b849a1cfa714c09f01321d042504e278bb22db2712c8c116d9388e45f8b6c9c0313543064d4987ce35226fbcb6d1c022d945b88df70f4a388645f8b689c331bac43a4df79c2e04647108df71c3126fe54e841f11d723ac4df4df790ee37da710cb6500fe018402e8aad111a2d5406f80d90af6006c0588e1f89aa182a70ccb711c062d9436488bf1c322da454888ed14621bd470ec7491679386e3fc87209c3322fc45a8b6916ea1fa432b88a09c2f17645ac4e15843e2cf2709c31d06a938463fc87229c1f192c3024e0d81da382e1f083549c1311142c34e078aa615546464e058d921eac22586f29c072cf410f8b409c03171c5a84997932e2a4c4924dff88ce1282469ca8b11a537f60ef84249bf7077464dcc9b00f11f863f0885a9bf30acc15784249bef174c5a64df5862a0d526f9c7870efe139425c4df183b20fac2114def818e0d0a6b4c0cb1ad137b60ef86b09bd70f0c20f48f991f2016a6f1c64b0ca2378a6f4c5ad0b8e17745a88b391bcf153c6f2c0cb0ae1378e3028b549bc30c6c4684d399a721bca649c5950ae6119c22284a091a323446494ddf9a7a15c26eec0cb0685376e13e82830bea17c40a78157096e12c464649db950e276a1edc43909ee11921ecc3db00ce0f626ecc6c70d9231344048c549baf02dc0884dd59026374e12587389aaf12146ab4dd18906373c39b85ab10262044087808c9b9f007424187370e76204c1284dcd8a0611926e5c6d90e2137263288c289b8f183430285ab016a18cc0b94cb38c6632ca6cdc47b0e6d26366cd898c9b5716fc2d34da9845e09ba6d3c57f094d368e4448d829b3311e42d34d5790221cda6a7c22f06a534661f98db8946f0fb445149078d8a23a6117873891cf23a451c48e39b462b8c483886910ca21740148027004a353c3a08ab7068a26344c888e311ce) (ReplayFast.packedGroup 6 0x119c39b4f319d3a210a797c60f0d593cb60768b7e9e571f944594f29847e1b4c3914f278ff22282642cc8500f13c9614d83b69e47111437c4ec3865e3b0a790c67f11653c7e2228f1d88ce14dc24f4e9b84ea0efa51ece9b147932be2ab8bfa9267117c38647db877e0edc0c98cae8f9f1f3c49947d98fb201ac3ed49d3950e274a78dc6f50dee1b2c2264a41950629043914f198e92385a78bc31d07e60e6a78ac24d06e13c4e03480670fb93c4623d873a881b07240e68cec88171034043840a9b1b0df40ef8e45083e27fe6c689fe9e1f19ac4524a438e5223965208a43150629bc54b899d11ca228a786cba1186a30ec5f4830707ce1072785c3fd19bd3c26320863f00d918f631d863d00d93c1e32a86b10a1e1652782c06900d60f5a780c389020e3c040a08f038926169a780c19703c607042d24eff839a103a77ec5af1c813bee01887109df30dec18e83e106a529de53b88709def1b3c6614a038472280c3904dad808236b277ac02d00621612779c75d0e293bc66bd83429ddf0c5c18a8bca9ddb21ec43c8bfe9dd716f42c14ee9843e395c7294ee3965a023276ec1c90b553b6600d801d1cf93b5636386c918913a166db826e920b2a1c4824e579a520d02728c43909a9392e2e98c289b871c8469086f29a4721c472b8594996300b40188586991f04e45b64a9180f203dc4858a63124527de18b8340934315b469b86f891cf03842cd464787fe0dc209cc64716e218b45a68a9116ba21dc71a8b6902722d8454889f71342191c5b8862d0c4e2d643078b4116ba2d3447389fb916a2dd2473c7430d8e153c2d7809f0132195c3f78eb908ce392c25284450ada2cf44fd88e71a452a464fb89a10272162c04f809915ea01fc72849f796e222d44fb4a03995a0d4a4fbc60f134204e45b886470c4e2d643168b4d1c6a3a142a785af00fa01fc5ba882f0cae226444a887d191e2a5c5488cb115062a4c22289f71406288c2b785dd0b321ab408d8b38991f04e45b08e3516d21fbc3238b710c4e2d644d08657155a2bd44508dc3111618045a4879902e2323a742cb690b5e2d845b287e7116a2dd4443865711422a445498a230d5a17747424ecf862a32ea766c7a31d8f0c1c4254e4b813e02647254eb58e861bca728c761094e129422a84869bd30c9c1b84cb1813e026454b8a83140637fc2ca41398c8e2dc43168cb11ca22d643ad81390dc2268433c860f10ea37a4268860d1d9a22547504de996ba2d3443b85af155a01842328d1b168a2d042a7809f0132129c25085dd1bd2119c59c89f301da2a4c4ff859a996332c475b8b4d10f62d02658c1390eb639445ac86e10c8e268403e805f155a2bd43078b710c5a1f045a6870d0a9e16bc222856d13e62a4c5488eb50fca20645ba8657114211544458b49196221d275ac6e11d693ade2e98eb69ca339443234df7950627da09cc75b02722d946fb8b709c930c9c43a4df79342191c04f80990c4e18b45ac8b4d0a9e16bc45a88bf16ea2da43f488870cae228466eca971506280c2ca8c9388ce129209cc9a10c8e19e47638cdd0db22d746fb8b710c5a2d3443b8c930c8e18b45a6809b0132220409c8e4916713b1e7638b70946b2a0c51a4ec7917e2684323862d169a21f42a7862716b216b45b2807d00fe2da445a8b75105a195c3f488870e6e22842338d7899bb01fc0308cdd0dc23b6a4d0cb5116da171c5b68b71116a2ab457a8b510cf22db432385a5134204345b885a31d8e21d46478b650c4e2d643168b4d1d262ce42da8b7501c2226445f8b6903be3b3c1ef8e4916820e0c76c8125152e24a654189289d8f3b1c7748d1a9d9f01ec02e8aad15ea01fc03088731d9e3b8c1db817293432dd433c864716a22db45b885a308ce1694316809b013201f403d805d155a2bd45a2841107da225445f8b69134222143a08eeb10ea1b143968ed51da22d8476e8a989dd702dc6eb80dd02853ba621e860c93432da45ba8b4501c201f402f8aad15ea01fc1b98ee906aa26844e08a9d1daa39ec5b0882f0fde3ad4451888716c93ba65a2831516813b8e77188749dcf1e5c3064ee5860e108a771cc8f087e3802737c6c70e8a39ba770c5bb18f13b3e03e805f155a2bd47674edf9382268275ac8750f321e6c268820b1d693b7665187209db7006c05a8e009db33b4476bc88711453b564398aad15ea3b44451888b110e2d245b28c8f02e21834769c797077d3b463f787e916c21b845b24ecf841a323c14f4ecd80f60174765c0b902e5346e5568af51a353b1e03d805d064e0cac0b94ec3816a0ee24b3c7e716c9191e02e806112ce190c712864692cf259c5b64eb98b2a1c8474bcca3140939f619888749c4f3aec4dd496796e218dc5ac8eb916ba389c5aa8679113222d445f8b7516d22224328896716a23b0c2d184671cfa369e3a18dc11cca22924b3cec716e218dc5ac8b55116a2dd43288889117e2da444c8e27013e026c04c860f0aae3a5c54b8a9515222a0c5478a931406283c4da85f5028a259c76584670b3e165407085b31672050409d887f1b4d3b2e04f809b0132127c252857f167a0c1c211887f02863a1274bcb550ca222246dc8d8511420f9c5a28b49064e3a5a763cb710c6e2d645aa88b516ea194444488bf16d23ae47138ec706e6027c04d8099093e15fc0a18b3d070e2ce2763cb5d08ce))) (q (q (ReplayFast.packedGroup 6 0x3bee0178efa9eeb0fcc4524f738a6620bc347c0870d251a2e34780890d153dc604280810d253dbe42788550f313db637388749ed7396c1ab4f0188a6127a774c1cb022d374637187369b9f1d246214dc1966a2e5c1be8b76966b0e1c1bd8b7a96632e0c0768bd0965b007410584d30f412ca637386e9003d2c062c2819f0b0119e633c862b16012c96086836a964310e422b8b10963b30dc60c85b3171d2c660348172962b010c020873e96231e6455687e2954307fc5504b0d96f20e245d84b098e862e92582cbd507122e1a580c5fd0c5e2ab40364afd8ba63b1257cc3170702087c1a04af58baa22140838f0119fa04fc247858495e70f841bd841c95d313442214acd8ba63472556c799057e1e82552c1df070e1092550c2bb04512a4e18e83e106f608e41a98a8f9b1e1072536ca6d10952a3618a8f6a95171d147744a898dc63742543c6e31b9d2a163a18dc0803f2b8400f4a8395922a0a540cac5150129fe55e8a7e94fb2ba453e4a7b95a229ea53ccae514f129de5768a7694eb2b7453a4a6f957229ba531cab114c5297656c8a5c945b2b545164a1f956a287a50acac11429283e5668a0e811b2ab40464a0d955a2832505caab141500f6015803c80672a8c01949b3804226ca025c02b0095011e0488046809302440244047806a011a024c03500910236552808c802f005c0464015802a0232009c0130119007e594801e95072c4400f4a81961a007a53fcb05003d29f6598801e94f72c6400f4a79965a007a53bcb35003d29d6592801e94df2c0400f4a6395f2007a52ecb21003d28b658e801e943f2bf400f4a159612007a507cb15003d283657a801e94172bcc00f40838106007a040c081003d010e021801e8083010400f403d807a007a019c033003d26ce550801e810b021400f403f807e007a02dc9b300b5002e4d9800a91ef26cc47b4079943e01e246eca1f11b927be50f89ee91eb287c47a48ff94c623fa46fca6311bd236e53188da93c3298c4f0498794c6261a46bca8111ad281e5408a0a92ab2a044aa49219502248248cca81123123ce54088f291272a2c44949e7951629724eeca8b13b925be545896e922f2a2c48b4983950e260a4b6ca8712d925665438958923b2a1c48e497d950625f24a8ca8312a102b654180ac93cb2a3c53b44f3951e13ca21aca8f0869250e547894283f72a3c0fd418f951e063a4e3ca8f141d269654789a492f72a4c4bd493b952624ea4e0ca93141925364e0894c8573270415c493d938224f20dcc9c1037124464e089109207270448149ab938226aa497c9c1125d253e516894e927328b449c490d945a24324e2ca2d1429270e5168a0685c329bc17048939512224a4c1ca8511252606546889290e329fc438497f94fa21c24beca7910e125ee53a887092f329ec43844f393ca13ca4bbc9e709e510d64e1843492a3271421a494f938e10d2170c98105c125364c182e0928b25fc17042b992fa0ae24a1c979057125064bb82b8927f25ec15c41fb929e07ea49ec95103f524ee4a681fa837325140dc4939928606e2489c9410371063e49c818e922324fc0c7490d927a063a485c93b031d02b648880ac9207244c0564079921a01e247fc90b00f1016e481805a91fb23f402d48df91fe016a005c8df0015237646e800a91b7236c00548d791ae002a671c6e919c53dae4318f6a9bb7223c6ed4ceb86f233aa774c8791dd1268643b89a09b871b1c6e14dd1802e37426e7c0171b9d331e01b8cc6994300e46504e5d81723972467c027119d34664458d189b2b1b3c6ca4f0b80863c2a78ac3291e29394e3a28e529bab1b946ea4e0590ee3812672c04319c903e601b80f88613025418441e181260782067c025019d31ee4458c7a8447009c1114225804e089207dc03701f503de01b80f6848b00e412242438072090a123c039048d11be01d846e88e300ec238444f8052113a673c02919cd1136014844c8a7b025c29e40478046011a29fc0970a7d012601180489e7b1d846964e938b963a4a6e6c0311b99375e01f8dd6890f010c243454d813e153206cc02d01b1036e01680da81bb00b406e430d813a0c32187c09d061d0c4604e831083cb026c0f2404b807a012a0f3c09b03cd33a61548ce899bf010c66f4111807e0442089c03f0225045601f811484af010412b42518082094208bc03f022d037e01680de845b00bc11641e38136078a12ac04104a9094e020825288cb00c4232422b805e08aa114c02f045139460168f3c92a713dc72843db80620f6a467c6c70da21b4c0058225119e2a1c4a94f6b90da0c7c11186f49ed3077c1c1841e9ecf06843248f6580d60f727b1c4cf0c093d8674e88a29ebf133c3cc4f5d899e1b8440d87989eb7133c29a4a5594de29527acc4670e75263e541898e94a32a3c5284f57838e0ee23dec7bd0f7e01b27aac293076d241648280789ea7192c29b86b09ea30b7c16e83529e9f1974452490180b6287c4804f4d8cc2155c2ca4f4b90d61bca536ca6d14de28a27a4c31501da0de41ab8e5b0b39234e469800a939f287c4e749f593ea0eda4e6ca8113993d1e3f287ef0fd23004601847d1b493d1616882cf06a53d0e14c83b69e8321bc72249cb9516272a79fc7a518053cf6058819101b93cee29b8c929e73081c10283b69e6f21cc36d86df053e0eda79ac7e51e67) (ReplayFast.packedGroup 6 0x116c2c050d18b9640c2867c31720da0d0c062815aa19b15540628570a197328c4bc4d758cd235d228ec51d0b2943263348d7912c9421632d9084a17b241485e8c70a18f1b8439f50c597861fbc5df50c397821fa45e148e1845e1d8447050c18db21c3a85fc7591b6542f647c908b11a542ee36686cb11a5288632b89868cdb0e041e183e711160c5c4c589931b3e268c6938d3d136e0e6c1cc88a3114a107c20e81b305b2147c0bd8301120a31c4029894711f235f451081e102b619b406585b10ab638bc2768572a17330d43f48c32a16f41346f290b58aa6155446950b38b8e1692858c6db0e1d42be4828c711212235c47c904d211542b6102829ca157235c0d7893502b542a64c58d9f1a4e36e44528c1b0c96172c2d290a7020e2f7a853c999152a0d5445280e11a8d429607988d0a147258c13650a191e608cc023826ea13f0f0c83a509d8a9e307284dc3e117c142666988e2ea12f25ec51886f4a12b0ca41958a76a127041c6a8c5c91aa14246126848520cd34063708d00a11f024404a827285bb0b4c16e826ca11b241463888f9209a112c2b7508b8aa6111c2b64fc7862e2cac5b5908b1316321c4d183551f8e029c1cd508b862e41b41a180c516562dac7e3908b13313f1e1aa8f511f8e03e2845c9a5073635fc1cc5089820e421e2e485a4a10b144c3545083952e263c1e4906d062e405c54e88eb152a26941f383c309e610741cd839913ee0d0c17d81ed018a056c5958973926a24dc46b897320ee0a1a840c0c50ae541fe5a28b391d262d4267bc15b19ee0a1a83ecc410fd230fa7fbc61b0ac623e47fb897c87930f2410d89f6a0f7171c25350799086210417e8f98a0ef154c36a897ca0eb032c7b48da1068541ce64090718dd20a443cd44ab87ce12ac45249878a9e1662279c3c303b2107a255ca97131e41b454e88eb152a269418b83e7078641a420e839b073227dc1a18077014a07b40ad8935126e255446b898711be089422483090c3612ac3d7853b09e541be2a7897ca0db0c5c1e5906b819a0d0a834ca9d11d62a544d28a97131e0c5c1f383c307360e641a1841d014a056c1668fb0a0cf005c0098040a0cb1dfc2728786a0c735f44b78287073e02940ad50618db61f14389505f8f5e14ec4204feb8d9220047f54919862e0f9c1e18918a0bb087c37b5003953a23ac54a89a5152e263c18b83e70786400a6bfc2d91afd24661a1839b083a3da420f80a502f60bec06789191211416e2958952a0b318b482bc5d30b05415616182289f7718442a88a97152a2a6c6fb897d138e28ac2b686cb0d9a1b242fa85f10d52112c0ab850d1f75414e4048736a0a326ac54e504f98621fbc61a504d8c3a186c47d504b868a159643585650df141263f78c7aa08f24bc5234e078426086c7034d359a520d123b7c0cb1a6a379217cc433152a271c54e8ddb0dae12c425a876f11a6234447c8c710792086c17c82b8a08b1114821c7531b9541062a9855511a137962da8de4a07f0dcc1c48355172d40f632580e119d940ee2af88d68f671ecc02d8a60a0730a1c4b9891aa06f2d7c58f8c9aa06b2a945798b9307122f82716ca331b3e1be47168344a06716fc818c1070b4940be36a902d8aba2792815c237046631ca814c7110e1a0b1411450279756401462d5025860e1072811c10706d54086139827103d6091a80fc3071549407611c8e10a037157c2ae815518e540661838848a02f009401383449fbf16bc2a78a97153637dc6b88fdf12f9405651586a8a027316c3f48c54a023269c5088ddb0731403e68288a0a01b36e47b4900b91d62a72804c31d06f60d4a803c75d0e1d401618383810839400e1a1839b1ed2107c0bd80a5034e056c0678919126940061f983549fff1b3c3fc8ffd93ca3fee54a88a09ff324540674ff792da234436a82869feb035c2c44ff38f5223e27f8c45b08853fbe3d488fa9fdb1b646884feb8dea31c43d588fa9fd3033c46d891a9fcf055c6464fe5923223f27f1c09701261ac27e6c9c70bea3f342f84fe1985e30443268c2096ab2d5400b8013002a283a7efca2b0b2a3f243544fdd860e2a4a7edc44f1fb3002c4e84fc98862143c2b8856d018a139c7e44fd7862e27927dfcd6b0a9e18442f885151f7d3f564e08a4f1bb61dfa7e9cfb102b13f362ca85991f9a06bc4f2815906323f4646b89349f9f06a4053817b02b13f3636386cd1f813f2e445889118593f2622789c913a6234436984709f8f24844844fc59eea3f0e4f28a949f7f1b3436586c7007638bc0628fbe9f8300ec28a8fbf88e2002c4ec4fbd8c36112c2b64fbb89763ee646b89de9f6f2ee43268bb69f6b37dc5084fb387ce2be46ad88a49f6335f46384faf98e2277425d4fad8aae166257cc3c315f13eae445888917cd3ea64458f789f4f3e9c7d48c1f0cc2303a7d4c6510cae30327d3cc3b183a19346164fa5863a0d4a7d1c28d0f393e863438689002d3e7e292852f09493e767c4843f0b4d3e6e14d87da9f3314ec29c8c9a9f2f0bb4178820e9f2b092c39f4f9397ba2fcc7ba8c629f230a6c3de879a9f1f1ef43cc4f8d811614ac7c5c7a1155a0a727c4c043007e169a7c3c1df0d5d3e1629784869c231b3c7084f799ef23e0e1f388a49f033dd45ed88ed17b13dfe3f3877c9efb071c0b94f7b80fe01ec3494f799b062f2a7bbc6c90de5)) (q (ReplayFast.packedGroup 6 0x254c5cb9125143d0bee132888b062e0f2c48c8b2f16de302446483e707860e0484f8b9105f6194432e865b0cae306c854913b0b9641b45ef906918f6429c4d28d7e85f70e041f3909f17220f0c5738b6f165e222c18b8fb3114a311454b8a95153a1d744c7899b134a23ac1e4906d13ee0d0c1cd8399083a084c05282fb04b23fdc7d28fdf17be306c1c48cfea24f16bc831c54f0b293d1e3b0871092e71d6c6d9491991160c5c45f891912e60f9c1e18381060e10744dc89b7136a263c4d28d27068627dc1e4839b114a228c2bb817d042606cc32887f70fd22c4c5a9906318e135261c48ec492e7222c18b8c05184e2c9c56f8b671a9219442a8861107ce0f0c54a8fb313ca26944e38c410d8a0e646ed85f104ea314c25487c10f3d24662ef89191e8e2a5c54a8a9d134a23ac8718972a21f27542375105820e172c0a04ec58bba3b12748c1070b963a424b9c98f11160c5c6028b2715be0f9c1e1838109e610741a189f707360e641e482fb014a084c4b990ce9e8f177c44583171e8e440c32e83e707860e0418388a3083a1fdc3f489b9136e263c4d283c9068627dc1cd8399014a05f41098cf69e8f177c4458317180a2c9c5b38b8d07ce0f0c1c088a51b72228c2bb864b182e43442e58bdb214e367c4d2906d1afd24661c2891922623d1a877c8950c093d1e1c2888b07ce36e445187ef213e2fe4600875b1e8d41ce2e38c789233441460243cb91160c5c2b0891907962cbc5738c2b0ca20f9c1e18381114a2a5c54a8a9d131e269447589f706860f241cc839b225e1074109814f02ae0bec14349159382288a1e5c56104ca22fc1e59073152e2a5454e898f11d62454871c3e7200b0f0c8024ec19d821cea48ac9a511160c5c6138b2715be0f9c1e18381083e10741a189f707360e641e481dd05f602941098287819e24544b688d1205e0a1a839c3cb04ca22fc44583171a920f9c1e18381060e229420e864b0ca23e9c4dc8b8319da266c81980e106aa2f426a4c88b1a92309a1e5c26522620f2a633c5230a990f2e1c288bf07ce222c18b88a5114615dc328865d16262d4c61383c3225e443c3fb89b911fe263c49b83cb068602fc0ad491984ca15842ef83e718ce449c5b78b2f0ac2222c18b88a51b7215dc325865d183616f467680e120e62e448198bdf06ee0d5485390a9190e26944da8918a0e7222c452865d0aee228c5b78b2f0bbe0c5c1c283c3225e443c4dc89b7131e26941e5834321de0e62633c3e70bbe15844458c67224e228a633c2650bbe158444583910fca44fc893862d196222946dc864b21c6181430385830b0213dc21c911301ae034c633817300be0224040907312a53df67be860aa27f18b42ef85611116449c88788a5028a192c303513b8c96195c89d513d8ba6436a89dd0d1183544e677591130c0d44de29484d4a253447c30250838f721c32132cc3717560e041324def8e263726550879e85f32a84387426584ca37bc6038b6b16562b8c6308bab152a271c54b898f11160c5c83690831b9230a42a8861113ca17c42fa86c50952055c0aa82f91f66315462187c10f3e1e64550870f109e232a841cdef04ca301c5d5888b0bbe420a885c48314f1439629d86a8a0730cac43a42659bde2a5c4c7888b062e0e44132864b0ca2195c5d58c61185230641f390e5070a442a132cdef22522eac6308c29226244dc626838111162dac5958561153a23ac54a89a5152e398c4c7831707920f9c1e184f312320e6c1cc841d13ee0d0c03b814f02ae084c1328259019e384481c513797562a5c4c7888b11960f0c1c08fb313ee310c10891358ea21b643e5870e9f0718547c1513398aa1b246215131953a23ac897c3e7225b0f0c7b4512b8a5e1a42894cdef0ac2177c5d5912791160e048014def9bde30da892c32922471ba443a4f83829e17d26f7c88b1bde3e0a890d1130c15447e0e3860aa23b23fc4a5511b8d6213a43565119849e1cfa88bc4a90f3144561248368a227064405880d89bdf37bc44583170722192c3288bab18c230a43168607028a0f9c88790e4a22306442c3510f862e0f0c7b4839b221326944db50e58ca230a432b8c190c9643945c783770b7e44246cf90a6a21b16ec2d1510b8b7644263168cb10b02160c3038605017a06440588173087213dc1a1808900f60f0426a8c81113537be6f78c36a1ff1d546d94d7f862e0d0c1cd8399018a06cc6bf4def9bde37248814fc78f82226a7c9c96f050d37be44583911bde3e4c5d58fc7180e0e145ee83f3213d3f1e60386570cb619742ef888b17ba0fcc1bb8c7b07863f1a6f7d0ff1bde2eaa883c7c10e2537be8838c0687970c5c1e58deea20f0e14882c3e7213f0c5c84f50ffa1fe440e4458f82a20316b46349031171d43fe32b8c190c9642245c75001863a400287ec1df083d43ee5a08013002e00545374aef8976278c02d8aef001543e60d780a702b543de0db865518e143d636387450df143ce00a8a1ea1e3005453c50e597ba43945c750ef817e35fa7f2cfe5019d43b651586aca1cf16fc87350eb8146156c2cc50e98ff23132873c10706d636ac1b783290656160421b8040a1cb192c32b90331831438e2de85d71701049e01280230002049a870c4610e29437e083813ea1bb1b8439c50db88c2160286cc9f70792435e1098c8ca1ab156c0538598a1a7) (ReplayFast.packedGroup 6 0x8dc3d8853921ea10a40a88bb50296076421083c711f24104468832512f9052e29c82371f3240ac1e3814b064a0e6a0a8cb3f15fe2d0455b8bbb0ac22bd42268bb71392241446881d902a203c449c4fed87ce222c4528a9d11d62e54183842303b210741e283c7228a2de454c8ebb152e35c44cd8349167e2bfc55b8fed229e2ed489388490a763e6447d88f1008e09c411a8237161a3b145df512796f20f9c44587410e8e1d245df8bbd1d8a1b64586831d1cd60d5411780e10e7633e42339127176d453e1838b3f15fe2adc8a788490a763e6447d88f1008e09c411a8237161a2bf45df514f860e222c59f8aff156e1d1c3a48bbf177a2bf46818b0d0f460c747358847046a3e627f6cb3f15fe2adc5ca87f70fea3fb463882fb177a23ec3a4914b8f5e212a8a2c3872287077c211510594da2f1287ec2391f4941163d88842a06b1b4c11987229fdb1f943f487ef17822efc7e5c6e10f821d5417cc2f90f353d1e1f390fc9a071d547f64a938ba635fa536c265175e2dcc5998aeb187631948a588bf18be0f0c1c0830714da2a4c623821f15f21d244c88d9f1d76359c4db827304da2bcc5528425206a107402282db17c22e4c0e881dd0d3e44144258c1d0f5e1ec447d90f6952730ec5d788bf18be0c1c1e18fcb18762ebc45f8c5f060e0e041e18317068602f47a385ad229e26e44cd8d7f181616bc7dd8c1d17261d8479e838917c20f845498fa518a208bc6814f47975e0e041e189f704220c5c1a180bd187629b432588bf18be2dcc5998aeb228a302c7dd8b9322a626e44da899b22aa41146fb83170686031483689f704220f24447914312f615b436284451e8d45562a78c1d0b9643442d28be101c2382a8a9cbaf060e453a8a2d14d0c5a3e9c2de8d7e94db2ebc45f8c5f060e0e041e18b7315d629b4623821f15f21d244c8898b1b3e32f475d8d671ada26dc139826d15e62a942129035083a01141178be1172607440ee83df220a0dbc60e80e1228a1a9c42580470f5e1ec48a8c8f311f945164c38599181621ac2ab85d70df230b42228e078c5a1602536cbaf117e317c18383c31f9629b46058baf117e317c183838107860c5c7dd8b931c0e16bc8a78c1d13723cf44cd838917c20f841aa8a9301c233e46284e07975e0e041e189f7042229b460588bf18be381c822cc590f821b6c7fb4e07975e0e0483683c3062e0d0c4fb8e070426084406283c9060e223c8a9915116e62ccc575914512f6289c3678df718a241142b65153911e2ebc1c083c3062e0d0c062906d07922dcc5998aeb228645464da914e9c0f2ebc18383c316e62ccc57585631c0e14ec35490d9229d29b65d788bf18be0c1c1e18fcb14da2ebc1c083c3062e45441a1514fa29e2eba8a8c0bd0b5a35fa536cbaf117e317c18383c314da3f2e6cf89b7229d29b62b08baf117e317c183838107862dcc5998aeb062e0d0c05e9151229a183c3168fcb185a29b40ee913f084a43664758a2e94db0e041e483070786454c5368a23136a1aa4356841d0a7214ec0ec83e3193529b64fb8211062e27042f8897b0bea10cc362815721b21c3c29d84e50e8229b4354515387020f0c4fb8213062e0d0c183855f0aba436446d853b12361aa40678a2f11d62a928a8c3c3062e2ebc1c08343017a22548a6514f954a40d481f8b92a29b11842c3514b84ca318a8a4c6a9035a1aca8a3c53b09de21028a1c56322861b5c4bd5145a2861aa429d88f92082234436a897aa287186c2b188fd12f6450636a88d6a27f07740c586aca27716ec2c0511d814603e2867c5bf0b0542a631685829e1b18b486d426584ca0a1c7868c38a13f44740f05069931e0d0a81fc5dd1a393c365d08b57162e222c18b8391117e30d41f383c307023c344dc89b7136a263c4d28d27079227dc1cd8399114a3e4e2bb88a3042606cc16c8c710fd23e4a801c4f70c153fde3b0870e9f770e146ee4d7f88c2161248cc5590b290f2e3a0888485f7025c7cc428784ca222c18b82fb175a2cec57d83e707860a1c5cd83cb0c96194432d8657173a12ac5bb85cb21a216945cb80e106ea429c1aa8d9f134a3b7c8368d7f153a228a255c383213d0f2e1e183e7117e2ea457d8ab31676222c18b88a5152e2a5454e899b134a271c475839b073244bc13a8b7707962e7c2a8861102ae05544be85f11bb61b140fc84a908662e9c469891f0f3e1f045d18fbb0d8e16bc5d280f9207e3b121e5c88b07ce229454e88eb225e2ddc18b83c3152a26941cc839b152e2bec5598b3b0bbe0f2c5ce84ab06ea24645cb44ab862e0f0c44583e7114a2a544d28399153a23ac54b898f13ee13cc15584aa923317741c48107212634742d38ba51746119c6d343cb9ae2263c1e183170b5e153c2ca90d5130e25f421881af03f2234c46b891f126a03dc1ba90ce850f099417d8bad07220a1c32586510cae2e7c5ce862d0b7a33b43038583038602d488980d702e50a1e2b082fb04ca2eb41f38afb1566222c18b88a5152e2a5454e898f11d644bc5bb83cb173e0a1c48c8b96850f0c5c44583c307ce26941cd8157029e0e641ba8e6b13ee0d0c16a81f105560a1a48cc5d7167a0e247628d1d15ea2e945d18b9d0d8e155c4f243cb953a23ac8978b770bae0c5c44583c307ce2a544d2839b028a15842ef862d2006182c30385830b020dd421c852b01a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1d8c911522f84a21cfa916c7ff120948ae289853ca4532724477804701961132913c0a502b148961fb80e906a9488e018802b0a9617042535221806200b490fc62d0b0d48763288889114a17d41ef8145077126be46f89aea437474c54051678022003c0068a810b9e459a90cc3551a9a0d0a90bc42b097148564eb8470a42703d42cc516f8e9245ba661c23919860ddc55c42878022003c006828714f148463f386cf1a95483e294808ca41b0f7c32588b289e70f942794dc58fea3712905c7f50cd2229a0c2c423030a1072274c4e709d239020c1d209083e061c0c18e2ea41306340c48e2e9c631e8c71852078fca229a902c3a90539480e17f8f511085480653f83e7064e28528ffc2990f3547f61f683529d53222c75451fb901242fa8fcc1cd038e0eea143c287157147de39b873b102609428f9c8c114f9319e45f8a7c850f0a1c008800f001a29f445f88c123e62ac42e58c6700c600b40158143027e04140f151f58d961b3446851f3850e171c006800f002229f446088bf00ca0a1c8e98ac501960034007801114fa0e0c8f988b5117e007c460887b06261d843ad8ad5143e297410f8307068a052c4c88a151ace0c9c1368239157947ce008800f001a29f445f88c1050e1d042e38064a3e334c42b751ef860e09b286fc02d0056437a143c011001e00341438a7ca3db21f436151e7860e2bca143c8c1050d38f643d854f0b62032c71e8e44a3cb16c475851db843e1d2418391ab1372107264ec8891cd50a1e564887300c600c4016802b0022003c006802f15a20a1c3078a7d23b647b464e8585112a2b143898ad514de21dc8f58ab11df7050c09f81bd03c532768f68ac923c62bb4568800d001e004453e82870c1e174c56288bf193a2b648ed860f10e60044007800d1d8a1d6c5318efb15aa21dc8f58a6e993b2b44008800f001a2b142d691db0bba298c8f3876115aa21dc3638c9d23ca222c56051ed801a003c0088a7d117e2204633c87f00cb00c401580650946319c25351eb8b5e077c6f391e982461ab28f2c54f062625fc69e91e4993b0044007800d064e29bc64e8abca3cf21cc77d8ad50d8e21dc56885af0a9e00c40158011001e003400f87ef0e863ae423384a10a6e1aa45138df723cb379c55c51e3801a003c00891e1916a29f28efc75b0e7147762e98ef4a3b7195c8ebc8b515d93efe39380eb20550a1e008800f001a0a1c53e4cb1889611246464c9d8b5e153c7228c9d1bc90a1e6588ac50022003c0068a6f10f622d45768ac915a232c456285af050e2af42a7865706263ac455880630022003c0068fbf141e476c8eb8ee9022e070c30351db83c606ec8e886069f7f195c2d7854f1546008444486111b0a3f7c54b8a951bee35c44be89c71f7e1652143cad1116a2bb46588ac50022003c006832714de2b0443d8286a3b314ac30551d7805a00ac2ee813aa3ab071420451d38b7a3bd28e8c1c103c53abe1108eaea39f1f143e1806ca39b166c74b8726a3971d8c25351c988d611b463951c79dbe21c28e2c54f0b6244128e1c1690c1547062a584a4a37f10dc24351bd857e0ef28ddc3b9057a0efa8dcc1bb0d8546de16a81f1050946d643a80b3065a010a8d9c7490d921fa437991b19e3246be5198a68a2df21e4364916f1d6546b61aa918f07d624128d5ca35131e1bd48d4c86d0681469e1ff83b6a34b138422651a3a2de1bca8d0cb59002a004c53d519f8d9a0c644be4c8b8432322a829c6e120a54676366831913c9466e01d88fb232146661a18d330ae1465e3438823116546560e18110a3271b8c3728a74a323146c0dbc1b718e1463e1aa82db06ad463605f831b0685325e3678c969f1721cc7c5518b802a005c01f51898cca25928c3c8090e71461601680310b11460e2318eaaa3031994450517f8aa217d27f6c0af01b107be0f782248acf24bc50443c78a9e03142b383c69f27052c7f68f9311822eb28becd3d12fd45d617f841c9bbb0e0c6ee4f939fda222c18b814b22ea23045978b6f18ba0f9c1e183811f2545ee3118582a2f31d2475951779f86228a8bacfed0296230462e91278702449a759c21f1d653fb67f68baaa2e727a429e5171824223b27c9cf93222945be65e8978a2db025c04a88489ac31f546b0516ba11e087c5ad51698db61f0401780310e25459e0168031158a18dc2c451658c6e160a8b1ca851801458601d80370b35457e482915d91de011a8adc6cf13c9456602d89f0a2af325447c515588961ebc82e514f8d921e9437950ff8db243fa7f6c88b062e0e048a78fed18b5454e30b856ca29f0e0462d912791160f9c88a900b11493fb61f38b2b16d63fb41e18f93937226dc4da898f134a349c1e489f707363e4c1cc511587864092882c0cb0ae5409e2e6862321b531e62e08c789fdb0f0c8134af58e4221ac2ca4a6d8eae221249cc32922290f2e6b88df7130e046c717414b94da2f244458bbb172a2f1c88288bf17860f9c0a5864b0cae2edc18385c70b46119c23e8bbf0e8e1fbc4518a97153a398c4758a850e5245145de823916f22c3481f414b972a2eec0a58fec878f03dc2cc41518c1e38c20a5c37b17620dcc5dd83e7060e222c4528a9d11d645145bc8a991d762a544d28a971cc628d454d8b3f15fe2adc2ee8ec5207e0f2c5df8bbd0fde40d46d386c720be36f478c884904b6) (ReplayFast.packedGroup 6 0x29f445f801f0aca475c1438aab154600845138a23145e37dc4948d2711d6049407080eb06d60f7c7b484231b8a0f3417f908ca08f0044007800d14fa22fc00f8a6f0aca06f456291d7050e437c53180cb03be411c5138a2f125223ac09280e106d60f7c21183071569411e008800d001e437c53181df037a2b1453780cb14fa22fc00f802f15aa21dc8eb80310056411c8c286b10a6e171c253849f0eb6119c50f8a5d043e2a143f78a3f1946367c54c834510d222828c2c2870aca0034007801114fa06f45628611141e21d430790df14c6077c53780cb117e475c32586070c0a461449589bb024a44bc0708a1506d616ac0b783fb241d4616008800d001e007c65185c7005e2b54008800f001a22142d184670e5a2a1452e5047a3ae00bc56a803100560044007800d0d5a1acc32585370b8e129c24f85a50eb6119c0708a5d024a411c54241bd8022003c0069237230a2b4463381bca30b003c00680110ac2459c53e41bd8022003c0069237248e2bb40de8a6323a62b2434a81df0cae23249108a0f24da1ab430785d3230949b62ab8565050e289c5118d711a4e166492e926b81c20f7c1b5526587de0fc464d525d9112198445252338aae19342cc41bd80c600b401585d7028604fc8c281bd0d7e078a86fc5650b96437a8ebc00f001a00445378381143d45a623385d90945445630290438a661e626cec81f0d0622ca56ec84f1165171608385c51b3900be018802f15ca48cc56e8ae10f963bca56ec02f0062499438a87a3246645a456e8011001a003c572904314ba1f9c50f8747060e210c007800d00222b9453783812086475c1ef923322d22b7452e87e70aca299c5398d2711d6445450a83ff15da4974451526985de094a821c031005e410a8ebd23322d22b7457280310022003c006802f14ba1f9c93287150f4649a41178011001a003c52e87e7143e0c1c3a3884314d6398c70891d6a4d320cc007800d002229bc2b2828706d20dc41b9838901c2298c50f83070e8e210c535892924d2230403252698b5a17642e98ad1158a499e0ef80cb024949963b08ae4a4c70bc41295261845e0dc292fc25306e14976008800f001a221c53a916914f9496e3f38842a4b3256c121525585b6495292bc1f303d60d0292ac2cf0839441e36d9106a4a70c842aa89e4a3a31acc288853ea32320f42124ef5a3c22bb22b2c5651571351e2d88e44957b2b844628ad08acb2af49238aed07da464477a8565153a23ac8e84565a322351c558802b005a2af418a856515920dd49238aed07da3bd41aa80e10276074491a923b15a2195c5558aa30022003c010800d1b0a229c42e886711123d448e88a7d141e26e44de9221131e35c45158ac50b5e3c1c3568c71143e493c8264ef5a322494c2b28ac924762b449238aed0cae2af41f68d471562018c016802b0022003c006899f1336270c4dc8a9714fa36144448a0f24422b142d7898701c204ec0e88ef503c5494e92a81bf1a8e2ac4015802d0392494a92ad23b0aca351c5588063005a00ac00681e3022e494e8c8813aa3a32af491d8d4715620c541ba8063005a00ac1aa80e123a204ea927c3cd04360d02924c3cd06820abc20e4903818a240a8e8c1d103c606fc77ac1bb1de946466a38ab10bba2b922b2cd4715620044007800d2492159277acabd06ea0a1c008800f001a107c6f583c1232115966a38ab1247615940828063005600b409d91d10b49330e2df85848acb351c5588011001e00342b28ef51501159655e924715da0fb418a82870022003c0068a7d0aca21944438a75246e21d448786e115aa297450f874519861fbc92845659a8e493c006800f002229f455e924715da0fb491d806303c6351c558831506ea00b4015813b01c20d544cc899b152e2294451864b14f228cc43d8aed157a0c541438011001e003443a85a3143e1b1423389e524a629d448786e115aa297410f87450aca33d2929c7e924a322fc570524f95620044007800d2491493614c83be9deb16fc77a5247a48e48ca925c51b0e4149262e58a78a48f22d45725245918229e2921c2e90f35490614c87a0a47f0bcc208523d853210041df523b8022003c0068a7d118248da91cc29f077948de008800f001a29e291ac31506ea0fac07a8354a1af086c86b506b90f60f3c8354deb86ea0f846f5519b8fd23b5a8c8c3b91429351e008800f001a351c53c4f998892235a6f3c8d32321351e008800f001a29f40068011001e379c54185c7157a0dd49188ad1001a00440078de71506474c562887b23360c5483a83cf079a22d457688bf003e16d406581df246a038407480e51f3248dc6a386aca46f21ec55e831506ea2aac5518021144e288c5178df7131e266c69388eb068a0d4c6e2842303d60bfc85e4f9995562a8c008800f00420034308904d141e169c2d2852f0c961a0404682cb1f3231c43588daf1b89466e8cd8abca46b48c4568800d0022003c6f38a8323a62b142da80cb03be2af418a8375024a2494643835523370fb48eb4de7a4622b4455e83150022003c00685b31bce2a049108a0f0aae193475891d69bcf2af407685b303be0c541ba8aab004221ec065854f024a249c4928d2f1b3e321c6b68de706860d548c789870b36186c30e83cd233548ce008800f001a29f2698c0cb0b6234c46f35231801a003c00891f2a447)) (q (ReplayFast.packedGroup 6 0x2ac456a85810a0a2b942228583145a1e8c021803d01ae298c5378857094a215400f8aed147623ac53c88b5118229dc53d8a1f060e2ae48a24aed8e82417450f4857801a2ac40428857248a1532572cad5227a29e2570c8890cc2228256cc5d501b12b5644a8ab1956229e2562c5d502752ac655a8ab115052ad60068ac49563003456a8641010218dc31f81e314f6021455a854d0c5a283c307801f007e010c01e864d1562174c50f83070276298c0ef85b30d5a28bc4759145157222d453b4ad5913629e445a88c1001a29dc506913d0ba628b42c18581033a11740368a6f07a621e41328a1495a313dc2694ac9857a4812562c5bd1f112b060c9817295730fb49004ab5917e29e2558c19f0c8615fc2bd849e95570aec14e4aa3801a2a8a0dbc511036d2a8e3f287ef162a29722e2c54d093d159633583f1114d0b7632b86a8837b112c2248c8a835b166c28d859880cb08dc16e872280c703ac2cc81ad024900b610e8215191900862a78573043e00442248345067e21b418d92090dea235c15b88fc8023086418c8344801f03b4092400d8022003c0068a790b8a008491885650022003c00685b50b5e2ac4541838921bd00862b28011001e003401680211e562ac2018c6e1103a47fa010cab9001a0044007802100c62b6453e8a79001a00440078a8122ce22fc2e9875b00c900be0e18112805719844764021819600bc56a811900c62b6401691d7006200ac008800f001a00841e688831322367c65e8ebb1ace26dc50f838f06022a9456885d90eb6129c29b854b1592007a010c0cb005e2b5443c8119005a475c5558011001e00840068ab5043e0e3c0de89f913fa32f44ca8345067e21b41e78a7d154600bc56a86f90e9249420dec06315b2032c0168119071e2b040178ad510f206f42b94ac18022003c006854f158a2a0a0dec02d02320e3c44080cb005e2b5443c91d7156a087c0318ad9005a04641c7844b08920044006800f0eb606f41a28991197a2b045348963006200ac25385371592319c5704ac9805e2b5410f887900c62b648eb8011001e003418387491d6621241368a750fca08bc86e4ac58eb600c4015847d0b8e128a0dec02f15aa21e45558011001e0084006886f23e615c447c861d03792b060178ad510f22aac0108d2f1b3e0d1419f886f079e15cc551c44b24dd220e1e68221067d19b62ab864d0b29018e008800f001a29e40318ac90b8a153c91d8ad10022003c0068a1f005a475c2b2838914de298c06581df15462804512866d0cae3bd2336c02d006200ac2ca86b108ce14dc24f888309411716008800f001a2a048ee9236850f03ac3318986811b0c0410e826c80c700b42b291d700c6491c576808d15a219bc2e28011001a003c5318a1f005e2b54537838f23a6170c56285a30196119c5518a3f150a488c570408da48e2bb42b28011001e003450f802d23ae00c4015808d0fde2b845378ae50712474c5318ac503be032c5518927144a411c2e385a51ea6472a046c66d00c62b0433e808d0022003c006802d23ae15941438f2b871229e2560c66d0aca00b4560808d06c211e42d54ac1805a475c14390890ac90a1e007800d002229bc2b2802f15aa287c3a286c7050e298c1c791d3158a032c5518927147e411c9308722954700bc56a821f10f228cc6cf8e5321ea0cfc1a282b7079e49c2336c0630022003c0068a1f15722b048eb802f15aa1d1443c8af91b3e2b94008800d001e486c8e98ac50b8e1594016838914c626dc4c88ca30bbe2aac55180211e562bb47a3866c9e5715940178ad50d8e19fc2d185a508ce0d847958720a4370f0c55c40638022003c0068a1f141e018c560802f15aa1b1c55c802f15aa21e4448802f15aa0044007800d15f20c5c4c5897b15ca154490d4abd87860c5c5454063801a00440078a0f005e2b5450f87450aca018c1ef83ff15da22245378879043e2af46778a3115ca349c4528651246348c45684abd801e00340088a6f1112287c01691d70aca48dc1c491d314c62b140659267152a229445186510fde2af2933c551005e2b5410f88790d8e2aac0108a331a5e367c4f290f50ae20cfc27784490c320f349364063801a018c38b926702ea00440078a0f005e2b54016856514de21e493989931a7a2b941c491d314c62b1406585510ae229f430888c115a149ce008800f001a287c01691d7005e2b542b28287043e48dc1c491d314c62b14065833f07820ee2938c02f15aa2aac01084ef24df1124936d1f311f1499e2b28287001e021c087925ea487043c1b852218cd22592907c25305e2490a8c2c557230947ce551802106360c64468402d8022003c006802d14f1478e29b84a0811b15941fe83fb011946163308598a08f1594008800f001a0384083926714c53bee0ef8124805b0044007800d005a06f68f98ad0805b00b48f18aec805b1a540de8ab10bba018c016802b1df506f68238ac90cae06f4562854f0022003c0068a7d117e007c537802f15aa21dc8eb80cb03be47ac30e91850d62483c09285671441483e008800d001e14dc32b8a6f0aca475c0178ad5050e00c401580e101d60dac1b683df045e483c4dc8d711cc616546de846715b21d6c250520f83be2a8c0108f6908460f3417f82faa30b06f456290471592195c007800d002229bc0178ad510ee47ac30e81df0196) (ReplayFast.packedGroup 6 0xf9c2558eeb16994a063638722a4ff1944450527b80c221d27b0c389022539ce0308e489c4318443564a218b5e2882647ce2500fa01ec03f8327169243ec5a0c8790295023e5a28b3d1ce623945b0808f16d92bc63d888f891cb0dec1f686c70e8a08e44728722811f2dc459e8af11682023a578c7491c4126b654b8d71130d023e5b888bf16d239cc5a283ed1c4a2d6404789b51a4e229c32b8e7b16a1023e59e83071ce62dc46478b4506f60fb47128b5915e2023c0c28423083a07641e0889b0f46210c7b08a6b14ce2194434888b146a266c69386f523fa371410e821f046a0f444d68c70968321e45a052698fde3882739ce7316c22dc43f28b6d117e2da43f48b6516e222fc647807d113a01ec208806100fe43ec43c8f93169249a43cd889b075221d2934c06100fa225c4a691de9ce72dc43f78e72a4a31fa47b0cf611e31368e3288da29a1f0fb45048d7111d6289c54b8d0ea32335c454b8d849c4b38945b85159862a0d0a590c45b164141fe417879a9f2322940da85989da30bfc7c84eb380c21f943f48b650f362a847fb4e5581d619ac2cc451d8a3e14726bacd6d1a4e35d2721c3f1037138d654b88a08a23144428f88409c670fb465d4e2989a21812711c307084901860308b6c9c3b46443584e15887e121a701c2b10839378e1f68b74941b05c41de47e1a2b214fa04ec9eb0a7d018650685c70bb2018471d8f7a80c3378c3f08b5d0db22d8436d8b650ec2027c04c86dd00fe28342e3848709421c0c04e8b690fce04e42ec8b590bba2ce403084d500fa01ec3028b55111a2dc445a889b16ea0f044508a9d167a23ac80f4de3941a17645ac85c716a2018403f87e116ba1b6c36e84d5027201f403d864b0c9a494204ec09f013a01f403f885b117620c23f0ca0d0ba61f846f18b690dda283404f809900c249e42e387631c291f867018a0d0ba61d043768a0d013e026403092790fc2171c70a47e18e82378c5b486ed0dc21f843988e288fc3027c04e805f00c222fc3f04de39c3a378c5b84e159caa10fc2504de39bc62d447018b610dda283409c809f0132018443e8e43116a2d645ba86571da22a5c7318a8508ce174c93c84a09c07378c5a88a0d0dc2174c5a688771c76380a6f1c5c71419365e1e0833e941b04e403e807b00fe38cc5a68583017a38d45b4907f16ba28343708afd16ca0dcc87d88791c462cf43a48eb3043e365a506c1391c662d342c0843b20fe2d7471a8b690b0602f4222807d00f601fc5b0874324d21ba450680d3167243ec43c8e3b16ea378c7688a97146a263c1c18e15248d49a65b08b6524f638d45b487e720fe2d743d281391bc623b454c8ebb1e322cf2719d2691c6549f60ef8ea6a4d301842b0907f24f22d7409c926924f738ec5ba52699bc649a46518a991da149e621d8464a4d3027c04c84a7093e1cb42338a8516c13b4676888ed11422d9444592791691378e04f809b00fa01ec03f80610c9649a43618b5116b2168c2d286511bc610fc5aa84d50c0e1ba405a8a0ca4f31ba43738a0d10e601f403d807f1142229c44483df16aa05c4769860aa0ff38cc83f8b70a4ef05c430552758e8e385a83fc761110a0dcc36d8b650db22d8436e81390d8a027c04c807f118222d45ac8b75167a1d1c18384a7094a1c0c23384871136386c2c583c1148e23ac20e8aa507da41fa939ce65114549c64f289991975388e02f86d90dc2323c1e0806116e2226c71187dca4df155c7e1925c929b3ce412843f5816e21d217ec3f50fee0bf411a894ca4db050c0a080af022d49a604f809b0c96195c3618b58a4cf235c0da8908a4a318145aa52478df221b41a25245894a46fc253523b8f8611643cc8531088548de3d2877ca4630db4934836a95e70f8418e8af3244744241cc521b85361e7a532c05314c94826196832f14fd3efe6788d6d15ea16542ce880310d615642ad8fbe95eb33c46b68af4a40b012c2504e478b62391a900c9c5153547ce2de8580a3bb141c0d0806ca077157481d51d985c6216a28cc9c710ee22242f8917f114a14640d880a502fa0b7c47f890918e224dc46b90bb02b20c8c4f24fd38bf617c40d881811fa5475e51a898f1f3a1be28e9c2810f0d473e23b873a9fab22347ea51b5968a0054009801714fd46a64d58a58a31700a401386f6a2cf1ce439b8477049a010a873d1d90c0d437e2d7887b019a419c0918e2e93c312ec4f08936a1bb2ce400a80170026298a85bc31506ea0d4a848c53b0c360b72833c1dd0c3a1ab2823c19d01b13e7642f91a89f372e545df8bb117863f745d94f91860a326a48cc42912310036006918a9ac300346b04f8f801a473a7c4c00d23693dc600690e69ea700348484f47801a419a795c00d1f213c260068f9a810700340414ef5801a3dc267dc00d1f1d19e6006867881030034040403f801a00fa042c00d01090106006804099b300347c44043801a010a58ac00d162932de0068f9c9967003478447cf801a1f3a31ec00d0c791f6e00687da8f7b00343de4395801a0e52645c00d196532060068cd880db00340364aed801a3202572c00d196d2b5606581df0022220c09590b711e2012255cc1a1032a0eea558c87319f5215e42b85d314f1215e0068ad51562010c01e85830b02141455c8857094a29e40068081007e00f4460887f03c6050406c4ab9801a))) (q (q (ReplayFast.packedGroup 6 0x229a758c86910ce195c75852cf98ca4b364448c2aa5971e7c3cc82ed053941161829044a5931e643ce86e905d60a72963c05d08c2436c38687111602141c162806ca58b1c3438a92c38dbe08a2960c529087a134a95fc01d099a0a7a95ec05d099201b431481630c0d4aee0868370a5730cbc1968a6ea56f209445951a58386469295ac1cd25614ace3aa8738a563071430352af88f2168a956c7f917813ee61418fb8a44f23744ab41b38bf217c40d99226a55708bc940410b82160202954c1c9017503f607e8080a53f076417d526984ea1dfa927c5c30b45491e1278738a477279454a88a8a46f1fe4472521b97660c745d8521189f213528f5c5af0c9a1aa2705c3751c15476e5f5821f173147261ba8381172d46ce0e48408a3571834302819502e5469e0338648a34b02d40b9400d80ba004c006519d8d8e46728cfc6c71d6946763908745232b1d0c5d451938a421834302819509fe1922290c52109ea15328c4c3db0c1a18140ca85030c91460e44690cba1963a328bcc5b503be47a46f24efb81960e0c77d5155833a0f72880c3bf040a094a866c54f0b5e348c438846d08d63b7c7564cbb88060f0c5fa499786ea16bc18a80ed0196077c65d8997024942b602e8015002e004c53e506d8946129427e8464a06f072466f502f843e1dba815c44509453ffe178807a9fe3043c2d2407b80ba01ea7d0c05d0d123e8400a8013236a010401f83709f7721e47dd4fb390d63eca7e6c74724213ea643c8fa89f2b21e47ca4fc98f4a46ca7bdc5611ef512fe37384be9c670df47194e3d862a38f2767c3791d9d38963d68e249f8321e48bc4b2586562c92414c05d032201b2413c827011620a27ddc5571f993ece42f8fc89c5b21e471643c781960f1a7d4c38123b53e4e44e8f929f2b222c7d94d8d8b6636327c6c879248d00b6013802c837b009c0de4f8390f647aa7c0c03b23910f2e2d883ca8edf21ec3b74265913a09927bdc5b522013dd64438ffe9e9700e48154f4791163e0225fc4bf24753c5e43b8f4a9a6321ec6984ec390f246aa71ec3791c7912ae43d84aa964310ec5904b2d90e62cb275bcad7206d3ace1c88fa89d5f1b2491b4e7190f639c255ec38115790a1e2d882869d270e049274e7b90f2467a739c7cd230538ee3a491549c4b21e47574e1b90f246726f2c87b1bc936b64488f829b3721ec7dd4d1b885e3f02687c88d205d2dd62998f8c96e31b3c70d4b6d8ff23b5a008c879002106de04b81b696d322248c44b6590f643325b0c87b20d92d763728f9496b3222c7ba4af990f22be25a8c88b1e2d2d36374921a9693206486345b98b7245925a2c42b23492cf619391a696731b747f84ac985d242b2555c20b159127ee0ff8aaa92cf02d48ca41398dc2464a04fc4a30a46129a04dc05d002a004c00b8a5c8133366c03f402f816a00ba047c3b906e2070c761811280ff01740098017002a2c5203ec05d1b5901ee00a8f4680c330246328a21183501760478b5d1a1e017202fc2290e25017603f807d00f643ec04c805d07062db49548b3880bb026403f807d00f643ec0478b5d00c22db409c8eb725522d3459c887b1c762dd402e8b511d2621d202ec05d011e2d745b68eb7169a01fc03e807b21f602649548b390196026c4c5809f067d01762c58e2516b2023c5ae8b7116da22fc5b4807f00fa01ec87d8eb7169a21ec04c92a9167204e402f805d1a4e22d45ba8f7b0cae4a848f58b650c223f1c5aa83d7199e243a04fc09900fe01f403d90fb078639cc5a4409b8422023c5ae80610e22026422a8d1b10e902665b68b4516e2023c5ae8061013e026445f8b6901360844387929f16ca27ec59c85dd094a119c59e83071cf62d843a38967147a3a3273dc08f16ba3adc0308b4501360844387929f1c4a2dc445f807f00fa01ec87d8b4d10f622d444b8411029620b45a4894d0e71378e0928a43925e27f24fdc08f16ba2d145218b71117e2da475b8b4d00fe01f403d90fb06ea38945ac8de313f62d426f1c119011e2d741c58f3c81372dc404d8a971c4a2d640478b5d117e2da459e926916c239ec5a888b516ea0fb432b92a1114e2d9494f8eb2813701fc03e807b21f6023c5ae8eb7169a21ec18a8375013602644c7899b068a39c405e8b390bba04ec07088b51bc60d52934c8bf16d20c1c03f807d00f643ec18a83750e8e08e413688b512c22dd464391fc948738945ac808f16ba2dc445f8b691d6e2d3403f807d00f643ec1ba809f013216b42d784a516a2119c23e8b61116a2cf45ba874704720fb49348a42a553023c5ae92a7871240fa687c76116d927ee4fd80ed03be195c6878a2092cf1e8c94f896710853a2e1ba8e8aa54b0fb411c90b6a5470cb443a4dfb83b237ea950c65711d94a7e0478b5d0f822dc294ec32707fe0da294dc01901b14a66065837906854a5e22d8586a52b196c4b2529387da42da7c5c20704a1023e0478b751c7738ec5b649af887a3e2a1e8c9af07a14a462ea8582a51f0a6c3cd4f4b9a5e28cc7a54e1387c2384a168c41f084a0b441844f4b9e9615b2946c31506ad299636681eb0de9201e5328806a5171fd4424528993160d0293dc01b01b1323e440836a811f023c44e8c8f24f54a1e15882b708494a1627884eb0d654a0e47880469d273a4c7128b5900fa01ec02e807f064e0cac5a490fb01b2) (ReplayFast.packedGroup 6 0x182a9f1cf9317894f8600e846507b601a49eb53dfa63e31929eec8af0c114f6e622887718114f5e9eb93d9839a071430453d7803205cc3054e3f880e101400a42a19c7e0a8424c80890032439c2c193d5832205ca9e9c6df27a30ca443a53cf98ca315c7088c4ea76f12642c153978e7e081c43a42a19c7e022c04493b70dbe1c249cb84cf1fee126424d840f05424f3645c8c60a7932e945f69005177d0a8600c83df18c2226c20483290542083c1b3835f27964f2460353cb827e05040cb80dca7932fcc61b8b8f09562f129e3c6cf0e454f166188bed177e44b45c453c397e22f0c61a84ab17194f06602854f182d4b9e9738ba0a77f30145e18d6917194e5e71f808901164e5c20753bd97ca153c5f1539583264e529ddc499091a168a9cbd3b70e121b7c71f808900324e5c0b9819311364ee67fb8c60a76f38fc0458089003a006423283db00d205cc20793978d06182271fce3f0ec64e5a9d6cbc1043e2e9a98fc88718ad43a68748c549c7f0cb498f90e7074e05a41d9845d00da38fc9d653b5988a313c5d68bdf178e4b5618a92d4a767319460d865718714e669cc8c10a76330c432b8c12a75f317c60b865718694eb6045938f861e0b2298fd38f0ec24c7a9d5cc511862304c5d28c4917124a849d4d00b26214e8e62f8c4b1c22314a9cfc257041d4c7e9c7931f003a11941ed84fd091a1d6c9d1939ea74f31746328c1b18ae31146048c390f4a21dc379812125414e9676a8c3f0d9e30f29d1c6710c160e9c44d88c8a74330ec60585af18394e7e5a688270a694e7660c8657186d4e5e9cb90e6a7370484379538fa63e4e3c33888caa71f4e3c63053998cae30ba9cbc3a7272b226c630531f8d064e3c63087610d064e3c196801921ce0ecc1d381690c0a21d42608203263d4e4e1ed8604a7234e449c98b7f0b662ff29c9c5af0b622e129c8cc0f17f216d45c0538fa71e1304986538f8c120e9c44d538d93322f745c78ecf18314e2e1ea806c95472a8c3f787e9027229729c4cca106a54e1e00990f0a70b141c3cc4cfb80da132467d53838392070c1df5381838602d408b426f843e0e04137537f8ebe34429bec2370ffa1c8a9a0c0152681432e36790ca9a7321dc69c537ba1ce254c30553799c8215b42a88c0ca6ef20644595375949e24929b9c9b107f14a7e94f84229fcf053c7f3537187b612829b7cee11a1a1a24343800ca61f1b64987536d81fe0e3a9b5c32b0652215a9b4c6d90eaa4b1a9b3c329049a3c541b4936582060e3a9b1cfc10f4a46c29b0c1c7064e0efc7ab82bd053d490e344868726be093c921887306524d2c39f5243849e0dc492185a116b94d7e1958013049e4aea9aec04106e14d6e1948080a6b30f3c212493f931e24fa9aad355077d4d5e3088de4a6ab0ba41b852af8b764aba9a9c585160203629a8c6b70d6a16029a2d33d0d124d129a7c4ab17110426203810906e14bee41192faa69b101c081836ea697120c0215349821e4c8a9a2d33d0d0e004a921cf0b06e24aec9919327268a00fa785c40724851cb62428f0b07f60ff439653479ffe1cea9a2c4830e7d4d0e686810d264d4d06009801714ed4cfe29981cd05e6005299ec10d0b554cee40e881b00194ce6408881300194cde4aa88fc8e6b1a2408787350b554cd606482faa66713449655269a4d20eda998c483090a004c021532f802e004c00a8a828e5b4bdc03f872d0b554cb61278f530b554cae40f88b2a65301b42318580a64f1b94371803ea64b093c2028368a647208c412800ca6430ffc45952bd8cea4af26d8cdb10d5d48b6400922ca63f022c044806d02ea133c42c830f0fb20b2242cc85910aa0b2298eceeb23e60674282806ca637181c3028169099201b2756c99b12fa1b447565319883a36841a053178712012a98ac5bd0b453d561e98f5485430af415053139be20bea708c7f91d923842988c3072289359657c88790d8e359224fc04b093d0a5e14b8014a61f1d5404c530d91364c2e1ea930987a601b2983c3d51ac14c162588c9a9c070adc701530386f60c7c11891fca60305d403681c507a64bfe14783b6a3bb034c948405d80ba4772902c05d2409358602e8d609f1f01747c74f5380ba3d4a795c05d1e553c2602e8f0899f7017467d401580ba0052009c05d0025005e02e80169967017465947cf80ba1f3a785c05d1e1518f602e863c8fb701743ed47bd80ba1ef2544c05d15110e5602e8394991701746454ce580ba3392640c05d1901012e02e804a99bf017466f406d80ba01b2576c05d15d92b9602e8ae4a5fb154c2aa8ca0a5f711ec39e52f99856497463252f780ba01ec0098017002a010c39e52f58f761e72979c05d0c5e18ac03652f18336160a8c6c38323194bbe36e86df14f143c602e801721e13b8e02e86830d0a3b8a976c8d311f60c6474952eb80ba32cc3ef52e987da317a973cbd3047230c2972c863227f0fb41aa47e18d5244fc3f052e380ba1d6c250849d0bba012a970c05d15da1e6a96fc5a30b56172408852dd80ba01b464584c50c0943ce02e801721e540de02e836d0e7640dc39c52db8a5a4b663068d250c0a4b5e0ca91a49eaf07347ab4e859d0a43d296ac37704721d143638879043e1be45188a3b190e23544ca835304da104c1a052d390e61cec6e8863985e2094231ac05d0c6a18e403652d187da)) (q (ReplayFast.packedGroup 6 0x202e150906927da1254246880b0c5a5164a2b875b0c5a51865fa8bc728bf0f0ca2a545d81760202a2cc407080a516440f90aca8b33d6c85653ed87b6373400d8ab490170a848348503101631bc232862d1176318287ec99b17e62eac62690fd17b941a69f682a120d218b4311945928b71d8c4645459854241a4a2bc62d18c14fb645793eca8ab2fd45ef8c4f18ba3f745d654538d8a1cfc9d253ed85424fb4a28c01b08722ad29f6d06927ee0a84979862d27da513463087630eb6514272ece5d02e55146204830f289e21d4375820d04060f64164544f86520cac042544da7ee254c0098ab5956a18329fbc089038a254c30653ed854241a4316862f0c46022c04389530c1a05cc72e875b0eb22332834c2a10a060f6c2468dcd24f2006c24c8ab520d2183445781cd081e0734313808b0d26102c43a83650b4d4f8651c8d3d180e390460c53d9974a4f8461e5069888a0a841ed8dcd20d24f6c630876327ed41a600d8ab5115e1832801ca3327dd2ad60ca81c502e50a8655a906920061bfc1508fc707a60f541d2806d09ee1e7a150cab520061bfc9eb906905424f640e6944108aa29f29ecd069156a0a8471492b1997e29f2801d0692562226c1e983d5074e400c03652b1a7b24ad483493ed256251041509426a5634f648348ab50542111417982eb07f64f5c01892b1259221cc0b884c9077a12642c180d500da0f4c9da53eda56a41a455a82a11c5232fc3038083010a0e9c44d90aca7b341a455a82a107b64f6493b860525624b24299801727da29f2a14c7630eb620ba964c79d0766182a958c2f318de020a834cab520d21bfc9eb92b1039a50a2958cab520d21bfc9eb82a11c521d849588a791ec73d8c0095069956a0a8496492b520d24edca14c8af081d509e2298a7ca76f4edc303506985422ad496492b501160bcc17582e527ae4e4c63788730992020c24c848d0b064f54057860719fa192c457869320d208ac4609428a0d3160c05780bd05de318444d83c108160db41b98c4317e6318c5e2910310f20c5c8348a96a5930f6c9ec9393284e18145ba853324f201ac964542787b62c64305539385e63e8c9644ab5956a4e4ca13889b28970f4c1ea845f00d951260b88a7ca88f5034a22ce6516d9510e65f94250c095106009852b24ed50fe93b8a78a87b229454b8e632877315c5ef8c4f203a2eb2a1ccc0910f62f1aa1bc5ab0b46172c4b35435905a01fa9f1cbf327c6318aa18d43117e950ce5fa8c6528633e4c5e350c3a1862f22a17cbed0fde2fc2a16cc35186230cc5e9940d1741507634190aca727507455a86ff2726102c207808b12a6509c44d860b032640e40b9542b97e62f1418b839aa85303541ec82c900d9509e55a876118c12abe7328b70824f049c5575393915e4e4aa0ec08912a64f62a07c31707860e6a9f5c87b02954f760458408a7272ad437f82a110ea181c30280b928492ad69c993dd05424dec0b894250c0a0e9c44d83b1256a2ad4a0793eb0821503e200940e956b0fec1ff941d18c221d421d8ab51de950964a984390109508e24c90a8a843476c5d9541fa83e1822956d2ad177d507e9ea8582a83b19c4856541b988a21e45e354198cfa005c0098cd8a82f02d4089541198ae1fe462753dda7264dec0e293b7a7aa4eda9c9d3dd07b64fb49c9540b8c1605c4a00ccd91de94e4ea0593dd07b64f64150941128024e4c20854158026007a9c9d41118c24e4c1ed93d9088a1d04a0a80170cfa19c49d354158eb61bac7245413876221d2a08c3db27b2503e63e90aca81b08e464b540ba7ba0f6c150860b02e20ec49f5d3eb01054ff61ba8bdca7d710ec43a53dd87b64f649f5840f07b64f6463e93dd1633005c0098b1908c94e9e6228c570d924e9a9f5c3db0c164ff404393eb0eb63974a02cac111354fae04383db0c164ff430288af0932022c2469405088a301c9f5940990ee310aa03d4071116221c5f7540797ee223c62c540591861a4c2d391a50326226a9fed40127f9500e2a7916ea7ab02c49ea53fd87b61814a0193db0c960f7c222874118c21d6c9d28c65280a4ff2a01d405080a19fc630875b280550165fa888f18ad500e9ed8bf518ae30246278c5d17be2eb460d831d0a9e3f32a00c76318c14ff645293f3952e28d49f7d3f318893df60a58bf485430a8495a80151efa4ff49f79400a7fb1b7c38493fca8033df415092b5002a4dec1d3889b065a0fec2228ccb27693df615092b51efa00529ffc8790df14fc69f88c449efb3df49f7c6e927ad3df60438f7d00324dec9ea93b69efb0a847be93ef0dbe1c249fc93fd002a05bc0e6860912a60a6c3cd87550ebe20ba9fec32d05de4fee14a820ea7f310042018014a7df3df4150844507b62d3430281cd002a10049f7876327da4f6c9fbcc65188a315c5d68fc918b94fd69ef93a518ca4fa44528a97146a4fce37993f198ae1e9462e53ef98c24fb644d83a70c154fae6318c5b18862eac7e48c54a7d32e8c61e8c3f17aa2db4732901ca7c3312c7e48c48a72b300c5e68bff180a30045cd87e911c93df600e8019272a1bfc23283db00d23df4302539585424f843b0939512a64f5c00a81cd27ae4ac400a53e782962fca9f2c88b17e94ec645288a3275e1fbc9d85105a20a21ec603510598d24e346978c07220a2e3a9ebc2f305d61e6a9cad3d7272a) (ReplayFast.packedGroup 6 0x52c61f0839aa95f3f8c5ab4223a66e088aa48c3e117b5508e1f08bcca5970c1c5d151b9863a2f725aec07f16ba2c5214ecc61156a52c414e8499092a4b2c46586752372181a965cc61156a0a74894808912a61234a5882a129721d9258cc241054703cc7c0429da9621d946308ab525960a8c58c93b70d6e45eca4f84c90ce20a749c352cb854652c49658764963352c458c87649cbb02bc01f4b198546318455a82a11eba4b2c9db8499091a52dca5c86928547318455a949105462c6435b949696331194397c06900d60f5c44d42a398c22ad4a4882a30932525c23283db00d2397430542a3a95e318455a949129620a8434189530c16527ca11848d08ca2c64034806b104a3b2c1888b5d05460bd43978874a9871e64176879e853b1b8440e949b0f360a3414e8582a98353043f78bdb16b22fc2a60cbed16b22f5a7d1c8211f4552fe60d8c09178e35a45c8549d8c0a133c2c193b7293a52f6043882ea9772084146879a82db05b4040535b86564d6aa5cd3770dc23d7434288ab16921e6c174807ea96f1b847ae85a31a1a1a04006933b0f361cfc1468ac8a5971b847ae8dcd08ca0f6c035879f22520a5c96554b5916652cc3025495a7fa2f12172c2e526f652542c154b38a5a254aa58cc61116e230ca57d3e7295b310c43c8bc4a9570fb45e554a9a73a318aa53d0510731526e37482970f35231e89484c92936181c33a88c6a937058c0b6949b00d9529647291b4a6db0dc41b4936d007d528e7328ea8853b01b414e80d5010552862d38875021a1ba401f549f8c0a5254305549d8c0e4edc41480b1293741c4040521b9dde486aa4ccc1518664fd46dc5497a6f642a4a4ac1c727a9524e2358594a923181417283daa91f3994454548d8cfa1a042d38b25001a24e466c548b986e2e3c2da8c06a9072fd46278c5717be1fe463d547597d62fbca1086c90df150f61f38beaa8270f9c5fa53f587ce2fba7adc21f178d2dd645b8c60956b18b46e649318d061a148564815802605ca405c6231b990b9630293b70112254a150c7410542140c4058815126210e421d8b7527ee3d6c38487531c922ad49fa82e5082132d665a87ef0fd2312265acc4b0ff2314a172c2e519694fd61ef8c8b00da4f7c0b4860d18ca192ca1e4f5b9262114c405893116ea4fdc21d8439102a0a8428184450ec61d6c3a0801d156a3d6c72493f527b631949d29003147e50ea9face4907a61044a44947710e93d6e1ef8c8b00da4f6c0b481a10c1a48e432593f4956b520ca094931902a51d455a82a10a0620543b1880b088a1234232862d25e612543ad82931eb651bc3748931099e4ed4a14c3fd07f642b2498c79d05e650a4299893101093d6e20084031eb52ad640a8ab528eb1bfc3848ff6996b32d443a4ab58542140c40a87630932202c2228741091a1194311862d0eb62ad41ff93b4956b4f7c9d283df2836400c54a93b507f651d49d88c64902b2ad422a8814a9130bac17282c8a77f4efc60b523987f60c9c91c481590162ad45ba82a128ae20525bac43b08721e7c9eb8c6f076618340e68b74902b0a8424c8815156a10dc30784450e823184313945928e2521e634914f980e50249f08c4318aa453c62d54858de628cc534884318b9520e2008683002d504ea09860c902b2ad421d843910160a846308c8b102a5206149879e902b202c3ac8495156a10ec21b843927ee2054a408e49082152061fd8c4318c631545d58c4d246e2f72a3fc535002d20562008403002e1a0c40a8534a7ef07349fb547d90ea51ee197832d19b151e60418410a8ef0cb4115545d90e61ba4a2e547587fa168c33e9473802a506255ac2a128ae2ad27add0ad0d06207c7ad54718cfe168a55ac2a11b9a1d7c55a9462a8df4f5c14994478f361e7c267882ea3670ecc30650f198c631545d58c4d18b6511c5ee4ab5854237343af87090dfe2ad44054cb5875e0e8c1644ab588020c3c6308c8b07a632d416448b18cfe4eea405c80b0ec20a84458880b21e22ad287ec5fd0f3214cc4174e7fa7ca319255ac75f119522c673f880b0dfe1c2415088b11fee2ad2458c5fd11621e6255ac2a1156a43c63138c60956b0a8473f8ab528ae39fc40586ff0932126c3aa875f27ae43c41ef838d081246cc0df81411b8243f44dc946f17c62e6c6029005176951be6e090fd13724f0c5f993b9175543c62038875289e43c255ac01b09a22ad2a36cbf718164fac5e4546b9876302c5e49179172551a6314806ca1e30cac8784e7f9cfe0a8440587090dfe3fdc3af88af28c55146604854f183539fe15094511cfd519e5f18c0b1f262ed2a32cc0717e6315460c8c4d178a153c72086cf062e45f28f8cc0717e62eac5c78bc501960e1418b91f09cff202c230880b0e121bfc150874109323fdc24d848d0eaa1d7c73f946398c2516631388caa83b301ca2693e2a77340145e25069841e020a73fcff70c1e11142d193b91916189c3198c6920d2507405e8c0718aa2eac6268bdd18b615bc73f940ca89b21ec5e2541da7ee0f7c22281e30812022c17582e512a60b2430683c1028a46947cd813b1dde2fcc9f6d10510ce0e6c9c9c9a5271941a6202944d289e21d25bac533002d202e83482a1101617f49c981cd16ea103c31681cd28392dd62818dcd24f200745ba801690170a849f686230c5a202c464876328ad))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221c71e8bc0869f153c43b88a1152e28d46fb8d711cc625f437993bf130e4a041a787a517b1214614e92b1052e416c30583ab02d249dc15088511996539c43a820928163d94232540b888a12642c1904727e752e49da53cfa7be4e946328cb527e6228271ecbd9182a38f45c5539fa7be4f3a97fce49273d4ac614b829d0542226c95894432a620cb497f52b190a20cb41db88c7841a21d2428d05b10a10a5e185829d0542231c9588cbf0c0a181c98d9529199e05bc161829729c622ca14bc763099e0a7453e86e92a2e0a5a958c8c706160a74150943f25620f541e9806d116a21f446084f728154ac6150829d287e4ac4463951f05420a74a1f885105420a74a1f830b0a563b4c3ad907f10e94ac63b1830a918f0a741508f251136231c958551f9f2e29f2a84c3b50f3d231e150829d1e4a214430183b9065e29f2428d27714f90c2ea8f82a1053a0c2c42888c7287f2d34301949c918f231ca1f8ed390e6180c76948c7aa1213dc985952d2a12180ca9083bf05321e5453c88c72881547e185829d0542547c792c32d1e49547e428829d0542547a83fc32f0752020c83f552d9f2e29e2a8fd43f0c0654841dc55098c160eb43cf549d865a52727cbc685065e05c491e944090a35424185829d26360a4c303816f0c0a133ca8f82a10eca3e5c1db89f528ee21441644f97997e333c1618a790dd23c247cb8014aa4b28cc87a5509853a0c2c98d8293197e0a84a849511076d5426185829d0c0a133c303816f26360a4c37f879b1ffe1c2465f8ccf2a2a29e2185cc61053a549482d860b02d2547c18595330e82226c325844507820f4c036845d18c62f1462a8bab188631347768887043e0e043fc9508aa4b0a74a92832d054254b2498c54f1ee9205e65a88a0861754d414e95252a66547c1509537116e44140b4832d088a24c440b8295076e0f7418582f504924ed2a9bc2a1296954d6a99951f0ec954b6a969530aa670a7437f92a32a4954c6302860709ee05a4036552f87da2f62a96c28f076e0f4c6305525853a510c82d943eaa3f0a74150951f1eba00c4a92832d05360054a95c16f077d54a614e931b2a4f0f4c44d5525aa3e0a743708a792a470cbc43a5521865e29e2a8fc29d26f605c4a8d8a789e6323b43f48f30aa3b14bc299873eaa371b949515519865a545e3728f7304960052a8ac28f041d544e1969504aa230cb453c550f988e2ebc5e492d517c14eae6288c4b29de4eaaa86cc5f175e2f84a85c3151f9954268eb8e349eb73d6c5d65507862a45baa82c083010a0204a1a5141a2822422a81d2e917b553be1f68bd69bc703b46f14e2398a6388c5d3549d85360efa9f4cbd507da4fa2728d3a527e24f6c728523798262e7460a9237179d4fee3f48bda9ee74fec00a4d2b969a0214172c799298620ba14ec2a1088a0a74a7288e71a562ad444d887d10fe22fc46083c11e0a123423290a905ca1d6ca4f819d293a14ac036864b1ee653bc7cd950102960f9c8818879153a3104a6d8ba2aa032fac5cc8bed25aa2f2a7b9d48d1ee61a4c838935b039648c2a7fc14b29aa535c5f58b9917661fa49b14d2b9a560a72347c08b0d1d53f6a4f8582a9f73194a7ccc4f188a31745d68bdf29ef1fbc47254f59cba48c2a79ce67216d53c65ed9005172d53be5fb8c5118be2ebc7ee8be0a8bf517c5fa54ed972a39b45d854eba93e4dec4a9808927a953a65ca8ef917613a66a6190691d31539e37f8874a9cb0a74a728d2b8eb634aaa72c8b50539538e3c888749a57239ca0d84450e8234aaa70cc3d174a2be45df54df840221d2a6ec5fd116652cc4108795271d4fbe6048c39188a313c5d68c1b178e1b1c10f91f18a9e16bc4d04d2b97ea313c6228bad178e1b1c10f8d2b15f139466278c5d175a315c9f783070fce28cc534884291cf1d8414e48b18c1644a4765429d853a3944630875f28b20a747288c610c5a1d7c3aa849b0c4e12643078445116231a45718b6b17e6313462d8bab186e301c60c83070a9e2f1443d831707020f0c8f88efd13e627f46b6899511d627dc1a18425200a13cc10980bd018a07441f18f8111ce04eaa6dc8eb2009163e2a7858f0ad9520e3f78ea89df308e477c541da0163aa2728c29d1ca250729b5d36b10e95076230875f283950eea1d8e65290552e61b4812f06e14fd645294b927e9536603d800d06dd52e63fc94c49e8f3d1ca5c8beea9af2fc47c98bc2a9ab2fbc7c98bc0a9a702d401f509ba1362fdaa62c3e717d9427684e8c0aa97323b45f8511581ae160a834c4cf22290a5e14b9068a087133c82153ed83263b2a9c9c4cf0ce21812834c79b1ffe41a44174e51853a1bfc1508c61113622dc72894c5220a064c7658874a20b181c305868312a5394614e8c6111360f0445c88b70dfe0a8463f8e510d0a19fc455848d10ea526c3cc879b29720c4c27b8275057a2aac0368083033a066419580b7088a126424d846102763e6c5f994d3220a219c9c983989ca331fc14e8c6111360f0445c88b70dfe0a8430393770c0a064c27b91a500da52ec40a81bb10ea0c4c9ad8145088a126424d8461277639447cd813b17e64fb4a69d49129a32eac6268fdd17b9533e5bf901f173553365fe8c0f177635a45c254cb9832301c2d88b8ea993388c5d254c7973a388c60b54c58d0a021c04488b30eaa20aaa5bd017156d) (ReplayFast.packedGroup 6 0x3dbe37f85aa91cf3ce44734add85860f72428c2c307751bfe36e86df007d0a866268b7118a9037614e875b01b9045e7138ec681bb0a7406e81170c1e0a84222874110a24ddc56e8c610c4e18b437f93bb290d216600b816f0c19214614e811718c21d64a2c46ff8eaa0a72232d39910a10a768018859116a400c42c80dd053a045c28186ff08ca1d8c1ed860d0c4e18cc00d92791ede05cc04482e527593dbe06e829d022e140c37f885927761d8c801862707b618343198c8b0936126493c860f088a1d04a40816f1c924e940f1938110fe21d40a0831327224eaca87939527d248dc2a788771c824e9c4f9888712f5216637f900310b222dc3b24859853a1bfc1ed81170a06119406e90030c1a189c319801b093249e4246860f088a1d0442c85a302e631a40448f6f05ca453a7b7c29d0dfe0f6c08b850301ba400c42c8627091a12642d192790c1e3dbca8b8445280e31a4a3248598dfe1d9414e86ff07b6045c281846501ba400c306816f19160f4c24a848d05422162834cc4d1756547c6214e6f989a2eac6218e6f17892166427906910b1400e14e86ff01ba318480188bd2311400e801829d022e140c37f8c610ec6119400e801b24f20f6c06e82a10e8246243068629234a05cc044808705ca094c43f8c6506de50ea801c29d022e140c37f8c610ec64f6c232849524f20f6c24680dd054211143a091890c1a18a40b7806d2902209c29a80170516209c9f893a518ca400c65a93d9147e29a4391822f05ea0bdca4288431881239e95882528dff1bfc22a88e6a71f0f9c84d4709973a304c60a8bcf04724f1a37fc761271e1d7c38486ff022e0a846308c8b07a65014a6e9480a80b0a8408b8c61191603744058601271e11543af80dd054218340b894e7065a22cc042808310554e3e3b0875f28c6045a8b8cb9b04722f3214ec29d22e2544406e811729c6123498a829d054221fc56e86230c5a4bcc2bf862f0af2111424d8453280a05c40b781e30286505c9c7836b27694e3ea3b832d07560ed4041938ea80b50148dd429da892114c14e5449aa22037408b94e3091a4c54311947f0c5a0a842228741283651249d293df18ca400c54a93b3102d5126979944905263242a71c7612a2151fe3b19510a89318b4979907f10e61ba4a2491baa0ff52041498601099e11448dd907f077541a6145947e9ca3010c01f85a89017183422891bb065e509206ed043022e17fc2fe85030542111483480dd0cde19fc33e86811016126424687610eb6169c93c800d05ca4eb47288ccd191539463a08e50a84f30145e1887b29ad4fbe5d48c4b17b608e49d1480b81ba19fc33781170bfe0a842bc92f308a60a748dd8451065e500206ed04301ba22d440553a7a74e30fa9e7cb9b18062ffc9b18bb49d7b3af4514480b81ba410c45e81170c1e11143a0880b29c61d6c9f7480b81ba045c97982a10bfe202c8b8c45329c9202e8dd8451065e509a06ed0692086045c2ff860f054211144058c8b0c66189c31691710d1e006c21d94e30932126c3ad90fd01ba4eb6a3694ff1dd33bb45da8877177903769d2864b0e8246ec193831301ba3ba443f813f27224eaca8793e9272a21dc91b854f1eea4e9e9d689a0901741a482181170a06538c405868f279e119493c875b21fa4e9a9e7c80b022e4bcc2299171822e17fc15091709017538c8349043022e17f432584450e82202c311843b28164f6ca61875b279d538e3b09042a2e30a7422891bb065e3bd2834c7632087410ca90867f29c645c4a8884450e821154325951720d1548608b8c610c4e544463491712086183c22287412a5a453a958c2e9256145c68218b750542045c2ff8c611916538ca909475199a501c31395110c9611143a0952d2a2e1d648b88c62aa5b1154a71552983b231c2666c3d3199954865ba811718c2189c64595112086538c2ff860f054231a4222874108aa545c3ac9521280e5192a90d1bb064e318c9f48c4d17562f14a8fd2d517b9410ea71843b022e17f482194c32816005c3428f6f1195545ea048c06aa23515c08b54e3822e0a8414e850329c61194a73832f2a21538e2ff92f308a254848dd4451865a0a3c1df4117822e006c21c843b08a22b0644d860b225221d41d58ac0a74f1d042228455274d51d633e8681002d50fe299882ca81719c433a801688a3045c21c940b08760a5c228845308aa11143a0875b1ca1417682e8f77178141767bb905d174d45c68b8814b152e28d4a3a540b8ec61142a02c32727694fd63648c5688a3045c21c801b08a231843059129280945c69fa88a088a3045c2289170a7e72ed410f8b9aa0d3318c62a8c4318b61e9483453099136115c9845171822e10e4305816918c24c2444d4859a2e22162958c2e3059145c6a3b83b6a0d331546218c5b22e23dda185c8a5061623b4a814e3d87da2f72428cd8317a90c2e6c18bd8852f44a483494c3002d045e14e82a1088a0a5c9588117197e181430394432a62333c4a983ad19960f4c161808b06160f6c24c858325fe411c10493f286171bfc97f4117a5620a5c185829d0542192c82d92770c1644a40b483ab075a21441e988b510fa21fc45f88c110ea539c3629401199608244138369022e19f400a834f86220bd208bc3d300da0f042228741022e117406e849b027e4e449d5950f196a4fa49ca9237069e)) (q (ReplayFast.packedGroup 6 0x5029c2c4c92709569e41588b29c035444a3891a508ea38029dbd3b72b3156962838604ab47302460d8e47178d5646ac88c4cab43100caaf8080a4f31b6c93c559f89f21832acecbe322e23e945e6559b972a08e45df55998c0e4f542c342a58dbe0a92acbc6db27ae1e6c4fd8712aacb133cab2559596ea0a82ac9c7bd24f1564677c8bdca9bb0f7ca6e53e7911e4f9aac7c015002e28b2ac6c7e5264124ee2ff893a902b205400b8e00ab1719fc0e49510ab1310047848082852f1b9c26882969dcf05c47738a0cab0f040401f558581ae4a42167cca31d761fcc94082cf108545263f98835229231c2ac1c2932ade324453b5581818a06f20d4c1a903c155fea4f8586aafb26fc5b6557ba31a18740de4f178b6a0e0c5198d2f1b3e3c5c6778de516ca06f4437906aaaf31b1c67781bd0de555ce2c195730b0155de47b89d0aaeb444c2c15573a2264deaab8c5210a9a149c3cc556f852628327fdc88b1fae3feaab6ce65150955ae0b880849faf222c7eb556987de0beaab3c4c9261543c606b917a854343c41508764aacb2ab4aac555b8a6e212230fc05b143a187a107c29b041d520e62e948317e90a861508c62aa2b0cb4a8a5551865a0ef2aa0c6f91a523a2aa9ec2eb07714f9e18b897aa73b0a2c1db538184ea1e1a69dc1071a75468600b91a0a09728cc6cf904b13c9396672c95229e4f221c7935333991617f42ff92f587a60a4ca40887307794b265f4831717754aa68818bb2a3670cec2b95071810a1352834c01d0dce4cca7cac80f0029379e2648b4c9ab70cbc9c092a9002521560b4860c8543215415047e195f22f12150cc4d0fc231543fc888718c203745d590f118860a843168e8122762f149ce821f070222846ad953c854331343f08c550ff2221c6308bab21e21d046f38e11114208dc11c8233152e2a6c5ee8a35131e398c51582a108ce301c6218e052a2e2eac5b58b2b15c620cc4618c37178a39bc10f83811c4a11247ca85ad18d216d46368b8e9f2b419c7ca88f90ad655027cad0670d5223ec2878f7b93d6556a6f3c64b21e2545c6038c4d0fc231543fc8c6118861b1c5d58b6b16562b8c3a088e517ba2f1410f8381118630dca548f7b2a2203840838b8f01963bec493892b124a28cc6cf8ca31a4e39bc738801105424df45b684490636379a3f0cc6101ba2eac8788c432aa241c43f0862d1136161c5e2819d1f2a01b41e98bf28fc343c463090711756310c3f08bf31f2a2f123f0d0f118c241c406e955110662f1483488c3186e1f84193938b039a0fec9c384cf101a4bd49648293191541a663090f101ba55445e290711066230c61b87e1064e46cc9c547e197560e04621821f2a2e301c6268b6b15c62f7471e906904720c5447290b70896200c4cc899f1b3e28ac1a28e930ad615a43f0507181ba230ca5490710c5a44ea838d5170c96230ca5480dd280a4f9caa283d30526283453c8f25065a41c48d983bd02de48fa8d9c3fd07f64e1c267880d23661e72ab1c171065e4e046b183bf2ac31a0414c80129e131ba41968f08aabf0cbc9c041d780b623ec4f881d6aabb200c236872083af31c429f81d6aab731c429f81d90d5d5566979931aa80b1b9c2689404aaaf011c13955558126025421150f3802643caaa9c50f0e4155463dd84c90a9218c4284554f8a921422aa4c327271755247aa938aaa9b27a429f554987720edc0b4954895d31b9c574554b846e20149405549852601b2aa3c03b00721c9aaa2cc8b263548de26485089d03173491b429d8e821114740829caa87077435945178a2e485aaa0cde1068954fe1e7841eaa7b18b42c3889b017a365aa9dc0cd2a730f3c19f55378b0e1754889553593a21132a6dc10d08ea010a878cc630ebe43c46268c5b0fde2eac5f98c5b1d520f9c54e94db178954ce8028baaaa63322c44d552d9d522ecaa31c6750c0d43c663094631ac20f540b4875f0f8232d43d18741189a315444386cf21e20c9c1de83b904ea0f7c3bf8b6d2a43295454c50f19c7a43c2a8fc0e71f01539607f803e8a371b4439045118a22146c5358e6316e1511e90794e50492511aa88c5ab09221692a73c1670c0d5396102920ea9c71c1c14e4cf399e60d0aa6ec1452855521e45288a12a061fbca774e3d9c7a318aa42d2f30c0d51fe26a9276a883510465f54778762132c306546381ba3184a3186db0e2651dca1d907f19163f1c1ea806d099249dc695507f8db60b0ca37907f1f8d51de36d884f28d32a843cd546398c61d7c630874128c621cc36e86df25de315462688cb178a2eac4438627197e192c338867507023844009901d045e2f741fd936ca8c731546268c6101ba1c4c3af88270e82232c5d58aa1178a189c44d83d507a60c441c0806d045240742a381fd17ba1424260944928b30ff41fd8014a03b08e480e8315195a47f2a24c32d077e0bd40b78014941b0cbc506543b89a2110c3cc853105c9505e5a6829b041e133c3cd82f1105d501623a8442a757181c3028169098a01b29d3cc571d1a31729c0c171197e46ec1dc860d25e64ac40d084f90c9131de63b808490a32a844288228a4130c9c90451ff901e47fa7a1d3d71e854ac63129468a4f3133c4068798a46f188c2c04f6fa67a3dba49dd1bb25e5084e1098319046624ea8d3c4cb002d400e03591a69e6f1b7436f80831e6d) (ReplayFast.packedGroup 6 0x26dc783842518e20c14826560d82b60bfc7d8560b8bba2e42b04d4c313f61e7aaffcbfd17f2302c5da8b7f07ce44bc8058db8abf73b6c45954a39b1e3832a41d5ff2946520a67ac74519e9528e45e924f08ce31146278bf5118a319462e95db29462a12a41cc091836153c6278c450d8e2fd4aff93db2c12319446295fb2905582645e95fe9c1b0c741be8e0cac0b119c29b849cabff57fc9ed8c092c0a581e5e3960398ba30e45fa83c32c062e441c49454ac070f0c18b837303be032cb015605abfe06ec44285dd17222fd45e383c3062e317461c8c0927b6032c0ef83832c070d0c6cf89b7084a0c1c5d65601867615c2affc8bb27b63df2afec5c712ce1692afdca951fae2f1aafcc54f2bef440c7eb8a94abeb3e042ca55f398364ecc7c18b90abe32f945f18be916fa0a9632b8f8283770a940dd93130c5a21f42c186070b02064406e8aed29d557be5f28bf9181e12ac5c05313854a06ec45a9312ab872ea45f88c4b18822f0c6a695c2abdb30445db8b9d26c63052af5cbbd0f4a2f02af4cbbd1e322e529e1d3c318094c4e15287612625579e0869230a6270a940dd88c126254d361e18ceaa6270a949898763276e51b49a695e582962e645e592652bc753dca1355dd97d62ef46238bff185e2e1ca88c3e709554c4eaee834b054a06ec3a0931311823bb2989d5110b8e04346cd85a3087a14a4021832910ea1ba49894eed9dda4d348d7926582962fb2776c83317d62ef46238eed1f2546be41986c7269a578c24a814b28da2afc5a38be5277a2c1c5cc942117d21fbc32b85af060e3ae4235846d2bca49941e0889b0f46571c8d78e52a4cb0c1c1c086570fde579c30e861b24c9579e18383810cae1fbc36391f121be112c932d5e715164c643d89264abcf21a418d83191142235c54b88fd0f623b0aaf2c3810b5e195c3078c8b23e23e0c86f82a7089623f44798921008e09cc4b189611a5e349c6b68b650aca03dc5105403a5922e845dd8c0f280630caaf1c83328cd57761528763284d517e8be856ca76f2fac5de8c471dda09929a6c87910ee2ed2989c4d500d218c48d28606a3db0c1c3d28f309d03230461a4e51a6263b1a0ddc1bb189d3806183931883770a943b081ba9a8329ac4244a8f951e42da49cc00d00264f2a24ac14b176506ee1528939283638040dd849517ea31145d68bc71eb6517c18b8c39188a31743a08af907022af418383c3263226446cf93f107be359c4db8d9d116609b4552887f104208bc5c8934d21591256a0d8f7c8377188c740849523da35040dd93b699ef086467b49399c0224e4a304d4d9a9a2be249cd5dd054a380449c88bd22bd24e615295110b8e043408785a308f211d40068e5110fe101449c515fa8361d045fa8b2f16de31746228c09175a30e460d8bc71eb61b1c2d7854f062e2be41c08307078626444c58d9f2632359c6518d6d136e0f941f182731a0e2a948af55e187c643daaeece01283650caa13d42718bd576e62e87ef18c9572e62087ef188d52f604494bcab832fd46048c6518722e445e395bba82612aaad1d5a31721566628387e28b8b010c04285c4ab2b32d43f38c58ab1f188c2e78580a82b0054a0a54e38026563a96bc9c312fd4ab69568bc89c031d8c152c2a518c1366e30292d70c190a96ae582a12b2a576c45c8c3729c631345f98c5b0e822eac15295b12b82301c70092db2a2256bc977887506262f1418383c31fba2f740838b8f154a36846cd4e01ab6257046038bab17e631544478c4d0d9e316caee8e0110560b2c5e290cb9832153c62687e7111e1b3c5b58b2b15c60c5c1c0887b2bbe432c837897b07ca11b4535898b120a385c5b083c91d971e9c47c4e01980e30642a78bab17e6022c29686050c1a18cc8d281731d960064129837107be5782152cbab2b2a572c15095db17e631544478c4d0d9e538c62d87412ba2380460c95dd2b760a94acc8c070a9e57865e295df862e21ec80288eb10e157766268bdd2b2232b4a0655dbab96538c5f9959518b6313415086db18c21f047af8713178a0f0c5d58aa11fba32443cd8bdd10424e1c9ad8874abb341345b2416d9c5205b430355d7934e503aaeaccf11369574e0669580aba30f7c45955cf949e299a90cc0f3018a4862ae6c9a707354f869f09578ab9756543b2506fa0de3062ae4c7d7044e1c4aae3cbf11c2e2e62ae2c52d09a9570e5ed8ef91751562e6248bd91df22e9aa27cd6111361c4c9eec2c307ad205603484d48e0330cc0ef8b8a854b322c3eb86330c6256ecade8815061e2264adc82a5289e1c02700c2a11e42562c70086070c0a5444ae18edb27b93806150958b1e4218c43199511234a1834ae18edb1c01570e79095bd021a0d948d38cc9007d57063169598ab7f30d46028bc31df62e329eed511234a02d403492df08ea135276dc08927b93806a888e010b923b6c08855bd880a22caac5d58b1e4156ee20388b2ab73022400d84cb02e61832adbcfc70c0e0b0c0c9806caa6f54dc2c04cf7883a107c16681a719ed56d65e98bcd176237945bd55b3977a1b1c5df55b18112021c4154f5f903e3d7a96dc53125b556be05a8edb0c1a13e430355ad8576324287bc6d10da6234c7c090f70b293dfe3678f7ea0c318bc9798f8f20c20aec3cd4aad899e2ab2152d0610e260a9416455ab899e2c42ad4c1bf0392))) (q (q (ReplayFast.packedGroup 6 0x1fcc9e1c23d0e45276e3b383c3062e301c43d8c190bbe253c36d87c10e1e1c34108844508be0d044c98d3d1dfa183cadb494f98b60f0c18b8c0710f630642a78c4d16d62cac5718c6b1886253c06283431322262c4c98d9f197a328c6b68d3d136e341c2b984f313b633bc3d889512119276e11086f1059e42324a7c3c310f6153c4a789911316264c6cf8cbd194635b469e89b72af2341c7de84f30f6223e448289518fe64954391494f87860c5c43d854f068627dc11082192b02253c3d7861b27c1253e1e188f911f6276c468846b12a226e4279894f148a1c9c3909255269f1fc4638494f9386253c2ca8655097925462358d711cc6254468384bc96c30d745e28b6124f30e045d54b6186ba301c60c854f178a0c5c62a888f10f6313436793e7131628c48378a53134e316c1e185df1ff631a41a18b6113ee031410891af24f21e8c6b08f7f0c6612a4302527986ba301c5e2887b03761c5422294650c1e181ca6e94b4a35f21ec62d8c4d16d62cac6358c430f4a55e2855c35d21562fca859c3ef100a229a855c35d14f622dc2ef8ffb98d22b8c5958c4d180e30dc60c8bc518c652a42a7887b062e0f0c44583e722062a5c54a8a9b1ae225f44d28a2b14421b44369942b20ce43e486a8fd09fef1ff412093c69b2f195c7934d698f7249e253dcc6106bb06ec855961b1ff6230453d88c10b8e16944428d9b0a420d741ed907b262e04c41c5435d8db61f047fb8875016e0d74100833094f742ccb0c90ab1ff6586c0dd91af0db61f04386870f08be0844ab88a630bba509c550879b0f3e1f9429691bf094a011495393c902962fa45f28b991796195c18392d11a4e499424a83810e8e25841394a638db61f04386870f042211148f18a7b1116298caff90c50fde0f9c9a78c3094f74e445f18be917ca4ef45be8bb30cae032c1c1887b1ad245e44fe860f132a365c7e34a638f821b6c386870f04221154222888b2bfe4f0c81c8875065229bc531951114f54f0e44595ff27223aa49c78a972bde37dc4c78d712c4a21ec6b48b7b07863a2a8d7d0b32c3242acb0d8ee9276e509c0a5926517321d0caf191aea3c74f0c5f850b3ac3251b27fdd61b2c3242ac0dd88c11ff642cc2e585a50b4611d423c9483275942ce7fd81bb2c5242ca828c3e71d524144a0750b3a1562304b0d96190bbe486c85991e317c62ecc43d9610a3c7586c2ef96192156230485991e318022efc43d8f92a3c7586c2ef9619215623048598cb51d522a544d2938f27d6501c8f18bb7281e051430351e3a1562304b0c85df2c3642cc9c78cb51d522a5c90d91e32b3a501c2a7958b0d9e57f69e4897cab1732d47548a971336562aacec99b2b39478e60293c118a64ebc5e1887b1ee942ce90d9407183a302c6288bf715d62ccc5b98c5918764e8484e8c5f21362f845e486cf06ea21ec1e190cd27ce21c432a865913e626d44d581831bd60e6c34c960c9ff74facb138ffb0c0e57f485980b50dfe21d41ae8f3c9ff742ac460961b03764e44b118ffb17c62fa45f293bd17e22df45f78bb30cae4a840ef887b01960e0c54b8a9b1bee24a46b88a2b1ad204ac2ca86b1088a011423391e29ff7588c85588c11ff60f9caf74ffbac3642ac460962327865864a0395ff27224fac7fd961d90be052a7fdccb51ff6501c1f393b1152a2a744758a972c3a4f12b17c87b1fad58b69888b94ac3b29444d2854f1ae23954a03961d10c621ec5e086070c0a0514254839b1c623dfab0eca511ae237dc2a7940712fa3f5c6b592c906460c9459f8bc10c0a195c25485952c3a1e1a7fdc54f17122e145bc8b8b0cae21ec3678ffaac47586485588c12c36588ab15cb8126222e72b12cbbb16f22ec40768a20ac232fb45f48be5277a5842b10c4fb0fb957c65f694e997d62f2c4728b98a4fb4e445fe8bf916fe300c32b927d25414faea749627254e589ca7490ab112a322c30788c12c3658640dd93eb2c42089ca6dc5c70b4a536c2d153eba80e4e44b118cb52c4a57c49c896232c4a4facaff562398162fdc5e4887b2c4558a61c48d12ac4f42ac460961b2c324eb2b12cbb717762de4a96865724f94f0e1f393c2ac4730745758b3316e62e4c5e48c3b2c1e317aa74d0ab1182586cb0c946d284e32d49e494d5029649945d98bcb173247243a3901ca7934f245f1887b17654f269c78ea9152e2a744cd88eb2792567443d94e8ab3b2ed48e4959cac431c3c36e85c70b4a168c23c9482ac3f0f9cabe561d85023e02b0dc8bf215547965f18be917ca4ef45fb8b7d1796195c8f25619916a42aaaf7d5ef176d363e8968d8f1d9d58561a193e713153cb67968bf8a15742ac4629614a90758646cd50aba156520cb03d4392c0e3022a41d43929055866ad7895309aa1bfcb0c548391763df2855d0ab1e7a520ab0cc4fb0e19585e281870cac232fbc32b8f74a15742acb08961597ea2f1ca1c88bd2c273e4c6325611918a42aab05c99d2c07359c13650ab9812306c2a78c4f18722cbc5738bf529061bb42ef9439178e0c5cb018c6527664f94a099103152e2a547ef8d7112fa269430e80610da21b4ca0780a72155580e5fa8bc72872302460d8c3916de2cbc57381bb11763174b0188852c1e582ab06d099083a0314b06560f87860c5c2a785af03be032c1c184ab1bba42641f283e31316264c6cf8d6d1456) (ReplayFast.packedGroup 6 0x7e462682a30d9e31543638c430d8a31a45f98317180e30642a7887b16562dac571815b0c96177c7fd83c30d061a147718821059631843e0949b297641a445b8a7918b6028481c8bdd27fa0f847ee90f9136a262c92488cf1d150a8e0fc8c69180e30642a7887b17e631345b58ae302b6192c2ef8ffb07861a0c3428ee318c20b2c151894f111e315441086db0f82526ca5d906914f2028481c8bdd07c243e44c58e8b0422276c8218712a1f3321c6b69235216e1654865c23f1f01253e0fc8c37180e30645f982a302b631342ef8ffb18c222dc62d8ee30c96253c8658c550db61f049e89039297641a453c50cb980e31345f982cb17561d1c865494f862e21ec5958b6b15c62f749fe83e121990a8e0fc8c07186e30645f9815b0bbe3fec63088b718b6192c86f8ee3059631a46218c6b0546223c93c894e85472fcc1e183171832153c43d8c4d16562dac571906f12fe25ec69189a71a7a270c518846d130e562463883e5035e50aa0fcc15b03f20a8c77688c121f1479662387c118b143e6339885f118a584a7e8c6c718890a8e0fc82a31ddb23045fa42a383f223040ad81f90ce6192cae48c0883f3056c32585df1dda2194435886d05462c7c6188c0115ae304c5f685af23ca0f0c45a8c51298a440c86f8a97152a35c44d28a210b2a0e6c1cc843121aa43e40fc8fd0a3cb0a8c6274fd9889e039c7ec4a639cb63b3a151d1e50d9e1b1c435885f0c965504af08be517d22fdc5f58bef0b5e578c5f882a30ec24a9c5318bf493f71f044ed89fb0f3557868f2961caa83052c5f151e5916a22ecafc8bf52a821b1cb03903f18893bb60ad8eed182630042a7887b17da192c8af95f718a1457e45a8c4e9ddf2e4c7228be09ddb056c32595e122be2f949de8bf117c62fa42d791e52bfe2fdc151834b071240fc5f88bf517d61d0c77642a38fde2d1c55f8eef17960fb41ba92d1152e266c6b8923506a60d542ca8241047e0a8aaffc8b517e947965f48be30c962f945f890df0b5e21ec5fa8b47157e4ef45838b7d22f2186c45a8bf70fde47941a58b990e8e0c1c75c846b1dda1d84531961117de0c6418d8f3111ae1ea447e51e59dde47928afc15b2bc257fc43d814b2bc2457cb065455916a306a8afd15f116a581c81f515fa8aa22d41c4915f1a2551561e188b528a958360ad95e12bfe22d4aa0cc3915ce2dbc60d8c5d165e55045c855ff8c963014afc8c0b07ce440c54e88eb200a2e6aafcc8b518113fa61ba8e8b068608647f455f58fce300aaf3c3c31736533c6d08af8abc35784af1c8bf17e957860ad95b70c9622ec45f95c990f6306cafc8c64ab6f22fc604559d96ca4942280c5010a994c4e2ac846b1a454a6643d929894f729544bc415b82b60d74626931314f6189cace86c70d9e310c62a89db1f8e3c14adb559d82b629ec1ae8bf31832301c2a7887b189a230c62d88b918c63f5c3f78a951d51255643d88f911fa23444aa80c506860d1c1c08224ab2b0f94a07558b90f6033430e8570ab1321ec7de957911f64134ac2c0cd0ae155e63d8822119dd056e1ae815b17e52b5643d8ad48a33154428c402190f6008287bc86b21ed550643d960ea5ff0cb497f54ff913a53faa58c88f2961486643d9218a76322749d8518b8f4a462a83ac87b20e95236a4685a282ef00640bb526f911249baa89c0192b0953761979512a92f18b4a4b54198d025062921c40524854d860e693609c23221c70852f58f924bd2a06c74728195176373945ca38b21ec8e249038636240a9c4c83329b904261958108a63b017498e52bb86564aea7f1c35501ea03cc9c44ad587062b5228cc0250a3100866b5802083af3f8c0eb5465812651927f5c7ff1fd53f7e43d8fdea0f345b483c5011911a404297fcccb25fd52c618e94b0a4a321e4abc504b90f2412a185c89d0615356e0b88d5aa3071b3c8c1518b910e494283ac38320e93ece01d8fb29e37462c78d4a8f86ea2a3aa66c8792a81426643d90988b8b00f42e254bfa7225332980d439297d05de98081769d0b1d1474250c988da4322546d18b151952d62d794b4a0a3222c82855858656579aa9bc62d2a6d0b3e3a182cea03b0e0480e551390e6544aa4bd4971c0d490e4129242a72f1b949cb5361810e4d827d0c6871f41437e30e90dea3af21e48eb50918b5e42426eec87b1bb9418636d9060aa971d14aa54fbd90ee3ef2a75c57f29d53dce1968f72a6fb1b3c9be4efb8b6a3bea969c01d25a547ae30891eaa5b319fc96c4eb18b663ac2705c3151c15240e2aa8902a1e3174487855818c5e5612a88c8212b11537638b95949f2f3e5c65f42138da6084a98ec2c72639520e2a893569c571b9471552b38db24aca975c50725d53d4e1278f529e571ba4795538f87224e3a9f6c6df2b91145e2708516a57f022c95f521789c2485a739c6d91ce50eae1d593ec95a310e4568405d858e01729e3c8fb11f231c49e388d0a163451c22750ab8d3e108a5b0c093012a10924edc7c12161056e8558a7b06ba31a40dd85df15c62cac5b58c4d180e30dc60c8bc50a9e21ec18b83c316c2520ca5a89db10ca1b1436386d10da6310c3e0870f0e1a084422283411316264c6cf89a31ada34f44db857309e6031446d893702b65784a1554b590f6033430e9098a90749e45e2546583b21a7cafa53eb8cb24f860ec86aca78f)) (q (ReplayFast.packedGroup 6 0xdb24c1c381060e4a0a449c6c70a9e1d0c2d790cb0722177c5758b73175e0e0418392831372289c5358d210ece260c32a86591bc21fcc63888931c5e1ebc3d88835209a4fceaa188fa9c5f0c1c1c085af0e861b1c2a78e531d8e28c451c86970d3e25ec69e8425067238ba6f0c30707021d0c8d888490f461a7c212842307820f7c44d8f252b06322a4c1c381060e4a0c513821f0d8e153c3a185af2196437c4c187f30fe237847298e3b2af220d447d95290d6137865188a3b1ada23542ca871f04d9260e86f8381060e4a0c535821f0d8e153c3a185af219646c482f88491d721ec429c846b11f623e447889831bc2258c5008a3f00ca09cc4c38c7101d6011a6f0c9e51c363782941c21f0d8e153c3a185af219628d46fb8349131e38ec010958904e6032c94145678b5e3bec2b389869a432a5c53586c70a9e1d0c2d790cb271245b469086572542437c56d90449a431d0c535938922da417c52986c70a9e16bc8658aeb18b21e94690426fa6b2583c69c8d131dd2056c5d48381186a4ebc86f85af16ce2b7c62f8c4b27e626e45138a971b2e314cb0c93b1114e21a41378e030f6613ac27882dc84df1d1410f83810b5e153c7298a8b146228e451d83cd1ada34f446a89950b2a3ef4738871f11f64a0c137561987be540c1938f5527163db464587c70992379c93b801ea7e71d1410f83810b5e1b1c5b38b2715be153c51a8df70692263c4cd8d711cc64ffc7de80211442557422480c501960384b0892ed171a2f6c4788389064e011c1b6822f04dd4d66689960f1dd22fe46008ac316962c2c5fe8bff181630143a186570fde2e6c9f98381060e46c43d89613137229ac54b88490aca42cc17d81dd26b1584e3f791b10f621ebc18383810e861b1c51a83491cc64ffc0328a852aba40d4214844d1392274448288d100b60fc418d83cf263146c68d88e52ac230c541f683751fc5583e45a8d389bc7077c2d793eb05f603246f18e2eabe737dc494898f15a9388e5d383811c45473617f8842a19700ec01b8039239934e65e38d131192344c0ad83910bbe306c61c8c4f18122b9c5978b6f188a31742a785af0d8e1d0c8658c5727e257cc3f38a5314d6417c690c84310820c1417f85391a72196486f8eb91202016c235897513c612e43c08285236e00143918d2124a134e629c87e70e861b1c2d7854f18e20bec4b789dd019a437cac58d390a2e27cc3c08cf1236e325a865d0cb2a2242b4b03c4032b4157ce51a8c4518ba315c7e08bacaa2354441978171247956860b7949d2b33021c34295a12b27134442c551190420a64a8886e7219b13443d050cb8d063674267881f18fa1834801959907661e72822c6c70b5e153c3a18eb908da289c5358a97212242cc2b28905208a23e27cad0032b31344e45f8bc71f2a022c04488bb1dd2056c6328c4f181231148668869263e133c4068ce31a26183ca20860b010a05a437395929a274ecc5b78b2f15ce30e46328c1b1066344c8658bdea19b302461c8c1b2766437c2a78c4f0d8e16bc5b78b2f15ce3194285808b0112056c2ef90cd064e344c307861b288257cca088c5711423dd454b8a9506320c6c6b88a512c0d57ce267880d1eda338c0424f95978e056c45d8f950d1e1a4c0e381cb039a43e432588331dd2306c6328c39189e30245738b2f16de311436390cd17be21a498f90cb293a183c89484d11dea44061978f572376455405d50f9864e44041b84f95978e22ec774815b1836319461c8c4f181231149d995f310d24c7c87c8bdf064e344c7b6860f197e29f4a2c8f091f2a527287cc5af0a9e2dbc5978ae710660fb4865860f197e38a453e81e916322a5c45387e51e56019c98d4b1986ea266c6b89235216e0d5458c8594a1970dd41f685af0a9e432c5138a970d524fac85988a7100624144f4853f09d227cc64390f9000e3f8a865c54f1bee266c6b88b65246a42dc2ca8241219557ce6048c3918364ecc86f8c4f0d8e31940ad90cd064e344c3078cbf2be62a5c6cb8c572c1a3db453e55f38c1e32fc604861b064e1b1c60d85af0a9e2dbc5978ae71bee263c6b88e7b12fa01842ca831b01c211ac46888f9054e4eac53e945906d60dcc1c488830ad64c02689cc392be60e246894f9582de3e52b06c8a511420f7c3f28f089a271d8c68955d3aba60d02b03c59508d6235c4ef88fd09721eb43be4855899e2154ac950cd983630e46278c0917be2b9c5978b6f27660fb41ba8315219957f6043816f0c0e183427c8f67200619241de819f1ab657f426a801d053d57f6268829b010157861bd91fca107176468e4fc590921ebc29e4f6b91822f1a339c88b063a3f120adc67302b62f12777c6db21050dfe5f08baf17263bbc11c837f01da3daaae4c747175919ce0ad8bb30ce6056c72d961caa833ab454b467382b62efc0ad867317654f463d282a28ce7056c9e88672a9771d1c5ce53d186ba396c467864b17862f245dd814b172a0f9c9548ee9153a4a9c821c8eb1ff74c445bc4ef9952e35c4510467382b6233c72d835d0c9619cc60e8bcf1116521c54b899b1df22e72339c15b06ba19cc4678e5b0a9e192c5e490c51786486c44592a92bfa2a5a72dc8b5178d253e7228e5b1c19233e45f8bc68ce7056c5da42a38e863c6451e8e6c82b707e40ad82a30ce6318c5f98c0710f631844618f928547) (ReplayFast.packedGroup 6 0x5742b980c51cb654e411c91fd16e5396e18a8baf1676396a8a3c6ed1fb23a942a78d710b5e45846fb887b1ad6398c2b68b65085a233c028853b228e54e45388baf14560b727ecc54f1ae216bc8b08df710f635ac731892901960e0c0ef8e471df64714095861b01ce10b468990351fb53a966fb854f1ae216bc8b0887b1ad62e4c59b8b770cae378272dc65707da2c620aece631e52153c216856b089e3f6c4e480f3015a362c0ae4d13809255dc22749cf939e396a525c8d113923f6c858853b1d4a29c24e7c063116a099c50e95c918722dbc573899b0dda2eb41c089cf254e2f7ca9c823901e64a324e7ce63206a16bc5978ae7125237dc5c895a326023bec30d842d1fb1233e3768fdb206a3ca43a7d2a7172d10b6235842d0e41099e4678d13273e533c0318a1d0e9e21ec6b8899b1bee153c2d78d6b26b2153c6b885af22c237dc43d8d6b0702263c49486ed139e22fc5c693bf2b7e4ebc06581df1c8e039c48c8266939f153c6b885af22c237dc43d8d6b0702263c494806127662e44ad1930101ce246406581df04cf186c227812b1392099c46883191ce11d3ea67887b1ae2266c6fb854f0b5e35ac9ac85af10f635c46fb86ed139e22fc5c693bf275e1d3c72349cf8b5e35c46fb93b32b464c043a7c9190c361d3c22789cf14954e7e46794cf143a21ec6898d71133637dc2a780630b5e35ac9cf9359a99235c44cd9358aa871d74777539f943a153c6b885af22c237dc43d8d6b1a26398c49480630dda4e7c45f8b8d277e56fc9d78ba91c8e039c48c90352a77186c7ed539f9ae237dc5b78c5d00c24ecc5c89301175a1d7407580e70b2a2464222846d1e963bbc9cf55399cc640d44cd8239246a1ca485b83e91f0154a60b483beaa3f05bc87c48cf919e2f0aa67cc35117e30e2a64c8bf16ce317c9d7859508da11ac953961117b54d665b78c6527661654953846d08d658445ef4d13916a2bd645d8c5c943b018c6008d1315ea26e45358a9726b22ff46898b9b0e8e28749538bcd2bf2302ca57c65725a128765fe8b9b060e212429d8e17176a1bb42ef94cf2bf20f341e78a1d18152bd66898af518024d663f79283abf2302a57acd1315ea30043a38b9a907f0e0c0ef86b1107e109421183cd079e389e1f8956895eb018c0ad8c011a26263cafc8c0b18121d845fe86571cc635c44cd8bb516962b0c37685df17360e0418390351c4e49f49538b7f27222bd442f88610e461c8472a8599046e547a93ecb9b07022f348b8918d862a47f257acbfd0cae2d2c5618b7f03be2bd41e68ebd079e287275ec53b1d7a446a57ad18d084a26d46938af50aca42cc7c04e27860e385c7988a671806349c36d87c125a2229c3868bcd07be117caa44a1d96962b0c480805b14be28743da86210ece49f269cc8431c4e1092689d5b71809018e0ad8d132c1e018c59f8aff156e2efc5db8bb517762ef4ad98bc317921d0c2a785af218a195c75c8d39144e419c8224d3988d611b42d7854f0e862adc59f8d711cc628846de80e1045e331c5d8832706da2e54586954b206a3954a8f40639a26583c69c8ee902b64d640318c47187a2b4c58d8b5b182230bc9cc95cb188216bc86f8ba30e8e0c1c6f08a6b152e09bc42192a10aca42cc96888a70f4630fc17d8bd507be0a9c193938b19163db42648de724ee28b26f0c3070e8e0e0486f85af0a9e37dc4c78d711cc6165481a846b1bc22a6454d8a9d1d7628ac4758849108642448468e03250e3a4c1f7831b28c9423648088f914be23443da831b1ee9378623685af0aca42cc4508f8118e221a45b28e932099364e3a185af0cae1b1c2a78eb908d611b451a8df71ae2398cabc8e3b2b12562c510954b206a23f46388c8581e2235a4c1c61d03b7076c356426f952e29ac51389830d61018e6898063182e304cb078c1d0fde1d0c60793591a723ba40ad826f137229ac54b95ed173a0e0418388e5236221245e787a3064e3db449683df2156229a496cf552716322c449c4c91bce49dc541426f982e304c60e87ef0e862c3c5a78ac7146a0d244c78e632af22e741c0821f060e38ec81a90f504e61124a9d88fb11f223c44688047063639c2031d3591a26583c774815b04de224c6188ba50e920c1c10f838118a2195c86f85af16be2c7c56b854f190a26e45138a972122364c3fb87f51bc24a0c37a8a31147228ec6b68d3d125a23544ca8273295e011c065806311064232a57cba507022d7c58f8ad711de23c448288fb03b20f34a6452838f6220d475b8e2f83b21ac26f0cc5110ca1b1472494869b272a5c5358749060e195c2b288a71092385c1f787b105f532163a48307043e0e042a78a351bee0d244c78d711c7600841398595018a032c02388ef11e247d4976842927fd260e45384191091224e13793590a9e344cb078ee902b61d0c4498c83159e2c5c5ab8c3b0fde2e8418391b10f5e1ec44c18a6b152e21242b293b1244214f41f78c849307087c1c086c7146a0d244c7897d1cf643d4139831b0892234447c92292a71224e13787430d8e4d642a7960f1a723ba40ad85af2196364c44986570fde437c4c18a27295e41126c9cd6b1a6e364a4c1c743146a0d246c98983167634861c0916a9307398c6de822f1ae22884070899b0e8616bc363854f0cae1fbc75c846b08da432cb0889832be62e5c5bb83270712)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c3e087990f361324149811c85f330c46278c51117e312c17c865721be21ec2d78b5f163e2b5c2a794af07da0c541ba8a9715322a6c54e8df7131e266c6b88ebb145623ac91a90b706aa1654848924901e623f41e3823b05fe235c35284291df90f1e5af8ad711fa165458f8eb705f611a478386a911ae1a9420d925685f3195c86f887b0b5e2d7c58f8ad70a9e1bb45eb8327121e312444392a1152e2a6454d8a9d1bee35c475d8a2b11d628848488647078e3b4417c83ef085a3bf44a2cb651fbe1c6e48c83191fb510b621686a58c1e107421183c10d4a347c44d442d87022e921e3c0eb08590be62d7854f0b2a21ec5af8b1f12120f1c4eb82f91df9191e78381df085b4a9c5c443c78b5e153c2ca887b16be2c7c484892113ae0f1c2b982f9923211c202ac06302b601544738c3902b6018c02a88e7143a10b417c459b80f6005c00691b52412191a216caf5165e2dbc5738bc7113a16bca1c87e50a9e0e442ef87e70fe61fc462b86db128a2f7c18a8375085a266c6b8923500a62604756897d0e3643dc079859a885b2f1c62b86db128a2f7c4cb83752a222cbc5b78ae7287226e45138a6b190610b45d6830714de192c45983df0806108c856869f1d9a3d7a537c5af27d6437c3548a6f192b0f3417d4c8393722f1c1ba8315165e2dbc5739439085a2eb418382391be231c48268e930436580c4c8499781da265c9068566928b0c9c1ff90391eda3c2453e42f982b6018c02a88e70fca576c632875d28221b6c3dc82f891cf22fc45a894518be239c65a4945916a22fc9c488e78f821b6c45a876113b61c3422a845f20fe0476985953080ab047454b8a6b00aa32ac61c856502b6320c9108b1716ae228c1f7890513d222fc61a8ba10e8e385c183884909d648aa3b8c3cf11f50dfe8dd829e80ab015445a8bc700c6015445a9439023a28741bf842d0dda2b9c5d68b6f165e2bd41ba831514d626e42a78e17060e37c442488e70ee234c453747718a760c1c11c8315079a0f3c48082fb14be0fa43da89450ee23f32537c5390a760dd41838df1062a52d420e83e9120a396c17d48e78c3a1a949438d1305f50dfe0318055116a047453589b906fe10b6ae48af486ff056c45a8bad17be273c3b08b9115ea0ffc19383071c2e2a943d183c11b762cf40b8802f15420dc438788e71e6d015608e8a9700c6056c02a8bc90cae365c45394af178e2f041ef8bb10db61f04193903927163db46f38a6e80ab287408e8a9700c6056c1bf8267152e273c632842d175a1d1c02a442d8cae2284453931f18ba2f7c5c883df0db61ee46b491ff0ace42b4070951e80ab2a5c5358a2700aa3194535916d0b5e2a5c51389b90cae1594859909104de437c5738bad165e2e4429c8ed105f60f34552437f823a2a5c50e806302b6325421694af175e1d1c54b94af175e0c1c5998aeb06ea0c541a5887b0b5e29ac51389b90a9e385c4248fd917260dfc0ef86971a264a1c6f14fd994d60c1c42485371c2e1e8c4dc83751be21d8408c85dd1d7a111422f930b1136322c7ec82a70d3e344c21283cf05f53f665358307109214ec70b916d04720dd443d85af21be3a9477e89f313f233c46438d670a363ca494690a5119d3af6962870d0e2a129c16182bb27da1b74506803c9d4b1e8c51389b90c1e1a943a7c89b07823872216c5af144e26e42168747175e1d3c5598afb16ee195c41f442d952e29ac51389b900aa10b432b8baf17c22e4c9888e17060e2a9419383df0f460f041dc83b7113600bc5508c8b11ce0dc2216ca6b22da16bc51389b921be10b41c181df0ace3e0c358911b006e238c075860f0a723b444218e31084910b654b8a6b16ee2e4c5bd8e171b2e229c13783270f462e2c1ef85371eaa4e2c645845f246d01568b6887b0b5e153c37681190e9e10b41c08e17060e195c6cb8565114242cc848884921be21944348539219601e44828a5f0f6a015472dce93131a233a689c3e905fe108a64ac8bf18be4ebc6cb88a72c32314a525c32706d1273e9538bde84cf31949d992d082bb391c8e280e72a75047650e806304ce273c0ae8bc9023a1d1c5ca411d97762adc57f8b3f1cc6266c3768b95023a2de49538bb129da0dec11c886d23f904767319035060e16bc6b8854f0cae1654235846d14420d246fb81df070e039c72a8ebd1e963f6c391827110be04742b9415d84ce05743a38ba104ce05743a38a1d10f6273c6b8899b125237dc2a780630dda16bc6b58baf1676195c2ca846d08d658443a78ea501960e0c0ef8e47238a04ac30d8d12885b4a9c5f0415d943a273c731899b00c6146c0ae8c3b174240d452586ed254e10b2525cba107022f4c973918c885b0e045ab8b17159e21ec4c78df7170a52fc72384ed1fb6113c18d89d11d2641ac02d415d943a099c4e7806302b60e442ef86ed1fb23a942a78d710b5e45846fb887b1ad6562c731851b069205743a78a4b1cb60e0418390350c3610b44678c950ae5146e235851a919f23bc47c8047043609ca216ce63131e1bb4216844f119e274418d8e9300b5396e9538b429497398c3a79035060e0e042a78d710b5e45846fb887b1ad60d24376856d16ca10b44678a4b11a2236c02881d911de248c02380f704e206b47a5415d8a9e35c42d791611bee21ec6b5958b1cc6266c376831506ea48d479491470c36) (ReplayFast.packedGroup 6 0x16d4af941118222232208ecc57178e31749b18bac8223047402a84bf1cb2171c08e84bf274a01541ac82c11c46192c34081110b4e119c5418ead1d7b32d45378a971532398c75d919d1d7a312256ac5b515a9388e2d28e5b12ce0444306860701124842160c359097e04744138055064e39241608e6907f63d7c2d08e231f993f669e78c049f9b31446238c5f175e31649c48f99a6c62f22711c0551cd2192c0258e491c4621fc79b4f5f996e08241b84f37894610ec8364e2387f60c9c9d2888514961d0411782e9076e0f047668cb51c4638445df8c4b1dcf4d8c5d24e23996a31245e087010e4657547114ecd987a384461f43118f46225c93442c19c920c9c2d1843f19b20824106847928b251241db82c1062139a633e868128e5358ea228b7086b312fc08e805506b2302c6b1939486b3047425f93a500aa358c54183591cd23ab66288c5f17c22ebc62c938927a139a63258d63196a2a0c6fa8e99150632d46fa8a6f15323aec7348ead1d7a23948ca4ebd98962e943d28f189d5b2a0c65a8df510ee4e945378a951cd2221c9298a9d11d60fb4aaa8a991d762a5c4c78a3527de1e94af48f190dea3ddc18a906b15f606f2734cc4911ca2e9a1acce69196a0d646fa8e9986ea0dec5ca4e699792314462f8baf18b24e249b14359996a0d646facbb117b22f6c9b18b9686b30fb42d185a508ce03846fa8a5d2b360d626faccb5133a266c6518a97233a3b5c6244d7b913614249854ac1abd62f0a52ec3751be912fe25f85c700a918063588daf1e4d12fe25f86df0dba21cc08e805519b205c452e867d0d02004c06f86010dba1b7c66c817114ba19f4340801310e6040405d8f3d0ec204d4560927712a6148483d40df82e2358c08683fb01760ee40ce80de9583322c44c828b141929de6bd8efa94df29bca778a6f1e4e54ba52ec5a30b4a56bc294860c897f01542e384be91cf0cbc1968a752572482400f8a1f14ee29743a3901c8c030e2c68e44bf80aa04747248875065a0cbc734864b0cfa12fc3198d610c62153466c876108aa3af225fc875065e0cb466c8e4906261bb456087a31ac205a43058953087a40a42d3874101c218046288c5f17c22ebc8f288e7097d180665a86011d32312c5e18ba9203a314a74cd2d107da2a5c54c899b1d760d5470b8375172918065ec8bdb0c022e5a560cac1113613149854e6999b2168c72d8437205221fc81f4e5b8b46169421e89670c192606161822c8a2f0b1c1ee411d823a015428b8c45189e2f1c62e94fb175a576c8d887a313021b9c3748e5a93030c9c02a89811cb60a6ca0b8b4d0f3608b4267882f05863d0a72dc5c714fa536ca0c83fb2ac5358e19390d1020e0e24811867d28b248c228bc51710e62a8c0b88e5b1ac60ef4ab08ee695471ba43738873165233640208a1f14ee29745168085007e020c0408aa311020db4a524e5b91324c2c26492768a2f21d42e385169bdb01f41b64de7807e01041b64517865a0cbc66c84d10a2e2bb444a91c28a2f0a5c9998ea0823b232408e86db0f824c2c28b889a9bc710b4a404d6f9cd2228a6b4d17d1bc934c65d7902f172526b64d68f26995705a47c743219bee25f42b68321063e3e624cbcc652822265a641cbdf18ae1f9c1518bac95eb082443a4ac78fce315a541cc3d1882311c5d1874727d129be65a88a6943b153c6b74997989e31146328bad11ca2f7a133c26717bd26062688e992876530c87e91888f9b1f34499492d80d2019c3ef48938db63922323c6df0dba29f2300c3071e6112fea0682f9947a385a08ec6db0f861324a6182e51d3243f425f860d02e234aa031c71301ba1c3a02ac05528aa015460d8055183a018c5fc8bb710f6304c5878b4f158e056c1c888bf11ce04741f6831506ea0be460a86cf110e2db454b8a95153a263c4cd907714a2494c475906b216e4924120823f11ae25c447e828520c90be636d87c105f2226428bcc8b05265204a37842d8c020eea17cc7c11f8e0a5c449930a823b015403188bf182e056c60988e7183a2edc6078bcf13020be408e8c15085a0bfc1f78b6d153a23ac9538b810706450a216cbf9179e10b432d865d161e2d3c48489210a2e37dc4948b6501f63bec1e345178cba22fc60b8b0f158e26e45358b9d07021d1c183884310921ea434f82fb079e531a216cf27153628ac35681df078f4a9c5c0411d864e1b6c3e08f6d023a24b4a378c8a85f32f3c4c088bf182e30746078c1317f22c3c5a78ac702b6177c307861b0c3a047460a888705f20f1c32e865b0d2e1a64768842d18e20fbc5b68a99153a3aec47588471c621082216c60f0c9632fc34c86971bee1b3c43d8b0f169e2b1c2ef89dd209a0a9c1e687a92756211c5418a6914e607a452888eb216a3dfc212897d0a2e0cd42b943c7958e2d3c5878bf9181e187430d8bcf1e4e0f1c3238a99153a3b442168ebb11d60fbc35283811739260695393908c8f0fc47938a9d11d64a9cb15442d9e4e2a5452882f91cc6221c367861d0c3631c44848ed113ba41344ae87a91e623dfc3bf8747097210bc13d82430e550f1e7938a9b1456303c29c92a717024e446f642f98c3a186c5358a971e4e2db432e865b0d2e0fbc6388ed1209a1ea4423411d864e1b6c3e08f6d1f8e40e4ab38d2a80ab018c50e8055177e457c0ad8c5105f2313c3f288bf196a)) (q (ReplayFast.packedGroup 6 0xfec1fe83df0ec2224c6278c6518ba315c8568bad0a861d1c25284671ac51f7e02a811307f60ff495388c10fb742b433891430c8d1c2e6278c4518ba2f1c8d88bac8d7f0c547e142578d8e34dc75a41138226095c02a88c129f5044e12b80550226230435f8fcd196a1afc08ec11d18891afe19382991eda0efc0b88aa30105044e19386bf11823acc85686712abe044c1b8825303fa081410492fe8d7f0c9c1c488c106d20dac75982531e7203fc7b0820902d2145ca238647988a319465a811c84af01542ec876111821f6c02582570116491435e86b9197e191a12bc7db00aa23043b087df21fa095c35f90ad0ce2557c38550fd91823acc87e955f0ce2004a3efc05511821f7a906c6dd0dbe020a8f1c54f1a8d32ae4b5808291cf1b7436f8084901724b428b46bf918219d40b7955f022a073c35f94628fbf202c85686710fbd202e33a90b48fb7015446087611016239c04587db0c8e006c19781711cd246ec1df83dd00d24ac426a91e28c8f191c655832d052a0edc1df920d02d2145c38747db81161b6c14c87db05e24844655896b865e25aa908d2111e4932ae814845501051f6e14c86db0fb60cbc6555211865a48347b94cab85321b6c78487a1205210e404148e7a54e095c3b088c1101642b4338955f0e161f7e2678cab0c524634958470b8c8e4844473919508aa117c38587df01094656388902915424652473c70d0e1e115455088e7076d484690887110e1a24b456e521188aa117c4738085241a1c3c3efd5150fbd4836550952915b947fe11c87ef1add202e33a816f216a557c86886472562202c87b42f584ea0bd28f1c3ad0c15465619683b6a31b1b6c1498f8f0f3d45f687b870d09f601b28b0cc592a1a2f22695c315253132ae7148cbf0db634ac6558608a28f4ac498d4f61864e0efc14a820521f23d845255143864e3db45518a7d02e2557c30684cf2851448e65a88a2a1fb3a941938e490dba1bfc9ae50f78e220b143864a37996a28da868c16f28c5432e197890ea16b42940b7955f293a0202852c0870112564a759c16f064e0ff48dd92b128c5015602a80d10cfe0d742e394710b4a11e423a88b51176464c852800d08025444790955f1ffe3acc1968ea523124fc49d290b5190731146278c8318b942d6207929d009621fc83d50a58112326420195a12b6141fe7318e6ca05f412c51f4f5f95b62c8c5b18c9a9e072b4c58d8b5b19353bce28387de9d67010c01f85aa932f0de4738440f820e0e246f6902282231d8c44240df90e60dc2068c0d1022222fca1c8f7c81a3037c08880550b8e1d8c44288bf0716103c4cb88bf0ec6171c27a867d0d0203447528cd90dba3ab622a90289d4b1b7c95140d1865e05c40808013017603443e78e691ece2b7493b89531de539a6a9e83bc99eb313c5e38bad254a2f7a27ac5a50b46040423a86ff25463362207c0550b8e04443b1888501be0e2c45f943906e620cc2078aa31cd23a9466c832f02e2040443a85a701761b1423380bd09ea31445d78bc917c2311c10f8cf489eb1d9c27a4ea58dce1344a3a880f248139a68c485a5280a561a27ad4391812313c5738bc7175a2dbc5ef93b5188a0c5411c844b23fa26645198d9f1ca641ac74987b281bf01542e381110ec6221445f83271c924c5c73480df1e6e396423c84750086516410683b71ebe3d9c2d086052312135427a907a81bf0c9c2e386dd0dbe336406f94da9cd30c9c02a85c715463db4a6d940101bf037c7344e5b917e3192574c3c129992a8e196912289fb2e4477d8bc6897f168c2d28e5b08f212fa207c5c72a86243c22a947a85cb077c5c8426f894a128c27e854c82230444a36826f02220b949db8ee92bc90b96088835d0c9609bc2078a971cc601543b0942711920b9465a93c9029653549328b99281a2f2a172c67d0db61f044ed887505ca080411485fd1d59260e5f48bfd170a2eec1e18ddc881f530475994ab114d0dbe52e8bb484df2324088835d0c96015413785c71cd20b2c207946d06de260c1b98d1d2759260e8f189831802300c5bf8bb517c6077c1e1961e930732d4a03902f102e2a6454d8a9d1d7628ac475898302960f9c43d962d16f1260e55f8b0717322df43a383071c2e4c440ef85b513062124943849587e20bea207c5c7020e0e2467f8f03081d0dbe5fe8bbb10f60dba207c1070712544c9e5426f822251b457480550b8e04441ae867d20fe3ba41b7887f04dd0dbe0a58be884df044402a85c706ba19f483f86811cd20dbc8f195dd04de2ed4af38be284df01542e3811106ba1a04734836f0cfa41fc8f18ae906e657740258ee90c9640bc3f78743092a052c3d18b7d03be16d4207801b20da119c8ce8a451cc628ac1378ea50d59103e83f8aa3081e21d2574c0550b8e04441ae867d20fe1a04734836f2bba3ba43259513110a2a8c43a832919b2134417287a315d22fdc6288baf157a2f22574d1e315d212548178c30892b1fbc24a814b23622e621b7c5c7020e0e242d3836f2a2611d41248040a0ff1b6c3e088752072103e172832909a233621b7c36d06de21cc194832b081e0bac17990cd01052ba66008be311162ba2817d4c517122efc2558bec95d31d043f786c711422a5c51a8e63053a1c842338ae90b4e52841b2948c9d5b0b0c7e34e23853e0eea25fc96706b3183490886068583) (ReplayFast.packedGroup 6 0x202c3ed83ab12d6010c21b90289017207414c87a112d6134402142e78cea502c00992c485c70b9c17187388fb70ba41768738849b0664323808b2a3a21d47248f8a83330934462864703321b8412688c10dca1b8c3ed846514f91f6e12688c10c8e066437086d90dca1b8c042955f07be1f6a0ccc24d118a06623eccbbd18222f547678b868f7f57b460b4199a60e0662145d211180906663238199049a0a2c46087bf0ea61f6406e8c751ac51efe323819901163c44724825087bb317c5d78f19188d0a2e267881b155a4ac430241998332231412641f985261efc3cd41998c8e1d6c145832d03f2191c0cc83dd2a32021c0b7882d077a081439c43dd865a07f40ff873925ce0eda0ccc647049a0a2c0fc92450bb22214460819927b60f041b9832d00322604a8c8087105a450c8b383df07b9066612685d91182202c387870d044e2b7424492b103321b0a145c24d1182191c0fc828b0ea60eae43a832725310a2e0fc824d1182191c922846500864ae421b843d256221643068e0121ee093446087d90c8e1ce417392b105160eac11582c88757021c1d54e018516021c17190290fb208ac16483ab875621d2216d07d188d0f7662e8bdf175a2f1c6228f5b062a38020fcd3070c8e10b43a9824d118207e48a383dd1d4632fcab7801300ba00c2751d237162a1344588442d849a230432381f9228e0f7487e955f216a4b143e284d1002e207458843dda14a548c040424d8c8e093445f83dd0dca1b846a18171197e1194306900301161304216446582e23a8c65f43dd8c8e09343ab84651baa0f7404492a487bb191c126875708ca0cb445f83dd2bfa43f27b2c8551811356e7b386069a8b01a47b24855987216bc60d44658c8e09343ab846510223d8439b860d090255aa232c24d117e0f74323875721fa07241fe816f10aa4f7c1ef95fd27ee18343038313065e183c040843d0e6e35143f28c091ab63194a1c88a31836119454b854f27ea25f26adc757109a1c3242ac8bf0c8e1d5c42a86471ab643f2506d003085b192414f81a114190936216824d0c8e1b94371808502e2183429485210db231dc65f5307865a4a8e6658646849b0f749838647085a022c0448411049a4a8a999c52d0a5238aa98fc28f07794c1e1ee842d2a4621d4a3b80849d47567c751442d885a232297fd025175d48ae3ad86469ab705bc6ad50fd9ed601f466f87389ab7191c303860d1ece13e42688649258a067c1978e691ab510b6323875b0c8e10b436c86e10dca1b8c91586311b9a43f2216c3dd0c8e546c21652e785e620b2750c8871d4137d69fd8df4a4431fa444387a50d923a863be95211dad10b6a9188751c920ec4303860d0c6610b4a82843d24420bcc177873e885b0ebc75092e1010248fa1eec42d117e557c32387571a860f74044808b254b204404c4d438dc61b9453e43dd917e191c3ab8d43065a375400a816f23760ee41ee81a10c0d350e45f955f0c8e1d5c6a192c525724a9421e88590c1a204c0b487390c920b8c28384ff10b54b1602080430e754ae6302860702de3dac21e80429a87557c85a88090f7a2c540b48d42a54b22fc80186470eae1cec39b88131ffe0a7c0b78f6707754a8e3ad8f109f8711ec9714c75890231d258dc477248925366228c5d17be2eb4a838bc6885b191c7e1842d10e61b8c372808502e2557c65f91bb191510b67e1808b011210b4323875b08f6026429392a3129a557c58d801d18ef37349714b1ba31231da4a6d2a30c8e3f0c045875b129a3c42232cbff182230bc9cc8ad316362ef47ef8464a5473f0c323875b1ec2181294ccc6517be0fb43ed5269860e2a3a932cbbd062a2f52920d363188d42d6aaf90b50062005c00a804324813f0e7e188c8a48b1cec39b82f1105949069a38b5ca46f20748564fc3885a191c7e186e30dca1b849158631156a1534751804325c548ae32386e10dca1b8c65f86052886010c29092e29f87191c7e18de31c9221d4a6e875b08ee4b4a910c82d245d48463f48c02a17342e461d519587da35ba7e1c647199e1d6c7e151438e72092c102952b25ed43f62a68ea3008600f425050cb997e1814a218043007a14842504de38c624c2c645863315da0a4c6f14d798cae35e27e1c8750c0a181c7e194dc999f21d4aa28ccf1f9b1f2444d4d799af252ba750caed1d413f0e21e816f1ed71cec7ff8736885b10b44644f618a5a14a439b494d8c624c2c724894c9d674654983870c885b191c3a986d9085a1d4c36c8eb3191643dc75ac4551ac7537443a442d8f82276c6b18899154210b43cf4eb39ac6181c0b48d610e1a3a94a214d638f823f1ca25870c8c8f044c45e80548b8718340b883b111ce21d21aec529093907e603586252635044e02a88c500aa044c337835d1182170c2d2924f03f230245e3847908ea191c0708aa3228629f472e8bdf2ac60cbc0b881011ab60dd418a83df1cd20d541e089991b3e34ac5c841f98cde493c2e18ea509ea11d4a6d84bf2196010a089c055022607e47b5411380aa23140894cf58d9e1dfa51bd3df189e319462e8bad17be315c51b8e6528191f6e6328c4518ba2eb48c58c5682271f6c08983df00aa23043efcc4f18ca31745ef8bc719ea2eb4aed8e99062a26743a3823919461c8c4328d6e8fb7044c02a83fd07f623043ed80550fbe23042ec804b0226))) (q (q (ReplayFast.packedGroup 6 0x3154621921197564d8c5e251bf98ba385c5d647078e0e03728d2c04116e9451e341868500fd3d5e2009147010520560208c608cf30cb442b45c58db2116c7528875065e4b1204fca350dea087c5e24041813e010433f8ee08083174c04f875b116a22f457e85c51eae1b8440c8ca90e6e1ce423b847b06b6081c02080b3016e16142c1848f0cf24ddc1ef807d037e04ec40a4dd598722f7c60d8bad17ea37545c84f57813e22d445d85c50ba64da462e8bad18ae31145fa8bc70c572be46948fc08b8b174c04f875b117a22eca8d8f57234a0c342e2882325f64c8412845c588ca1714229803d008609ba2e2c5810c5617142a68477093946967ab809f2a36174c3ad86830d0a22bc45592f709020cbc0b8893b26f616026cdcd9b09aa0d6403491a49eaf027c65488190dc22a8ca88832f1eae2c5425f9592a34f077420f5147865e24ea751c43d1ba138fe04388b3038a0d64306801d0dc610f49174dd5a9464c426cec8232bf51e4637188748f1b3bd4936435da356469c9999070813f22d445d835d013e19fc95794db1c7e4f4c8928f2127e21f94385409f86ba22ec45a88bd0ba6027c7518dd50f220dcc43f93170f1a35dc6ce83df18ba450ea0d8bad188a2fd45e383072203087c1e18317263135de8df826e8f1b0d743c8931710fe0e2445e88bb013e3a8c892822b0ba64d4c3c684a300363e123c8c8b5117a22ec1ae809f1d4644946ea85d3110a1e443418685115e22ac77a94d91aee450c06e87a32201450e2c29353065602bc1b54d779aee114c24d808301a6050a6bbc5810b0a18ac33c80d30dce171204fc5d31a3a1d842309317013e35da880cc4f175a31145fa8abd178d432e01783709d4722ec45a93f1189e317462b87e70e15388e193893a8f2306ec9908e49253a0824931478d9c0222d41ae8dd507b222ec2c29353222640e430687910f1a1e5c45982c9080a0c3a6eac34b07fe54445518d9d1c45320e1c08b76897f1a0c342801686bb22ec45a8dd51d460d7433f85bd097e13d4641435d916a375475188bb117a174c1ae8c829d4754445518ea31eae42b21aec76108c24b1c6bb868311ce05c4306852106b928f651e9274a16b29a493a4f578d06207c26795650c1a1b9cab54f378026005c01e4ef583c6065c9784ea381125662711d5990b35387e36d92c69c03521497995748663006c00e83311ed9375645d88b528c1373606985849aef174c89e8461258e18ac70a854d0939320e9f893a51905356e74786b0902b2fd461c8bdf17222f1c6c78c1a81b3161ca4f80d9088220526a1d4e117d933ee82383ba9957116c8144c77903656aa63acf61087a3daa56ecbe517c64ef45e58d4716f913fe40e87a084cf010c0208083258a1cf4370882c849b191c0cc824d0d0a100c9bb88bd116a546c0b784030d0a021c3038d5b2006388a126c1991176191c3ad819904ce1a0c1268647141a13fc00d832f02e2004c7349511116a31d2506c6e5065a00549fc8825228513fe0cc82670d06191c24088ab25ed1206412808308ee3742133c24d0332191c18684810eb6099a240c64703320c3400c8171197e004c30684cf098222d4506430d88024ada133c64704ce1b940cc801510460262133c24d0332191c13386e30dc21b64021803d010a432c6e684a109fe1532133d2c504ce43f495b801684cf208c2408736849b22f40ccc6470332093437186e50dc2099c0b781cd0755099e56e8c7704ce22fc3238757049a1b8437286e310e60664186867d1a86004c1fd935e861b1a4c3478ef50a4a14cc0b8944106fe400c186923900ba216a63bcadd04ce22fc323824d0dc21b9437188731a8605c4398808b1cd231d66a28f6728fd2c6e36c847d0b8e3cdc2d388850262012a56ec8c504cf191c3ad82669013266c52e473188220dfa133c64703321cc4404852f04cd2ab63d28fa89013191c12686d90dc21b9437181991012022c292808518ee5102404c80900fa4b9c39e480990124bdc39e808310b30ba44b54809a87e0bb465547318c8e066412686b90d6a19c436c86e10dca1b8c43985d911822024398804325ee05c493b8e691a8a1352404c4a5093a00f41ed92768757021c040832f06fd099e23e8692849b0664323824d0eae22fc1738267003a0cb46ea80150cea05bc0e68f57293a3d9c6a28e1e84cf191c0cc824d0eae0b9c45f82671012414c0fc8cfb02d20eac42c84772589202e1f68bde875743f440592f684cf191c1268757117e06641d580870cea05bc42c92c504ce10f489490031ece0a7c8fc42678c8e066412683ab0d024d8445f87570cea1cdc39d87e5045e31941338a9713362f7c9498bc687571d5c17390fd07564b1400987db12d50eae3ab82e7003623141d542e78a5e14cc39b424d8c8e546c32382e72a4609340cc8aad02de07340408b1b0eb62b7258dcde31aed2b76173824d155a191ca918b1b01012ab632381992a4648ac46083aa85cf191ca8d86470eb60b9a1d5c69326963daa173c2e7049a066432383ab155a1a4c7b590fd2ac64d2a556c3ab05ce191c0cc816f039a216496284d122523d9c1dc83270c8e11dc969864690b3072c0e6910087570b9c12681990c8e49141d580870d1e1f6c87e896b26950eae323824d033250d40b781cd08ee53741bfc37f077d0b9e323824d033219d47b590fd05ce) (ReplayFast.packedGroup 6 0x48d40798f8118e207ec10b904d11f613a435445ffa41a21641b842f590d20c6c18c82f511a21e9c7f9417382e621cc9048455088612a430184c526164c341dd87a304ea1e0217ac8430efe0bdc17a4491801e19fc412849118aa316c5e28bf3180e223c18b83c30bfe310c959822f049e2f745d583e124d117fe60c854f22de2eaa248c825001e19fc634864b080212447748c5518b62f1460c8c43180e2eac6e78fc1043e0e041838a31147635b446a899504da08bc2a78595130e119c070873f10e64d641b8817117ba39a41e08e8a89231a143418755141a12041978fb888a330cc6178bbb1f822e821d6c7831f0a3dda0b9cc8b0bfe33320b6c4510c1902be202824906520dc2020cb3f22d62cea007d1a5267a010463080af02e6006400780410c5a181c0b68f9723ba02c47b190a9104216ecade8490815f01046308041001e02bc0b986830d0a004c41083ad08c254442228bc517e6310c43c8bab1cde34a457c44ed988230bc5c38ba325962a9224ccbe91bfa2df2248cc37178a2fcc60c8b8f17ba0f846c743ad8dc232a405990a90916126439b438d988a43d45d641738082318402080af08c20e341d68453088a003c316860702e605bc0b1808115da449444d83c12b863e6ca68950082e70e3431686050c0e02bc1d6845d08a61184222800f008205cc03395810326380444d87a30f1216ec40a8c5b178a310c62695d110f213b20b9c06d115e05ca1d6c453001e4b4c9bb86e1103231fc95a90fd091a2d721c6c04118c2010433f800f015e114c1c686850d060eb424888151156114c23084450f1920568928a788f1b316c5e28bf31886313453c8bdd10f2526c1f087a309db4e34519919e8923003c229838d0d0a1a0c33f85d52b022bb406e88ab1aee526c01e438d8d0a1a0c370881916ba451c58a848d1ba50a566278fd10e4102be9528295102a1a14341867f001e01043168e07243e17541d6949f09a202bc27686db289e06747e340af99521b8440c80b310ae01fc5ae84911ba5003e99e804118c201040578bf318aa223c5e28c37071a53ac007862d0c0e1814948814529662e3c1e195d1221117f63aa86d921ed0e36020945707191146294843d06b10e3600782958082181ca9b8c6081b310049ce40af801e0104057846128ae0362057c00f008202bc63040d98c0e32fc0b48ad8815f01046218bc510f2315462d87a50d922dac571862d0c0e54dc3028cbf26ba05a422284532886254ca598c81261619e428592af0a524c841db8c19272e2f749fe83df18d6313418a86f30fce28c46e18c8708d63f8a007c041001e3bc4a2b804108c21a0c2c3949f015e006c26a8f5718c102be2308587293e12a402090db0baa31545f9888f18b63b8c341935d01b224b482384d51136007421e88ab0f4639f462687e71efe294485a8baa801f010477184011de21184007878d12760cbc228838d26a5003e0208bc51dc6100461b8c5b18aa3bc423090db0b0e33ec2d685d5017a444c13a82e9171e182c2548295065e02bc7dc8e69189a0f043f380410cfe3064325838303be0dc45ee800f124e24a452889b9144e38743c14295a1b6175423085872226182c2548041171e3b8c2008cfb05d20a5413a80bd0b5a2f1433f8c19186e316c62a8ad926ba29e48239307087a36ec5588bdd189a0de436787e7119a226c3d181df0f024dd400744518bfa4bcc2308401241a114487b849116711e361ff8e22871b11842ea858501a617f4342867f008210049068451258e2ce4249838d0f193ee636c8874925b11842c390db0baa444c3058ad926ba0364033892d09aa1c4c00e8228919b01044664f578faa1cba3c1d2e70f0533ee4b58cfa89db1484276935e9de30104a2b8ef120b6117422984450082310c5e2887918aa316c3d286c90cfe306461b8b2b15c6177c7ab8bf3062e223c90b8c6b189a1bcc8d187e71b8628c4519855b0ab211b45278a691efe33d482f8fb90971485e0208ef108a6117482d8f57186e31840208ee3104a31545f9888f29d64dec0a28bc5292e4a442458499171e1cf41e19109049e0f845ee4f578d0a1a0c93b8a7925f64c2c6304ef18082515c0208c43178a21e462a8c5b0f4a1b2461b8ef118c2010462a8bf3111e0c5c3259497243e16b42ea80bd293e2e3c25483c30706077c1a189911326367c52a8a2b136e1df4358883b08493bc60208c3718c20104771840118862f1443c867f1832381c90f95370b5a175405e860b199a2e3cb10838303be226c1e0904712d60cbc05782e906e22f7418a8ef1001d11462ff92f308a23d5a7c2c515242d33ee2c085870baa444c67d4dd3a6b2374a276c43d1f09139e27684e70d514e5662b86c918894e2e23b8442a6bf1d949024e7da23239f29aec06908ba2b629acc6e30dca020a56cc58115b2161a9a3d607270d4c4e36d90f6915f18b43e49526897f1b4498943ad915622bc31686852a22510455184bf10ae21d49c58ed30f8e1e7430583ad11354cf645c8814a2132f14a1591091ed1089e36f82270e1d4cce6b0806d11360b0c3874c81875a320444d53078d0605a40ce860b1cd212fc26a52fb865a005414a93f9076d4bc6ae7884086bb19fc04584851b3a4cf41ae52e790ca1e02969c0410c5a233295cc6d91ec2254c386892d22f94a963168814a4c71b8c3728080a46f)) (q (ReplayFast.packedGroup 6 0x30641768bf309fa1e046358c4308ce2eac6268bdd2b2208e44ce8ca30df91e064108f2105de11f45a444fd85da2fcc5ee83e1063a05cc45b8c5b005a3064043808b18aa13f462686cf0fce123c6cd8d250b4a119c2e48b8f06fa2eac3a38a02891f006c24744fd810e022c95b882508fa0bbc69284fd1b350bb60b988b718b600b460c800f180e30dc5b58b2b010e022ca88830d0802119462a8c4d11662f143678fff05da21ec3c08327167a0dc41e080e1020e39245c792ef1df6310c63589270f4a28cc6cf8f171eee55ec37a4781801e301c0b98bc5005a544460c808b08ca22dc61b808717ba4ff418a878113f224ac4c8906b0fc23a942478a788fc30c345ee800f180e21ec62d8c4d2a2231543f3808b08ca2dac5958ae3010e310c63587a526c62b5424792df171e0d6404184670b92051497d8e8d1b8616941e08a4701c23a2c48181bc8f0305cc1868bdd189a544462a88b718b6328c342d40d17551a0e0458d9b015e020a32ccc8b2755123e23a92de87f31964909402d98c222dc2c5802d001e056c247802d001e162c6348087011605cc61b8c4d18b61a0c7ff82ed04f62f14626951118aa1f9c5b58b2b07220b2c44e86850cb2195403c890513622eac18383810f0226dc51f8a69281a21241fc90aa8f032f145d58381060e21ec5b58b2b15c60e442a7889d1a5e367cac5878117ba0fe494e8b3d071e0f049858119083a13744dc8349119d1e0618387e7062a50347498e6305f63502342c401178a544462a86cf0fce2dac5958ae30722153c165889d1d721e0486f846d1b3e2eac18383810d0a01e463889b1102a2f741fc8327167a0dc41e080e10fc2107240ac87b062a50347498a4505f6413480a468587020c1c0ec868517ba0c9c59e83710782038421287e193fe261a342d235195a5032341c401116519fe2909370805b003c2c5882502e64adc177830d2566545c247854f080a0bac1ef88b718d20b2c61b802d0cb219545718b2b16d62fcc62d8bdd188631c418e867f014242ec3418c55111e25ec4f989b51f7a1a1434fc37b175519fe32a865905962cac5b58c710116209417792b3188610145ee8ae307be021c9ac90fd0e822eac183837b0fc226dc5348423030a1a7c8a5867e8fc3367c3f04685830619feaaa8ed111f60f1420e44fd80361b8c33f873e805b30dc247858b02e64adc20282ef116e2094186800f18d24acca8b8bf318b62f7462184fd08ce2d2439e8c5528a61d0444787a5005913f695b840517ba0c345f988b718b6153c2ca8a0911d613f45d546838dc21e6c970889529cd19fe21e91aa875b0c1caab41738d061a140b990ad116a0eb2324c7530db23daa1d6cee302e719fc0078173075a22d440a8f650c91205600786470dc2208412791de8f1b00dc54846498c9205cc1d688b51176544433f864b18ba306c5fa8bdf175a0f843c6846720c628244759005178d1e3600786470dc21a14341922b1ed519261d6800f2bf10eb6007867f02e654441d6815a8b1f1f044ed87070e250eb65ba800f180e19fc60c854f18b605cca888bf318d2208432583ad049e431c959846718862eac5e28af9131635b42ca43ad801e301c33f8c190a9e54445f9864b17ba0eb44da8bab2a222fcc27ec3e127710eb66b68c8718322f742ca83e108ce2d241179009175505ce0b988bb0759123e0078c06875b2dd40b9c173075a120645a8c5c875b19fc0b9800f0c8e12041d6824d0b1e57e42478ee90e82192c27e93911a921e3227ec82509f9123e5f5874917310eb60b98481001e09341d68c0518822fc443b8c5318821b245e18ba9043e2be44c88cbd116a4fc437a4481801e191c41287530db2357439c824f049622d4814848f091621d4240845f1aa602dc05c80b30716441409d819b0c910eb60b983ad0b1f22d462b43ad875a003c0b9824d0c8e19fc412858f27221d6c3c6824f07121ce443993248f1b180c447878d176e30445ce8bcf07861e941f08fa88f1b16bca018c2e8c072fa42d78be48b1f3ba4412864b0eb657fc27ec58f049e101439c873d116a21cc233932506e20e240708c1b09fa153c2cb44fd94022824519892f09fa11422c7d21b0bfe0f842c78bb718222e741e18aac8b1f0f84447854f0b1e1b143648739177a4b2c11783c3151d17fe5ea8bb10c562e5a2c7c3e11d32348c43884671dbe353c39e4491916a2f7a1d6c00f2bf205ca016c54f16d62cac18e897f12f6468c4e18a2b1462139c224898720ce1bd4079802d175505ce007867f18d2124462a8c37178a056c0b98c4d05eb316c13dc747175505ce200839118b631343f386cf001e301c325867f1832437c2a78b6b16562b8c16585df1d72119c23587811a5e29441d686ed18c222ac13d85670b322e3c5028a091d76328c76f8c97045e0bd42c78bdd02e617fc43a80ff2419163e235846d0a9e21ec1ba91ad047e48d44e48f812162420213dc87b0dda34bc3f3854f0d9e3ae4235846d16d62cac57182cb01c217fc5ee8315198e03d40798c971f0231c45228a471cc6272c5158edf14d642c4301858f04f641323c0c7e70a9e1b3c75c846b08da2dac5718a01147e261c64b80e1045e331c6f48bdc875b316c62187a5189a1f9c43d8b6b15c628cc52891af1c4a3814002805b1202278c4ba8285075917fe19385ff10e9180e2368d2f21be) (q (ReplayFast.packedGroup 6 0x19221aec00f013e191c08481bb0ea64ae436c81730c0a18348018ef302c6585c036425d801e09346ce86468377027c45d810903761f9408e41bb813e06ec0b988b3080e02240078e3f0c8d06ee0dd8109013e003c323802d02e622ec456875b25ee46248c98fc28377027c007824d0c8e00b40b988b31176208c6728013002a3cdc3ad867f2355042645a809f98c2097404f81090376133c23c92d88377042412e8c37013e00b40b9938706ba043c03f84071a4a16940dd8f2111ce0d9436d848b0e190d962038f210fca043c6928467189a22dc5f9800f180e545c6218c6b0d8e240c23a8b8f26b63c2c1b58bc5045e0dcc1e180cb062e33cc392435d97e62f749c3800f180e0f845e2890309562e3a084c25d001e027c01681730212022445b92db1e42170c1ae81bb08f234946e3934506ca041c2658a791992012c33f415b934a503a084c09f005a05cc9c3815b1e4222dc4158465021e1cd46928f150212442a232c173013e00b49c3815b1e4222dc4158c5b0fca315412e8c3708ca310c23e8d2525b204144b389530c0e17f4645446597ba06945f9888f001e301c5958ae3120611f45c78d2525b216d41be81df01c2259c25486071d5e183c6458a5314ae29641538929145623ac09286b31a264cd212ecc37013e00b40b9846518c24c840078c0716d62cac12e88b718aa316c32c88230a5a14c462686051a4a183c0708107102a2e3ca8b8c4318d61e945e28efb1e2e249a32cc32726424e1c46685298e6a3c2a232cc6117ba003c6038c37013e00b40b9825d116e26c475284650a52349407086590982132c29690711e42040450646598a520224306817125bd11967528173005a22dc12e938708ca1e040b78a790c1a19644a985fc9363097462a8c4318b61e944ff8d25140627ec9c380e117ba003c6039197136228361ef8b8f06fa2f1418a8efb124a321c1aa4a0381c2003c6038403193205bc08287e50c1a181c5c784a911322f141dd8efb04ea249c528878293ff09744ff84790f0127fe2428483270e0d660b7835886bb0224242835d0982371a40ad321064e14b440a45c3a5b63b6c79045298a6214a42e18f2093f7396496f436f86de2f324d8c4850b92168a495d4231255240e082908691cf1e24877415b839207140b68d24813f027c4738173001e056c0168c610dc24ddc1ef881917e622dc62d8903178a27ec4d849039206310a4fdcd9f15f22eaa4d8c9b72a6525ae6978d9f2ba615b2081c7f3020524b6102825092572ff45da912d16fd01fe9bb88190dc2101c03f49038f82565c38389fa91cf027c0168173001e09749a3881f099e338c63e860d200605a40b8806d125629e212ec8e7270e4294201890304b924ae373938491cf207c473490382de527448180810f2625aa481cde3199d239e2678c7d2a8a2254149879c8793328c73641ad91fa23e446b81ad01e6463a04fcc61001e00b41e4809f02b605cc99088b7178a1e0429687e5064e205462d8c5518864d8c5d548cda64222dc4154859830a4a7a40ac875102a18321e4c3c9116e316a1e4c173005a027c007815b10661e046268bdd18aa0f2451f8684902b05c447347e1879a10721e4cbc5189a09ec697850b189a1f9c60c800f180e30dc5b58b2b15c631a41e48a0514123aec6518edf09d23a347fb8f29246a3e04aec8c70879330640078c071a5e31a461b850b189a2cac5d58239281a32b42a7958b10f61f9c64b90b71cc629ac1e44781905609749c344e9860a1ea442143c9a2da35ac2a783f907d231c417687a71fdd0bb68b68d6b108621042748ed084bb100c459410384824a0204fc8b718b6097404f8173001e00b461b8c07183231545f982ed178a0c5c1e18bab070252d43bb8103270e208c9874103978a2eac1c0800f180e21ec36c9039080e22cc3f2936702061d041e4477787860c5c44783e30502488c80243c99d5a29e2081c1a5060e0f0c18b8b2b15c6040c4dc89bb131e3aec1e4869f85f62122081c1a5060e1b645958ae3084a2a940e88b8f02063c540e78a7902c64b746b082a705f62124535898f0682084403142ed98860bb45e2459b9f7a34dc70242ed97e618ac5d5425d916e316c5ee869f013e2f7460c800f180e30dc0b9802d1b3a4e1c62a8bf3111e0f8418e854f16d62cac57181a5178a21ec1e18bab296a486418390052bbe2a3c579931913761b5436b827d0eee097475d88d105d90c0e3d4830310850bb67659078835b241446880f30359027e0b9802d013e0d2c99083ff064e208c2cd816f077e0dfc1028f1526ca4a7204fc02d05da100c04f88ad261d027e45b8c5b1886027c9088c54813f22dc62d82ed001e0f7ca8b84fd186e315462187ed0d921e945d5830717ba0dec5958ae3178a027c7d489b914d60f341e78e508d07316c27ecdcf17550bb60b988b3104611941768ea50eaa1b6496284551d650bb60b988b30fca22dc91b8c5a805b00b40b982ed001e41cc32342ed801e00b4323882502e64adc177824d256622d445d840507be31746ea8ec506e6450a016cc6105da05cc45b802d1832021c04584fd2b7a101441088251ffe06ec95d91ab0d0614844a9843d1a4a041c90244fd805a306427e88211e421e0436d87c127ad1e060168c1909fa05cc17688b7001e021c3c087e11b8e168c29083db0b924d7a3f0c8b7005a) (ReplayFast.packedGroup 6 0x4d048fe83ed133626e4211454b8b5a005400b8013007a2a0466c932f0b62437449c80150026005c01e80430b5a4e1c5408cd9265e16bc8d08e59003e16c486e854b06e60e248da90fb21e621ec18a83071cde1d843ad8a2d0136087c11c86c704da258c5198d9f1cbd39be9c38015002e004c5408cd9265e16c486e8389236a43ec18a90f306e600f402185ad0b5e46848368ded0c8e026c5aa8239193a22f49a04c9d8cc2327272cc7632381336600b85ad14f3004c00a8cd8943f2304856454ba70e29e404d8015002e004c2a5801f0e8e287a2a5c015002e004c2a58a79013628b43a28a1e8a9716b400a80170026010c3a0803d094a152c8d084a314f2003423088bb0c8e2a0434885af0b524cba53cc7410b5a005400b8013008600f403d873d14f2396442984a49cb31d0400b8013002a010c01e8267117a09ba6a3c5cd0c6e436a536c06705264b822acc5590daa2792088c11114da0664ae04a6d9a8e30e2088c11111920e2c53641119872363c2de8bdf18ca0fb41c581110fbd39462c285031dd538fe32588089b1f1a5460d8b910b66363a6aac5c11aa938962d081cb1ed5388e1c08307043e0fb46c183151cd62a5c98c8231146a263c4be83cd079e38ec1a286cb22ad38763088e058ca245e228cc8890a322282700cc2b116a30b26fec47d1cf225cc29392449bdb1b646ae86398c721cea6f4cd51217e041499c494f97c230746058b9317ee16c44a747fb896a1fec3be4de396a6003c5b94ddd8cae19345f0800f17a137560ee817f0849374e5eb8be10fde194444488a09b9f173c8bd4dcd80ce19126e3cac9170d367663286511855363e5c88d8f17bd366e372926326b2021497b4d8f98ca4ecc7588d831ad72a5c4cd8d711ad535dea1294010102510ca0f4d4f8dc6353a6b5cf411c65353e21b91f69a8f29d45c88bdf1812319461581df0b6a19447538da29a83231461c4d258cae36e4682906299f742740078814995f0ef41db81c5247d2056657881517f133ce84d938f29552cc65988c0c99c70fb45e84caf902a32ba66acb811cea303a667d38f1f4933360ef8b7e9487290c0954cbb871240cc7b881071d0e0ca4297840d1bd932669678c652bb62282640d1bb22aa0ee2404cd8307da202454b4c7f97a619445e84679a61619e41dc4c7d97e22fac5428bec98ef3aa4a5588a296bb2eec5e983ed14b92cb606e8e06962b221c4448c2495e70cb498f4af190f20d0a56cd0a90c5a4482564c0ed0b6648ca558c5d71b992ab63d78af095231f2c9bf4679865e19e2324c211067d0abe4c78df71816377418b8bf7033230b4a41864883b718540ed422399de210c53282af04b2088a546cbff184218446174a75985630e43088c08941b18448bc4a039b3e279470d833f063627fe46883cf11f127ee36b89e493b3119c81549b188ba16224c3c48118bd259e7b084d49267072c346490780a627642a789870b2a2a44003847091cf01b46b08932919b21cc221447388ea11cc346c68d001e1a4a447cc5b189a325c62a42a1801e0a8235bc8150d6e15c240ac5510a9e30323c0cc27186a48cc60b46b78c2230aa342c6d90eaa1c3233fc37b0472335473646598aa230b232ac6470cde31e2324cc3b0b87230463244fd848a256c4af88d300f2156432a84690b29132e0078be6895b081c4398f110e7220743c49129002902de45588ad039d00fe2d185a70d0e1a2405b803f001a208459644abab5a41a2162c22f0e5505ce00784aa805b192c007802d18aa318c5ee8c5b189a29bc54b8e630d0900b662d8c61005a1b6438b864b001e05cc162940715c62cac6038c5518c62f7471e8bf31e8e0c7454b8a9d133635c447588cb0d2a19bc338867518324e1c2a78d47059652541aa80f301ea513418e87e91ade41dc33986d711ba236c4af894b048a0c1c0c281ba895719f423e9244858b00b436c81730c96003c1c888cb0cde19c433a8ae316562dac6038c5518c62f7471e8c19270e2f1447688870fd2153c165887b27fa0c5454b8a95153a25f46b79077131e266c52888eb0dae49248358a5d246a03cc46e88d311ae25d463888fd236e1e9c256878282e7003c31688cb0d6e4d44a4b846326f61c1c0b49332805b316c27e8c43058a00b433795170c96003c5718b2b180e31546318bdd1c7a306436487a511da221c232918b0a9e3cc454b8a9524a627942248305146a05ca162c2c518c2003ca4b86b711950b160168c610cea19c4311800f26a21adc82d937b22f649dc229845d29ba4c2c414889b057e0b141db951928f1119636487a5273623b2016c8cb001f003c45e802c88131d6c39d4365802e50521aec8212b79097600b8013002a29d20ddc1e1084505ce546831f244d04261838235213e108a04fc9e5120e0d4a03fc4450e821c52016d3cd001f003c0b9802d013e191c0dd881904ba35741ae807f02110d76007847b0c8d042604f825d001e191c3a981bb103209340b993770dc21ce40168409045e22ec08483df18ba2f7c5d68bc7060e32ec547425d801e027c126802d02e6191c0dd93771032042445d825d23aa1b843ad87390c0e400c7ca8ac90f350976370807f099e3d74ad28c768377003c04f864703761d4c45d86d9005a097481c916710460d7212ec00f013e191c0b988bb037600b412e835d86ba1b643a9809919ca))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c5fd8c031816176454b88ed181219444608bfc8bb32e6c8a38c05060e302c6008747220a300c7318c091d1a119c2ec91471dd230045cd8c050e8e441453e864717f6300c8388d1d0ec223b498b8a99094a3aecaad45d998022e6c8a38c050e8e44146018e6326fa35c4605830714fa191c5fd8ac3161621842d685d917fa19444768f310bba171c54c8a9b0f522dfc5fc8ebb1456076c72a869ea28f22fca1c512197362f348b895e0a20b441460450078db61ee48035105916a22fc6058c05220a1f943f78c011f963ba2882d1050f823ba2885cf191735441645f8c05116a302c8828ee90db61d844ed870d08aa37248848be29b93372436d824d09a614b4a345109976a3aa454e88eb21c62e6a6e4c6db1b91441688286db1dd14416604806900d63ba43b088e693531d4c8be439b90c6218442e839b0bf627144d450fb90be3a82879c32f01014376376876721b943be36d870d0e1e58245508ad195a214b43cd50dda3ca319285fc6db1546243c85ad029065e116c040480fa8b62212406c80d101e00f2858c87711060d14008833f06360f3c65850a18e8a23f48508cb094070e0410f87450d8e21dc5198d9f1ca64ffc441834509de1124434886f14054256117823917c20e24083836d212a11d463650ad8e861fc4aa9884094f3022453c50ab995a39b27d2c31d238e3e9284fc79b0a5a1e7a84ec79b0f4213ec269509b8d7e360a6dbcdb72101421e1fd924ca1030c1c3a4826ca0ff184461650798d8e112422580291cc615444448dbd0fde2a144be9547114207cc54a8a99138e294475d917f0be245b4055851511ae25c44ef84bb0f4a3cc46708ddb19d1088e3a195790f62088a838c8c1116a2ff43288c0aa0db45e45c05069a72220545da8b7917762ee45db893903be2ec43568327144a288c4e38d272439411e56f8b27184e3eec62f4411877a0edc0e28410a05b1fbc570502b89f24b024f0d17f0be242449f586a902b214344f04fbb862a21ec4448da306ca437c4048a97152a3f7c22480f31ae23eea80ac55122f115be06581df23d215ba804c9c32465400e4cc8a0129263f8a7fbca331a5e56727f9cbb9183e45e45c14fef8806100401e4fe59042379a7e8c62f0c8d3d762e78f5d0b06434c06ac0d50101265e18a89969f3738a465f8080993332646274f9788b61c427cac29b2aa13e16368902c9ee311dc229849c9ec71b8c2418f618b4619dc712c5a71c4a168a7aec63526513d5e5c987e917153d1e01e82512a393d0636c875505ce3daa79fc65117f93cde6238c2f0ca23082790d34b0e7e020c03e4f178e723c444164ef197a218445e94edd88fa16aa042cfab1141020e0e68edc8103020404280830079058e0b1860a9023204c408803c996f198461546ff8dbe1bfc65b4ee38dc2461a76dc61711f13b2e617874917413a9e6108749173d3a7e6228749175939f644293171f3d39be1178d6e9cc3349c6438b590b22400272fc1fd04a139662e891649bdf497468291848313086443c800500220d040c48fe49bcf1a24343803c9acb4bccabf4cd9806e00e49468b0298cf228416f88a496ab2f845708bce95032f6c5ea874317ad101e203803c94ff2e7c57c8c2094fb57d46024a798116104250ac8a7142a2292516c1230ae1287e2d98e9e942b22243f78c26941f174c70345058b02160c282882894171b7443a49b38c5a0662489c5bd08fa1d6c77088af9f3e09ba2a5c65122050a7679f8bfe84cf139c2b6425d90da0c6418d88d71e9624244028722832f1f9c93a415d80d608a20adc88d22b5026e3e086db1bdd01ee576889a808718442a8876e807b00349c340338472228c6b78a9710da41fa00bc89102aa07541f2866301d6056c4894015862e3592006c00d143e4682009d1850cc2403a006c017002a004c8f0800c803f087c716400d802a004c00b854b003e4d040ae809b0fde29e434a868d2682004c00a80170a960574019809b265e195c00f8197008600f400688a10e821d0c54b826f29c628d46fb8d710bba2d5403d90dd1c8a46d20aec75b04cd003653c932f2682195c34a868d0e2e00cc4508a97146a01ec731800c80f729e4997854b002a005c0098043007a2184435854f0aae2a0450785d304de1d8451690ad053a381a019c017002a004c4448887111629f4507825d142a191c31688af2635003653c932f0a361c5c32b80150026005c2a5801f032e282c4d98033001a01ec45090c9152e2a5454c8a351bee35c475d859902ba1c8c6638a7f21f62d54516905f10f2386cabc89e5062602a41b688d121e60dcc1c488f9043e280c06390dc96ab43ec34a854b002a005c0098043007a1d84953826f21ba174c540864729062d520aec69514f24cbc2a58015002e004c021803d136600cc36386d329c61d8413785dd0ba64374540815d21f529e62e3801714f124e60768eb12322288242bc64d1d3d0d962a88e611b45065e0cb8365270e152e00b80150026319a0cbc833270e16b400a80170026010c01e819710fe287c1374197802e0054009854b032e29fc6f388572159065e00b801500264e1c2a58acd145a2bf404d90f306f60c1c11c819721ba24e4a7b93409273152c9c38015002e004c021800d117a33f48d085b3265d065e9c385ad002e0054009803d001a050409f81d1032e078c87d88bd062a) (ReplayFast.packedGroup 6 0x18b42eb858126f605bc85480d701a611145e1812d188221e45b38adf0d260204a21842708764c243468e490f46142c1858bdb2a062a5c1ba8315146a266c7bb8fe30e820b9c625412d8c5a04b42eb85812152035c65f412d917e2f0c460800f0d262e344d985bd025a0cba4d9c62d2ae50cbe62f85bd182e4ebc75280810dba39245ed80ed101104b63168019065d04862e989b3118218b41c888bf001e1a4c2c090a9088a4dec0b4816f2226078c65f8b151a6a04b40978a8310f21e946fa93d907da467c0909122825f0e24442849b028104b60078391118226cc316858126f605bc854911302d2078c65f8b151a6a1fa445f812f025a35dc1839363187a2a0c3a38e91110a4e6406e87a31e6135de854862d0b024dec889812d025e03841c888c1136605bc0b481e3197e34d422287e90d2635dc74888850e822e8c5d095ed10f2195c2324d77a4da33fc5cb8e3f277534d63f48bbd042a2e5258ac62d0b024dec4608171001e546c2298d76936718b40078bc90ba616049bd816902e232fc6238baf26c64e242298c512a360202349cb15001e501c12685d3162a003c9ef94071366093445f8581215211149bd80bd02d232fc349886910ca217482e8c53187e2e9c10f87490df20e0469a505d8d2621a442e8887175e317c62383810f4a087c3a48d3520b932fe2318d6126191a4e5e0888717910cbe0078171065e32fc873868f0d264ad41bf4b15962a22d48c951d58d623a3c7225193a326315a8e0c3bd1cd20a7a58acb1518b2223461651b591823172740c8bf1d01465641991951f2608e45cc51958fde4652019c717172a2f2486283ed006546be18a83ed263146ae5e08bc323162ef2641d1a519062de28d2c383070e2e528d0cb91187237946045193911a30aa8c3d187186546465e98ba11866542c61a481f903e208401e5187a30e300a83fd07f1815388632881df1c4146263288f26a30f2e2c6129483178145f65c48c2318624d5c5df517b8db211f455a8d5ca2d72f9c5f18b7d29062eca8b3c4b5260923de1c08561022627ac4f888fb11ee0c04023827312c634bc6cf8b6525d93cfe79f8bfaa2b7308c2a88c00a2af2e7c2a88b9aa29730742ab8c2c86cb18441b2514795f2368489751218c223e0a838c3e717cd3b665dc925d176d02ee05d808081a3034430586070a5613543718ed8a0d345e45c44fb797ee0c5c5e44d319a622f2232cc65918153ba65ec8c331b463092760cc130cc2308a707cbb117aa2e5c10f887906812ad62e3875b08fa41cc2998e249157171c3ad847d119222ac44285a926924c8c082838a843b23045f44215910e1d243d28e1714d2294467082751d5e12a45358a7311d6299c6938a3526c61bb45e28bb323160f7c1f68bb1042a2ee476084451c923f2421d941b11da2ad47074215a6c6462c1f783f115fe2cfc3a487a51c2e29ac5e2888714d229446708eaf146a1b243b386ed096a31c44b7821523da1bd437b8651178e044c22284510c6e19848f98bb6842b087410a82849d832ec41938767060e22740cc958f076e11441e092a1154a2edc5bc8b0d204534e61f88f028f9b1d7c3e649ff8022220c4ff833e8c73317c5f88c27182e19848814393860e077c42f885d0fce065c69c8a6914e62944475877f07264c422ecc6390e6d044e089944d0bb134761f3854b2016451252bc9c514ad044e0898ee894fb171c23e804b2215044e68e85d910f62f247608a7d02262de45ca8edf10c64a9c81f8bb106e60fb49728cb901c233e45df4a7d8bb221ec5e48ec1153a29f45dd8fb720d21f9487f50698bb221ec5e48a7d17762a7442e88a10ca22ee40cc952c9f6f41c441985d910f6217432390c524fe2ee2089d0690bb221ec5e48ec11f6e192c53e8bbb0ca22ee48398112a0d350e42ec887b0b6a44827dbc8eb0bb221eca1c907120d22ee44608bbb1f6e2e52834c5d910f650e48348611224323045dd5069a87223042ec887b17923b04838883310ba2eec0ef86ad1446349c45087e521fe4312760d43920e2176443d8bb71d822de42d88b9514fa2eec77c88b517920c1c0ef912111d63edc9888aa517720f9c1e0861120d22eca890ca2f153a1ab49548611049a2ee27dbcbc903322ecc18383e722893be65db8fb70cae003c5e44ec99df24a82760c5d910f62e542ec887b1d824a9c5d84ec18bb221ec5db94390bb221ec431886110ba1d8445a8bc91d921b6476288c106e62eec2d78d850cae2a5c7358d71045e3b02764d0710bb221ec5df87470bb221ec3238bb9177e0d2c838883310be217486286611d9253b2885c8af0b4544262e387611cf211f487f852704dd441690085f4a0e341c42ec887b178541c6a1c85d910f622fc5e24eab8db23aaa75ac85f10ba1ea413e877e9ac70c1c33f45d9a872301c2ec88bf1809122e245873a9a3b22d4a1c45d98bb2302cafc8c068bb31764603910518061fa468e8a991d76358c3a98bff053a442a6b1c5d91dd21b64603910518061fa444e883322122f8c75a84771ac53ad67748c07220a300c3f485d922122f8c36c889d1066357492285271d6a3f0a68ecc07220a300c3f48ea911da2f8c1268bfb0ca22ff453ec8c1287117666039147180a2e6c60091051806218c2ec8bcd281a291c76f9121250517666048c07116a176234fc5330d1917668a38c05220a)) (q (ReplayFast.packedGroup 6 0x160a37fc00f184d098618a86c706ee1d1400f41418bea17c40be842b191903fe5e18c5d04c2305c2ee88b518be03fca1394d710f231043b084611b122ac437f40ff98ba230461a88b518be098460b8ba9070217740a08939184e2224328896706260c545ed810707124a9c07f894f06d60db49e58cff18820f7c11780450e82087c66888a492cf31744608c35116a317c0a08939184e19444448261182e2ea41c085dd1896259c0838389254e0c9c4a7836b19fe310460283df0e821b1c10f904b152a22924b3cc5f18962f6ca8194871cce32e24a7c10707120c9c636813f092633fa49cc5dd11ef191c70388b108ba4c2a455c87907023a4c4c6808c84c331740a08bc304c2191c613858b2782301408988ab18962d9c5938adf116a230462f8c35275e222486488f717b6540ca43831506ea550247bd0df0c2217740a08c4b02322d9c5938adf07124a9c4428ba918821d0410f86c723e2112c22488f70a7e47ac5128a231406349c28c48ab9786098460285af1d0109862c585dd028215841308c4110f222ac1c488c1110a22d45d4874118be4ebca6b832701fe253c03489390aae309a07fc01901fe48c24a7c327165221d249cc21f18be21e46258b2715be1a4c6298cb52746205c7ba8233152e0c6c51a8e6319de43d428d84ef001654d2495c889213522ae5ed8375062a0504625858b04c2310436388790bba22d44608c5f2a064ebc9378c272152381c45880bd08ba0f049858af117e2262c73095f684c317740a08c4b254e3c3445a88c117522f6ca818c5f275e08e4a798a148283040460b81410b5a31744608c350b5e301457e8bc307122f6c1308c410c73340c240c461033322547fa8d6082832f0c2408101028231044558199236a317c60b8c270cc2301462086d9164e2b7c61a86110c720e447dd8e4917b518e6613861118be305c3308889164e2b7c5f88639062e3f7a0ccc1130902317c0cc94d69157175c36c8753258d050645582611a922f6a09fc36b028204fcad480d703c509860808481180a317446093af186a2ea41c0821f0bae21e462f8c1702322c9c56f831525d209841e083cf1162309c4448da324de202454b86cb0d9a03cc4c788d11ff20d12458c5d700d218b485480d700f5098618a8381043e21e474593191322262c65e8d27190e368c6c190b7184e21941308f231c0d22ae43c8c5d0ac2120462f8101182e23047628c35275e0e24a6b826517b606646138611208d20b618a821f212d04063ad8d51025e040499347918eb636cc45e88b511551cbe3ad847d1b661cec3f28e6e881f0e242e5903118da121439781cd0f2221cc207472f964a1cba3c8c5cb18da121481881cd081e337c194832b1e411cbe9a585a11e291a3e3ad8b1b025d13ee4e489d112da2414468805b19d2194c2af8dac824301a409043db801e2322197cd8f1871064e1f68bc882e72f4c6ee8bce825f2ad46d94121801e3192034c069025d02d623b85d880d302d403486310c4e18cc64588bf0242191c00781990ea61b643eb870d044e012c43a8193221205ca0c9c00f032610dcadc92448327259c04080b90c1905ce34782e7007a50fc9228739086e4d6c128412f80d2189c00788bf024206649d640b580d2189c05a4069918201a405ac8bf0242191c007819902261a4c7628373071233cc90d812f275a519c0a586ed17d22ecc5cc8abf160e2f94a3694d729aa02d43f48a99153a0c1c32b8fdf1d7623ac352412f917e0484323875b20e62c6c0b940d197c62df45f48bcb12722f9205ad19b293101a6460812f0242191c007819900d2182c8948605017202d443a80d1001e1d6c67c832f0d1a3bfc6478e7c81a31b1432588bf0242191c00781990d2633e4679921b0226064caf7830b152e2a746b8897d11d62b742a7892a80d323040078121033201a4097801b117e191c1ed852101a23f0c26a40d189f61cba034c8c1025e0484323800f03321b6481c88750172182c30380d120b601a44d4419399f6253a097c1210c8e04bc0c9882d0242191c3a9917b2252181417388c10d19064e45f812f0f223c4c44d81930c1520b637186e501011e4609781210c8e003c0cc88b1105a1e44040482d825e003c090819911624a8a197c00f0d1e1812097c8bf001e0484323882d025e0cbc44d81991e0920b6090922a865f22fc0908647001e13ec3ad812f825e3a8c6cd89668273120c6e8412f8a5a20b4ae2808726b231d2096c19d27b904860908a0f29d64162090c8c10c5a003c34981211782316409685d70b0242a49bd80bd01ae05bc0f18cbf187e21e409c8ba70702087c0978bd92a5e0c5469f90a6825f041c097413982422f04316812d0bae160485480d7197e30fc43c80d3088a2304619800f18b222fc6298693182a195c09c93a5102e312454b8743146a1bcc3d1935d261904e6316812d0bae160485480d30242230445f800f2a3604e404094431c9210dc347943f245d0486090812d8ba626ca090c121117e04b4620800f18be2f0c31686930bae160485480d3065e2ea458a8081288610ec21b864b1c92169c5ed80e110112c562eb8581088a546c65d8c4b25aa2f6a197c5d72152034c09088bf025a31040078c5f178623043168693275e0cbca8d881718962a5c51a935d2616226c3d18e5317510cbe00788bf0242317c60b88c1275e) (ReplayFast.packedGroup 6 0x2ecc44e85d30eb623247b884a708c22fac43c94ff0dc24daa538c30703be29c45398a2b11d61ac45529311079a389a28fc0850d3e2f8c57e8373113a0e245cc8bb324362f2c679830719f2147c29c87f51b8a2a6475d8dd19092211c3a487a31a062faa28fc69f17c62e641838abf168e2c1c28f8423083a1a641e083cd116223ec7d58c71046a39aa28fc9b9136a266c69391fd1b4608d428f4cf9810a37c44dc899b227e48d40708cf917c935ce0fe82288d3f183c78286110c3618745fa80d117cd163e32e8e2e81a3021403486e1117e003c5fb8bf10ac2044c55f8b47160e163c5f58d6b17ca4ef432b80d102323b145d9942117320dcc1c483070e922f2c6778e2307820f34432889b11f61e8c47886f5008e3a5451d40d1801e2fdc04280690dc235ac34a875b0ac2034437083db08ee38a42688dd1223e1a7a6b5c75b025d163e04280690dc23f1c2c782c3010a1b84a6f8228964b19a46b94085810a2c9267eccb910da39b25f6c7611a2102167768bed010a4a9c2e984610ec2012c25384a30a46578c280454d8c9636c2280c4610a021534688871500d64b0a5f6cbed1732578c5f88bcb176657fc5fb83c98fde1d1c1e44c7dabfe2fda042d5ff2bc62fdc5928bed17d61b1c5f887430fde2fd40428be700d218b4af88cfd17ca16f48f994fd088a2ecca1084d127fe3344518846719e231f267ecbed0fde57c45928069224a23045f4862d0ac22fac55f8b47160e174c70390a91732114c06a830717665084069807b1b1e2df41e089b915491a867588d850b66195c6b5408597ee2fb45fa808511822fa432888890bbe2fc43f78beb0e862c9455f8b47160e3ab454b8a951532398c4e38ebb18fa417c2338cfd173253a4ae383072a963a1c3d887a510922f9429c86a10aae146c2f885f50976278c02d814900a533f65fb8be90b5a2fc43f78beb0e862df42d98be5262a33f4a7495c70096043c3d2869117de1494642cf0119a102165fa821d17ee19445f68beb190a02145be4c8597d62fc45f68bf70ca222243f788a1152e398c54c8ebb153628ac751861518fa119c3a1905f1ae22c9455f8b47160e2e64a7495c7060e552c81a8e870f6221245f282fb11fa48cc28d8c849d472fb45fb87ef0e86417c55f8b47160e1ab435481dd03b214e4768884317321ec4aa582fa964b2f8c3238be72bfe2fdc7d58ea316fa3c3c7768be90c2219440ef86ad1446349caf18b249e43194430885510e8640b454b8df720f215b2787cea316fa2f8c2da8f059dda2fa2751cbf5117e23045f48ea3176537d66fa8bf49dff175c442499d81b6243a1e4c381062a0fb411c8cb91ade267443283c89d472fc434a8bed022601545f388b517ee3eac7568a971d462fac5cc92a707022f2c90d91949d5b3eac3288b249d472f8c08c887917da2fc43a186c70dda2afc5a38b07146a0d244c7832b1732476c1c08e3b1c7e1be485080cd21613a065fa88c117e5147e4828a190c41132e2658bf685a7147c1698904892b171c0258e790eb611f488586b9249d02165f887ef17321d241838abf160e177c0428a9715322a6c54e8e631d7628ac475954b2b8e21240ed93110f621252737c3f11e1d39863fb83ef114538fe18d80c5068937d645f8bf09bbb257c1224dcf8e920c1c6f8818510b224145568ec68fd71b8c3728e5c8f071e0c3c287ed0fd645026cdc1cb2675364e32585a29487290c2b84d8f90f2584a084c37b02113626aa393c69aef21dc6c94141804a05026b4c8791fd1088e02c822292d721dc4b5432190ee0c82416c879105900fe007803e9a9f21ec6b44d3f913a521a69ac0db26d934962d78d2499ff16cc8ea4cef86ea46ba66fc6c7215915be2da856e85471b1c1514cd181b65282667c11328cd32fe1a58cce997700746a74983a592260a3fdc6cf0ff50eae0b583aa86571d0cabc41038e86040a0b2c327210d036e19480da81030594040416b82d60202086c10d0101034e069808082e305c404040b981720202059c0b3010102c6058808081b70cac04040a18142020200dc01b01b505d600d8174803300640ba4c99804a153c2b08113005215ca647c38723dd323623c85c90b5131d645c8c36971b18449f0435d8116021c346835c9653367464c4b259142440ca174b1581fe2e3256ecb9f23fe308a558d17d18011f7e3ef880b90163192507c19317611ee63e087b9141e51843b086db156221d255ad4bb18252ac636d832d1d5a2632507c6db0ec24f4c814845520720202172c2e518710fd63b09028822b0fd408a48578b66215a414cc1b1872193461547c58cc20fb45e747c38e8e3b1a35dc651184513fe5d08651173d12b684188c887b740e4892808084971f043dc824b07b50f6640d826e82cf059c040424b941e1f1495889b31f1e1f0436d824b02ce181c43a80b30d760f640d1424b8f8a4ac436d824b010238a4268940b1eba191c3a987db09fd092e12587c525621f0c36d88291b9e191c3a984ad10e9092e3e292b11f1e182c9c992bd0f1200f4125864721e22ac46e7424b84964aca558c7c5256244f406d49b3941e09347c781690f8a26ca507c7c118c126ce979860b09a226a6487898d865a43ca324c89b0e2a0f0432449678c96205a37fc58b0d2a193437f93ae92730d142b9891921ad0826439836d041248c2317c0d70c5e))) (q (q (ReplayFast.packedGroup 6 0xa2c2a8889d1eae230485c86510c2245e48614f59a6222e9a7a7c381043e21e434a830716c62b6c5918ee917b254bc54c8a9d19de3aec47583cd1b9d3c8e61387e918493c16782875b19693c1678288b51e45298e58a8c27186a298c60b45ff8bfe2f627a0cb15184e30d460b8bc314c72f6c5318ac88277175c77a80d302750de643c855706f20c549384f3387864c62791cc5f0eb63c3e9c48c509e0b1d6c563cc4f158e31724b2c5cf12ca2212769c3271eda3b4a776d5db189d3b4e72491251f3605c40b2860b21ce00f495a8ed29d630c9c08390232462082414d9459191a4cfc29587a098f72f4c61d90b918f53ab622486f89983330473486070c1614ac01e4cc182de3302751c8870fd23aba74ec1450bf13a560688905245a4602717d1670bf217c40ac86651f6138ae8168e651b79140623087610ba6129c25185230a01214e686847d094a0d8c429873c9c53116c3894e2788fa389a02fc06b0faa017a713c6d90eaa1cec2ec8207199104166a885c9020a3d042d14e05845e32fa6fdc24d010935e64448033977e2e5444e8bc30e8e00ca685cc27162a520c5e14cf9a59e202263ec19d07752fde15f83ba80672efc5d88e9900652fbe1e48c4897d71fcc9a74be9917e31125f2cb8301962fea5f1c8bf17bd2ece4c08f729733506ca184b7d8dc23922583ce17157f3a7457049fb81c2342a331c5570cc603ac2cc497387e23d3a4b2c0dd2b1d20d629b8db0900705c405d43679c5604341b386e30e7d037e12780df22311bde340867d007919ae18f89fa8c07120c06d44cb8cd63e420e1c4cb03860062265d4d3038605d2255c6a90d5a13ac6fd44998fe220d49f9914887b323e455682210ded0a964b288032495087681b8368830f02145f940d18cce0fc4452408597ea02140688bcb1a922df424c8be3030e23045f4821d17ce003c0348bf70dc235ac5f282a5176508765f484ab09322f8c04280d1179635245be85b50aa2177c1ec8beb043a578c5f88187157e2d1c5838373176650848b58b99019627f43a4899521622682255cbe909322f8c2a885df010a03445e58d4916fa1d6c44285c7116a3e9c24c8be3030e45e45d943d981a22f2c24c8be3030e4a9c5be8bf5116a23045fb8be917660f645f385511c090f665fa80850db21d6c0688bcb07b201a210ec21d18f90f6612583db09561c3a10ec085043a2fac3a9886b01a22f2caf1849917c6061c38b8b47160e4a9c5be8eed17d216d45d98de507b22f9488485c7262e221210ecf052bc61a543648bef0d961b3443586c510ca03445e5849917c6044c0c380850e2e2afc5a38b07043a2f9432b860307b215c42658a27144635c46938d75144243ac6dc8c6724cd132e24c8be3030e1a5404295e301a22f2c36286c917de08743018113160e2d1c38b8be50996111416e853725c611dc42bc0db10e90f6632b886b10ca27cc6978d271ada35d451283d88997195c43588650ada27cc6978d271ada289484283d9944236e40da8c670d5a077c483421d8eb6103c2e3847d12e6012c1ec40d1810a1d6c5fa80d116fa061c42b8be50996087242bc0d12bc602144608a7c81a32ecc06881010109034624c8be3010a2fd4460860306964ef45f28be90232061c55f8b07116a2fdc32b90df1f762f9c03486e110ae219406889db1f961f9440e8d791cbe3d62068c085157e2f9424c8be30c06061c45a8bf717d22c1c32b8fbb17ce01a437095e317e22e64183837502262d1c5f594210e9233bc8f883cd088a112c47e80d111e618c444a80472ae209cc971896108ce35b4831485789324ef45f28bf5062a578c5f88be30226061c55f8b47160e230445a8b9917d22fdc6c286571c463f7a24cd5e31e0a33e4025808509321a546fa45218c963b8224cccf9009612645e58bf5117e2fc44608856893333e4042849917ce2fd403483db0ba6134456c43db8dc20f6a24cccf900962e645f58521093202145cc8bb317d628ec5fa88bf17e23f045f786e110ea0d6c57e45219766021424c8a3b153a2fd445f8bf11f822fbc37088c1117e02143ad89130e7222d45f287e515c22fda24ccbf511d633e45be8bb3070622fc5f88307118222d424c8bf7079e14826fac7530ba6118425184a708f6140267cc08519f237461c48afc99f32fd40428b99117e230445a8bf117d22fdc67983070c722fac67c87490a721fd475f8dc48c73175c31c4cf997960fb45cc88bf17e20c1c5d9837724362afc5a38b0717d6508443c8cef07820f344588be71f56368c3288a99153a39ac75d88eb046a373a42bcb7d17d2061c04288330996244c5f244cb8d42132c34fc55710ad147e7a98370830f3bb40c38df4831b175c93d418797d257fc5fb81870a3e184c5f3869f17c62fd40c68897116233e20c6c69f17c602145f495ff17ee061c28f8bf50c262f9c03486e110ea13c430782971136036c1e08bb319e62e647d4913d17d5061e307808502f218540c3818d03162fd45f380690dc201ec5768875052e0c4c06d8bcb19e62ecc1eb83750586107c03189b917d6263c578451f913a20cc5f4869f17c6232428f8cf9973214865f48b7d03be227441985d3010a1d6c4648abf160e0c1c025891317ca16cc32b86a117962ecc5388cf90a6e14843588dd115b2289c3f287e917ce35c45f785570dc23ccc2ca4cf9810a) (ReplayFast.packedGroup 6 0x44c2a8831f254e1d8434989cf15ce2cbc5b78bc7062a202c1ba8ed71ade2a5c54a8a9d045e263c4cd907712fa271c0ad88eb249241ac52e86c50dae313c3978f1718360b2c91a80f31f26234476d8e2e85fb01a41af831f0d262a4c17e8761254e0e045e88ce3062a35bc56e822f0db21cec39784671a4a303217ed2a705f91dee68d85f085fb01a4549835f0dda0c7c34982e70c2219442a88561022629bc54b8a9515322a744c78e63138e3aec47585f50be20bf40ad940d096212dc36787472a8e49d418c8b4315760c1c1c083031baa423217ec56102262b5c5af8b1f17ae53bc18a83771ade0c1c11a8df1249241ac8b342e78bba1d84308835f0ca215442b08113063e1a4c36c8d5306e604c47c988a1010a2a5c54a8a9d1d4a37dc4e390290bea17c42228efd05fa2f3a098c47d1bfa491409882e719190bf64cd8cd911d6263c18a897d0ef60bf47138315296e2d3c1838dd51d2637c48b34a9382321584089835f063e1a4c5678b17183e15449538307070246445e98c31062a0fb436c8d6f1dae1cbc1188a97153a3e9c607898f20ee23ac404906b084606a40798c888e134644618451f956a1c221afc5c306be147a380c04b0a01147e605851f15be2ebc6288c59063e317c5528701188e2b3409a8a928e031e943804b238ec211846ac813519852a965528c5e95bf302c18f8c5f18b22ebc0258aa597921404920451f8a3e302a499c0eb01ce31ca28fcc59063e317c5d785d326d23e6462343dd9ab204041c5435f8b860d7c09083dd0a3e311c62c8c5f0f4a31445d7831f0e0346c45e4451f87ba158461d907f0cb2044c3808fa70a3e4a9ca354701975e30ec2b0811318be0c1c28f92a717922e4ca358de50c9627f4a6d892f11d60ca477d8aa5262203841e083c307be021479c83708a3f3144349916087bb0c7c62f8c590ac20f7462386d90a3e17749538ec50e0243fc884847d0262491429985a88e031b642b08c3b20fe044c60e93a11f4e51b475290290bb2111423387748a3f30ec83f8659009651ac8848fa687bb3e645d7435f98b21d8418f8c4718be1e943ad8c5117922ebc6238e53146629a41ee431f81be023c45e85c2811f1c0406f808f28aa3072186c08b010e1a34186408f8e02147c1af80df1e0a1f94090831f011e22d462b88b5158e2bf42e98373262e2eb45e38501188a3f0410f862b1476021446a9321064e0ffc8408e7d045e24cc1b84ac7987235245c8842d9052302453a8f83178d023e06f8121063e1c0428f90b91f4e35245c9808f181641fc7c18bc8811f037c28f8baf1a922e4c1c3835f060e012c85c8c590e02430c280842d1f82087c3158a3b010a2354475832721022a94988822f07820f7c047431f8e02037c18f914b0aae29f645a8c2a863f0c7c45a8a7d06be037c3498c5917c210b45d786c90f4a1d244168bc894fb147c06f87e50db2357423b8987116a51b44a6c98d10e91dd68318a011a5e390218fc7e50a3e1c043498c5715ce2cbc5ef8c2b105225343768d5d08ce261c0898f65181229d42ca8a1d140234bc4e38e410bea17c427080a5096e1dd47ed831f1a45261e2e99368929b315c349894c8f03304443c8bb686f3303c5e98c1f185e2eec1bc8b848e7b0e2477f47018e021cf445e851f1e0a29f239ec73d01be319239ec7010a3e3c143f288c11b6604e458d47018202147e1af80df1e1e22d4563435f81be261a145c0e1028a02ea06fc89d0e022c5462e80df17b60a2c60b88c10d4242e2145c28b196a3c143f28b1b1b650a2e3808c5d196a230407f81398096244a06fc70118ba01a4791889d162a32d478287e50d26230485c81df0ca2430c56d8bf115be037c1ef83fb07fa229401e8a9b164628ac44286ad06be16cc39e8485182d037e56f870118ba2c5444e80691e463c1465a828b118242e48618adb17e219440ef87e50d2604e460b85b30d5a289c5128d71138e037a09cc327027216f4665810d0756147c2d340df864e305c3c085571e9a03842fa84671e2a051406f837e95bf1c0458a889d18ba01a4791828b118242e486183830ca2077c62987ff10022d9c56f8b270d26183c30a861316c63a544f488f9079a2ea4180821b154a26e44de898f14560cfc05e8eeb182e16cc29f86b096c7227465a870118ba0a2c46090b9162a03fc0258b630b66324a5b1c701196a2c8c07f804b153628ac54b8d71113a317414588c1217201a47918651162a077c358853716c6324e4898c1696c71c0407f804b18ba01a47918f0519263d32591c5d305152b6e898854a85172274861870118ba01a4791828b0aa22c544608e1d21711c063f4870118ad23867378d051ca91c063f480691eba32d4460889d217223847ab8ee906961c04791865116c62b6c59187f50fee1c5c3498ba700960c1c1c38913182a16cc8618df5085a1d2468b89b9144e2a5c55286b103b639bc64a4d17843e155c1a48d711cf609b43318d169dd33ba4a978a9d11d63d62470c0691e46227465a8f051eba230485c86510fea1fdc3f487e50d263bfc1b98389174e2f648618f4f062a41f44708e6a9ebb01a479187f50fee1fa465a889d0d26044c1458f5d118242e47b98c151a9216bc30886510aa22d8c5918ee917b254bc54b8a9515360d946f78d71138e28ac273891901ea3ebc2f84f73996a04047aec0691e46)) (q (ReplayFast.packedGroup 6 0xedc550870f0f464bc41884939944e2a5c49c88a10ca2309c3b88c2492732e2461185b51c411dc654b8a6b13721d1c94a91891e4e45b41818b1315962ee45c1865d060e065c730901f18e2212427587708e370e2c0258113186a2d5c58b8c33183e2e845fe8cc51862154418387470e3629ac54b8197105b21245b48e611d2a13ac8b9471b8d9e0c9c6fb8e630e42119c45785a9094a128c13783610a6e15042228849261615d4534860f14a20c4444d46a586060f3410d8a6b131e0cfa250c747152e2a647318ebb26fa0c0c64d42e780ca1d841af84991516037c34988c10dda044c40a8fa705ce4e4464184a10d4a2d5c5678b17183e2e845fe8b85181e2eec6628ae10026185c30c8a9701ce37dc4c78d7112721c6c8e246a5990620543768113105a186c30e861116a62c4c5cf8c0d1596309c6128bb917062f941838a7125423b2454b8a95153a2cc40738df7131e35c46f08a5111d60c9c49c91c518461a9443684450d0a0f7c188482d990620546028c0315862c2c5cd8bb517f22dfc5fd88ed060e077c470861515362a745388a2b11d61ac480f86a5079a55a2173c35f11823e9c03287611516037c34992a701fe0c2c54c8a9d1d7623ac173882d15262f345cd8bb507da0ddc18386a4952703fc3088b9f184a0bf45dc482d81fe30cc5d08a9317f90b9e460876106be2a2c34992a71f4e01941858a9d11d62a544e38a971336263c07f80df05ce20b46198ba115270bf45dd4a8b8db6276c3e0894595421c34568879e85cf4a9c07f85dd06be23047d3876102260194349830b152e2a5454d8a9d1bee263c4cd8d711cc6271c51588eb105a20dc5db8c0d173a3054173851e906f3bf42d784450d525814831482d902a044c5e68b4b18062b0c5858b9b176a2fe45fd83ed06ee0c5485b9235060e17c47498235030a459a32cca9b14562a5c6b88df71dfa16bc64c9091128912867d388150096128460f8bfd170a303c5dd8ae1193e391a250c8a1193e12822e1d06d176d12869c8811311422a5c54d8d711456335435686a90b2a14dc23384a1088a15b4666449982260214460814a82631b64098435f8226230412682af82960212032cbaf1cb6317c032876106be0c1c36d84990e1e0844386845508be170c09d8113179237241c080851f6e43bc1e193190c8e33cc6a48d6b055d12660328e5b21ba0d7a09dc6db0ec223243e08d1080cb396c03240b5864e161425391130a8a32040b283fd0079019603285d3188e02d46288baf0e8a2f2410f887918be0d7c6328307027628ec87a8445093202141ad8c8917c10d6e2c08cb307a60d6a24ccbc90b862d04623435b864e0a4c7b68e49077a1ba4058858482772ebc6238bc9016a3144032835f18ca317c18383810e8a087c2e18c3b11aa2654475908104e62be411c8045010a2f841938f6d06b632cc44c82931eaa39241de83df07fa1ba4a69931102762e4a1adc5d306b60f04985833f08ba02f42c4435b864e3db403d912501aa160a032c0b50c8e19642e18c3b20fe30b46058c4718a21b1c5d787451792087c5b98aeb1666319445f8c5f06be0e04032886928da34c4021835b06960e247588c1d27423e9c8f890df089612647298a8b1fee28e41e689631a7a2d948504499860e087c3d88aad11f62474478804704e6258c4b089691a5e35b45158b6524664fac07b435b975e0c1c4348c470e8a2f2410f8b7315d62ccc5f0950f0472335c225826d1156258c4b48a33140628ac7298569093101965d785c3188e2f2405a8c65117e317c3238659187641fc6058c5100ca0c6c18c835b12c6302c3638745043e21e45b98aeb16660c1c8408273106e26842258449105a23444c992291bbd20de6058c3b0b5a4e842da9095172520b622490b111a248a21adc21f10f22dcc5758b331466367c87a8e3b0656112465880cd13fd01965d78c47179202d460586470cb2170c63288bf18be0d6c1af8c3b20fe34c41c48659187641fc6058d31175e2f241ad8c510d8e1d1410f887916e62bac599946d12f6412c7588a31144625845008a3f183a4e847d38e530656019468384aa86b731443638745043e21e45f08a93062a08e4825882d12c209b451f88371cd902d672d875b188e2f2443c85c306be1b846328cb715fa21d41ad814b010a2a8c05a898c86b74dac1ad91ce996f0d7c3708d6b1816170c62f8bc9175e0e04623821f10f230ec5b98aeb166630749d08cfb055e04646a48be1062a51b41268c2d1f4e41fc86f8cb71bee0d244c78b651dfa42047498231196132de86f8315175e0c1c1c0821f15d62ccc4dc8a271be21ab48f5853b0a7232dc1e6841510b208d46c39080996f0c545d78749060e0e045b98aeb1666426497f896b07d2258c48288ce855f317c5e48c3b172632dc126808507860abc4dc901e996f33ec61d8fa720fe51aa64ac4771319324e2c1858101ae2bb49844c8984720ddc10f82612145050e37085cb28fa2a8c24193151b5617640e5887f1dea3d1c0a1803101ae2bb2094c1df070e04a2549ca9317c13166069858297e3071400c4b638f361e7c29684d296bf32dc60d4abf957e2122177c3b7195e1044177873896870edc56fc3fd07f600f2537cadf0ac229bc0898c2b049a50ca56fd2a70bba30249b487de956b1a544644aa5862a3dd2549c31512f529be1af8c570ac2) (ReplayFast.packedGroup 6 0xd46b68c870eb62c9c5878039006e00ec32b81290b3e16cc4378af706ae1cf45814035964e2c3c01c8037007600d45818b47162e2bfc18a837506ae267c4cd89c3152e2d3c59986571b0a219c2cf4129806e00ec2ce92330cae2cba01acb47162e2bfc01a8b0b124a1ca458f80371df6352457b4035924a1ca458f875b164e2c3c01a80370e7a2bec57b8b47162e16cc0944b318b2e28845a58b2f96622cca593c729163e2cbc5938b1300d21b846b54b27965e22fc3948b1f092a2cbc45a8b33168e2c5c32888890e522c7c01b840f164e2c0a5a9c6d9025d2c9e4048afe8e532cac3948b4f16651ca65978aff15f600e401a803b117e2c9c3f7874707021ca46698e4c969f22d45974b4b8cc2193403288bd162d2d1e4608b2e8a4f1b7c36e8804893b1d5436c847d1b6612742938e248e131c245dd4b3f97f218446074b3b9fe62fea59bc89118552c4620183b91e4a3db40b54a8b8e821c346354a2985360a4c0b58161098e01b24d7c08701122d0c208499d984e22fc6144845a5822c42355c9e30975070632685b31e9104ee61c8c2b17be2e4434f8c1a809301040119151009104160208023006a326a020c0411675025e23e8104812b1b944024073810201b2038c2bf0a0901be44388a480a326bc06d404f8122036a020c04116d501362eb90331d22070477a404196de2dcc04a8b5700de01c40278073009a01440208eb716de22fc5b38747113a1fbc8b68a671a4e025c5ad802b0ba63c3409d8b530d26194440b409780de01c40278073009a01440208eb716de22fc5b387ef0e8e45b453583490dda348459f409591822dba049c20104550246229858080832dac020804f00a201bc0388073009a0244781899d0422024c04a8749168d0256027807300a201c4026806f1ebe025404b908f069229ac5b788bf16ce0c7c3d2884481270dcc7628387166d02464ce809315161d5436c8211012a024404b8b6b1aba1cec178822f130e397c5a5802b025e4a9c44e88bd169e2cdc6f18b57070e47ac744826a8127010423e8a8b18062dac5a5811316ce2d3c04a8093012e00ac18f889d001e22f46f18b570c2219342d786ab144e28a46fb8ebb26f2111468f868498072a2c3aa86d90082118468190f725d644f45b54a8b95162daa4cecb6b16de22fc5b38041167e013c039805100e201340378f5f133a29ac51a8fc116b61d4c6018dca96e722d45b94c03917e11845b0c8b500552d1e5b38a8b917e2dba4cec04f00e60144038804d00de3d7c419831f012a025c423916d0f461e943a090c116b501060208b6e8d4b0e04212404180822d6c6018b6b09171f044ed86e1117e230445a8a8b1542122c64886a50055122e3e089db0dc22a2c550879b19222074245899d1cbd122e37087c109161c32020cc0316d601041b98387110a177459b40419806302c5b387490dda1b8404a8097167e01044b18d670692367c4dd8a6b15f22d84425916d168e0f043d187e514da226c39b8799191640aa605c8bf16d5300e3ad8b6a97df043c99d4be78dc2120c39f85a31b36169a5e4cc2b1e9a306a5d7cc6528220a525c9c6e123f52e368e886ac8c6b01b431a8d9096ff13444c64b63888a16225a0cb2b15c631ca377c0d50b0d07be15a93370dde07ba598c00f16252bae229927b0b092b464c683bc954b510c82d860a952714e432786a894e3076c0738d8894df21bc2fa4945a2521a34302442b8ca62e321d6c8df11fa24dc46b842b0365068647e88f30759058e0d0819d02c6134405d49398c464342416cbb91f262f9a402c0d30b091f1600e86e916c51dc6316889a8e370b0c0ce806c8d4b003c43a8201016642a446444ff8db62fb20b3c16701aa4dec90f44ad82e2182cab38cc08623228418888a289330d7c6048b9110162f7c60d88a301da16c454b8013133630ac7068dfa86c3552c40283ef24e50d7e967824d1cfd0bf661386511869081e6858c3481bf2eb462e8bc718ae542c5ef402b8ec200ac06f86db025e0bf206fc1310056232434a82070b8e320c02587610226019434980df06be191c5e38ae7165e2dbc5d68c2b18ba30245c88c57189e0c1c2a880cb0e8e1a9424c8e6306c24e9c9be86190c2e119c47c84a51d2a14dc75f449998ba2eb43a3830716de2cbc5358a97105a46fa1b0cdf71cc615d44ec93a68057081c02581310ec2044c0328361286609346158c5d1812306c5c88c57005616c454b8df71ae2568c9808f4d14ea11148b443618262044ca1986db1c92081c098838b09590b9e36d82e686bf1d8436c8dfc86231f14671420786221d84953813114de081c23b8113135250ca103c6db1bda1cec1038cca862304c453782fd8db61d843dc864705cf251438741318ec2044c032835f11821264545869305ce0c44953813100660bf45d284ff172e455c5528ba685fb04c407f92a70d260d8417e8bef17b104c679e876102610d8679e8373176a2f341f683150792300436c872e86233cf42e387611516037c34988c100960e2c884871b06c230146018b9b18021dc4731831086c31d844608a8b0d26037c2e38f3d0096442438d836109fe2e545cf9157141a2dda1b0c76111822a2c34980df0b8e3cf402591090e360e2c49c8df71cc6461c685831122b645f2188c3270d9e1d1c3908467115e16a47b784a504de0d8429b85412616)))) (q (q (q (ReplayFast.packedGroup 6 0x1d04254811310ba318451b8c4f17ee2a945d6874718ba118445d88c51dde319461c94111ad2436c96385850c1e1b7436f80b10c1a034c325804b05ca20d42534d6998c223140aec11308c2436c9638b010dbe1f3c322815d21c12a965528c6097ef31143a28bac946f28dca0d4111918a22ec0884a37822628dc6304aa58ba6044a538c113146f174c51b436381b60d8c05d4a37a6d2044a203c405080d26ce231845b00da02840bc8c409277118489d48119aae2044923803c92731d7c87048518db61e623eac46101351f4e23187d50a111c1e06b81a28def2274ae5907d16fa30f2288c1d918150d661cc85e715fd0a8622e913a853f1ba43cf41cb8d9e221c3f7851111422a5c54a8e6314a21c8428a8f7e82db0c7c8094163864e072c01e402d86b2058c00e816f02da18b403491290c0e2a942629361005a0a7c98587d3113505b61ac8163003a0a8449c816f010e003c630816d0dee07349b0837f0626114c2bd46f7810e05bc1ac8c6102da003c49c82a102c6022430689530882392443a83130af70194a0d8c5727662f1c197880b17be311403783750bae2a5c2c2898f017a3d6c1a2416d8dee05b498a435982c6429426886e722524bcc1499481058e47e20e5c3fd06fd058e0b781630c0e515c0b781630c0e18b4a42800f131a46ec1ac893907fa072455180bb0af6034c088416386b226340e681cb1276058c8944359931a02241ac81cd02de0efc46383aa85431c1c150885114e1058e0b783b923761324a4e816300d9214642889b319220a5c14992f290a3116c36e801d0e0e0a840b78851290a0a7e00e808725e60a7c894858723f2131498591548e0f05bc0438ea50e0e4bcca429129039a28dc2c38a71098a1344036829f033a47e2538cea513520eaa51bc45b13524dea383c16f0e0e116c4c689a927ee46ea383cea502de1c1c8dd887310a3214438982c717ed1c1e007816f039a0ff43038a710c5a1d4c3ae94bd20c228da150c16f039a52146b4870714e20a840e6816f290a35a42fe870782de0734a4281c90e0e4fdc22d89b3131a089c05d4d6982de073430394850afe35a4538c08921ee4c4c36e835891cf0db41b5822f14e1080e3f991cc80c70e441e9806304522fcc031820307aa0f4c4738d698eaa0a826aec1710c15018e44c889700c61b6c36c86dd0dbe0a840b88aa50e2934c661b8c19295219340078c289a4b17ec2fb8b4b0c2a23f2690cf29166636fa41bca2b106d347e3508c2e9a2f09844cc46ab885e145402d86aa999701947d38d3f152e2054089897d01fe01940158cc716821b1c6654d078b322d742d783ed06dd304e0328c13182e2edc1e48b9c8fc3302c3f04cfd91b624da67dc3cf234d33665db8557177129c61ef8a7099af33c46438cfc9883234447c4be997d23102666c90511f1332e40a811315ae308c7608c01174a22246394cc79af22ee25a0cc3d17460f245de4a41952e21b45204a71a91e4a02020c041168107be02081ee875b01045384035806a01041d641a180820682250c0350082128232cc0350cb1330e02080351c5d24ce01a804112650f6602083d8895700d402084aa97d700d40208bea89f700d402084fa8f07010401a8782996f010401a916685a7010401a82d29963010401a8dce828300d40208140844701041114aad80822ab2650c03500823fda0c4c0410311327e020900293ff010401a89fe9937010401a90d6940700d40208a029917010401a90b08a3300d4020851884bb010401a825c900f010401a8806920f00d40208906991300d40208cb089fb00d402084fc98e7010401a8e22835b00d402081ac98e300d402090ae8213010401a810892d7010401a896a90b300d442c42ed806a0bb23c6c0410f192c660208b1892ab00d4020895498bf00d46b44c5180823622623c0351fb51ece02087b2987700d40209044919f01044674c2d8082584241fc035107d0b0601a80410581309e02080351b1d307601a80411aed0c8601a8320981700d40208ed08c3f010430f4c03808200d49284ad5806a010456a4b73806a01047bd41d7806a075a5b7c03500823f9a5b5c03523e92d9e01a804124592d6e02092fc87a301041e84b57808200d49764b4f806a01047e94b4d806a01047ea4b4b806a40ea5a3c041006a3efa010c035008200820dec035008206f20dbc035036d2cde020803523592cce0208f80966300d48204b2f80824132595c041006a3faa593c03521752c7e01a804121790bee01a82fa91bb00d446e400b806a002a46dc03511b5234e01a88d2962f010401a9010962700d4020901a91af00d446b48d1806a2342587c035008231c2484c03500822422482c041006a2412029c0350082014a47fc035008223fa03cc035008201e246fc04111bd2406020890080b7010402d48fd808223f247dc04111f523e602088f8961700d47ef4b0380823d2a57fc0350082376a57dc041198d2bde0208ca0950f1a845bc499f810a4e3c45f94f117611ca62d78f208cf72d3427c87c48b3b2f8c5ed435792f646e45f94129966e2fd201dc1c30b4d00e62e48de908fa2a1c2d386e52b0d00de33b867b007900d6595803700762c9c58780351ada2d1c58b80391616153c2d78b30807300d46b68b27161e00dc01d80391666003c58985571696167a01cc729163e2bf41b98b47162e) (ReplayFast.packedGroup 6 0x52b425481130c5a4534316860b293e06440318d610ee103f60b080fd0eaa52b237bd30b17e60f9ca0e90048bc321e418380e3157e1bdc042943d200a402c2a542a1978221e461f41ff8c7e0a820b3c3ff219636ea0b0c75b01fb03f4a0d8a7102c103f60b081131182059c2f080fd03fd1b065e1887917d117fe5d18879172907fe0ff82e38f020bd415d88b500ca2a1c43c8d1f170d07fe1c58d5881fb0584080811302c223042eb88b500ca3bfc1b9816705ea178407187810cae03f443a86c103fe0b8c205c895222a2bb2171c0e302c2059c2f08113116a3bfc1b988c1117e019417a87810cae03f443a86c1095217fc0ff87030d1603fc430885d0f32530c3cf87e51f1600f455583110e76226c54b8a9515322a74233860f196635c44e38ebb11d617d4a40859f0e0a0514679840b01c2073c0e88db1107a108a0ffc113012622d403288c105ea1e0432b88bf1dfe0dcc07f82bb10ba0c7c922830b152e2a6454e899b1d7623ac23b898d010a07fc17187db0e0a1e8c56086ff10f20f048f38ba28e0b57a4421887925951bfe44d82c9196503f603281130bae0aec45f886110ba21cc37286e30dc2034c11580690616160c54b8a950c1e32cc44c8895131e266c4e386ff010a361c38185f5028a1cc407e80ba8e072ee443c8c208dff218442e900101c202ec0a285f514fe2ee2377c6ff182d1b0604588751f163c422ffc62d128917860b081130e7a230445f804b1226044c0b081670e7a230417a88bf01c612a43c085e117862de45ca83070ba622d456c8065177234740428e490dc20c7caf58b068bc3044c43c85d306b32fa49658ba302261cf4025878111820bd45c385b3117e038c254886110ba22d456c80651f4e308468e80850dee2afc450853719b90bd6617887917750aee5ea887917610a2e6108dc717a907fe2ff8e051e2d059e089846102c2044c36c90f7196644f20b0cc61295a1b640b384a910ea4e2c0b041679b1e52b20b0c1130e1a43dc3888d611966080437740e3822620fc2308d6b107e20d414587cb18b6358408986410576038c13d8c4d112e1d04388820103fa07fc0b38eb3077a058478890fc82cf20fc41a828b0f821f2c6b58d610226190415d87410e22059c07181e918aa1f5c5e284a917e6359461484b709620bd20b3cd6b01c620fc5d581ff03fa0804108883505161f2c62d8d610226190415d827b189a225c3e08c5502f21e8c5e28ae30e82003c61487390e760c1c3f288ad19ca0edc0d28bf307861ddc65b8eb504fa293c4a040e3906a0a2c44b883f1ac2044c32082bb1ad61f043eb874101c62fcc1ac90b52381038e6b58835051620fc6b081130c820aec3e58c5b0f8231545e287410786038c3f288390fce313439c822f02ce2f741f08a8e82cf044c655936a81c735ac5e288350bc20f0c41f828b0f8231540078c29096212d40898d610c820aec3e58c5b02f21e8c571874101c60f841f283e317ba302c65b8eb504fa21d452c82b901b608447cb40e39ad62f1441a83c3107e0a2c3e08c550f46218c42f885d01c61dfc8d4839881c735ac41f883505161f0462a85e1001e30a425881131ac2059c5e28ae310ba09f414180e316de575a2f0cd6b107e20d414587cb0226351c46543598226064494b808082cf31543208427096e059c61440e3907e20d41458d6102f235ac57188fd0f82315414182810722044c32087d70952218c43089b311ae35942c38c29017a035c65b8b6f015a038c5c742f598b631545718c6302da3aa48288a9516de294475a42bb82261b7436f87030ddd0a2e6b5883f1b121b6462682f51ad620fc6c486db18aa0a2c5f98113106a178431b8c370c5a30a45e288b718c60f0c1ac428b8e8220fc41a85e11ad622646bc81130c6e1d0465982270c5a30a430790e10dba21cc0898c370e0a0aec1de80b10b0a16ec2ea85ad183234c45c7828b1ce917866b58bc5107e20d43a084a90226366c44d83c12616018c23187d318521c3438a85370dba1b7c10885870b0202f406985ad0d822e3c61b838303be0cfc4c98a2b0d6217843594d9b907e044c41a889b0e82366c2c3812d0e29366e41f8d8f88c2044a6c4c113107e1d0468849b384fa0a0c4d943599ad62fcc571886310c221741f3854b0ca22a544d289c706b250aa6c3d489273935e6089870d10ea116c4c64a8797622a1c5db4d77970a303c5e980ed16b9298e5e1949114c535ae0898835118222fc41f8701022620d43a088c1107e3bfc661c1130bae22fc2308501164704d42c24adb9646140241fc8350e8212a408994ad118235ac5f48c2f177a2e8c2e98747116a221461e806506e64b2c41f8119160a2b6c0808c1095b70fb45f48ad30952044c431886110ba195c6c288091cd62a5c54a8a9d01e603d411882351ae2271c4758d1b21c633ec211841d0b2a02140e883c1079a1a8c4588c21198617d461f814525ea32cc383807a907f22fc3a081130ba622d40328d6b17d22e8c3a38c3d110a2ef44608c2f15a6012c5c38ad90716244c6108fe10f022b6c2d980850dee2b8454d8a9d145623ac41f4d6b917e21e45e18749172935a6371938a8fa318fc3e8845d2a9d2fde61b864b0ca238dc6144b0997ee1d245844bf797521d146254aa593ba2c3a145c86110ba289c5128d71138e166414585f4946f368c73391fc906b)) (q (ReplayFast.packedGroup 6 0x22d403188bf073e03fc19e827101fa17fc183876701c6217c03283590a8203c45698bbd187a572c1c084ed152e2a6454e8e631d7623ac39188491c2e08dc701885881e3038c089885f10ba21e455b8bbf218a0d842768a9715322a747318ebb0e4240d482f8e1708ce145421784bb0f623a1c4f187811df2002c02d805301e2074c0a381b88a83217415d803310f22d021cfc063067a22fc360806311820cf41cf82f509c60d6619e8063022609c41ef8767117e03f4071885f10ba22741eb83f107de0fb415d83271eda3d546598ed30e0619442a08c3d2b96228454b8e630e461c84117846706d221fc4408cd106b11506071885f10ba21e45df90c511422a5c54c8e631d761c8482f8515085e2a9425d43d787ce02121cfc06311820cf407e839f07ad13b642e88a289c722d4032439f867a0bd403188b500ca1fbc42e88a3153a23ac54c8ebb067a038c2ff87051ff621e4272806304e21d9c19e88bf01c6217c42e8ad3177a2e1c1c188b511820194ae582f511462a5c54e8e6311d61c8467d8e030d550e4e4808a5f0f6909c603188b500c60cf4460827100ca01a445f831f01fa038c42e86c105421c0c17a84b50962194440b8a971532398c75d8393073d0f5e61e8879177d0e7e17a82a10bfe217440b8a991d760c0c54e88eb0e0a2b043d28c3d1d9a2e1c276823726220f3c69c4393854222fc36081130b7a0c7c42f87050f4a30f49f48d3b0e4109c6031806500d23e9c42e8063117e03f440b8a9d11d62a6475d833d00d20c7c07186c105421c0c3c082f5072604642ff870506062b043d28ad3168230f49f48ecd25962c1411b90e30bc20e04117808504e221621c9c33d05ea018c0348703054222fc360831f01fa038c2ff870506062b043d28ad3187a3b345c384ed046e4c441e783f1196d0cf603188bf0226230419e8393110a1404661804a87271d84031433d8226174c031427187be292a119d1f90d2102b645f88c10a022b6c02540638952044c63094ad07ae31841198c750226318413894ad1276306407e8c4d046622dc62d87e700c630a425884b5015a398c5358a4513862b8c071833d0f46358442181791816453486d80d70b5a198c5c7433d8d2a044c6308271295a24ec6988c1908c202b45238edf148a28ac51f89a504662f140318c290952217444d83c1067a179c30a8393034a48d40ec8bdd073e2fcc1f2942a873f044c44d8695261635ec1ff83270a6e1504358803d0d1a16b458e95bd05e2138a1c9c27118c2226c1e080fd189a08cc45b8c5b0fce038c0568e6314d613a40318c29096212d451f89a515c612a4431885d196e302c10188490ee614dc1cf8d7b17e50cf6089827118c2226c1e080fd189a52b411988b718b61f9c07180ad1cc629ac2748695127634c42308a45145628fc4e3806318522b8c254886110ba17d419e8bf31af614dc42486af05fe07740ec8cb6867b218c4308155029e0e4c58b4271815a398c5358a4711d6235451f89c7178a31840318c2901fa313457180e30226218442e860f196618dc1538c370fa6315437b8c5b0fce2eac1c0830710920cf413880750ca621640d885f4867b18dc61b81dd079e49e42124271896212d40898637186e32cc1538ae301c623f46058cb711e62eac1c0823704e209b4023833d203d1bde63088b704650e4e1f18cb6815b0e4c5f98063185202b42f385eb0466318407e8c4d15c6038c430885f0fa6315437b88b718b61f9c3d48b4d14ce13a21c9d4ad02261f4c62a80fd189a08cc63088b718b612a40718e8d08ce2ce44c6839310e9138ea5c8588872712a408994ad01fa31341198c61116e316c07187d318aa3a342338b39111e08bc3f3885f0dbe2eac7368bdd07fe34d2056c233178a52b46308063185203f462684a902262fcc45c88b718b60e4c30780ad07af1f5462a40ad81c6044c430885d015a3a342fa84670c96443469843938466318445c8bf3178a52b40318c2901fa3134089886110ba0e4c3e98c55015a17d449d8d3087272fcc1198c61116e316c45c8c37295a03f462683d711363f1c3d18d6118aa52b407181130eee035c5c78c8307262eaa1ebc063185208cc63088b9186e185427188b718b652b407e8c4d15c6038c25481130fa6315425b87e71d1a1de423383d716720a9c47c846127da02845d5903511a11f4ea568c6109521f540894779833a1dde8a68112815b285c4d58a11096a12dc57180e30952044c431886110be21741e1940f073e0f7c1f283e107c60a0c13e877917ba32dc02087210e46030c0568467045e038459c877181b60dc237bc4b1096e038c42f815516de053c65b87fd278508ce5d58c63295a31840318c2901fa313407184a90226118404d8c550dee08cc44d893b0f461f2c60c871118b508ce3fc84b1096a12dc57180e30952044c430885f10ba183c6598637054e4fb461b86512312384454b8a950466398c4e387210bea119c59c80a1160623440a488f88def318c5e294ad18c2018c61480fd01c6044c3b886f715221d7c36f905521c11bde07e8c61295a2f146318c4d0952044c230809b18aa1fe45d58c5b0dee18fc3e9854711951dc657187a31ac21f043e5817907aa315465a8c5b17e612d4258905102aa302c2f58f308e63398c44747118fde2c1a343c687255d058611c8a3680d701ac6e6406398c2) (ReplayFast.packedGroup 6 0xe6235ec0c5019a310235dc06321f513fe46e8ddc8497092c27f46ab8cae1934032800f01251a666188c35174228f4a16467ba09e19ec17e46978c5a01ec0b491c316fe330233dc7ef0d75178605e8b628a8b21b418c831b27fe002ca9a41778c7e32cc316930b02ee2bca276c4610a4e4dfa251c63f196618b414887c4893728cc37c435b8fca36fa1acd30b1b7509c64908908838f11ec2a284a4827f22343f38f7f19ea417c42184fb1689024e53e8021985613b40328b9f0946308434a802117f6024c4328693259e3eac4ce88bf1d4e2ee410f81c7184653dc3f78bd123620c9c3d1813f0096392c2f0835b088a11749ff930b1462226c6938cb3142a0f7c7aa413f864e3db42eb873d07120d6c24d813f154653920e3cfab117e1a4c42e84a316fa1aac659889511320a4c018867b061e08ac37f4093812609c208bc5d3064e3db45c98cd1224a11e4a6d810d0d22021c1fe81c68127024c61540f18fea2c3a049c065094600845fd8c2101262f4408b80f107222ee41ac804b1c96178434c8b7d18461b1c34b469990662e7c2518c21184a0c7c10a4697973e128c6108bb9043e0e44753806518461fbc10a88a1184a2a5c1ad8a35088a4ffa2f0c83300422fec34a8b9f094630843258fa71c92536c48986e91846309418f87a523610d66032802117f61a542eb8389129e30347d38b9f0946308410f8bfb15962bf461187ef184e38d208bcb9f07022ee2078c06520e202145cf8307094630840789101177103c625187028127128c381806506962e7c1bd8359094630841f6918b184a1b84183883300422fec08b8cb30f9203c420e83c1105a29b41498031195e0c3c04986fe81e30fb45cf837b137226d44cd8d271b0a228c60687e501e229b4042411780ca0d2c5cf837b06b2128c61083ed23163094370802117f6045c4dc89b51336349c6c288a5181a192c8f98eeb01e24c5421b8f890109045e5cf8065094630848c58c25060e00845fd9311083a2e0c1e085d7222a01ea010c065004230ac08b85e0836b25cc8058df0822f128c61088770c1e1aac4ce8ea717a22e7c5658bb9043e0ddc1ac8ce3060e462c6778c2507821b8444d81b50f4631cc34c8697022e108a355c99d09463a9c5e88b9f18422b2c43288691772338c10f8377060e33bc1e083cd11361e8c37a8a31147628cc6938c8711d629a46e29203196117860328c2b133a128c753802117a230845cf8acb0bc2219443388691772087c1bb94f70ede308c5c186ab0b5e040460646ab90ee0c1c10f8cef079e0f341bb89a1089606844b189611a5e321c5b29303191117860328c2b133a128c0108bd1184221dc34a8b9f15962ee418a837719c60d648c58c250dc206d4639872f1f4d06d65e88b9f17720ddc18a85610e5e2052010cc2b00ca26742518ea70042308443b85610d2a2e7c5658bb90bc22e0c5f281b50d1e308a0dac3070fde280c8d88927136e28fc53487b11df6407c988954b109206d4346c3cf05f5178645f899d00ca2e7c2518c21081e0e2461187ef029620b410a8eb11849159e6fb8d71106d008634a8fa7181a01940108c2b184626745cf84a318422b2c5dc85238fde437c60e8c3a8043019460685af0d2a3e9c2b088150946308443b8b9f0eb635245c185e106e62ee459d814b0ace2f9410f861b14ea0214070899d064e3a9c29183df06e208bc8408963146634bc6cf80208a4716bc5cf84a318424c448c589b5184a1b8429145e19a922e0c03286951f4e15845cf84a31842159c07085e1133a0e1c346832717720db41b5821f045e0f7c8408d1526211a365cf808520e24ea488145e19f4e205453a8b3a8acf1a547d38b83181a159c5dc45239a4e35b44538f3520c513b64608c1e894f22d47d344a385f238021cfd317046d0be617c8c2a86fb231401587610ba6118411b84a70d7a47ca1accc230fde2e7c3a38bd119c608e456e8a4111450cf645f80ad00550be617c8c23113a230445f802b0a0218e402542f9913a23045dc88bf133a2e7c1e48bd100564a9c38042e186fa4c443a38cd71369071e0e390f884e3267461541f3919a26320e9c08b010e1a320aec7ed196d051e0f981f705c10486484895d048503f63e08d0281e32d6481e900081c7016c4e8406b81b60434918406381c601ac078806301fa12a4089885d0ba62f7c025814708c21d8425384a3046e14dc23a91f303a64f4c30786bd29b630e417282f902ba192c09094111b6108de23084a3094e148c70a92c683a71b6c3dc89a92c121c3a071c0f1175a03c407e8c4f01c603f4078827103a6018c18f823700d60d2c59a804b10c6217c11c8e6d148e3b7c8fe8065117a0be62808112846f217c62e8c4f27e20be473641d384e201ac1a58b3501e2018c07e80e31176313c11c886310be0194a0890ab23f9051e078941a80d7018c08980e301fa03c4a0d8237117603fc00781470712074c5d6885f189e2f7c138831f060e19fc2308761227a084438a806b1de509c603180f101fa044ca0d86db0f722fb211bc0fd00c603c4071941b0226051c1c481d318722eb408c84a900ca1f7c3ae8237189e2f7c80e8c570db6401c3dc90bf2c1108de032837310c621745df8b0d141e08e40b08d6f18561f94956824b10a1074e45e88c50fbd051e089806301e22b34a0d40f180c6230419e806305ea))) (q (q (ReplayFast.packedGroup 6 0x302202ac0150ec2028c2e380551192037c23092c70b0a4d4436e86df1cba33b206fc0150056015600a80a3118a30e406f92a717222f1c0948c09026a111402a8a751b3a15ba02ac76116a6015209ac01502520d7c05185c70ec2231406f92a705ca34b498b8c3918ca1274aa1907b0c8e504429b8a751b3a36c2094c0150146171c3b088c501be4a9c1728d2d262e30e4632898708c2436c70f93d320f6183c349941129b614dc2a640df81461d8446280150b8e2f7c405811101be118429392c681bf2f1c18a8bad002a319461c80a30ec234b41b9811318120d7c0a58bf5049a0be46ce81610aa2426c62786c50e5d028e09a88c5014604a43768015276630e45ef8bc7062a0d7c604811318ca306c5738d850296037c5854135802a00ac051c987014504a60518987178e00549538b911836044c604802b118a30e49d98f830296037e53a824d17e9032612695bb0109028e05180150192420c98b837c8193028c9538b91002a30e49d980c90ba6191c604881502721c9a064c015276630e405192a71722306c3b0880f262e2f1c11b8647181204e47c140a3989e00546328bdf0146177481f8bad0fbe2f1c1b98239118a0c5461c8a371856015431787cf09d9028e5ef8c1b172203b400a8c65065e23147768499204e2f1c5af8cf8802b003c45e8135014604a409c80c9002a22ec09d80df207e17742308b23046d04e6307913d14e904a606480a3002a34b42e3812908c24b1c293838a8253028c45d8135002a003c06fc0df0f720b9a06fc00f012630242a88113019204d4627869301bd03260518015117a30e40078093254e2e4417288bb18ba03246968373262e2eb45e3850114ea30242a885b522f2520c065864b13fa536c49788eb06520494988901f01c20f7c1e083c306e23ce45fa40c981464a9c09a80150192174c0258236819322f461c80a3254e2e4460d800f0126155c4148a750e4e3022051c8bb0272311409a8c4f002a22f461c800f18ba1d0c06487e50fe21fcc051834b025234b42e3931707ca2fd41ff83270e064c847d08f9f115e0a6491e8475167a02046a2851704df134c3ce4129802a04d40519629189e317406487f30fe21f946228743027222f461c81290ba6012c1f28bf5064e4c847b68f9f090e22ba094c8bd1872005405196291722306c007842c8147311409a8c4f18ba1d0c05140c98192311409a8c4f18ba1d0c09440c9988a04d46278c5d0e8604e43638015117a30e400780930e6e1ec43d782950b4220a460d9629172203242d985d31d72012c641846704de22bc99583df07fe450a064cc1b105230e4573811314ea30247b28eb908da11ac73b8a271bee35c473186b7050e03240608c508b430a5400a8135188a313c62e874302721b1c45e8c39001e2b9c696837307122e445d68bc71eb60c1c2d08a75181246842da875d819626844fe899519151686696931706e6171c45e8687224a101c13794db08ce11d42d080db06e208bc1368cd30e490a566228135189e31743a186c7002a003c04988bd10de155c2a88c1b181234b42e3868706e64c5c1378bc71eb6119c7168a3f05291cde09a870a8e4f45e45e3467f8e8628fc5348dbf1e52337c2fec8d3221d0dde3a186c713ca25e48c1897f234628fc5348a55059e10a44e28f2919be13a409f4139917610c209ac139117600546a4847b0d26315c218813502260dda23dc00f0dc2206439c873708f611dc84e81c185d224b209ac8bb117a04d42184139917600540e0813916361e4209cc8bb117a04e20e0cb91117a003c60d85fd0c1e29d433f86e11032070233fc8bd001e17f453a85d30126306c2ab8bc7172230e4349867f17be2b2418a93691402506c9ca89e48cff2bf445d88bd262e37d421841c18ba62f1c45d8015117a30e40078093130e1ce439b822f08ce07045ef804f195210c22fec8bd18722e4460d85b3001e20a417288bb18ba0054356813b144e2b1c1a48bad0096140462284311d3e3d6c370881911d2323a00ac763002a1d6c3b08741014722f4a0d8bad17be0dec62e8307189e08e462286c718722b9c5e38f5b062a19fc84088ab0fe2258c4b08d67276a28cc6cf8cf1190e26ec7298e8b068a1c9c9468df10f5e0f3c21480a318a104a65d6830717be313c62286c71eb619fa00ac7610ec610c43ad8c4f0bfa306c00780930aae21fc5d68761188a2f1c3ae8085025200523aec8bd06ba4a7489282528e0b07f412945fd8bfa1d8c3b084308e070ffc78445fd90fe1d8c62e875b189e1d843a088bd187217f43f287f10fe60f945fa83ff064e3c247b6806a87cb2eb45e38381188a3d6c183839107862be48a189911b3e0f946b389b7120a09cc80f915c8bfb2eb45e383810ec231147ad941b10fe21f43b18c5d060e1d6c6278741117a30e4573870b0f6217f4042914307862be41f283e31322367c75d89b7109210940ee82fa8bfb0c1c3638eb1253a012c117908112c625841a48a3319e229ac37c87251e3e2122218c31f02390dde00780931812154445e8a750db22eb461c8bc715ce273c18a83770f2220a460d8f6521be17f4222937928be1dd44f989fd08621b5c6438d6d1382265491a85f109623a4c0d645fd8db2162681494df1b9504d66818461159a14042e985fd009604d477985888e031b7421c870c8dff1bbc61a46f787be) (ReplayFast.packedGroup 6 0x37dc30c857102fa17d2064c9d5183600540108c65152e35c48c280e117922a744758a9916be0234a288c5d06be30240898055188a2b9c47c80eb172203245ef880b01e603d45b58c0b0ce625f449583d1069a1072075c8f91bee23840738c0b161e2dac3fb83ef12fa051c6448573023e046c21140c9946a0054046945118ba0d7c604811300aa31141c480c908e211243658f5b1d3e1be2064cc5d18ca1b1caed874312fa0c4c47340b581a2319c587409f8fee08d46b7408d825203246a0801518ca03240758117189e027c5c88055188a1a5404685ad0b66306c5d6804b0ec604443a2941b1efa3d6c05a8c5728223c9c54b8a351cc60e344ec8dbe822f1a4c9f292cd064e3b4c0168f6d1fa24bcc40691250f7a0a4c0b8879d02ca133c01e408d811a306c0758c4f00aa31142de8695002a03245d68745013e012c1728c650ec604d40888153016a315c5d78f3b0c0102d619385bd0ec6012c08b80b51eda3b4c892857f021a200a0a9c695013e0b9451f8a45146628ac0a9411180aa31142de80151eb6506c0758c4f175a1d1404f864b1b3a4c5467694db2272119c7e891251fda2ebc2c28a3f088a5492046c5d3002a319432b869500aa31140758c4f0d8e0324419809f17222b9c1728bad0e8a0d841c3811102c2289c51183491cc6349c5a3955d1b2e36e473788a10e3e315c587808d12de2f1ca098d2707220c9cb068f6d01420a241098b3282c3027c34a801505ca319432b81538d6214dc04f804b175a03ac62780c900aa31148e5844528363d6c87a41118cae28c451c8d27145639bc19440eb8192027c5c88055188a00546328757118a30e45d6804b02a6174c0e38afd0222506c172837310a62f1c7ad8c1b2766451c2d98bf5064e0b9c07580bd0b06058430790ed1471058604f804b00aa31145d6815301921d5c2e98111002a31945c888c51872071ca0d82e515fa0dcc4298bc71eb64ecc8a38bf5064e0b9c07580bd0b0a11140638c1b0b662b9c0b085830c1e1bec3568a23145e2df469388eb18ae39bc45092870f56075e5b388f881d720cc60d85b3052a451c5fa832715ce04ac092826901c203ac88d8a271446263c6b88d27068a00446dc8c6710de0f7c6ba85951e2a0dc44998467049e109c82983ab007903ae60d85b3052a049407580e701c204ac8a38bf515ce0cbc54b8a9b153a263c6b88a2b11d60d1419f8883228a21bc1e783ef1e0e075a197c32718362b9c6dc8c6707be0be41b886b1049e289c01e898f1ae200b419f888313fe2f241e7846902090a5649289291a4e289c7378c670651054e0648757013e012c0a98bdf052a16f44298d58852b0054632815317be03245e38055188a027c5c888c51872451c5fa832705ce0b944198c1b276616cc14a8a311472349c5158c6712e60ca6358911b05f10b9e6548692852b2b9c02a8c45013e2e4406488c51872012c0a98bdf002a31941728bc7283646947ad93b3183616cc2e98561052a0b9c693914717ea0c9c41988a112e60ca402c8057165632a462b432992e6228463382f90d62289c4c78e9306820f3c47e8b2b139a1ecc78d42f98a260732173ca2313161ac488d8e9306820d1429b83cf017e472c47c844516d61be214ac5b3106621a4436886f11c20a5437c86f5088a13bc8e585450a6e356c48c4295946228e46938d751456319c358911b039b2414aa641618d8a39220a9c34b02530324462809f002a04442de832e823b012c4898ee10d7239e2064c11d019204a408e875b013e173c1c58884823b2eb400a8055188a3194627811d259e0d8462e830700421d0c3638eed013e2e4457381cd233a40d40b08c1b16be40b455f87112aba146c54e84eb1266004c2d9853d13d22414468815303aa390a0e6cc65189e4b3c1b08c5d060e1d0c7768ca31cc62a645358b2916d2034478c8849120a1ebc8b94161802a319402a85d3013e2eb462e830729f2012c08e92cf188a313c3a18eed08ce168c32588a115323aec78c884927e214dc642413b830a04e629e805b13e1047608e8129802a232208ec01500aa3bb408e801500aa563c2228623283650cc76993b481bf40c4636864b08ce55b4450409f80aa005404f838901be04d4193812902722324776870b0f46259209cc09f0ec61cf209ac05528360054a1988c51ef904a602a8c451eb62f1c06f809f07121cf42eb8561025240c46368107204614bc1b681cd00f904a600a8021189e2eb460d8055188a00546328ae70ec631748168c27152d037e6e8809e8193015400a8c6517322df4218409f8192027c02a801518ca1d8ca7c40c98eb6027e5ef8bad0bae015462280151dfe202c1b98bc7013e306c0648101189d032618a80c8813f2f7c77f8bc7062a01542eb8373002a202c5d68c45013e313c064cd171971027e77f85d7002a31945ef805528360dcc04f8c5d118a052c5fa8bad10162f1c18a8c39019230ac317858b2766546c06f86930af6202465d80e1131a034c40140df9dc61ef40188250819305849378a37189e4e541178ee2813f162c5ef8bc7062a01546228f5b283600544058c65175a2b9c41983072286232494c87df19de0f3c064802116be4b3c97c8557193a49bc4048a97152a2a6411886cb01e6266c04f8ebb11a21f945568f1881931b84ac78623005a4e4c4a684371ed5028e00a8c650192)) (q (ReplayFast.packedGroup 6 0x2f442a88bdb0e9204642ee8307071a03241e683cf07960d1471f8c8907a238ec37c86cb0d790f465e88bcd00423bc45ef88bf17b62f4c0898a311472349c69e8dd31dfa04045e743cb9c7e0c6419c8c890aea34dc7c640c997622e5c5e68bdf117e04c45ea821f022638fc5f08437111215445ed802117a6383c19f83190796374cb0687170dc21d6c2ec80c908fa2f3a1e5c749043e154454b8a95146a475c76189c71c761ec40a0437d979a00840a18c7f1de22e5c5d8837317be044c4c58d2706f90e365d88bcb19e6486c799414380420f945d8412f97be050c1e5812e828718b4216412f97622e5c45f88b517c22f5421b8bdb086204bc3f287ef17ae1b8439c81c10f3504be2eb88bf17622e5c45a8be117aa10dc2188bd117b61d2410f8373025e0f0444c814316aa2a5c4c791d70bc20cfa0a1c899078222fc5ed8b970e922ec410f88b517c223041b990cf23e602f4222833f23ae26444dc8a97197a359c8718143010904be2eb88b517c2230463f8bd117622e5c45f8bd5086e2f6c3a4821f17a60dcc44d8cb3094608ac1e8812f17ae374c1c686c7152a021471682930626361c208412f8dc204ba1e8c5d7116a2f844608c7f17a22ec45cb88bf17aa10dc5ed874905760c1c5e783d1157e1b840a5853710ea02147b8898c886f2f6c5ec816d26c510c62eb840a8797175c24085d7116a2f8c1e5442d8bae160c007837300d222c420583c1052e034c551921b133e092c6d08e0e87cb044c007824d17c209945e543d1917e2f6c0108bd3116a2f845d88b97224e02141e888f701250f465e78bd717b62e5c3a38be10fde2aec6e98b07152e1e8c1e58bd5043e148c61343cb805634442308526871b22fc5ed88b51762449c5f0437d97a22f4c44e88bf17b6374c4c88d671b3e26dc87180850eb632f438b888902320df45e68551026217745ea8fc1210203245ec822f1a022f3a1becbd117a6227445f8bdb1ba6050c31c8bd4828722fc5ed830717a22f4c44e8dd311121d247e0908104e62f6411780450dc2050c39c87e506210db625b813e86cf1754276435f911a25f458b434d9a9a5642197c113180e15440ad424184820fa41a941ab883a06ac21240238046009c139432996d64ffa173c315231d0b962c380bd0c910a9625886170be10a5618d8158851734147a6426983aa0fc4abe422381a22da4482421d91ae277a109c029004a15d20e3cbf1077905862b093910d52335429b8dff20c5054e1458c10828f490c6f34135904620949a4803d0e6a3c2c30185aa8253101c08dc48506ce16aa051c5af20c632647d991ea813302940be8158811b35f458740619a4e270490e4055896e12c413e8c408043230400ac099118a028c5c880550042018400a864b20e64eca02ac061011a0404a28402181462e442ee801518ca30e404c808d00c22f1c38b876306be30240898055188a046c60d826517ea09340108a750191046e0518b91002a319404c808d00c22f1c1af811300aa2e4c207939521362f7a064c5af022203245708c670996360c28e89068147005461c808d178e3024051802114ea367480a4061813223145e3808d181204a442a8c1b0c8e005461c8d9d14ea00842a88055188a313c36380990ec60d7c0898c65175a3d6c3a289a1089204d40a58bf51256044408d8bdf00c236e41c4832724d504d661c8c0902262b9c5c891a10196353c4f98a1d19e235b42368e5504b904a65d68bc7011a191c00a8c391b3a29d460480210aa201546228c4f0d8e0d7c0898c651efa04a44be8d4f1eea2a5c5c88c57114a202c1c48eb0825301546228bc7043e313c3a2808d0c8e005461c8d9d14ea3024010855106be044c6328ae7025227cc4fc8d2719e2270465e9295114a17d487a81b108920972094c0990ec602348d083152c522f7a04cc01511920264046868f011a00545e38055188a3d6c62e8e9f175a302404c86550042154434a835f022631945738c4f1dda047c5198e1b071a0cac71d84490d7a280a08fc6c7147e29a454a82a52a96228433389051e320c1c4f48fc48133023404c824d002a044ca19411b953628ac54b808d1812044c06486ad0bba0f2c5c84111940235c46978a971c8215c4224851881932a5c2b38a9a813300546328b5f18360234604811300aa31145738099152e2a540648a350222313c5d68f5b178e045e87a85691405044600a8c6516be306c04c8a97011a302406485b117220d245e3875b002a3194046945118ba0d7c604811300aa31145738bad086250cc7ad8c7307021b845ef908107120c9c117821c813300540108c65011a0d7c02a8d8322062b844528bdf17ea1f94776831f07be0c9cb06875b0dc2047c9238477108a02646a2816b0771032662e801500aa319454b8a991ae23aec5e480c90fea143c5d68e9f2031032602a8c45011a044c6048c1b002a008454b8df702220d7ca288c6516be03ac6b88bc908ce2a6475d8a3518ba2b9c06488fb0f620c1408b8c4f0eb6046c23889d313d2047c4238ab50a79047e3f28da5063d046e51a808d1812044c02a811b1889032602a8c45011a044c6048c1b002a008454b8df702220d7ca288c6516be03ac6b88bc915323aec51a8c5d13aa03243d8811708e2046e22486cb1d3e1bca08bcc5d18ca2b9caed82231c55044622586171c8103ae54a89c7152e) (ReplayFast.packedGroup 6 0x17f2181cbbd187e2e8c96583810e8e0c0c6ea856e88771a3c0b588b50b8e008412694db1c924d8437584730d2210ec6368525093d05ae2e3868f049a392455186e729b6043466884790c06021c1fe816b21f1180e01088b50d211806373878f01020ef22f0cb690169168600a8021012615842d08d490eb61a3c7d38015117e0c7c010804b0bba1efc0b0c6110ac24e440898ae1152e2a6c6fb8d711456390422281608bbb30d46178bbb18664d8c5d045a1917e04c22cec015117e0c7c010855118622efc62486510c2245e45c492a7002a22fc6258ee71879110618b815512fa573221fcad30e862a7a162c0690126155c2c58a51138e4e9445f831f0d260084162806310f20bd4150877d1fc21e9c3c387a90bf617c40c088f91b16110421f86a325961a945d144418e8e17fa21fceb908da3c0c14082d502b2325c74b90d4858b01a404985570b164e9445f831f0d2600844f2831506320c6c45a857b1f4e205c54b8d71058a16b4009859508d6121c46983ef05fe247c20e838301ed0b162c5806900421a4c0498557274a279418a8317030e22d47d388bf0af6205c54b8e6306320c4c528831f088210fc20e82c507be0f5478983b9032a226a21fc69306e60e0444287412aba1c8c09082d5174633845d342c58d2601a40498557274a279418a80c9062e061c45a857b0b1600847d388bf102e2a5c731831908820b1420e843f07de121c5428c2f151a19645ff458983b20fc420f42c5916a15ec9d288bf063e1a4c0348327088210741ef83ef085a121c162837088830bfc1838487150a2e8a21fd3a500d2008445a8fa7117e1a4c2bd8817152a294454c8ebb02ea0c9c12d8e19038e4c2c10283a506d222041c485891361071e45f831f0d2601a4193889b0f46071c13a877f18a6312493a8ba6838f071c1db425b90ea10ec0d3c581031a161a0bac069004222d47d388bf0d2615ec40b8a9b14562a6475d8a9514a2271c54b8a350d16209c049831f064e183c44c864102ee21d4375843f088205d473481630a1614d429b85d315d61cf407f874110822124af6845115824b2c2ab86af20be21e42fa8aa9034e096a0bac093028a05d42fa89af0aae09d460b8c1519c230422c4d29b24f638622bfcc0b06ea109468983cd199915ee0328c628adf12dc2588c408acf32cc048452d8422441a208cf430f3e1e6c208852d1685156e3f691cc8317446c35688f9031615361e783428a8b0f04985842509ba077447c409d91f60272291c6e9251d121e599831b090d0d8e1938e4919521b9437183ab021a4cb41b84137820e0c9c81885ab09061cb481183711e2a04dc1b1816b1ea514762dd8d7e8a33038470944e789ce113228bc6dd1c51144e0e995bc843b087425c44ed8da21c7446888410a7623e2256c89b13ea0a4c65944a38636235a247c48f2b0d127657b928c8933175404841778c8205da049c093185111a623481a884b705ec60540918122096a24ac0d3071d124610f9080890f156c4f24481a9a60dc2039c299052628a401e84c3257e01ca234c8df129510de0798b3288630fac587442d876e0efc1ea81c287cb261418443d185fe05ca107c32d041d0f2e00a8c6086fb444c38d83bc852f1d5436c84610b11096e2c0858308ba0354036412f8c5a04bc4c684ac82e701e49b940dd97ba03265ef829702e62f5c5cb837d17aa2f7c45f8bdb00422f4c44e80dd17a2374c54b8e632a962a744758a9b145631fc12d80c916f62aec1e5860f19660a9c988901f1f0e0fc417d83cf17610f2e0b98bdf117e2f6c0108bd3113a03745e88dd3153a23ac54c8ebb17ae1fbc5cb837d17aa1d140648b7b1c2e38c480f40dd82e62f5c5ef88bf17b61fbc1be8bd504b62e5c06485d31c0e2ec41c591b1110a1e8c06e437d86fa2f7a1c6c38b15990df612d80c90096008445f850084b7096c5ef82bb917e2d8212dc25b17a90a5e45a8be084b703246e0817317ae1b1c5cb8bcd17be22fc5ed874716f600845e985b50c8e3bc45e8855115762ec4ada821f0eb905ce5f180c9092a0084248859d04b605cc5e78bcd17a603245bd8297049a2ec47788f82852f2f845cb80c916f62f2c4458cf327523de212dc0c903430e2c57e412f8c5a1a5c44b829681932ec4097887f01922b3409781a117bd04be06485d7025e22120d0c87f172e2f5410f82bb117e2f6c18388b517c223045e991c90192175c7628bd70fde46c43d180451ba62cb404940458d8e1fbc3a48a97153228d41a48e631d761be41398a85109211140228f1c819306845ea8bcd17be22fc5ed802117a6044c55d88b517c203245eb864715021fbc3638bd11de231fc2a888891ba62a5c54a8a99153a2e5c51a8df71cc641e44e38ebb11d60c1c81a8fc9233e1be42ba8dbd150a17d42f8905f10921ec4052825b0a1e10bc6ea8aee8193032476241a1a07e03265ef88b50191050e22584491466280c19586bc81932f340a18bd10aa200847788bdf117e2f6c5cb830717620dcc5e9811302322aec5f08c7f111217740988bd5043e1d241c6837d072238fc06483cd079e0f2c1a283d10ad2112c47c81a11b16258c4b489c7145645fc215815887a32f7c45f814302622f541f286cd17b62e5c5d8821f0e920f449ff43e586e62ec45f08b97179a2f7c45f8021028631fc0988bd5043e0df40898abb1de2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263471c894c84b7083c0368457038a47ca116c0b11eda1b9c2639508845721cc4c684392901083e00985bd03f200ec1e9801480770a4c1db83bb10e62634a408c91087a00ea0fcc5bd0122004c3c5931d077607240338ab90a0904be2298b008123004c784812f052607e42e9809083f304bc14981c483c7155c96b8598838b32cc00a413d91360052016c299052600b4aac92f3007a14ac8738d5d076a3db2097c0131e1204bc09e8873219a263209ecf6d02e20efa097c0131e1204bc09e8f6d01620efa09ec13d025e004c439898d0f4210e42c085d724f6444c63e413d825e004c55c813d038a07265768014838b3c244fa879b261621cc37380b1190104be82b812f027b141c27c879c825f004c82b8ab900da04bc4a692e103f22c842c385850b9e1912097c01300da21cc7aa80148027023c00983b1076607147b68aa302e202c4040813d20ae005445a8aed0c7e29e41374013954604bc04781c91eda1b9c1d78013081a04f43d08439087a13348f9931503c61ad4348401383923db41d783a306261b9c097809307be023c0648015117e230445a8fa700ca29e444488a5152a271c11580130c1e22549eb879b0f3e20bc254843d0be2155c66c8c0f06ea28dc11784088027230445a8065011e22244528a9b14562a544e38a971336263c7b683130dce109c064839100f63f1c03381a30e0e02f46e082e31aee1f641078a8715e20d14159822d0f421f9400985ad0acd004e0098cd4845b12a421c85f10b02155c2d68cd4845706fc77a85d703c9083e0bc81a30e0e02f46e08d770fb252dc1aa8a870c262bc40088345056623f446b80f301ca2e020f1c403080200320e4c12f07be26344a681c90f2e0ef40f180150782253437086c51352024c04780c9117e230445a930b1132019427b817b11124ec42c38dc106f20b8c54b80bd150e263c8ac41e3931a25340e48797077a0054985889909ee47ca0e4c17503c625344c6808f14f2005497a8cb3041e00f40e4945d01aa2bb403d83a50f39083e1758e6915ca1e720f1c94d0dc2023c09e8403297a071e45f8014838716f4728413d903e48fa097caa3025e0052047c08f027a070c769862d0029070e09e8069002904f609e8175916a005209ec08f064e00540e1887502ea2df4371813d02f6071c88981e311360ef41dc82bf2471078e00a808f0386078c1e9856683c7174c04741c7a0ae023a0bdc5d718b104f600a808f0c82183c010820f1f4e22fc0e3817516fa0c7c19381c310ea1b8c049806511121efc2ab8ae1152a271c2fa81450876078c0bd838929ca034c2eb813c82f7005445f81c7011e05d45be831f041e1efc01085dd19660a9c307806501260e440bd8c830025083e0478327038621d40ba86e316fa00842de820e82f70e440328015117e071c047817516fa0c7c0bd80210bba0c9c0e188750dc616b42d987bf041f043467685a726c244aa0bdcb77162a2e2c10a8b86802719442ab888915c22a6c4e285f10bea28ac54b89290026049c35686a902f63f3c26f8d8b11f105d600a80210386071c047832710ea22fc2e9822b0ace019c10786eb04b62bac4a78174841f0f4c3e482930592361c18741c7802a023c19388750db202b456685d30ec20e7a0e1c3271992546c1e3808f064e00540bb88bf004201940498391041e0c7c2ee8651038630f40e38ba4841f083c4c08fcd0459071e00a88bf18960c7c10a8c4883870f1c00a80650126222445f849f038e260410781c3152a28cc54c8ebb14a2271c18181e90042023c2b08473172a2ea42ff8ba315662e843f7832b174e1e9475781cb0ab60db4232420f8dd2083a0e3ca991d762a54528808f064e05dc44d81c70f921ba4116820e83870c9c1ea83a703860dc224fd60d102d11ce1e384730dd23e544c0820e88e7005445f8021012601944448327063e205c2ee8a9515322a745288ebb11d6071c1e08473077e0f7c8d58f690702409458a4473864e231a0e3d3a5011e0c9c0bb88bf11363c4c0e343c7864e2bd2181c015117e2c245f48c3d0e8e2e8a109c3271eda2a8c086416b90c2018c2f841618a6a00f2047c015117e00840b0808f02d622d401585dc82d7058445f8021011e05ac15d8fd882d705ac0b08213117e00840478693049a024c0898611060622d40328fa71142167424f811908e60f1caf6449f953628ac308806502264e4466a847380561ca432c8bbc8877022404381628607058412688b50b420192109c24d102a008445f8093180a2c545e18c350dde28320b0c24d02d6205401088bf0126224c1818b7d2c5222d40328fa702c2301458a8bc3186a448460b416180964e4421d8161158630045fc8213152e40b20b0c61102c243143f7906882c322244508daf02c110ee4448c2f17762ff45678ecb174230c48278cc51406047a0b0c1610c223352216d04f0fde342c602428b85164972181c75b049a05ac40a80210126392437486e7116a21fc0328fa704120c0c07094e507be4e446f78c0f17f22cfc2e14207840e3012181c24d064e10b4525829904a5084e5cd8bb517fe2fe410f8c2682d722d419e858b004222fc126809302261a3c0b58693011e4e9445a80650bba194421d81e91fb218442ce855111422a5c54a8a99153a37dc731897d138e3aec47582131a1645fc2f880ab06062c246df8515085e) (ReplayFast.packedGroup 6 0x19434988bf063e01a404980210bba19444508a9d11d60f041ee803101fe3bfc1b983ed083a4b2c183808b8f4a2e9a040c08101130a5c0164081838e005445a8080810f0c5462f4081801a0054034809300ba0c7c010802d0d26023c064839100ca3e9c4508a951532271c75d81a101fe1efcaf4855707da020c04086bb0541020e2f8806300f9020602e808f0042003400a80691f4e1a4c18f806511422a6475d8a970126032430787bf0062155c07f95e9062a25f436283ed00ca003418f802d0d26023c0648afd0eb60dcc6b7822f1e221cec78b8477010e1f6c4c6817b17660bba02ec02d011e04040d04031811e03246e088b500ca003445f831f00d21a4c1888a97133635dc543831523fa2a744758a9514a235c44c7809305c6054c0188557159225f43648b8a80630c5480b8c15182e2e046708ea307da492467d922505aa32da016c015116a004e0098015117e023c0648065001a0c7c12680930aa2044c349839107da228c54b802d0c22194403e8b95005646aa016c24d002a22fc0108df7040e28d4006813108a1004e0068015117e05d418f802b1fb10036010801500260934049802d116a0194444808f01920174551800d117e020c0448a970116253404880310101024612688bf1336024c0328889011e03241c880330126044c03e92930aa245c48ad408b9336024c44481130d8a1b84019831512fa154493e915a811334fc45086e100621f94048894c8107138c551802d001a22fc009824d0126023c06482fd0ca22eec5d083c918621b84018894d010309442418be710fa176202ec02d0b16003445f8013049a024c04780c90c1e226c1e083d5261622d426e806511120fb402e88a511461f9433d86e110ea0ea4970405d87da044c54b8a9d131e266c475805d17fa2eec5678b5d1a56186418a8375249211a420f405d953a23ac54b899b131e0fb408986150c222b0c5da836f062a0dd49248ceb0686162447d891f223900b600688bf00260934049808f019200b402e860f11360f0445a806511120fb46c18f41153a23ac74c841d060e2e843088b9a80bb22d402e802d0026093440a80930226023c064839100ca01f6444831506ea360c404892b1cd62a5c54a88e303ea263c4e385f50be2029c0d7843311ae24d404c854d02b101760168013049a205445f809302261d9c04780c907222ed45db8bbb178616bc45a80650326222476c828b1bde0d9454a8a9b01d603cc21489c714562782016c013049a129a00dc7170126044c032805d11123e1454a8d3e801b2a8c5728aed003605e43e087a3117e004c1268093011e032445a80651112049c189898d005a0034045807d022a11fc33383f7245e34fc2e38a97152a2a6454e85a71336271c75d88eb01c202041b7402d824e263421383130026093404988b500ca222404780c915da05e43e08ae50f4622fc3f2878b011208cc0979073297a020c016866708ce228454b8a9515322a746fb8e63138e3aec47582070102458c5ff412f811e004c12688bf116a049c4c6842706262a8c5728aed0036017423b875b0bb1022618980890a6614c440d802d00b9049e5518ae515da21d400dc8730c01003657681790f821e8c551801300360a6400681a5129a045645a88bf049a023c03e88750626020c048c483245d020e04980651112032408980830ca219ec79f8f37186215441f686c722ed020e04988890192044c69f8a97152a2a6454e8a351bee266c4e38ebb11d6081c0408ac317fa2ed45ff8c0106ea09043a1832b085a0bec42040819bee081c4c78a3501262224089855112fa56cc0408c3d15ae31cc5d240818126222408986d3087e1b1c6178a8d07da20241ba8e6b0bea4924053871909d901f621380650126044c064807d00ba0c549328bb5176e2eec5df8729178501f623b922e80bb3e9c40a809300ca22240648ccb1a7e4e446e08a971bee24a44cd8d711562049c60991fd0b32432457d401b8026093404988b500ca222404780c9112a2bb45728aa3117e427411987a1095210f443a801b07760514a1b88151f4e17ec4e38a951b05006e189824d01260194444808f01920ec402e8087037e020c0d1801b245e332a02ec3130126019444480c900fa1cfc0168ccb03ca006c0d1402d8b4616ac2e58dd6802702440098aa300ba00b44c6894d010205c43c983b7022a0084097863f002904be9858644822b2a8c02e802d0162415a016c05d00263db437383b5022a1e7c21c802d15724442016c05d1eda0ed437381150f3e10e426384a9154600b40a28021034e024c09780910fca183c32288b500ca3e9c44485f72402228208ac05d1eda0ed400981151572072208ac05d08a6161c2c0819103190176048801304de04543c583bb058e0174572813d08ae116c42687e2827b161c2c0819d03190456009809104de3db408a819b033e161c09e8014833f115c115806c8337004c048826f022a49ec2eb819b002900b60168c908337324c09ec89919660a4c1dd4115822a06740cf813c822b004c048826f022a10e43ca8ab90b0d04560ba812f011e004c048826f0dce070c2eb81150b9e2a8c3cf802d1eda0ea4a61868b027a15e40cd81f3039e14c400641c380ce07142c1412f8122004c55181c3025e0204137412f8b7a04ba0e1c1f915460244009820f00da070c116825b04df)) (q (ReplayFast.packedGroup 6 0x74c9904033863615ba016c1031a4100ae3cd80730f31008644485fa802b00345718bf318aa055c0a7856e80270c748e38e12801b0134006802d243603240e38013010a05d40328cf30102222c00a80910f0217fc07f86ab1a320dec183809f224e2a6454e81b5156e2ef475d88eb0e92479c0c283c505f64a2c6584015801a02140ba8065111600ac01681c7002a0a5c01940158056013401681c700420034042801500d2024c0418a6280d3092c0344083801a02141e1802d01923a640ba808100c62184032888b009a33cc90d80130ca2152c51b8809224e0e6c54b8a95153a238c0538b9d02aa35c44d289c711d60e642f88deb24aa07c43518b1909f900ae089802a81030084040404d82ea00b40e38021001a0214032814b009a1d6c3b085410d8101360068085004200b4032814b009a071c6ac88c907160cf407f81010a8101360068021010a044c0a5402d80420034042802d0ac2044c0ba814a805b020c016804d0d1e3002026c083009a022c026802d22bd0136016800d00ca0224a62804d038e008400693c51372263c02585011a85022604181c7081e0472016c089005a0052026c08300421cf402684931d0d00b604180ad010616f445a8083038e004c010800d010a0194445814b0d8217fc1eb87ef005a228c5de8a9d01be410a044c1c7001a05d46674083802a22d40108083011102de44583e72019020e0ba80b70106071c07f873d0bae0084006808500ca052c46492a7001a021444581c700420f9c9d88a991d762a544e38a971cc6263c031874100261e042ff8d430d560c1c89387ef10862adc5de905f0a3640d43d187b101fa2cb404940fd96de006a041c04b016e05d40418091801a01940098091010902de0ba8065002600340428d49052e02460488bb717022e748a38c10812300340428065111600840e380130d56052c2ff83d70d82449c45293a916f1003e0078092811f02dc40f403183ba144200dcd250c2617da009c0210026071c61a8ba1001a02145dd817500ca00b461c814b224e30c408982f501fa01a47d34013802a004c01081c7186a2e84006808500622eea009c01b023200845dd8ba1038e30d400680850026019487189b9131e2be44c18015015a30ba009c013003604641c5808b828e04d409488b280270084a67802102ea019400680851742004c4dc90e31775004e010800d010a2e840098c2f131e2be45dd401382ea0194010808b181e003404283e71116006c5d08387159e1bb40098c31038e30d482793b1060e1d1c54b8a99153a398c75d88eb24ea212421181851c0613ac0ea83930d9e557425040138042533c6a981751066004a045cf3d004230bc006808502ea01941f3801b17420e1c9648bbb05ea0f0c10f9319060e533a00dc015116a008400d80898226020600682ae803700845d08015117e2c5400680851776006c018cc3109c600b687187ef2839006e006808500422eec1e18b851742005445f8b150036032401582f50ea6122c45a8c7b2016479a015c021002a003404288b50295006e2eb800d010a0e246a988b505ea052a00bc6cf03be16cc32683c3203e005c4dc89bb137a35c47318ebb1456146c274923322360eb2009c5d3005500360ba8013038e003418f8081005a006c76a86ed011e00c434980c91612008404493f100d2024c3df8ac10aae0c5443c8d4b01162ea2044c02d00362c24006831f01023b5404780310d26032434c8089182e1bfc5d48b1527de39b42d980ed001e024c8048a4481130054006801b010200c404780c905462e745598ba70ac21bb4349806901262e542ff8557062a0dda040c081005a006c0068c49038e312c04780c907da462c5d240838ba61d8411b401b803602060ba857a803700b40478031001a1a4c064889d07da005401088bf00d24ec47d38a971bee266c6b88081102a304c68380831996006c8be8f2c810700540068069117e00b404780c9062a331a040c031005a00343498021011e03241f68015117e4ec454b8e6300d23d0418f851f011e032400a8021011200c4016800d0d260fb445f93b1152a271c034889d1f4e024c1c885570106183c040802d227a30f2040c391011e03240068693002a01a4049802d006200841f688bf27622a544e3889d1f4e155c04480830c1e0c5418f8081012244f461f40918d76056a044c00d00d222fc016808f198d02060068069117e00b40478cc70f46003403480930aae00c40168693011e03241f688bf27622a744758a95138e2a5c4cd8f41113a3e9c1c88a5d246a020c471860f11360f0489e82c48063071c04480210062003418f80150bba01a4049802d01021a4c04780c902ea019432880331d7a27ec40440898062003400a802d011e22d45414081804209340498113001a0c7c018802d0d26023c06480890aa2020400a4089980a30045cd8bff053a0a8a040c709116a09340498551005a00c4089800d274a1a4c04780c900ca00cc328892a80bb271c2b785f0806300c415d8014806300c400e86dd08b60fd2018c031131a3322018c0311cba1472018c031131a023c05d80d3071900c675280b10a3900b6044802d01021e8c0068693011e03241c88015004222fc034889b063e2b04049860f116a1774032865111422a544e3805d0f7e155c041402d8eb600340408089002a00b404780c9116a) (ReplayFast.packedGroup 6 0x1e9409e87a300a6020c7938a9515362a744e38a2b11d6073425583971b62027429f89e913da241450381490bea155c2db830907e206e407480dc8613221c3288f27152a271c09e83971b62027429f89e9120a05242fa8557025216b454e832706120f7c56f81b901c236621cbc1dd03b23332184c6511e4e2a544e38a971cc62a74443813d1b62027429f89e913a624141f88149037217dc2fa80e1096e155c23792611b29073609e860f0c2a226c48088fb078204544c48b0f07e207642c4842107020c22029c3cb011202142bd86510262221c3d687ab0f4a1e8c1cb83f703ba07341f8805313e202242bd853f1b61073604481dd0af6194409e88a7152a2a6c54e89c7145612ac35785ad039a02242bd8651034a05240dc85f501c2155c09485a5075e169a1fbc7a3072e194409e88fb161e0fc44538a9b14562dca1cbc651027a183c30a889b11f60f0458783f103b2229c1fa89be85a30f2c08e8015030e0224042857b0ca204c444387ad0f561e9409e87a30ffe0034400876b05a20e5c1fb85f70c1e1854452889b11f62a741e083f5161e23ac2c443f78112271c54a925d1b4604a41d080dc872f1dac2bd880101121944443813d07e22d9c47c861503ba17dc4e38a25152a0be435742d182621dac042857b100200343ff83cb002a061c0448651110e1eb43d587a5027a05141cb83df07e2069c5b38909022a0fd44c288f90c2a07741e7817d07ee17c45088a17131e23ac72782d087ef0c9c09e85571696392409481e9049a0dfa1cbc0890af619443d188a5152e2a5454d8a9d131e271c51588eb0ca204f408a83f519f60e5c47d8f690782226c3078b7287eb04541eec38102a50e5e328800319f623ec47e8b0f16960e5c2c443a1a68639221cbc1510be1005604480850af60fd4042857b07ce0e440448651079604c444387ad0f561b2409e87a3134a271c1d0839700c61dcc20083dd0bea005491d43dd8c1e179c44d83c107390e5e042857b07ce0224328813d02621eac3d683a114a2271c1c888870d921e1c141801b072e0f721d0c9c7134a194444387ff10021db43b583f70c2a23ec5878155004221bc1d0440190de17bc1d043f7910e1ffc400876b0bee05540a78ccc87bb15ec0c383e7110e1eb43d586c90dda022409e8115041e0c5c1ee83f7134a0e64a07876d0bca48ea1fbc57b030e0fd404443af890a0eba1eec3e7110e0f741faca950a950f7618b89a5138e0e64a078aff050615745b740858dda02141eb4015830e0c8c00a4147911a271c0a384b70be1051e4e389e522fe0c8c5b740c181820b1a08dc4071046051c08d43d7826204bc3d280fe84a3051c8cb88b3256e14a401e41c1838209443cd87a1003a1f1c29583a2878f044c14b820e876b184c1da428d801e1a1c0ff85bb080e159c45987c91bce3e8c14683a30dce1e6a1e2caa10e250ed630a8c0a828722347468dc3147e398c51989c714a229ac37a877d19c20acc82f8843096e2d140f68142861f0c5cb0a40398eb200e2166c84309d6212201ac64d0069050e166830e8223198408840298052050a001c31900050ece3a387108073424c01c402b8a4600aa152c88d0549025637180948763019c8c643af8bbe1a421d6c5df0c8500662ef80188753177c26c43a58bbe135a1d1c5df09a50e7e2ef84da8737177c34540938c16024a1c7c60501250e36303809282e305c4049438b8c66024a0b4c169012505be0b78092871318b4049437b898a024a1bcc63101250dde340809286eb19d4049436f8ce2024a1b6c66f01250d5e3148092869b189c049433d8c4a024a197c4cf01250cb633e809286571304049431f89a2024a188c4c90125028e371801d0906176201ac611014500960128034861f0aa427d41898d4e5192088c5570221050e43d81428047008c467400380060622181c96b05e90bf62e484f4816b222405a42f590f64662177c029191508563f4821485d722242f040eb8aa203aa111c889044503d607a843682cf0c9c0b342e38b9a18d2152c55105490b2601286bc8003000449940d191120342013c02719350b1e0148c88858b00a462341ef804e07ba15fc32716850aee43d8e3e856722343fd429b90f20caa0b5c85d02d501ce14d807282ef0cb40bb42af810a15ea151c60901250a863068092853b14c47ff883105e60dc2126c8730dca093c371824c85171b7436f810c84f704bc04181530e8e06fa137c88b1149096eac38ca6849b04341b8424b8786529a006c00d21d108de006834c8467003424a422d801a0cba115c00d2929083e00694ac840f003434141f9801a34c20f9c00d17ed079600683568083003402041d5801a2a2a0e4c00d2265071e006827a838b003465241c3801a522a0dfc00d111d06d6006906e834f003471e41a3801a453a0d0c00d2855067e006940883370034a654193801a34d20c8c00d27c506360068b1c82f700346ec4175801a0e3a0a9c00d175504f60068ae2826b00344654131801a3152097c00d18b504a60068c18824f0034634411d801a301a08ac00d178904060068b8e81ff003462140fd801a1d9206fc00d18d503264b98c67120902b6633878c813f3eb42ab80a921aa25fc4e285f4812311e423a84070ee102260068c36810b00345ba4083801a3132040ca351ca501a6229844280cb0034398404d85e2))) (q (q (ReplayFast.packedGroup 6 0x2944475818f06720cec19a80cd01960b242c4841d083e237c48088f9058e04045b3892312ea475c07b8ce90e8228843c38129096e12cc2178137072e020c92a8d94831f1bb40cf8561011204f40c7861d058e15cc09381d30106280c0a9418f8dda067c2ba86f107ba0bba0afc887027a3b5c4b98577114a10241268801072e194447c8d7d165e103406683cf02be063c4db424d910e3b5c40089730aee2c3a0f1c5ad2062049a082c57b0262069c082811507e20fbc1ef856110de0c4c4438089027a0c6418d824d024e041c811837102a60dcc117821f04e21ffc32d88a1152e2a546fb898f14a2078c1f6c6ed033e187406682ef0ae909c610f81190dda067c482804111de112402390931d0a020a126c3f107de09341cb890511fe2c3c47c8937165e562c06683cf1a5e37dc4858a2502be1944833424d910e1ffc32d88a1152e2a546fb8a512b16078e48088f912ea234414284b319b504161f883ef0ac221bc376819f110e022409e810103860454065831906360234597861d161e0b1c3ff865b1abe15ca046c3f107de45e408286510cb602340af410581960e0c0ef83f107de45e46f28a430cb627f408283cf122106c60e681870006158409880850af6221c3d687ab0d92022409e81b10106003421185550a9e04a40f183df034e0fb41f783f1064e10b408081c3022a077c12683830196249c54a8125252a09c407d442d820e408c1b88153022a0dcc1178745043e40bc94041e38006108c2a9855502621b2437680850af6067c0e681b1010600340f188870f5a04f45b68a97152a398c52881530e8a40d49408dbf11ae25c44ef91b719b614546f94423810a15ec0d880830dda0734001819f0262221c3d686c912fa2a5c5b6857b011204c4041800d0846196c32e86570d92221c376819f13ca28fc4be8a5303c60fb41f78b0f121225bc4eb842d050a07c4004846f1b2910b658789dd110e1b2466d8df3001210bc5b88d950e8a0482211c6ed033e3dd20f1c08903af19442a88f7483631bb40e68003026202141eb871703ae078c0e980890c2215442bd8651110e1eb409e81b113e634bc69389c1144a17c43b584b5114e0fbc25541b18c2215442bd86510dda067c44387ad0f561b2409e857112fa28448bf817d11be24dc0d84403a126040416dc0cb022906c62a8888712fa284454b85f122fe1dac0528159036222a20f1c0890c2215442bd86510dda067c2b088870f5a1b2409e8129024e348c0f1897d13ca25ec438945f14222a5c50089f30de217c48bf809f0ae21dac3b98d1b035e05f4454893d05b632da0ebc6ed0006067c2b08131010a15ec44387ad0f561b24044813d080604a40fc81270a9e25f45138a971cde419c0eb88a0880707340c3808508060f7c00d81a688071bb41eb8003010a15ec09887ad0f56022408a840313722a5c206424d9a5e367c126436982ea0da2207c3af07f6006a206c115110e04f44518577081220041cb88f907ea54fa204c88712e62d9c451440383a61eb43d5813d1bee263c01c8101049b032c376819f070641ac738801111f21bc45988572826f04dc1d783fb102609349234401931e1bb40cf91c912fa158c0088b3083a715840e943f78112040476e80e11df50fce1fa82f4875f0ddc196803c870b15443088a2d1ced0d1e4c582d086130dcc1c2902302010b4657c8152852b087c0a9424b81ba0fcc1c8824b1ef1074e01c81c2839b1bb40428003033e052a00ac3170229000e37683cb023a02141eb87a3000600540c386ed0373083c0a5417f934a068200ac38911360f049858015006604020bbc6e50dc6034a087c11501ba08ac18a8af0806717546c840158af600541ef8033034d03a61c481ff064e022409881291b2e03a40414033864e04641c4808903fe04a401980e99c921b94371817100a70dfc0e9838c806704c444386c9010600346cb8a9514a21f4422e84a90b0e1e1c8898e9a803739241b186e5049a1b8c196817102c5005608a8089026215ec443900d03fe04a2001c3cb023a04c4042857b110e1eb43d587a5011204f43d18651002a061c1688053059601dc1f788a7152e2a5454d8a9d1336271c51588eb01d2006c01e80030232077c7c386ad0b5a063404e81ff2616226c0bb817f021e4d842d240038af619441f788a7152a271c0748a9d11d6294454b8131110e05ac098813d0005006e044857b0ca20fbc4538a95138e05ac54e88eb153628ac5288a971336061c08e8887027a06e4001c11507ba263c364800319f6237c47e8937169600cc00d41b980ee022409e811903be3e1c35685370b5a06340ff809d08f24c2c44d8177037205fe06e8dc1083e108c0bf8a6f1e8906e62d3810d00963c02074c57b0ca20fbc4538a9514a2271c54b8131110e1bb409e861511be23f408a820f126e1854364801b0bc639ec019c03312f9006e03a878704fe2d2c00d829512f9014e16886ed0796047400a8089010a15ec3288131110e1eb43d586c9027a1e8c02984b511422a5c54a898f14a21e1c074860f0c2a226c46f890107820454107891b12ea0a14002831903da0d041a38383019d03a60c38131096a142c328888711422a544e38a510be217dc3c38557028a09d409481ff26160e941de806990e6263423a806880a70b4400a8187011202142bd8651079604c444387ad0f56) (ReplayFast.packedGroup 6 0xc6418d818701ba0714025860f031e059c041819f0256192c32881370719067e1e0819e82cf000c07f8297011904ae1c387f91e4e55f41348a97152a2a741f78929131e29444759287084a04ac06388fd11f2235c4b68905050a12cc3c3412b8256098c19f404b82620224434886f00ba04040ef80150af60234431814b030e071408a831501ba012c0a9800301fe04f40b38537052e04d40418833041206dc2d68d0884130f341e7824c836f0e1c0ef957d04d20fbc1048a23136a1ab494381b713ce1eda104cd2705f1059e0a5818702ea040404481df0af6022414b800d1b6207e40b38e48838b1e8c26e84eb09e213941e5930b11360e2432886af122a17c2046c05d0202054c1c380150112077c4318003026204740e181150296032c0af808d09d613c427788d882bf0ad415b92871b420cfa046c135106615ec044831b10de218c09e824d0c3a02340af4015802a07120b3c28b0411005600a805d0626000c07f8115062e061c72483ff051601360ba836a802b003c02e810110c6000c07f808903f2063400a811d05b60e1200ac3cb0626005408a831501ba3ee46648167009a094a0b3c3ff02ce0dc41ea88991fda453202ec00301fe017408e81c504aa096c189801507fe21d436c86dd0dbe53941b8825305e2144a12dc3130b7e3a1c81981070a5e04546f38407062e0dc40c382e907962cf4724930b08c6149a12ac05d023a000c07f807f8f460d9c09a4015802a061a02ec00301fe158403f8127012e017403281c581ba0c5408a4065811215840938107022a054c041831302620c5c1c0818707960ffc45b8371025e08bc3a383070fce09ec0328a47137229ac46a884904da1a9c19b842480bb15ec3d1800301fe01fc2d68561024e025c006808310da0c4c4318869026201740e6864b11422a5c73181c5044e561c12d846708f2365412a80dd053b08e40a9425586e2052c56f8186844f025c04186dd08aa11d43868c6d02a61d0473680dc838b049c04b822f038a3654233825b0dba11543808442839b40c42d28903091d071611787411c22095432581e280bb15ec3d1800301fe01fc2b08127012e020c09886df00ba08bc0fe870f0e261d042468e110c96071202ec00301fe1e8c03f8561024e025c0e68083026201743af813480bb1b7c0f4857b10de0c4c4318869011204f4113870d08be01b408a814b02f20c5418d818701ba041c1b883df28b22db4646832d152a192c308805c839b15ec03f8561024e0c4c00180ff02621e8c15387a9025e07347dc808316da2a744758e0306e608ac0838cc9246107363af857b024e16b41ef83e7034e061c083909306e235cc38a81e318da4f4c9b0829d09124764129407f90da0c4c434800301fe0224098813d0f46073416e857b079601fc30784f10c22187444d8fb9026a020c0068833049a0ac41ef83e7034e061c0838e4927a60dc436e825305d205c41df42b1855a0f045b68a95153a269452888eb0f0e380c2548373012605141ce8187074e408c115407f80060f2c16e857b039a0c4c07f808902621e8c20f82ef054e0ac415a82ad0f5204bc03f842113e6349c5b68fb9010510863d4812f10de218c3d1856d088a3aac431886f0ae2020c5b68a9d11d6380c19a811480ff15ec437886d0626218c434813107be069c1f783f12046041c1b9815306e204541178d7306320c6c89a8083001a10844f989610ada01fc13644219a4e33c452792951b2a1e1c2178040883f21bc436831310c621a400180ff0262137427284ef0ada27cc6938a4f1f72020c0068b6d1d521e1c1ef8187081309d498583b685df15ec04482ef036204f43db824d14b6297c0ee840913de2a6c5158b8c82bf15ec4378089027a0c5c18d81351066057c1268a971bee562a177c57b011204f41f383ef07e204540d8831b063221bc43688690f6e093452d958b12da23445b3890513e60a142598a4f0f0d0b76044800f0c220734437831310c621a409883cb022a0c5c18a83190636061c06e83ff020e22dc128837102a604bc041822f0f521e9c3a3827b00ca28fc5088d2f2b1615c4012856c839b046408a8003079607e4094886f10c621a407f8089026204f43d190df039a27a4138812f116e15ec09182dd05de2a5c6b885950a1e14fa177c97318ce0be216ec31506360c5c0c388b70af602b40fc812910d20224354858f0c1e226c98582dd1ae22a5c450800d0db21f3216ec31b06320c54437813d0b2a166407b891f11a611ac041845f0d0902b6094886f10d2289c5118d711a4e35d426580ac824713ac27884ef05ba048c77e42718f521e9c47c41cd862a07e4094808921be0c6c18c83cb10de21a40018131027a23440e683cd05621ea40978271116e15ea138c271136a0bbc1f881d908410bbe48e80f716ce403c51042719a4e35d406441cd86360c640fc812910c6022409e81cd001e15ec0d8824d09d613c4845812305b9093602d8a610f6d0736437886310d218442b785f1142237dc6b889190ad906c64198134815b21bc434812903f202b42cc419f91360f2a0c7c5ad21b6070a09bd1130b0e116c0b886df1c91041643788690ca244144504085941605c2001c1b110de07340c38003026202142bd88870dda0f5c3d687ab0d92022409e8105022a0c5418c831b01ba057c54b8a95153a37dc4c78d711cc6)) (q (ReplayFast.packedGroup 6 0x4bc0b6919b0f521e9c6b78a97131e41dc83580c68293001c08e811301ba000c34a8131027a0f2c035812f117215ec0d3811523362a744758551111a2a543358a971336263c3d387a9062a47249498a5d13ca343c83582c904e223ec1a288d1129207bc12c80ef01ca06ea091c43d226d031e92b895480d70f2c4618002800f000c003804b8796230c1eb40078006351c1e5400382621e8c00180ff009615ec00780c701061b3c09b812f07961ea43f3800708c201ac06e812d0dba048c2ea8526825b118409780830e2607540a982111ac5048e04481010246183c31f869f02a604a4170851d07be0f840c391130cf1048e04481df027a226c49d83c1025207e42ab869f19fe363430a83eb07d20bea035c131002f118404186cf001e054c035812903f2155c00b85d50a4e161408a8713017a0e041088857001e434c3078875064e061c1e1830f067e05ac017c9c11315005e00781290aae07e404181530e8e1f9c367888d011204040c681df1d72119c2368017003a145c59c8229058612a444d860f02bd005e06d81010252020c0a987470fce003c09e93d30246161c08a81750c7e005c9188187005e0d62091c0db046653d2035c4610b764f4c580812302ea2bac03541238b763a1c23a880481d3226c0968586815f0f0c0c340278112003c30885510262020c09787e70d9e22342e48107002a192c6f380af080a054c08a87470b4e119c23a80910142036c11783090e4a28fc52383071b3e271c46a906b0be209b425b802680b739dc04440158b92041c0e68c8d015e20ac20388b2800f012c2bd8003002a003c098888d018e020c3678137025e1ea43d380e90b16022408e86110aa2044c3f380ff027a1e8c116897b12fe25f451f8a6913e6271452980070b5a070c02d85750246194c327814904e2033408a41498aa21f9c367888d1b16274c48281490bf212dc0b14149911a17ac8e98098824702f400786110aa2223409e85f122fe0514052817d0ade07a40e682270246561c05d898d030d016e0988083025e162c00385510d9e22344bf89c512f6262c30887e701fe04f4222856902ce17c48bf84b7096a113c4e489d113a6016c2378149029a1cac482823d0589059e2d68131010604bc3f3864b0d36073436f81d50e2604540a9827b1092084412f8344800f2234367855112fa294c4bf89c512f627cc30887e7027a517c2b880e30ca6193c0b38007001212dc21485f90f0e1cac0be82d5163d059e22789c913a6058e23781c71d19038e2a8888d0be245fc25b80e281d3022408e86110aa2044c041813d025207e40da812701d212fc508897b22fe27cc2b880e3889e05f4071415f8be22454356413780960aba091c00f0c221544446864b1bce45fc2f88dad0596055465b40e9824e517a063c00301fe012c2bd87a30796031c342875501d1046e08d825081d31b64007870f1f72036c100845b08b208a403383ad2665031e06e804b0af60f2c08a800301fe1b6400780890f460a5c3aa8685078e0474051870f088a154430882110ada27f44ca8e8b07820f0c44d805d030d012e025811481671b643a88cbb0e19028e0e18097024d012e44e804b02690176387870d1542140c44c83ad00ce065411482010779012e02e800301fe1d4436c8131002a012c0a980b3030e048c08e80c70aa225340518a8906ee2042063c0ff0ea21b640a98123018e192c544894c818f054c091811d0226022406389f3131604dc278861d01d104de07f811d0112379404b8100824704740898089025207e4093854f0246031c4f9898b2b1603a6419813d1d260932063c8871a4e25ec3b488a08167012c089826480bb0034041804b023a044c0988887002a000c07f808900ba061c046807f03ae0c9c7248ea50dba0a2c0b880b3071a02de19683af15be4d52059c08501663d9a03fc153113a03740d3807e810b0c9c7248ea5010a39a40b183af08f23dba059c3792615023609481f9126101fe11c80dd045635ba02ec04b022622740a5404b8006012c08080ff113a01fa025c11500ba02240ef83cb0262221c44e8015000603fc09e87a307060234059818700964a1c0748f6907be069c05b8327052e2a5c54a8a9d010600344c78a510d9e04ac12680c712220d0c0a2806327020efa095c4dd08124192074c3cb0166061c098800301fe0174046812f0112077c443813d0f4608240cf84eb19660e243288db1001a1b643a885c521ed012e05981870262000c07f83cb0f4626d469380b716da012a05bc89d011204c41ef81a7052e020c8c4838901d24c32059c131000603fc1e5808d025e0e0c04481df110e00543d1912f07ce0f0c05b89b7136a55f409489a51a4e020c1cc86d91ce61d443b6870d1aae229c22d84d503e5023644e81b080bb227409a8003002a04c44438115070613c404481df0796158407f813d0f4620cc104805d049a0ad4156928702be26e44db89b5017e263c4e38a511a4e0d047ce886100c625cc3c388010ffe2d9c50c86210ca2152c5a788a480bb04541c1860f0112077c08c8131110e22740bc81811136017498584631ce6161c041911324f64a6c059957d07be069c1df837f05d2064a02ec115030e44bc1f3817f136d012e14b8082802b000c07f808d02a600542bd808900ba04040ef886f10da218c4348131027a1e8c08a814b062a) (ReplayFast.packedGroup 6 0x4bc03880ba80a72a744758a9b145600640fc81290112045409e8561071200cc080818d07061a840ef80dd064e014c1ef8f6919f6034a027c131110e00640fc81290112045409e839118ce229445089731b060f7c0d387e5001a1ffc5878909064e392437186e51242014c05083ab0736155c06a8a01024616b40c68ef5006605dca72809503ae2b1424b804e8247461407080f706d604640ba40af88ba15240f380af0b0d03564e38e1b01aa2d3a06bd13b04be160a069c3cd01a500ce2ea80330b064c2c06b825280a704341c4812326160f5422e80330b0e444c94d805282470e241298169077104361c481350f76226c049930a80a34494028887481fb392437280fc803f007c0a940fd9c920d8c37183fb07fa043499885aa81ab12dc46940d38d5a446c0f940b18296061a049c311012601ee0dd816f101901c672486e50dc60c9c098888702ee1fac06a80b102020e540cf900d07be0dc4127837e809f0c9c72486e5075653941b8824f0e66058200cc8b9118601ec6a3820f032218dc2e6858108a611748b28d47009e4c2c0ce826901ae034c0bb8265047a01c400c854306de0e3c3618123026603f4252419d8b02114c22e819d222609920e7c6d91c9105de0bb8e4880e3226c03882be815f226c1ea930b222615f47f681651af6130c01e83fd039d01ee45c88c3015e18dc03d90cf03fe44ec49d80d708a6083c069826303e20642131c637219e44ec22980d301ae07fc03685d104d22bb437482910f3e1e6c84f83a306da3b841c694bd27a907c6036898d26160a3c00c83b706da29e426a838e80f703742bd812f022a01ec14b8083021f0f240a9407b83e203fc08a857b015e174431b8e590b0209a405e80d708a6061c03d82e301a6222c1e182bd0dd2043c9708263131507c608a80dd062a04a4097857b034e02bc2e8822b0c6e04c40b68887233635bc54b899b14ba03cc86d813100061aec443919b152a15645288a97027a03fc0e4918b19c225f416a81f10b2616446d384fe84d300cc205930c84c7349c3f28c76815f230c2e6822b0c6e03740d3857b020204bc08a80af025216e449d82632226083c4448269033a061c1e18ceb1ef241243258ee1010509a649d820f2276114c0ff826504d24d340c340af822a0c5408085cd0c6e38cc4cc899b1b3e2a5c8cd81311a8e459410780bd033a02bc1a14269861614848914265a616263411e91bd113506768898265033a0f4c94d856684cb01ec7ca80670acd097e889825e84c718dc2dc836d22260e3212fc09320b60e32129c253113500661478af3135e006212dc86910de17e212cc18707ce462c0a940d98d0e03647f78de726de569a12ac8e502a5094e1ca813484a3194c587424d87d210c2124c31d025e04c404183e10fce3bda11ec7dd0465050e9d2813d011203fc098800301061f9c0a1423380da32cc2c1819d1135089e3448de70d0e16ec7d18fe52936159a02ac88d0ece000c09e877d00aa1dfa0a3c3e7110e22a40a38a9504fa294467a420988a635a20f9c62111be286a0f7c32f071d075e27c83a8839b1b140bd879a838b1e143bf87ff097106ee0b481b71e5605c20dbc31f0dce1e620d8c8730dce05c41de417d853220843cd416ba98600f41ba838e80970cbc1d8804a81e31fdc07841678f320c4403640c3827a241402080c311f1057e36387ef1ff901ae36c8d568097012c197836f071d0076188838e800f05a40494003800601ac1eb83cb000e351c08e40078006001c03583cb026204bc0af816702d622e42bd801d15be05f40c3401d8f46000c003806b07ae0f2c098812f02be059c0b588b90af6209c04187e70d9e00741a6889b02fa061c98583d3110e117c2a3850909520dec0c98275078a1e1c36f8a5502922a644b34193864e0efc0b78171007a09241a7417d81061f9c367817c80bf3f5c08a401d8f46000c03583d7079604c409787a902be04a42a7816702d622e42bd80830fce1b3c2b08113027a19845708f75152e2a541898e63138e064c44d801d030e051c19283230c3209c446881c70a350076985845f0a8e14241cf801d0dba017a0c9c8870ac2044c09e860f0c76051c8bf8187028a05fe98583b882d71e8c003806b07ae1b64342845510ad059e03583d7000e05ac0bf86d902ce0e442b08181822606420bfc06b02d615ec0b6813102be04bc1eb83cb0006020c413817f110e150c094854f0302183c1a686b50cc22b8454b8a951cc6271c2f884a90a6a119c0e38b708303061c36788870a9e158408987a9027a1e8c44d930b022a117c6bd84a9065619845708f75152a0c6418d89c714a217c42fd87870c3209c46c5896d02b201d4142417f8262020c367806b02d615ec0b6815f02fb04a42a78ea9152a58bc08a416b879622e40014163869a0e3a0afc00302be11e433b85c10b45057e03583d70796001c001816302be22e42bd812f026211f42e0847501b6215c14583710b4a08bc325827b1cca23b20b3ce49030d057e003806b07ae000c2e083cb1172158408985a7051639240af41638006001c1e588b90ac2044c56f815f80d606420a4c1710719051e2a8888707ce22a454a89c7054a051a063c1450779012e19e835700d9001e001804b01ba045418a822b0292003c0d381310af6221c003811d0226000c09e87a30dda0f2c1a688c3033e)))) (q (q (q (ReplayFast.packedGroup 6 0xc5c4488089027a04a40fc855713ca25fc4bc89b7147e271465e84f3015e36b414d82fb007e1ebc55688fb120a2fac2368dbe807f1b1c4bf89c513ca29a451f91a319be212c1da8c0b09c217c201dc05101fe020c08a8001030e000c55e8152802701440418033022a00040c38019011203fc007820f0ac208ac06e88b701be04bc01f801302520cc40338a3f0075019e0c383e10d8e0f0c18b8891027a28cc6cf89a513ca0a6c1a081a10432019a009c08301ba061c18b804f07c21b1c1e18891027a155c93881e51f4a27940098441136a262c11f8a3f01ea03cc67d83431b7e033c48b8bea807f04c400183e101fe020c36383c3062e04f406f812f0492013c3f3823f007e26dc51f8a6909e6107467d8cdf20be302a01fc891134a29444f282b3007d014608a83dd006622dc00c8033022a00040c3807112c603fc0978087011602f440c86e106ba0a540a99081045e014205ec0ff025e04c43158152815f0f8c8ba4087822a00040c38071136e0f0c06e91e702a501c608a8001030e03fc6cf82d080a301445a4406984ea1bda033c14f02ae0f841e1855d0bd217945b780870a7644b486c8f86807f2c4ca58403b801e07fc2dd868700760e8c2b387c9044e3e8c2d2810b007900ee343800f03fe0e8c2dd86e910ea082c01f87a108ce0d6a016c6cb09fd0006019800103fe16ec343802d26163fbc551856700ce1f2401d404f820632b4120402d83fe4c2c34385bb116e003c11e83a500d2036200fc3270235000601988b7022a083c00c856101fe04a41fa80010b5a0634016808301be0354363840b04d222646598293167a037400f8999147e013c25687e51cda054a027c31507be32e40a9401f822a09a444c8cb305262cf406e831501061b1c00f402d803200cc09483f5116e04bc07f8115061a013c057800f026222342ab88b7025e031c07f4001803207e401988b7025e04a404480ff022a003c107856101a6020c06f80d5000201c45008fad01c200b406e832707fe0d74892925e805b155c500859508d6197c7d68a3f144a2664363813d0ac2327c91a8241159203cc07a83df049a00b4080821913961f942ea840b09ce2ba425640718ac200641078033022a22dc09480d301aa03fc04186c701be07e40978089027a003c5198d9f00e2037419383ff224a3db47aa80a11966126408080d70022086405e8e090df101c608a88b7025e28cc14d801901120004363800f0aae04f4038866d1d7228246b887f30fe23b7c513923500a62c3c309861511f501c608a88b7025e28cc14d86c7011204f4007846d00e204042ea801e80e3155c50f8e4501da184c30a8a0911f23b7c59b4001801e155c45b812f027a0c4c18a8319063603741ff91251eaa32cc24c810103be035c5188a39147628cc6b68a2b11d629a42ca8fad0cbe01c423582030001035e0ef86c70aae158414d80d708d619b475c8a05141235c43f98ca311d6289c37e807103b6446c72988fb24b1035e46888d301ae289c6b88e631f5a198c0708beb25560dc206bc9c909ce076c88d83d881ab03fc04186c701be003c2ab812f011204f40018131028622343f3846d08d603540ad897912fa468c51f8a69197a29541678a11037e13a4532813e81ab04c409780830fce4d8c007888d00061b1c09e8313062a0c6418d80dd11a2234c1ff89c912b6035451f8a69037e156c12140d5946629447bb812b0899034e45b812f01fe0454186804f026202bc007888d0252155c0978115018f45bc0a940af82620c4c18a887501ba1b9437183ff06fe534c1b88153045e087c6db8fc080e31e8c3a740538d5a1aa4549853b072d013e0278c951951013e186800f009e2df440c86e103822d22027cca926ee263410484cd1fdd00ce0198187003206e2019c57b003203fc044804f03fe16ec9858033021a04d4444865117261eec04182330526014c54a8071057e084c6da40718b76045406e826102a5014e45288a107be1f942564033809e006404480ff022a083c0018131039200cc3288053152e2a7451a898f133623ac0388e492686020c04ace5302a501c63288131110e000c08a813d0456069c06e8cfb062a2024949909b249203842af8d0d0106003411f856f1d41014e4438d831e4e03741d08082806716ec1c4803301ad013e00c808901fe045409e820f025207e4027810d026a22241cd85570f76014c54b8a95153a35c473d89c711d601c406e832716fa020c36380950066067c080818d0cc63da47a683ef090d02563078cb3113217d414980c680e31eec350909b02021b140bd85d514da148c2b34053803204d43dd810d11122294450960d07be069c3f28327095a3d5498583d5113212640578566809f00640fc812901fe04541c8820f000604c40e48887009e2a5c54a89c714a2014c2ab8e7b12fa0c6c03883ef07e2025405dc4b7096a010204ac887169e1ffc3be4071822a013c54b8131110e04a4029855712fa0c6c189801903f2426c06e8e7b153a23ac54a8a51146a000c09e83910ac201c4006877f0efa12dc46b88d112e227246748b450df60cdc199841c80e3013c54b81150262221c09480530aae39ec54a89c71ae200640fc80891c921b8c3728071031a00cc0bb94e50c1e3a0c05d40719c921b9437187170aae04c4443813d1e9a461468d80e10be217ec910860f028a) (ReplayFast.packedGroup 6 0x3fc06e80b511462a744758a971336263c000811d0aa204f434a811302a6045410f8c73062a41ac94989970cca199c08440b58af61f943f78083018e054c08a822f060e087cb05929280f30db42d1403780f200dc05a40cf9aaa031c01bc81d006d031e23e90c6816b01e45f78d5480f31b8423e911901c901de2e0874101be11f43708f6080e3087c08b401981a61f2400c402d805a15ea031c90502160164038405785fe344c0c281a8805b00b4022c001030100b604386950002044c09e812f023a03fc094854f00f2045402b8a97152a2a6454e899b1cc63aec475802d01be020c3638dbd0a36557461683f501aa018c4448e1b036a031c18d85db11a6256c1218307043e0112031c13d0252398c04181150d8e55740978a350536263c000811d0ece1a54089806310d241ac067830702a5018e09e8e630252020c363955d01aa146c4cd8c2d1b7a28d414d854f1c3603c40da83f10636234c4ad8243060e03b2016c12900f2015c08a800101fe021c34a8063040e0474094854f152a222470d83dd018e04643308717152e266c1a4812f022602d403b802d0696054c183821f210209cc123804711ea257a063c1290cc2222454b8d71131e37dc08e8113033604048c280eb019647140738883058d00b62a7813d034e037452e90b718e6426c079802c816b2a744758a991d7604a4097813d016a0fc40a98307160e061406340b5827a04bc54c8ebb153a23ac06a812911122a5408e854f022602d206ac3ef05fe061442180c78f62033a05ac0b5161d015e08a8001023a03fc097808702262b8403180df07ba2b8403180830d8e15942a7813d0ece1a54081886900ae19a4905955d08da4b4451f8a451cc63ae45198d2f1b3e270c53585b10536167c08d906b11f6187c48f80f7057603141a1857508261bc442140578ece04f457080630106040c4348695021a26644db8a3f14d236fc6de851b185a0374193805707de0bfc92a8185079a033a02bc8690aca2b8434a890501aa229c1ef8f5500ae28ec4ca906b155a49d442180c70241015e48289e90d8e0d3434a829b0216015c0bc853d15da01b44248547062214241838445024207ac37c40d5920a21a444f858d024601c406a805913f232f40854123a0d634cc0c1410d8d8e15945708a331a5e367c14d906b02160bfc85980cf14d6398c6df851b0b1a043408dc44b0f5e1bca086c61f16ca3142067c2cd019d042e587890511f62ab4225919e82071b1c2b28ae10a9e22847308b25120a24240788a3f14d236fc28d858d002625ec4f9898b20d60352078cb0f13ba2424363854f1466386c4f284870026112421a86f309ca12f203cc001025203fc09780870fde1fd43fb808300c601e408a83dd040e0474094854f152e222408a8e7b153a23ac6b8899b069228d409787ef0fee03c41f89235050e054c183821f1c760614840802312b2091a078c115152a04a4444812f0fee1fd408e854f022603c405ac29501e901e63308889000204742a780ff025e044c068925d1b0602d403c890507be069c4af88ef064e04541038153060e087c1c080f512c640848408047045e04641b440f5827a28cc6cf8e1b05762c9c756804081db2124166813a81d3112490a40e5806e31e2043c57b010e04c4097825901fd031e2099256810f0e44098857b025e03fc10a815280e327a40434019869a0064069836d071a07bc18f83d3052605bc01e8171131a0edc179949a80c71b841a68063018e0dd41b78a6d00e200f41ea8169053239a43d0831f1319036648e890507d203da069c63d06da00641c6831102d201b2063c81d1036034c06340d798162ab442140d5955a0bb2069c3750079033e09c884880c70d3437080c714da018a063c81d103600f40b782a306221e2498640c391163a02043caad010d02fe2a8844b22a5021e29e8c0b109501c6576816680c70d340b18311063e4c2c036814902d23e52025c6db0f82012c1a6805102d60c449854051869a226a01dca51045a3dfc254801986da058a00bcd6102d20e32000c03b001e00640008115116e005c3e086db08c20f143cd881f052e441c4108705115a022410887e502a60e040d2805101ba021c0c38891078601c4094855703f204bc18387d509520754041890f27a603a406d82290c1e109c15385f11422284c50b898f1cc63aec4758f9d067e1c8481a8951059a11b40614051825e054c183829708c20754041813d062a04b411c885f04da258c4b083491b3e321c5358f9d1d2609043468848802f0a5c041812f001e022409e80030262223436787e702a6071c0cb8a6b14d229cc6b88e6314a223aca068f7f0efe037403180170fae01446598101031e24ec988812905ae198c7469035090d00ee000801900761f0436d937f026900ee00082970af600640018131001a00ec0c383e70d76052a01dc001052e020c230857b0032022408a81350f962a443af8367127221cc080803b0706077c09481f9031a365c54b8a9b131e28ac79782e4817b0f9c1e1831706824c644c582f71a4e481c42d4087864e4e0c1b8405188c217540cc403b8a3a07fc550837c806702fc072812480270c642514001806622dc08a83dd025e014406f8013006604540008187003203fc007820f007600fc038d1250b760a347f28ff1103d019e44881552b2900fe04186c70786)) (q (ReplayFast.packedGroup 6 0x6e00b8089000204742a8857b0ca2221c08980dd21360452008c0170112000408e800b0af604c407f81c9009604dc4198113002218442a886510262221c09e8083001a46247ba8105152e2a5454d80eb015637dc5288a2b1f7a15b41598cf508561aa4224809d03ee09dc02040118002044c00b8089023a03fc008834b0c2215442bd8651110e04f438b811522f2040484981290222418c04f801b152e2a5473d89c70ef5006e0448651110e25cc4508c670ffe0112008c6110aa215ec3288887027a069c06e806f0ce62a5c54a8a9b1bee0c844e38a2b0ae224d48bf842b0131002e2bd813101fe005c000800b010600340088039024e070c2d681e318da192c23381531e4e1d1455740118af6002c006808301fe04c40258017000204dc08e80890226006c43785530a9e1554046802106960454026813d0196015c02d865b0cba004202bc88707de0d845b682c1152d0046065838311fe0104491801101f629da010c86f0af6221c03f401b8af6002c006808301fe0724098804b002e000409b811d0112044c00d858b022a015c1a58021009b0404844864b1e4e2a5c51a80948043221c09e80cb009a008402dcf27152e2a546fb8929131e280c56a404d93ca25ec4938a3113e6262c7298ad48043197432d864b0706077c443831900420fbc5b68ea12afa2a5c25483cf1bee01341c7402186320c6c48480411242112407d8021124e3bea02bc57b110e037435f802c809b183c1c583790ada15c403682a7018100e62bd80ff04aa037200dc887011204f409481f9011a26b46cb90c901522a5c54a8df71ae229447de906319ea1df423581f70439002e000811d0096005c00581d3024d002e0e481310096005c000811d0226002c2a781290036052c0c3840f01f9006e08a811d0a9e04a4437857b110e03fc08981a70456006c0378a9715362a744c78a2b11d64924031898f011204f40ef805b0802062a00dc0dd034e04742a781290c9600e408e83f71dba24940708c8714b9002e02f80ff039204c40258017000204dc08e857b0112044c005811500ae013454a910300de061c1ef801a809b221c07f811d022634bc6cf89e51c36008401c958b06360b1c08084030706220a005c7170af6221c07f8001023a005c044804b1066044c094811500ae426c0058a01152a132c450910300de319c3ff818707be0c9c0268119120d002e094808921be221c84d813d146634bc6cf8a5113ca386c0108fbd063611240de82c70026002c46e88d111a61bd44ef8a4d12be1d340e28381060209dc4ff82470ad6032c91480ad04d62dcc6ba896080c700e4080405f802e07e432580ff039204c4000811d0112044c08a805701fa061c9f3834680af04542bd8887034e0374115831513ca25ec4db8a9513e6262c9248fbd081901564e38571013245fa026ca2101c20132025c017026900761bc801c808b022408e86110226049c094854f22f204444834037a0ce23e430d90e4805b069c76b40179186005a014c55102621b3c1f38887000604f40a3923b115218641918325152a294402a4021946634bc4f291b30df500662a886192b09005e00081130032005c2bd812f0052008436d8e490321008601680830fde047409e85c10226000c09888870d9e045401b8187004215440a981c7060e385c0e58f3114d629a43338e6312fa294412e84b71efd00de1f38317006d00ee25b8040805304bc2bd80dd0052020c0878114806f000c0988887233600ec54a4029802e00a400c402d8b821d547b180db1f7100a62e0875508fa1b647b0402186da392414585a4802f0114000811d0252153c097857b027a00dc00c86ed0d2a044c00b8767009600a4330808302a6071c08a802d0fde40b418383b3152e2a5455f898f1cc6271c275851b00ae14f4285850d105e00840a28164802f04a4097857b006e006400181cf104e020c00b83b302a5005e098812f02da073c04188870006005c54c8ebb24ea054a02bc9eb13da279c0098e930f6901463e0868508aa0f6a00bc1cf069a205c891864b07be005c02883d32616151c22f850906f60cac0a48193041a0f1201bc22b02520114000811d0a9e03740d3857b027a00640898391006e012c014888924ba19840418115152e2a74404807d21361b4c3688315131e23ac07986190c2e4924620403781ba069c000811d025e15ec09e8695022604c408a919b153a23ac2a78887152a19ac54b899b131e0c5491a8a5d25263b3c2ac897d20d603cc46888dd0d9e251c4af805703c23b94122402d8db61f04536879b0c7a0f14a258fc68053006436d87c10eaa1a144ed845f08aa4c2c4c68aa1082100661fa80ff00020474097857b010e00b42e08113016a00dc04187ef0d8e00640c38ea9152e2a547318a8508ce01e42a8805e803303fc01b80830d8e0474097813d00ee1a5408980191112154408a802912fa057c4bd8a6b152e19943338a311316398483580628053222436387ef0d2a0c640a9811f0052087c24d40b581fe000408e812f0af600b42e080870226069c06e80b50186061c90d80cf01061b1c8248a971336398c4be8e13150a1544070846706da16a2067d21b030e15ec06180dd01a6228c6b78a97045e266c28c80ce81a711f490d857b018603742e087e5018e08bc6c98e6a816b069c2bd8087005a00644448077025e) (ReplayFast.packedGroup 6 0x4743088551027a044c06e822b062a013c0148023144a10ac5498905003a23e40858d37017d007614d8d290039008e08e8551062a00a402786c7027a044c5198d2f045a0c0c650829b16ca15b41e18aad058e06f44b6823f051207ea005c11507ba001c0068001022a22dc0078089023a03fc089802b12c626644db8a01144a29a4005808b025207e486f8207011204bc3088a93085604f409481f91f0647ac356853b0062054c10f8273004609b4023890524aa23c41e688fa8017003c044811d0c22154406e83150052081c0054029819a0f3c17a400b81ba0224097800f023a1844549842b01fe002c0148819018e08bc24881528053154409e80030262166c2ad8c0b0afe24140ef802302a5002e06e8315011204bc007811d0c222a4c215871701fe04f444e812903f2478c8f5923320c614ec079846700161d9c5a48029045e035c06c90b680170474308812f152603fc0018131034603a4005402b825e1c5c00780890c22154407f813d1a5e367c00c80bf29062d942b681bd089200ac1a58153040e2be41838b57030e23c448f89d5003e011c09481f904e625844b48d6d145610ac54980f708e2165a015c0ff037a367c51980dd062a007416386cd0056081c37a402b8f46000c40c86e10f3609d40fd823102a500a67a88806803b08841e68e8a8037111429640179bee242a008c64f04a1003645c80068017156c2158908800f000408980170096002c3dd8007001a02242bd811d022a19442a8861122f2040400d8127020e2e4c041814b02a6061c1c08327003a004407f401d827a087c00e8a97152a28d408b401d8e8a087c44483610aa203444528b6905d6088c1ef80f511de0dc44b180471b51006e044811d0c2215ec4448651022600a407f801d111219442a5801b030d00762a88a97152a37dc4e3856d0be21114254809a80371b6c3dd88a1114a1f941ef801b003900a62bd8115011204f441980b10c2222243288391064e00ac54a8a9b009a00a2015c3910c221544444865101a2319c4528029136e289484286ad0d52032420c82f900b202fc4f98061082e1512014cd2f16ca00a2008c6db0ebe017400840299a5e15442b684491c3633f401c401d864e00ac0bf401b8db61f32008cfc70db61f34985400d800e005c0008113001a1bb4115813d011215ec08e80dd022a19443088da31112154418a91791012426c54a8b0b146e07d44e385f122fe10cc05381af11b6248c07c400d800e012c00587bb002e000408980890af6047407f80dd022a368c32886111112154454a909b138e1b140bd91170be1001e005804b0022003448780070db61eec06d81b7063e582442789da801b005c0008113001a02c2008c00b0096005c00081130022001c058401181fe000408e857b0096002c3dd87670226069c06e811504560c5400e800d030e222c1e1826f04962a5c54a8a9d04ea263c4d288eb039a3a2c835924916a2494c67b400d8096002c3dd801b0016012c3dd807b26163e54008800d1b020a640d893d6801b4c2c1dd8293001a226a00ec0dd022a0c5411581a701fe000408e857b002e022409e800b009620cc089864b03f2196c32e801d005a020c3638011030e222c11b83c30052269c4dc8a970732107475482d905520b4c1f240118f7601ec985801105420a4c18f8ad0805b012c5c9800a803b192c00e4029933625f45ad8cbe800f1eec03d800700370de4049400782ca0c9c98583b9077a0ff4149803d00da0cbc1c58006802300741c6800d871601b2005c04b1066005c000811300161bb409e80890af6047409b8131110e00440518083001a1b3c00d86510c2215448c481471eea2a5c54a8a9b020a37dc4e38a51145602ac2f882a505661dfc08a84b703ee004c16288d3126a15d45b980750131006e00b80010022002c09381130052006c05840298262002c00b80010022028c041857b001a221c06e8115062a01fa008c131002e000408e857b011204f408980110ca218442a88115005a020c006918900523dd454a8a9b008a0136515842a805b005c0448001023a004430885510af61944025800b026e044c3e5802d022a44d43a88eab042211142b68d2f144a1aa429b8153070202f40e78186805b1544308857b0ca204c4443813d034e03740378365152e2a5454d84451bee271c528866b14563aac2b8917f054a17c42158083001a02940a084b5096e1b3c3bf88d304ee2c3a008c0170002044c00880b08043186c1334011802204c42bd88870096005c0008137023a022409e800b0dda044c08a81cf0106003400d86cf025207e40468d970a9e2a5c54a90c91bee35c452885950efa11ac67380131dfa277c30d84b88023002c025813101ba15ec0088a971336263c6fb8a95034e221c000811d022604541159293062a297407081530472020c89a8021042227944cb854f02023544094401181ba04c42bd8887002e0224005804b005a36146c1800d0252192c0084045938e22342a885f1007212dc009893480731544697805480231f2c3a88eab1f7201ac4a98010804321ac3e591351d5608442228f9d02a215b200dd3d3064e392436e828b02e2006c05b8148803722640424011a26a08043e582a1016602e2005c04b002e000409b8131039203fc00580110386049c00b80890af6006c0a990930106462408a8081152d))) (q (q (ReplayFast.packedGroup 6 0x16008800b000e04540078001023a154406e8315045600fc3088029025e04f40898391000a0bd406580c5001226644db8a01144a29a42158a9300360164182857f083a0fa412689091afa27744908159005e162c00e80f901060a74946402f80b2003c3088a930ece1a5406e8551027a04a40fc91eb20c600cc041818908d6085c25d8e8b005e17ca019c75508f5006e003800f000204743088a9308561d9c08a8551062a00a400586ed0092162c00e808304822424490804d01f208fc9464009800e003c000811d0aa2002c08a81131a5e367c2b6801b1d150016008803f045603740978047133226dc5008a2514d2001c0078001023a1844549842b022a0f343b38551062a00a409e800b0dda00cc00280090092162c00e803b010614ec57b86b3082a42da019c007001e000408e8611152610ac00581150f82067c1e683c10aa20c540148695027a1bb40268b6513fa265415d82110096441c4ed84dd0a761d041d686b3032a106c7ca884900660282026c007001e000408e8611152610ac0058767022a154418a80290dda012400e808313520904213804080931844549842b0d2a154409e812903f2287c91991eb006e014c06c853b1e8a3d44120835311f60e4c421823514921d2a023c00b000e00443e0819f001e000408e8551007e184434a81131a5e15b4222800b0db61f04003800f00020f1404d909f09f23fbc55c83ac8023001c08a800f000204742a880dd062a08ac01f8611005204bc09e8113026200440c383c307c20bd483a80c5007a26644db8a2509e602bc20e8a93121224141828921006e193407c8e0a807b0f0c44686110aa234bc4d289c700ce0e6413e828305022bfc3278c708023001c08a800f0002047406e822b007e04bc00581130722004201dc005062a23ec2bf891f049a2c3c0ef80f904760d42015c56f004a00ac29d8447211637dc4bb402b911a23ec46f8b0f126e1fb40ac877d14ae17e2012c131000604f446b804111fa0bfc3f6853b108d00862a88d2f0ae215b45b289c7111a01248458024802304c44468551062a1844014813d0dda004417a80cb018a008436a86d711ae234c49a803b133228942158a93013200ac2c5803480770c5409e8d9f009200e67498152806b184434a813d025207e45538039142228045128df70069008618a85510c2204c400882f5018a2234001813d12f225f4438802114aa26e4513899508562a4c74592490556085c1f4803b0f0500464468551062a1844014813d079a008436a86d7008e162c0248927133226dc512842b1526004401e8b6513e627f44e089950576012c29d84b10d6617e420a80a706a9012e47d8901049a2c3c4ab8353046a0892024c88d0aa234bc4e38b650ae2235c2b789350365011e2a883150c2200a434a813d025207e4023842b1d1e0fe2023c611062a154401c8999140228940d6853b23d500e6697803916ca33f2010c88d0aa20c543088029027a25f44bf887128be353c5088a271a7a3b7c2158a9316ca15c4010858b005635f447d84b10365008630885510ae21a5409e81f90042038a01fc0071172022201ec8d3005500ce3f28c6e805b0144005402b923e2c3c07c82e6803b002c003881921fd00460ef80331a26235c4698909002214e4358400b800e0004006800b116e0072011c35f136e1a746f5401d811204742d785b5024e070c2d680ff022a044c097802301be00ac4b1801d020e054c1c0821f060e09b411780910b4d007651289b701061b1c00786110aa204f408a80dd04560c5400e81dd019a0f3c83584251316264c4bd8d3d121a15d42f6814d08921abc41e883b0cfd007600e8315009e29a451f8a251332003c308813d007a0bec016864f0fe21abc6df88490832119c1aa80e10b4d00f618a8a3f144a26dc4cc86110aa2194c0ec83eb1be21abc1aa883b107a06bc0778dbf0cfe300c2178a31138217ca016c6110aa2042c17d8b0f120a242451c8a3511f62ab44908d3d089625dc2ba84af018a447424e402b8106047409e8115022628cc0388152804704bc2da800f0aa203fc09e808b07ba11f406e8153040e0c5410f83070046258c4db8a6904da09cc6f8822f046a011c5a488ef0006241429c8ec68047087c5198d2f1b3e38ec1f68e93068a0aec47c85690651002e00388b70015004e04180dd062a08b2005c11507ba0004003800f022a03fc0068089001604bc06f8023069604743088551113a044c0098963136e28045128a3f14d210ac549802b005a077467d83cf0052109418b83d0805b0224097800f0c222a4c2158083009204f40168c0b007e00f447e88f3008e054c10f827280931ebc2258257017d00fe14d8221079a395a01ec6110aa2077c0658043148637e410f80488063000c92d8130805b003c549834b027a227418b8187005a4c843258de70d520b2c29d81730fc2014a016c313027a1f94940905f045e302c7858843103e000a015c089001e1844549842b027a04a40fc803f21be48cc8f5818701c214ec19383ff06e2302c1178153043e09b2009c0070002003c08a80ff001a0224005812f01be008c04186c7023a18442a8813d022628cc6978d9f0536006405f8b650ada23f465081bd08920b1c00987a300060d040f483c10786061c19383ff1b762cf4588807304ea207c3cc81fb0dce08bc24040238106) (ReplayFast.packedGroup 5 0x54a00bc3c30c22077400c80cd029e005a00fc007022a00140068089001200440c383c3001e002c000811d0c2215440898d2f1b3e15b4222910704220f744fb40119126002a004c007001e000408e800d011218440978551027a04540898003026200240c383170786006c008830504fa007c4db8a2507ea2a4c17a80af161e031401088d3042e24fc1a04021801e04c444680030daa12dc53d8784803f09f418283c3062e223409e8d2f134a29444a18b650732085c1f180bb0f05006e21580671346288a008c007022a00240c383c3062e04c4001800f00020474002800d011218440978551027a044c00889b7144a0fd417a80af0196014c080864b03f2022c00a4011862e003c44680890c22154409e8d2f138e294400c8b65007a0f8c65b8f7f0be2020c04581f88013001c0078131111a000c000811d000a00340448611069604bc2a8800b0dda045444e81130722002400889b7144a10ac549802107ea006c182841d02e60b7c13b802505ea031401486d70722003c098888d0006154409e80290d9e1b5404188db003e24dc0ac8034805329ec3bf402590da1dfc5298a591bee580415c401b803600040898007001e045408e812f000a00340448391001600445348a250856184454986ed0012008401581310006154409e86d7111a00a44bd81ed2511006e0008113000e003c08a811d025e001400680890722002c0088a69144a10ac3088a930dda0024010802b0aa2006c06283f2803704c401286d5003500ae436831b0632006a010c00f0262223400180890c22077400c80cd20ce27cc4fe81f9149e244404585eb1efe020a00dc131000618442a8813d0055004608986ed023a002400786110aa234bc2b88011060a008419a801b03564364215401b86320e44098800f0c2204f4022864f003500866cf81130071006e00785511a5e15c45b28a51072204c44468003027a21b419d80451286192c13b932100821f9425b877c8023003c30885511a5e15c42b6801914a2271c1ff8327072204c4001813d0042004432982a501c5004636b800f111a006c13a827f077e32dc74e4009801e04c40018611027a0f041e783cd1b762cf40a28275001228942158011005d006e446801a805f0e440078131111a000c2a8813d00521b3c36a86d70106007c01a4029911a25e452a801b8efe05743c240118aa20c6c18c83390ade15c47da825a80130e44007888d138e2944010917f0dae192cac6877e800b04bc003800f000204742a8813d022a03741158315007e18440088005030e0f0c1f082f5001241d44cc89b7144a384c27980af083a2a4c4848905060a248401b864d2239)) (q (ReplayFast.packedGroup 4 0x54a004c0dd07c20f0c007811d0112184418a8551027a044c09880a30106004c3678022800700140008007024e070c115800b022a003c1c8800900061f0436d817d1bce0bf2001c08301ba0c5408e8551027a044c0018131111a004c36787e7133225ec4bc80290482262c52a906b1efe00441e682ab1d1500462588cb711f20fac4b691b706a500260028001001a049c0e180970015001600388b70002047400586ed000e0454089812f000a003400487c10db600b4008801f12c626dc5008a2514d2005c01082b507ba0c14044800f0c222a4c0c3801b07860c5c44880830aa20bd4057841d084a010c4fb80c507be04044c580190da625ea010c12f0002001c00586ed000a003400487c10db600b40448011003e26dc5008a2514d2005c007811d12c604540c3808302260f7418286111526006c1e183170aa20bd4057841d084a032c06283df0202006413c8217127e27da00cc305027a010421380db003204a4083837102a6071c117821b04d900662a8818923d5005e089800f022a04740448187002e0f0c18b88910ece18440978551027a00641c9853b09de139494291eb0d5215b40e881df0252192c4f98101020e268c4e085f9028a023c3cd806911650066089811d0112061c00b8083025e0f74044801b078604f405782fb0f86) (q (ReplayFast.packedGroup 2 0xc00681c3024e022c08380110f821b6c0044011825e0014000800d0386049c001811d02a60c1c003808b0106071c0078131002a0194018864b004e29a44e382a48013169c23a809108f2483c10281fd053e441c27b83a2800700140058007022a000409780dd001a049c00181870786002400e80831fba) (ReplayFast.packedGroup 0 0x796001c45b80050b5a002c003800f0002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h59 h60 h62 h84 h90 h100 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3718,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1575,Z4117,Z1575,Z1575⟩,Z2311⟩,⟨⟨(R u71 Z308 71),(R u128 Z3097 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z3854,Z1019,Z1019⟩,Z1784,Z2421⟩,⟨⟨Z504,Z3378,Z504,Z504⟩,⟨(R u32 Z1174 32),(R Z3948 u90 90),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1947 70),Z2571⟩,⟨⟨(R u6 Z642 6),Z3540,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u32 Z1386 32),Z4022,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R (R Z2164 u105 105) u122 122),Z2723⟩⟩,⟨⟨⟨Z35,Z2847,Z35,Z35⟩,⟨Z863,Z3757,Z863,Z863⟩,⟨(R (R u32 Z1611 32) u64 64),Z4133,(R (R u32 Z1611 32) u64 64),(R (R u32 Z1611 32) u64 64)⟩,(R Z2354 u62 62)⟩,⟨⟨Z368,(R (R Z3232 u59 59) u64 64),Z368,Z368⟩,⟨(R Z1054 u69 69),Z3896,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1848 100),Z2446⟩,⟨⟨Z534,Z3425,Z534,Z534⟩,⟨(R u57 Z1232 57),Z3968,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1988 71),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3579,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1454,(R Z4040 u84 84),Z1454,Z1454⟩,Z2214,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2880 u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3787,Z916,Z916⟩,⟨(R u65 Z1685 65),Z4149,(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2374⟩,⟨⟨Z425,(R u128 Z3302 128),Z425,Z425⟩,⟨(R u70 Z1097 70),Z3912,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,(R u128 Z2478 128)⟩,⟨⟨Z578,Z3462,Z578,Z578⟩,⟨Z1291,(R Z3984 u90 90),Z1291,Z1291⟩,(R u100 Z2038 100),Z2647⟩,⟨⟨(R u71 Z721 71),Z3620,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1481,(R Z4058 u90 90),Z1481,Z1481⟩,(R u100 Z2254 100),Z2784⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2917 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z958,Z3817,Z958,Z958⟩,⟨(R u100 Z1733 100),(R (R Z4165 u60 60) u62 62),(R u100 Z1733 100),(R u100 Z1733 100)⟩,Z2394⟩,⟨⟨Z474,Z3328,Z474,Z474⟩,⟨Z1132,Z3932,Z1132,Z1132⟩,(R u6 Z1912 6),(R u121 Z2525 121)⟩,⟨⟨Z609,Z3508,Z609,Z609⟩,⟨Z1354,Z4004,Z1354,Z1354⟩,Z2117,(R u100 Z2687 100)⟩,⟨⟨Z761,Z3666,Z761,Z761⟩,⟨(R u32 Z1535 32),Z4076,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2278,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z834 65),Z3724,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1581 u96 96),(R Z4121 u62 62),(R Z1581 u96 96),(R Z1581 u96 96)⟩,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z312 71),(R u57 Z3117 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z3867,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1826 100),Z2427⟩,⟨⟨Z512,Z3385,Z512,Z512⟩,⟨Z1186,Z3952,Z1186,Z1186⟩,Z1952,Z2583⟩,⟨⟨(R u6 Z650 6),Z3550,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1411,Z4026,Z1411,Z1411⟩,(R Z2169 u122 122),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2854,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z892 u84 84) u90 90),Z3761,(R (R Z892 u84 84) u90 90),(R (R Z892 u84 84) u90 90)⟩,⟨(R u1 Z1644 1),(R Z4137 u60 60),(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2359⟩,⟨⟨(R u1 Z382 1),(R Z3237 u59 59),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1060 6),Z3900,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1852,(R Z2456 u64 64)⟩,⟨⟨Z552,Z3434,Z552,Z552⟩,⟨(R u121 Z1257 121),Z3972,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z1997 71),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3595,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1459,(R Z4044 u84 84),Z1459,Z1459⟩,(R Z2221 u123 123),Z2757⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z2884 u64 64),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z935,Z3794,Z935,Z935⟩,⟨Z1701,Z4153,Z1701,Z1701⟩,Z2381⟩,⟨⟨Z434,(R u128 (R Z3314 u96 96) 128),Z434,Z434⟩,⟨Z1105,Z3920,Z1105,Z1105⟩,Z1886,(R u57 Z2493 57)⟩,⟨⟨Z584,Z3470,Z584,Z584⟩,⟨Z1295,Z3988,Z1295,Z1295⟩,(R u100 Z2049 100),Z2660⟩,⟨⟨(R u71 Z729 71),Z3632,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1486,(R Z4062 u90 90),Z1486,Z1486⟩,(R u100 Z2258 100),Z2788⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2925 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z970,Z3827,Z970,Z970⟩,Z1757,Z2399⟩,⟨⟨Z480,Z3337,Z480,Z480⟩,⟨(R u71 Z1148 71),(R Z3936 u62 62),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1920 6),(R u121 Z2532 121)⟩,⟨⟨Z616,Z3514,Z616,Z616⟩,⟨(R Z1370 u123 123),Z4008,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2132,Z2701⟩,⟨⟨Z792,Z3689,Z792,Z792⟩,⟨(R u32 Z1539 32),Z4082,(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2289,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2838,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3737,Z845,Z845⟩,⟨(R Z1585 u96 96),Z4125,(R Z1585 u96 96),(R Z1585 u96 96)⟩,Z2330⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3124 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3880,Z1037,Z1037⟩,(R u100 Z1833 100),Z2432⟩,⟨⟨Z521,Z3405,Z521,Z521⟩,⟨(R (R Z1215 u84 84) u96 96),Z3960,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u7 Z1967 7),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3568,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1428,(R Z4030 u62 62),Z1428,Z1428⟩,Z2183,Z2738⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z3775,Z900,Z900⟩,⟨(R u1 Z1656 1),Z4141,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2363⟩,⟨⟨(R u65 Z399 65),Z3257,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3904,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1860,(R Z2460 u64 64)⟩,⟨⟨Z561,Z3441,Z561,Z561⟩,⟨(R Z1263 u90 90),(R Z3976 u62 62),(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R u71 Z2003 71),Z2632⟩,⟨⟨(R u7 Z700 7),Z3611,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1466,(R Z4048 u90 90),Z1466,Z1466⟩,Z2227,Z2766⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2892,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z945 u84 84),Z3803,(R Z945 u84 84),(R Z945 u84 84)⟩,⟨(R u100 Z1720 100),Z4157,(R u100 Z1720 100),(R u100 Z1720 100)⟩,Z2385⟩,⟨⟨Z448,Z3318,Z448,Z448⟩,⟨(R u7 Z1118 7),Z3924,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,(R u57 Z2502 57)⟩,⟨⟨Z592,Z3486,Z592,Z592⟩,⟨Z1343,Z3996,Z1343,Z1343⟩,(R u57 Z2070 57),Z2674⟩,⟨⟨Z739,Z3641,Z739,Z739⟩,⟨(R Z1506 u62 62),Z4068,(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2262,Z2793⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R u57 Z2929 57) u59 59),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,Z3831,Z976,Z976⟩,(R Z1769 u36 36),Z2410⟩,⟨⟨Z487,Z3352,Z487,Z487⟩,⟨(R u71 Z1155 71),Z3940,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1925 6),Z2560⟩,⟨⟨Z625,Z3521,Z625,Z625⟩,⟨(R Z1374 u123 123),(R Z4012 u62 62),(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2140,Z2709⟩,⟨⟨(R u1 Z804 1),Z3696,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u32 Z1544 32),Z4086,(R u32 Z1544 32),(R u32 Z1544 32)⟩,Z2297,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3742,Z854,Z854⟩,⟨(R u32 Z1595 32),(R Z4129 u60 60),(R u32 Z1595 32),(R u32 Z1595 32)⟩,Z2336⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z3200 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3884,Z1045,Z1045⟩,(R u100 Z1839 100),Z2439⟩,⟨⟨Z527,Z3415,Z527,Z527⟩,⟨(R u57 Z1225 57),Z3964,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1974 7),Z2598⟩,⟨⟨(R u70 Z673 70),Z3574,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1450,(R Z4034 u84 84),Z1450,Z1450⟩,(R Z2193 u59 59),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3782,Z907,Z907⟩,⟨(R u65 Z1673 65),(R Z4145 u62 62),(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2368⟩,⟨⟨(R u65 Z411 65),(R u128 Z3293 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1079,(R Z3908 u90 90),Z1079,Z1079⟩,(R Z1874 u5 5),(R u128 Z2469 128)⟩,⟨⟨Z574,Z3452,Z574,Z574⟩,⟨Z1275,Z3980,Z1275,Z1275⟩,Z2019,(R Z2642 u123 123)⟩,⟨⟨Z709,Z3616,Z709,Z709⟩,⟨(R Z1477 u125 125),(R Z4054 u90 90),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2250,Z2780⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z2903 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3809,Z952,Z952⟩,⟨Z1725,Z4161,Z1725,Z1725⟩,Z2389⟩,⟨⟨(R Z468 u90 90),Z3322,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u7 Z1126 7),Z3928,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1903 u69 69),(R u121 Z2516 121)⟩,⟨⟨(R Z601 u5 5),Z3498,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1347 u59 59),Z4000,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2078 57),(R u100 Z2679 100)⟩,⟨⟨(R u32 Z749 32),Z3651,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R (R Z1529 u90 90) u96 96),Z4072,(R (R Z1529 u90 90) u96 96),(R (R Z1529 u90 90) u96 96)⟩,(R u100 Z2266 100),Z2800⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2955 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1009,Z3837,Z1009,Z1009⟩,(R u100 Z1777 100),Z2414⟩,⟨⟨Z496,Z3372,Z496,Z496⟩,⟨Z1164,Z3944,Z1164,Z1164⟩,(R u70 Z1940 70),Z2565⟩,⟨⟨Z633,Z3528,Z633,Z633⟩,⟨Z1378,(R Z4016 u90 90),Z1378,Z1378⟩,Z2154,Z2716⟩,⟨⟨(R u1 Z811 1),Z3712,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1560,Z4113,Z1560,Z1560⟩,Z2301,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3719,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1576,Z4118,Z1576,Z1576⟩,Z2317⟩,⟨⟨(R u71 Z309 71),Z3098,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z3861,Z1022,Z1022⟩,Z1786,Z2422⟩,⟨⟨Z506,Z3380,Z506,Z506⟩,⟨Z1176,Z3949,Z1176,Z1176⟩,(R u70 Z1949 70),Z2573⟩,⟨⟨(R u6 Z644 6),Z3543,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u32 Z1387 32),Z4023,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R (R Z2166 u105 105) u122 122),Z2724⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2849,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3758,Z866,Z866⟩,⟨(R (R u32 Z1612 32) u64 64),Z4134,(R (R u32 Z1612 32) u64 64),(R (R u32 Z1612 32) u64 64)⟩,Z2356⟩,⟨⟨(R u1 Z370 1),(R (R Z3233 u59 59) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z3897,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1849 100),Z2448⟩,⟨⟨Z537,Z3427,Z537,Z537⟩,⟨(R u57 Z1234 57),Z3969,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1991 71),(R Z2616 u59 59)⟩,⟨⟨Z682,Z3589,Z682,Z682⟩,⟨Z1455,(R Z4041 u84 84),Z1455,Z1455⟩,(R (R Z2217 u105 105) u123 123),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2881 u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3789,Z919,Z919⟩,⟨(R Z1687 u105 105),(R Z4150 u60 60),(R Z1687 u105 105),(R Z1687 u105 105)⟩,Z2377⟩,⟨⟨Z427,(R u128 Z3304 128),Z427,Z427⟩,⟨(R u70 Z1100 70),Z3917,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1881,Z2483⟩,⟨⟨Z579,Z3465,Z579,Z579⟩,⟨Z1292,Z3985,Z1292,Z1292⟩,(R u100 Z2042 100),Z2648⟩,⟨⟨(R u71 Z723 71),Z3623,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1482 32),(R Z4059 u90 90),(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2255,Z2785⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2918 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z3823,Z963,Z963⟩,⟨Z1736,(R Z4166 u60 60),Z1736,Z1736⟩,Z2395⟩,⟨⟨Z475,Z3331,Z475,Z475⟩,⟨(R u71 Z1142 71),(R Z3933 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1914 6),(R u121 Z2528 121)⟩,⟨⟨Z610,Z3509,Z610,Z610⟩,⟨Z1356,Z4005,Z1356,Z1356⟩,Z2124,(R u100 Z2690 100)⟩,⟨⟨(R Z789 u96 96),Z3670,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨(R u32 Z1536 32),Z4079,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2281,Z2805⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2834,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z835 65),Z3727,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1582 u96 96),Z4122,(R Z1582 u96 96),(R Z1582 u96 96)⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z313 71),(R u57 Z3118 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3868,Z1032,Z1032⟩,(R u100 Z1827 100),Z2429⟩,⟨⟨Z513,Z3386,Z513,Z513⟩,⟨Z1193,Z3957,Z1193,Z1193⟩,Z1958,Z2586⟩,⟨⟨(R u6 Z651 6),Z3563,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R (R Z1422 u84 84) u90 90) u96 96),Z4027,(R (R (R Z1422 u84 84) u90 90) u96 96),(R (R (R Z1422 u84 84) u90 90) u96 96)⟩,Z2170,Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2855,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z895 u84 84) u90 90),Z3762,(R (R Z895 u84 84) u90 90),(R (R Z895 u84 84) u90 90)⟩,⟨(R u1 Z1647 1),(R Z4138 u62 62),(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2360⟩,⟨⟨(R u1 Z385 1),(R u128 Z3245 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z3901,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1853,Z2457⟩,⟨⟨Z553,Z3436,Z553,Z553⟩,⟨(R u121 Z1258 121),(R Z3973 u60 60),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1999 71),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3596,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1460,(R (R Z4045 u60 60) u84 84),Z1460,Z1460⟩,(R (R Z2222 u105 105) u123 123),Z2759⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z2885 u64 64),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z937,Z3799,Z937,Z937⟩,⟨Z1710,Z4154,Z1710,Z1710⟩,Z2382⟩,⟨⟨Z437,(R u128 (R Z3315 u96 96) 128),Z437,Z437⟩,⟨Z1110,Z3921,Z1110,Z1110⟩,Z1889,(R u57 Z2496 57)⟩,⟨⟨Z586,Z3472,Z586,Z586⟩,⟨Z1322,Z3993,Z1322,Z1322⟩,(R u100 Z2054 100),(R (R Z2671 u36 36) u60 60)⟩,⟨⟨(R u71 Z730 71),Z3633,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1487,Z4063,Z1487,Z1487⟩,Z2259,Z2790⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2926 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z972,Z3828,Z972,Z972⟩,Z1760,Z2401⟩,⟨⟨Z481,Z3339,Z481,Z481⟩,⟨(R u71 Z1150 71),Z3937,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1921 6),Z2537⟩,⟨⟨Z618,Z3515,Z618,Z618⟩,⟨(R Z1371 u123 123),(R Z4009 u60 60),(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2135,Z2703⟩,⟨⟨(R u1 Z795 1),Z3690,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u32 Z1540 32),Z4083,(R u32 Z1540 32),(R u32 Z1540 32)⟩,Z2291,Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3738,Z847,Z847⟩,⟨(R u32 Z1589 32),Z4126,(R u32 Z1589 32),(R u32 Z1589 32)⟩,Z2331⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3129 u62 62),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3881,Z1039,Z1039⟩,(R u100 Z1835 100),Z2433⟩,⟨⟨Z522,Z3410,Z522,Z522⟩,⟨Z1216,Z3961,Z1216,Z1216⟩,(R u7 Z1968 7),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3569,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1430,Z4031,Z1430,Z1430⟩,Z2185,Z2739⟩⟩,⟨⟨⟨Z88,Z2859,Z88,Z88⟩,⟨Z902,Z3776,Z902,Z902⟩,⟨(R u1 Z1659 1),Z4142,(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2365⟩,⟨⟨(R u65 Z402 65),(R (R Z3263 u123 123) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),(R Z3905 u84 84),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1864,(R Z2461 u64 64)⟩,⟨⟨Z564,Z3443,Z564,Z564⟩,⟨Z1271,Z3977,Z1271,Z1271⟩,(R u71 Z2004 71),Z2636⟩,⟨⟨(R u7 Z701 7),Z3613,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1468,(R Z4049 u90 90),Z1468,Z1468⟩,Z2230,(R Z2777 u62 62)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u128 Z2893 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z947 u84 84),Z3805,(R Z947 u84 84),(R Z947 u84 84)⟩,⟨(R u100 Z1721 100),Z4158,(R u100 Z1721 100),(R u100 Z1721 100)⟩,Z2386⟩,⟨⟨Z451,Z3319,Z451,Z451⟩,⟨(R u7 Z1120 7),Z3925,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),(R u57 Z2503 57)⟩,⟨⟨Z593,Z3488,Z593,Z593⟩,⟨(R Z1344 u59 59),Z3997,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2072 57),Z2675⟩,⟨⟨Z743,Z3642,Z743,Z743⟩,⟨Z1516,Z4069,Z1516,Z1516⟩,(R u100 Z2263 100),Z2794⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2943 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,Z3832,Z977,Z977⟩,(R u100 Z1773 100),Z2411⟩,⟨⟨Z490,Z3353,Z490,Z490⟩,⟨(R u71 Z1156 71),Z3941,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1926,Z2562⟩,⟨⟨(R Z627 u69 69),Z3522,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4013,Z1375,Z1375⟩,Z2141,Z2710⟩,⟨⟨(R u1 Z806 1),Z3707,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1547,(R Z4087 u60 60),Z1547,Z1547⟩,Z2298,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2844,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3746,Z856,Z856⟩,⟨(R u32 Z1601 32),(R Z4130 u62 62),(R u32 Z1601 32),(R u32 Z1601 32)⟩,Z2340⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3885,Z1048,Z1048⟩,(R u100 Z1841 100),Z2440⟩,⟨⟨Z528,Z3417,Z528,Z528⟩,⟨(R u57 Z1226 57),Z3965,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1976 7),Z2606⟩,⟨⟨(R u70 Z674 70),Z3575,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1451,(R Z4037 u84 84),Z1451,Z1451⟩,(R Z2194 u59 59),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2869,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z3783,Z909,Z909⟩,⟨(R u65 Z1676 65),Z4146,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2369⟩,⟨⟨(R Z417 u105 105),(R u128 Z3295 128),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1089 70),Z3909,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1875 u5 5),(R u128 Z2471 128)⟩,⟨⟨Z575,Z3454,Z575,Z575⟩,⟨Z1277,(R Z3981 u84 84),Z1277,Z1277⟩,Z2025,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3617,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1478 u125 125),(R Z4055 u90 90),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u100 Z2251 100),Z2781⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2908,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z953,Z3810,Z953,Z953⟩,⟨Z1727,(R Z4162 u60 60),Z1727,Z1727⟩,Z2390⟩,⟨⟨(R Z471 u90 90),Z3323,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u7 Z1127 7),Z3929,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1904 u69 69),(R u121 Z2519 121)⟩,⟨⟨(R Z602 u5 5),Z3500,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1350,Z4001,Z1350,Z1350⟩,(R u57 Z2080 57),(R u100 Z2681 100)⟩,⟨⟨Z752,Z3661,Z752,Z752⟩,⟨(R (R Z1530 u90 90) u96 96),Z4073,(R (R Z1530 u90 90) u96 96),(R (R Z1530 u90 90) u96 96)⟩,(R u100 Z2267 100),Z2801⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z2956 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1011,Z3839,Z1011,Z1011⟩,(R u100 Z1778 100),Z2415⟩,⟨⟨Z500,Z3373,Z500,Z500⟩,⟨(R u32 Z1168 32),(R Z3945 u84 84),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1941 70),Z2566⟩,⟨⟨(R u6 Z635 6),Z3530,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1380 32),Z4017,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2156,Z2719⟩,⟨⟨Z814,Z3713,Z814,Z814⟩,⟨Z1571,Z4114,Z1571,Z1571⟩,Z2302,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3721,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1578,Z4119,Z1578,Z1578⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z310 71),(R (R Z3102 u122 122) u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z3865,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1789,Z2424⟩,⟨⟨Z507,Z3382,Z507,Z507⟩,⟨(R u32 Z1178 32),Z3950,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1950 70),Z2577⟩,⟨⟨(R u6 Z647 6),Z3545,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1389,Z4024,Z1389,Z1389⟩,(R (R Z2167 u105 105) u122 122),Z2725⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2850,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3759,Z868,Z868⟩,⟨(R (R u32 Z1613 32) u64 64),Z4135,(R (R u32 Z1613 32) u64 64),(R (R u32 Z1613 32) u64 64)⟩,Z2357⟩,⟨⟨(R u1 Z373 1),(R (R Z3234 u59 59) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z3898,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1850 100),Z2450⟩,⟨⟨Z550,Z3432,Z550,Z550⟩,⟨(R u57 Z1235 57),Z3970,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),Z2617⟩,⟨⟨Z686,Z3591,Z686,Z686⟩,⟨Z1456,(R Z4042 u84 84),Z1456,Z1456⟩,(R (R Z2219 u105 105) u123 123),Z2754⟩⟩,⟨⟨⟨Z141,Z2882,Z141,Z141⟩,⟨Z921,Z3791,Z921,Z921⟩,⟨Z1693,(R Z4151 u62 62),Z1693,Z1693⟩,Z2379⟩,⟨⟨Z431,(R u128 Z3307 128),Z431,Z431⟩,⟨(R u70 Z1102 70),Z3918,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1883,Z2488⟩,⟨⟨Z580,Z3467,Z580,Z580⟩,⟨Z1293,Z3986,Z1293,Z1293⟩,(R u100 Z2043 100),Z2651⟩,⟨⟨(R u71 Z726 71),Z3625,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u32 Z1483 32),(R (R Z4060 u60 60) u90 90),(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2256,Z2786⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2923 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z964,Z3825,Z964,Z964⟩,⟨Z1744,(R Z4167 u62 62),Z1744,Z1744⟩,Z2396⟩,⟨⟨Z477,Z3333,Z477,Z477⟩,⟨(R u71 Z1144 71),(R Z3934 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),(R u121 Z2529 121)⟩,⟨⟨Z612,Z3510,Z612,Z612⟩,⟨Z1360,Z4006,Z1360,Z1360⟩,Z2126,(R Z2695 u84 84)⟩,⟨⟨(R Z790 u96 96),Z3672,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨(R u32 Z1537 32),Z4080,(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2283,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z837 65),Z3733,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1583 u96 96),Z4123,(R Z1583 u96 96),(R Z1583 u96 96)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3122 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3872,Z1034,Z1034⟩,(R u100 Z1828 100),Z2430⟩,⟨⟨Z516,Z3388,Z516,Z516⟩,⟨(R (R Z1210 u84 84) u96 96),Z3958,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u7 Z1962 7),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3564,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R (R Z1423 u84 84) u90 90) u96 96),Z4028,(R (R (R Z1423 u84 84) u90 90) u96 96),(R (R (R Z1423 u84 84) u90 90) u96 96)⟩,Z2175,Z2732⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2856,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z897 u84 84) u90 90),Z3763,(R (R Z897 u84 84) u90 90),(R (R Z897 u84 84) u90 90)⟩,⟨(R u1 Z1650 1),Z4139,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2361⟩,⟨⟨Z391,(R u128 Z3246 128),Z391,Z391⟩,⟨(R u6 Z1067 6),Z3902,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1855,(R Z2458 u64 64)⟩,⟨⟨Z555,Z3437,Z555,Z555⟩,⟨(R u121 Z1260 121),(R Z3974 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2000 71),Z2623⟩,⟨⟨(R u7 Z695 7),Z3599,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1462,(R (R Z4046 u62 62) u84 84),Z1462,Z1462⟩,Z2223,Z2760⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z2887 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3800,Z939,Z939⟩,⟨(R Z1715 u36 36),(R Z4155 u60 60),(R Z1715 u36 36),(R Z1715 u36 36)⟩,Z2383⟩,⟨⟨Z440,(R u128 (R Z3316 u96 96) 128),Z440,Z440⟩,⟨(R u7 Z1113 7),Z3922,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1890,(R u57 Z2497 57)⟩,⟨⟨Z587,Z3477,Z587,Z587⟩,⟨Z1325,Z3994,Z1325,Z1325⟩,Z2061,(R (R Z2672 u36 36) u60 60)⟩,⟨⟨(R u71 Z732 71),Z3635,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u32 Z1492 32),Z4066,(R u32 Z1492 32),(R u32 Z1492 32)⟩,(R u100 Z2260 100),Z2791⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2927 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z973,Z3829,Z973,Z973⟩,Z1763,Z2404⟩,⟨⟨Z484,Z3341,Z484,Z484⟩,⟨(R u71 Z1152 71),Z3938,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1923 6),Z2541⟩,⟨⟨Z619,Z3517,Z619,Z619⟩,⟨(R Z1372 u123 123),(R Z4010 u60 60),(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2138,Z2704⟩,⟨⟨(R u1 Z798 1),Z3691,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u32 Z1541 32),Z4084,(R u32 Z1541 32),(R u32 Z1541 32)⟩,Z2292,Z2810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3739,Z849,Z849⟩,⟨(R u32 Z1590 32),Z4127,(R u32 Z1590 32),(R u32 Z1590 32)⟩,Z2333⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z3198 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3882,Z1041,Z1041⟩,(R u100 Z1837 100),Z2435⟩,⟨⟨Z524,Z3412,Z524,Z524⟩,⟨(R u57 Z1220 57),Z3962,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1971 7),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3570,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1431,(R (R Z4032 u84 84) u90 90),Z1431,Z1431⟩,(R Z2191 u59 59),Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3778,Z903,Z903⟩,⟨Z1661,Z4143,Z1661,Z1661⟩,Z2366⟩,⟨⟨(R u65 Z405 65),(R u128 Z3291 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),(R Z3906 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1866,(R u128 Z2464 128)⟩,⟨⟨Z567,Z3445,Z567,Z567⟩,⟨Z1272,Z3978,Z1272,Z1272⟩,Z2005,Z2639⟩,⟨⟨(R u7 Z703 7),Z3614,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1471,(R Z4052 u90 90),Z1471,Z1471⟩,Z2236,(R Z2778 u62 62)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 Z2896 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z948 u84 84),Z3806,(R Z948 u84 84),(R Z948 u84 84)⟩,⟨(R u100 Z1722 100),(R Z4159 u60 60),(R u100 Z1722 100),(R u100 Z1722 100)⟩,Z2387⟩,⟨⟨Z454,Z3320,Z454,Z454⟩,⟨(R u7 Z1122 7),Z3926,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z596,Z3491,Z596,Z596⟩,⟨(R Z1345 u59 59),Z3998,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2074 57),(R u100 Z2676 100)⟩,⟨⟨(R u32 Z745 32),Z3644,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1517,Z4070,Z1517,Z1517⟩,(R u100 Z2264 100),Z2796⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3833,Z1004,Z1004⟩,(R u100 Z1774 100),Z2412⟩,⟨⟨Z493,Z3357,Z493,Z493⟩,⟨Z1158,Z3942,Z1158,Z1158⟩,(R u70 Z1935 70),Z2563⟩,⟨⟨(R Z628 u69 69),Z3524,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 Z1376 32),Z4014,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2142,Z2712⟩,⟨⟨(R u1 Z808 1),Z3708,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1552,(R Z4088 u62 62),Z1552,Z1552⟩,Z2299,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2845,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3749,Z858,Z858⟩,⟨(R (R u32 Z1609 32) u64 64),Z4131,(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩,Z2342⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3211,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3886,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1846 100),Z2442⟩,⟨⟨Z529,Z3422,Z529,Z529⟩,⟨(R u57 Z1229 57),Z3966,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1977 7),Z2607⟩,⟨⟨(R u70 Z676 70),Z3577,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1452,(R Z4038 u84 84),Z1452,Z1452⟩,(R Z2195 u59 59),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3784,Z911,Z911⟩,⟨(R u65 Z1679 65),Z4147,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2371⟩,⟨⟨Z421,(R u128 Z3296 128),Z421,Z421⟩,⟨(R u70 Z1091 70),Z3910,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1876 u5 5),(R u128 Z2475 128)⟩,⟨⟨Z576,Z3456,Z576,Z576⟩,⟨Z1287,(R Z3982 u84 84),Z1287,Z1287⟩,(R Z2033 u36 36),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3618,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1479 u125 125),(R Z4056 u90 90),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2252,Z2782⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2915 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z955,Z3811,Z955,Z955⟩,⟨(R u100 Z1730 100),(R Z4163 u62 62),(R u100 Z1730 100),(R u100 Z1730 100)⟩,Z2392⟩,⟨⟨(R Z472 u90 90),Z3325,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u7 Z1129 7),Z3930,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1905,(R u121 Z2522 121)⟩,⟨⟨(R Z604 u5 5),Z3501,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1351,Z4002,Z1351,Z1351⟩,(R u57 Z2081 57),Z2684⟩,⟨⟨(R u32 Z755 32),Z3663,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R (R Z1533 u90 90) u96 96),(R Z4074 u60 60),(R (R Z1533 u90 90) u96 96),(R (R Z1533 u90 90) u96 96)⟩,(R u100 Z2269 100),Z2802⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u128 Z3095 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3840,Z1013,Z1013⟩,(R u100 Z1780 100),Z2419⟩,⟨⟨Z501,Z3375,Z501,Z501⟩,⟨Z1170,(R Z3946 u84 84),Z1170,Z1170⟩,(R u70 Z1944 70),Z2567⟩,⟨⟨(R u6 Z638 6),Z3534,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1381 32),Z4018,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2158,Z2721⟩,⟨⟨(R u65 Z821 65),Z3715,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1572,Z4115,Z1572,Z1572⟩,Z2304,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2832,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z832 65),Z3722,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1579,(R Z4120 u60 60),Z1579,Z1579⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z311 71),(R u57 Z3116 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3866,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1798,Z2425⟩,⟨⟨Z510,Z3384,Z510,Z510⟩,⟨(R u32 Z1181 32),Z3951,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1951 70),Z2579⟩,⟨⟨(R u6 Z648 6),Z3548,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1392 32),Z4025,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R (R Z2168 u105 105) u122 122),Z2726⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2853,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3760,Z878,Z878⟩,⟨Z1640,Z4136,Z1640,Z1640⟩,Z2358⟩,⟨⟨(R u1 Z379 1),(R (R Z3236 u59 59) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3899,Z1057,Z1057⟩,(R u100 Z1851 100),Z2453⟩,⟨⟨Z551,Z3433,Z551,Z551⟩,⟨(R u121 Z1255 121),Z3971,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z1994 71),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3593,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1457,(R Z4043 u84 84),Z1457,Z1457⟩,(R (R Z2220 u105 105) u123 123),Z2756⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z2883 u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z924,Z3792,Z924,Z924⟩,⟨Z1698,Z4152,Z1698,Z1698⟩,Z2380⟩,⟨⟨Z433,(R u128 (R Z3313 u96 96) 128),Z433,Z433⟩,⟨(R u70 Z1103 70),Z3919,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1884,(R u57 Z2490 57)⟩,⟨⟨Z581,Z3469,Z581,Z581⟩,⟨Z1294,Z3987,Z1294,Z1294⟩,(R u100 Z2048 100),Z2654⟩,⟨⟨(R u71 Z727 71),Z3629,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u32 Z1484 32),(R (R Z4061 u62 62) u90 90),(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R u100 Z2257 100),Z2787⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2924 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z967,Z3826,Z967,Z967⟩,Z1746,Z2398⟩,⟨⟨Z478,Z3335,Z478,Z478⟩,⟨(R u71 Z1146 71),(R Z3935 u62 62),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),(R u121 Z2531 121)⟩,⟨⟨Z613,Z3512,Z613,Z613⟩,⟨Z1365,Z4007,Z1365,Z1365⟩,Z2130,Z2700⟩,⟨⟨(R Z791 u96 96),Z3674,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨(R u32 Z1538 32),Z4081,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2285,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z840,Z3735,Z840,Z840⟩,⟨(R Z1584 u96 96),Z4124,(R Z1584 u96 96),(R Z1584 u96 96)⟩,Z2329⟩,⟨⟨Z315,(R u57 Z3123 57),Z315,Z315⟩,⟨Z1035,Z3875,Z1035,Z1035⟩,(R u100 Z1829 100),Z2431⟩,⟨⟨Z519,Z3390,Z519,Z519⟩,⟨(R (R Z1214 u84 84) u96 96),Z3959,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u7 Z1965 7),(R Z2589 u122 122)⟩,⟨⟨Z656,Z3566,Z656,Z656⟩,⟨(R (R (R Z1427 u84 84) u90 90) u96 96),(R Z4029 u60 60),(R (R (R Z1427 u84 84) u90 90) u96 96),(R (R (R Z1427 u84 84) u90 90) u96 96)⟩,Z2179,Z2733⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2857,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3764,Z898,Z898⟩,⟨(R u1 Z1653 1),Z4140,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2362⟩,⟨⟨(R u65 Z396 65),(R u128 Z3247 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3903,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1857,(R Z2459 u64 64)⟩,⟨⟨Z556,Z3439,Z556,Z556⟩,⟨(R u121 Z1261 121),(R Z3975 u62 62),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2002 71),Z2624⟩,⟨⟨(R u7 Z697 7),Z3602,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1465,(R Z4047 u84 84),Z1465,Z1465⟩,Z2224,Z2765⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 Z2890 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z3801,Z942,Z942⟩,⟨(R Z1716 u36 36),(R Z4156 u62 62),(R Z1716 u36 36),(R Z1716 u36 36)⟩,Z2384⟩,⟨⟨Z443,Z3317,Z443,Z443⟩,⟨(R u7 Z1116 7),Z3923,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1892,(R u57 Z2499 57)⟩,⟨⟨Z590,Z3479,Z590,Z590⟩,⟨Z1336,Z3995,Z1336,Z1336⟩,(R u57 Z2067 57),(R (R Z2673 u36 36) u60 60)⟩,⟨⟨Z735,Z3639,Z735,Z735⟩,⟨(R u32 Z1493 32),Z4067,(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2261,Z2792⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2928 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3830,Z975,Z975⟩,(R Z1768 u36 36),Z2409⟩,⟨⟨Z486,Z3351,Z486,Z486⟩,⟨(R u71 Z1153 71),Z3939,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),Z2548⟩,⟨⟨Z622,Z3519,Z622,Z622⟩,⟨(R Z1373 u123 123),(R Z4011 u62 62),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2139,Z2706⟩,⟨⟨(R u1 Z802 1),Z3694,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u32 Z1543 32),Z4085,(R u32 Z1543 32),(R u32 Z1543 32)⟩,Z2294,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z850,Z3741,Z850,Z850⟩,⟨(R u32 Z1593 32),Z4128,(R u32 Z1593 32),(R u32 Z1593 32)⟩,Z2334⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z3199 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3883,Z1043,Z1043⟩,(R u100 Z1838 100),Z2437⟩,⟨⟨Z526,Z3413,Z526,Z526⟩,⟨(R u57 Z1223 57),Z3963,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1973 7),Z2594⟩,⟨⟨(R u70 Z670 70),Z3572,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1436,(R Z4033 u84 84),Z1436,Z1436⟩,Z2192,Z2745⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3780,Z905,Z905⟩,⟨(R u65 Z1670 65),(R Z4144 u60 60),(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2367⟩,⟨⟨(R u65 Z408 65),(R u128 Z3292 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),(R Z3907 u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1869,(R u128 Z2467 128)⟩,⟨⟨Z569,Z3446,Z569,Z569⟩,⟨Z1274,Z3979,Z1274,Z1274⟩,Z2011,(R Z2641 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3615,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1476 u125 125),(R Z4053 u90 90),(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2247 u36 36) u60 60),(R Z2779 u62 62)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z2899 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u84 84),Z3808,(R Z949 u84 84),(R Z949 u84 84)⟩,⟨Z1724,(R Z4160 u62 62),Z1724,Z1724⟩,Z2388⟩,⟨⟨Z460,Z3321,Z460,Z460⟩,⟨(R u7 Z1124 7),Z3927,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1902 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z599,Z3495,Z599,Z599⟩,⟨(R Z1346 u59 59),Z3999,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2076 57),Z2678⟩,⟨⟨Z746,Z3645,Z746,Z746⟩,⟨(R (R Z1528 u90 90) u96 96),Z4071,(R (R Z1528 u90 90) u96 96),(R (R Z1528 u90 90) u96 96)⟩,Z2265,Z2797⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z2954 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1008,Z3835,Z1008,Z1008⟩,(R u100 Z1775 100),Z2413⟩,⟨⟨Z495,Z3359,Z495,Z495⟩,⟨Z1163,Z3943,Z1163,Z1163⟩,(R u70 Z1938 70),Z2564⟩,⟨⟨(R Z631 u69 69),Z3527,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1377,(R Z4015 u84 84),Z1377,Z1377⟩,Z2143,Z2713⟩,⟨⟨(R u1 Z809 1),Z3710,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1553,Z4089,Z1553,Z1553⟩,Z2300,Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2846,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3756,Z860,Z860⟩,⟨(R (R u32 Z1610 32) u64 64),Z4132,(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩,(R Z2353 u62 62)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3227,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3895,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1847 100),Z2444⟩,⟨⟨Z530,Z3424,Z530,Z530⟩,⟨(R u57 Z1231 57),Z3967,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1978 7),Z2613⟩,⟨⟨(R u70 Z677 70),Z3578,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1453,(R Z4039 u84 84),Z1453,Z1453⟩,(R Z2196 u59 59),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3786,Z913,Z913⟩,⟨(R u65 Z1682 65),Z4148,(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2372⟩,⟨⟨Z424,(R u128 Z3301 128),Z424,Z424⟩,⟨(R u70 Z1093 70),Z3911,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1879,(R u128 Z2477 128)⟩,⟨⟨Z577,Z3458,Z577,Z577⟩,⟨Z1290,(R Z3983 u90 90),Z1290,Z1290⟩,(R Z2034 u36 36),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3619,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1480 u125 125),(R Z4057 u90 90),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2253,Z2783⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2916 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z956,Z3816,Z956,Z956⟩,⟨(R u100 Z1731 100),Z4164,(R u100 Z1731 100),(R u100 Z1731 100)⟩,Z2393⟩,⟨⟨(R Z473 u90 90),Z3327,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u7 Z1130 7),Z3931,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1909 6),(R u121 Z2523 121)⟩,⟨⟨(R Z606 u5 5),Z3505,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1353,Z4003,Z1353,Z1353⟩,(R u57 Z2083 57),(R u100 Z2685 100)⟩,⟨⟨(R u32 Z758 32),Z3665,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1534,(R Z4075 u62 62),Z1534,Z1534⟩,Z2276,Z2803⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u128 Z3096 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1017,Z3841,Z1017,Z1017⟩,Z1783,Z2420⟩,⟨⟨Z503,Z3376,Z503,Z503⟩,⟨(R u32 Z1172 32),(R Z3947 u90 90),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1946 70),Z2570⟩,⟨⟨(R u6 Z641 6),Z3539,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1383,Z4021,Z1383,Z1383⟩,Z2161,Z2722⟩,⟨⟨(R u65 Z824 65),Z3716,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1573,Z4116,Z1573,Z1573⟩,Z2306,Z2820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
