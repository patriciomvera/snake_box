import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2457641 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2072757) (lf 286725) (lf 286725)) (node (lf 3557105701) (lf 1736837) (lf 3557105701) (lf 3557105701)) (lf 9298010295745849426076) (lf 136904298930391)) (node (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 102266661453876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933327044768) (lf 53332690001951)) (node (node (lf 31338296188949) (lf 3244337) (lf 31338296188949) (lf 31338296188949)) (node (lf 11215841098488869093392) (lf 139652339056726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107668906183) (lf 7047241765)) (node (node (lf 8117414157133615939732) (lf 3277149) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297269) (lf 7449862223) (lf 8389501005))) (node (node (node (lf 73733) (lf 1711438235534458940) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 1736711) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672815) (lf 9150593986187843141784)) (node (node (lf 10403111059) (lf 3260685) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 119858981978166) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1613893) (lf 140202833862871)) (node (node (lf 6789122479188201341064) (lf 3277113) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 139653681234026) (lf 3557187603) (lf 3557187603)) (lf 50032947060803) (lf 13208337187768711561254)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (lf 9150449853405433594024) (lf 12396644407632502292496) (lf 13503516619794991923246))) (node (node (node (lf 1630343) (lf 140754603065566) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 1736849) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 7822230220957885309060) (lf 3277079) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686309) (lf 139650460008506) (lf 11879686309) (lf 11879686309)) (lf 47834058006599) (lf 53332690051105)) (node (node (lf 102815008792731) (lf 3195205) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 87045020344130017658339344) (lf 3506547) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103366643761306) (lf 121510599237829) (lf 140203773452463))) (node (node (node (lf 1679533) (lf 17249067233) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 128653061865496) (lf 128105521160359) (lf 128105521160359)) (lf 96718788228421268288241696) (lf 121510733455565)) (node (node (lf 118208171548823) (lf 3424547) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 7896134315035445444742) (lf 123709622460577)) (node (node (lf 4093911069) (lf 3342673) (lf 4093911069) (lf 4093911069)) (lf 104465886920854) (lf 14832771277) (lf 13355938164705535475786)) (node (node (lf 2617548835) (lf 3441023) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 1540278906820018198) (lf 17248886961)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249018073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 2031621) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244527) (lf 136903762043033)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 69825364451415)) (node (node (lf 10330428900450345582600) (lf 3424565) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702701) (lf 139652607492186) (lf 11879702701) (lf 11879702701)) (lf 128107668906181) (lf 7315431461)) (node (node (lf 4228128799) (lf 3408225) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 16040730831) (lf 15906726061))) (node (node (node (lf 1122437) (lf 1153060608667254972) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 15435874311) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405495) (lf 51133398278171)) (node (node (lf 29139004465171) (lf 3211535) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020251173) (lf 16644489270) (lf 3020251173) (lf 3020251173)) (lf 11953832472922519257092) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3522875) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 12175256455500821782594) (lf 131407143297191)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 15101206735) (lf 16040943791))) (node (node (node (lf 79791760605864921497911300) (lf 1153061708313116862) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 2031633) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7084410014100092207262) (lf 1810525)) (node (node (lf 30238650343447) (lf 3522841) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218149) (lf 119859653066816) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 12987084341976450596896)) (node (node (lf 120409073885339) (lf 3375433) (lf 120409073885339) (lf 120409073885339)) (lf 31339772698647) (lf 6241755211) (lf 136904835915945)) (node (node (lf 123705863954585) (lf 3187075) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311931) (lf 14564368533) (lf 16040960209))) (node (node (node (lf 647215) (lf 17249050849) (lf 647215) (lf 647215)) (node (lf 101716705222793) (lf 98967321215016) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389105) (lf 123709890928797)) (node (node (lf 118209782145171) (lf 3309863) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243183) (lf 15034122336) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 9445746397716005126304)) (node (node (lf 6241624093) (lf 3342675) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 15906611405) (lf 130307900137643)) (node (node (lf 3422871587) (lf 3178881) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 119311441649815) (lf 1071986469257216176)))) (node (node (node (node (lf 1204359) (lf 16711884985) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 17046741118) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956087) (lf 119311307448473)) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 16644472884) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 69825364418639)) (node (node (lf 88520954929289) (lf 3359031) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751766697) (lf 138553498501216) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035209) (lf 1603340847549022244)) (node (node (lf 6375596059) (lf 3375461) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 14966972615) (lf 1957999))) (node (node (node (lf 1105927) (lf 70927023595583) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 2031751) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372719) (lf 12765570287955624935450)) (node (node (lf 99516071190675) (lf 3326223) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094042157) (lf 109963645616186) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 140202699612319)) (node (node (lf 50029859676187) (lf 3350935) (lf 50029859676187) (lf 50029859676187)) (lf 33538930286629) (lf 120410282221763) (lf 127558852591782)) (node (node (lf 53328528793629) (lf 3211631) (lf 53328528793629) (lf 53328528793629)) (lf 11584825526706189451290) (lf 15101206729) (lf 17114718415))) (node (node (node (lf 7379454313395251101828) (lf 70927023841345) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582308) (lf 98966247473176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588483047582) (lf 68725718605901)) (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719403) (lf 16644571200) (lf 3288719403) (lf 3288719403)) (lf 127007083520195) (lf 123710025179345)) (node (node (lf 120409073868947) (lf 3162443) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835849238) (lf 7315497029) (lf 15638012073)) (node (node (lf 123708011454621) (lf 3416479) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860077) (lf 14295802005) (lf 17248936113))) (node (node (node (lf 1695879) (lf 17249018049) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 117659019165736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 9298167940976811278492)) (node (node (lf 7896026202252887867526) (lf 3522857) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040452267) (lf 16913170556) (lf 16040452267) (lf 16040452267)) (lf 12101532530700077023300) (lf 876643)) (node (node (lf 12684861595) (lf 3473751) (lf 12684861595) (lf 12684861595)) (lf 35737953542185) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 11476967587) (lf 1089553) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 118761685827734) (lf 811091)))) (node (node (node (node (lf 1597587) (lf 70926889492573) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 12214919222) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 136903761928345)) (node (node (lf 3422773267) (lf 3227913) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 105565330604086) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 88520954912905) (lf 3506487) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 138553901154406) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262138234951729288) (lf 61029942616103)) (node (node (lf 10805829787) (lf 3506533) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 1712209) (lf 69826438324303))) (node (node (node (lf 581639) (lf 14093889002892771967038) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 12080783412) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117023) (lf 122610379350171)) (node (node (lf 117108525703317) (lf 3277077) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686315) (lf 126456320278586) (lf 11879686315) (lf 11879686315)) (lf 954875284611965060) (lf 9371954918371161129118)) (node (node (lf 50031738707987) (lf 3522881) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 129206509461699) (lf 7047274569)) (node (node (lf 35736342732825) (lf 3359091) (lf 35736342732825) (lf 35736342732825)) (lf 105015911211163) (lf 5839151123) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 17249067261) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 109961363914776) (lf 101716168335525) (lf 101716168335525)) (lf 35738356228129) (lf 12839366271999406604316)) (node (node (lf 87421443301523) (lf 3211553) (lf 87421443301523) (lf 87421443301523)) (node (lf 3154468903) (lf 117661166649416) (lf 3154468903) (lf 3154468903)) (lf 118211393151171) (lf 141302345490593)) (node (node (lf 2214830107) (lf 3342667) (lf 2214830107) (lf 2214830107)) (lf 104465954168998) (lf 13758980293) (lf 59930565173323)) (node (node (lf 8265006124671624773776) (lf 3539325) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311925) (lf 52232641470487) (lf 15906709681))) (node (node (node (lf 927837191354318982) (lf 3162371) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831877675) (lf 16644374568) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 53332690034775)) (node (node (lf 18143619768341) (lf 3260715) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 126458199326806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532530700077023240) (lf 6913024067)) (node (node (lf 14832378013) (lf 3391835) (lf 14832378013) (lf 14832378013)) (lf 11511056563710617518104) (lf 6375989323) (lf 8389501035)) (node (node (lf 29139809902627) (lf 12483338298) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 119311441764553) (lf 2072825))))) (node (node (node (node (node (lf 548871) (lf 1745077) (lf 548871) (lf 548871)) (node (lf 3557138469) (lf 15033475168) (lf 3557138469) (lf 3557138469)) (lf 9298023808193998979228) (lf 123709622509721)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 105565196386356) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602263833815416992) (lf 69825498701903)) (node (node (lf 10330428900450345598996) (lf 3309873) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11215908654132681342992) (lf 123159932829786) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 119311039013061) (lf 7315677221)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (lf 106115288719529) (lf 14027448523) (lf 8389500973))) (node (node (node (lf 172037) (lf 1711438235534327868) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 1736839) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672799) (lf 1794139)) (node (node (lf 84672462880915) (lf 3293453) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064422562) (lf 123157516910646) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4899512387) (lf 123710025162911)) (node (node (lf 7969714099905612644488) (lf 3359035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959873587) (lf 16913465468) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 13208364209916567142438)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594008) (lf 114912858317001) (lf 16040943847))) (node (node (node (lf 1122313) (lf 140754603065534) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 14362001425) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 122060556427418)) (node (node (lf 1237015) (lf 3408153) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 109964048269376) (lf 12685025453) (lf 12685025453)) (lf 56630151028807) (lf 12987084341976450695248)) (node (node (lf 120407194837147) (lf 3227973) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 1679437) (lf 15638257865)) (node (node (lf 87046200935750735069642768) (lf 3539315) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466155389082) (lf 14832836821) (lf 9372022478413690945710))) (node (node (node (lf 918828892453732484) (lf 17249067201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402121) (lf 16644243480) (lf 128104447402121) (lf 128104447402121)) (lf 96718788228421268019740704) (lf 139103053766869)) (node (node (lf 118209782161559) (lf 3227941) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (lf 8486430125394151096454) (lf 9445746397716005191888)) (node (node (lf 6241394717) (lf 3162451) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 15906513101) (lf 13355938164705535475754)) (node (node (lf 2885984291) (lf 3473791) (lf 2885984291) (lf 2885984291)) (lf 95509714830349899919622172) (lf 1540282755446259734) (lf 15638077617)))) (node (node (node (node (lf 1204357) (lf 17249018041) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 2031749) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244511) (lf 123709622493385)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 123157382692916) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 52232909938719)) (node (node (lf 88520954929301) (lf 3473717) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 126458870415456) (lf 106114751783081) (lf 106114751783081)) (lf 128106595131529) (lf 1603340847951921220)) (node (node (lf 6375612447) (lf 3440993) (lf 6375612447) (lf 6375612447)) (lf 136901614297257) (lf 13893198023) (lf 16980484301))) (node (node (node (lf 1220741) (lf 2089087) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 15436144742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405487) (lf 52232909905995)) (node (node (lf 29139004497941) (lf 3244303) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 138550679928886) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3178813) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538930286643) (lf 12175328513094859710530) (lf 130857454854342)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (lf 34638576115755) (lf 123709085556937) (lf 17114718439))) (node (node (node (lf 110512261243017) (lf 140203706269886) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707362447494) (lf 2031761) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751548590) (lf 53332555817037)) (node (node (lf 47830836387863) (lf 3162395) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906349229) (lf 123158187999296) (lf 15906349229) (lf 15906349229)) (lf 98530627489893313900199942) (lf 12987084341976316379168)) (node (node (lf 102815008776339) (lf 3408201) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835947558) (lf 7315497035) (lf 128108608430249)) (node (node (lf 123708011454623) (lf 3219847) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504365) (lf 14832804037) (lf 17248936169))) (node (node (node (lf 9961593105864873607174) (lf 17249050817) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 100066832859176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389089) (lf 139103322218701)) (node (node (lf 118209782210711) (lf 3375401) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040468655) (lf 15436775526) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 9445746397715736690848)) (node (node (lf 85837127663781805736280084) (lf 3359063) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558569) (lf 8707854109071898132676) (lf 131407411765419)) (node (node (lf 6644129827) (lf 3244417) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 122609976533143) (lf 1153052362329948336)))) (node (node (node (node (lf 1335431) (lf 141303956054201) (lf 1335431) (lf 1335431)) (node (lf 810740302977712260) (lf 1105937) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823350956079) (lf 136904298930377)) (node (node (lf 5570207763) (lf 3547567) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 138550545711156) (lf 102816082649251) (lf 102816082649251)) (lf 5570650179) (lf 69825364418591)) (node (node (lf 101715631349911) (lf 3408183) (lf 101715631349911) (lf 101715631349911)) (node (lf 11879686313) (lf 139653010145376) (lf 11879686313) (lf 11879686313)) (lf 8560262142083443769540) (lf 1603340847951675428)) (node (node (lf 4228112407) (lf 3391845) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 16040714439) (lf 69826438324327))) (node (node (node (lf 73735) (lf 1720445434923434078) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 16912449543) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372703) (lf 12765561280206010400794)) (node (node (lf 117108257235091) (lf 3178773) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315267629) (lf 14228602938) (lf 7315267629) (lf 7315267629)) (lf 918844288368394372) (lf 140202699579599)) (node (node (lf 50029725442067) (lf 3375425) (lf 50029725442067) (lf 50029725442067)) (lf 11363464596172608782372) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 35736342749209) (lf 3285391) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559979) (lf 8265082710607389065360) (lf 17114718383))) (node (node (node (lf 368669) (lf 70927023611969) (lf 368669) (lf 368669)) (node (lf 89464347826474012186542088) (lf 100065759117336) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371806279240076607646) (lf 68725718605853)) (node (node (lf 84022336846697872777953286) (lf 3490077) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719399) (lf 138551351017536) (lf 3288719399) (lf 3288719399)) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 837756402579759250) (lf 3195211) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579116744491030) (lf 7315628109) (lf 136904835670185)) (node (node (lf 123708011454617) (lf 3441021) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860061) (lf 990910679573102740) (lf 16040730801))) (node (node (node (lf 1433759) (lf 141303956119745) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 123156577386536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728441) (lf 9298154428528259072156)) (node (node (lf 7896026205551489900678) (lf 3162411) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226791) (lf 17047388286) (lf 12819226791) (lf 12819226791)) (lf 12101424440460528091144) (lf 811075)) (node (node (lf 14832345243) (lf 3490135) (lf 14832345243) (lf 14832345243)) (lf 35737953542169) (lf 6376005711) (lf 129758144315562)) (node (node (lf 11476983971) (lf 11275378728) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 999917878962077846) (lf 811059)))) (node (node (node (node (lf 1597603) (lf 70926889492541) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 12483354682) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 9150593986187843240136)) (node (node (lf 5570256915) (lf 3178765) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 109963377180726) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 140202833862875)) (node (node (lf 101715094446217) (lf 3522871) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691421747) (lf 139653412798566) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443769480) (lf 61029808365607)) (node (node (lf 10805829783) (lf 3539301) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 53331750412361) (lf 69826438324271))) (node (node (node (lf 1122439) (lf 1720444884026638398) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 12215001142) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 121510733373595)) (node (node (lf 117110136316053) (lf 3162391) (lf 117110136316053) (lf 117110136316053)) (node (lf 11611234469) (lf 128655343566906) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 129207314800843) (lf 7047274537)) (node (node (lf 53328528777241) (lf 3391859) (lf 53328528777241) (lf 53328528777241)) (lf 104466222637226) (lf 6107586627) (lf 140203773485263))) (node (node (node (lf 1679505) (lf 17249067257) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 14228324376) (lf 128104447402149) (lf 128104447402149)) (lf 70922862583865) (lf 123709890978005)) (node (node (lf 100615582834835) (lf 3277089) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 123709890961569)) (node (node (lf 1946378261) (lf 3490125) (lf 1946378261) (lf 1946378261)) (lf 104465954168982) (lf 14832738507) (lf 61030076801099)) (node (node (lf 8265006124671624741008) (lf 3359103) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311917) (lf 47834326425623) (lf 17248919761))) (node (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 58827026554915) (lf 138549740404776) (lf 58827026554915) (lf 58827026554915)) (lf 9445602264933595545776) (lf 69825498701915)) (node (node (lf 13745439023113) (lf 3309867) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 128657222615126) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 6913024035)) (node (node (lf 12684861589) (lf 3440987) (lf 12684861589) (lf 12684861589)) (lf 106115288719541) (lf 7449731147) (lf 7315742765)) (node (node (lf 3557072931) (lf 12885991488) (lf 3557072931) (lf 3557072931)) (lf 139101174472861) (lf 136903762043093) (lf 2040021))))) (node (node (node (node (node (lf 286739) (lf 138555109834932) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 15436128358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 136903762043081)) (node (node (lf 1319057) (lf 3293443) (lf 1319057) (lf 1319057)) (node (lf 10994736881380318609451) (lf 14228553780) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1597507) (lf 69825498701855)) (node (node (lf 10330428896601853558792) (lf 3375413) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318524526761) (lf 16644784218) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035269) (lf 7315726373)) (node (node (lf 2214846491) (lf 3342687) (lf 2214846491) (lf 2214846491)) (lf 106115288719513) (lf 14027448519) (lf 16980484331))) (node (node (node (lf 303109) (lf 1711436585126035516) (lf 303109) (lf 303109)) (node (lf 30239724199971) (lf 14630469639) (lf 30239724199971) (lf 30239724199971)) (lf 96111964126363120197550110) (lf 52233044189267)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (lf 5167947843) (lf 140202833862863)) (node (node (lf 7969822190145161576596) (lf 3391803) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840803) (lf 17047683198) (lf 3959840803) (lf 3959840803)) (lf 58829979639883) (lf 13208364209366475784230)) (node (node (lf 14966579355) (lf 3506535) (lf 14966579355) (lf 14966579355)) (lf 9150418326558640242840) (lf 14027448525) (lf 17114718443))) (node (node (node (lf 40134926082057) (lf 140754602934462) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 14630469649) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 120960977551514)) (node (node (lf 30238247673875) (lf 3424537) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906250925) (lf 14228652096) (lf 15906250925) (lf 15906250925)) (lf 56630687899719) (lf 12987084341976450695200)) (node (node (lf 102814874558611) (lf 3342661) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930791) (lf 5436448843) (lf 15638257833)) (node (node (lf 87046201075363972919820304) (lf 3252619) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1548349) (lf 121510599237781) (lf 16040960233))) (node (node (node (lf 385055) (lf 141304358772929) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 138548666662936) (lf 101716705222821) (lf 101716705222821)) (lf 96718788228420168508112928) (lf 121510733455517)) (node (node (lf 100615985488019) (lf 3211559) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702699) (lf 14363033686) (lf 11879702699) (lf 11879702699)) (lf 8486466157489772093574) (lf 8302034753247350751392)) (node (node (lf 4093878293) (lf 3227987) (lf 4093878293) (lf 4093878293)) (lf 35737953558581) (lf 14832738501) (lf 13355929156955920744490)) (node (node (lf 6644080675) (lf 3506559) (lf 6644080675) (lf 6644080675)) (lf 106115557187765) (lf 12617996332616565440534) (lf 1153052362330144976)))) (node (node (node (node (lf 1335429) (lf 16712016089) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 16912449541) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 136904298930389)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 126455917625396) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 101715094462613) (lf 3506485) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879702697) (lf 128657893703776) (lf 11879702697) (lf 11879702697)) (lf 128107668971721) (lf 1603340847951921188)) (node (node (lf 2080595991) (lf 3490145) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 14966972619) (lf 16980484269))) (node (node (node (lf 1351813) (lf 70927023726687) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 15704580202) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405471) (lf 12765570287955625001034)) (node (node (lf 10182728842672787832836) (lf 3260687) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7315234859) (lf 139650191573046) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 1269787) (lf 3277119) (lf 1269787) (lf 1269787)) (lf 33538661834789) (lf 120410416455883) (lf 130857454854310)) (node (node (lf 8191210140627843104918) (lf 3441003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051498) (lf 14027432137) (lf 16040911055))) (node (node (node (lf 6198790635083801870468) (lf 2105473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 16912449553) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548574) (lf 68725987057755)) (node (node (lf 47832447000599) (lf 3195163) (lf 47832447000599) (lf 47832447000599)) (node (lf 8707709976289488486564) (lf 126456722931776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 141302345490653)) (node (node (lf 120407194820755) (lf 3424585) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835947542) (lf 5436448837) (lf 16712016073)) (node (node (lf 106113677893785) (lf 3375485) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504349) (lf 121510330671253) (lf 16040927441))) (node (node (node (lf 1302663) (lf 141304224555201) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 109962437656616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744825) (lf 9298167940976811344076)) (node (node (lf 6715326495144419672198) (lf 3408169) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 15705210986) (lf 11745452199) (lf 11745452199)) (lf 57729259987013) (lf 9445746396616225063072)) (node (node (lf 10805813403) (lf 3408215) (lf 10805813403) (lf 10805813403)) (lf 35737953558553) (lf 1695823) (lf 130857723322570)) (node (node (lf 87650737709102135901454371) (lf 1105925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 122060287959238) (lf 1153052362061512880)))) (node (node (node (node (lf 1597575) (lf 1153058409375531192) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 11275395112) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823350956063) (lf 123709622395033)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 139650057355316) (lf 129204361715875) (lf 129204361715875)) (lf 6644392003) (lf 105784551419033653416149022)) (node (node (lf 119307817394327) (lf 3424567) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953460909) (lf 128658296356966) (lf 12953460909) (lf 12953460909)) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 6375596055) (lf 3424613) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 16040845519) (lf 61030076833871))) (node (node (node (lf 188423) (lf 1720445434923434046) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 16912539772) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117047) (lf 12765570287405265141786)) (node (node (lf 117108525670547) (lf 3195157) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009381) (lf 117660227125306) (lf 4094009381) (lf 4094009381)) (lf 954873085387358340) (lf 140202699579551)) (node (node (lf 50031738724379) (lf 3408193) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782356) (lf 129207314784459) (lf 130857387475110)) (node (node (lf 53328528793625) (lf 3309935) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559963) (lf 6107619411) (lf 140203773485287))) (node (node (node (lf 630829) (lf 70926889394241) (lf 630829) (lf 630829)) (node (lf 89464347826477860678565896) (lf 102264782405656) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 68725987057741)) (node (node (lf 84023517438318590189256710) (lf 3522845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228259887) (lf 139650862661696) (lf 4228259887) (lf 4228259887)) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 981871590655615122) (lf 3260747) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 100344827939109294114947140) (lf 1117020816129196200)) (node (node (lf 7084274890716363292816) (lf 3473789) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738221977645) (lf 1761367) (lf 17248919785))) (node (node (node (lf 1695903) (lf 17248821441) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 126455112319016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 9298167940976408625308)) (node (node (lf 7896026205551422750854) (lf 3195179) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 99135754491495030974873608) (lf 811043)) (node (node (lf 10805813397) (lf 3539287) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 7449747535) (lf 130857655943338)) (node (node (lf 93469629776035) (lf 12080685108) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138605) (lf 122060220711062) (lf 679987)))) (node (node (node (node (lf 873787397950718084) (lf 68726792364093) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 12886007872) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 8265118743802991411352)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 14228570166) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 101715631349897) (lf 3178809) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857203) (lf 16644915306) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443753096) (lf 13208364209916567371846)) (node (node (lf 12819112095) (lf 3359079) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 53331750395977) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 141304358756543) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 13422362641) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 122610245001371)) (node (node (lf 6641530511650192507012) (lf 3211543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992683) (lf 16644522042) (lf 12684992683) (lf 12684992683)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 10404368998033204142098) (lf 3457347) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685090997) (lf 129207314768067) (lf 57731273269289)) (node (node (lf 53330676293661) (lf 3424627) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637210) (lf 6107586579) (lf 140203773485231))) (node (node (node (lf 1417373) (lf 141304358969569) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 119856968712216) (lf 101716705222823) (lf 101716705222823)) (lf 96716463925156082222497824) (lf 123709890977997)) (node (node (lf 118207768879251) (lf 3359011) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (lf 127008023044291) (lf 123709890896033)) (node (node (lf 6241361947) (lf 3178833) (lf 6241361947) (lf 6241361947)) (lf 101167352037526) (lf 15906480331) (lf 61030076801067)) (node (node (lf 8265006124671490523280) (lf 3383707) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723839311901) (lf 1540282755446358086) (lf 17248919729))) (node (node (node (lf 270353) (lf 3195139) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 139649252048936) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545760) (lf 53332690001999)) (node (node (lf 31337759301653) (lf 3178801) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737416622121) (lf 16644751446) (lf 35737416622121) (lf 35737416622121)) (lf 110514274869385) (lf 7181459523)) (node (node (lf 14832345237) (lf 3490139) (lf 14832345237) (lf 14832345237)) (lf 101717107974313) (lf 6375989319) (lf 68726792478797)) (node (node (lf 29140078370853) (lf 13422862408) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 119311441764505) (lf 2039989))))) (node (node (node (node (node (lf 548899) (lf 17249018089) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 15704563818) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244535) (lf 119311441666201)) (node (node (lf 1450129) (lf 3326211) (lf 1450129) (lf 1450129)) (node (lf 96218878664867) (lf 117659824472116) (lf 96218878664867) (lf 96218878664867)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 10330428900450345598984) (lf 3391797) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783085) (lf 138553095848026) (lf 106114751783085) (lf 106114751783085)) (lf 114912455598217) (lf 7046996005)) (node (node (lf 2214846487) (lf 3375457) (lf 2214846487) (lf 2214846487)) (lf 136902151184567) (lf 14966989007) (lf 15906726093))) (node (node (node (lf 565253) (lf 14020102025498287898684) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 15033491552) (lf 56628540137507) (lf 56628540137507)) (lf 96114251522628260181950494) (lf 51133398278219)) (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 128655075131446) (lf 3288703019) (lf 3288703019)) (lf 5167980613) (lf 140202833862815)) (node (node (lf 7969822186296669536392) (lf 3440955) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840787) (lf 139654889193596) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 128108608413863)) (node (node (lf 12819095703) (lf 3539303) (lf 12819095703) (lf 12819095703)) (lf 9150449853405299277976) (lf 14027448521) (lf 16040943823))) (node (node (node (lf 79790579942186610048679940) (lf 1153061708313116862) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 15435874321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833759) (lf 122060489179290)) (node (node (lf 47830433718291) (lf 3490073) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 117660629778496) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 106390194929471084095471648)) (node (node (lf 120407060603027) (lf 3342663) (lf 120407060603027) (lf 120407060603027)) (lf 34638441930775) (lf 5167996997) (lf 136904835915977)) (node (node (lf 106113677910169) (lf 3449251) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 14564368581) (lf 17248936173))) (node (node (node (lf 647199) (lf 17249050873) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 139648178307096) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421873) (lf 123709890928845)) (node (node (lf 118208171532435) (lf 3227943) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702695) (lf 14631469146) (lf 11879702695) (lf 11879702695)) (lf 8486466157489704943750) (lf 9445746397716005191840)) (node (node (lf 6241361941) (lf 3277139) (lf 6241361941) (lf 6241361941)) (lf 31339772813353) (lf 15906480325) (lf 131407546245323)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 122610110881943) (lf 1153052362330144944)))) (node (node (node (node (lf 1597573) (lf 16712016057) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356211743) (lf 123709622493337)) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 128654940913716) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 119307280507029) (lf 3522869) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953460911) (lf 16644833376) (lf 12953460911) (lf 12953460911)) (lf 119311039013001) (lf 1603338648525766692)) (node (node (lf 4228112411) (lf 3514795) (lf 4228112411) (lf 4228112411)) (lf 106115288703145) (lf 16040714443) (lf 1135037413930401964))) (node (node (node (lf 1613957) (lf 70927023726655) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 2031623) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117051) (lf 12765570287955625000986)) (node (node (lf 86321931657363) (lf 3293455) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 105565599039546) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 32437673631771) (lf 3309887) (lf 32437673631771) (lf 32437673631771)) (lf 33538661834773) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (lf 11584834534455804051482) (lf 15101206733) (lf 16040911023))) (node (node (node (lf 7379382255801213173892) (lf 70927023841377) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 53332555816989)) (node (node (lf 47832446984211) (lf 3244315) (lf 47832446984211) (lf 47832446984211)) (node (lf 1433647) (lf 128655746220096) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 123710025212065)) (node (node (lf 120409073901723) (lf 3490121) (lf 120409073901723) (lf 120409073901723)) (lf 11437233557518980268054) (lf 6241755205) (lf 16712016041)) (node (node (lf 123705863938201) (lf 3391869) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860085) (lf 14832803989) (lf 17248936145))) (node (node (node (lf 1433735) (lf 17249018081) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 14228455464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691323553) (lf 9298167940976811344028)) (node (node (lf 7895918115861830975622) (lf 3457321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226795) (lf 2031828) (lf 12819226795) (lf 12819226795)) (lf 57729796874309) (lf 843875)) (node (node (lf 10537361557) (lf 3424599) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 5436465227) (lf 130857723322538)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 122060287959190) (lf 1153051262549885104)))) (node (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 810742502202318980) (lf 12080701492) (lf 810742502202318980) (lf 810742502202318980)) (lf 34638576148527) (lf 136904298930329)) (node (node (lf 5570224147) (lf 3178761) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 102266795671606) (lf 129205167055019) (lf 129205167055019)) (lf 97322144410151951708749891) (lf 123710025195735)) (node (node (lf 101715094462601) (lf 3473719) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953460905) (lf 16644882534) (lf 12953460905) (lf 12953460905)) (lf 8560226109437932765320) (lf 61029942616135)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 8781650092566125297862) (lf 61030076833839))) (node (node (node (lf 319495) (lf 1720445434923302974) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 17046757502) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117039) (lf 122610379350219)) (node (node (lf 99516339658901) (lf 3227925) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 123157785346106) (lf 7315234853) (lf 7315234853)) (lf 954875284410613892) (lf 8265145767599913156766)) (node (node (lf 50031738740763) (lf 3440961) (lf 50031738740763) (lf 50031738740763)) (lf 11363446580124630417428) (lf 120410416439491) (lf 1908841)) (node (node (lf 53330676293663) (lf 3482023) (lf 53330676293663) (lf 53330676293663)) (lf 103916399583387) (lf 5839151171) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 1729453183866765376) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 105563317338136) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260913) (lf 68725987057693)) (node (node (lf 84023517546408279781031942) (lf 3178785) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449485359) (lf 14228717640) (lf 7449485359) (lf 7449485359)) (lf 127008023060679) (lf 123710025113761)) (node (node (lf 1286173) (lf 3293515) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 14027432139) (lf 1925227)) (node (node (lf 8264866511433774596240) (lf 3506557) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221977629) (lf 52232641470535) (lf 15906709713))) (node (node (node (lf 1695919) (lf 9482770506747171569856) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 128654135607336) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 1826911)) (node (node (lf 1253401) (lf 3244331) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 12101532526851584983048) (lf 7181492323)) (node (node (lf 12684894365) (lf 3359067) (lf 12684894365) (lf 12684894365)) (lf 35737953443865) (lf 5302214727) (lf 1941613)) (node (node (lf 1351717) (lf 12214902838) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 123709622509781) (lf 203416228479026)))) (node (node (node (node (lf 1089541) (lf 1711438235534458972) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 13422878792) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 9150593986187843240088)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 117659958689846) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 111063963566275) (lf 123710025162959)) (node (node (lf 119307817394313) (lf 3211577) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187619) (lf 138554169589866) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 13208364209916567371814)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (lf 7084382990303170461848) (lf 12396576851988690042896) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 140203773386943) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 1736721) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 122060556427466)) (node (node (lf 7822230220957683957892) (lf 3227927) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218155) (lf 138550948364346) (lf 15906218155) (lf 15906218155)) (lf 56629748359235) (lf 1843297)) (node (node (lf 87421711769747) (lf 3178821) (lf 87421711769747) (lf 87421711769747)) (lf 103915996881045) (lf 981897982156300482) (lf 7047028777)) (node (node (lf 53330676293657) (lf 3473779) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 12470404365078690807826) (lf 140203773452495))) (node (node (node (lf 1679517) (lf 141304358969537) (lf 1679517) (lf 1679517)) (node (lf 97318121824393) (lf 126454038577176) (lf 97318121824393) (lf 97318121824393)) (lf 96718788228421268288241712) (lf 123709890977949)) (node (node (lf 100615985504407) (lf 3391779) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 16644636744) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 141302345474209)) (node (node (lf 2214830101) (lf 3211601) (lf 2214830101) (lf 2214830101)) (lf 855785096552431766) (lf 14027432133) (lf 61030076604459)) (node (node (lf 1335331) (lf 3408255) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 1540282755446358038) (lf 17248886993))) (node (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 100067638165556) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595480224) (lf 69825498701911)) (node (node (lf 18143619768329) (lf 3211569) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 138552827412566) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013063) (lf 7315726435)) (node (node (lf 14832607389) (lf 3539291) (lf 14832607389) (lf 14832607389)) (lf 101717107974297) (lf 7449731143) (lf 68726792478765)) (node (node (lf 3020234789) (lf 1736709) (lf 3020234789) (lf 3020234789)) (lf 9298023808194401697948) (lf 123709622509769) (lf 2072789))))))
set_option maxRecDepth 524288 in
private def p2457641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x274c48a834c923724ec48d4cf793461c7267ac405106933ce00c80a1191533c61cb8478975b21645d64cef898a33b62ee871d12e3268c4b84ceb994220ca674c2350e59339e022825299cb1e4441a4ce387b2208a670c40d1069337e64b834c99bb1bc43864cdb869a2da41a548ab915601aa66cc0cd098a178266bcbef0d8926364c7898c99ab00640a88c8a96f32de43b14cd38976030c2f14ccb99961b12668c3c51045333e1e78822999b10fc4214ccb92d6261a664c1f3053921ee43d8a40998f208c10089d9198b243c1994cc3983e208a660c81f197f307c4194cbd91e2095265dc6c5104632e65e58988996f1bdc38e4cb586360cca659c4051085323e25d8c8e9963038c61d4caf84022e22656c2010e1d32ae3bb870a995306fc3624ca784461c7a652c34b1947278448ac9c7122932864f089a1938e268264fc7a30ed93276202883a9937038c1c281289933038c0944c9792e6263c48c4c9592da27444dd4c9384020cea648c0cd0bbd323e3c8871c9833214c60c4c8d84821cd2645c5410c8d24e64f384611127224c49c4c898a821912643c7930e39321633f883299072094598cb3113293206262872098ff1e4c38f4c7d86f6120a63dc4a70e1531e62db887898ef1de44124c75819a31ce203834c98e31de44104c6f837202ac0814c6d8012239443ec9cb10f92d2e5a5806a98d703342f04c69819a0d3a633c31b06993196055833498c70f1c230405980b21fe4525489b9136015a43dc7fb1495016602c8809149501660438a4b101a016243cc87b10f1318626285dc98bf01ac3d088af130626d262ec27904fe18bc31681350272149c2918b4898b72eac3864951939225421ffc49b0ab212da1fec3ff00ba0ff24edc6ef0de22c5c3d18b1c912b208c4e6889513b62cf262cc38318af08ec13943f987f60fe262ac7af18a708fc3964c5187060d62613c4df184d313e2b284b680b71ebc3f6405980b2016c044878f0fdd31366258adb0e7e29d2625c7390e7629b2624c19b034e11fa4d4c58f0b061fb2315c825139a22544d489b90ec218ac3fb4849886e1ecc4244c478f62169c3f64c45886a2112621c39703a604a2620c6150dd530fe26a872a987b16c43764c3b8bfa17c261cc69f0dc52e063d78b80986f1d0c3964c358432094a619c0bb0c1e0492618c5b10a3530be3f782eb0fc930b61048c2b846209c2614c23306b9309e3d6872a984b1d143964c2388362fda610c81f183f2ea44e64c1d8f4a2dca60dc96b11d5306633f8c17882220da60acb950bb925be4e3896e92d727744b54bcf97162642212c06b084a22b44d9892c9257131438e45738ae624aa5ddc38f177526161c78bce91632614444c06b111222c2609c3cf075d26764ce89dd129130462da86790c5d303e24c84e2981b1e744194c0b8cee20da604c151078523c644988f0980f2ea44c84c059806208a3c6c78b0f19300e598890898031bbc38e4bff8dde1c825fec42906b52fee11d872c97f310fc1de4bf78cfe20da5fac6b317e71efc4204bf189ae1caa5f7cba9130d042601280230042042419d890711852fb61798078925715d441943e392560f8a483c9d1120d2fae34b85ee97d32ea441a499393a2264a5f3cb4711d52f964c788c697c71e4c39249119222277449948cb9392232a5f0c6010bdd2f7e41b858110692f76350884497b701ac09e88a9119b272c4664bd98bba15fc4194b6d8d4a2db2477c3c91045223e44788ee97af1fdc48289dd13712f56354853b0c8d2f4e4268bd18f56210a5e7c31708f12f3618b8480979727444e7488b8c9a222c4e7882297932ea44824bc784760d725e2cb4712092f0e33b85ee97830dec1ad4bbf8bee1a842f74bbd8d5a17d25ddc31709052ee63c8872c976f0f1c1d64bb587160d725d9c53d0c8d2ec632d8642921f224c4874b9d973a28225d7c39917412eb63d5884087f30fe40314bab932e242a5d4c9dd13b52e9e18b826c974b1aac2fa4ba38c9a208a5d0c31704e52e7e261871c973b1fec4ff48e7938a239a5cdc3ad124722544914b99804a008c19b494f89ae2e3a448c891129d2e5e26485dd0b021c725cac96f138e27825c9c4d70e612e4637b87f68d0f16d434384c90bb92e3e2fc85f091f326cc47c4b8d863a0f3c1994b8b93ba26725c4c6ef0e192e1e2fd85ee911b0c6c4ed89e1112a22344828933122a0cd423080f906990b461688280970b25444e4893e96eb164c5ba4b8385321dd25c0c7ad00f12dfe3d1877496fb1bc43bc876096f71bc43bc8b710ec22de64e68b7793ba26a25bac2f700f12dce42d884096e30f64428882096df21644224b6d90b22dae3d8884096d303440678b6296cf0d2c38f8b65922e268e4db89a296c7089c1148b35966a00225b0c4430d6a212a5afc85910812d7642c884296b705443214997911e265a5acc0cd06992d5e111834a96ab15a43b64b5390b21e944214b5188820f0a5a7c76f0eea0b2c2ae8062969b07dc0fa4b4b915221fe02b887f113921e643c80089693002402b88791392226a5a3c9dd12211e363c68062968b2254262899d0e392d0e29d8b418d5e18fa59fc3e507792cf620d883496770f644104b3989ae17b259bc4cd0a6e127a59ac06b10fa272c4544b33915201aa598c88d13a52cbe24d876c965b0e240944b2b89761c82594c0e30be1) (ReplayFast.packedGroup 6 0x2da25b1c03716c534ee0208d3a98df0dcc6374be38dee2f8a6bdc39d1b1134de1ce8d7a9a670e1469b4caf8e7632ba627c8631091035601a80d4860701fc181430180fe0c020e0c07d0381071603e81c4838701f40e140ad804602b2102c0250409035e01a80d681a700d4069422d806e08b2115c037045508be01b822e899700e426544a9804e12a2023c021008d168604085a08b3f02042cf404980420122607c2bb1b0502260448d328b67010460744e7805e313a272c04109cd138602084e089c7010427244b58082138a18cc02f0969014601d805083ab02242d940bd805602f205fc02b017d021e0438318810b02140ea41db810a076a026c03b0099077604281dc809f00ec02742d1854e0b420ebc08503ad2dd60208b7481db00f407640ef807a03ba079c03d01e503c601e80f0849700fc1254245807e091207ac03d01e9030601580c0842f00b410b41d9810a0762124c03f0491093601f824c848f00fc12344b7805e12da259c02f096512e601784b8842b00b410a4211805a0842109c02d0425083e016820e9abb02146ae4d858056361268ac5591a290ffe01783fe9b9718042f64d63837e0dcc2304d5982fe19d45c0c0610805273e0258128915314ec31f405980b2288c520842b085a01e46ac89cf062e2e043a288a90fd92e4626f8734937727444dd8b90939f273c6ac8059085e2bcc5118a41085610b403c8a011ac6213c6e44d6f8ff22bc24e7cd5900b2288c520842b085a01e450089cf1ac72ba4577831707321d3c40a8dc30ffa185c309804f04ea09cc1648d62939f35bc4e78dc995e2371e3fc8aee939f273c5774dc1839a120a4e7c059085e2bcc18b8d5914462904215842d00f210143a789a90ffa370441a89df13a2273c6e18777103e19243268ae70c7e37162ca85870fd9370e3f385890fdd370618b8a2314820164215842d00f226a4575842f15e610a450087910f261f9c576878917060854126826c9b7f14ec3db876c9b7b14ec2cb4dbb86d22d624d7c9b7135d36e621088349b6f012c0954db592a214a26d9c3331213271c4844db18d122b9a4d5c9d11355365e0b6847c91531614395489d9b361e6403588a9139622746cb877f0efa015a6d7c28905f136b60d283bc9b5716bc3744da9814e040a6d3c7870f12018a453c8a700d53696297876c80b301645774da3857e0a726d0c69b1089367e33b8844996f131465b4d9d8b321b226cdc6571b330f844114d979042207c1f083df0caa015a6cac2e305c20d2a6c9c4231b231a1441b4d7781560f8419a4d7382ce0cd2451c0571306228a6abc689118f16d42ee46db8c9a2b9a02cc8c71aae2a745118a4114020e646b98ae510e21fe4578874f00b22bcc18b847b09020f141f283e907ce2a1403186db109e2ba40e98a5b009e03341b48d768db70c5c2b18ae50732288c52088150db6277c4e889cf104231c43bb8aed0fde1ea43d386e100f2071c30e46db8ac61e444198c850cee1a245748ae70db61b8431f855d0fdd363e37087ee8ac71f9c2b187ec80b31d3c43883991446210c42288150b2a0c5c02c8d8d833e12026c5cbcb12d935ce1cc88c71446290450088710e9e0c5c40a847b0902180430487fd07ce357402783c31b0609d2463c8c71adf0e64577487d90fa00224a1c9c51285355614b83ba9283272c4a048c7862e35546b98d5915de355c54e8a5b08f60f945428369063612040d783e7078a03345208a010ea620546bb86130086357408383c3118e360c4c7826d123235ba6b9c3171ae536263a98d878c3220526b9ca0115de1d4c6b94d85813e05bc05f4d8383e208526c0c04b024135fe0f983ba9afb12ec3954d7b809618640944d798c9a207a6bbc31b04ea09cc0fb821906662f141a74d75819a296a6b9c04b04ea09cc3fe81ef042a0b1c15d83ba9ae31cc46b7c219069d35b611386fb0e3d35ae3a98605102935a63c988329acf0a641dd4d65899e17c26aacd5515dd358e0f782149ac319dc2f64d5f8d56212a6aacd5515c935760cc816d03ad356e0e5814f035935664388aee9aaf35641c18bfd15de29045118359046628044388d570e9e0c5c40a847b022a1ff40bb83e703ae0854309804f04e935661c18bfd0336355e1c18aef10e22f326aac7530c0a21c440a4d538a72127a6a8c8631089353e2da8ae69a9b21d42d887ec9a97169c28b4d4993c220ca5a7c3c3077605c45a74d4784760d626a2c32308360eba6a1cb3d106a35062068a98889b09041b0444b889a01cc2254cfd93a6262c32b8cfd104534fe2118d3d8d2620da69dc4e10b0a164c3f44d398cfa1b242b885dc9a6f10cc06f835a9a6b2aec1e48ace9a67158c2d940598f4a1ecc02c80789a6321546714d2f86d634b61918407069534ae4dd87f696cf1bdc5b34bed807e2fb2694c7b31a4f11044214d25861a1ecc3f64d23863a0c6c54b4d21888e1ad44224d1f8402345c6574d1d946201e268dc1a70be9346637786f11629229e4e488a69a2f2eac1994d1589361502689c71d179e1c2a64ac7f7192a1772688c31d0665343e21f83609a1b274c4124d0b8ef2207a684c7a30e55341e3da88409a0b2cc43864995938e2652462c9c7118933de67b89e29a071044680c31b19c60d9467c4cad8dde1cec656494d938e253267fc5f9167133f60b086c499f71bdc3c98ca699f3)) (q (ReplayFast.packedGroup 6 0x107420f831d1cb2395c43f83cb055a24141d8896b027a1bfe2dc80950bbd08be43f888711ca23fc59988d1181a04f4181800504021bfc11782509cc30c741e58335110e023c468813c9cbf1e0c43f4e5d800a001c2df4e5793c2262c46c8e571665396e7018aee9cb327844c588d11196228446b86831caf15cc0e086c89cab20dc72289e09ca70c741e782dd075a39144934b9b87960ab45cd89049ca318247004e4f9346237a5ecc69117b139362bf85dc982b1a4460a8c0c9c971d3440a4e49999e391e4e98e45921227222bac6c510661b0c0d7857508fa120445382c311ae10040ab81c09c571a0c7154e438e862fc2720c6f50de621f206bc09501ad38fe0f9829a9c7b24144838ba917ee20dc57f86770c1217bc71d80e3155538ee48989df069a20dc5e1c0c3178538e61cd8609102a34cc07185ef0be20d6c1ae86a90e4e10c400982469c6f2b542038aac9c6b23844c8870c9c67090426f8e1c9c6304b43214e2f85ae0b84128448d891a25a2716c20114f137461a68d951ba20352715c5730d8538a627586c89c4f37546c486c49c4b181428e4e23851e1dba710ce171645387e0cf847e9c3b0054008803e9c370cd40ad83ae9c3323d45994e178ffe2bba703c2010dde32bc3cf8e0682b30c7420683c702b1385610087129c271fe4708c7fb15e137a64f3889313be24944f08909063a10341e38de897b70b745ed4159866a0ebc22f8d6308c2023c0ac82fd015a22dc4554e0f8b1a3452706cbf71c1a0eba4aec95d0b3d383649489e687970c741e54e0b81c60492704c5bd1101381e3878b330aa221fa702c4eb0d85380e2fe8e0181c617ba6ffc6fd1bfb16ec4b44dfb8442087459a4df98b3a1b0a6fbc0e306b50f2e1e581fd066537d62de85bb026e2cd26f9c951113537c6493897b18ba0eb26f7cb95106537b644989e69bd7166c5a54de9866a0ebc6b1846102b2023c0c2813d015a22dc4674de788360d326f2c6f70f2625a46f1c9df106537862c984e09bbf16140ea4dc99b921fec3ff8b229bbb107c20e8b4a9bb702b444188b89bb304e45a44dd7916e227a4dac9b50f413756040807d0d91374e18e89689a3f347c09d4dd1917e22aa6e7c9f91b9b25a44ef4d898382221c46d4d838dde25a2544ca890cf22a1a6a0cae915ce19e45724d2b91ae07025e4c40d138a2f2441b4d1f919a2cca584c5b50bbd27161e389c495eb2c2457a8b030d122bda57ac67b0cfe2bd2584cb13160219e45844c7f86460d2a607c28b0ee129ae587864d1609293e35986b5002928de2c385910a3528d620383c908bd28c614c8b4e945b2aec5678407075d140e28185090fd128ae06685e2944f0bc417a81f4944708fc39a4a1f8532369c3b74a1d9b4e1db250dc0770b1a1dd44e1829a94331d0c3954a17808200f42f84a15835203ca509c59109c9283e37b8c7e93fb283c4fe4a11881a106c54c4a0f906e27e46a04a078ef22c82502c1a502a5280e68c8a018ef21c2a4fecaaf182e2a5a4fdc6f10e1527e620d883693ef01cc35d49f58f961f543b649f3835203ba4f8c4b10a2927be256851493db06a407a40838106013a4eec9dd14d60db452749dd86ee0dac52949c790f619844e349d181d20d6a017c2b90edd00ae015802f0ba5272e02f81528bb7010401f8734841f176c1a741f183e2083a4e4c2011719271e31b86651386018a4e2c31d06e2080419949c38eda0afc3ba49c1837e0ddc232420f8576083a0ffc1ff171126fe39d8d1e937b213c642401d940200724dcc9fb138526de4fb89c09367283c4df498f940626f24c1ca0b137125f650889b692f3281c4d9497793fa263a4b9c9f5130524c6502897c80f327cc4bc405193f225da01dc9f112e500a6014803a806327bc018401f803e24c2016c02d181d013e0148050809b00a402640498052013a019c07b0065011e03d8048806700cc02340498066012200ac01500f1004e00980788023004403c401d944600724e1ca1d0039270650c801c937f28d400e49bd944e00724dcca31003926de51b801c936728b400e498f943e00724c1ca17003925f6515801c92f3285400e4977943600724b9ca13003901be037801c80db01b400e40418082007201fc03f003900ee01d801c806300c400e493193da0072038c071003900f601e801c80af24c402b400992620022035c98300d522164c1888492af260c4ab48a193662282443c9b3110d220e4d9888292ab26cc4aa48d3938a234a440c9c51101238e4e288e2917f271445f48b7938a22da44cc9c51131254e4e5895291eb272c47a48b5939622d246ec9c911b923ce4e488f29177272445d493d938e24f2457c9c7115d25a64e88d2a83db27440f6496793a225e2492c9d1124923864ee88e0915b2774456493b93ba25da0b5c93b02d524a649d8928919324ec4644555931e1552452c98f114925964c7897c92c7263c4b94497936e125a3fbc9c30fed256e4e087f6927b26f43fb48e193721fda46fc9bf0fed16fe4b385be91bb258c2df48d592d216fa469c9650b7d15564ad8554892f24f424b41ed91be07b2457c8e103d922b646e81ec82d723540b548a591a605aa035c8af00d52286456806a80af229402b489f913e015a443c8a100ad00264438008910b2214004488391060022440c881001122361b4888c9a271bbc6894b69806a) (q (ReplayFast.packedGroup 6 0x10141d4881715de1b6c66789cd13ae2ea44c68a250cf628fc5108575158928965128a4515422b2452e85751cf319dc7288af497332e6469c4e758ff629ba5cccb99148138e63fd8ae89733035c6e48b991ce62c143fd8e38973338e43fd8b989a57375471586c5114e057c6954b99881a107420d841f080a0c741e7881707522c143268ccf13a627344eb890912762ea44c68b991a220f2c19a81f9145e292473a8e779cae029c33d8e2b0d862ccc43f887d0a8a16ec3164e7595a22aa45248a2f0cf6298c1c285749ce7193433d8e6b999e398660f88369c732b9c3268e489c37063404a813c81af035c6d44df98ff62bca6d4caf30ff62c92279c59b098213ca5cdc1970cfa2cca525c6ef0e761c3a06bc0d714832ba43fd8b0e85bb1964443898081af372406b82dd1a711b06009807885bb0c741e786c105ba0d8c1b3837106ea231441b89e113be24244b78925075e0eb45e5831d079e333c6cd88210caa0ab43fd84918c462aa45048a2f14922b44531889f110e22dc46888f909222bf247cca4b1c0637dc35686a908623472469c013130523163fd875d955236a453142dd8d8206143fd8002830b0c741e78e1a8007188c18e83cf030a274c4e6890912462ea45cc8d1107960cd41d783ad17ee20d441b81f9011e0b74342813d119e234445b88f9015a0a0c3ae893d11a6000c5248e52830b188c18e83cf199e208432a8b9b149206145048a40830b20dc4f089df13ca23144848925131a2e6419a83af10fe221c0478e6112be22e4033818d030a02b43648107008a167a520ca2f1bf11b06311831d079e29044ff8a3f14422bbc360836706e20dd454e8ac514b638e4572867f17ee27844ef890912de2f2c4928ccf1b3620841d786550f06226c443889f119622e4248c6ff015a04f419c818d03f2178c2ef849111011b0618e83cf0d822a7472a8e1b9b36274c4e689091246386a72aca3f13fe188c18e83cf1caa20dc4f089df121224545e58925069a333c1d7818d0caa398272aca21147e27fc311831d0cfe37e47298ae51796296c3048e3a8d83288451f89ff0c460c743608e571ca6395272bcd9b180635da729c6830d0a0c741e78df913a62734484892317520cd41d783ad106a2f6e0538bda9bf31a0c342831d079e333c4108655173621fc5998e53106a27844ef8909124a39841d74b9b863a2e6a360ca3f13fe0c741e78df90cfe2fdc4f089df121225bc5e583cb066a333c6cd86c10caa375e6eb80ac9bf3296c1a18a410c46399c57286771c7220dc6f48ac481af035c69cca6f0ff629e246cc9d7131a1b1245dc6551bf1042645e8e57166625bc2bf85e30bba025c06940d79b9239ac3fd80d706ea0d8c206841b14822a745628a5b1c722b9433f840d158a28fc4ff841b1c8e107420f8405063a0f3c40b83a90212274c4e689d7121225bc5d4898d106615d432a86570ae207f419c86c1015a22cc45d88a701a615fc2f146c1811a16e42ef457190fe1b0459941098cfe103420d8a3f13fe391c20e841f079e333c6cd88210caa1ddc3c1887f117a236472b8b33038225bc08489e5131a1b2469c85710b72034c2f14109947e27fc419889d021139c618a87ee9cdf1e4c58b4e6b9b920ea406b8aef08362aa41ba8a631b5210345688a49145e28241b1841d083e101418e83cf102e39644ca890912de397c4e689d7175226342ba86490caa195c7318e6b1cdb2bbc1ba8a6306c637dc57e8201067202942e984a106b61c4406187f10bbd397e1b1837515de39644b7890908362aa45318da9081a107420f8405063a0f3c6678d9b1042195473189871752397c4194e6b8c222b7c73588b510fe39940fe83389cd7236459981c11cd3166c3644e6386ea298c5248a2f14120d8c6fb8afd04021e0c19c887f110e236459988b9038202b42dc8d389cbf0f3c4108ccf0caa366c5778e5912de242420d8aa914c636a45248a2f1412107420f8405063a37dc57e82010f060ce443f8887166622e42bf80ad011a178a72cc41b1552298c6d48a49145e2824206841d083e0f3c4e98cfd1cae333c41086551cbd36a633b867f1c062bf206bc22f01ae1fec51f40d79c8a035a360c6831c5615cc32a8d890d91035e311892713a62784731890d17ca39647238b9d199e19541e788211b36188c06b8833079e20843bb840d083a106c20f889d0d821fec084ca9d158a2bb41c381088d83107420f8e69166504263c8856d181a2bac3a0872b0fca1db440a855709fe075206bc41d0836107c18e86830cfe1b044508b3302122344460887f055a0ec409e80d71b51396672389d3199e19541e788211b361fec72c4e69999e19541e788211b36397a72cc40d0836188c52089ff153a2b1452d8e591c722b92733ca9d14b639445724e6393a60c745cc8e631c8f1fec510422f9c8e2924722822e9ccb2bbc0568a63012602342fe85df15f908be5ce822e820b24345f28104845f28bc3118e631216223c48289e1124e0f3c4108ccf0caa19246cd841d083e3994419889d163a1e0c4f088330f22249c3bb840d083a106c20f8623063a221c468876f04ee0ec409e822f01362382732c41d083e0c741e786770d062ccc43f82ad1c620ec2731c9e1124e333c32a8d9b083a107c18e83cf1a220f2c73081f910fe228c1d88b3311f61a0c141889d1065396633f8927081a) (ReplayFast.packedGroup 6 0x1ebc1224edb8de61bd443c4105820a0cda76cc42f10be211276bc721019637ea76ac8e113993b4e2c686449da3067c0ec4cdd84063372767c05f00ba1e3a766c9710e4126764ce84f89d971d3428e4ec9898e132459a4ec79d820d32762c1490c893b0e24c84e48cfb19f45154ec192d2244a75fc3c3057a100a75ec3bd057a0f0a16cc2d903ce0a0275dc3d906e2080475c4cf988220c6c67c8b709d7326544848eb78e1a3ad63f983329d67067c0424eb1887e0eea757c54709513996732870a9d5b190c323817f0ab6018a755c6f5063e24f2754c3df0f062082752c03910fe3a92753c1a101d93a962be819716653a8e1a682df069d3a8611d838b04e13a7e0538321066933de1ec83731212265419d83330156029c3f9831f0e1a1c3c3c0878309462d22447c04b0a3100ae6e48b87111e00aa027c013002a00f2015cb870752372440b8cf707fa21d420d840510f62aa40278dc90752205c67b83fd170e00ac577404f809e298a72fc1d302551a363468c0c99ef37245c38cf7111f223c5318e458c1e2bba447c40d083a0dd4577860b111d37a63d1872c99ef10345688dc9102e106c2028b8710ea201472f802b90f6103420e80f706ea0134015888f911e2722015c0f710ea21ec1e785b11c8a274c4f08ccf104219243bb86e30dda00ac33b81d1039620cc3c887eb061e0c5403184b113e2174c2c880110179223e1ba83cf063a242c482890f111e248c4ec8ccf1042154c5048a4915be01141008c710e7e1e0c12982551bd223f447f88f310fe057467b83b09c8b0dd47224e5f9552397c5314c398b5230e2027c1d3070a1204161840102fe05ec376812b0b62013a74ec5af0dd93a6e0e9838502553a6604e80bc9d2f0c543f54be983c60aa4141497597d22732464c15d05b9041e08388c912e93a5637c893c9d1b079c1284e0b83a6382a73fc9cd127618b273bc92913b1382e1c28e0a9163074c373469591621a52736c49d0b161382732c99711bd398e10082529cbf074c1c2847c9cb3074c3018c9a806b00e401a85e09caf095412982d3060539561b88ad099ef079c1414b398bfe2ce25c3cb871bce33da729c4c51c7b1c743f885dc87a7195c1e988229c43262c67e88bb113537a618182b307a30f444104d2b8efe208267bcb87152132e61118c7e8df71bec10e871e98cb126c2ac84b2970f000c6d44a0d99721b1a365ccb90d9523e646c8cce90cf226444f44bd837e02b206bc4bd10cd000e00180d71c710616484833481af035c47c8a6e82b32f2c48940d782b2000c06b88f9141a21c45c38e73158a2b9c1b88de9030a20dc5fb8e550cee399a5c3c3751ce62b145c38de9106d2f6e6018cce970f0dd451f831d1cae39cc4ff8a211ca528362068871158924ce601833491f31fec00148db8f3a130c67b8c0c90cf16dc2ee4491979638ea17ecccf19721b0a0acc15901ae000c4338a7a82b3000c06b815910ce2bc2117c6051671056618e8159092228cc5068b070cf6236c569840d078e0dc441b89e113be279c48489251126344419a83cb075a0ebc748845f03f204d409c82fd045d236e001887101ad08be05688b311e621e46ff828283fb103441b41598006035c31181fd09220564746822e82b32934519831d106e2fdc5ef86770d0a2bfc2fd8b870186236c5328e0315560d9c1a68e3b1c7a2d1c492893302b208ba46dc8370d0a2f7c41a8a4d1466188c18e837510e22b4c1e38e911cfe24dc49a8909124a319419a8bdb07591246001886701ad07f606b8003081a07f2117c87115a507f6438886715a5042646d863e80072bbc53c8e2101ae205c43b800306ce0dd45878455079e1d740848a6b199e274c4e689d712122ea40fe410994f2388406b881710ee000c1b38b0f06ea1d741b18455079e0c7408489e113be24244b78bcb124a333c6cd8655045e39ac24883ae845f035c710881710ee29e4001810913be2f2c72f8b0e821329e471080d7102e21dc0018367161e0dd43ae8455079e042466789d313ae24240fec98d106e107420f8a2f063a34ac10083388213035c710881710ee29e4001836715520dd453183630c9223e457e8b0f0cae19543ae8837083a107c2028833149228bc5048455079e0c7472f8e590212275c4ca890912de22d443f898d03fa398c19c8e651cd9000e5248a2f14122c3c53c8455079e0c740018b0514d619ec7398ccf083e10744e989cd13ae242449d8ba9131a2e3419a83cb03f239dc6954003845e061411780029d271bc458e4e91881a3a3e1e38d629d1b0dc46f44e8b81a61792744c04509ed236e0d286448383070445088da9d0f090c39a4e858a3e1db2741c23d06b13a060b7809f017939fe18e83c71ac60ebc73ec925126935ce18e83cd1ae539ee2a9887e98cb0c741e68c649cf309dc3b74e6b87a2208415683ac9bcf1fec5424b99883e10745994a458b36130427c40d781ae2a143fd8a4483ff1e0c0ff4a5d8646379a522c0d7152128e605a8180944b155c0ea4973879206fc23045759472004400a801312e5035e6d48d391732035c6e4836706ea15d45208e7315422c1452e87fb1cf21b6c735457594822e641ba837106ce0d8c06b8dc9144a1fec5cc836306e20d9c1ba8dc901ae2894462841d083e10141d4881714d628bc5248ad1199e27344eb8ba9131a15d2512c41d083e)))) (q (q (ReplayFast.packedGroup 6 0x3dd61b88f749d23214c7484a1b8b2a286a643c6f7190d07fe39d81fe9f7b1ebc7de505b90a2338a82cc7b50e693bae1c18eea9d5f12247574e3f85da38fa800c58b20013a9e0508ea6a0af14642c2851ca0ab21ec0098011002a24c24dcc87b0026004400a89b8987f30fc828505389aa28627c1c0a11f05414643d8011002a004c2ed504f94f208ec58b504d8166028a5f6c87b17d938760098e1ca097106c63f504987b232d61b28cb4a08f19ec32686c2a08b0ccc19d83210159410e68a863ea08310fc1ac503f8bc62e545fb503d81c60dfc1ae503b909e207a81cc3cf1e3540de4468c16a06b1a0c6065033879e2082818c4111f51083e1078c90a05f0a643b7502d87b23aec815c9d3104140a61198358a04f005c05f43938726184405d8db69d6f264c4838eb685ab118423282d5060140963d28863204710bc421502186360d3a80fc6f503c21c3280ec7410e5931b6636822aa0371d141394c378f5630da5f3c34f17ce094a6ddc31b1b7502f600c80bca033330c41a5017893212da761cecb1d86146a80ac2b1060139a63418e68a027214c808c685201f105441b500d8dde1c7a805c2412013085c0fa500788221bbc39d82231fb21c7a610c8530c9a3084801500584ea09cc0f78214a007214c33d8c16a003127425a4fff8bfa17ba7fecc9714553fee18d83349ff316d43448c609fef20dc7fac1930bbd3fce3bb876c9fe310146724fef83e60f0a7f6c0cb0d26177a7f5c3831a8d39362c08e4c97b325ac5d48bd888bf0f2441043db87b6117a7f4c41116b13f9e29e863e9fcb147c31f4fe386c209841ad4fe182a20f024afc7790e19167e4af859e9fbf268c4f189bc9fbb3d042304fdb82a219127eccca110693f5e1b389be9fab0c741ba89be9fa725a44898b589b9b16d46e68f549afb35f42ee4fd1825604a404e80f49f9f1c3c3f983369f9b146c761851c842310a4108816f167d084602e842906f60d041ac83bb077a07cc0b6821104ae11e27e5c3170fcd316e39f820118b62712107c7f5041d3d0e1ae8f4306b53f2614c87729f8f0fb41f780629daf2e2c4b58e3d0bba178c3ce87f10b6e16e476b4e3d971625ac71e4fc58d5a05343214fc38ad205fc0314e098b76382268fc6350c5a063c0ae8d1e9f8326544848eb50e1d3efe2d8860b0dc53ef63a28fbb84721cb263dc78118f5058645d86c30d8a166c0b08b4a9f7310e44224fb78f823ed621b8842947728ec0098011002a26da7d9c86b062e1fba7d8c83517be062c16b8b329f5f1d141224fad8b6221d43764713804e00943894fab8e063ad2769ced30c852556295895511a13c1e18d8f069f530c6c1b2834a9d5b05ec05e400b80163ab2027c00b009d38ce0058e329c3b002c70e4a1f8016287a518c00b146101be005806e943b002c50e49c78016271a036c00b00d900f6005803c80e3002c038403f801600fa50bc00b142d010600580408bb7002c2ed4b4f80162d3a6d3c00b1b4d1e36005878c87f3002c1fc40638016018a7d3c56709653e9634488329f4715742a04fa18c22048a7cfc5590a7d3e760b881529f370a8c1664f9982ea11fa413c3d9104d3e5e3d1872e9f2b0884717871e9f27002c01f803d06360c744db8d0f00a13e460fd831f066d3e3e1c1835e9f1b03ac1ad4f8b87163e263a7881497b72f6c5c64ee78f723b9a7c3c7b510853e163c183db10413e0e0d080ee9f031f243744f7f8e8a2fea7bec3d504060cea7bdc4c50b6a19e42ee4f798d5a17ba7bbc4b50be93dd61e3831d137d3dce34788369ee303ac1b04f6f87c202ac19d4f6d8d223032793cf27048d3dae20288369ed3054c3214f2785ea3c9a7b3c5c30c853d9623e87e108f13d762da8f5c9ec71e4c41a4f6189461bcc3874f5f843209c27aec6890bbd3d6e2d487e49d4b104c7524f59912e00ca7abc41516953d5634488369ea714ec3d3876c9d431d247504f518c7e16543b6418b8312062c41b4f4f86ae17d27a6c43f1e97212c3e588449e930e140718bfc9e8f10fc4254ee190c63b827a2c0850dd53d0e17982469e832f2c49a4f3f848e0d8279cc8631e713cf60cb84249e77072c3724f39886a210a79ac2df1e693cde0f481e106653cd6169845e9e6702345a44f3187aa0ccc157845e8e6708e43994f2f8f56212a796c1231da217ba763c4071d8d3cae14b83c29e5315f438e4f2785da1dba792c6030bdd3c8e14b87749e430bdc2284b51852e2d4278fc3d910a2117a207c31b06ca103c068834c9e0b1a94631c8611081282e34884c10bb9003e1b2840718c5003647e830080170034005800f1e0a282a78ec39b0c32392e4388e4a9e3724cc4104f198f5e0bb43964f17848a1cb278ac2450e693c4e3cc88a69e23108c1a68195106d3c3e3c08e150a9e207a786c14f0c853c2e21180c906993c2633d88370c5e101409683bc92331a2448c896319213c1e3778c949e0b1fec00e4e5f8c2e397a781c01d0ff6260a686c93d1a193c0643188429dff15ec77ec4890a51334666883bc9df70c3c23f4cdf819a337c6484ef981a2177a77bc86310813bce0a78ef30c8d3bd6358863e9de71dac1e14ef188723542777c5fd01d9364620f8d909ddb08e418582f89dd708dc218835e9dd3080c1994ee7852e1dba772c41106953b8e3d18e429dc310d45e84edf8f5a1cb276ec72b0e62) (ReplayFast.packedGroup 6 0x214459250b9841242e2620c5b11881462e3da884a81cf039c2fa5189841a0d02497c92f084d376609a8dd8a297135c8a5518785e609128c2c0db074d460e0d283c307c60af414e4f7184860d847b885eb144546061e7903322ff39dc1d74bdd81c6180c2f98bdd1082111c5ba4b5d8f662d728bec5f920d545ee024826aa2f308dc1b05177888a111c00a5175846e0d7a8b9c30b04d544963df9124a2e3037c1af4c258f5630928a3c53d0ed943ee26e80409ee33dc41b090fb228e459401e4f71888e3dc28b7c3d908c145b61c48083024545ae7648730a2d31cd43d687af0025459e075843306c1459626e8734a2c710a41de516184760e0c3a28dad1fd5457e17487eaa2bb004400a897ca2b716540d582f70025456607485f4a2af1ee43db9084a2ab1eb43d79084a2a71fb43f282c5010d211e3d58846a2a314f414d514f89ba137c00880409c6323bc1d786491c61222e1e481c1111624d2027c7b30f62013a8a6cbcb1af1452e3a5872ea2931614270484790c6211a8a3c7bf0f82421287fc69d21fd45163d4830d0fd1450e1cb81d302493c4e3cd8f12a2830e145fe4fb38e8a3eca89fc43910853ec669488430f624212798c7e10faa0b321fac3f707ea018a73dc6430c7e052429a80628e372144208871b0df23cc2159c3d910a224dc4e989e11e3e11845b88ce305663ec40b18e7a9e6f270c71f4f33871a0e2c0264eb38dda3acc3714f3187b20d9418d883513c2277c4f38909122a2f2c449834b069a338c59d8f31066a3cdc0b385531e6544f65d589c899d71e4c6758a0ea27719a46d35139938a1bbc5eb4de18e5a37843985137809a145289ac295002544ce3e08842a2631f7c373512f87d20f9c03143f387e60fc4031512d8a462d2a5bcc6f118e21de45bc512b88520d627e1c7a70f52004243dc87b1f85002e43d800a809f21ec0274e3390f638ca50fc87b143d28c643d8a30943b21ec50e401390f6004a008c87b0021005643d8014969f21ec5a74da790f6369a3c6c87b0f190fe643d83f8809b21ec026404990f601225bac87b16e9018e43d8062a25321ec1dd83bd0522052403151278e861eb4892c4d50e5d448e43d8e1d0022005400980410e5d44863d58c370e5613545f64c998712326288fc87b0cca1984031411386b2044c1b0511d913e04bc455495f8de2257a88dc2c7042944661c48df6a22f0dcc74f511590c22f72469c87b002a234a68ec87b0d5e1ac468e4a4f90f6293c35a86b30021293e43d86b50d66004c5278982a227210c7648360a2232e2c5a391050fe60d3a82fcaa304462c2a7e3c87b1f8d3e063e38f808d8321ec00a86c09b5b21ec1ae873120be1cb222bc17321190f8e0d58dac85630d9c111873b0dde0804387899113362e2c5a388f1121e4034390834b069e3e541288333066e15fc0c982b108ae059445383e2a21f006400b84b700c20852886c87b0cce19a4031510b90724426650900ca20f1984322429b8ee61db4178829a80a321ec0098011002a0142882c2230e7a1c827c4c39910e23e224b8c9710bc5440e2c5849d0a7d440600d8539053943fe43d853500c6197c0a18642a1fb1d243964b938e962e4a87dc0e906c143e63e0884aa11b068484650f78dce1f6c37250f58de231c43bc8d0b0f361c3463d8169056a221c43f898116661a143478658a1e705241e050f185221dba877c31304e543b63a8851aa1d71d4451b4fe98ea23fa2874c0b301ba0492873c1ab0346190a872c8751f95081611182270409438e0e986eaa1c31a945b550df8ea21fba86eca911bcf1ff46f350db81ce01b286cc1a701453b0e76190d790f609a402650d58fca434e2c18a24967b277c59e50d188360c8c1a950cf870e43360d481ab06b5432e15c8086a19321ec36b81d11b4e1faa863c23718a1431604c813aa187204413950c18e8242ca85fc2770ec542f63029000a177338460f845ea17308d413850b784861cb285ac96913be20ea65fccbf1a1542ce0d5872d0e5616445f650b1858e0eea857c693106e064c2f250ad898a1e4c68950ab88be42a660f81fca14f2f2c22f50a58f26401a62fcba9127620dc419862d05c615ec62f50a3870e0d62500c6f11401428629d853d09c1427e43d874d0b62184c72586e307360e640268ecb0a361264273509d8e9a184c289509b95020c8c53f50998ab61502639c36518e5425e76a881ea12b069c22450938c8e18fc0b98152a123144c24e84e4a11f017433a508d8142054a845c87b108a417c4205089950629fc5288a81210f0db420381c0a10b21ec008804e8db71b6c574508387fe191c31f81730aca19d2840c23706b141fe0ec81db02ea012c093507d90f60a5c5a7507b852241e60bd8402a0ef0e2c1e181f3048d41d60d48ec8a0e7111483650718d6641be3dd8840a0db1ef4421506b89a617b2834c87b0026005400889b2a0cf1394832c5190a36157c25b506190ba41845ee506385d209ca830c87b0c021a842f788410bda417e0d38b74a0bb012c13a4fe9809609ca764c2f51c3939ce07585ee9c3b21ec70e4571909e15c2015c329005537ee4278e7280070ca40014cdd86da3fa2501c75714051dee3bd8cdc8cdf21ec0b780628cdb19b402f866e8057093c015403980723b22001c82b000533e601b8dfa92e70d9467c41c190aa25ca03ec07d0381)) (q (ReplayFast.packedGroup 6 0x457400a9069137225e442891b2a3971fec33b84051403128450050439a2a126c038405194ce1ffc0284b018bee4832028ca670ff6299c87380512396114c03b82f705e6410c907869724161cdc5805215963a2c8c56f8afd162e42b63bc90ac960310142508803232204b45808b22a397483c8e58a6721ce10c43fd92150d32481a8d9c6f10ef246ca90aca672396483c43a8fbf18ca18fa580d1b9157a2a444c8831d1246304a571cb2716022b8c5038b1b24271314689520f80a2483c53352118d5200540088a169403478c500520f8ff61014250873723c6473c8f18745100647ba906c5ef0bda421407491d189b201028dec4fb2379472e53387fb14ce439c028844f05ee0ba4821807723a21a5c17984a12416472a902c6d12409472e39b91caa4171d0c8de8734a40b1b4c3f551d1a2b61fac3fd8876a08701dc82151bd893213827c9c0a101dd371e4ea845f15a120fe58f8793163101465338b4d080a128439b9191025a068c6e386af107e20f434d915b22be0054008805120d225e43bc86f10e162644491880321ba3e4c609515b8a0a157c0ea4dc794ce46445a6863f1a2a15642c7849b00ee12cc03882a3028e018c40188410fc21d44431821307fa0b32533c3ff237a299c6e3880715dd371e8ad882894cf46f46e38aef240a0ea41ff91c723ca101425087370e9a1d3c3a083190972020c00a80610c8a18fc35486990b2a19dc40387eb010e11bc21487fd23a2467c6c282b10242299c8ea89e1106e48264278ae8a40f0044469520587fe471c5a0801500220c648ffc74d11a5371e8de83ff080a0bdc22082e90c7e371c8ff520395520d945685201922a319c55451ffa3ca12848fec6770e6e1fac4268807140147764ee8ad09403477450051bd87fe471c8de91f513971d34577416f8c8a005400889cb096d027e04f816ea3f7304c49487f6a3ef2afc5498ad3138a29ea8fac319097200644e551e58a0a157c25c500b8abe1faa5a6d00b21ce004c8f68b4d0ff647928f9c9950e1547c654a8aad14fa2c6c56a8a0706360d9c1ec89bea3cb47945a687ff2016439c0098441085610148f98737094247c28f9c74323ca402c5a690e7002647cc00d84b300c247d28f2d00b21ce004c8f68b4d00e60bcc17791f703ea005c8c8815300ba200c8f251f983a2018a8fbc0730036005c259805f02a646428fac7451006085a8f9c2f323c30a4c0fa51b18882110c0094b4da362402c00d84a1096e0ffc18c855f0c7e1d0c3a681ab00260ba4220829317da2d328adc3b50c892d362028fc922b62d348f051f1a392473a8f7cb87157947b617b91eb85de1dba8f4c925182546c600d84b707fe017c8d851e790ea1faa8f2c751042d478668c86770e6e1fac426870f23bb26445d48837164946c68d891c78356068c32051b1802e054c3225111888e1114009500b894244448e391dd23c21424282900b0a761db48ad863ea01701d403b8453002e101439b8ed302a601740b687ff053e200c3fd900b23ca1a648d851e58dca46c2805c74b201505be0b78152a3c746fc59251e180ea444400d80170966017c0a98ed2a3bb471c888807700ea005c25086af168618fc769852d0b1e160c0a9805d02de05b43ff91dd0a12142c37288030ff643744208743053e101439b875110c6085c22481f506ae3e8459191e1126a29e455e8b0f14c62b4472a81c0a3c3264c8e951df863a304a8eec01b0965476e093812902ea02fa8ecc6f70e3d475e57686f715d5417e82f8a72a38f444403a8017003612dc02f8153237b0ffc32251b1964a46fc8e35111a37a1fec8d84a6795c629f45908b2716022c6c5568a67098a280c11180cd06de44444c851d5932a474e68c91cd8e1e280c547820114ed46c68de87ff239a16348d88699164a46fc33b8405106e27844ca87ff0e6e12847e48a01963a280459151d188da11a43f551bfa37e2c8a8e6d1bd1da646c40a4801b0e6e18fc296853b0b1e160c25987432399473e8e38b24a39b018c3ff840509422c948e583150fd621348e351cb964a10148e391c9a31a2c8a8e3cb1d162e2c8c7b18c071405470668c91c11cdf39bc58e51b19da6052403b807500361cdc21f86af16822d0c296858b0b0612cc284850b0e861d442f68d19049646c48e2c8610dc546c600b843f01ea006c259842f0772101425081d91006174486e81f51f4207dc8d889930e1d46f600d91bd23871d3418c51bd8036128439b84b707fe0c64030855f0e861d448de51c1906a27844ca870ea37b3f2403b84050c8a18fc1dc86770d321abc2ca91c103ea085c4008b25237a2c8a8e0c4050432092c21480870fd621345928b1722161e4c58e51bda37a46fe4278b0ea37b20dc4f091bb932a46e65018b1c949b021c519c8770fd50ac65198a4d163229ec5558a9306360ac28dbcb2715fe19fc58851b595fa19fc58751b3906e301c38551b192262aa45318dbb15f946be59d8ac4a35b1ffc25b51ab829205ec1e051a996c60d2a8d3c565093d469603185351439468e3b787871b4e3f1c87951a185e611428cfc1a1014203d28cec05f00c21002871c87521c5105e20b84191665466e4d5899ea33308848cbc7970e3d4576009915c9d3b21d474e51958616464e2188480a0370c5c80d420f92da244c10751919da63454322518f8f4e1ea4842518d95a2) (q (ReplayFast.packedGroup 6 0x14449b85050e86422408483ff100617445a287cb220e1a7464f5107a392492c8f74b45821214d4039909b0c8606a434e80a3168a293284dc143029a2d140315089a39242243c887a91f861e9c764918f22ba1b0482a89b906c2401c51d50898eda1dbc29d853507fe44d440185d107fa481c03782e505161fac0318877028e190c36c81809e030d841ac91850079327e8e491ee990b2b545638c8515950eae31f83ab0c8924de6328c9f0ea9044e08984e78b96139a089c16f0f4a0144780811300a205bc84d850909f648bc28292410ea2142c3d292330eda3d2c1ff86b10c7a200c2e883fd074224dc7e88181142a46940518e23130524de1d081af03b6049c0618abd14f22aa45688a91080e0dac0079201126d2d16711806c822701440b78b452136142428292410ea22d0c3d28f391e96210c35889f50ede0ffc31e88030ba20ff408991a51c460a2c7939088822701740c08e3f0226076a84dc16f0f4a31943b65083880e2aaa689cd2321352d163a18f8718ca27d255dcafb161a2aec5fb4a2d86b60d6401e823d21091bee20d8a9c82df385c0b743ab834a027a151c7ff063105be0b787370546441c51687430ea2346434b867709422c945048a2f14922af458e8a7916462c5c57e91b90ef21e4c4c88d1317522e2c5bb84c7099220ec37d876317320eac43e85b91cc928b60b782a3220e1a5c77a867700a2128439b84b300be01842af925124aa1d1468c8b25145a21348e483170fd61e4484191b915be2c5c57e8b451321420e5708b1915fe420c4958ca11075495634c869d0cee1cdc3aa8b25180e472492980132415494e3d7830f23cd301e55e8b1d16462aa43bc89f9180e27ea928c6970d32345434e84a10e6e49443aa8645140a423492180171dd60c3411b82a105f21e448e78ae2a4a31914846924304860d82883c2a302de014439b91070a1213ec28287430ea24944250924ea4a3492427384b707fe191402f8061140a42340d280170be21aec03b8595048e29341af837b238d441e8f184a10e6e31942598319164a017c883908d034a49243a292150d52490c8bc8a2ca49f478c5168b24a1072afc20d8aaa854705bc15192470ea2420c43a8ef52495420e9249082a497142428286e28547492c77a863f0c86491c68a85590b060ffc284875100ea01dc7df86e5100605b41fe806302a6005c10982a31e61493655e8b1d15be29e45918ad115221bc43bc8c5aa497491c841875102de492640191c6a48f319425985650c7d473e8e48abd15a210348e74abb957610345674a2d957a2aa420d91ce82df01445168d350ffe3d2c5ae83ff0d621abc0b74d358cc6139a516ca2d0a12141492080511a6a218c7a58d1d0f66491618787eaa48700440a952418d3621843718ef58cb6139a69acd350e6e2c8c91984a11de9422684283609deb2c743bc8a03132e371c55e4a2d80a234d4250873718ca12cc18c875500be01842af8565220e2d0477a863f025a027c0a9908d0d36005c00882a10f660c3417c87eb04c2098c11b884d10b2218c4018ed102422c8c8dd8a2c9a6b1d0c3a287ab18ca12cc18c80831086357c425805f00c2441c42688590fc2218443186b11da21abc0968153002e004415082f90486200c1d085c71fa22c8c8ee8a2d12122af453c89c9152128b6493893713a642246919241154e34d45165241957a4874638523f9046342c69a5089a1122a2a91ec4410d5e005291dc7510965439e0d590e6a473004c90852378d5648bc5ba8840a46748cc591523595fe2a4c5558dbb14c948ce5688855161d48c60668d00a45f1aac2f6522d8772191a915c1a7210948a64de8ab4a44348749108ccea44f2af46678a90969b006429e8b4ca44b197c031504395da410c5795223939a2ea441a8b24a0873d8c575446d80ea410a235c46b08da1baa910ce77075948761e783c9150532e648a8abd14f22c5c65c8aa8a43747b4229515f85ee457a8ffd1ff1622214c56951ff90a2213c56551c7a3c647ba821c07708a5014682185cb00a1439e03a81a31a2a191a821c0510aca272c25c4b4d8c8e05cc0d1815280a34884873904323fe471c53b8051169a4874256921aa43b319490e51ffa1ce410c0288b4d1fce2d6c31f8c6500de01c48ff5221a08601441ff921d8ee60ee432248a991520042821d1c7169a014482190e70ff6488490e8a1b0021488631f853b240d48768e38b4d00a2410c8739221095a01c490e522198ca19140a9805d0535487e008921d8ff6234a90dc74d1305471e8f68050a0870ffc8e390432436286c31f521b87fe05ba821c2f70ed92c565ad90430c7d29de008858d1fb5299e56e8a77162a2bec5338a60a4330c748c052178bea17b43048ea6a417478c34c8015239700444c151b39d2e018a744cabd15220c741d74a67898a3a22500c31d078e0eba1aac12306aa04aa2bac077089101465a684050e6e299c8738051232205443ff90430c7e15d4215842f0ff6280434c88d2940319dc500457594ce01445a6919102a2410c31f83b50ffe05241dc90e7080a128439b91b30aea1144174806f095e018c166920b0e9e472a907c7931075482e39b91c9239e1d148e5c803042515d631f873708822d0434d801520d226e44c7897910aa1bc43bc870b132e275459d88030ae946ce33b8405094210ec21f91cb0d32) (ReplayFast.packedGroup 6 0x12640288b450e8a1b447a88fc707da0f942af900b0f5e46b63f582e70e69402e00a8087179d3d461dd8f5120130b942ac4f5180363d4414e46d1968a1d14089849b0c8a04240a480512016402400a87af0da201842af924508051b465a281130936042439b864502921d0c3a280512016402400a87af076e020c03184b9225e0b0c3f582f922b61b4410c82430d2e467c1d085d1024e4a52804cbcf05864022805c01b042640247a883090ab20b327a8d1ad00292d16089849b0c8a0424282814900a23d445a284ab00c63f1c1dd828905722f3c00a4b4580a2128439b875520162d1400a4f518226126c32281090a0a052402884a10e6e3d44255875100c64a0400d8213235a00541448309059946b65e782b907753d46089849b0c8a042428284a10e6e4a047a8500b95de2f3c257831300c53d463aa814900a23d44804c0631eaf12bc4024f5186262f3c00a8d4985120eea5e7c5870b2a1faa5a2c30d0ab24a224e5cacf182e2a9a2acc28905e2402c031450582123d448fc801487e70c2c1ea431985620c645e791d28633213c586905f141e2c2a0b7c85b1a51044e089874d0ff60c62089c11302de3d5c1f9923b0ab235221f9cf5700a2044c0b789cb0ed646f43aa850507e51dae7e4863d25150fce6a4855907e61dac58a89828ed7352431e83c305220a5c3b5806307d205ec4c18b4514ed3d5e0b7811300a2359c0b7811300a24a642ac91289a9319141db8772962b1ac40a88b5114ed272e0b781131cf60a44321814f0c7e14ec02883bb16b60b1c4c18a31144e004a1f8c7a5109505be08989cb162a05bc42692971c1e04246a4882907e20fac3ff831923ca1d4410b928500ee165404387ea9a93044c94b8e0f0c8a0524084816f109a46f49328b1513960144250873723c6472434c869700260a4c18783bb07ce018c2af87eb0f223b24804875103e34854571416fa53605bc0f843d584620be20f8d29b02264a5c70781090cee46f49328b151396014425087371a9246b441483bb1afe150c592886b10d207c48f0856d0d5228245178a4915222c7453c8ad1162e4a3c675820104420f5c1ea8f572381352633b84a1078a0fac5928a91163a29e46a48b16a537044c94b8e0f021246f49328b1500a2128439b929b0ea24a841dd829300261aa490a8b24a54346f4250873725014a7e5909287164d4a6e08992971c1e19140a491bd162a014439b875525360eec146806309622bba94dc4a125014a5e8de926502262c544e580510c7e4a5c28f828d07760fc41f38b2515222c745918ad1162e1e4c5bd5265962a044c0289265029e4a8494d929f0d5e21346948012a5431d446328b4100261ecc1498231061a0be294fc11324ca053c58a91bd1396014439b87550a0a4a6c357929f16ba004a94fd26502920ea42508d1d0f660a4c1dd83c5253a100c18482f9047a0ac49438b1ca53b1ecc4319244a53701441ff4b1582262c5470792999fb6260a94bc63f0c8615640a48062a48f053c1e151bd8e860c643ff81130e86491c63281090e6e272c3a283191fb601448de89830966018410b92910d321eb403b855f149a1aa42c88c6502123f6c0419293191a08646bf85c70ba203d494a812708e2048a94acaa915fa2a4453c8adf14c60c6c100924186ce01140668be6a37b1d0c6328fdb16821eac35591bd24823472949c5910b2a1cd2948d1e1047e004a947cb2514f22a4458b8b1d245235261008e550f263f046a4425b84b60be2946c9ab0ec54a2e14c83c29397200c4e58318a5134a041dd528794062cc463852858026478451382e70fd54a0e009823d23c14a061e291bb963a2c8c8dd89d318e142965758a6f158a2bb48528a9ca3c3478400951c58d36471293fc7a5234927de03b89f6a387090c1ac411382261fec8e14a8d8756464468a8075013d29d653a8acd138a2a328e1d1c30225368642e8da0a15342a44774a81904648745608a8120b62aba697c2231a5d49f6411921d156e2a046988aaea4b7487492d8a80a4f7037c84252798d2e18fa93bc0cd14b949d63f18480821b0d640868360a4e73874842835ea4e3028401e4e379c6e2b02914d1b5164932166428ce1157e48a455b526f8d3a190c84d81990f961f343744f518a763d42936c307059949ae89a81f4a4d300f401f8f8ea2f70e0c00882371dd60c2c06d917aa4cf14ec34c863ea4cb190c32286af1a29498e02483a304d5297e57c8c9114bd49861d883af05b60a0a92fc011028e497669a8062a4b70f645574d9782e2365a92cca9b18c22a9292bc23d06c149565758ae518c22b5a7ccc17b1f3148be9178a9ca4a30c8c5545249a0a2490651185da813b027401e522f880e2b128fcc76d05e21dca7c9cfa1024e0e5c0ec4d358f7a32e6145876e993f05340364a97846e0d641b083891f250ffe425863f0547163c68a416f8ea20a8a089c1131a6a05bc3ff84b707fe017c31f864502121db47e18a048a132abc2088a96853732e44f0411389ce0a6c089816f193e042429a83ff18ca48ec28492492373072c7d64c9f82de327c3d48fc30f4e46160098982993f0a6c089816f0eda14d41ff8c652476171c4018505157a327c883d1e3170d42261e783b0993f21d47d68e9723f124de89a876e8537139c0b7893724761d4402f80610ab2491c3228a05002e0a6a49bc11302de))))) (q (q (q (ReplayFast.packedGroup 6 0x22244b084f6a54347b49034c33879e0c741d644f789ee13e42a685a086a72af453c8b1d162e2aa41918cfb0446106c4d3891b06960d4c1b1836f0186298c0e98c3315dd254e4a98b98a53f04b4744529ba25e458a94cd12f0c8a1da41e0529787ce0afc1dd4e219c422c9294ad11f0c8547360a484029b17362c6984a7794ee2d6a5a0d1cd16814a3e3578b6aa5131ec43f55285887a10ec009528187860be40a78012a4db47b40d59206a4cb133c24f52538c8618fc0a4853100c53f963248fe4a49f05445ad8ebd077a191c88f922502fe156c33a52459d7a002c1de450d8dd214343734b37966e01c291dce7b244b1974912520b8c06438a8fed1ed23dd47d680085f4a3df1ea483e4f77802a42147bb4efb88563bea695c3df1a5547561ef8822a3a71e7c45351cf914e23f41814ced8f2633b28e6c53700e1471e29b8014a11f018484751ad910223da8adc2c7080544f62d48e96a263191c0a8828d0512010426c90a2a15b2c5c6438b1ca14700540a78646995b2c5c53c8cad1521420e59191bb20172b441ec8a90968b2d141234a11942238da804c6dd08fd3e76537822315392a3e5908a8f20b62b3a7b2c6ef12553d5e8418abe9ea3010401e85f2939744bc1df4971996e13144b84051939601442b2874d0ff612e2536cab114da2b6c54d8d2f15852d161768b4494cf2a445918abd079e46ea4e5caef0b960142434c6391d7a447a089c28d078501460898051093618fa403c6a90d5a0052400c6990d3a00520f8c3bb05ca11ea028c113093601440f8874d0032299c25c805f140a1912028c1f10ff2044c0f8849b021221a4400880700a20c668ff8b271626215456a405183e2299c089849b021221a457981f10e9e044c00d8a670ffa201c42691e5093604244348505075220043a0805109421cdc4e586a9002a0c3c40787eb1d920d6418c49cb87521aec03b824724123d5a403c1f10e9a299c25c80610226126c08488690c8a052440080511ea23d943548015100e1ff480489ca9ecb1d3c35d8077100e402a7a8c1f10e821d34089849b0a0a299c084886915e61d3c8f28d19075219dc02884a10e6e21c43fe8f510d520054187880f0fd61e447648359056220cc4f0899523993d467a88af29eaf428c1584a678ff607c2434c6af02de0052400c1f10ff2044c0f8880109361a743a687fb23ea1912400c11309361a7434c801523f21a5c02881f11b421d043a7874d0032128439b886910021fec5338af315c7301c5784a678dae0ea4437830f03a61ff43f589f30f223b24571836114ce0ac27a8cf5115d9299e68c91cd133222447a88a669b6b0d9c634c31b137d301e4288ac490d3044c34e8699002a07c4437849b0c8a052480480511b4247e43a086970e9e1d3433b84a10e6e200436b87fb0972018443487fd1397100c1dd486990de0c3c3fe87eb0f222b8c41989e123aa2bc2400c86f0ff6479440686ec8da720cc3c989ca83e3044c24d81f10c7d1b4618b838308f112be89886e487db0e9c1ad41f18226126c00c81f107da19140848f9d10521ffc40091f5109a2164434875123dd0fb61f681f10226126c00c80510c8a04245028f9d0da205b48f184af2391156654e8c6914b50fb61f6869b0d5e456c089849b0212005428281f1253a128439b8abd16462c743bc8dc7132e27ea1f6c4a100a2044c0f8849b0212141432280191f3a28140b683ed00ba126439b85590e8a2c943698877201601dc3d7915b23591b4e33b8699002a1ebc7438c068ab3128439b91cf15822c9c94f83c915a90fb633b8737095e3d941f687430ea2471c1bd924e87db3d941b1873707da1d145928abd16462c7453c8c070ef20dec4fd913d152112be43a869908fe0c3c00a43ed8e6e1d5418b84790706301c592426184c20be20f8ce1703e10c165428267840229ba0f8c1130936141432281490212006c0288305109a1b448f191c924160c3c0f892530abe1b5c897847e83e31b448f186970036482c8e4830f109a128439b826723ca1fac3c883ed095607c21f6d20b109a4724187855900a244bc1dd426780361b4490591c9061e213402884ad095e1d54031912f07da099c23d46d18d5e1a6c00a923322b64a721f6d1c9241644bc36943058226126c32281490a0a0fb4355869b02121abc00a915b0932014494e87b31da20c1439a821905da090c57787430e8a020c39b84af07763f1c1d085d10b8e36d2182caef0f66128439b84ad095e1d54031830525021b425a2c2e705991b4e144926c87db044c24d85050212191402884a107da1f7c3e587e1215a2d141db86d307ca21dc5928699002a0be41218e2123f91b4e3a287430fc21f2c7ab849b0c8a0edc04181090e6e44bc25c88770d321a5c36986d9002a0be410c8243074217446dac12b25292d1685687450e861f843e581490932006c02887371b6a0eec5a28061053a470617687349c432aa42088ad09b6b3d5c00d82130cee1214250862300c60a941668277051200542b68699141229245488b23163a2b7c53c8b0f0ef21bc470a8991133226545bb898d1c421d9445d8db4a15b128439b9281215946f611b82f8a15b014459283bb04ee3464250873716462c7458b8a030ef21e4c4c88b770ec53d465788ae515ae42b45754b45900612e2368c28904b60b321f6c1130936141432281490212) (ReplayFast.packedGroup 6 0x4b52514c5d322522d3c897907a92a70e0c18b8751052a21d4240847b03a2072c0e9806325aa012416385a904d608dc70e48a583f649823aec2950eb922561e892d68ebb0c5c1c7887507ea11ea14ac5af2595039e08c87510e6e188c5178a49162e2b7c59186ef01ce2c743bc879315de200c5488295157a299c81984a70946274c4ea89cd134226bc5d490ad0ec220d42be89530a510a5658e83d5162e1e4c3778adf149228bc50483a91452267c4ef90ad141e20d42be82df032e01ac45388fb05290f563bd8b311d510a563bc82d916f21d8c1f089ad1136265463d40e796462c5c377867702322bbc9778a911ffe2af418e80e7223e4a547f3863f025a14d429d80630286051c90389830f520c3414a83d51e7e10143bb918081cf2af45488b170dde04643a88adf149228bc50486770e6e0a9402e8789062622a40288b0f0d061a148f489d3132a268463d8f3d01ce195c91140e7939a248c4e9890913ae2c3c342868324520a9418e83cf0eae2c5c5248a2f141219dc911889515521d747018d77015606ec0248363067222940fb812d04d6191c5ea82370466387480080e71305225618e83cf083622546a28c330f3e056c035833911f62fa28f4c68315222af418e8a49145e282433b92270c92195432192d721ea04b48f489de9fff2a445918a49145e282433b875125ca1e24189922d0ed63c3c55483e7058e0c6c5688e2124060acc9008915127a030c2ec8fa915fa08647ff9262a447226c6ee88a70f3e488a932c6550f02207a8e9d00d05be20d287ac6830d0a0f4c96b889b23a620d2787c2911fc23c3c4c14adba5ce191a1e8c78307a128a65e589930cee1de428a87130f261e645238a2921ea2b6a8dac0710a8145462029218a1b33aa444d4f3f9ea63cfc0094fe58036454279fc7a9126d2eee43a8bba9e7b14f424f8c8f143922a602e80610cb62ec47f3926f02a63f0c65c88a89e1f081c14782cc9be70e5c0e9848298fb14f44e14bc990ea072c5dd4a4d8a6a3f223ecd24f21b200423b5c53d1ea647f4851429b8292191a08cce170ed61f543aa87370c462c8c08c8abd053632b433b8aef257a200c5c3429b82322af4591876b0fb21f543bb87550f12369c526829b25de2e1a14dcabd21562b4453c8b17244a07447d6861514c60a6c1fbca91079e3f5214dcabd07ee31f4241847f15520d8c202829b13f1293655e867715de200c96d910682332c8c53c87550e6e2934577811908aa2f22526cb230ed61ddc53c8b170f12369c3c38aef223e200c5489299195e29345684dbd83121b1a3b5ce1714f21d5439b862316461dac656867715de046422a8bc9157a200c95f91069793188c6568677162e2c743c986ef075214544cf8cfb179104663118737195a19dc58e8b170f2614544cf8fe5215a46d425d8118995b2c5c58e8793149228246f98833194242b25e4cb1d162e2924517899f13be42b48cc8f630afa3cf2526cb3116e11dae591805114f21d549778a9104024bd46de876b149a2af488383cf063a182c32d92dd0ba627840528909067129363b5875525de29e4548820125ea36f496f8b23162e1bbc5248a0909d21cdc97d912f161e4b8c4f089df132a2f2c65681ff1b363c3c02b89450952122c49e831b225210a4554476b8eaa4bbc53c8a9104024bd46de8b2315a2402c72a8bc925e62af497d9265245a27dc52686bb035606a43b58f3e949b21dc29d87a70b4e2f3c3b882b9149948b6916924f228e1e9c3d4920725a3053c75e9294a28f28c48a38982a45b10f421d92070a761e9c9168770a4cb17e496886ad0d52499297dc65b25b6499c34e9265a3fa481a6ded2df15222c8c0288a790cee4b6c5c39229157a17e46de92d115520d9c97d912f25d6359c93252fb9522402c97952d1a54e03ac8c792d0a4cb49944c192f982a2493c5ea83c30d5a0a5c00852f783161b1a97ad2ef10094b7641b92dd00562af296ec5b1259644bc96e8836a5e72b445248a2f14122aa47108cb525e3242415952ef90062bba976c79d09921c72975c42b085a481a6dec7a70b4e134c6de52e9887a10ec90352e79f9205444c14f8583fe2cc47c252e5a23e39ea932c53d24c94a660a49298a5c720dc20292df25c344bc89452df8f0e14d42d684b10cc215aa96ec40522514b6e305865b17623efc25792671fce1f543e5887502da06640288119010a24dc2e980b300811b0600886c0a5b32e1c55b52d787a637726aad12f1aa94b566d391b2a5a71ea4187842b219211fa878c79121e14b2e3c3805125954b462f685ef09a6133c07489371ea10886110879f20194b3e2a9870aa59b0a4403152cb8f0e14d432e856a87b714d42b542ff85fe0f6a655c737094232ac02852c98af23bf26f9c83313be26ac5e589e1132a32fc4af8a0318e22df42a782b502d215dc6f98efca58f21d40e98c40a58b0f5c23052c3833205b404252c18b6217fc37152bf90ea4af632d8fbe9fcb1e4c4cf89df190e20cc25d86771fc9381e3ce8e06a57710a41dd52b98402257a7f2c5f90bd914564d58bcb1a163f945be4119976216c4305865b1f7e12bc3ea819902da014404285150232174a95bc0e9256b133c02052b38b5e018a958c323140231cc0c6809516c54abe34e8642a55b26bc4f152ab81b600f2954c00911a94a9e2fa85010bdd4a960b98646a547)) (q (ReplayFast.packedGroup 6 0x19242e9428d8f0e2932105c28d04163cc2073ce1701cd09860d58e1e831b43cc0a4811185de0ef2073cb170dde039c426873723c64724591818d06a219dc34b86990d3a2bf490382cf061e0fdc3aa8adf098a2bbc1308b1d242a42b43bc87930946267c4d189931356278c4af8763107607dc15481e3080a0a5455e841b15520e0c8bd82371dd61204135811113e50a565178a0907520f941408a9111f622142dc832111bd098632d869d0d32481c187869715fa19dc14a87a90fae0fd4548865914c60af46d381710c8a1da41a9826109010d4e202843106a50af632d8051240a174c0bd876f057a469232cc7d70cb60c3c36a43f78d3a1a6490383c5162e1d442d88a7907ee2c743bc8659157a1f1445481d314c62bbc4018fd5152122a67d6860b15dd1f1632d8aee8ebb0c7447046598f260c3c377873707ce44bc1f292eb244a2a44657899117162ddc50787610ec6086428f827705f21f14028856a87ef1d4453c85b10d3a1a64903830f078a0a543d487d7225e0fd496a91e7157a2a4432f8777063a3eb44df861506ea298a1a8cb2301ce478c58b884d0e6e0d441fb8b1d0f261de40408aee87ef039c8f191c9031a19645774351a57a2bba0c6c0e72392478c58b884d0e6e2bbc3ae86770d2e1a6434e8afd240e0c3c1a8875515be37cc262804914c6063458e879312e2030c0668eeb1551063634e8699240e0c3c6f98a630d2e2bf433b818d0fae2a44241847f070610141a9caa91ffa36ea1a8c69d0d32481c187869715fa196c5918b170e6e1d442d8860b14f21bb40e98a630fae2c743bc8351157a0fdc1a9837b086211ea1a8cb170f262c8c3bc8a6314f21bbc39b835110062a44657899107762ddc85f47d7861e1ea4864475d81ce478c5778b2323922c5c4268737257a1d543ae8b1d0ef21e4c040cadf0cb62c5c377863f0102147c57e8761233632da3aec3170cb60a544a986430eba07446d388a900c51d7618b848308fe1ba41c181a30fae486a1a8c40508522aa41b78cfb044603344d3891b06a1063618b82950eba2eec5e48bed03a20634031495392a63f9c73d87891e1d254e32f92251b4e1dac78746d58c1e0e5c37684810fae47b232cc295176244bc1fa81710802369c45444f98daa074c89b43d39f861dba1e8cda70f52303a1c7d12f085611fa0c6c38f041a09aa073ce1701cd04661c1902913a249a207fcab7063a2a2a073c7370c46039c07f8cad164503fe07381190ea21cdc5778a09145e292458b8adf16461bbc46d80ff161e13e455e865915fa13144a989e113be26544b789a1179624943708c7b1ca6178c1e883d310061e7c43f8a91166606348ef4953898a1bbc46d8a49145e282441b81fd13f210143708ad1155225b44cf91e90bc5196627c8abd01fe2c3c39b81190ea22b7c0738b23162e1bbc46d8a49145e282457787570c46175432c895313c2277c4ca8bcb124a1b8463d83d107a6228c44388fb130228a64018a909303234418e91df186624f404d813d0b7e0194003828292a72c3c39b875115be2c5c37788db149228bc504883703fa27e42028ad115520e0c4e886e11312267c45d889513a6265481489830a7a27d43228d9719563cf2370c993179631ec44a4659957a192488f866521522b4432c89df1796200c91346598f1220cc41b89f90f2210145548e23070627444c1853d143913e607f8b0f0e6e04643a88adf01ce2c8c58b86ef11b629245178a0915de19644f089df132a25bc4d08bcb195631ec27c86e112a62bf44018e5318c2035c548879f0b72366c754889f1136220445381df0306260c53b89f716b5254e39b8aef162e1bbc32c89e11342265465584f912a64be44c1907b09ed254e08c8aef164619644ef8bcb0e6e2c5c37789e11342265465584f90dc2254c3d387a9240e06ac786495382322bbc591865913be2f2c39b8b170dde27844d08995195613e437080ff0ea2290c4c181511f8a3f6c5ea91cb0a6a0754975830d10062b445198a910eee2dc2370c649223e208c3c48313078a3c3a32cc0ff15de039c08c8751106620dc3c8840509ee054492792f91d7a27dc88f8a7714ce3f6c0d488030a6a41343108a2889ef28c48a389830f12369c29e911f1d8903fe39b81190ea22b7c0738b23162e1bbc46d8a4914122bbc31186bf01022bf426280ff157a13dc4f089df132a24244b789a11796249463d8bff04320f444018c6101ae178c54892270fea030c5b482dd155235cc0ae8363182610141af44f7906620dc0fe89f90f2210145688953155103fe08c875115be2c5c577808115fa131432d9267052a1cdc07386ef11b629245048a67100603fc4f0896f13422ffc06b85e301862da455492e91fc503fe54884c50cb61afc59186ef11b62924517824f106620dc3c8879f080a28a430786e114c62b448058e2106e61054450888900d626044b089030cb224d44a5896d09ee31842f180ff01f61fd416a87831e35196635f8b230c46264c5e58c7b19c62dc432c877702ae48b48948062a3d32ffc06182191f1d44a61899204a0f74a2c3e2814f1e7d290e14c8b83143e1dbc29d805d0eee4b945c486ad03ee2fb48f044f98a7a3cf40a486650c89020632d86970bee49e480085ec80f7020403d8a43098a13e27ffc4c51455299e0288c651d8a369a370c31710ea44bc23f86e103a2) (q (ReplayFast.packedGroup 6 0x26942518183132626ac4b4889112c62e243b185b903c609f444088791156225c522867d0065115e31f84570c8d42b649383aea03f10dc21c92069ffb0c8c1e4845f080e45fa7f2c58f0a81336e5758a21147e2b9466d8a9c8aeb01d42ba4fd78a9e4b3a7e2c5930b1e127c0384fb590ca3ee2787d22521fe18fa679c1cf0dc924de0508cf30c8e156c321450d926e497c03741998cb62ec4925850d03323c3a7d8c19d034e04a25aac53516a93d3618884789e1f196c5d8860b013e174a762c5690c7d238e4718b169cf313146978b652209394e221924f00d9374e3d9927296a3120423e831508012c560cc816d24850fc62ad8646840b2bac7ce8558830f039c102818707e234742208b5c8f9718e475e43f190b2211422084430f95061e10280e7030e34741f888631a510fc60738205030e347456d82cf0d5619dc9778ad116462c743bc8b170e6e2a448058b3b2376274c4ca896f13423aec1f88a7895b747f46d3814916a113de68e87b3088213dc4348b14830f08140738f0f01ce061c7a5402793262f2c4d58026830f039c10284410886481c0c3928e8f8b14ec12d92a51685082e29d87c4830f2bbc3ea80e7040a110422192070f6210147a68aa916462c5c56d8b1d1ba62bf40c3831b1451061e2208443240e1f5456d8b1d0ef215b42028f4d030e2d6c321863f168205241da83b90a5a018c798820b040e2a448058a79240626fa0c3c7790dde1924685909713a627642db8909122a224c40181869ba715b45548b1701ce1cdc8be8adf1ba6192468589d313b2265448489151126280c251880315220c6c0c3cad1155229245048a912016480c6808fa908c20cd4046818716c5374e5ad863f20023b1256dc53b0ed62b6a102ce17040928d642c8cac840b039c1028863146a039c102886316d310e421b87ca855f0c8c1e78fd684b7369c7a9420595de039c10288610d362c8c39b92bd195a2c743bc80819f8a0202102caef157a2c8c56883c9162e039c39b825b250e31c44e989cd12460abc7778205146b3d2c68e89838f66210a471cd2f155108164d0896f122a26545918779157a0f2420288e315520c8c69783ad14f209f4102867707e1238e22384450f974a3c9034205934224544ca8204855f096c39b8b23157a2b441e48c7113a626544d0896f12124a1c3bc8b1701ce1f2c1578d5f1e9619dc68e82cf1f6a0fc657e8a49145e282439b824f0ea22b7c2628cb7094631845ff85e30f2a16e480f83db96d231b2157c25b0e6e2c8c55e8ad1079231c44e98995139a248c4d0891512122f2c9438b0f162e039c41e82af1f6a081657e84050e6e2c8c4af8779157a0f243a88adf098a32dc25384a317fe1e5c3ca901f040a190c401929e840b101455e8b23079229245178a09223e0a941ed8aa906464ac41d7820511c644721edc24f080a2af45248a2f14120d0c115880311ce447474442af81ce20f42028ad11f622af212dcabd01ce2c743d2825b195a0abc42142bd87922f2c492845f075a1ddc73c42af81ce347435786771dde2bf43d28b0f15a22c8c58b8a49145e282439b844505d20bbc55483db122624d44b68989133e34bc53c875115be0af42628c6101ae1ddc6d388bb17fe178c2dc8dc702ae089c1a4899710f228d45c482af11350f6e07386af16462f2c22f877724d9096e0738b1d0f4a2c5c3ea8e53133e0f6c35886ab107a347479f825b0eaa200c3ea86b11e7e01443d283fd0426271c2828dd284b72bf43f087d50e6e1d4456f84c517fe086417c828b223e3f9412d43db81ce2c741f88b2315a22c3c58e87d501ce394c7fe899f122601443ef87a5157a2c5c1ed898314f23d4c6978aa9088e1114903498395fa1bbc39b875115be13147b28bff05c2200c4c143db8a0a0f6c5a1864321364a824c1cabd15220c742028b1d145e2824324911f169a489c91082a51c46260c4e981e7011624f414185b723593ff607387a5157a357c2028fb1945224d44898e8f063a298c2fe8e030bde2aa40618c729ca71f543d28abd16462b441e48bcb120e249447786490a0a3ec472986b1107a347479f825b1f6b29e44e28a2884b71f7c3ea805107b61d4440183fd04b5394e3218803025a394c7444fb18d56357c3218803080a4a7a787c42f1e95291e1918968947b1ecc7da407b948e01ec51e4eff887e3ec48894eef8d563ff478740279a16280c638877912be009c2a783c502d20ad41dd889b04ee25443b18eff0ec93b1676285ed1e8e3bba83dc9c514dd3ff660792a7251e3d2c3d9922a9fab2bac5728f6515ad322e921801519153c3e3558c0f251e3d2c3d98f0f1eed3f163c888409f871ecc79ec44510853c3e35581a703463b143234f0d95662bb43bc845f15893b1695391f49ca710147a54e1f83a21ba26f1c397090133d64318fb484b701bc12d8063028e02d42e981810c420454051425b8fc233d4145825a9ba74b7c0378cf500c6051c05a85d3030218440ed4cf585163cc2656c7a51081141629e85049957210c9479110981f1aac4204bc9888646c45ddc01514ef004400e4a6781ba00f249cc9391ec5290e17681f3049928ce6e98de29303054403849539342283a454c2c7058609aa3e2c9c325c91b5667a83588cb308c48b943f7805a09aa073c0e716490d4e1c1842906bd0d4604980ac857b1fac5128770852b) (ReplayFast.packedGroup 6 0x32de5758ae515663d7c56283c906c621bc35f8a9d245e0c8c8bd8cb70b621bac37181790c923da28bdcab3072a0e7489b90c9183a2bca7b4cac514b602145ac819d122636845e58af310a2208a7afcac507922bac1b186bf0c26180430b8cb707020e2c542913714de0c744df8af30ef230745764cb795d6188c65b8f6890932acc370808110de205430b8613009218047af884922f61ff46c78aeb228f312c56b8ae5228e2bca8bdc6e1010221bc40a86011ebe212430b861300921afc31187fd1b1e2bac3fe810398962b5c572810315e5363e18b827304ea07bc88d821509060b246c7505f8ffa344a448c6ef1226245c48a8969134627842db85b925da2ffc69f8b62909321bc6d0928f109222427afc6e101023d7c82f8aeb10de205430b86010c2632de5628a5b245e2a7456b8ae510a20db4191873915e62d6460e8b73122e2bb43c889a3196d3d7e040886f102a185c30086130ffa379c87a8aeb009227fc51f8a21158a296c56b8ae515e60dcc2628739226e103415989a119ee2ffc0fb8f5ea1eb21bc6d08c1d16e64a3c22284471789417e31186e10d7e020443788150c26180430b8f689fcb0d941b48a569ed32bac4ff8a3f158a296c9178a9d15ae2b9437783c906460db439c8b591226264c5e5892518f623bc464ce6b11920eba706c48b22f534be1918ec11a5d2abe3028f770346069c8fa86468dc31b845b987b30f22307442d928f108a1ff46f38e13178a068c21c86470c86147c3248c131e1a2abc42a83d918ee2c32557caaf159e487463b4c1393aa26bc5be8aec978b004400a90931fca017c2ad8f68962724f415946e18dc22ba20c2c18505651b863708aea90170d9471d46e195e22bcc3fe86e10632202c55989ff147e28845628a85063a1034321812d1826460449289290f021e0c4ef89d921ea07f24d2c31913491b863fe86e106c60e641c386d516222adc5898a8b14e62a8c82f89c908362f1463f46e195d2202c70686e115d538360408871102a1814321863f222640042fa80eb211a017c02e8d970862421429d858f0b061e3c3f246e1810221c440a880b0ffa379c321863f025a2b9437086191aba2bc4559831d079e2bcc36a884f062e12042028e0c8dc32bc456b87390daa1b8418b85350a7607543f787670fd9202e574920510e2213432491e90ffa202440590430bde115c2ad867502fa05e45598b871b6e4802909c73b12bd47a69028871109a19248f45205a40a1ff49098081102a1924574831915661b541ce9200a3d347a455952138ffa1924909860915d22acc18c9200a42719245748ab3063247a2902c7fd010248141cc9208a40b476c18b9204a4131b54574520595d21ff436a520195e22bcc52d8ac5150a2a047a08e90a3d32bc45798ae5158a19fc854489795662b943778896a3b7472c8ed8674a39715a48e551db82fe05e424151cb8ac21fba36acaf115661b5457951ad9b0a04820b1c0191fca191a040c0810ff2058a8cdc4051b7545fe842801123b5393e727892aa2f707ec9545177880e4ac28b9cab3150a29bc1578a9ca227190c31f9001242d2eee179824c96cb01b4038806f191526764ce871c82c702043fd816315d51b564278b8682c702043fd80810daa307457980810ff62bc404087fb1776058c4288ac501021d3485f8ab30e9e1d3439b8b650ffa444c56b8ae5228f13144ff8a3f144229bc5428a5b06ea2724485890513463b5c4168f6496cb1d3c3a6890d15ae2b9437784c514de2a747ce8a5b064644141b78b650ab12aee889890c82c702045dd816315762acc3a7913793fe28fc5108a6f150a2b144e28371081a4bc2894c96312b5058e55980810e9a42fc3fe8ad702c6344c4868ae50e9e1cdc5f2ca6f153a3e7454283052482296a486c86f0e9a1d3c041839b03a6185c09486eb1fa2069c93a41638d7e188c8898ae50e9e1cdc081c4c50dde27fc51f8a2114de2a141828a5b063a0f3c1ba89bf1a222f6c3c18781120a243416e8ed711c22f9405581630bb2040a889c3870e9a1d3c04181d30c2e04a409584af01b6197c05f511183de00fa5ddd2091775410e82185ee9777020436a8c1d0e9e1ff45c38ab295771ff404049a595761e4c64246d581021fec575911115e21cdc040874f134a2eec5748ab315da29bc5798a77109e2e1c1c88515133e277c67d8a0f153a086436a46e19a322ba45728ab313fe28fc5108ad715e629dc33f89bd109e236c4ef86e1195944464d28af1158a2acc5768af314ee1de485dc851217543265598aed153a29bc5428779055d2eee4d280810e9e1d3439b90bf0ff62b945758af115ae346453b8bba8df71bec55950bf8c022fac821c5ed2002115a777c31d1bcd39e628a89de995b346449589a313c6410a5ddc92b133e2bb453789930ef232bc6f34a7795da1e4c57949a581021fec040885b10821ecc9478eef108a22444d28447222229168bb8a76934b34643a7874d15ca2bac5598897958a2b5c54e8e7914dd224621c819980262eea040c081030e213465680e68103385c0c3884d01ce2af458b8b1d1646020453c8aef0eaa06643bc9233188a2aa41578a288cfb0d9c548408181ce061c4268eef15fa2c5c37b8b23157a29245178a090e6e093c3a88adf098a1de45778081161e48cc4248c4515520c8c42087910f623d949099207133e)))) (q (q (ReplayFast.packedGroup 6 0x45cc7cc829b15e62bc43fc8e78a4471924576863f0f26147c5bd429b8a760a6c12d521d8636425a8b9d1470ff23e6490e86bb13ee0f8c0d281a9035635641e18ebd0c8a100c02f817b014645ca90ec7f9228e3e648ba8af3033248445788ae51cf30c645758ae914ee2bb473c89bc9ed719fc7b54cad95ca2bac5628a9d14ee2b5c2088739195948468fe87891b4e39ec6ac818ca3ff07640bb818ca3532b54556836506360f6458d8a7d23e226fc3bb91fca2eb01cc0a786430c8e156c6ac908f0cea0f040be87d922e745cc2a0801b053945ce29e829900d930665728ae9158a2bc454e8af31832307c82d51479f3243260b7885b251e43243588198a193216c0b78bc91089373e30b8fd096d30c8c6e7498390c62da49478d1d203e260a5b4c86316d221127cccaef1f32379a855c99f220941b66488c970dc13e660818aee9ebf0e248ba4c3d87321d4c40a4037806e3b92081c10315d50f1e3a78f5e82072acc3fc81028383184c61e4103a352070434d86990d3a19dc1948103078d39ae464874d0c2616c47c48d8f809a3f32464c8731092074c1cd86171e3a1d3c0418fd1025604a406d9085017e0c3c2188f9882072bc40cc8103061e21cc4648e6b0092363c8a3410395e2188c18788731192040c735c84903a60e6c30b874f0902020c2188fd082071afc02481031b1f1d3c617c3991b1e3e22464c30f10e61d343098d4d102a3e243d4838721910f1e35f8623078d225e437874d0b6230ba3ebc30d112d0f1e18e8ac5147e27fc5798af1078e2144854840d0fae07f42a989df1796249446441c18382376e3778aea9b1b21c41cc83171b8a1aec0d58d8c81131fb404487e68383070457546fb93be07f20e0d1a90df607026bdc43720d91bee55983290df60e6c3fc887115e235ec89b8b87062e1d3c6e286bb035642aa37dc3290ff235ec4388ae515e21bec89b8b87062e1d3c6e290cf0d7535ee35786b1033210dc6554d6f888a32ae42d898298db18640258753146e1aec0d4819f1a6d29161b28cb5066a07ec6ed49a58ff20c620e0d1a91ade2acc0e0881706320c7433b8623158a2bcc51f8ae515d227fc85481fd0fae103432485530cae27844ef893d179624942dc91df1cd604b444d86451196163409e81830d7507064d283290d5e1ac40e048978e9e1f9a0e0c85b0f4a210c52281c108920ba4636874f0e9a225a636c7e70fda1ddc0448d7b22e529163d29073195629124d2c81718da269418c8f0c98db1abc3588c6ca2ef16dc2638c9498db31b46e9cac510aa2ba2636c31d1e1a274c4e689d9132a242448a89a1127a224c491885b065248745628a3f15ca2ba44ff8a2115da27142db85b914de374c6bd8ad7098a1ce41f78bff12be1e54170917703c231b26e9cac510b647d452d838b1ac610146e98842a39f26bc46f440b881628028d4c38115dd42ae0e384809c0f1cec703489d8f362272642c04b19091c6e8ff871a9f271ab49084f71888a3dc27b2c1ab21550fbe39c8f6484230fbc1084bf58f6a303c7c38bf510821ad47c951838f6a2174420869b0d4a210c0d58f9397da1cd482882ef0eea47b42ae91029bab0d3406880cf235105866ea8160912b213c44a489d909e22725f2c73917c9336e4ff8cda9b1f21d46c747d982a21f62642c6111f251c6e4158c84806f00dc38d488b90aa222a015c82b005530562648c1489f31b5c27c490d921a212203fc07f239d3e164288f8483e310ac0f84a9780e62a5a854c85121513dc63e08f70a15701cc8c147d790a242aa36cc6d90fad1f1635787c484431cec1104a8d8b9a2a328ccc6f7233145b68b68124a08f213c82351218e86448281cc31d207131ce18d8c7287a301741e84fb58d4e3ed2844c31d21112d365a68fe6a44306ac91e519587064652705c6031c152f763508bdca1d317f4874509d8b624272719c2431c6528461d48a1094a3115452851018a8e4b227cfc07722013bf62a38efc8937126c7cf487b859621ea82ec39720b9486e34081b70d8920e6209879f107148563cb822923b1481633f8d68a403023c9304ed59daa49f285ecd1912d12a962f790bd0be9297e52f8aa4a3eb2b945628a5b0dc22a728f4c6050bde4adc2f651818fde370c0ea43818ff20e028bdc3350eba24126bacd7515c944de574884f15e5328e6518a5ca1eb06fc49c4aaf9082211494787b3155d42fe764827298f316e463c46fb95e62ba45428a9d0df6296c4278c23194636ea84fc6171ebd3da613a8271061a09321cac617072a20527afc39d102929467f2836d14a126964e68ba9134a2bca77acae915ca2b145798a8514b610347488ded17ed3b0e2ba884a996f05e40d64a5794ae101c52941c1a45e2a745628a5b06da2ba45728ac5153a296c0e089110dc10e061c08af098eb21bc2d88cb710293106439909e872321bc309881518820e42424c8730c2e0e6c40a46e186460db463a43818dc20e044244cb798821bac371817903360212620c86f0b623104371811d1d96146c24c8ef4872321bc2d886eb0dc605e4912808500ea01cc76187ef0fda1e243e1438190de2bac1c08387213e0e441cc839b1a262b5c6258be5217e2b921c0ca21147e27fc5598363158a3d7c1c085ef01861ff46f39061063a2bcc206913705660e2c48a8c7315390e065598cb707020e2c89b90f515e5) (q (ReplayFast.packedGroup 6 0x29ca595c44f07a610a43fc8387040a37dc5fe80eb16422bc41ac86d51a3249146ae821910e2120423e830f078a44bc70e925f0a5a16944e989a115d617a659585e90b2e1e44625871e965720542f6873716552c8630291e920d63a0c00946d5a5c2018429a8e7b0ad23f2479346cb85ce0bb41e18d5d10e21202227c20507a60e1c5fe80eb085227441ac8c29210240a470e92690a6e191c31f81490ff219d42b0856910e20c5c3a787ee87a7081436583810cee1ff43fc844f0632379c35683d30daa2c7e7868af08dab0c644e68ba90da90f4e578831907a6277c36ac9fd15e50f4e18c8bcb124a46bc54087770c922acc79f8505142230cc00e827707a5113e3fc83190ffa1b2c22786d525b1245e071838d122d113e3fc83191bce081436583810d5a1aa433b838b089e08dc1ac8b1f15e62bc45f78f0c963f1014227831915e62bc463791ec889f113c93949f7861a278e11b8272922f278c6fb46cb840a1b2c3fc8de70ffa0c644fb89170d521ab45678ea521492b3e69b8b26922f27dc3fc83190ffa081448b86050d96484480390a523e127de3fc83190ffa379c48b874d040a181436589f7009a45fc8588677247210ec92591a9099e146428d84a10b322b3c58d8ad514fa2c9c59083d91e452b3e58f8bef24be46bc1ec881d1a162b3a5f7c9cd17522bac6b48aec963f2c645888ad3163e2fbc53251a9a0ca285c2f59256a1631ff43fc860523d241ac8ba9285250600b48588216a2ff223491c92109e471cec9434e61983e497a088c1110781293629e88070f523c8a48bc6cb040a1fe46f387fd0632245c52690a515e529365788319149a19dc35486ad1cc234de8d4915c922f1fe418c86cb040a27dc48b8ac50ff22bc46f383d915ae497c66d89d294e729cc5868779195d336e3fe8de713fe28fc5108a5b189a0c1467b49178ffa1fe41028a4d0d521ab44469239100e004c0088811122d223621d91ee8da71fbc3f282eb010d1b2e57982050d961ff493787f923a20c6444686770d521ab436986050ffa0e74025917f061a47fc7f48d3702560bb406e91ab017d22363fc86050ffa336c83585ed0bde0e748ba84cf01ba421450b830d04623fa2369caeb158a2a743698411111949be10286cb0c0a1ff43fc8de7063247447529211a42241ac2f7917521094746302838b18524744840906b24db03ac8424d65942e03b46b246cb95e61ff4365525f9042488e3bc8aeca1eb485c32346cb8d961fe418c8205244643d43048de7158a2bb454e8af107b231c4208831b06ca124287acaeb15d20c645628aed14b62a745788a8524ce0f6487a52238ff208146f38a4d1d4b19dc35486ad1cc32b1454e8af1033210448fe8c6f8eee3982526d21124bd230e10a8f688d972bac10291d101860e2c84087f90ffa30a492f8de7063229344ff8a3f15d22b145768a7714b62b5c57881bf0ef214541b9873907b2488c36588c3133e24e41ea8cbf0b3a31bc7528c86a3a330a41c58bb50bea2a941ad82330c8e10f45f6815123a130a61c59081185248e292fc29b22ea3dda614c38b2102497a526c38b18522932446ca5b15e22a141ec888ca4c717b42f78f9909a6498a7c9c5ed0bde40047c95267958a296c1b68a9ca4c73a9c84cc6472132190a66dc5ef20d624dc66d4d6b871635aa5f7c1bf17dd497e35486ad0bce38745da52398d521ab491c508188764202534c36506d629a2633c36518cd2fbe3648bef1ad1492e0a889f701d210ec05183bd02f6030287ac41121e944161118cea9f3317b42f7849d1f273a9c3234f43858e085a779c5ed200218fa66dc5ef20d645d40764ca58596100a614c0e3185129363048e511bee10ec7c949f79ca2038c1c68df70d524a147a149e397da0d7248bc03d007e0d72102c20515c92246652883484b724cc41142059f324324575820504b61fe47cc889100b22ba45768af114de2bcc89b8f9d0e76492a448c20504b61fe47cc8429070e0d6410c889100b22ba45768af115e644dc626924a912310a41c3835b06b23c747c1924507863af44fb8cc8840b096c3fc8f99149a2bac6f3889113fe28fc510820515d122463fc8871062e1d3c1cc8d8d23b60a6c73d864300c201743c483e7029e47f43f784831c3a07547f481d6840b2bc45378af3226e2a74377873b06ce19fc18d88911e3a08144898917122a264c4d189e119fa07fc6538d931c0d224654e831b15d219fc1b3873b0dde288451f89ff15ae45dc26288db1122441466d899f13462684211899313c633f40ff8e071379293612d8f9908520e1c1ac835b25c2017c0308787149a4694793918f0e9e3634779524b8cfe33aa12dc7fd04b5401e593883f200d468e7578710851b0a6492591a30f4e004c0a783c1051a3f1a803cb1915a62c9c53d90071555492e3d482972345343e2d68516947738748428d0f1475490675e829c806f0c6c1b28037162548f622188449dcb29bc1b88a9d1f3a0c6c77246cb8d96209a8b9c53d21452f262208bc8a28f0f8c75e9079014541de1ad907706c13d4e4848a449cf320dc41984050f2228c2589c31b08220d94589425b95ca1fe46f391471cf245cc579858d0cee0c647cc923d04b63d4c0a487770c8a35641de840515e2398673091aea47b2bc418c8aeb15d22b1453b8aed07b226f4916cc1f18e139e657287f9228e) (ReplayFast.packedGroup 6 0x1a6443781d70c261d342d888151e663f320ebc00b003e1a6434e80310c46281c446843b15e61fe46268d1915e2301c5758a3f15da29dc3658fd4806335241e9401f8ffa1fe4005829b0062007c0eb8af1142e47c20ebc01f001600c43fc829b10de1ff46f3874f1aca012457881d7080a2bcc1c886490cbe48941898a4d0f221f9c1648ca5057e09bc1e0814f23410e466b2874f10de190c0a792c308a24684373830d2185075e6b2874f10de1ff43fc9245029e0524961803b033216a436a86eb244a204418982750592370a01dc30d101e1f9c2b189770f1d007e0058031003e2ed43fc87fd053631342d4886f0daa19245788de7158a0f6455240318e9a0e4200fc7f91bce0a6c00581d7176a007c21d924f248a21bc27180311b1e4b0c7c188110dd61b9c1b085af0c7608f425c849f007d00c62718bb50ff2379c14d800b03ae007c21d924f10de185c1c68815145a0d647648a7323ca127c28f8af30ff2379c5788aeb158a2bb453b8b7a803f005483490851372004c8ae8e1d0022415436083d912f2007c018803b06c21cec10083710ef2101475c82b2976b002c0eb886f0e9e35246b2839107a616a46da815125863e0c3748bb50cba489411984b906263f143f64db58c86191c91283131351363e9228f8306b50f4e84283d285371fe4005923b0f1247f414d4d6590de1d3c84f429b853606640a782051e1e190c20282910f12192457883c10ede2bcc1e28791139535261c590809a6f162c2894d03a31e369c3b84d01a5020eec1e182c3239932b64398613187a21246c742698e9a09a40cc87ed0fde0bc4637cecf189732941dd473d9e421cf42284c2f8e9a09a40cc87a90fd930a615f8fe097df1bdc3b14be58b521a643f6831508de48943744bd5953a2a1418d8ae515d62f9456b490d921a1a742274b2b90de1d3c617909f00912c865758ac51dca2a12557c837183e2082552ca8f13a626845758a771fa92a3e63b8a8e94e721bc36a922505120c243f5887b07751b5636a86170dc529364e58a2787b22b1250bcac510a232b2503c6990d3a06624e5cc07203126de04382b905860eea4d9c2c90429263e6a4806292fb48949294977994a3522407c07300ee0bc476483c3077609bc0a4915a8fb30afc65283c08ed72144681473d85d21fb236ac6e92586190a183c307071d113e1cd81d31b9d0f4e1c58bb517da0d6a1dbc18b08c10a3618d836504b50816102814f249e4a2c036420580e601d48b941d7829e10f475e9225255d002e102800b0d560e0476c87f90ffa075c42d8aaf246e2112124c42f108907c65628af11a022a120ebc07522e9002e10283d300161fe43fe81d70c0a3e2490441d78ffa1fe4102800b07021ab435483d3241221c41cc8f89062e1d3c3048089009242fa013c2f50ee9002e1e98205089e1b540058605004e1aa435687fd10e23c743a6804d03ae3594009829308560c3c1dd912f07ce1f642b141d78d5a1aa400c81510022419408885eb1395009e102800b0c0a0a3422783d31e3a498a005c28d0ff21b5422783d3040a020c00586770d521ab44388de70ffa2bc457489770492009c00c880708560c3c39e82f90112203440781f1090244bc1f483b703ae14c405f81270c8a17ac8d3473d8f220bc41dd83c512fa1cf2013c4b50ed6009a4bbcae915e2004c215829307760f144bb897d909e2c6c53e8aad140e36d24bbc73d126329dc575476b90e20544008811108560c3c1f483c305e20224406880f0be2120406e81d68e7b2bcc03cce611065009e4be897700f225e44d98931136e263c427873d2209002e3fc86d5089e0f4c1029113211e1ff410b800b002e009c216842b049607d41dc8647154a400407686090bd9009e005801b051a346422787f915e20f4c43882052226188c9228149242e19d425d84b50b2616142b487e50e6e2bac51f8af3226e2bb4013899f190d002e3fc8205089e444c847828d07a61dac216842b1eee0a7400585e9238e136487a400b82a2002c7f0476b851a346422787f915e20f4c43882052226423c311924f0ab649142f48149242e19d425d84d90ad2158400a830f23961fac39b879115d628fc89b8aed0e3a1b2e013899e8bd3010401e85f4851b1fe422783d3040a0a343028f1d0ed61aa43568a4d0bd21b2c50b476b8bde41ac7cc8ea70ed6491400b842d01d91f6610b8a268ed73d4404e92f908561f62146c7f90daa113c1e98205051a1aa43568a4d0bd20074365c013085647ba2f4c6ad0d524be42158010851b0814889908f0d9617a400d8299051a0a6c10b84b503ea485c125800b022117a610285e90a6a1e1c87a876b008117a610285e922251b563fe820507a60e6436a86a90d5a29cc1cc8f89062e1d3c304804904e609d45f68e1d05da08c488d83ba8dab08141e987f90732113c36a820507a60e64539c6051c95272e05183e901811b568898871062e1d3c8ed455b80ea01cc0a7806d21460a742ad89ca8d974be40a8842d08562f547bb45e98cea05243238aa50a7a00f2227c3d3085208141c38bfd01d60d646fb844f0d521b2c939444f87a610a422787f91bce0e1c1ac8219040a2ff40758df7248a357436a8d1916422bc4595884d090211f418783c5225e387429685a50c7e19242f48b0b109e2c6a2f4c84d14e6267c2f44a7393262f2c4128a07109e))) (q (ReplayFast.packedGroup 6 0x349c8914a4d9096068c84c8647093a1caa516c7bf1d8517163d58b7281e700640a88e5301e62d6c2e280a281e3110c0a780f0904f0c6c1ec882689c7424c8e384e32369289e7c18360944711144254a178d5e1ac400a493387b20a32413c933104d00a600880150051281e44d89cb83f631e24dcc57508922fb4831499d86ca0f248198f1b1ffa274c0ad8f52841f274c5e5896f041e28aa488c0cd1221260606681bf12fb101c488497982b21b824bbcc650ee924461a6891122dd243658588551599232653a8ab88ab31d042ac488d8d9600ec323483f8f723eea407c4e10205200611d838b0faf36b46a346d78076127408146d58f721dd22add0c9003915663d5912285d7006c00984e10f82288a0c6c7c100de13443954079888243e2018c7bf09b61caa00ec031003a1a7400f874105d61ab46c681ab029e01cc86780790f464a2c78b4079803e0074018869d029e06ac3a086cb0ff219dc237818d07c61e441e28af315e244dc03c446f80e611a200ec01f00621d04365801d05cf3154009401d85d6007c3a0887100621b2c08182e70d7613741c0846f0daa0072173c6cb0ab2004c17345598f5e0c3c02d8563071f1b5c1c744b9998620ca1cfc56509710bae018801f0e821fe436582eb00363154009869d029e06ac1f1928b0ffa35643608c8885d7007c01887410d961fe43fe855b0f46342422891a502920bac34e8559073e14f40848d5907c51f2e569841115550bae1c082eb2245156e00f80310ab601cc0a781ab08d1156e3a087fd0d961fe41c0855b073e004436acf191811156e3a086cb0702006400a855b0f5e3c640ee886f18de1f9a365c5910b2a1caa2adc6bb21f6040a2acc1a90356451a237c6bb229e040a234d24107850bae3dc82970eea302429e804085cf1a744008011073d077617582e70e5900c60ee801f00621d0443787ad0b5200ec3f687e5058a489431f446789be372a1c8c84910e6184c28d8c3d00990a262ac8ae48063077400f874108ce00c400d8c550026053c84c4031803e0774233886f0e820f4c1cf839112fa1974018912f062a0a2400a842d1892356a018c1dd003e1d0423383d3073e25f423482892146127401842898e8201cc1448381077500c6234801f0e82077423383d3072219241f887f90ffa1cac08187310f5e053c1de8405087a09146b28af115e6301c0184469803e1d040ee846707a60e44324839f12fa1fe443783c5058621ec3f387910f5e00540a79245080a2bc44e58af288cf1e8c91d845185221e243b743f1a1f6372a1e9c15107e22d6a0eec01f0e8207742ad8017003631541e980750f5a309c76f8c3f0e5608d412081f32292020c22880f50ffa21c43f6846f08d2119c40a83c1235a1872360c05f1701156e00f874107a61eb401d872b0c8e136c4c043d38ff2077400f8741070210b41e944e38b1e162c64643f187e233521e9c7fd22e90e060818bed16ea1cb20f8c761255a20d20eec01f0e8207c461381dc83e31fe4927801f0e8207c403a80770f5a3b7c01d8c3f0e56136c2c28071046a07cc6bf83c302920e04438912f1d8a1f921c0c741136e34ec3fe8ca483e3007c3a081dd8702077443887f9249e007c3a081f1073e0e44847855b02060054268830f0f5e02221c0c01f0e820e040eecc550026053c92240f181e207740d643818ff2493c00f874103e20e7c1c88381093a428c32387af02921cb433a82e70ad215843f4439f807e010439843918c7e190c0a78103093a01020f8d24f03e21e8c6d385db02922eca1c0c7f9211e007c3a087310e561ebc764829d029e1ff46ac83be840b005400985e883e3493c1028ee7002a004c02081f084d3306454241f1a2d649220c6c72d047e07cc923912282071cc4764872a8077163c2c5872a803f002c00f885d0d3636841c0928f179100c654e8d7503e1007e0058de7003e040c34b8380803f002c00f86970c02372c018887318821a5c2f7803b1de6400432e9225225e44c41dd842908563e4c7bb81d30b0a1baa018c00b003e1a5c30085ef00621d3463a403b829e069c9224031803e002c34b8dcb0c0217bc3fe8de70ff23bcc80086490cbe48943239131029e00c47c98d651a062bc451391f1151e274c48a8b208063002c00f86971b964004323814f0c023bcc91291310cbe192425d85ef1bce1fe4728808510de340c3758d190b3216a40188c4d00762b145798ad719b6274c82d403b95c22c64593883f14f62994022899c803f1ff4005801f0076063434c869d1cd609a214dc4c51e0d09a63fe8b2b11922f520c6c01f0016310400f803b0ffa002c0c68083121a2f520c6c01f0ffa2cac005403b801621cc214838717fa0d640c6803b0d321a7493941d7a25e11f20c6c2ed05ce0f0c24081d31f0500ee1c3842900161ff46c78abb1091007e3fe87f9001621bc00f86990d3a075c01d86130e9a16c440a8fcd0e7a06341cf811d03821f2c912418d8e9a1cf461782688077075c005801f0d3a1a6433b87fd1bce1fe401d8a0715e22b3c6038a1723de47f420287771b4e2abc1e2818c8077075c005801f0d3a1a6433b886f0ff21d3c6b2804903320c3414d803b0e7a468479085af04de1f5c164878e80770c343a787fd0ff2203c01d8ecf0fad0a6e8f791fd052e10143bb8da715e22bcc87983c5180e2aba0ebc00b003e) (q (ReplayFast.packedGroup 6 0x280213fc6210f2e196c31f8bb1009e213413f47978ff6013c3ff828d930648ca027c04f051a18846278797140328043d88ef11789280643288409163183c458479790ca0922146c621009e196c31f8bb110c209fe13f85af0b52150442087b3238e068c422427f90c22ec432d91c50dd2183c961404f8ff6260c13f87fb0ffe2c8c587862100622b441469043157a0f242e187fb0062410c2fe8a630c7e190c800812d0bea0684050804f1abe1014401840995223a2473e8d62851b09fc2ea87fb0ffe00c458b8b1d15be188431184090c92447c4078a7b0e72200c5548ad116462c5c37b8a2f14122a448058ce313a6480c4ca890906360a3419990971406024c7064409806218fc3218b5b1de640040a785fd0bea3a9c0278f4684ff1fec4c188030ff6280455e8ad100621ffc57e8b1d16462c5c37b8b0f15be29245178a0915220c7413f8649244e3b544e989d70b6e16e44ca89a1131a486c1edc73912be0fbc0fd87970f2a2cd213fc7fb14022af43ff8b2300622bf458e8b170dee2c3c56f86210c8604b413f86550cae2a445688b23162e2c745248a2f141229ec39c921907aa102443f8b9b07b509fe55e8a91063a2b441e48b0f149228bc50492271daa27344eb85b70b72248c4c690891d12486c13e827f10fa2e6c599859b0d8528063fd80310ffe2bf458b8adf0c422804324911f101e2aa44018ad1163a2c8c37b8a4914122a448058ce306360a344e9893d012624544d085b7081e131439c83ef17fe1e545b14a0187521fec56880310ffe2bf458e8b23162e1bdc56f8a49145e188431f864316b6147c0a7880314f62a443df87391676481c1ea89d313aa15b43d88b41122a26844d78f4703be24ac3b28aa90f2e0a042078e18901f10fc40749f58626083413a416382a20f4c0b186470b061fa415c82c31fc1271e024826e901f0d0c7a38ebd0f661ec40a78a3a876b0ed454947c190c609223dfc7b30882212a393c309151d18863fd8d1d0ffe1a6c3fd86212466213451e46218ffe1a6c35886af0d5619dc01887fb030e481c167856b15fa2b7c40183da8ad71ecc431830f01110f6e5688b170e7229ec2628b1d0dee2c8c5248a2f14122a448058b3b2376274c4e684a3132a25bc4d08ebb1c7a257c63085e30e421e540f085b907b50ee6189827505921fa2105c013052646c41dd4079888a3d7a018c03107722fd443187c510c21aac51a918b00f22d3442687b50ff6082c3248665223e19846d381d50ede388c8f682b90bd241443f48803088e06743a283a121d247745918a79157a3924548420b8f8a462c5a687b50c7e190c500853503461f54286905080f31ed4355807904162d8482843b980621aac3d58d5f077201cc5268745101d0ee601883b90f5615ac3308c0f10c61884355807709be28b48ac84e28c43357c5f686ab0e6a137453b85c30bdd15ae3ff83b900621eac6af86ab0ff628043a2856a877300c43d586ab00f21efc5b0905109be17d42f685fd1d4e3d9a147c14d213100c61dc80310cb61a6c5d88b431fce462c0d184e117da4162018c3b90f6a00c4310918b10822d343e284e120b21cac5f682f30e8a1f540d184470ede4a5414782448c430ee43da80310ff61abc3588071138e21a47de86210f6a1c9c29e84e120b22fb41768f870faa1dba393c6d513ea0bbc7c3466395a23ff455443b98f56285c33187fb0e4e00c442088630ad61c9c3e08a4d00620ee452b4a4d80ea29321dcc84b0772111411d91230b161cba52bc72710961f04018864703462fec1dcc3b90891285e3e087271e5e280631f803b14010b36188847904b20b32500c64303460e02407c0750346111c84c86470036127478a47278ffe1eac3fd869b0d621abc33b80310f82448c1dc880f0c92447c152872715be1cfc53c480f8d621abc3d587c1224621a43fd869b077200c4310c80f0106006436b872b0e5a0eac32284990486174c0a9919f10060e84310816d02411c9e167872710d228245178a4915be2bf458e8b0f16462b44378923f13a6275c4ca898d18f61b14361921b037a37aa434c8631f6d1f864838bcb247e47da3e0c7fb0ffe1d14018856b900615aa393c84d1f6e48ca2b5c983249914b602891911d9e054a1dcc7c11f750ed655f8a0115a500c601887b515b601c4105918b08864142038c6af0d624142018c7ab00e201e40188f4b088621043fd8bad076a192442687451006295a1dac63f0c862d6c0a483b50772471c82885db0b1614b48b4806322223cc2038c7fb00e23474175c44110d101c635886af05d61eac03890510ffe34a4037886302a23f6c088854110061b02038c0310f56488450b8bd10fc21f543ef80710c7a12748e083c280e3014424f86450ad61c9c0a48daf00c500c63fd8a7300f21efc3d58bad1082212c4268443224600c4038803b0c7d01c68918649223e01c43968803046a295e56f8b1d164629e453d86f11a161cfc52b89d280e301c40a886470b06162c397824506261fa41658c288f7f01e41a18f47087e1efc9688a3a954b071c6784a738d5e1ac434d87ab14e6448c4318859107a200c78c81dd07860eec0a48ca50d822a3e0ea87e894f72c743bc8b2294d32aa45918a9114d2402c78d4a57932a1c341008a9094ab295c52a4a7788ae150484c805f2119203e35786b1101d29d60de846094e7) (ReplayFast.packedGroup 6 0x44a143c4431095044e30881d911a6169c28e804b022645f41d080a501ea0492014c63f0c862d6c0a791c7047a004c2a08041005216b44f8423d8b4e34da050c7fb0ffe013c03b87b3189e08f451180a100324264096852c82a700c42fc926281db0764308850081431fec01881870f660284039804f047a424c3328153142e1cac5118649189e1ffc028824901da2e9408642498c22223a11ec04f0f7d044e5488b2314f62b445549203104d02860278c4f0f6601cc03b87fb0062061c3ff863f0c86212c17484450882448404f85d30c220e8c02888c31372054c28780191f461fa2028ca7b0415013e40180510b96013a028c6af0d62014400887b319ea1abc3588051002200c40279191028e1ffc08980a1025a383c1d587fb0f663b442e3823d042614b20c3c743030d08f6258806306123e840928c850a1613f428383a11d0e1fa43bb820b95222af45688b171eea29e2027c8030d5e1ac402880110f6633d435786b100a20044027801905d618e432487fb0ffe1aac33b80310b86173c051820b142a08f40c38a130a2616645878a91157a0bf4591423d848630da105c051009e18e42e780a30186170c35786b10022006417587ff0c921fec3d986ab0cee00c406d820b030e284c28c804b0fc2244c55e8ad111c629e2105ca191f7a12ec3f0896d0bc62bf2027c6af0d62014400887b319ea1abc02886b10022044c018804f0f66006400b86ab0ff6082c22282131f06027432285d30a82092403085ad030e284c1508517146a0132109c4450425082e35780510d6200440898031009e1aac3ff87fb040f344c5878a91157a2c8c57e8ad11552298c9018980822700643ff803102a23f6c22083bd0a8216b42ae929d0d8101464018050821b2af45918afd15a22aa45318979247d01463fd8d1d0062043425687fb0ffe1aac3d9806f00a21924332911f0c72173418482870416044c103886910c610dc1f981870fce1ddc5488abd16462aa453c82af162d081e768856b0746081c3f08913157a2bf456883ed1551081e18487510462081c13641138882044a105c445047a0be2028c7b319ea04348c8812d006212b403787fb0ffe1aac02889f304160ac4296cabd164629ec33142b1888a495a105d1910ff61aac3d984a10d621abc33b87ff07521104105814905260f148ad8d012522086411e823123ba0ac458e8afd1552298c1078c7080a304348c88031095a01bc3d984a10ff61ffc35886ab00a22a342968a0518a605b42b5853114f22c8c8058b170e7646ea2b5c61113da06360928fa100960e82028c0310c221ecc35886af0d561ffc3fd8441041605241498ca508063b446808051061208f411887e90742141c7e8410d8ff634743d98cf50062043431b8a3b1a321fec0c386ab0c921ffc33b818d141228bc58e8b0f15222af45918afd14f62b4458b8d0b063a3b542db85b91eea274c53c89150ad62aa42988a0114c515ae18e86e1133914c61c4804b13ed140664283a102490636175810d8f6633d43fd8031031a061c35587ff0a0204345488abd16462bf453d8ad11552480c81c9033014a274c2e989150c220fb63708a62821b1ffc1fe87b30d5600c43fd8445108604344f982138b920fb2086c6110ba60eac05c810d0ad608f401f82370a26084c29887db168a018a461c30d00ba3b3c3f4850f118608c4139418d986e1d0c11f818c8a030b3c3fd87ff0d621abc35586770062295c2e9861113e614045048a49163a2a445918afd14f62b448058b1714c631c44e98995121224544b78caf222e29e42e48aa9196a103c51581fb007114063d985011432127451d4a5794ae3a04756811094af11043ff80b914ae3afc0884a57806218f451d87fb0ffe1aac22080a5163a2a445918a7b20162c5c63889d3132a32bc53c8a971552480c18d8f1a9477020461b823f00dd28d618691bc8bb729a456844fb80963f32038c6b10d5e1ed492480710bb613ec6294a2da4062a422e4c44522f109262e485010146285474382430491140692485db0a02314a512c8031d01285e2c5849d2131273e1cb89ce82872cdc50b8063236a050c00a4a1780be14c4036815281e700c42fc8611002e03ca500c1bf11f1272e7578b851df91f1637889cb0eb915ae24e8a128a9b153c2a686c284931404396408189a2127a027c0b30c22174a018c04f0ad61e940408031109a2102040c04f0f4a15ac63140318ff6013c2b58a3516461e945008abd006202041248075140e200c3248665223e198454892271b4e07544e987e50fd22424431831315a21c9e4e28a7884931fec027856b0f4a280401880810492199488f86611b4e1f14393920684931fec027856b146a2c8c3d28a01157a00c40408b430c86481c09688030492212c548877722a1281e7f3863f0c8614d40a18da721351c2638484f09403013c2b586218f4a1144972456b8ff63474027856b0c4221346bd456b8c421a6c35780310ff634740c3856a93071be48bb47978eee1dc2310c69b0ff618843ff92328c431fec02786af0d361e940188d1d09ee1ffc59186ab0cee200c0c38b17157a2a4418e8adf15fa13145248a2f14121bbc39c8c9504921ddc3108dc7132e31ea310c7771b4e371c0ab89970e1a080c503427f8ee20ae43f44249a3f21dbc51282e50fd1013e310804f109a1e5c13f8c4f0492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c341da418d8f623d1a0c3c21918490046008820482c707cc122415395d22b145428e8f14b505367f4905d03de09320a3c7ab1ded050e11a8ede821b043455b4113979624941e48e30821b2c445518b0d15961de47fe40f3956e2a8c2038aca81e31a0477c406f80521abc358806f01e2156400f40f180de3472050c749107d01c623d8481225e0fd41658177080101be01487b300a2007c8608caa80a300a4577404f847243f2018c74b0e6500a601880290d36218495e402980521e94028884d00de013c420406f8052014442687ff0ff635ec919405180521e9401887fb030e0284332911f1b4e0144431807080a3200c050911f00521e943328da71c4631f4324806f00a21fec01887ff0c4203c4036884b080a0674223909502861844059818c81e300a43fd8031030e01bc05087a5223e19946d392070b4e14ec13f40ed85721dc2050c029168601bc02887a5140e487a037c03100524b7c037866501e101be40180510c8604b40148fe70f4a288c6278adb00e601dc01892df0ffe1fec5488abd16462b44554840724321ddc28640518ff600a4028806f1a3901c618a87e680df218c6bd4051900600a40278051223e18dc1e840518ffe01441fe80310ff6061c01492df0f4a03cc8398d13021a01bc05c8843080a0bbc86e8775240618f40c081af157a2c8c56882bd126a45ba037c0290f4a00c496f87fb030e03cc08690730ffe01441fe80a1095a1ac40ed83a301da01c40378f3f0eee082c692830d0462141c139410d9b4e018c18487e681e71ffc02883fd0062028425686b10d5e00a496f87a50ba203c407981db01da0604037863d226a1dd2079c02900624b7c07880a10ba2171c3ff805107fa12b43fd86b10d5e1aac0c387a515222af45918ad1063a03cc79f850d00de060482681af0186036c901897d155103ce3bb87db08be274c48489c514f220fc27d40a18ff600a4050911f0c6e0f4468e40a18ff63474018802925be0284078cda724b9028635880290142076c3ff805107fa1aac3fd80ed01de084c10340ed828e28e2050c0310c22174c05c8da71a6a49fa028c7fb09ee00a2027c7fb1a3900a63ff87fb051a200c02787fb0062061c3ff80290962014405085cb0c7d028643182a31a2a169c62387e5062a1e3a028c031005212c4256804f0ffe1fec0508a8d01da1eac15187b30f6218fc3238457162a1924332924300a203cc8738b6501e20434119836081e3012c7d040ed81421fec3ff804f01e21924076814d109503b601480f10b8219940508a8d006212c4256804f0ff6061c3ff884b21ce0764076844506aa322c27e85070096165c028863b224a138c1ab904c81db15d453b80ec81e300a405087ff0ff6013c321812d01e2044c1ff40f18062013c014863f1a2a169c03b80750b1602843ff87fb030e184428d804b187e0142050c031005212b402787fb01420a8c3d987b10c8e0f4c0a79184814300c401484b10ff61ffc02781871e8e02843248665223e173414380f101da054c157884a81e33d1c3ff803101e21104842917d233e03d43ec816281e33d1c9278d5f01e902860278f47006200a43fd87ff030e18fc3218d150b16053c0a485a722fa467c05082e907fd028630880ed0a3602940258a9114f62aa418d85da8053013c050802901e2218c77b87b1047a19943308fb9191508f63d886431aa2068c5e240f3851e322a078c0f301e2447c15286610cca192401480a1009e1ffc01887fb021a08f442587910f561ec464582590bf239ca12cc051049e28245178b1d161e2a4455e8b2315fa2b448058a63244e14541b981bf139a24d45ed82d50f8a23f211ec02901e2192407987fb0ffe05362028143961e2a4455e8b2315a2298c9138f411d1d04363ff87fb009e054c08640f38062184407886610cca00a4050804f0ff6061c3ff80f31c06050c6458447109621143d587cf09f601420a1c5a70a3a144c02584d500a103ce018861101e2198433280290142013c3fd81870ffe03cc3d587b100a2322c124804b0a3a1f3c422908b033a173c7d040f3806200a4050804f0ff6061c3ff80f3149a014412481430346285c3234143809e212a079c449109503c601487ff07fa028402787fb0062061c31f864301e23a042e985f91f0603cc11e87b1178a05340d1884506c20d6c3e387d1074e08cc12c8f9b028508f6027864300621fec0c380290c7e03c409687ff1096044e2028b0f16462b44805840914c503ce02786430ff600a409687ff0a5903c630885d3047a02e404f908d034617bc422884b0f9e1eac8484029809e1f04050804f0ff600c40c381130052199488f880f02a603cc15087b101e2234a150c7fb0062061c0278029223e203c079811302a602843ff828705d503ce3ff803101e60a82175d11f0cca19240c388d30b4e0bac18987e9194a0afc1dd82af880a0abc86e42eb809a145c26a91dd15222c8c53d900b15522c5c6348a788053028402787fb0c7e190c5ad814f0052163c469402980621fec0c3804f014200a42fc81130ffe3d1c42582e9880a43749018b0f16462bf45688a63155206fc18d8910855f2c8c57e8ad114c648c45544113809e1fec01881870c220a84089814f08860a1c3238845142e1f3c28942a187a6054411e86468227013c01887fb030e02843088029223e203c33286490ffe) (ReplayFast.packedGroup 6 0xf023e2c64d1cfe35e23e0c8751c3d1be637c8dfc8f7f10e421b84f68f7313443b3c4ad0a2508fe27b823f226a1ee417c47338d463cea398c4dd0bda1a7c391c5f1077217b237ec19b0dc9040e36581028b971ed42e590588d57157488186aa8d7719ec57446b7885a13da255cb2515fa12ac58246b18356346a357c745174d071646b81c48d571d9c395469b8f461e1c3f485570ed91a063c385af0fc9198e897842d08fd196611d87451bd118f61cd86091029152e3d787ad09ed0ab63d688631a0e40942c692931e6e2dfa0f5c92712f6274c1d783ad0c5a20940f584950a960ab46ec463b964612e459246398b62349231bc37f1bed18861068bbf0d4219a40758f448bd32ea45a389f90bb229722edcbc314b9140630a804b0a01173e7aa8b951eb905960fd80051f220ccc0b28dd68b9b2b540148ac88b9738fc3ba45c3927627322e0c04b1c02038c64c819f20fd16ae32687f11796259c81d87590c59162635a86b309ed15f641982e3106d15ae1cb8bcc8abf35ec2acc4f70d4a41ba2a0c68919d914b643988148a33210c5924517888e13da28ac6ef1279143e2ba88430b2a2112286c5b50c5d142e5588ad914b241b454d4509981a1e742be87228a0f1fcc18f8321110233e4455879f0e3d140e2148360837306e416a407d9c5601f436245018b6243b227bc3ff240d138e18b87511a9913363a28f9689870c7489c44ab9eba1a246f744098e9e2eba1ffc7fb03310fd630983f487fb10441b2831b02150fd63a68c3087e702e40e7812287db16ac4f843d38b6e1bf44b442e986322c4408a82e887a305fc33940dd81c20374173803c877317ac0d48102876b181426b87470bda1b2c08181a90be10eae4f0883a810b3f3403a8a370dc61bac0bc8084874714943ca8760874321cc3098c3c872719fc33c8aad00522a821b6cfdf12550d565988e1486833ae4815433f8cf642a2185c27d07590bf6120872c808306fc02040b795f61de405b42eb89323b72174ca6515a62aac5938b07037e19ec66b9002859b2bcc01482bd9a9e2b9215dce37142214220eec1dd00b50a8e3518be0841b1a8437142099d7a41e41de41859a86142441a414d897e130c59a40fb863626444cd8b4711e2243c810825301f60cda08ac6db15e1043e70488aa82170f640c240bb8e92200205bca9f156a3ff456340279c7e009a036c1a901cd004e02583970756004c18b901b20ba38740e3806d00ba0b2415d82c7059a120c7d881a70c22048405f910f016e1ca427f83b8816f145c3e78a1880db012c0098317072e406c82e82350429010646c8d78807f0c5c7f440138026184430c8aee802b0e5c0a6401380da0e5c0258127016e273c05881c7021600fc009810f00820454020803f00da273c0e3804b072e049c05d874b0756005483241158ea23f3428c855f13ea018a020c75100da273c0258397024e02c405b810b007e071c009810f0082134400a8eeb1f9a3da410685ad00c5043e2f984cf1ea100fe036804b072e049c0588751072e012c18b85a704e6417428d81ef099a00fa085c04b21d601b44e781c700960e5c09380b11886039c00992b5009601b44e781c71886042a009c2090cb2004a085c5f101cf1adc01486ba816f0e5c05b80db839a36da036c75100d9036601480e680db01b4087804b01b201d407081c70726036c00d906681b7043c1cb80d9038e36dc03680df0096069c7b4833f13090366036810f072e012c06c82fd0216421426984cd05d2005c06d824d1741042e08782fd00da0e5c025830b20ba09cc1048237057a037426785eb0bd10366036810f072e012c05d80b1016e042c08a809d01b2146426684cf210a03d418589e2822b006c1048c2b00260ba4269906481b3027425583f500c60c441aa406d821e0e5c025874b075601b484284d505fa146c058858917f62fc407a406d8e960e5c02590b9021e03640d381c700da36dc26880b70a3614642af83f51e9a018a087c39700960bac3a590b9021e01d408a83f505460e8a087c04b072e0bac3a583ab021e181c308908509aa0db41fa83b507420d021dac74b0756421426a8c5901ea006425b8d4a86db0bac3a5804b05460db21d5c239061609ca1d1c0d900da13446874115821e0bac3a58397009642e408a83410612421406c81a700da11e426883a184ae1cc21b6c4d50b46145a151c10f05d61d2c1cb804b217212ac2b3803d05460c5c8aa850285d704541cb804b062e1d447f4905d03de0d541fa820906da00f4255804b0ea216b4175851686db0e5c02580db0ea216b417582090a2e159c18b87e904e60bd41264355861209cc23c835704990c2603b8073061609cc5f6847885fb0e5c0258db70a3614640e6855f07ea462403142eb872e012c17580dd09a6133c070803d185a4212175c39700960c5c139905d03de0af469980db046e421426682e8857b093403b807305790ba601e80f5041208cc13842bd89ca0abe00c80f4854703640e38d808543264c4af81fb0ef62f2c3788d0b18e23f5c19683e112d2227c70482dc851b16242ca86ea802317bc0708010850f0dcc2088cdd04ff24541594259957a40e4548423d86da298a017c789005e1f9a109c7bd1445082e21f884480df071c6f14051885e2f42014c06f00a200a42e2801e840f1274270420592c617820eccbcb124a)) (q (ReplayFast.packedGroup 6 0x220443e88ab082e0c2a01ec03d027e028a366c667221a1b343678306911b180c700436f8dde2a2214fc023053d09fe1b2827e81f70dbc07d47238baa1c8a409c67f207d150637b854085d7006c17544898f6a12221d1c6f70745201e3da8c3e88df052c23747e18f4628720a8c7b50ed905160a28f02827f04fc781414b82963c0a074c0e91e0502be0578f02816702cc78140b181623c0a05fc1511e05022e0458f028033006405f41558032055200bc01702a903be00b80ee81eb005c07a421380ee01cc07382128fa3012c59647cb857a2c1c555923514ca246457f47bd8f962c9a1ffc589247a0ffa35ac85f1af61ca483886b507fd1ca642f8d7b108221143dd843907fd1c8e52f92590bbe31840668a588ab341cc22385588dbf217442288430f7a2612365caf115ce2acc52d8ac511162ba22e5c9d120523c0a084d225021114262b4847d08f605e416280628913270c2e54457898a16d41f8c6f7137642aa14dc5b505350e7632687e087271cec11188ed1226267c4ef82511e220884284807e86d7088c1b3873b1cc50b9e09b8b4a8583240416a427386d609ca13fc27f1f510a3e1b5831b051d0a7e317862d02b612245a4428f840209a2143c31b040238d2139c3d90636331a138cc05066509a615983d91b6509961c686091c022ca413489d104c909a63048b2909be38040d5891684cb43ec2f5844c845f1fec00f41d98a961cba0c2c9b3042a01848c0410d94a2294c53f8373153102de5518393153d027e3fd801c809f169c28d401d803e050c04f801d0f22013c05b401d803e050c01480bb045e00743fc8d65030902de3a48257005230fc396872b046a1344781828f0d3a31b204fc01f0e9209940278bfb0052007400f8749028608bc08684f7013e1ff43fc8029184e223409680b6813f1d241ce8617213e1a6401d888d0c7e115c04f86df024904360a18d650052007c0a1827304ca08bc3a4801d0ff20c643fe8af3021a19dc13889fc821b01d4014872b09c2127405b812d0c82192413440b786322bcc15d810d03b2277c4fe8bf7016e46da132c22f0286007c014801d0ff21e446b2854b04ca0612139c60901c23de20c2c31915e60614138c9df17962c7a132c39d01be2f1a117c143045e18247c4425794722fc2117c1430ff2007c3a48849073a00a400e8871062e476c6c6863f0c863ef44d48b1509ee068c2b54143803e1d243fc80290ffa050c1cc8871062e3ef41178257074236348ed86430c7e35744d48481034613da12bcf8916561872117c01f1f7a02ec18b887107323e243a486010c0a309c8ed804909ee022420486ad0e52485c3214143803e0a1c1388143045e452c356854a8287007c14380bb0e92050c18682c10286012412b8265061a00a400e8313053e09c40fa4143809209c43fe801f050e02ec3a4827304de0fc400d814305ce1ab4014801d102229dc2f743f1803e08544d980610d96180434b8beb07e2119c49b46cb86c600a400e82bb1a261fe418c8af315e23c348c08a9d1796204c71d4271803e0a1c05d8749046a08e41604257803e0a1c05d8749061a095c13882350583007c014801d0ff21b2c61390fb1e0613dc5de87230e56201c22b86010f22147c18c8af118263c3212bc029003a007c14380bb05761d243fc825721fa1e443e888150c020c645798af112ea3c32143c7fd003e1d24014801d0ff22a040248287071608ec7508c5712f20b0410a42879a262b144ff8a3f14422bc45798ae514b62a141438a9c95031fe45568ae30ff21ff4556801f0e9200a400e8ab10c2621bc2d8881501762ad43c8854b030a1a7457889df0dc62f2c3248a80956b1cb412e87ec95633bd45594aad80522bca365c017156213dc8a786cb15592ac6356828e955b00ec87a428f803201d41474aa189ba1caa54bc44309ed092e179824a952b1a844204a83883637ea359c6b316d529465288fe515052a4e33d8d68951f08d45c94a1b8a4a44b2287cf870f6a341c0d580e70a1e286c2c88c8c951b0c744ad4a89898a3b34630466b8cd60fe235dc6bb15cd29f64b18c6089872a545608ad514fa130c58d4a87956629bc5758a8514e7130c56247c380ea01cc3e14a6996da29a47e185168147028c7814a718de22bb2534cb5d130a2dba52bc84303562102526c4f701ce1ecc5b94a3b950e29c47ba8ac681cb10e423f403d81ca00f2464c41b241d145668989090a2a232251cc6050e8e135c11785950e45288e42f902292af15e414088fb12ae01ac3479100942f074c43a8482942b15a41648da70f1d28467e189f2940b438427b47db8ad221ec3ed4a01933a210a4fac30f232527ce6228fb513e521b6436882893e71a9427b49f1a0e241cc69084f693db2a1c544867f00522a524f1c0cd06de324464b8a5c939f06ac07349b9810e1fa24c2c6a5130926762ca80e6930b1a9c27b49818b2206a427b4205840a256a3ebc23b0e8a1f5a4bec38922e125e600d8de092ab1e9c3d484f6821343fc084419b833a066c1b0492b9cfe207a488c87d094a21fa46cc3231d8231fa469c76f0b1e1dca461c7b71721223e3b787750aba14fa434c1ab09ed209e1c18bfc901f10ec795456fa4361b0c09d856f12a92006221844109ed1f86427867b19811f6e1de929702e6018a05ac0b51e051f6689783bc8f8f361410443c18532) (q (ReplayFast.packedGroup 6 0x16c4013811700c2159c3694117804e1fec4ba86130e9a21bc40a81170382047480b83f4822f009c3fd86130e9a21bc40a8975071a0e542d887f90066139c1758499003e0fd41e88117023a17c437582bb00ee0a348a940278ff625d4309874d10de20542d887f9213a3b2c08e86ed0dd616441d5802703ba454c27b87a30d3a19cc02e8ecf0da5009e3a6886f0b62184c40a89751d96047437683ab213a1bac2c8811702361fec1c683950ff200cc00f910307a219cc02e81730da6085c76782bb099e1a8c05184f70e7a4a2c013926a857719dc15e86bd00e60f8c8a984c30f220aea1d5c0610ad21b4a15dc2bb0a2a0eaa4bac5b110de1d34309804d07ea147424c8b91096f1fec25b496386362382065c0cb018e2cd249bc8432166210248bc975172a3fb244cc0f922dd217620a81b322dd041e0838f5c8bf702e42e941438c0217ec30486db0ffa050c2ad88e9101b44dc5c341438db6002c32481428f531d2405087a3184e2c7c50384f682871d247de8c2702862c7c27b87a3140d1d4e3d1876e8e471ea43b746df80ee08c48f0463981c62e947018eeb0c1b1a7c27b45e19d0208222e6c6790cfe1732248c0ad000a4802223cf1921961fa20cec64d23a901ee4c28a96806b0c6c2088491167500ce3fe807b0f5601ec2f0882b20c21fec1668e1310ba211403d82f7006621743d88c1d006a13dc68c8ac9033a111c22186e71a26496c3248d0c8bc31ecc4c2450b878a0f3c220c3bb11d1065617b922a80f71ff403d416f8b6a3f4a03dc85d168a05bc03d81950ff6379c8308843108219dc4c28437088210dc41582cd150e21743a98638888320ac1668aeb0dde25a4489850b08822b92285ca6d15863594285444191d21bbc53e8a8c832b21740ca43f195f22bec57f8779147501ee42e8b451a2601ec77788e8832b210479e898482df05bc42e90c1108105be42e8842806b10dc21c803480f721745c240338ffa00cc0b7885d00f61114223898517e613da03dc0332306110430686011bce203454e8bbd032a0da403d41958c1a185c52d407b9a2620ac16680cd14e2245a019c6010c1a2b940b78033088a111c01ac4f7130a21745b540338c1a2a7435f86010c1a185c309816f080a11044748aeb00661bbc41582cd06461b7c4b190bc806720ac1668913129625b44cf87230cee307449b803314b22a6c6dd8de6806700d439186ef098a1ce42f08ba100f62e5c0ca88ab2546226454e84c506460fc4635803292c7307433b87228dbf25b422088e91056180430682cd148d11060b7885d0882110c502416f82de1b7a49bcadd14c2336455349178fee081448d84bb1ae11b7e36f860d15da2f0c3068aeb177a2174300860d0c2e184c4b1891711d220ac300860d059a379c49b8a72922f184c30b80490c1a21745e28a6f0e9e27dc48b4bc5871629ba4b1c6f710560b3482f871512b6258c6cf872282df21740b78916978721748998916977b18043068ae4882f105c6674bb5909e274c4f08d9311391d6e32685b50f8a1d6c84b4bb393264ae254bca9710892ebe4ef9204810b1d342d886130fde205486b80848d1716d434580cb0bbd2eb623282fb0fd51d9e2678766974f1a7c8be4ba58d4639ca5d0c72105c21c721dbc415076d2e6e84585ec97273f7441143ff90b605bc35983fe9723017c2d785651d652e160b7898504152e061d08b2a96eb17f42f64b6f8166049a124c4cf095a09225b6c607009614c464d81c71c0228dc27b4b5d90ea0c5c5ae4b65a21a3efa5aec5b121bd2d6e3298d9896af3a5c8864b53a21a22c2590c5a916412d3639d831b04020ccc485890513462d1c653882f16ad2d2e5a088e8969321845a2cd29130a21023e9c1cb10ea1f4c2d78662908f1a9c4234b438a961cac26f8ad896831fec2ad4b3f8d3e1a8c27b472f8e8a08ec3974b378f5a414a596c43d08dd2b2640b8ac8965316d43268d8b0bb92c9e3fd8b189643218c9444b1f8d5a1aa427b4b1b99c6379a58cc0290ffa156c00e8b15970e23a2588c31522192c1e43a854b1eb62b82423c439108d2b8e43a869f0d462b862a584f7061e1f9a569c38915a5040e2f885ed01c2040a56dc56103a92b667de84f681bb137426f80dc95ab152c3f44ad381c62f1a567c6151f592b363498ff695832b04564ca7b0ff6488a560ce1114f52afe218843309ed0dee3a185a70fc901464318050842308441bd842917fa2cfc00bcabf0342005a55fd2710342055255dc5f709be17b2072c1cb01c92ae604984bc956b30343ce8f28956336b41ac4aab83f61c3a551c79d173d2a7e3d18a999bd200bc71f4a818e8a0c5c7e587e910ea434a53fc60f0ba529a6347900e94cb074c43a856a94bf1e0c44f4193832620da52bc5b110ea07742a58c3e8a5b0e1c29649cf8b1a273a529ccbd133529460e8908c9473193433c8ccb1ef51a1e26285b5129625b42f0868701964a8a510c86f102927f60e98385090127ce3a88d2493a329a43d2878516a647b452b844893872ea46c949798b020b5c4534975882a34f249bc85d070e27cc21a8f3d05ea0d62474c8e9157924663fd838d04ca18240718df7003e17c4700859103561ae22e0c3890c0e17022acc55920e6245e4c2884491d31fec559422d91d208b2488ce410e1a1c2c0fd89108d9f06440cb8e88882f39dc619430b8646) (ReplayFast.packedGroup 6 0x8c5548d4508360da40968c3303c60aa407a89c914f20c5c4d487ef0fda1ddc3d3854b104a2c743248641061503d653188750cee1a6434f8dc5160a2bf418b85b513c629e2011c1f71c5a16a443a8317070609d46e2826d0fda012411d87a7174e4af42af8b1c800f08342a7831d079e241c6888339014a001c592881723c6463442683630a3624944c98329075203f45548d4506ce0da40ad808f14f2298c18b81d3090211b401181a71c8a450a011ca6303a60c5c2408a17014a13dc5f682f71fd2008c37886ef01ea2c7458b9143099a1d1457086af0c06138400d89b28047298c7f48adf014a008c577860f015a22dc09087370e1a31ec52f412184da1f9c4d9887b00363e9c2e940f58de21bbc58e8b17099a1d1457086af01ba0b2c07a821481fb0c742a7820d079e241c6888339014a001c40b91e3231a21341b18bcb132603f453c837514c6074c4fa812101be13dc2d484c905161cdc324895f104a2c743bb89551d2e12aa090c121024a185404144c98a9e083448383cf102e001c8f1918d1a2203f453c837514c621341b185a902ce0c5414584aba21a2bba145c1d31c8a1bb20b3c1d302ce285a07ec20d0a9e0c741e789071a220ce40528007102e478c35f918d109a008c1b1851b124a2f2c4c9832907520c5c07e8a6301562bbc14584910b52370c3f687770d4e1e9c4ed88250e22101458e8969098630cc8ef82790c520b72248c317157e120435381cb16ba13dc02489f685170c5c4c98737088e1d144af8b05162e2c745c486ef0eee25a438785b509422bf42fb8ba50ba6255488691e70ede16a414584f681fb153c1068007231a093c1a1831d079e241c688833908aa205c8f1892501ee03f41bc8405123e477c45a815b011e02b20b3c5a91b861fb46e2887b1f0103f618b887513f9001e483831d079e0ce45e5882302ce40cc2a9877700463444106854f0a36249456487570922024c2c780ad06d20dcc07e8375145e2c945778aa915a229e4754865911462c5c47d8687075e42249308ddd04ee001c0f3879d0992188c53584ab0bee2e944aa876e89931e7444d87f105ba237481a84c913c226843924687910e2344324812d0c520b7409e8b050d7e060c28286431da63cfc07384f701d23baa2c7cbcb079e208c81985530a3622e475488868923241c18e83cf06722f2c41181672066154c011854f0a3625a424880a7145e3b6c86c4491863a2f2c8198ac90eae241c1e7833917960f3c41181672066154c011851b124a0c747548887114622e447d84908aa32f2c1e788232066249418e858f0aa117c65f48c328aa31c0c4b445198d4217dc5cd8bbe841b1544014854f17960f3c2f88777104a192428c8687160a16d457e88610e7a17dc3e4820c8ee716d457e46a788f6467403846878a9e2bba28cc31d0a9e154434388610d4a146435388408d4b360c58b45198aa2218428c86a517e514662a784f71f7a29e42a888611056153c48389c91caa407c28c473d90c22a52343c7a50f5642f22f8c5510052153c18e85f10d0e1eac2af87b115de2efc0ca91148abf157c58246d3945e282459a430b935624945178a09160a2aa458b8dff026e04e46ec830b0efa0e8a343c5f10aa221842a7831d152a1a1a35ac843108210dc4c2468780522c1457e85b50de225a22f8c5510a9e0f3c18e8b1d10c21e94492876f04ee32cc1d6451190c21442173c54f141228bc28d89251866477c13e813505cd157e57e855f162d163e3148e0903c642222a8c0290a9e2c142a78bcb079e205c2c7884d246617c432688250eee2b243d28843124a1e942a7901f0d6615422f8c54f161d163e014854f17960f3c2b4ca6b1045157e2da89ba8aa31544420454f8ff6153c10b8bcb079e205c5798033022a20946678777159221346e98c1d0f4a1ad489f80e70b1a1db22a8c843080a06ac61980e704ee16343b8454f842e1fec55642178ff6085a28ac369194627e210bc54f0a2a085c00f882b17960f3c1d4913720661ddc92f87a310e21d0454c876e8a9f145410b801f120e0ca43a088491702099e52d826706ea29ba28ac5151589085e28a8ac510562f2c40b8217022a44dc667426784ce2e3210bc54f10562b9c439831d0752085c3a089690de22bb43d18d09153e1dd434091028a9f2bac28a882b063a1bbc4b48ac515ce085e15e890717960f3c18e8329042e333c89b86011f120c145378d1106720d9c1ba80a5153a382c52d421790e20af44928907079e205c18e8329075204543148143075e3e24202830514de085c688837514b514564928bcb063a2dc4206905b0eee30cc8ef827715921d4c3fd8aeb003e1bbc28a8ae68a3728fc3fd8a488a2b18a44b445119f6a157a273c7451f951236245848c898715442a78824896f018402e86728933030400c92ab06b5111e3a280d8879b0f3493043258dea0c9447043e381c60d8412183e309ed0fd68e1927b06b50f8e3018ba4858f0b1c0bd8062844308843cf84131fb10f466d88ae48757111c3b7439591d20f3c12d42eb898a242c48389a317421a1a161c1cb0cc50aee3a38613004e16c478e8391009a295c268851d09ce46e210bc8490736074c240847d233a0b0c031817f02f61bb472f8511010507063b787730b1e14fa0b9c3bb023b10f421d84f6822f184c28e851b093212da013c74d10de)))) (q (q (ReplayFast.packedGroup 6 0x29ec58b8c83242513fe58b8abd15a229e46978aa889c3494455e44cd8ea2144a264ca9d15661aec4fc44ab838e0384092440990c61acc204407d853215f467e807c89231ddc28f877088973d741a38f54888f074c567426184c21baa221c69f1575102662784f6872b21945084357908621048f6858885d31a7c44642999c8e28ba0eec74303b907564f68a8a82eb0a64148814b028214cc031413f8ff2385a086c7511f95036606c80a107321d243d18e4b10e2342418b84ff0fd9036605087fd0e921e8c4388d09062e2cac04485850fd9030659580d881431d2468487f906ae1fec05d87fd1bce37e43a48409014237a410c80c1168204343de87ca821b0af454e8ac50636043442883d92062244c5e5890712d23eac41040c191d22bc42a7891323e9028620484dd09be028427b80bb0ff61fe41ab87490f4637a411a90db054603042ad86ad0f52327c2258b55196e19d2060c7f921b60a8c18c87a304ae1ff408687fb1bce37e408a82e9072a17bc40480c1027e28746d390d48183022417d80a30182017c0ba81d5035a1f942028777235e27644498f1f15890e563fd87fd1bce1fe485981a5014602943e38d230729102605d83570e921e8c39682191aca1fe43fd8df915e22b143fd8de70812244c8188a9c88131fec6f38bcb0a9e416c4748b410db50d5e3a487b510b624da185c84d0066011e422884108861ec452640218a360084433804685e7216c0c242b790ea11fc3f681cb056d0b9e2d48dc50dc50ade2d484f68553199c74e40e58ea216c4692898509c62d7418b87b109ee072c072887b0dd101ee4308b491a521ec403d403f872e00fa145c14500c5098e11d901a841b08ec7f59127157d07be11d8c2483c716244ce41858f5624da09ec8470a961ad2090c6670962174a087c4db09ed04266cb801681fb08646f440f583961b744aa91e681b30e6443883170e9e10243fe827503de0612045c54f041a001c59240258942174a011c60b1f59001e5e5854f041a008c8c69033079e208c0038925063a2b442068c3323be078c0ae870312d218a40454023841a153c40b8023004a21348f180d9124a153c0e98a790ad610148ef812d072e0c5c50b800703ee2f2c1e7881706520ea407e80f502ae057409a8401104a2c141658a7b021e059c13687e71c8a2afc5f681950f46450c0d58bbb1762409a07ec925080a30cc13b91df0a9e001c0fb8317063a026c09c8969160a1bc44ed810f163a2f943b7826d17da0b2c08440f5800e24942a781d314f215ac2028c330552078c8ef820d145e146c5e583cf063a0ea407a80fd030606ac14588250c9222c457740fd83a629e42b582f3072e0c5c5f6845302ce413c1ab810f04c61bbc0948e5912d2183c15e40f58a9e29e41cb800703ee0c5c517851b1796264c1e7831d1fd209b43578adf0e6e043c58b8b050dde04dc07a8c7b02422092012c023000e24945e583cf104603f409e8c3303c62f2c81983cf1046154c00382b7004a146c44f854f145e0c743818551011625a209ec007004a2f2c81983cf1046154c15b851b004603f444389211172153c07b8455120e0c7420d802b0e060de419a835112d103f62a78925120e0f3c40b831d06520ea40ab865702ba35cc58783af06c621d40e9840516a1022e0038bcb20660adc1e788230aa6146c01288a311f6221c4688925063a31c4930809b027a01940c785f080472f2c2a78817004646fc81983cf1046154c3248007056e1ddc01281f7041a146c492831d14c629ac5878623021e366c45188fb01fa29e4381831712d20b9c554838304da08cc53d81fb18e21414930808b0d0d0b9e0038025179640cc1e788230aa60adc28d888711a2153c49283290752351404d813d1c361b3c28a40fd8652093c883402381b2153c53180fd0046205c19483a914f20c2c554836905cd0c2e43a838309210b9e2a78a63120e0f3c18e8e9f1aee28bc07e80230d7e001c012851b124a2f2c5548d45083630cc0f182a905ce2094185889f05ba220431486f312d10c2e5e583cf063a146c2a78007004603f44838a631aee3a7c57789251552351420d8c3303c60aa41738825025a29e418b81f706520ea43288b050616233c47b813d030601943678f0b09ee2fa448a89e1107623243c88b171a9a08e44e3430b945e009444086f312d22ec42db869715f90b9e53c8317145e21d40fb87771f962d74024826f1d92060c145c78102430094443889f0e06234444089690b7604f207ec737000e00942a7851b124a2f2c4c983cf063a28bc0878b0501b229e43a8874515be2c5c10181fb0df21bbc4b48c7b1c12376447b889f24c2194c63b40d98402001a011c0070a9e2f2c1e7856d0046036441280fd160a043e2238e2c81fb153c5178007004a146c49283cf063a194c32880f5075e42241548ddc81eb153c003831d0c52080453c87450d49036643a85a9004603f42a78a2f0ada01d440c80d9160a043c09a878101e9043e00380250a36259c49283cf063a0ebc8448831083e10740f1810f0c5d03d600382b70eee153c51780250a3603d207ec54f145e15b403a8007004a146c5e583cf2066208c3bb8553056e0364582865301eb37741738b1d12aa08043f5831714f103663bb80d91b7e2b22011c54f15de153c53185a900ea21d4003851b124a241c5e583cf063a) (q (ReplayFast.packedGroup 6 0x299a1c8c69f08cd0c663d18318822f1d342d88551074231041c8804d0d3e1a8c08b8e24912f0e8443986130a5a25743a38a0087231d342d882bb18820e442c88cac822f045c27b8567112d28be309874d10de20546b58387004d202e18d8411101528061c3842902120d6c1ac83e9002e4a2c407824692bb0e1c214810906b60d641f383e9002e0f0c1768cc8921b215447747539a521acc2c48a968e53216c5e8471b9ee2162233fc845219a28022e2c85b145e082a2b9cba9127620dc2b988328b2b19ec5d4893b106e15f481a862f031e10922b9c57d0c5a18bc0c7857b084900766f3831d0ffa37e45c38d9111c202ec00e8d19148e1d5c33d86ef1111157e09691628a9f023c0ad813a888b288c42f8387041644ac5fe859520e90aee1d082ba81b3036400f443982960ef221bca690afa1cf200ec01f0cb2007218cca9f1a1242843ba40d981b20072185c57312b907560d58bec82c70bb40b140ff90b61d040c240478ff6002c07f804710562c6457a40479bf200a404f867701fe002c18c8871008d002e3fd8677013e1ca457a80ff0016156c47487fd01b22e1a089c8f50e79027e04f811310b62bd205bc171002d027e2af80291bf22d04474830b016e10dc3a7822f0ffa07542a78913206208646f4809e86170c2c21bc0291bf22d0447480ff0ffa000c0ea430b8ff602ec00541138cee10e418c8c1d15ea2d2c21c83190cee307457a8df90abe03fc40b83a9081a10dc05b830b06461e4438d811313bd10de33b8c1d15ea03fc3fe8b870cb208ba185c55f0cee10e418c8c1d1bf22bd418580b70ffa07541b2822f075203fc6f4802f043238fc825875312261ddc8534047808e23a46f3831d086d10e621c875701fe2c9a21cc67715ea10e402388e8887319dc57a83f10ffa03fc1d48d13086f1d5c3fd85c5057a1b6c5648d19212d0fc65b58445108908b6423822c86332c3457d867f0cf237e40148a46861710e471c88170cee00a45238679061623a43a0874f183a0fc44018ae4861719dc02340ff902e19dc426864f086e157c18c8855183a0c2c58688e9079229cc48686f7161a00a458186770ff61ff442086db01fe2b243c8862a94e7205c2e28318886f10dc89b87fb0c9d10e657a8741045d10de4268677108a193c33b8437087213dc3d88b7294e308144cf8a6d86922ffa530c43900dd297e26c8d52824f02cc533812681b702e406d47238c92029401244d58ea2135206dc39701b513562d6851c849b09345218722809f135402747d181be1f422d1c04b0712168c0319057095a43bc11992ab16dd168e25885a30a39296651b806d01ce067c09441dd8e861eac0ee915294af05c44074a4f8dde080418d8367066626fc5a689070f060e4a161d1e70b5216bc16184f6949b1d043d187e682130e1c5fe84290212458a524c84f24c9291e3fd8ae6948b442441a4a3f8f3e20d251dc1bf197528be21f88430b2a35bc77f81a9034a41da4e7c843139e1db2473c07700e6039a244cd071f0e10bc80f858d0b2212220e2c70f11ce08aa0afc15f038921b61fc886c8773390c67f894f0e861eb41dc4a2793ea13da2a0c4c50a8109e613e827912ad286e03a8073096a006c12646c58cae1b12508c0770f6226e24aec70312b925fe478897e8a2f10fc5138bf883b3137c0ec4445888a145a310c5f70c41281e613854b216e13da502c0b90301161e2c387e882d305a416e49f798e22c8a03cc0e300f2293a4f6c4e111c1193e5878afd245219e40148b048c6b18d431888850c9e1a1a33eca790cfa2aa2448c3690636213c4f089df13ca24545e5898d1e160674411816108423654114889080fb213c4c5807c93c715f438749c78efa1c3a24ac495101223421ebc3d714e926ee1b282b3122a00da4d4c7490c5125e638186288da744bc23d451b8a361b4a175c51b1b110a6628d829905d5032e14c851b019525d614c851b1769255e28d82991435244628d8299122124de28d829912f10e4e14c8392884b0a6428d8424853f0a6428d829e851f146c14c828e84ff0a6428d827e84d3146c14c8268924b0a6428d895682cb146c0b2414d8532146c0a641eb8532146c0f545078a360a6428343fd8532146c1fe410b8532146c08542a18a360a6415043db8a360a641ed49218a363752467c29918f122ae14c8a44914f146c14c8b12806f0a6428d8036912b146c14c889480ff0a6403f46958a360a6434a48a38a360a6495148a18532146c6ec42b38a360a64159489f85323b6a44ec2990a363c4a44dc51b05324472444c2990a36317a443c2990a36347a442c2991c11220e28d82991dad058614c816091030a6428d8cf68073146c01c487f8a360a64703487d8532146c5cc48798a360a646ee42dd8a360b722b8c2990a3615c2433c2990a363742423c2991109002614c800890130a6444147cb853221f23dec51b053237c23d4c2990a3637d23bec29911011d2614c88788e7b0a6428d8b328e1f0a6428d88aa8e07146c14c88a68dbb0a6428d88888d6b0a6428d88a080d70a6428d806a8d4f146c44346a58a36228a02bc51b00ad1a1e28d889e8ceb146c43f46298a36226a2f8c51b053222722e6c2990a3631722c7c51b16c5157e56585cd158d154e65083ee8aa3359478e80268a67257c578451597962bc4289cac9103d141653c8b23163a) (ReplayFast.packedGroup 6 0x1147ae8c1b04a504ce2ad87f91c22001456284451bf2379c13f8a6f0ffa0c140fa838717fa10a48e1912b0432090401383d1057a26741a183a9022a44dc2b989cd10460f144388108804f38444ce8265076a03ac0748a5b15ae06641ba80450e7e0e44129811515d244dc4768bcb0a2a35e48ab85391fe500160fa87fd04fe1fe4708830514de27fc2ad8de7075204cc3a08df910a20e3452d800504ae281c56b80eb0e7e220415189d3022a338a002ce111bf221442ad8a6f06e20f6422a871513fe0ea415e83d1000a21bc0138ad70e7e22041a082b30eee2b242028ee7136e29321c6cdf91c221d0438a8265071a0af41e880050c2e2882002c85113fe267408a8ae91a6200144e68ba914d222220fac7fd04fe1fe4708830514de156c4ce8de715d61cec25c8ac503ea0f6408a8ae91ba634c481689d3139a1e043c18909127610dc1b882710b8a3f0464989190fea0c8418f8af5053d10de3fc8e1109722b142ad899d1bce07d457481151a62273449d8ba904fe29bc6e987fd060a27fc52d8375086e0ffc6fc86bb065112e613f855b10e228044ae44378ff2156c6f383a9086e17146d444379c222bac428845507a227fc4ce81f5022a100c57441f989762ca2099c43f0e521712002d05b07b20dc44e684b9175224ec3cc80050c5e18b419484370266149c0fc87ca836706cc7aa438b9b4a018a13fc7f907161f5c13f468d8d1a10da201c3d919c612e465d89cd0f3a06f45d4800508b220da13fc55b1c22016405d85c51bf21aec5748dd3022a2b144ce838b0ffa379c1ec8ce304fe12e44e989cd12321e44498896f175224ec15e925508a220dc7848619080a100c0bb87c71b6d02ee3fe8a8501761d3a54bc7fd15092a1e18e8137127a42b253ec1b7082a118253ac0ad067126a629385231351167e33a859e8123196477384510eda021c1cf87e70e86434a046c091011929ce00488d48a9b15342544a4783f61df251ec3210ef928be17586c884c70e0c131440990c6102451e85888813218c7dc840894533ac47a382970b11228e3818f59114507762d8886103b905ce0b980b7816e0f0a1fac38507e9070696681c090db21d46d5886c8517297478580c50b1d05d63b68297052205d427b852f1f3e0a2a35bc42b0d6d21963c08674827b219409e47d19aba1b4206dc61101b61f4425bc6110ea212da3e8c1c70fa1289e3868331104118e63078638933b291c5824939967e2232497c317142d0a562508294919b02dc1dd451990c214623eec43f0f62267403681a50fb922d63d187e88dfb06a437e47bb80d624ba359c491155115ee3778bff17420712063c321018e029c08244918ff62a72194cce318060f641388bdb06761fd418f862f0c5a12e40ad857b0651122642687e30d662c742448b17027e1bbc0148b2314d62c143f1901f109a1acc58e907115fa16d421a864f0f7610bc55e84e1080a22643fb895b127a24a44b289d3075a18b44128277092122661e787bda5de2a42359c029160a1f8c2178abd086a138480f8405109a28243598afd0c9e16d444c8aef0ffe2c8c53588b50f7a0f3c51448b580522c142da842f086a138449e48998eae3a4a408c93d0f791f8e70b92328fbb3d947f783608ed727fc442474f83ea384a306c7fb15d5154618d8ea28a0f243c5c644b78b4614c427b44af872e370223ec3171be5119e23c87dd08f90dbe0de8cba800b10dc45a905b13ae26344e9890907b20ca4002831f066a32a40564329a0b6273449d8837082a15f41ec84370e1e2334442862f0a9e096c190813a84ff0f643fd80d915d2296c36d86bb1475081e3fd8ac483eb1fec01b41b992120aca0d9cb951aad05f60d9841512710216208827e806f00dc0198df915d6007c5738ac507b221444ff86ef010a359452d817d153a229c2088625206d05f66b28a5b049e21bc37780331bf20d0c7c586130c022b5c57282bd07a21ce448b8c15098a0dbc6778c9505c207a40e240858066007c57380370ca2194c6fc8aeb158a0f6442889ff065229bc1828027189a0dc41108f8515ae1a9c31488b9010a2784484888120890216534868d0e0500de0198df915d6007c5738ac507b221444ff832920b6274c4e68bcb132a25bc4d08ba914d21a3401b877710de021456b873902fa06e47c58a6f060a0dc41388f610a0d06e60198df920b6276444989d3122a214454e8ee50ed624cc20883651aca226452d408590de2b140198df90c2615440428a2f10162a720bec03302fa37e201bc0331bf200dc82d417d8c023fe4572403793a624544ca8bcb006637e44288aeb003e27fc6578a6f10de35943a78a5b02522b5c309881507162a7401b880b057904a61ec89d31212445c1b98995195e1bbc4ec88930e721c2c4408c7b0946080c0fd874911fa06e431440198c2e007c041839b1cbe21240e9812902fa06a40fa80190c1900ee01d8206889f1e8c3a083871bd2058c3b78da703a21e242ad92250632204434b90f6811b02341a6439f8ede432c3f5417d825612bc37584b702fa4aca125c1c901be04a20fac86f0c2e21240e9839b025207d41258fb1035212043f190e284970e6c0e9886f144e113a0fac61703a60e6c0948e5f10de01d42d4844f21c61bb42c68591073e05f424f9027255500660e980e3061e285c2408f4302f6092c17781f50032))) (q (ReplayFast.packedGroup 6 0x296c00288e91c262a1404588ed079e0c74007899d003e11547c48ddb14de099c182804506ea241412989bf11c208743c1876b019100ce0238de70c1a26740198df9006a00144748e13011625b47fc801e808f267400f800511d22ba45458b0b15ee1ffc2da8e11008e022c4b68c60803f1fec56b800f003e00cc42f80f909220e1c04fc4350cfe211404f835905ea162207cc01f0ff61d34007885f01fe102407c40ff801e0e6c6c340f990560b343fe80331c260014474804715ca296c54280f91921007e3fd800f000a23a40a9811704ae007c15e80ff07421fe408a8de71c22022c1e7913713be2ba4411801d139903fe3fe800511d21d343fc822301fd095e3fe800f0ff238443a3822315d244dc0a98ae51bf200144748a85170e022c11d89df1ed63142111c00f0c2614b208bc7fb02a6003c24881170ff2384415d87fb15ca37e400288e9226e2ba461189df01162a5a08bc49102a6007c15e8df9001e001447487f9022e384457a91371bb62da20a9c00f000a23a430287f91f121ff408b80ff901a3842001c84f000503e6045896c813f210479e858880b313142da8c94801f03e407f800f134a37e43fc8e11000a23a43fe80590ff62a14562808b081a24d44ef81531d2207f45fb8677013e399c304880a842f022c37d4207800a2c5207cc7fb0ff238445628059001e1ff45428dd3003e045400288e911de274c484899d067e36a41038a5b037e03e442d925b197619dc1f84207800a23a43fc8e11011625b400f82070c12186415e8d4124a9081e42d800511d20f1c83d41e58052267207cd26701f1058e31a864b0c61044e3b182790ec103e6007800511d248bc36540bb97ea143a02cc00f1c7100de34188da801f003c0898206801f379c709800511d200cc6fc8217126a244c01b87fb13fe2b1405d8d650922499c52d8a5d07fa03e40074037800a23a40198df91c261fec562840d13fe29bc3fe8a85063a0dc41828268800b00dc00280358ff62b92002c0591cea00d4002860c81f70d9c18d90211e16154410d89c6801727844ba89bc800b379c002849106ce03ec18d8035006e002c11187fb0ab60af44ce8aed23ae25a422b891315ae3c7414440fb81f6081a02cc0fb040e1fec02c40fb81f6115408987f91c221fec6e941138066384c4288df881f71fe40058e1115921fec01a8aeb13fe156c01b82bd1a32001424880fb1bf210444dd8de681f7384401b855b057a001424880330ffa045490e8a848143044c1404037806e00d43fd8aeb14de1cec3fc8e1107fe37e401b80350016001424887fb15da2bac5378cfb0ffa267c5d98a84806f1fec01a8059014200dc70940a180b22b142ad899d15d2002c00284910ff20ffc7088df91592308201ac7fb0069023e0fd89a8806b384c07f881701422b142ad899d000a12446fc803515d2045480189df17961ff46988a84806b001424880a1158a37e42088851006a002c57689ff0ab6267404787fd150a2b241ec80fb07a22aba07dc6bf10a2001424882a1101500d60508ac500162bb44ff855b133a001424887fd150a0d94378877901f637e442888a718420af45748601006903ee39b82f28143001405083b515ae016453788710e8218f452d804509221ff4542836706361fe4708845500162bb42ad899d15921bc439f8305050e4ae44cd80fb11e2243c10d83330ed60f7c064c9011cad02860058aed0ab626740028491057a2b9405087fd150a0c6c3fc805105763c747088df915d2350452d8d75192204242d5896c81431ff456b80050922156c15e805914de002c5768a850de21cfc1438ac91c25023e0198df90822384c42886010191002e0058e130ff6023c02c8037011e1fec02c80a08193185c5728d750b9d023e00587fb0ab600140478aeb0f4621bc3a086810e56058c396408f8016384c3fd8715011e00de01b8a96811f002c70987f9006637e43fd886f14de1cec0028f9d0e2a27fc24884550ffa045c5428019060a2b5c18d8367149e296c1f083df008a03ec1b58be711d603245c5887f2019002e3fd855b133a1d5c002849107521fe4708811513fe2ba4005845500b229bc0478f9d0ffa1bbc542830506360d9c8128df9226e1aec52783e107be0e4c4c98bcb120e1be44b48a4b149216f4314805711e61d244a281ed02ca12a414288910af9058e0b191030ee9023e3fd855b0ff238440058aeb03ca37e435d913715d226743d1808f205e39e43bb81f5a29a277a047c00509221fec2ad87f91c222bac00581e50f4604543fe8a85063601645378367060a44dc138808f0a16058c80e41e58f6a288a0ccc2971dce1aac36a408f8ff238443fd800b00b2156c4ce8005080a10bc35b91871bf244dc3db88c30e6a0664572400b83ea0ffc3fc8e110ff6374c56289ff0ab6267408a800509220ea415e800b15ca1ff4542831b19c60f641b2893313a627341388915127a24ec20781e50c5e18b404784950a9d07d63fc8e110ff6374c562855b022a00142488df90d76305c4ef8bcb1635066625d81b28267058c8c383be821316d489485de800b1fec00240b783e602dc6bf40279af2208454583d9159500162ad899d04fe1fe43fe8de714de0c140fa8005158a0e1c214844522562ff48e18df904320904061802715ca04cc44b887301062b5c084873f07d2126472f8a5b06ea) (q (ReplayFast.packedGroup 6 0x48cc5358da70f4a425c04c8179030b3d1c5148a570b110266001814716461ddc002814308aa48cc0148a6b212e26745878d7913ae26344e6893b13a625bc1d48da702ae1e1c3d2875715fa193c06c862f025a02640c28ccd17f21f547e3818d162e1b0c2ee8545098e15ba0c6c0031522193c57e8b23161e00a44ce81f90e550616001814716461ddc002814308aa48cc0148a6b212e05e6554831b0f79050e0018147000a1e94014899d15a22c8c79c840902862bf458b85b50dde05e43bb9025000629ac55e89ed139a2264412417982f2000c8128ad082f3000c0a38ad102862c5c3778029133a102457e85b50f4a3ce400284e112b6259474280d8828f1e1442c80050f4a2d7c1ab89ce8287102443180050f4a051c156913f01cd01060228e56800b1e9400288611085001603d8003000a1e944308511008215d458b80291a0e06ac4c28bed05de416436a849d111d001600184050a221e944308a95008200a44ce8715028620044e880050b622aa42708afd15a22af42da86ef12d213fc48986e102a6298a0b9c75109f5054e3a8804b0c2a3f32002ca950eae000c014899d02a603dc35f81730d6628242708afd15be2b4455e8b230b6a1ce41e486ef11b200144b488e1127a08a411380d1019e24d44c8892718f60eb41d7813502ea235c31481c3054e11720bac8f30e922fa47b0417380062aa40018029133a138457e8adf0b6a131439c86ef12d229c20a9c15302ab000c554823d15a1054e0aa81530d650556001877282a7000c37784e115fa3f4c53141438f4a3c12094c00315fa2b7c14d8a90822f06040e040d9800600a44ce8afd0b6a193c5918a6b0c59030600184090fc600a456f8b0f13e221645918a6b1cb6000c4f8885916460d0c2048ad10f4a20ac50486770b1220f403c82cf0c6e29e4548900b104632ec1b8803313a606f40db89351312242445d86c30b361c0c35a8629125a0f2c21382fe816f0e243a8804b14b1003e0018a9110b221343d28f39164600a40208a6b15a22c3c531800f037e19dc47c404190c21562019c00300522f2c04588e900f600cc2b4400f80063ce4014899d10963d1c4208405157a2184007401781b2005c4268ccd041634a408b401780060364014899d00f603041088803022a005c3d98f470cee239c0718b2314f62c3c568804114c5005e21f8029002e02dc820837f067a2fe428b81a10b12063427b40c18006036403d843f005220140238129002e050c3d884f701d603020a1c003005210fc06c8805008e04a400b80b720822b240a1807b133a3d1c79c81a90b12009c07789d307122c5c53c8a91132a32ba094c0031592050c68c807b087e00a44ce80771a521ecc0b988631e8e09dc149802711ce275407480e30bd626bc5048b1d162e2a445688a630eca04a428f8adf095a127a0a1c07b087e00a43d58f4703521c6c47380e7002e02dc94940d981b2054c0a140279592009a0a9c43f17a5050e001843f06c2036453d8b2304861134234812d000600a44ce807b0f562c3c5358f471af219dc2c489cd15fa24ec28640d9800610fc1ad8361005203646bf8233078a0cf403d804714d629e454882010a0903660a1843f06c203641234143800610fc1ad8361005201dc0398d290562172417a82ed1e8e0eec1e18473067a05c41d386c1100a05540598143005232c42fe86a1096a3cb433884fd0ba5050e03d88e6822f06a44c281e281ff000c84140f980062c8c5bc8b1c802f11a400b88cc81b310fc1ad837d104e0d8411980f904ba3f8c03d80d91eca16243ee858701cd03e67678da318950366001882700f610fc1ad838906fa0d8411d836307520d0c7a387910f6213dc0c180472016000c9198029133a20ac5918b1d14f62c5c5688b0f14d6298c4108b79037e27545c989af05b60e8c3dd40c980a226dc3f4401788d20a7402e80168183077c0618003005226745048b1d15fa29ac3278b0f0b6a2c244b6896f12ce4534317862d0efe1d644b48cfd013226a2023c003164500d60ba876e8067000c5a490252465007e14b843b146900763d984f68033012c3a88389005216c430a898504961bac371851d02f2159425b8672801f000c5878ad114c62a445918373111500161918ec680071ff43fd8019001e001447487f910e21d047088a8501160f3c4ef8033133a007c57486db030a37e489b80031746132431e89cd057a007200fc7fb0ff2384400780190e82212452d801f006a29bc0228a8506ea0014474808b11da0c14133873f04a6242c10c89971bd214cc5764035803e13a4595800e80671fec06c87fb0ff2384400780190e8200cc424800511d22a14438801f09d229bc01a831915da0c14133873f1756257a01ac03300321d0400788710ff6007c27480050c020e4434b8beb102a1cc42278a76806700a43fd87f91c2244dc06c820680071fec3fc8e110032003c4388a851bf22ba40018741102a44dc00288e9079e0c7400f84e90092296c060861d02860c14537837504e1000e007800511d20e640014019845e006435f87fb150a00cc00787f90812001447487fb150a384404589df00321afc019801f09d2003c6fc9137000613240608919009100ce00288e9063a2bac00f82bd15ca3504630896d1bb625a200cc0331c72183470988170c02003c439801f09d21fec7c48019189a) (ReplayFast.packedGroup 6 0x8dc12b40198ea214c4430801884af038c1c4835c800f27e400389de8007000c73742458006122211ec0030fc508be0018a2c8447000c33e42138006193a108c00313ed01e600180788417000c28d420780063a4a0fcc0030d9d07ce001863a83c7000c12c41db800638820e1c0032015070600192028353000c8f141a780063a220d0c003220d066600192268323000c8df418d8006413a0c2c003239105e60018e548057000c01541598006276a0aac0030c35054600183a6828f000c568414380062c7208bc00307490456001887681b3000c40240d380062b7a064c00315f903060018a628163000c3aa409984de0e5c024403b9dd610c45e08b86805340442be8702800b001405d400f8c5a18cc0c890c4800b003c04c8147000a050c3d2803b00061db429c851f003611549198029164603640698a6b12ca00d440089d719a100ee001800f007602640a380050286115491987a50052200c0588b2314f22a44535827301922aa48178213087e091c78040b1900600a400281470286003c058800308aa48cc5878b230c9e402c5318a6b147502c6001824f100600a44ce8005028e050c01d800f0066115491987a5161e2c8c57e900b152229ac37785b51046274c4ec896f127a224c7bd831d022a2b7c47483890ea2012c3088a591e8d02761ee836e8067000c58b400f80060274127803b028e00140a1845524661e94014899d161e2c8c53580b120162a440198935022a030400780ba822b000c22a900b1046274c4848a91162e1bbc5048aa9145a0c6c65a893d03f6080c0bc8885037a0b02060c09d0f4a3d1c00f8588801f000c0a3814308aa2c8c058900b0f4a2a440198935005200145358b0f013a00ec919899d157a03044f8800f00f2380a060c003157a1154805882313a624244e68a91162e1bbc4f68aa9145a05e420383d68177000c57740b180064bba04ec7a5013a02c483e8003000a2c3c00180b100521e940028147028600ec425867701760304064863708aa48cc5918abd02aa298a064c0031522000c22a9233008e49f44e989090e4e2af2060c0030052267400281471482193459140bb80062c8c5358003161e2af453c88e302b22432058c09d013247b204ec00300761e942c4884b013a02c427b81a701764a9c3aa40bb8f4a027404c814308aa00a405d910300c2155c4dc40bb8f4a02643b640b1800600ec04c814308aa1e94269858b0b0a1d543b887e90572284204ec7a50b12212c04e80b1100202640a184550f4a1db422880c081631e942c4884b0286115405887a51096051c00281430052267405d85f48183160c50840bb880a030204ec0030f4a16244258405108200ec04c8147000a050c22a8029133a1f7c3aa809d205e02ec95380c181c6000c53c8a6306ee066205dc589109602c63588448813b000c3aa85891096101422a8029254e17b435886070bf2076c27b81150cda165c29c80e924e20274224800313ba14e4297845524662c3c5918a63037e2e4c1e28116807702643d28029017640bc773803b16c216248a7818d1e8e3ebc82c403b800602643d280bb205e00d477381510a3e051c002814308aa48cc01480b1007639b43a29059048a2fe41e28b2314d603642e188228163000c04c80bb1dce1e948178151028611540a380050052414c61b87431432201c26888010936440c21c884b0d361b042ab80c91302067c12f825d1006135430f80b11b0100ee01d872a817702640a8851f0f4a1dbc0a38005028600a405d8e3f05da07cc03091031a121d1412280c101a7000c22a923300522c8c55e8a6b01b2170c47740c18b123d3c42540bb8006051c002814308aa48cc0148c2516462af45358a7911de274c48489c50f7902660a18455000a00a43c48099018202ec3ea86ab1bd238fc5bf40c18132051c0028143005203040698a41000611549198b23157a29ac531864f02ab0f2451d40d3800600a44ce8005028e050c3bb8099018205541a18455246603dc5048b0f16462af458b8a6b15fa193c0c283c90dde16d48a68cbb13a6273449e832512da06dc19388c71612034c26388091181055600184552466000c5918b1714d62bf427086ef01e716d484b40c1800602646d381570eee051c002814308aa48cc014899d01e62c3c5918b1714d6061437789d3139a27644848893018227b497781788183000c04c8abd0f121e1c3bb814308aa00143d28155152203047ba85c114f1055607189f1005218dc81e883d1c7e1dd488185f481e7000c002814702861ddc04c80f313e22af4977800e81e7000c22a9233005226740aa80f314aa3d5c8a68935157a421c554415588aa05540ccc003161e2c8c55e888b14c5061622f8d79156d026600183a91b4e055c3bb8147000a050c22a92330f4a00a44ce8757161e2c8c6bc8a6b13a627344eb89d9121225bc49d898d1126061404c86ef0de62c5c0cc8afd0c9e036431781a10e862b7c37f88bb0add068600187a5000a193c6be8afc8333000c3d281470286001422a92331b4e2c3c591802914d626743bb8d7913a624244ec8893030a02643778b1716c21d4c3ea818d8332309c27b41858006055c014899d0b6a2bbc57e8185100605e60018aa90b7616f43fa8a0908aa402c5488a2d04e6412445581fb040606fc44282c08133000c0a38b2300521ddc002814308aa))))) (q (q (q (ReplayFast.packedGroup 6 0x117c05d80511482034c25384a107f6011c5ce877701ee11546d480730faa08942fe8401086a119c6d38143040e03741ea818108ba277c2758e051b261b2432b82ea81bb17f439c84ef0066411c7de83c901b9119e02f81cd017211342e9883703ea0d9221ac36304460da4117831708be02ec11285fd00e61f546d486b321ba0c6c0288a4101a619dc33d80dd00661ce45ba84bb200211746d3836504cd037608180dd0bdd10061b1822306d208bc18b845f017608942fe8da90d66437418d80511482034c25384a107f6011c5ce87771312261c5e589ab17523aa440f8d9b1af2364c02b864912b2174c05c8da70286081c2f8883322021d82112cda906c608bc11183690d66437418d831708be02ec0288a4101a6129c1fd8047173a03241098225131626244c3896f17962ea44e18ea91b362fdc2be8675068e1cf41c0c4c10bc5089610980c91b520d8c117822306d21acc86e831b062e117c05d80511482034c25184a707f6011c5ce8777044a06bc0e686c50d92369c2778143040e002c1ea893d132a1a1c2dc8a470e190896117836904460fec86e8363062e117c069804714821acc18d80bb00a236a410983810802032425184a7173a1ddc07b845508ce10145578bf70366204c1ef83e113c2112406880cf0d0e18a46d382eb0efa050c73482250e051006064877706c613b427590470d9206bc233840517ee11244ef8da7040e06021c0c213019201cc6d48363045e088c1b486b321ba0c6c18b845f0176014452080d3094e0fec0238b9d0eee03dc22a83c508ee2084557844d13a627344eb83470842108c3c3899512de2ea44c685e3028613b4702877b0cae15c2039cda906c608bc11183690d66437418d831708be02ec0288a4107f6011c069877707020f1441089d3139a275c4b78ba9131a01cc064821317ee10141a3856b0bc606bc714407386c608bc11183690d66437418d831708be02ec0288da90eee0fec02383c51042275c4c689d312120b2c43d8a410942034c2fe85d3014a02e419c8da700c610040fb87070aba117425d84eb0bda30ec24f9047079201cc533438186c608bc11183690d66437418d831708be02ec02883fb008e034c3bb848308f612bc0d781c7080a369c0a18207086a0e040198f630e7206044ef43818e8a309c1c044359482032410983af17ee1d142a589e50fda26346ce43fb862e1e3443583fa80a30c5c22f884d00a210d40d44051909a079400287ff048a081c038847b233a102402880590065117e0258751200a0b2413a445d86d21ffc0238207028643743bb8223045e0d8c6d48181133e277c64380330e8a040c6138fbd09ba037427b85ef095619dc0598833046a2ee21b4c6b306d2437222bcb9d0e06082c0548628889f07ec49243c193262f2c4b48ea9104229246cd85b700ae0cc44a284a90e2106064c98bcb144d02be0a483c1030202bc183837a86230c441658df287f70fec257444d880a106c23c912f11d1112635f8213106e2abc4ef83c5079e2f2c474881f017605243248a04803b218c18b8fcb1b860072222c32307f30d5c13343eb90ea0fe41fd83eb0f1a19ac2d7846d22be21a443642f5807e1d4418b82f5002a1eb4009443f8ea20c5c03b85a715aa005221bc1c70a9510d63c5878d07f212ba208d1c3082110be05f8376884f13dc2a58e86867b0c9c19e806288233e3427b440f8396152a1ffc30f05ea1faa1fad12f0b5e10a443a912b06c211c474e85e70dd10fce18782f10fd50fc643a8dc30fde1adc80443ed829e0d6c1bb43dd8b520d5c37443d988421c0a1b4c36901810f5e2f685f50c06030c060836906990b6e33b8376840b1314102407980f2380a02cc21301a601640644099862e026435740a185b602821e8c31b11d2005c35943cb828e43745ce883517be0f2c3c8879b036e18a40e092c48797404c44e883484f721ac1f583c71f6620a43d68ada844b1bc413d81fb044a22ba1e4c35d063213da1e3c86b09cd0efe1ba80c087630ec41d6813510f10ed686e86b3045e3fea1d7c1430066000c2a99204874f221434341b7837a06dc4bc41c1a1ba07040bc8f7f1a710e9609f8ac087431bdc79a919687371bdc3ca8b9e82f72cbc52f4125872e120c0bd812487330c748bd439184822ac20ecc745047607620f5c7f303d50d9e1b38b4c871b19e45944001863e0002007c7f5001d027632b809c87132f7431042c190a20b0201ad02f00690e1e31186bc86ff188c35c437d8c4614fa1bdc64513390dde321899c817f02fc4ce436f8a6e26721b5c66113390d96332899c829305244ce414f829e26721aec6ad13390d6e34e899c86af1a644ce433f8d2e267219ec65f13390c9e32e899c864b196c4ce43238a76267218cc6a913390c1e29e899c860b14d44ce4165882226ea000c00102c9027642a809c85ff1c4c48842f394922252176c6110b450b362da854082cf21d40b342c186e6217215ec85314f9032e5ce80ca85771d445b640138e96004a15ccb3f16010ac621890c6855b2afc1fa404f8e86013a072c86301c901ce03986de854717e43b3429d8f5a0dea14dc87b0a110a2630583ec84ff183c1f942798ea214c2139c061060d09be3c68a1484af152c7bf41d5a232075412b418983121092133c63f13390996320899c84bf191c4ce425d887a0d6a12cc88d167e) (ReplayFast.packedGroup 6 0x19606987390dde4374474808b133e2a8c48984050baa0c6c5ce80f7032a1004493893d082e01943cf82ee882f16ec2ea80f7082e060c8f584f6882f163c38790d1117e0352200d0dd11d2022c4cf8aa312262e740d38c33026e09dc17787710f3e0df43878485117e163c06a90d0832b16f409c91fa81c3180c532892f062e25543d381950d4610b425585f3241646741638a1b0f9a09b2054c363045e088c1b48051021a047c0c88033027e011c3ab8da901a60c5c86e8b9d0d6629040d480e103f21cdc377803707ee014c054827d0802364c39e86751d521e0c1018d04880301441fd813f008e43741b489df011623a48178a67017e028c05980ba87f70c1c3b6427d88421e7c1148a448153366c4e68ba90152108451f40a99b3627345d48d9306361bbc4e9893d1212265432b83e102ae00dc2ea873d0d6a09f47b08339015216fa13ec8f50eae2fa405788e90836105a029c6ef006e011c18d8b9d0c9a19ec541827d00a60f845ad81f313a627343cf893d175216f42dd8d9304161cf42c781fb115a23d4142427d8cf61bbc1fb803704fa274c4f0819d1b2615f44bc427d8dde0fdc4ca827d0f06080c386427d86361bbc49e8a830d4a1a1c13e88fb110a1e7c14281fb044e22ba1fbca49166231ea1d3c6a50d0e19d447d873d050a364c4f089df127a221416dc22703d909f633d839d106609f44f041f9862e07e43f4427d93421bbc39c8781127a35b41d3427b885a2a92070c13f03522904023879112aa1e9c1a281c701c223a435b8479078a09ec0d6814f0c9a19ec0f9427b83522904023867706ba19340f941f9827e011c18b90dd21a607e402f85a504f623a41a28791143909ee18b86b7143a25543e7806e83f3434c8c087cf0ed9064618b8745032205c6684869b1bbe22d208fcda9021a01441b48223045e0d8c1d2811f032229040fc827b008e05c413e87910a961ebc1ce80e1085a0f2416d427d845e088c08f81f90e8a2a8413e86b715b233a4237427d89be1caa0b8c1c702e107e61b1822f04460da4028811f03220e946d4810d0d6623a413e84e7086e07e213ec41b14821d1418b90dd109a21ac0238345079e48645418aaf0f2204b433b87e915021cac13285611bbd07e61b1822f04460da4028811f03221d1408683172302120c09f919c83231d1418b8a6521ca059c2a581950d463c9208fcda9028608bc1d285d50d66437418d83690066000c37b811f11d2372440b834501160f3c4268191109e277c0e98603119219dc3738649104a18ac4ea89cd135e248c3b0876303f215e413e8694823f37246d48223045e0c5c0288369102e047c426819103a6299430186b708560a34161411f9b52000c01983a50286043406990dd0d661bdc39c8181133e277c08f410d844608bc18b90dd00a20da435980130ea20bd401f810d002a4174521823117762134431886b1b52011c88d876f000611041a2c08b16790cc652183f686230c8c35b42ef9ada1c7c38e822902990bae4428e950ef90046301801085b7053c0d642259dce40bc3b68323060e0c1435b84f703eb44bc21c41cd9b36195c50641718e8a2d0a009c01300ea10fa08fd1d9068a20d2057c76d08a20c140314011967e0042039c14f12aa00d2030c2f502190146117822306d20fec1b1831708be1ddc35990dd0636034c0238073044a290403080af03ca00143268143040e02ec0288d7901ba274c4ca811e815f02ec117822306d20fec11281a91b520184520804721ba0d8c18b845f0eee1acc0b887871b4e073405c844d03ea2abc41b83c5079e277c474914d06ca02ba0fac6770cf60d941338c650ba505c6117822306d20fec11281a91b5201845208073008e0d8c18b845f01a643745ce877701ee1acc22a8143040e01c408f89911332265c4ca8ba9131a27544ba8ea91492366c41a81558842108c2b8411f93f61c4439b873903ee00cc1368103046a08e426e914f016612aa038ca4101a60c6c5ce83630192084c1d7800b0e8a047a030c225148201cc117822306d20fec0238363062e117c06986b321ba0c6c5ce877700c2213443187d51b5202ec2fe80c9042601c40a182070016047e49e8995129a16dc2dc871103ee0cc40fd8275155e1f2c0218421084613cc39e407181921ddc1b187871b4e0734226844903ea2fda030c225148208bc111836907f6011c86e83170eee1acc1b18061000a1e1c6d38da90352073425783e902e211341e2887b11d22abc54182da80c30894039822f04460da41fd80470d66437418d8363062e117c0a182eb0ad601c423d811f00c20f1480287370e8a4a1c02881a908120552175c207028608945208073045e088c1b483fb008e43745ce87770d66101417580bb0bfa032410982ef0c9a07946d4800b155e2654198871085df03241128a41045e088c1b483fb008e1acc86e831b0eee207c06e89cd03ca2ea45fb8da885d709140d44225845e088c1b483fb06c60c5c22f887514ca285c18880bb01e721ec0e988750c1e0aa45a986ed00c61e3c89781ab0f9202e428884530ba60bbc4bb407386c6088c1b4822f062e128405d807310ea074c50b860f06220aa443d85fb00c501ce1b1822306d208bc05d83fb008e1acc86e831b0eee2904028807303ca001432682070812037607980c880e70d8c117822306d21acc86e831b062e)) (q (ReplayFast.packedGroup 6 0x117e43a81d313ea24e219ac3351806209222ec31709c621d41c183eb003a08dc7648b3f20d5114e2248b5c889b21d42148b5d09c60c5c1c18c5105360fac1738ec887a304fc18e83d0889710a44744449862e0e5c22f444187be080c1a0443f8f3e474a0a4c0570c5225843a485a1094612fc27840738292369c039443b867e17fc2d892c10dca0ddc43a92c2886f17fc2d892c10dda1b6459f428f827e1acc6d48047173a0a3a0f5c3cf1392106c48481ea851f076c1478146886b04fc11d840b04ae3dfc0c28ff112f910ae19f85ee81b304fc06c4417881634e21f2c33f16710cf61f483e484f721d43d187430b623534340802f061e018c19e81d10f820f7413d440b90ea0c5c1c183eb04ad100607a847e87f71cec39f80330772034a1fcc6a5008a240c72b41098d1204221f5c1cb086612021f2c6b708fd0f8e305851c87af0f2402fc05f06ee053c27b43cd8b721f2a1e3d1cf0ec50ece3e588bd0e7a03542a841ed844e0a140f643a783f60cca1c0ca530e19039e01e80e684571a0c342822a86d309944b4422b80d606dc481822a86b3076c41a43498072355a1a3c7911efd0c9e3a2839e861b149c1054309a23210ec49c4305a16e1cac61f84d1165909660a3837302f2030412c8d3885eb0cfc2f6422b88c6405423041e983d208aa018c4d700622cfc59c42ef863e0712174c0a11ec50b3e40784f684f70d6c27b42759972018a132c31f1479093609b840a845f316c0694089861a0222116c31d110a228447b83cd0d0d06f60fd88851012240445c82d5037a2ae2111cf3504590186183806083f3221c3cc8760838f15fc0d5c06b1369068e182807306f506767578764832f0dec707837683230dbc1fc41678432063439c8cea82ab1a441c0412180060fbc019411f944a174a086c1d30c1e0aa2078c60b07ca44bc740812081a310a40e989fd0c1e3a6c15483150cde4a6a054c447162227f2040c1971fe901f604680ac80e31cdc3a282871a7101be174811d07c50186256808080bf0c8c1334059885209041ac8361070a03ba00dc01b143e2e0c02f837c80a31d943b187990a510076135826d0ea20122005c0a900b2084c520801d03ca36a4111822f062e437402883690d660d8c005804b00261d4417a803f002a01843f48231109a21ac2cc85ad008e01bc126800280df20cc1a289e511d2263489786c9035e0c22005c10d01520164109801d03ca36a40648223045e0c5c1b486b301a601c43c8800b0f462554019806f098a01f44f0400b80e21e4408680a900b2084c00e81e51b52088c117831721ba01441b486b302860e9400580330e8a152c03789df179626ac3b0851f01a221ac023884d068a208447483c504f503460e383170fde46042b585610356068c132406f907620cc202884d00dd002e00e81e51b52050c038879101a6043405480590426290406490dd173a002c359407181a6043405480590426290400e81e51b52032486e8b9d00a20da407b86b3044608bc078814300e200cc001800b898a01f40058dc880fb25bc4d0807d0bc501c61d2831721ba11543a283c70fd2011c0d4859901920c6c5208b9d001624f42dc821301a625bc06b899500e2129c06885e3098213b4386818103f6277c3be8d9313c503461a380d117ee2abc4f283df07c2263451740f180a2088c11780f100b200740f2822f027e06a402380d3021a02a41098a411b52032486e8b9d00a20da407b86b308aa088c26281f90e6e0fdc08f898b13a6278467e8ea902aa2fda08fc96f134229b42f1410d81520164109801d03ca36a435990dd063601441b48223045e04343f8801305ea00fc0308033148621346f2876f028504360288223045e081c377815901e300cc540876c80b3007402c832501750166117836304460da449781d3003a079453283eb008e437402c912f11d2022c4cf896d129601445ae80d310ea1afc6d480a9019203dc359824f01e2139c87280330e6e13145ff86ef17420d2455188a30d26178a078c22f06c6088c1b4892f03a600740f28a6507d6011c86e8059225e23a404589df08da10146d4879105ee20ec27b867703460dda03ec3490e49016643a8327233a0f7435b401d9b9202a4111822f0d66437418d805106d203dc22a801d1b520164474810d023e290432688170352032434485b5173a01f44b780f10896277c4f28bcb229a26346cd819d0f02389a08fc05106d2088c1178363125e29941d986b711a6081a086c05911d208bc111836900a21acc86e831b015200746d480c90b6a0c5c07b845506c624f408680330e8a01f453281670d6d01f64f080c90d12205c52081a90c9a364c03e410d8e2a4374359831b015203242da893d13c2274c02c822f04460da4028801d1b52205c18b8b9d06c60434025875116ba005413a9005148206a416781f7054a002c6cd8a49206a0e9a086c0c90d1204a202cc0a9019208bc111836900a21acc86e831b003a36a434485b5011625b44cf89df08362a0c4fc883b148221343c884e309ce439406980330e6e131437787210692179200ec317000a218c530801d0ea21d14103803300b22c843df8a64815308bc204810d044608bc18b86b321ba0c6c028836906c636a408f813f008e064401980a9125e29941e2840501c2479c2d785a9225e23a4045891300ca0fec19f84b507ad) (q (ReplayFast.packedGroup 6 0x37245ce8837031e1fc438682110402055c69c87e11b4e2a020c7c93b1112063c3174211932a31ec386870b0d0e07ec251888504ca24f2104ca411b9219343d18ee30eee04fc8178ee7006a1db469c851f040204cc1e2827110461fd473f4133a2c604cc39a88c322ca453c35b843883e7036402380331b5243746e488e90116244c0bd874522c237a40b8c6b30432412a09fc3170e8a05c2079c13f01e5038609f80e0803304fc00c4017827e005a07fc13f01fd03e609f80f883e304fc2f041b1827e08420d4c13f03e5068609f8208830b04fc0d4417b827e06820b5c13f0309045609f811480a704fc3c74047827e06a46d48a4121ba011c5ce87150dde014c1d2814300060f54098816313a627544e68995134226bc5d48a030e1a2df45f7843f089e20ca0b1c39d07aa1bbc5248d0b1b361924352867511f6058c33b86830d0a099c39e851f03e22df416f89531359058e6b48ceb13be0b6494641318dde0c7404583cf068a26fc4cf89df06822ad4507843f1b2207ec0e24053827e36a437784550352290486e80470eae056c1d481270cf604c48a68d79073a26244ef89d3139a27643ce879f106e2654230870d0e1607ec0b1805302d5058e09f80471af2273449d8b9d0a8e12943e281630b7a063c105416b827e011c5ce86870cea221439e8d93046104c609f8a411b5219ec1d487570dde11540d48047173a1e040bd89d3139a275c4ec89a11752263455a843f106e091c029c131084a014c09f80470616411a098c13f008e0f8432681b10262364c0b586b3015610ca123c67b175220dc49d87810f06193402b84d712b21cf46c9818f057616520bdc13f008e1e043c18777148219341d487571b521c540d48b9d1b36208c26b83c5001e014c35984291e92458c6b383bb1aba0a5c368824706c2459c074895502f613da007c6a711a21a1c33d86ef001e26244cf89df156a10fc12dc8370b3e36f439e400f92861bbc4c9800f0df225a42548aab1109003e4b389071326003c197832d1d5e3f3a093c24900e61adc18c812682b704fc37790dd008e2e74474831d01160f3c4cf89df156a10fc6c8870f00d61cf445b88fb05fe096c41081e30682274c4e68be9127a248c844815b06a1096e1e7831d0f06135c6cd8657139a096c138892302b6229217fc13f008e437447483cf173a135426b882103c60d044e980a70406265417f44d78f06219226ac3cf063a195c055825a89730c9413344b596ba44ec1ae436995922f2c4d58b5b0a2634ac3b086510d0e149c3138368857312dc2fb8ba512aa40bc15c43e390ea12e215cc87501ea12dc2fb8ba505720b9400f80b0862301cc124831106f502f619288750bee0f8c19f86e70dc622c47df81d10b5216cc25a80bd0ba500562fc8317002913460d18073253507b618d86ef0d0e1a9444288fb03f607b224dc1fb09350aee2dd864d0a5618c2124c0730fb2068e1b58787034508c63268594824f0c8c12f403f870610a46b084cf0b95005615d8397007e092402580150462049a264c955003d13061c18abf115211ea25cd1e7058616bc6aa42b58f06208415a870c896f17dc6d3866903a20fa423c90f6892321d424840b58bee0ac405a44b38b62138c64784cc892311f4086912e891304fc06c860b0b62138c5ae8453099a174c2c98ecf017a1392233c0d907220c5c1c18639086e007480081f7005a1e5c5c444378bee17b459f86d923290f8e2fb82f4872321d421b913b16b90d7630584e32372255217ed02f23fa0ae2172c87512aa1f943f385a908cd0b1643a82c4859719dc7df42af8b6a16dc2dc83250f963efc43e8c0a81eb10dc88686670f120c5415780f50cc62552162c43722760abe2d88b57086d0a7696384470152443455f8789062a2f3a130c2af096508ee10c8098809f182c02741d9819a0422027c7430b62013c23b910d05960b143f6854b039609820cdc31d176d02d659f85ec815f2d1c5d4841b0bb620da04bc219012e4082044c4910fc901b63a2823b0336152c0ec808909ed018603087a3053a02bc01a902f06ca0ddc05a806d014506b62fb84888337053c075835d087a066c0d64257864a0fb412b411b864a16c43dc80b302361e8c6f483ab166e42dc1208da70ba200f427b411b864a046c05941978ede00bc3f382e5010d046e0cb814f017e152c17e40b38e86182c2d887b907c6174c026811b072202ca257c1fb014108963bb8225159112760fd870109370cb4467896889331b8c45886e709ba16bc0e884b31d32174a24ac6f110ea0c5c5be87650f2209dc2b18eed225e0ada248d0d30ed912263a287310f46342441f8ce9229e2cfc86d85ee82e31ddc0b88ac8835725ac5d485b50d123e945ec8acd0afa06aa239c7450eee2b243d190e480631d1430585b10f722a3c2398030802321d40e98efb0021120615282031efa443475a80a5004a1c4223cc87525a62cfa23bc8750e86013c2d88e7122190f8e3a185b107c511ce4a790db0a95103e011840f09c50cf62d481d1067911be05985d287571e8c2d8874307550f7643a838503a6183c4fa83dd049613da027c7430c16111c8dc804d0a96013c6a68467861e13da231c20707a22382230c3df04063ae2224c1fb041510ce7a480c0841b1f448b14013841a1124009426384c6012411d8257086625f2112c7a30449) (ReplayFast.packedGroup 6 0x36a45208dc9173a00cc377873900420e940a18003240a32fc4f089df0caa195c4ca8bcb135606c47548b7d0c52015c24e89452345008606588e90e7634e439c86ef0192084c0c28da9148237245ce81030f061e04382804113c2277c4f28909122a2f2c4b3898d1b361a9c01088b900ce1acc18d8969066e16d41a8919b0491019e5ce8629119623a406980c9042629046e480db09a203043268067018e04ec608404188aa20dc20280410492366c1f086570b6a2734062827081971cec69c873901a6032410981851b5229046e48b9d063a022c15d896d13be1acc81a88370afa20cc06d82f30e2e03044e985e31306242406581fb1719003e00480c9042606146d48a4121ba37245ce80d9001e1c540a788e902b6025c0a1820700a2274c4e689951752257c95c857d106607ec69c879922c21acc18d8d3f11c21cf42db83cc80a343746e480d901921c540ad809702860f541038b9d036229246cd862900a227844ef89950936257a028cdc91492437406c80c90e2a056c04b814307aa2e746cd862912a235e40d883c5040e20dc419813f080a17c4359818322c2458c02c8d39077602fc95c8277090a26445bb8050812f1d5c04b89cd175220dc202824902c319342da818e82b71c546e48b9d0eee0e943bc82250f4619342da876d0a3e18b44bd896712ca25bc4ef89d70afa20cc6cd84d7136239343d0414f830a36a486e8dc9000e05ec098d1610d65003e86e8dc9173a00cc37780150752003c0818143000648144ef8bcb02c5040e1d48455012e27345d48837080a092432685b5212e031618d8594812f40ec6bc86490621003e1d486ef08aa37245ce83a5001e27345d48837080a010412486570b6a258c2ca400f9b921e043c18779074a0ea43778b9d1b3618a4479800f0d660c6c13e8285012e27844ef893d119e07ec16d4097a06a34fc381400f9b36135c3c08783075210a402089e112de13443268f7b001e208a020c7810f0618a43bc83a908aa40d42be87030316092451c81f2802b43746e488e902b61de43c98130801303640048015007f0fec69c401581b2002400a8033148236a40c28737007e010447480c5040e050c86e8dc9173a4584359831b0772034c04b864d0cf635e41ce9097229a274c3cd87990b7a16ec489898913be2424788820b03f60ccc1ef8160812f034c18d8dc9173a053c4e989cd13ae26544848915127a2ea478880970206078c1ef8ee8820737241f086571aee0cd413880c1014a07dc1cb85fd013212ac0818239046a453a0f1c1e30c521a0c0fa40978caa129c2ce87110aaa07dc0fd8493012d07d644e8db90e05078e41b8833080a1e4444e8aa119d218a405f85430fb1053e18d85d51b922e747548a491a16366c3248629029e04fc4f089df132a242449e8711066e024c24688dc827f364c2f88833106a1a0c1ec40c58e6e1e8c6848127184e0fec55086b7003634e418b883f0d3607d48a74041a1ba372406c808b122640cc4e98909171a27240fb8d3922c21acc82583b9047500fe6e483a51dc60fec09f8d38802b1cdc0c28da9148243746e487150dde1ce439d80d31a7217e400a8041074a050c00181e3073a0ea401f89d313aa27344ca89af17522fbc5be90351ad23d8c4e586850e22080c257403f8752034c2ea8dc9173a3aa45248d9b0d4a015c33a88fb128e00fc4f089df134226ac5f78b7d05b22f8c2bb848f099500fe81a8d691ec61a1401f873d08421aca020c0c10e7634e439c80d30dde1cdc86e8dc9173a1d5c02081e30752049c33d8d79073a45344e9879d0f3e1c6448989df121220dc202825b0d660c6c788834f0e1e1cf406282eb11ea07ec457833305560a1212dc2470232169c15141e381821cec69c83170e72034c37790dd1b922e7447481e3063a022c81980a713be274c81a8d91121224f45c681f703f60aec3598383003a08dc12d867b0b7615f4105425b8baa29cc1e4848504b50aee0458913068a1c64825425b823245f455f42099b92022c4ef8837000e1014034c1190d6501063ab873b1a721ce422a8dc9173a1c1402088e9024e01a44e989cd12122ea47b781f280d319ec6e4864d173a010447487810f061bbc22a8d9b09ae011c0f989df13ca2634104856d00d2091c359831b03da24f2123c827056249b2104cb9d1b92167c823406780ce06d42cf86c683e7135c33d864d0f021e0c81a857d0b3e091c39e898725ed011e4c589e1206a15f412d40418f021e0c04584d513be135c81a8d9110f228fc39e40098baa06146d48a4101b2011c01981f3074a050c103800921ba37245ce80d90082274c4e68995122a2ea495c895f13f634e40fb81fb22c21acc18d8f1111c2122c04b867b073a16f42be87990415025e3a285d5077229cc04b8098808343746e483d5173a03645248d0b1b3635e435280570c92240c4ac814f12be26444cd899517522ddc47883b901a60104359831b12ea23844198b7d0d06124c294404188aa45847a48d39008203020a7c1f7040234e43a283b9013208e411a83c906ee099c217814f0dad00260c28da9148243746e48b9d11d2078c18e83cf20660d044e981fb132a24f40bd89fb0126122c8b0800911aa2a0c35941f381b2011c01981851b52290486e8dc91dc607cc093864d0cf608246bc914d13a627344ef8461132a034c01987a30eae)))) (q (q (ReplayFast.packedGroup 6 0x82c31481fb1ede0002030c2b90d6621d407a83a900661d5c6e48b9d16b6208c1e284790082030424888b116a602c418a83f0808318a413e831b0dde01840f68913133e0102035d0dd1b922e744748199063a2f6c4e989cd03f624f449180678b7608b201fc0330dde37243c087830eae11545ce881d0ca6135c314803f11d20ae4359831b04fa293c69c8491018201840f686251226277c6068f0b0e7901863fb88df12d2246c4d1804193be3c2c55a8702807f1bbc045899f13be2ad421f88791ee61cf2010c8750bee0c9419f81270dce0ddc52885ee801343740048021000a0f4410383a5048a08f45208dc903ca193420480c90b6a256c2318965139a3044412812d078a0f3c1de88e880730c7484b88850f5223dc93040219482372400481e50c9a43745ce8005074a081c1e88513212e27642da85bd0b76224c0648409028e070c78d82710402080c0de40158b6a10240644009802a002408a8dc90386051c0c28da91482437406c8021007e277c5e5808b0362208467188e902861ddc326803900c100fe06c8da9030a002408a801500421cdc6e481c3028e290486e8b9d202600fc10980c9182e07f42be88330d6623a43c8806b1676274c4ea89cd13b22654484896f135e224c0208143040e1e6444e873d0e1e24fc47a88bf00aa34e4100873f0e220ccc75787f5063e0c84132876505a2121c4e08e8a80ab1cdc5fd404190661e4441b84050e2a1d5c73c90b702c200a201fc1471b52290480981151b92070c0c290dd0baa010447480391676274c4ec8909122a224c01f86770cf61a0c67f80d30e7e34e403686b303b60ed41ac831b011a358c433403f80fa00fa01cc777074a3b8c03340219b92070c0a38a4121ba2e74019873b004227844ef89e712122f2c4498ea91492366c410800f0d4e1c1447f88b906660cec16a832109790086019873b1a7237240a38a4121ba2e740108213182e07f441b88330d6623a42028791000628c400f80290c9a100a014c1a300e6068475e83bd00c605fc02f837b060e0c8c0734021828e29048098033206a1cec39c86ef0e6e37240e190dd0baa01040108b3b13a62654014814300062a4c7b18b7b16f2104c4e5873d0e2223d410181fb050100a686e8a41028e175402088e91a7200a433b867b034601cc1bb83651b4e018c75e8313080a33943f34029a1ba37240a38b3b13b2224c4eb898d13a6265452085d5008223a406985f9202634e40e18c17106e15f401486b3080a23f42e080c103e206fc16a805504060c2c38882950d8d00862ea804111d237245ce83a50e0a008433b867b034601cc1bb825f0c920d94191827100c60c6c75e811d0d65005600481151b92070c0a381851b52290486e8b9d01b2005410980c9007200cc04489df1796022c0d8882119c623a40a187770c9a01860308066811300cc0648213022a051c0c28da9148237244de8bf703fa1e4420281db11d201ac8168b3b1a7206344e9872f06c225bc669406b8eee02441d240398dde00e44f089df13ce26845e5889325da003c15e873d08261e7c79a910a80731bbc81a9013182e15f401080290e1e40b459d834111fa274c4ec820303f60c044d088930af611942638039036e09942dc8655212d005600481151b92070c0c28da91482437400a806b13be0222035cdc91796022c0d888e900d6050a044ca41030a002408a80150baa051c6d490dd1b92036402088e900d60e940a18207205a2cec1ea8d3913b2224c03e86770cf633fc069806d07ee076c1e5407d982e20cc1a386b280d7051c6e48b9d1dc6019c3bb902d1a721d1432c8de90d66086404240678f463b9c3b6808921a60c9a020d0131b922e7418e808b19c210340fe8913126a1604747810b118a023443340159b92070c0a38da921ba03640198015075201041d28143000603fc59d834107aa2dec5bc89d3139a07ec4d08ba9087e015e4928d68808337240e181471b5243745ce804113c2277c4f38909122a2f2c4498ea91492366c67186a70c92193445c83d700e6203c35981db076a358c03e4041828e36a46e49035202601048168b3b068234e44e989d904062684449843f0e0623f418082d51e3e06fc20281db22320302020c1471b5237245ce87830f02008433b867b034601cc1bb825f0c920d94191905b00c6274c4ec8ebd1342224c202811d087e0a3c11540218f021e0c3bb9013206a20e44198029036e1cf43c88629001e07344ec859911262eb2007cea91492366c33a4009801e00240648213030a36a452090dd1b922e7406c80210e2a053c474815b012e050c103804113c2277c4ca890912de2f2c4d581b11d5229246cd83c500ae1a9c31489451172127438880670d660c6c4b483d3066e0d4425484ed1455019e8b084291a720eec39f82770339010606c8dc9148236a40c280090426032486e800f00421c540a788e902b6025c1038143173a20dc2be88330f221e6403389d313aa265448489af00821acc18d8d3f127a1d6c0fa870f0dba01ac2db85b91166256447d877d03f63e4438883331dfa0f7c1f0876506a20b64107404191d21cdc22a834322c2109469c81830e7e016402040679b52061410988330f2203646e48a4101921c540a788e921ba056c04b81430e6e2e742f881831a7e1acc8b080591a721cfc020c30501a500860648213030a) (q (ReplayFast.packedGroup 6 0x2724482892304021e043c1808b11da135c43c862911fe30cc46783031d1901063778dc921ba022c4cf80c925da25b44a58913063a21340048b9d01b20c5c1ae80d3098a0fbc3908791105e20b410c91e70b3200fc3598a5d1ffe248406180c10946183c621804309e900fe18b8383157e27f400e835f08f60fac003c0ef223500066d48001019200fc86e8b9d00121afc6e481430542277c48983a50882081c02086890b6a3d547d2857d0f22000c3cc800711d2019c69c820125720d0471a899107c20c7c190893b1352221a020c00910ea036486e8b9d0d7e37240a182a113be267c48988ed074a11041038455064a010403088e907da152c0338d3904024ae41a08991132e0f145bb89d51a1605a42a487610eca1e6c3cc827725761acc1438d3f0b6e16e403f8e8d0415019e004887521ba036424883170e8a458427380c10ac61acc0298dbb225e0afc2028eed056d018643a90dd1b920c741e79033000e0d044e989cd0cee080449e8fbf1a7217a413186b28083050c01981211ad20b2c069403f800236a43ab80c908aa002486e8dc901b221d402087150f460184344803f000e23a4228910d005634e402780830402034c1a083c500ce1acc03e8651094e0d5440f407d8b6a0a1c18d8dc904020d041f08441173a19d431488ff113e033c03e899111d6241470a8e57066e128402280a514fe030203ec5b50d122ea44b58fa50afa34fc0e385e480cf034c38a8875019210a4068916301823e0c02281ab06c223ac61a402b8f4621d418b874509ce1fb419e8da6800f43746e483cf000e2abc359802b082d00fe3d18875019237245ce877708e611dc69c8201007e23a4773876d058639b417d87a30e2a1d5c39a821904a206ac4754061801243746e480d904f601ac474808b079e244c030834103ee080469c874522c205c404c40618f4637243bb84730ede34e413b89c9005624144918c328083002443a8757019243746e480d900661bbc030806711d201ac34485b50082194440f892b13a6151c8f940418192036400490dd0eae21d4019806100ce23a403585b51b9211043778455173a010469c8201195e0a1c1a0899107c22ea45c5896b11c21a1c7aa8f6d087e099421284c7215d010606480d9001243743ab88750066018403388e900d61a246e48441173a124418b80890182369c0ab81d107d2010424183830d6501ae192831080cf372422086ef173a0c7404583cf2066267c4ef834113a62734976843f03f6265449e8923055e1c2c2db85b901a6129c3be88f711364982030c0330dde1d5c0648455001243746e480d90eee1e0c3c080610d1216d4033806b011234e4100807d12b625a41c9827112ca1acc1e2855f0c5d01f669c8201019216d43448dc9173a0c6c18f83210d6610a4048807d04ca1a1c1f08b5b13a627344848fc112760a7c649409190ea443418a83e70801022606485b50dde002418b8b5d01a633bc09487910d6610a41f1406b819216d43448dc90f021e0c3bb80330dde1d5c22a8b9d0c92207432984d70d0e23940358d390402293c359807d04ca33143fb407d9a7200cc43a80c9173a1214263806d01a6020c7b080d11322220c060406d90ea182c7df85b1004646e42238a1303a225540268289236501ae1d480c90b6a1a243778b9d049e12445ae80c101a6010454484c519de0b840f48c9480cf16d434486ef21ba37245ce88e900d60c7451986531b9a1e7443c40619b921e043c186ef00121afc86e80d9064a0c44474831d0116267c4ef92ed087e019c69c8201139200ac5ed8905106e018447085d70e41019e6e490dd01b20024192831111d2022c4cf89df087e1bbc976894b0f021e0c3bb86bf062e2d7406983ef098a1e4439091e70b3201843848bda80c3372486e88e9079e0c745ce82dd1ae60574482892311c242240d385b70b72079c20f820a800336a400080d921ba2e7400486bf1b92050c15088ed074a1104103845510ea006c221803900c223a40338d39009e080495c80d30682265c1e283e113aa004468580c10ca20fe2033c0d90012110c03088e90d6e00e486e8b9d0d7e372415089df122611042fb84910062458406080d30d660c6c71d8f110842019c1f080ab1e35019e3a28957042226b424a406181b200242fb90dd1b920f3c8198341139a080405781311a7100e643a80d90bee0c9419f83e505ea1264215401ba1ba2e7435f8dc902860a844ef899f0bee00cc6438d6909763582000cda90002036400485f721ba21d4010803911d212dc0308443035a1e8c00d4061807223a46e4844100660ae437786b3063609f4030881f212e274c4e685bd0b76265448a89a117521c347888ab50891018647487571b922e7432486510ca6018402080c080731d5c6e48b9d079e00e41a08033040206b469c406190ea0434458912f08f100e6377831d01160f3c819899f13be0d044e989cd156a10fc10181fb132a24f449180391fae019a000c0d9001217dc86e8dc9173a1ddc43a80210002110c0d687a31a7200fc474801b9dce006c01a8451167e0b0c099910d08ea1b9a01fc20101162f6c01588ed13be194c41b883517be135c3478e2f0e79000606c80091b9200843c087830eee1d5c86e8b9d00661bbc01f806b05721acc18d827d00c2274c4e68909122a268449e8ba9156a16f42dd8f110e06) (ReplayFast.packedGroup 6 0x213400490dd01b2007406486890b6a00e4474806d0d6633bc069860b0ea2113201cc0c90b6a1a240018143074a00cc37790dd173a0c7401c8a8d078e19244b285cc803b36a4011800302860e9401986ef00020084426800921ba37245ce80d90bee01a4474849101820224359831b003a19248868669054a02fc06980c5135a274c1d18bef0ec2209429183e10c5223cc16c8b6708460f62062c9091aee084205fc3170b622d743a8826f252e101435b8b670d3e0864235826c803b036400485f718721adc00480d90bee124403f804921ba0224359831b062e050c6e480af167e02d4376801d017e4a5c0298567023e044205fc0d9225e11c42b38331023e0f0a05ac5af071d00762fb8491015e2cfc37683f307fe0eec18b83c508e200740fb8d1712bd02be61c86e70dc607440e585af09ee44bc4c74089816a10a412384d9023101fe24885f7062e138c3a892c105ce2cfc35b82f1077603c41e1406d86361bbc71a90b5078e237c10181fb084602844d783a280d3036400485f70dde43746e4808b079e267c4ef8069096601042508649190627ea034cdc921ba022c4cf8c870976283c10c89df12260c742ea86ef00122e74069839b097e0164359841b00fe35b446481950d1e0eca02cc0d90bee0c5c31c8383009217b400e8b3f0d3e10c474184c10429010696085b109c61d4433b8b3f0546232417b8068804700cc3778da9000200846e4884d08aa002486e80d9008234e402c80c90b6a0194474806d0d6610a404480230fb60242044cdc90dde34e406485b500ca23a435f808301a20132036c6ef149e206c143404d8192034c26285b50d1208043778dc9173a03040228cef1106325414c80c70f3a26444a4831f1ede07fc63d81488047182c2d880232372111c7df81d1009a0e1c2c88da713de01b2032c31d17ae272202cc84d0bee016447484b701ea02c417281cb0d4610b404886e680b317dc69c80330dde372418e83cf06ce26fc3598777174a255417282c5016101060198da900020084426800901b20c5c02080c90d1201640448da70cd207441f4835d09060e0c09486b280b3008406485b50d121d5c377800921ba37245ce80d911d20c7404583cf151a238449e899f12ca26444e68905124e4bb45c6820303f60164324910d104a18bc31687890f0204d409c88a1091e2d741d88629174205d406940599b924374474808b12da0324010800901b20d747fc80d28083000418b884d001203642fb8041096e016435b83e312aa1f4c048873280b301dc3d382c28083036400480010722034c18b80331b52008442690dd1b922e7447483cf00821acc03f80c1021a0e5c6f98a6500b20384236887b00c901fe0458913209608a4377899f15460c74785828b0e7a16ec25188e11cca24146bb84d680b323a46e490dd0116244c3598a5d01860f3c06c8009072217dc18b803303a604341cb88b114ca0494070869f1b4e0192020cdc921ba022c4cf80d9001217dc18b80330dde18e421b8383174a12ec4aa87210432007423381f70a0e266a010c84d001243746e48b9d01b20c9401083a50286081c01780c9008201f469c804f04024ae406980831322266c5a3896b11e2243c5c688e907da0164359831b050e0cdc2db85b9014a01fc06080cd02aa03ea03fc60f03a6043409182610ba5016619283ed08520f7402c80c1008a094c10c83611f060f0c1bd929b08d216bc2ae83f280fb002401780c901b20c9486e83170e8a458420786b300ce23a41f6854b160e158c3f680530b520afc35b8eed09ed019e18d8745062e3724045841b12260d2c1a68b590432030c06080990c1e04346f982c722850106004802f019200840a183a501b20c9442690dd1b9200cc00180411a720804657899113362e2c5bb890f0242321c67d8bef171a034c25d86b304ee23a40118fbf09f212c489792ba808300840018033001200bc064814301b20c9442690dd173a00e447484910182001c359831b019a01042db804301a604844b889a710621a4448d8920808700bc06c832500463efc5ae848903a20d5c25880630d6e4a5a020c0330192081c1d280091cca393c250848901a5001e06c8491064a0fb418b802f08520e0c23d804106a6001c00e404187da08dc11984f708d2064405f4039862e00cc0648143001243746e480d90116244c4cf8121141e034c10c860b088e1d4417380c1007e49dc359402f81b200e405e402181b20024192884d21ba3724010806b088a0324474808b11da25b402080330f4609ec0698043005e34e410089c91216265c3868e151ec21fc437a84a100c2183c08688b10ba60d6c05c84f71b4e09d2030c0d3019203040228a0b1fda094c12a80c705a6082a017c7a31b92437404589130012036418b874522c2139c01786b324ee0182021c27b0f4611146e4877708e61dbc3b68d3904ee39b44e48905124630cc844841b025a1acc1bb835b084d01066e490dd11d2022c4cf896d079e0c74064884d001203643778043137e34e418b835d0082034c3c484c507de1c844168219007e1acc7ff8061818237cc0798a6480871bbc6e490dd11d2022c4cf80c925da23b418e8455173a1ddc3c080411a7208044e48f95121624144cb892311c2292c2db85b9008601844a087cb0952087464040619b92437447483cf10fa1cf409781a68087))) (q (ReplayFast.packedGroup 6 0x9606480d900122e746e490dd028e070c00688e9006200742da8689068600cc377824f00ca0092030c8e91b523724324910d104606a43c4829113a627343c8879d0f3e1dc449e8ba91276147c1908887106d009612780c901b200245ce8dc921ba051c0e1800d11d200c400e85b50d120d0c01986ef00d20304012805701a6131446d8cef192a2a2448b8060804b2cec55789d3080a26540f880250e15015e2d8801d0eee015c03a843d0dfa07c42e984ad09620df47e4814b0145015e3a885b10eee45143c1824f12aa13dc02b876d02ae163426b86e511fe1a340d78ded05a901a606c8009173a372486e8147038600344748031003a00cc377804b01a6019c3bb8da7167611040ab821113a5019e06c8067087a037c0e4916d0342069401a87cf0dc9019e4aa84c909ee1db402b8c650bf5015e228838a809716c43a8804b02e60bb451b8cf2809b004406480d900122e746e490dd1b5200040a381c302d600344748031003a16d434480330dde1afc0228d39040240b47c2878100ba192402b860f0c16013202ec82304e2274c4e6831f064224247e0893b053e0cea02bc00102d643746e4814701b200245ce8da90386003447480330dde004401880451a7240b43bb801d0d7e015c02685b11f7e3acc376816d033e203c4aa839e80af036400e8057016201744aa819680af16c47df86ed039225541c387eb00ee16340768086808b032400e85b51b521a241a1803302d637240e1814721ba093c02b804500cb183c3058c150182034c48b84c519de2a2464a80618f3e0bba02bc649221a06a43c490f0808b093c064801d0b6a1a241a180331b92070c0a390dd008a030402b80d3098a236c6778917151232540d982e305dd015e2d887511f7e3acc376816d02ee067c1de8955080a1f943bb8aae808b011402e84c900ad017621e80df039245b437381a50341015e4aa84f70b521bb437181cf0b1a2872022c5b10a023efc2c88172803b0c9400e4031806637240e1814700121afc86e8b9d074a050c00180ff08820d041508b7b01f207ec49a899f13be0e8402b401d87da01cc22282ce802300cc5ce8dc921ba36a40008147038605ac00688e9001203642fb8011174a007469c902d0eee0e944aa82fc803b2e746e4800d11d2007401986bf0612030401083a50286000c2208341054205f45bd80f903f6277c29282e8804317dc5d2895509922cfc90684f70bda162c5c1401d8bee0c9419f82f5111a099c21d9000802305ac0a38da91b922e7435981db051e0c6c13e808507fa05941598269044e024c48a820318ce030c00885bb110a1d2448083011e3e24d45e5882116b61e0431440118bee10aa006c31d0116103449a89df106e3c7c41a8269076e24dc16b820104060032000cda900121afc86e80d908aa00044268021003a004406485b5006223a403086b300ca34e40278083008a074c0868067225e017418a827308fe198c35b854b0b520b0c3f687771b4e081c038404581a6080418d80c90b6a1a245ce80c1008a033466f80c70212041c0828423113e057a033d10d03a60434897806304fe467c5024065863623a42da8dc908e600ac2488143040e03040b78e3511be20bc211820303f626bc3b180a10a4a2df2030cda900022134010801d006223a400880c90b6a1a2400490dd1b92036420584291a72013c10080d300b6030402280610f462d3c0328a31052e171c03380691b4e1e1c3b4929b028a0504087849e80d308041f1803505f60ef412a83c51d6e23b2033c77710320f8c3b682fb0a3e09544bf862c80c3034c10080c91b920e940a18207257238d44c8899b063e25ac47880d700c101963d18451221a01946d3878703a24a6c37386ed028216a41c3406588520f8c01a929b077a11d4154405b8852074c086838503ad00c600880c90b6a1a2400490dd1b922e7406c808b122600c4359927714ba030406180cf021a004c69c804f00ca020c0f5889f04fe19443298063054a18a2009cdc921ba022c48992770182002406c801300cd00c66e490dd011625b4476800901b2102c69c804f04020194041820702b21bd437980610c1e074c0868e9b070a02e412589f51b4e018c89e84f68023002486e8dc901b217dc221803111d21adc01c8d39009e0804069805b0d660c6c03483a50286081c95c899b121e0ccc1e280110182045c022847b05f60e02034c5f708861adc25b80911dce2cfc057405b8d6e2e942a584f7061e3a1c12182f909ba140c14980e88073036422186b70bee45842488039015e17bc8868ea71d7900e63a28317167e02d402d403181b2002422185f70baa43746e48b9d063a022c1e788ed1226008c69c804f04022724069890b120a265c491895f1ec2050c01886b3083629748258d45075a025410d821f026e1f2c42388bd11f603541418045054e0952018cba5157e109c27b84dd1c660c3c1b0823f01d1008e6e490dd0116244c06c80090bee1d148b080310d66297482580c3043217bc04c8b3f15c631544d9401d9b5200040108455001243746e480d90066008c1d281430006007469c8201257226444cd8ba917162ddc4b5890f141e321c67d919907462fbc5c6821909761acc13b88e90072032434485b5107602042124039885217dc2f68b3f0d9a0fd41dd401d9b52008c0018143074a00cc37780010042) (q (ReplayFast.packedGroup 6 0x248c72e857b038a053450780a701360ce410192608057008c2fc85ed05620f22012c3631c0632c42c88025219a0dfa012ce03196216441e4802502f2075469c402581c606147a4803b11d1008e26784d3157e046200ac9550a7228741f48008802703ac1bf401181d60972006c5b102a500262148f490419000686e8dc9001200040028207074a00340a3801100f623a40458913002634e40ee822e802701ec474814703de1acc0c38d2c8023372400681c3000200141d28207028643741e8800910c207945ce80d90066004469c80130e6e1ce406985b10c1627cc4c286e30dd62d9432482a506261fb4623879109ee01940e480c080270004004801300f623a2009cdc9001a070c0a38001000a0e9410390dd07a2079400480d90116244c00986b318e6101c0618bbf019205bc2da80c108c639941cc860f139a128405285d30c922092009cdc921ba022c4cf8001001221840028207074a00cc0088d39001a070c0a3814307a2079406c801301a60e6c28c80c90b6a13142318e6507321fdc71a8ba1139a130c2518929040607ec1268456802700141d2886103ca37243a885b10c1634941c4898501921b8c2da864908c62734412400d80020024006813d0065003622a8001000a0e94103814321ba0f44004886103ca20ac5ce8dc90d7e03640088d3901ca0e5400680d30d66215c39c89e913d6004c47484910ea6030406480cd0b6a0812009c3cf0116244c4cf839b242a1c0c20c8a870696089c4424011800a0f440f28dc9040226fc39d8e35079e16d44748753019100360008005074a050c004886103ca43745ce8dc90d7e039418b80d30e720f54150896d133e0e6c1ca86b3242a00344e98b5b1042207c81983c50ca223a46f986290ea60304381868b01910036000800521ba081c1e881e5002a24f2000c0011b52002486e80d900220034426801302d5003600880010e6e36a400490dd1b922e7406c8023028e070c00688e90062009401580c91a72080439f80d30c16046c3448039074a081c59d89d3139a26544848ba912761c446498723065100e62d8860b0f721e8c6f490b708a20eac1208c3f221a369c05985d1007900c65ce8dc91b52051c35981db0636013415983a5040e24f459d8973155e2f2c2ec80c90bee202a015cb9d1b924374011814703860034474800901b219640128031074a032459d8689139a2ea4419879100a9008e00490dd01b221d4009c04122c21acc18d801311d200ac2488039040e01f406081d90191004e8b086b3001221d400980230191010643a8d39009e1cfc069401180021cdc6d4800921ba37245ce80d900661bbc39c873b01a634e4008884d02d6138c5ae84530f221ddc06080410d660c6c02b88e9096a050c02187c300ba192488682a500ca0f8403480c90d1216d40b7893d084610844bd89570c5901a68869297174e1ada032c825066a274c4ea80a7015624244d78333011e2df202ec3170b62182c03f86e305ce0e1a02bd0dd06362d743bb84e30f22372404583cf0836244c4ef883b16b219dc0648fbf017a0e44324862b028501060048b5d0eee138c3c883170dde43746e480d9070600d41f588e912aa0c7404583cf0286277c0208649064a0a6c3158c9c8083372486e80d9001200d4474808b13be138c1c1831707d625540a1860b00820b9c010cec9007d004601980011b5243746e48b9d00221acc18d8021028e076c04282690e321c1441a8c1f167500866e490dd1b52000401980110d660aec474831b0012036439c80d30e7634e43778b9d10ea138c5ae87910042050c021836913be20cc7b18677080a4a5c5b2402196ba1ddc6e4806b07220d7432480dc8023002406c800100661ce4069860b0e7634e439b8da921ba372400888e9006a051c0e18021074a050c00180f916762dec4e989cd13b226544848ba9112612041db88331ec615e4050831f074d00866e481c3028e43746d48d390c16004447480330dde2e74010801d019216d434480610096030402b8b3b155e274c2098415121225bc7559117069100d6305844c802316c46e48b9d01160f3c4ef800d028e21d42718b5d07061e4441988350cee101414d86e2800300040b58dc90386051c6d480090d7e43745ce80110e2a00d435981db051e0c6c04283fd056634e41348995122a1d140fd808d009a0e940a182070e160a8445389350916088a026cb9d1b9203f4042403580221c545ce8dc921ba36a40008147038605ac00688e90012036401280c9009a34e4100902d0eee0e943bc87a3003a1db42288035075639b4632910d01a61cd410c805d0ba6183c0d580c111d6339a02ec0a50342324c20281b8809b03640048001173a372486e8da9028e070c0b5800d11d2004401280c90d7e19641d28143040e2cec1a082a113a627544e681fb126a277c48489af12760edc21a80c1222e00c434485b51eaa3e942be8799061a07e2018c25701b100962fb844300de2e9408e841109ee3ef40a840118002051c6d490dd1b922e7401986ef0022032401286b303b60c6c0b282b30b6e24544d092ed124100966d4800102d62e746e490dd028e070c00680310022032401986ef11d2002406c801d0d1216d40268061004a34e4100902d04423e143c0805d0ca6135c343868d116e27844f38909134224f44498c9325da0c8405682c10e79) (ReplayFast.packedGroup 6 0x176200c000800b00061c540028dc921ba051c0e0817906e61e443d187ab0a9634e40c680c1074a36a44be843d217623a2002c00500060004005840b1a72001c1df90dc800f00040058003000a102c43a836303a603644fa804f0c1e0434041812b049602e42a584f700c616a418a8e970dda21ec50b400580061c54000800b000a37240a381c3047a070486e837106e61e8c3d5854b1a72063406083a51b5225f4569840504262aba002c0010016000c7708da9030a0004001800b22c234e486e8375018229046e4871506860d8c06c88c50402053c4748f49055a44ac8a080c90f5a0904955815b09b6025c39581430e6e257c598805080070004005800303ca001486e8017000e21840048dc9006605e40a381c3173a0f440a183a511d234e41b986f7011603044cf801917ba034c06484c50b6a1d7449e88df1322273449389ad16762094126845b0ca606540cd811307b61d7c25184968013001c0018001072a002a003c00321ba00140f280010016036468c80071b9205e40a3823d004e0f4469c837313a6030403c80c90b6a24f2003c0010016000c4318363013d000e00790dd0002000c0608373028e21d41ba8d39001203240198da91b92002c377800d01a61ce4008814302420b344cf8007011623a2008c00106c621d4005831707d6032486e8dc912aa004404588e90852004c3c383e28023131439c80d910ea0004005896d133e3fe45ff83250432111401f400d81b2437400080c106e6051c43a83751a720c5c0648b9d1b92002c1b184b509c62d743058751006a050c474831d079e00341738649064a0a6c2da8689080a2042006c00106c621d4005831707d60082001d0dd0002000c0bc8d3902d6002406480331b522e746e4800f0d7e002c06c800d01a61ce4008814302420a844cf40118066002406480010016003c86e800302f234e406c800d01a6131439c86ef0c1e37240e1814702d636a41a1801111d2011400e85b50d12018446d80670eee2dc40c08aaf13a6267c20984151d5607145ff40118dde183c206831d0116085c6e6899f0cee1a4c3488325097215ec632830703be11ba001c00f03a6004443a8009019236a486e8dc90002002c1b180d90c1e016c474808b133e277c00180d3010602c4090824b02560b9405c8da6800721d405492c7002a101433b800310750036307800d0ea20bb4334804a802b21d414e401388521b4a008c875062e00040058a6508fa074c55f85a901b2183c14686ed10f6479a007c009030a36a452080c90426004c06090dd00020dcc0a383751a7200cc5ce8dc90016036437780110e7213141d7836d11b61e7c00a8bcb0116003c474873d09a206d451c401592da267c4ef85e317fe20dc0618219080a3e3a008c6ef06e6051c5ce8dc9002a23a40088143074a48144ef8bcb07820cac0d840158dde0c7404583cf130626244ef8837181a21f4179894113a615344ca8909127a16e43e581fb0e220ce405584d6802703dc0048213019229040198da921ba2e746e481850002002c06c86ef0026034c39c84c507ee0ebc01b836d0f221e7c00a801b02f2051c0e18d39071a085c04e88e9003e008c4f089df132a24244b789a117960ad46308bff0d4e18a43fa85b9119e078445c8a748047000400588371cf21014014401b898a29046d48dc9030a0004005834308aa0de41278b8711d2134451c81890365005648e891f0e06003c4e989cd12de2ea40c985e28027036410980c9148236a486e8b9d1b920614000800b09d218440098179028e070c69c8279016e085c4748015028648b49024015802a277c5e58ce30c92193402f40158dde00040059013107220dc6068e790e7a1c3c20284590052003c32685b513a627344eb893d12762634132862d0d8e1484185401389d21bbc06c8a411b5243745ce8dc9030a000400580db1a722e1c39d88e900220e940a18181175d004622a86ef06861344081864d0b6a08c43c08783139a366c0078823008e0cac49e40098002002c00490dd1b52096486e800106c6002c22f80c106ea34e443a80331b920364044801311d2034c0458739133e00440a18c87141e12ec10c805880230044000800b06c6117c86e80c106ea34e406c801301a600cc39c86ef1b920224474808b133e2a8c1e7831d005e21d418b83eb173a255421b84bb174230045ff882f0432119c4c8892311c2069c61981e70f510046019800100160d8c22f90dd01820dd469c80d90026034c39c8dc9003600041b1800b08be036404488e90116267c00980490021004e2fb85b107222d74011845d099a159c1648052802321d418b83eb12aa10dc25d900117fe0864233826b132e00b44ea87710eee40ca004ca41006636a486e8dc9030a0004005836301b21bbc01280c106ea0dcc69c8147001219ec015801301a61ce401b83f70062091c895801102ce00540a140318cf6372432680c121ba2e7447481991bf60c741e788f913a6107420f81bb02022424381862904060ce2009c751004617e41518b8f0bda169c009402b823208242254009a1ba00040608373028e0dd469c8a41173a37242ea800b068600ac069803111d210a4123800902320c641b7912f06d6099a018c6ef0e7200dc18e808b079e267c4ef843f1b221cf435a88f5001e274c4e68909127a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457641 : (runProg 6 (evenMask 217) (s2457641,get4 s2457641 0) p2457641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h44 h50 h58 h59 h60 h61 h120 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457641 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u50 Z860 50),(R Z3918 u42 42),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1532,Z2255⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3321,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z4049,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1638,Z2389⟩,⟨⟨Z539,Z3547,Z539,Z539⟩,⟨(R Z1186 u56 56),Z4131,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1833,(R u50 Z2545 50)⟩,⟨⟨Z682,Z3746,Z682,Z682⟩,Z1405,(R u7 Z1978 7),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3180 u58 58) u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,(R Z3957 u42 42),Z905,Z905⟩,Z1552,Z2274⟩,⟨⟨(R u65 Z405 65),Z3376,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z4068,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1693,Z2414⟩,⟨⟨Z574,Z3585,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4161,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1857,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1423,(R Z2035 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,(R Z3994 u42 42),Z939,Z939⟩,Z1575,(R Z2324 u105 105)⟩,⟨⟨Z473,Z3427,Z473,Z473⟩,⟨(R u70 Z1095 70),Z4089,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1751,Z2439⟩,⟨⟨Z609,Z3633,Z609,Z609⟩,(R Z1316 u89 89),(R Z1901 u69 69),(R u120 Z2678 120)⟩,⟨⟨Z760,Z3840,Z760,Z760⟩,(R (R Z1479 u89 89) u125 125),Z2154,Z2850⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3298 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4027,Z986,Z986⟩,Z1610,Z2360⟩,⟨⟨Z507,Z3481,Z507,Z507⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1794,Z2479⟩,⟨⟨(R u6 Z647 6),Z3696,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1946 70),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3883,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,(R (R Z2194 u44 44) u59 59),(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 Z3090 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,(R Z3933 u60 60),Z873,Z873⟩,Z1536,Z2259⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3328,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z4054,Z1032,Z1032⟩,(R u1 Z1647 1),Z2394⟩,⟨⟨(R Z553 u44 44),Z3566,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u120 Z1193 120),Z4139,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1839,(R u50 Z2560 50)⟩,⟨⟨(R u7 Z694 7),Z3759,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,(R u71 Z1994 71),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3208 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3967,Z916,Z916⟩,Z1561,Z2283⟩,⟨⟨Z427,Z3384,Z427,Z427⟩,⟨(R u6 Z1063 6),(R Z4074 u60 60),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1715 u42 42),Z2419⟩,⟨⟨Z578,Z3596,Z578,Z578⟩,Z1269,(R Z1874 u5 5),Z2639⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R u120 Z2045 120),(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z164,(R Z3262 u123 123),Z164,Z164⟩,⟨Z948,(R Z4009 u60 60),Z948,Z948⟩,Z1581,Z2329⟩,⟨⟨Z480,Z3439,Z480,Z480⟩,⟨(R u70 Z1102 70),Z4093,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,(R Z2460 u44 44)⟩,⟨⟨Z616,Z3652,Z616,Z616⟩,Z1330,(R u6 Z1914 6),Z2682⟩,⟨⟨Z772,Z3866,Z772,Z772⟩,Z1485,(R u122 Z2159 122),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u120 Z3304 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z994,Z4032,Z994,Z994⟩,Z1618,Z2368⟩,⟨⟨Z516,Z3505,Z516,Z516⟩,⟨(R u71 Z1144 71),(R Z4115 u42 42),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,Z2485⟩,⟨⟨(R u6 Z653 6),Z3706,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,(R u70 Z1951 70),Z2736⟩,⟨⟨(R u1 Z806 1),Z3887,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,Z2205,(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3094 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z894 u114 114),Z3938,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1541,Z2264⟩,⟨⟨(R u1 Z376 1),Z3337,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,(R Z4060 u60 60),Z1039,Z1039⟩,(R u1 Z1655 1),Z2399⟩,⟨⟨Z558,Z3572,Z558,Z558⟩,⟨Z1200,Z4145,Z1200,Z1200⟩,Z1844,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u7 Z701 7),Z3775,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,(R u71 Z2002 71),Z2806⟩⟩,⟨⟨⟨Z88,Z3221,Z88,Z88⟩,⟨Z925,(R Z3974 u60 60),Z925,Z925⟩,Z1565,(R Z2300 u61 61)⟩,⟨⟨Z450,Z3390,Z450,Z450⟩,⟨(R u6 Z1071 6),Z4078,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,Z2424⟩,⟨⟨Z584,Z3613,Z584,Z584⟩,Z1280,Z1883,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z743,Z3820,Z743,Z743⟩,(R Z1453 u61 61),(R u120 Z2054 120),(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z190,Z3268,Z190,Z190⟩,⟨Z973,Z4016,Z973,Z973⟩,Z1585,Z2337⟩,⟨⟨Z493,Z3446,Z493,Z493⟩,⟨(R u7 Z1113 7),(R Z4099 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1775,Z2466⟩,⟨⟨Z625,Z3661,Z625,Z625⟩,(R Z1347 u59 59),(R u6 Z1924 6),(R u120 Z2692 120)⟩,⟨⟨Z781,Z3875,Z781,Z781⟩,Z1490,(R u122 Z2163 122),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u120 Z3308 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z4038,Z1001,Z1001⟩,Z1625,Z2379⟩,⟨⟨Z524,Z3515,Z524,Z524⟩,⟨(R u71 Z1152 71),(R Z4121 u42 42),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1820 u44 44),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u70 Z667 70),Z3721,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1386,(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3901,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R (R Z2220 u105 105) u123 123),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3950,Z898,Z898⟩,Z1546,Z2269⟩,⟨⟨(R u1 Z385 1),Z3353,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z4064,Z1048,Z1048⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨Z564,Z3578,Z564,Z564⟩,⟨Z1210,Z4156,Z1210,Z1210⟩,Z1849,Z2601⟩,⟨⟨(R u71 Z714 71),Z3782,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,Z2011,Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3236 u59 59),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3984,Z931,Z931⟩,Z1570,Z2306⟩,⟨⟨Z460,Z3417,Z460,Z460⟩,⟨(R u70 Z1086 70),Z4084,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1745 u114 114),Z2432⟩,⟨⟨Z599,Z3619,Z599,Z599⟩,(R Z1294 u58 58),Z1890,(R u50 Z2650 50)⟩,⟨⟨Z751,Z3833,Z751,Z751⟩,Z1468,(R u57 Z2080 57),Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z3292 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z4020,Z979,Z979⟩,Z1593,(R Z2351 u42 42)⟩,⟨⟨Z501,Z3470,Z501,Z501⟩,⟨(R u7 Z1122 7),Z4103,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1783,Z2471⟩,⟨⟨(R u6 Z635 6),Z3670,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1938 70),Z2706⟩,⟨⟨Z789,Z3879,Z789,Z789⟩,Z1494,Z2183,(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3317,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1013,(R Z4045 u60 60),Z1013,Z1013⟩,Z1634,Z2383⟩,⟨⟨Z528,Z3522,Z528,Z528⟩,⟨Z1158,Z4126,Z1158,Z1158⟩,(R Z1824 u44 44),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z674 70),Z3735,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1400 u60 60),(R u7 Z1973 7),(R u50 Z2758 50)⟩,⟨⟨Z847,Z3912,Z847,Z847⟩,Z1522,Z2251,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u122 (R u121 Z2982 121) 122),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u50 Z863 50),Z3924,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1533,Z2256⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z4050,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1639,Z2390⟩,⟨⟨(R Z550 u44 44),Z3550,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1187 u56 56),Z4132,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1836,(R u50 Z2548 50)⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,Z1406,(R u71 Z1988 71),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3181 u58 58) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,(R Z3958 u42 42),Z907,Z907⟩,Z1553,Z2276⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3378,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1056 u69 69),Z4069,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u50 Z1696 50),Z2415⟩,⟨⟨Z575,Z3589,Z575,Z575⟩,⟨(R u57 Z1229 57),(R Z4165 u60 60),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1424,Z2038,(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z141,(R (R Z3259 u123 123) u125 125),Z141,Z141⟩,⟨Z942,Z3995,Z942,Z942⟩,Z1576,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z474,Z3433,Z474,Z474⟩,⟨(R u70 Z1097 70),Z4090,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1752,(R Z2456 u44 44)⟩,⟨⟨Z610,Z3635,Z610,Z610⟩,Z1322,Z1905,(R u120 Z2679 120)⟩,⟨⟨Z761,Z3841,Z761,Z761⟩,(R (R Z1480 u89 89) u125 125),(R u122 Z2155 122),Z2858⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z3299 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z987,(R Z4029 u60 60),Z987,Z987⟩,Z1612,Z2361⟩,⟨⟨Z510,Z3491,Z510,Z510⟩,⟨(R u7 Z1130 7),Z4112,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1795,Z2482⟩,⟨⟨(R u6 Z648 6),Z3697,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R u70 Z1947 70),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3884,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1505,(R (R Z2195 u44 44) u59 59),(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3091 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,(R Z3934 u60 60),Z876,Z876⟩,Z1537,Z2260⟩,⟨⟨Z368,Z3331,Z368,Z368⟩,⟨Z1034,Z4055,Z1034,Z1034⟩,(R u1 Z1649 1),Z2395⟩,⟨⟨Z554,Z3568,Z554,Z554⟩,⟨Z1194,Z4141,Z1194,Z1194⟩,Z1841,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3760,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1410,(R u71 Z1997 71),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3211,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3968,Z919,Z919⟩,Z1562,Z2287⟩,⟨⟨Z433,Z3385,Z433,Z433⟩,⟨(R u6 Z1065 6),Z4075,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2420⟩,⟨⟨Z579,Z3598,Z579,Z579⟩,Z1270,(R Z1875 u5 5),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1439,Z2048,(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z187,(R (R Z3263 u123 123) u125 125),Z187,Z187⟩,⟨Z949,(R Z4010 u60 60),Z949,Z949⟩,Z1582,Z2331⟩,⟨⟨Z481,Z3441,Z481,Z481⟩,⟨(R u70 Z1103 70),Z4094,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1768,(R Z2461 u44 44)⟩,⟨⟨Z618,Z3653,Z618,Z618⟩,(R Z1344 u59 59),(R u6 Z1915 6),Z2683⟩,⟨⟨Z775,Z3868,Z775,Z775⟩,Z1486,(R u122 Z2160 122),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z3305 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z4033,Z998,Z998⟩,Z1619,Z2369⟩,⟨⟨Z519,Z3508,Z519,Z519⟩,⟨(R u71 Z1146 71),(R Z4117 u42 42),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,Z2486⟩,⟨⟨Z656,Z3716,Z656,Z656⟩,Z1380,Z1952,Z2742⟩,⟨⟨(R u1 Z811 1),Z3889,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,Z2214,(R u120 Z2909 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3097,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z895 u114 114),Z3941,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1543,Z2266⟩,⟨⟨(R u1 Z377 1),Z3339,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z4061,Z1041,Z1041⟩,(R u1 Z1658 1),Z2401⟩,⟨⟨Z559,Z3574,Z559,Z559⟩,⟨(R u120 Z1202 120),Z4146,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1846,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3776,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R u71 Z2003 71),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3232 u59 59) u61 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3975,Z926,Z926⟩,Z1566,(R Z2301 u61 61)⟩,⟨⟨Z451,Z3412,Z451,Z451⟩,⟨(R u6 Z1073 6),(R Z4079 u42 42),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1742 u114 114),Z2425⟩,⟨⟨Z587,Z3614,Z587,Z587⟩,(R Z1291 u58 58),Z1884,(R Z2645 u123 123)⟩,⟨⟨Z745,Z3823,Z745,Z745⟩,Z1456,Z2059,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3274,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z975,Z4017,Z975,Z975⟩,Z1586,Z2339⟩,⟨⟨Z495,Z3456,Z495,Z495⟩,⟨(R u7 Z1116 7),Z4100,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1777,Z2467⟩,⟨⟨(R Z627 u69 69),Z3663,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1348 u59 59),(R u6 Z1925 6),Z2693⟩,⟨⟨Z784,Z3876,Z784,Z784⟩,Z1491,(R Z2165 u105 105),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3309,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4040,Z1002,Z1002⟩,Z1626,Z2380⟩,⟨⟨Z525,Z3517,Z525,Z525⟩,⟨(R u71 Z1153 71),(R Z4122 u42 42),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1821 u44 44),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u70 Z668 70),Z3722,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1387,(R u7 Z1967 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3906,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,(R Z2221 u123 123),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3173,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3952,Z900,Z900⟩,Z1547,Z2270⟩,⟨⟨(R u1 Z386 1),Z3372,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4065,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2411⟩,⟨⟨Z567,Z3579,Z567,Z567⟩,⟨(R u57 Z1220 57),Z4157,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1850,Z2607⟩,⟨⟨(R u71 Z717 71),Z3783,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,Z2016,Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3986,Z933,Z933⟩,Z1571,Z2311⟩,⟨⟨Z463,Z3422,Z463,Z463⟩,⟨(R u70 Z1089 70),Z4085,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2433⟩,⟨⟨(R Z601 u5 5),Z3620,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),Z1892,(R u50 Z2651 50)⟩,⟨⟨Z752,Z3835,Z752,Z752⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2081 57),Z2846⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z3295 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,(R Z4021 u42 42),Z981,Z981⟩,Z1594,Z2356⟩,⟨⟨Z503,Z3472,Z503,Z503⟩,⟨(R u7 Z1124 7),Z4107,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,Z2474⟩,⟨⟨(R u6 Z638 6),Z3677,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1940 70),Z2712⟩,⟨⟨Z790,Z3880,Z790,Z790⟩,Z1496,Z2185,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3318,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1017,Z4046,Z1017,Z1017⟩,Z1635,Z2385⟩,⟨⟨Z529,Z3524,Z529,Z529⟩,⟨Z1163,Z4127,Z1163,Z1163⟩,Z1828,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3737,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1402,(R u7 Z1974 7),(R u50 Z2760 50)⟩,⟨⟨(R u50 Z854 50),Z3914,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1523,Z2252,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R Z2998 u114 114) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3928,Z866,Z866⟩,Z1534,Z2257⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3325,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1028 u5 5),(R Z4052 u42 42),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1640,Z2392⟩,⟨⟨(R Z551 u44 44),Z3563,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1190,(R Z4137 u60 60),Z1190,Z1190⟩,Z1837,(R u50 Z2554 50)⟩,⟨⟨(R u7 Z688 7),Z3757,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1407,(R u71 Z1991 71),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z909,Z3961,Z909,Z909⟩,Z1555,Z2277⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨Z1057,Z4071,Z1057,Z1057⟩,(R u50 Z1699 50),Z2416⟩,⟨⟨Z576,Z3591,Z576,Z576⟩,⟨(R u57 Z1234 57),(R Z4166 u60 60),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1866,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3791,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1425,(R u120 Z2040 120),(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z161,(R (R Z3260 u123 123) u125 125),Z161,Z161⟩,⟨Z945,Z3997,Z945,Z945⟩,Z1578,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z477,Z3434,Z477,Z477⟩,⟨(R u70 Z1099 70),(R Z4091 u42 42),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1754,(R Z2458 u44 44)⟩,⟨⟨Z612,Z3641,Z612,Z612⟩,Z1327,(R u6 Z1909 6),(R u120 Z2680 120)⟩,⟨⟨Z763,Z3854,Z763,Z763⟩,Z1481,Z2156,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3300,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z4030,Z988,Z988⟩,Z1613,Z2362⟩,⟨⟨Z512,Z3500,Z512,Z512⟩,⟨(R u71 Z1139 71),(R Z4113 u42 42),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1797,Z2483⟩,⟨⟨(R u6 Z650 6),Z3701,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1376,(R u70 Z1949 70),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3885,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1508,(R Z2196 u59 59),(R u120 Z2906 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z3092 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z3935,Z882,Z882⟩,Z1538,Z2261⟩,⟨⟨(R u1 Z370 1),Z3333,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z4057,Z1035,Z1035⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨Z556,Z3569,Z556,Z556⟩,⟨(R u120 Z1196 120),Z4142,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1842,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3762,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,(R u71 Z1999 71),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3219,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3970,Z921,Z921⟩,Z1563,(R Z2297 u61 61)⟩,⟨⟨(R Z443 u42 42),Z3386,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u6 Z1067 6),Z4076,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,Z2421⟩,⟨⟨Z580,Z3610,Z580,Z580⟩,Z1274,Z1880,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z735,Z3805,Z735,Z735⟩,(R Z1450 u61 61),(R u120 Z2049 120),(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z188,Z3264,Z188,Z188⟩,⟨Z950,Z4011,Z950,Z950⟩,Z1583,Z2332⟩,⟨⟨Z484,Z3443,Z484,Z484⟩,⟨Z1105,Z4096,Z1105,Z1105⟩,Z1773,Z2464⟩,⟨⟨Z619,Z3654,Z619,Z619⟩,(R Z1345 u59 59),(R u6 Z1918 6),(R u120 Z2690 120)⟩,⟨⟨Z777,Z3873,Z777,Z777⟩,Z1487,Z2161,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3306,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z4036,Z999,Z999⟩,Z1620,Z2376⟩,⟨⟨Z521,Z3509,Z521,Z521⟩,⟨(R u71 Z1148 71),(R Z4118 u42 42),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1802,Z2487⟩,⟨⟨(R u70 Z661 70),Z3718,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1381,Z1958,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z814,Z3896,Z814,Z814⟩,Z1512,(R (R Z2217 u105 105) u123 123),(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3103 u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z896 u114 114),Z3946,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1544,Z2267⟩,⟨⟨(R u1 Z379 1),Z3341,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4062,Z1043,Z1043⟩,(R u1 Z1659 1),Z2404⟩,⟨⟨Z560,Z3575,Z560,Z560⟩,⟨(R u120 Z1204 120),Z4153,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1847,Z2594⟩,⟨⟨(R u7 Z704 7),Z3778,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,(R u71 Z2004 71),Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3233 u59 59) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3976,Z928,Z928⟩,Z1567,(R Z2302 u61 61)⟩,⟨⟨Z454,Z3413,Z454,Z454⟩,⟨(R u6 Z1074 6),Z4080,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1743 u114 114),Z2427⟩,⟨⟨Z590,Z3615,Z590,Z590⟩,(R Z1292 u58 58),Z1886,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z746,Z3824,Z746,Z746⟩,Z1457,(R u57 Z2076 57),Z2843⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3280,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z977,Z4018,Z977,Z977⟩,Z1587,Z2343⟩,⟨⟨Z496,Z3458,Z496,Z496⟩,⟨(R u7 Z1118 7),Z4101,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1778,Z2468⟩,⟨⟨(R Z628 u69 69),Z3666,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1354,Z1926,(R Z2697 u114 114)⟩,⟨⟨Z786,Z3877,Z786,Z786⟩,Z1492,Z2170,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u120 Z3310 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4042,Z1003,Z1003⟩,Z1627,Z2381⟩,⟨⟨Z526,Z3519,Z526,Z526⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1822,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u70 Z670 70),Z3724,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u7 Z1968 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3908,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1518,(R (R Z2222 u105 105) u123 123),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3178,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3954,Z902,Z902⟩,Z1549,Z2271⟩,⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),(R Z4066 u42 42),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨Z570,Z3581,Z570,Z570⟩,⟨(R u57 Z1223 57),(R Z4159 u60 60),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1851,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3784,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,Z2022,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3247,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3991,Z935,Z935⟩,Z1572,Z2317⟩,⟨⟨Z468,Z3424,Z468,Z468⟩,⟨(R u70 Z1091 70),(R Z4087 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1748,Z2434⟩,⟨⟨(R Z602 u5 5),Z3627,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u122 Z1308 122),Z1895,Z2657⟩,⟨⟨Z755,Z3837,Z755,Z755⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2083 57),Z2847⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3296,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z4023,Z982,Z982⟩,Z1608,Z2357⟩,⟨⟨Z504,Z3477,Z504,Z504⟩,⟨(R u7 Z1126 7),Z4108,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1786,Z2476⟩,⟨⟨(R u6 Z642 6),Z3689,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1941 70),Z2713⟩,⟨⟨Z791,Z3881,Z791,Z791⟩,Z1497,(R (R Z2191 u44 44) u59 59),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3319,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z4047,Z1019,Z1019⟩,Z1636,Z2387⟩,⟨⟨Z530,Z3545,Z530,Z530⟩,⟨Z1168,(R Z4129 u60 60),Z1168,Z1168⟩,Z1829,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z677 70),Z3739,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1403,(R u7 Z1976 7),Z2761⟩,⟨⟨Z856,Z3916,Z856,Z856⟩,Z1529,Z2253,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u122 Z3089 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3930,Z872,Z872⟩,Z1535,Z2258⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3327,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1031,Z4053,Z1031,Z1031⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨(R Z552 u44 44),Z3564,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1191,Z4138,Z1191,Z1191⟩,Z1838,(R u50 Z2557 50)⟩,⟨⟨(R u7 Z691 7),Z3758,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1408,(R u71 Z1993 71),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3184 u58 58),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3964,Z913,Z913⟩,Z1560,Z2281⟩,⟨⟨Z424,Z3382,Z424,Z424⟩,⟨(R u6 Z1060 6),Z4072,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u50 Z1705 50),Z2418⟩,⟨⟨Z577,Z3593,Z577,Z577⟩,⟨(R u57 Z1235 57),Z4167,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,Z2630⟩,⟨⟨(R u71 Z729 71),Z3792,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1427,(R u120 Z2043 120),(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z162,(R Z3261 u125 125),Z162,Z162⟩,⟨Z947,Z4003,Z947,Z947⟩,Z1579,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z478,Z3437,Z478,Z478⟩,⟨(R u70 Z1100 70),Z4092,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,Z2459⟩,⟨⟨Z613,Z3651,Z613,Z613⟩,Z1328,(R u6 Z1912 6),Z2681⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,Z1482,(R u122 Z2157 122),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u120 Z3301 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z4031,Z992,Z992⟩,Z1615,Z2366⟩,⟨⟨Z513,Z3501,Z513,Z513⟩,⟨(R u71 Z1142 71),(R Z4114 u42 42),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1798,Z2484⟩,⟨⟨(R u6 Z651 6),Z3703,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1377,(R u70 Z1950 70),Z2729⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,Z2203,(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3093 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3936,Z892,Z892⟩,Z1540,Z2262⟩,⟨⟨(R u1 Z373 1),Z3335,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z4058,Z1037,Z1037⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z557,Z3570,Z557,Z557⟩,⟨(R u120 Z1198 120),(R Z4144 u60 60),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1843,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u7 Z700 7),Z3763,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1412,(R u71 Z2000 71),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3220,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,(R Z3973 u60 60),Z924,Z924⟩,Z1564,(R Z2299 u61 61)⟩,⟨⟨Z448,Z3388,Z448,Z448⟩,⟨(R u6 Z1069 6),Z4077,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,Z2422⟩,⟨⟨Z583,Z3611,Z583,Z583⟩,Z1275,Z1881,(R Z2643 u113 113)⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,(R Z1451 u61 61),(R u120 Z2051 120),(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z189,Z3267,Z189,Z189⟩,⟨Z951,Z4015,Z951,Z951⟩,Z1584,Z2333⟩,⟨⟨Z490,Z3445,Z490,Z490⟩,⟨Z1110,Z4097,Z1110,Z1110⟩,Z1774,Z2465⟩,⟨⟨Z622,Z3658,Z622,Z622⟩,(R Z1346 u59 59),(R u6 Z1923 6),(R u120 Z2691 120)⟩,⟨⟨Z778,Z3874,Z778,Z778⟩,Z1488,(R u122 Z2162 122),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u120 Z3307 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,(R Z4037 u42 42),Z1000,Z1000⟩,Z1621,Z2378⟩,⟨⟨Z522,Z3512,Z522,Z522⟩,⟨(R u71 Z1150 71),(R (R Z4120 u42 42) u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1811,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u70 Z664 70),Z3719,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u7 Z1962 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,(R (R Z2219 u105 105) u123 123),(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u114 114),Z3948,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1545,Z2268⟩,⟨⟨(R u1 Z383 1),Z3351,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z4063,Z1045,Z1045⟩,Z1661,Z2409⟩,⟨⟨Z561,Z3577,Z561,Z561⟩,⟨(R u120 Z1207 120),(R Z4155 u60 60),(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1848,Z2600⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,Z2005,Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3234 u59 59) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3978,Z929,Z929⟩,Z1569,Z2304⟩,⟨⟨Z459,Z3415,Z459,Z459⟩,⟨(R u6 Z1076 6),Z4082,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1744 u114 114),Z2430⟩,⟨⟨Z596,Z3616,Z596,Z596⟩,(R Z1293 u58 58),Z1889,Z2647⟩,⟨⟨Z749,Z3830,Z749,Z749⟩,Z1462,(R u57 Z2078 57),Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3289 u56 56) u60 60),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z4019,Z978,Z978⟩,Z1589,Z2345⟩,⟨⟨Z500,Z3469,Z500,Z500⟩,⟨(R u7 Z1120 7),(R Z4102 u42 42),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1780,Z2470⟩,⟨⟨Z633,Z3668,Z633,Z633⟩,Z1365,(R u70 Z1935 70),Z2700⟩,⟨⟨Z787,Z3878,Z787,Z787⟩,Z1493,Z2181,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3313,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4043,Z1004,Z1004⟩,Z1629,Z2382⟩,⟨⟨Z527,Z3521,Z527,Z527⟩,⟨(R u71 Z1156 71),Z4124,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1823 u44 44),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z673 70),Z3733,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1392,(R u7 Z1971 7),Z2753⟩,⟨⟨Z845,Z3910,Z845,Z845⟩,Z1519,Z2250,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3179 u58 58) u61 61),Z35,Z35⟩,⟨Z903,Z3956,Z903,Z903⟩,Z1550,Z2272⟩,⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4067,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2413⟩,⟨⟨Z571,Z3582,Z571,Z571⟩,⟨(R u57 Z1225 57),Z4160,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1422,(R Z2034 u56 56),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3257,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,(R Z3993 u42 42),Z937,Z937⟩,Z1573,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z472,Z3425,Z472,Z472⟩,⟨(R u70 Z1093 70),Z4088,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1749,Z2435⟩,⟨⟨Z607,Z3632,Z607,Z607⟩,Z1312,(R Z1900 u69 69),(R u50 Z2663 50)⟩,⟨⟨Z758,Z3839,Z758,Z758⟩,(R Z1478 u125 125),(R Z2086 u42 42),Z2849⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3297,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z983,Z4026,Z983,Z983⟩,Z1609,Z2359⟩,⟨⟨Z506,Z3479,Z506,Z506⟩,⟨(R u7 Z1127 7),(R Z4110 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,Z2477⟩,⟨⟨(R u6 Z644 6),Z3690,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1373 u123 123),(R u70 Z1944 70),Z2716⟩,⟨⟨Z792,Z3882,Z792,Z792⟩,Z1499,(R (R Z2193 u44 44) u59 59),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3320,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z4048,Z1022,Z1022⟩,Z1637,Z2388⟩,⟨⟨Z532,Z3546,Z532,Z532⟩,⟨Z1174,Z4130,Z1174,Z1174⟩,Z1830,(R u50 Z2542 50)⟩,⟨⟨(R u70 Z679 70),Z3741,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1404,(R u7 Z1977 7),Z2762⟩,⟨⟨(R u50 Z858 50),(R Z3917 u42 42),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1530,Z2254,(R u122 (R u121 Z2978 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457641 ok2457641)
