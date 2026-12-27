import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2467552 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13503521126143398363182) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 3440961) (lf 6644129827) (lf 6644129827)) (node (lf 855786745484361882) (lf 131955623329876) (lf 855786745484361882) (lf 855786745484361882)) (lf 14698569923)) (node (node (lf 1302663) (lf 1859795) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 3211631) (lf 102816082665643) (lf 102816082665643)) (lf 106115691372719) (lf 68725718605909)) (node (node (lf 47832446984211) (lf 1153061708850118846) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607919) (lf 15435874309) (lf 132504104607919) (lf 132504104607919)) (lf 14161633475) (lf 1876195)) (node (node (lf 4093911069) (lf 3277079) (lf 4093911069) (lf 4093911069)) (node (lf 135802505322647) (lf 16644186232) (lf 135802505322647) (lf 135802505322647)) (lf 6241755211) (lf 16175145191))) (node (node (node (lf 1089541) (lf 17114718383) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 3244363) (lf 15369281699) (lf 15369281699)) (node (lf 68723570810909) (lf 139652607492186) (lf 68723570810909) (lf 68723570810909)) (lf 121510330671253)) (node (node (lf 1204243) (lf 136905775456441) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 3375481) (lf 7315267629) (lf 7315267629)) (lf 9371810785588483047582) (lf 139103053766813)) (node (node (lf 3825410071) (lf 17249050865) (lf 3825410071) (lf 3825410071)) (node (lf 92484965266054652776169490) (lf 12080701492) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15369609413) (lf 13134568226422340206660)) (node (node (lf 8117414157133615939732) (lf 3178789) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023605) (lf 138548666662936) (lf 66524816023605) (lf 66524816023605)) (lf 15906480325) (lf 16040960171))) (node (node (node (lf 1630343) (lf 13577312604388730732592) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 3227993) (lf 15503515811) (lf 15503515811)) (lf 139101174472861) (lf 12617996332616565440534)) (node (node (lf 12013756563) (lf 68727731888189) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 3539325) (lf 1433647) (lf 1433647)) (lf 141300197744817) (lf 69825364418591)) (node (node (lf 828750302635262088) (lf 3326211) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 29140480991253) (lf 15436144742) (lf 29140480991253) (lf 29140480991253)) (lf 15637995717) (lf 57731273482279)) (node (node (lf 14966595743) (lf 3211569) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703129) (lf 116560447045686) (lf 106115288703129) (lf 106115288703129)) (lf 13893198023) (lf 62129722662957))) (node (node (node (lf 1417349) (lf 9445818464107210014928) (lf 1417349) (lf 1417349)) (node (lf 11879620745) (lf 3375461) (lf 11879620745) (lf 11879620745)) (lf 69823350956087) (lf 104576584825607806998102042)) (node (node (lf 117108525670547) (lf 1720444884832075870) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 12080021509) (lf 12819226795) (lf 12819226795)) (lf 4765294659) (lf 17248788641)) (node (node (lf 120407060603027) (lf 3326221) (lf 120407060603027) (lf 120407060603027)) (node (lf 846776247694688404) (lf 12483436602) (lf 846776247694688404) (lf 846776247694688404)) (lf 50033081278531) (lf 9076870068535266394310)) (node (node (lf 10805829785) (lf 3522871) (lf 10805829785) (lf 10805829785)) (node (lf 94905178115550791936065562) (lf 136351925076026) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16174948557) (lf 139104396091621)))) (node (node (node (node (lf 548899) (lf 17114734831) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3457347) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026781) (lf 14630469718) (lf 35738222026781) (lf 35738222026781)) (lf 5704933445)) (node (node (lf 1695903) (lf 17114800375) (lf 1695903) (lf 1695903)) (node (lf 12550774955) (lf 3375473) (lf 12550774955) (lf 12550774955)) (lf 140200686117023) (lf 68725718556749)) (node (node (lf 87421443301523) (lf 141304359002361) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174817457) (lf 16643981317) (lf 16174817457) (lf 16174817457)) (lf 55530505150531) (lf 15504007363)) (node (node (lf 6241624093) (lf 3244315) (lf 6241624093) (lf 6241624093)) (node (lf 9076653869361651925142) (lf 17046839422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315529805) (lf 1908967))) (node (node (node (lf 565253) (lf 1974385) (lf 565253) (lf 565253)) (node (lf 12148121765) (lf 3211601) (lf 12148121765) (lf 12148121765)) (node (lf 106115557187757) (lf 138553766936676) (lf 106115557187757) (lf 106115557187757)) (lf 117112082825364)) (node (node (lf 5570207763) (lf 140754200477880) (lf 5570207763) (lf 5570207763)) (node (lf 90673421238059478307651620) (lf 3473785) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 35738356228145) (lf 16980353229)) (node (node (lf 88520954929301) (lf 141303956250817) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170899) (lf 12483354682) (lf 12148170899) (lf 12148170899)) (lf 1630279) (lf 13134568226422339960868)) (node (node (lf 4228128799) (lf 3162407) (lf 4228128799) (lf 4228128799)) (node (lf 11511308769138242404376) (lf 105565196386356) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 5436465223) (lf 16040878283))) (node (node (node (lf 237585) (lf 132507192107185) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 3440987) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697964) (lf 8120868889)) (node (node (lf 29138736029715) (lf 14020088513050138345532) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 3441023) (lf 7449485359) (lf 7449485359)) (lf 141300197728441) (lf 14967070879)) (node (node (lf 50029725442067) (lf 3482023) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363464596172608782356) (lf 16644104312) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15637995657) (lf 56631493189671)) (node (node (lf 12819095703) (lf 3277107) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280857) (lf 126456051843126) (lf 136901614280857) (lf 136901614280857)) (lf 16040714439) (lf 68726792429613))) (node (node (node (lf 918828892453732484) (lf 9445818464106941382832) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15637717129) (lf 3506533) (lf 15637717129) (lf 15637717129)) (lf 34638576148511) (lf 121510733439179)) (node (node (lf 117110136316053) (lf 1720444884026638398) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 12482723845) (lf 16040583343) (lf 16040583343)) (lf 5033746499) (lf 140752388325536)) (node (node (lf 120409073901723) (lf 3260687) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930775) (lf 14228267092) (lf 34638441930775) (lf 34638441930775)) (lf 120410416455883) (lf 9076870067985174806694)) (node (node (lf 12953329821) (lf 3359035) (lf 12953329821) (lf 12953329821)) (node (lf 105016045559963) (lf 12885606464) (lf 105016045559963) (lf 105016045559963)) (lf 5839167571) (lf 139104396091565)))) (node (node (node (node (lf 1597573) (lf 132507192058063) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 3293509) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 16643981398) (lf 68723570860077) (lf 68723570860077)) (lf 46734814781461)) (node (node (lf 139273) (lf 17114783927) (lf 139273) (lf 139273)) (node (lf 12550758563) (lf 3482023) (lf 12550758563) (lf 12550758563)) (lf 140200551866543) (lf 14832853205)) (node (node (lf 711652314142883974) (lf 141304358969585) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 17046683653) (lf 3959857203) (lf 3959857203)) (lf 11953940561512599404548) (lf 1876069)) (node (node (lf 12684861595) (lf 3408159) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 105563317338136) (lf 1515577) (lf 1515577)) (lf 14027432139) (lf 16712016101))) (node (node (node (lf 1613957) (lf 62129856913457) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 3424597) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665309) (lf 138553901154406) (lf 103916399665309) (lf 103916399665309)) (lf 5839151175)) (node (node (lf 82814444134824463330082835) (lf 8523849851) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218155) (lf 3219847) (lf 15906218155) (lf 15906218155)) (lf 11806208975238511067168) (lf 9298154428528259072156)) (node (node (lf 88520954912905) (lf 3162371) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824099) (lf 14228185172) (lf 12550824099) (lf 12550824099)) (lf 12027664488512300269574) (lf 130307497435301)) (node (node (lf 6375596059) (lf 3326247) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297269) (lf 125356405981236) (lf 136901614297269) (lf 136901614297269)) (lf 7449731147) (lf 130857723248842))) (node (node (node (lf 368669) (lf 141303419347177) (lf 368669) (lf 368669)) (node (lf 8486322024707295297670) (lf 3342685) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808193998979228) (lf 52233044189267)) (node (node (lf 29139004497941) (lf 141304224522429) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 57349) (lf 4228243495) (lf 4228243495)) (lf 141300197630113) (lf 140202699612319)) (node (node (lf 50031738707987) (lf 3178761) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973740197) (lf 17046757502) (lf 101716973740197) (lf 101716973740197)) (lf 127557309087940) (lf 13208364209916567142438)) (node (node (lf 1318945) (lf 3473717) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 139650191573046) (lf 16711622809) (lf 16711622809)) (lf 62127843434573) (lf 16980517101))) (node (node (node (lf 253959) (lf 1007667) (lf 253959) (lf 253959)) (node (lf 1044936280432230564) (lf 3424615) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 69823216672815) (lf 120410684874907)) (node (node (lf 7822230218758660702340) (lf 141304358887647) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 14227767301) (lf 62126769446957) (lf 62126769446957)) (lf 97322144410151951708749891) (lf 1859683)) (node (node (lf 981886983818403986) (lf 3391763) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11437260579666835947542) (lf 14630920282) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14698520779) (lf 66528037642343)) (node (node (lf 2617548835) (lf 3195197) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276715) (lf 131954281152576) (lf 105015911276715) (lf 105015911276715)) (lf 6107619411) (lf 1957999)))) (node (node (node (node (lf 1335443) (lf 17114718439) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 3227975) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 68723839311925) (lf 126458467762266) (lf 68723839311925) (lf 68723839311925)) (lf 12544200348022960848916)) (node (node (lf 1187977) (lf 8121032761) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 3473779) (lf 4094009387) (lf 4094009387)) (lf 7084410014100092207262) (lf 121510733455565)) (node (node (lf 1253401) (lf 141304358904001) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 1187975) (lf 3691405347) (lf 3691405347)) (lf 117111747289283) (lf 55531981545509)) (node (node (lf 14832378013) (lf 3211553) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558553) (lf 125354526933016) (lf 35737953558553) (lf 35737953558553)) (lf 14027432133) (lf 16712081641))) (node (node (node (lf 581639) (lf 13577312605488510992464) (lf 581639) (lf 581639)) (node (lf 10846928735012479320070) (lf 3424599) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557138605) (lf 139654083887216) (lf 106115557138605) (lf 106115557138605)) (lf 52232641470535)) (node (node (lf 14161191059) (lf 8523833403) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 3416479) (lf 12684992677) (lf 12684992677)) (lf 106115691421857) (lf 52232909938719)) (node (node (lf 720660063086346376) (lf 3227907) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33538930286643) (lf 14630838362) (lf 33538930286643) (lf 33538930286643)) (lf 15503777987) (lf 1062975421309026468)) (node (node (lf 86441664369572614550798358) (lf 3260715) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416639129) (lf 138550545711156) (lf 12416639129) (lf 12416639129)) (lf 14027448523) (lf 130857051963562))) (node (node (node (lf 1286289) (lf 132507057660081) (lf 1286289) (lf 1286289)) (node (lf 11879637129) (lf 3318163) (lf 11879637129) (lf 11879637129)) (lf 35738356244511) (lf 52232909905947)) (node (node (lf 86321931657363) (lf 139104060407996) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 1187845) (lf 11879702695) (lf 11879702695)) (lf 9445602264933595480224) (lf 14966988961)) (node (node (lf 87421711769747) (lf 3195149) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996881045) (lf 12080783412) (lf 103915996881045) (lf 103915996881045)) (lf 127557309087880) (lf 131407143526599)) (node (node (lf 10625473221738958618640) (lf 3408183) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 94902964506261946789871642) (lf 119859250413626) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1712335) (lf 15906676941))) (node (node (node (lf 9961593105864873607174) (lf 1666398938913718322) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1044936280432214152) (lf 3211625) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 106115691405495) (lf 990912328639266970)) (node (node (lf 30238650343447) (lf 140204310388927) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702701) (lf 14630469637) (lf 11879702701) (lf 11879702701)) (lf 15235326147) (lf 6913024067)) (node (node (lf 1946378261) (lf 3227925) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091751) (lf 15436226662) (lf 105015777091751) (lf 105015777091751)) (lf 14698504387) (lf 136904835916005)) (node (node (lf 2886000675) (lf 3277119) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844221098) (lf 14227783764) (lf 855787295844221098) (lf 855787295844221098)) (lf 6107586579) (lf 69826572574799))))) (node (node (node (node (node (lf 286727) (lf 13503584177088541343790) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 3522881) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1548349) (lf 136353669906516) (lf 1548349) (lf 1548349)) (lf 14698569875)) (node (node (lf 1433735) (lf 1859763) (lf 1433735) (lf 1433735)) (node (lf 11745468587) (lf 3285391) (lf 11745468587) (lf 11745468587)) (lf 106115691372703) (lf 51133398294557)) (node (node (lf 47832447049751) (lf 1153061708849987774) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460909) (lf 15436128358) (lf 12953460909) (lf 12953460909)) (lf 15235375299) (lf 15369789635)) (node (node (lf 6241394717) (lf 3490073) (lf 6241394717) (lf 6241394717)) (node (lf 135801968320663) (lf 16912449553) (lf 135801968320663) (lf 135801968320663)) (lf 7315497035) (lf 16175145191))) (node (node (node (lf 73733) (lf 140203773452495) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 3342667) (lf 99517413499043) (lf 99517413499043)) (node (lf 95507501207548606221221916) (lf 126459138850916) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 120960574963908)) (node (node (lf 1543675923) (lf 141303956185273) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 3408249) (lf 4094009381) (lf 4094009381)) (lf 9371806279240076607646) (lf 14832804045)) (node (node (lf 2214797333) (lf 141304224686273) (lf 2214797333) (lf 2214797333)) (node (lf 12282405043) (lf 12214255623) (lf 12282405043) (lf 12282405043)) (lf 15369674949) (lf 13134568226422340206628)) (node (node (lf 1302559) (lf 3195173) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 139648178307096) (lf 66524279119897) (lf 66524279119897)) (lf 15906611405) (lf 15906660555))) (node (node (node (lf 1122313) (lf 132507192107241) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 3277145) (lf 12282355879) (lf 12282355879)) (lf 139100905971885) (lf 8120885333)) (node (node (lf 14161240211) (lf 1711436586065690716) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 3359103) (lf 3288719403) (lf 3288719403)) (lf 141300197744801) (lf 12913148743045081579550)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 16107044871) (lf 33538930286629) (lf 33538930286629)) (lf 13356277897) (lf 61029942616103)) (node (node (lf 10671579287) (lf 3244337) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184565) (lf 12214517814) (lf 136902151184565) (lf 136902151184565)) (lf 14966972619) (lf 68727060930637))) (node (node (node (lf 1417373) (lf 9445818464107210014896) (lf 1417373) (lf 1417373)) (node (lf 15637815461) (lf 3391845) (lf 15637815461) (lf 15637815461)) (lf 69823350956079) (lf 122610379350227)) (node (node (lf 117110136283283) (lf 1720444884832075838) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 12080685108) (lf 16040452267) (lf 16040452267)) (lf 5033730115) (lf 17248690337)) (node (node (lf 120409073885339) (lf 3162383) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163456660) (lf 12885426193) (lf 846777897163456660) (lf 846777897163456660)) (lf 1486230763086635074) (lf 9076870068535266394278)) (node (node (lf 12953329823) (lf 3178809) (lf 12953329823) (lf 12953329823)) (node (lf 94905178124557991190806554) (lf 138550948364346) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16174948557) (lf 132507057823949)))) (node (node (node (node (lf 9518817198302440767492) (lf 16175194319) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 3490115) (lf 12013854883) (lf 12013854883)) (node (lf 68723839311931) (lf 15301640278) (lf 68723839311931) (lf 68723839311931)) (lf 5704933397)) (node (node (lf 1695919) (lf 16712130791) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 3408241) (lf 102816082649251) (lf 102816082649251)) (lf 105015911309487) (lf 68725718556701)) (node (node (lf 100615582834835) (lf 141304359002353) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855301943827497320592) (lf 16644087928) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 55531042021443) (lf 15504007331)) (node (node (lf 85837127663781805736280084) (lf 3277083) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9076626847213796245654) (lf 98966247473176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241755205) (lf 136905372803301))) (node (node (node (lf 1122437) (lf 62129856946281) (lf 1122437) (lf 1122437)) (node (lf 15369347237) (lf 3342673) (lf 15369347237) (lf 15369347237)) (node (lf 106115557187741) (lf 139653278580836) (lf 106115557187741) (lf 106115557187741)) (lf 990909030104334484)) (node (node (lf 1812127763) (lf 136905708339384) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 3506553) (lf 11879686315) (lf 11879686315)) (lf 11806208975238779568176) (lf 16980353181)) (node (node (lf 84122774184073) (lf 17249018049) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550856883) (lf 12885426183) (lf 12550856883) (lf 12550856883)) (lf 56630151012419) (lf 128108474425541)) (node (node (lf 6375612447) (lf 3211559) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719541) (lf 116560312827956) (lf 106115288719541) (lf 106115288719541)) (lf 6376005711) (lf 16040878251))) (node (node (node (lf 368657) (lf 141303419363561) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 3490139) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697948) (lf 189121772027928)) (node (node (lf 29139004465171) (lf 1711436585126035516) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 3473791) (lf 3154468903) (lf 3154468903)) (lf 106115557105825) (lf 17114587343)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363446580124630417428) (lf 16912449543) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15638077637) (lf 13208364209916567371846)) (node (node (lf 14966579351) (lf 3375413) (lf 14966579351) (lf 14966579351)) (node (lf 12953526425) (lf 131953610063926) (lf 12953526425) (lf 12953526425)) (lf 16040845519) (lf 13429734148748914294828))) (node (node (node (lf 253969) (lf 9445818463007429755056) (lf 253969) (lf 253969)) (node (lf 12416589961) (lf 3539301) (lf 12416589961) (lf 12416589961)) (lf 69823216705591) (lf 121510733373595)) (node (node (lf 117110136348821) (lf 14093884496544365527102) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 12483338298) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5570617411) (lf 1153043565163184288)) (node (node (lf 120409073868947) (lf 3293455) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 704529) (lf 34638307581975) (lf 34638307581975)) (lf 13893214411) (lf 1908841)) (node (node (lf 12953329817) (lf 3391803) (lf 12953329817) (lf 12953329817)) (node (lf 103916399648939) (lf 119859653066816) (lf 103916399648939) (lf 103916399648939)) (lf 6107603027) (lf 139104127590605)))) (node (node (node (node (lf 1204359) (lf 132507192058031) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 3342661) (lf 55528357404707) (lf 55528357404707)) (node (lf 68723570860061) (lf 16912449622) (lf 68723570860061) (lf 68723570860061)) (lf 6241820741)) (node (node (lf 270353) (lf 16577781943) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 3359091) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866527) (lf 14832853197)) (node (node (lf 819738705199775878) (lf 17249067257) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557187619) (lf 17046741118) (lf 3557187619) (lf 3557187619)) (lf 13758931139) (lf 59930430972003)) (node (node (lf 14832345243) (lf 3490079) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558581) (lf 116558433779736) (lf 35737953558581) (lf 35737953558581)) (lf 13758980293) (lf 16712016101))) (node (node (node (lf 73735) (lf 62129856716849) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 3490133) (lf 1368103) (lf 1368103)) (node (lf 139100906021045) (lf 139653412798566) (lf 139100906021045) (lf 139100906021045)) (lf 5839151127)) (node (node (lf 10134659219) (lf 8389615707) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 3342715) (lf 11879686309) (lf 11879686309)) (lf 11806208974138999439392) (lf 1826911)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824083) (lf 704519) (lf 12550824083) (lf 12550824083)) (lf 12027736546106338197510) (lf 1062977070778040516)) (node (node (lf 4228112407) (lf 3162411) (lf 4228112407) (lf 4228112407)) (node (lf 12953526455) (lf 126455917625396) (lf 12953526455) (lf 12953526455)) (lf 6375989319) (lf 130857723248810))) (node (node (node (lf 630813) (lf 132507057856721) (lf 630813) (lf 630813)) (node (lf 11879637157) (lf 3162463) (lf 11879637157) (lf 11879637157)) (lf 1564735) (lf 52233044189259)) (node (node (lf 46732801155093) (lf 140754468831452) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 1105925) (lf 7449468967) (lf 7449468967)) (lf 7121298999747529801888) (lf 1144036915530023070)) (node (node (lf 10404224882845128286226) (lf 3211529) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996995733) (lf 10200743953) (lf 103915996995733) (lf 103915996995733)) (lf 114362498449544) (lf 13208364209366475784230)) (node (node (lf 35736342749213) (lf 3506485) (lf 35736342749213) (lf 35736342749213)) (node (lf 9150449853405433594008) (lf 105565599039546) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1513254010252525584) (lf 16175177933))) (node (node (node (lf 385055) (lf 811091) (lf 385055) (lf 385055)) (node (lf 1044931881714614408) (lf 3457383) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 69823216672799) (lf 999920078253867210)) (node (node (lf 7822230220957683957892) (lf 141304358887615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215908654132681342992) (lf 14228168788) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13356277955) (lf 6913040483)) (node (node (lf 981886983952621714) (lf 3490067) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437233557518980268054) (lf 15301640209) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120410416439491) (lf 66528037642341)) (node (node (lf 2885984291) (lf 3277117) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (lf 5839151171) (lf 69826572574823)))) (node (node (node (node (lf 1597587) (lf 16040911055) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 3342663) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68723839311917) (lf 131956025983066) (lf 68723839311917) (lf 68723839311917)) (lf 121510330785989)) (node (node (lf 1319057) (lf 206716307046456) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 3506547) (lf 7315234859) (lf 7315234859)) (lf 9371810785588751548590) (lf 139103053766869)) (node (node (lf 18143619768341) (lf 17249067201) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405331) (lf 10200743943) (lf 3691405331) (lf 3691405331)) (lf 125907840311491) (lf 59930430971941)) (node (node (lf 12684861589) (lf 3244321) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023607) (lf 126454038577176) (lf 66524816023607) (lf 66524816023607)) (lf 14832771277) (lf 1974505))) (node (node (node (lf 1122439) (lf 13577312605488510992432) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 3473751) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115557138589) (lf 138555109113976) (lf 106115557138589) (lf 106115557138589)) (lf 52232641470487)) (node (node (lf 10403111059) (lf 8255135803) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 3441021) (lf 15906218149) (lf 15906218149)) (lf 141300197744829) (lf 69825364451407)) (node (node (lf 828750302635278484) (lf 3260675) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 31339638579237) (lf 15301640199) (lf 31339638579237) (lf 31339638579237)) (lf 15503843527) (lf 1062977070777794724)) (node (node (lf 10805829787) (lf 3309867) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 139650057355316) (lf 16711622839) (lf 16711622839)) (lf 14027448519) (lf 1941613))) (node (node (node (lf 1417361) (lf 141303419314385) (lf 1417361) (lf 1417361)) (node (lf 15637815463) (lf 3342687) (lf 15637815463) (lf 15637815463)) (lf 69823350956091) (lf 104576584825608357357961290)) (node (node (lf 99516071190675) (lf 1153060608667254972) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 1187973) (lf 12819243183) (lf 12819243183)) (lf 9445602264933327044768) (lf 17248805025)) (node (node (lf 102815008792731) (lf 3244301) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571364) (lf 12214255633) (lf 846777897163571364) (lf 846777897163571364)) (lf 127557309071496) (lf 135805726941383)) (node (node (lf 106113677910173) (lf 3424567) (lf 106113677910173) (lf 106113677910173)) (node (lf 94905178124558541550665770) (lf 125356808634426) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16174948559) (lf 15906676909))) (node (node (node (lf 1302673) (lf 2023651) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 3195245) (lf 1400875) (lf 1400875)) (lf 106115691405487) (lf 999919527894007962)) (node (node (lf 47830836387863) (lf 140204310257855) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783085) (lf 14630821978) (lf 106114751783085) (lf 106114751783085)) (lf 13624729795) (lf 6913024035)) (node (node (lf 4093878299) (lf 3277077) (lf 4093878299) (lf 4093878299)) (node (lf 105015642841239) (lf 16107044881) (lf 105015642841239) (lf 105015642841239)) (lf 981897982156300482) (lf 15638257893)) (node (node (lf 3422871587) (lf 3350935) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844221082) (lf 119860995244116) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698586323) (lf 69826572574767))))) (node (node (node (node (node (lf 286739) (lf 13503584176538181550126) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3547567) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026805) (lf 138552693194836) (lf 35738222026805) (lf 35738222026805)) (lf 1744981)) (node (node (lf 1695879) (lf 1728691) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 3309935) (lf 102815948431523) (lf 102815948431523)) (lf 140200686117047) (lf 68725718605901)) (node (node (lf 84022336846697872777953286) (lf 1153061708313116862) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 16107044869) (lf 16174686381) (lf 16174686381)) (lf 8338874188302428700867) (lf 15369789603)) (node (node (lf 4093878293) (lf 3162395) (lf 4093878293) (lf 4093878293)) (node (lf 7010591510958326464662) (lf 16912621692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5436448837) (lf 16712016103))) (node (node (node (lf 172037) (lf 140203773452463) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 3490127) (lf 125905692565667) (lf 125905692565667)) (node (lf 95509714816837451367415836) (lf 131956697071716) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 990909030104334484)) (node (node (lf 1812111379) (lf 140754200477928) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 3424633) (lf 7315234853) (lf 7315234853)) (lf 1581121) (lf 16980353237)) (node (node (lf 3825410069) (lf 17249050817) (lf 3825410069) (lf 3825410069)) (node (lf 12550840499) (lf 12214919222) (lf 12550840499) (lf 12550840499)) (lf 125908377247941) (lf 13134550210374361710628)) (node (node (lf 2214846491) (lf 3227941) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023577) (lf 100067638165556) (lf 66524816023577) (lf 66524816023577)) (lf 8707854109071898132676) (lf 15906660523))) (node (node (node (lf 1188959098322862084) (lf 141303419363565) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503581351) (lf 3359067) (lf 15503581351) (lf 15503581351)) (lf 139100905971869) (lf 5839167513)) (node (node (lf 7748434236364146507923) (lf 1711436586065690684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 3383707) (lf 3288719399) (lf 3288719399)) (lf 106115557171377) (lf 14967070927)) (node (node (lf 50029859676187) (lf 3416479) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538930286613) (lf 16107233392) (lf 33538930286613) (lf 33538930286613)) (lf 15638077639) (lf 57731273252903)) (node (node (lf 12819095707) (lf 3309873) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 119858981978166) (lf 12416622745) (lf 12416622745)) (lf 16040714443) (lf 68727060930605))) (node (node (node (lf 1679517) (lf 8892402629997261095088) (lf 1679517) (lf 1679517)) (node (lf 12416491657) (lf 3424613) (lf 12416491657) (lf 12416491657)) (lf 69823350956063) (lf 122610379350219)) (node (node (lf 99516339658901) (lf 1720444884831944766) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 12214255621) (lf 12819226791) (lf 12819226791)) (lf 5570601027) (lf 140752388325584)) (node (node (lf 102815008776339) (lf 3211535) (lf 102815008776339) (lf 102815008776339)) (node (lf 1499191) (lf 12886089792) (lf 1499191) (lf 1499191)) (lf 1486237360290627659) (lf 8781695141208057757862)) (node (node (lf 106113677893785) (lf 3227961) (lf 106113677893785) (lf 106113677893785)) (node (lf 105016045559987) (lf 139650460008506) (lf 105016045559987) (lf 105016045559987)) (lf 1974481) (lf 132507057823917)))) (node (node (node (node (lf 1204357) (lf 16175194287) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 3195205) (lf 15235080355) (lf 15235080355)) (node (lf 33539064504349) (lf 15435874390) (lf 33539064504349) (lf 33539064504349)) (lf 51132995625029)) (node (node (lf 927837191354318982) (lf 16712130743) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452195) (lf 3441009) (lf 11745452195) (lf 11745452195)) (lf 105015911309471) (lf 12839352759550854397980)) (node (node (lf 100615985504407) (lf 17249067261) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466419) (lf 16912449541) (lf 1466419) (lf 1466419)) (lf 55531042086981) (lf 1859779)) (node (node (lf 10805813403) (lf 3293467) (lf 10805813403) (lf 10805813403)) (node (lf 9076653869361651826838) (lf 100065759117336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315497029) (lf 16175145189))) (node (node (node (lf 1220741) (lf 62129856946257) (lf 1220741) (lf 1220741)) (node (lf 15369412773) (lf 3375445) (lf 15369412773) (lf 15369412773)) (node (lf 139101174472891) (lf 131956831289446) (lf 139101174472891) (lf 139101174472891)) (lf 120960574849172)) (node (node (lf 3422773267) (lf 1153058410315186360) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 3539321) (lf 11611234469) (lf 11611234469)) (lf 11806208975238779568160) (lf 139103053717709)) (node (node (lf 101715094462613) (lf 17248952513) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388643) (lf 12886007872) (lf 12282388643) (lf 12282388643)) (lf 56630687883331) (lf 130307766132933)) (node (node (lf 2080595991) (lf 3227943) (lf 2080595991) (lf 2080595991)) (node (lf 12416639157) (lf 12080300084) (lf 12416639157) (lf 12416639157)) (lf 7449747535) (lf 16040681643))) (node (node (node (lf 630801) (lf 132507192074449) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 3195229) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401632412) (lf 189124053729304)) (node (node (lf 46731190509587) (lf 141304224653533) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243499) (lf 3506559) (lf 4228243499) (lf 4228243499)) (lf 141300197728433) (lf 17114587295)) (node (node (lf 50029859659795) (lf 3547567) (lf 50029859659795) (lf 50029859659795)) (node (lf 11363464594523139899412) (lf 16912539772) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15637979273) (lf 13208364209916567371814)) (node (node (lf 14966841503) (lf 3391797) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 136351656640566) (lf 16711688377) (lf 16711688377)) (lf 8781650092566125297862) (lf 13429788193594314162220))) (node (node (node (lf 385041) (lf 1007715) (lf 385041) (lf 385041)) (node (lf 15637881009) (lf 3359079) (lf 15637881009) (lf 15637881009)) (lf 69823216705583) (lf 122610245066955)) (node (node (lf 6641530511650192507012) (lf 141304358953199) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 12885426181) (lf 1450033) (lf 1450033)) (lf 6644359235) (lf 140752388227232)) (node (node (lf 837756402579759250) (lf 3326223) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93694038668630720082395158) (lf 1187926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 120410282221763) (lf 62129454243941)) (node (node (lf 7084274890716363292816) (lf 3440955) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399648923) (lf 125357211287616) (lf 103916399648923) (lf 103916399648923)) (lf 5704933443) (lf 139104127590573)))) (node (node (node (node (lf 1335431) (lf 140203907735759) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 3162439) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221977645) (lf 17046683734) (lf 35738221977645) (lf 35738221977645)) (lf 6241820693)) (node (node (lf 401425) (lf 1144050661371723958) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 3391859) (lf 1417261) (lf 1417261)) (lf 140200551833775) (lf 16980353243)) (node (node (lf 819742003801809030) (lf 141304358969537) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3557187603) (lf 139271) (lf 3557187603) (lf 3557187603)) (lf 14295802051) (lf 57731139264549)) (node (node (lf 10805813397) (lf 3522847) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813337) (lf 10201251864) (lf 31339772813337) (lf 31339772813337)) (lf 14832738507) (lf 1908965))) (node (node (node (lf 188423) (lf 62129722695761) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 3359063) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100906021037) (lf 136355548954736) (lf 139100906021037) (lf 139100906021037)) (lf 6376054855)) (node (node (lf 10403094675) (lf 8389615675) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 3375485) (lf 12685025453) (lf 12685025453)) (lf 106115691421881) (lf 52232909938767)) (node (node (lf 101715631349897) (lf 3195139) (lf 101715631349897) (lf 101715631349897)) (node (lf 6863008549520194945170) (lf 1106006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12027736550504854511622) (lf 1062977070778040484)) (node (node (lf 6375596055) (lf 3195179) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719513) (lf 131953475846196) (lf 106115288719513) (lf 106115288719513)) (lf 7449862223) (lf 130857723052202))) (node (node (node (lf 630829) (lf 141303419347153) (lf 630829) (lf 630829)) (node (lf 12416508069) (lf 3211615) (lf 12416508069) (lf 12416508069)) (lf 35738356244535) (lf 52233044189211)) (node (node (lf 46732801187861) (lf 140754468831420) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 1106053) (lf 7449600047) (lf 7449600047)) (lf 9445602264933595545776) (lf 17248805085)) (node (node (lf 10404368998033204142098) (lf 3227913) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 99517816152213) (lf 10201735192) (lf 99517816152213) (lf 99517816152213)) (lf 1044949476048404616) (lf 128108608643271)) (node (node (lf 35736342749209) (lf 3522869) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (lf 14027448525) (lf 16175177901))) (node (node (node (lf 647199) (lf 811059) (lf 647199) (lf 647199)) (node (lf 1044936279761125512) (lf 3506535) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 96111964126363120197550110) (lf 999920078253867162)) (node (node (lf 1237015) (lf 141304358756543) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 704517) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 13624713411) (lf 6778806339)) (node (node (lf 1286173) (lf 3522835) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835849238) (lf 15302008932) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198019) (lf 1621357445551800420)) (node (node (lf 3422855203) (lf 3162431) (lf 3422855203) (lf 3422855203)) (node (lf 105015911211163) (lf 138551351017536) (lf 105015911211163) (lf 105015911211163)) (lf 5839151123) (lf 62129856897103)))) (node (node (node (node (lf 1597603) (lf 16040911023) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 3162443) (lf 11611185315) (lf 11611185315)) (node (lf 68723839311901) (lf 136354072559706) (lf 68723839311901) (lf 68723839311901)) (lf 121510330785941)) (node (node (lf 1450129) (lf 141303956300009) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 3539315) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751548574) (lf 121510733455517)) (node (node (lf 1677910037) (lf 17249050873) (lf 1677910037) (lf 1677910037)) (node (lf 3959840803) (lf 10201653272) (lf 3959840803) (lf 3959840803)) (lf 125908377182403) (lf 57731139018789)) (node (node (lf 14832345237) (lf 3277089) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136281) (lf 131951596797976) (lf 66524279136281) (lf 66524279136281)) (lf 15906513101) (lf 2040041))) (node (node (node (lf 1237127) (lf 13577312605488510795824) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 3490135) (lf 11745419427) (lf 11745419427)) (node (lf 139101174472885) (lf 139654620758136) (lf 139101174472885) (lf 139101174472885)) (lf 47834326425623)) (node (node (lf 12013723795) (lf 13946306041455445753914) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 3473789) (lf 15906349229) (lf 15906349229)) (lf 106115691389089) (lf 69825364451359)) (node (node (lf 828746454143238280) (lf 3285391) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33538661834789) (lf 15301927012) (lf 33538661834789) (lf 33538661834789)) (lf 1035941177349128326) (lf 1892455)) (node (node (lf 10805829783) (lf 3522861) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297241) (lf 102266795671606) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 68727060930661))) (node (node (node (lf 1679505) (lf 141303419314353) (lf 1679505) (lf 1679505)) (node (lf 15637880999) (lf 3514795) (lf 15637880999) (lf 15637880999)) (lf 35738356211759) (lf 104576584825608357357961242)) (node (node (lf 117108257235091) (lf 2089087) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 10200743941) (lf 16040468655) (lf 16040468655)) (lf 9445602263833815416992) (lf 17248788689)) (node (node (lf 120407194837147) (lf 3260685) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571348) (lf 12215001142) (lf 846777897163571348) (lf 846777897163571348)) (lf 1663051) (lf 131407143297191)) (node (node (lf 10805829789) (lf 3473719) (lf 10805829789) (lf 10805829789)) (node (lf 94905178124558541550665754) (lf 126456320278586) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16174948559) (lf 16980484301))) (node (node (node (lf 1433745) (lf 2023635) (lf 1433745) (lf 1433745)) (node (lf 1342097980676988962) (lf 3309933) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115691405471) (lf 1810525)) (node (node (lf 47832447000599) (lf 140203773386943) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460911) (lf 15301640197) (lf 12953460911) (lf 12953460911)) (lf 14161600707) (lf 13060754226330580041762)) (node (node (lf 6241361947) (lf 3211543) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 16107315312) (lf 105015642742935) (lf 105015642742935)) (lf 1679437) (lf 15638257893)) (node (node (lf 6644097059) (lf 3375425) (lf 6644097059) (lf 6644097059)) (node (lf 855787295844155546) (lf 125358553464916) (lf 855787295844155546) (lf 855787295844155546)) (lf 14295916739) (lf 69826438291535))))) (node (node (node (node (node (lf 548883) (lf 16175194343) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3391811) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026797) (lf 139652204838996) (lf 35738222026797) (lf 35738222026797)) (lf 6241820755)) (node (node (lf 1433759) (lf 135255098540210) (lf 1433759) (lf 1433759)) (node (lf 11611234467) (lf 3342703) (lf 11611234467) (lf 11611234467)) (lf 140200686117039) (lf 68725718605853)) (node (node (lf 84023517438318590189256710) (lf 1148553160883421374) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 16107217008) (lf 132504104607917) (lf 132504104607917)) (lf 1613893) (lf 1892579)) (node (node (lf 6241361941) (lf 3195163) (lf 6241361941) (lf 6241361941)) (node (lf 9076653869361651925158) (lf 17046683665) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241787981) (lf 16712016103))) (node (node (node (lf 303109) (lf 9372026984762097385646) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 3178833) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187765) (lf 136354743648356) (lf 106115557187765) (lf 106115557187765)) (lf 120960574963860)) (node (node (lf 3422724115) (lf 1153058410315186360) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 3449251) (lf 7315365933) (lf 7315365933)) (lf 35738356260913) (lf 14832803997)) (node (node (lf 84626873552489231146975240) (lf 17249018097) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12148170915) (lf 12482723847) (lf 12148170915) (lf 12148170915)) (lf 8412670172895966150788) (lf 13134568224772871192612)) (node (node (lf 2214846487) (lf 3309861) (lf 2214846487) (lf 2214846487)) (node (lf 11511308765289750364184) (lf 102266661453876) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 1695823) (lf 15906463915))) (node (node (node (lf 1253513) (lf 132507192107217) (lf 1253513) (lf 1253513)) (node (lf 15503646887) (lf 3391835) (lf 15503646887) (lf 15503646887)) (lf 7084401006900703232156) (lf 8120885273)) (node (node (lf 1220629) (lf 1711436586065559612) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 3408255) (lf 4228259887) (lf 4228259887)) (lf 106115557171361) (lf 17114587355)) (node (node (lf 32437539397651) (lf 3449251) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782372) (lf 16643981319) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027382921) (lf 61029808365607)) (node (node (lf 14966579355) (lf 3162419) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 125356540198966) (lf 16711622837) (lf 16711622837)) (lf 14966972615) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 9445818464107209818288) (lf 1679533) (lf 1679533)) (node (lf 15637880997) (lf 3457381) (lf 15637880997) (lf 15637880997)) (lf 34638576148527) (lf 122610379350171)) (node (node (lf 117108525703317) (lf 14093884496544365527102) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 12214902838) (lf 16040452263) (lf 16040452263)) (lf 6644342851) (lf 122060556337312)) (node (node (lf 120407194820755) (lf 3244303) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772796967) (lf 14227767313) (lf 31339772796967) (lf 31339772796967)) (lf 113813212455107) (lf 9076843046387410583718)) (node (node (lf 10805813401) (lf 3277113) (lf 10805813401) (lf 10805813401)) (node (lf 105016045559979) (lf 116561118134336) (lf 105016045559979) (lf 105016045559979)) (lf 1728595) (lf 139104396091597)))) (node (node (node (node (lf 1335429) (lf 140203907735783) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 3227973) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860085) (lf 16107044950) (lf 68723570860085) (lf 68723570860085)) (lf 51132995624981)) (node (node (lf 1187857) (lf 17114783975) (lf 1187857) (lf 1187857)) (node (lf 12550791339) (lf 3457393) (lf 12550791339) (lf 12550791339)) (lf 140200551866551) (lf 12839492372788972978204)) (node (node (lf 100615985488019) (lf 141304359002305) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 16912523388) (lf 3691421747) (lf 3691421747)) (lf 11953868503918561476612) (lf 1859747)) (node (node (lf 10537361557) (lf 3522845) (lf 10537361557) (lf 10537361557)) (node (lf 9076653868811560468630) (lf 102264782405656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315628109) (lf 16175145189))) (node (node (node (lf 1351813) (lf 62129856946225) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 3391829) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665325) (lf 136354877866086) (lf 103916399665325) (lf 103916399665325)) (lf 6376054867)) (node (node (lf 5570256915) (lf 140754200363192) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 3187075) (lf 12684992683) (lf 12684992683)) (lf 11806208975238779502624) (lf 139103053717661)) (node (node (lf 101715094462601) (lf 9482770506747171700928) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282388627) (lf 14227767303) (lf 12282388627) (lf 12282388627)) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 4228112411) (lf 3309863) (lf 4228112411) (lf 4228112411)) (node (lf 101717107974297) (lf 119858847760436) (lf 101717107974297) (lf 101717107974297)) (lf 6375989323) (lf 15235375275))) (node (node (node (lf 368645) (lf 132507191877809) (lf 368645) (lf 368645)) (node (lf 127005875364007) (lf 3277149) (lf 127005875364007) (lf 127005875364007)) (lf 9298010295745849426076) (lf 1794139)) (node (node (lf 46732801122323) (lf 141304224653501) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 3539327) (lf 7449468971) (lf 7449468971)) (lf 141300197728417) (lf 140202699612367)) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 17046683655) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15638077577) (lf 13208337187768711561254)) (node (node (lf 8191210140627843104918) (lf 3424565) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184537) (lf 138550679928886) (lf 136902151184537) (lf 136902151184537)) (lf 1712209) (lf 16175177957))) (node (node (node (lf 647185) (lf 1007699) (lf 647185) (lf 647185)) (node (lf 828759099600830600) (lf 3408231) (lf 828759099600830600) (lf 828759099600830600)) (lf 69823216705567) (lf 122610245001371)) (node (node (lf 7822122132367603810436) (lf 141304358953151) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446959) (lf 12885991488) (lf 62126769446959) (lf 62126769446959)) (lf 6644392003) (lf 140752254009504)) (node (node (lf 981871590655615122) (lf 3358995) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947558) (lf 14630469649) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13758980291) (lf 66527500755045)) (node (node (lf 1335331) (lf 3522875) (lf 1335331) (lf 1335331)) (node (lf 103916399583387) (lf 126456722931776) (lf 103916399583387) (lf 103916399583387)) (lf 5704933395) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597575) (lf 140203907735727) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 3211591) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221977629) (lf 125358956118106) (lf 35738221977629) (lf 35738221977629)) (lf 5704818709)) (node (node (lf 663569) (lf 2039929) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 3424627) (lf 3020251173) (lf 3020251173)) (lf 140200551833759) (lf 14832853149)) (node (node (lf 819742003734659206) (lf 17249067249) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959873587) (lf 1187847) (lf 3959873587) (lf 3959873587)) (lf 15369543875) (lf 59930162520101)) (node (node (lf 12684894365) (lf 3178785) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136309) (lf 119856968712216) (lf 66524279136309) (lf 66524279136309)) (lf 15906480331) (lf 16712081641))) (node (node (node (lf 319495) (lf 62129722695729) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 3408215) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100906021021) (lf 138554572243056) (lf 139100906021021) (lf 139100906021021)) (lf 6376054807)) (node (node (lf 12013707411) (lf 8523833435) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 3391869) (lf 15906250925) (lf 15906250925)) (lf 106115691421873) (lf 69825364451415)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 14630469639) (lf 1482805) (lf 1482805)) (lf 13893165251) (lf 1044961022799544484)) (node (node (lf 6375858207) (lf 3244331) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184567) (lf 136351522422836) (lf 136902151184567) (lf 136902151184567)) (lf 100949364644900102929465414) (lf 129757540335786))) (node (node (node (lf 9887797121271134814212) (lf 141303419347121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12416589991) (lf 3277151) (lf 12416589991) (lf 12416589991)) (lf 35738356244527) (lf 51133398278171)) (node (node (lf 83418980732527781374738436) (lf 140754468700348) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 139269) (lf 11879702699) (lf 11879702699)) (lf 9445602264933595545760) (lf 17248805073)) (node (node (lf 10404369013426501156891) (lf 3178765) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916265447573) (lf 12080021521) (lf 103916265447573) (lf 103916265447573)) (lf 127556637982856) (lf 128108608413863)) (node (node (lf 35736342732825) (lf 3359031) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576115739) (lf 12482953274) (lf 34638576115739) (lf 34638576115739)) (lf 132505178595533) (lf 16980484325))) (node (node (node (lf 647215) (lf 679987) (lf 647215) (lf 647215)) (node (lf 1044936280432230536) (lf 3539303) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 96114251527134608856825886) (lf 999920078253801626)) (node (node (lf 47830433718291) (lf 140204310388959) (lf 47830433718291) (lf 47830433718291)) (node (lf 11216124835161333661712) (lf 1089622) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 14161584323) (lf 6778806307)) (node (node (lf 2214830107) (lf 3178773) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579116744491030) (lf 15435874321) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14698537163) (lf 132506789404901)) (node (node (lf 6644080675) (lf 3211583) (lf 6644080675) (lf 6644080675)) (node (lf 102816351084699) (lf 139650862661696) (lf 102816351084699) (lf 102816351084699)) (lf 6107586627) (lf 62129856897071)))) (node (node (node (node (lf 873787397950718084) (lf 17114718415) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056227) (lf 3195211) (lf 12148056227) (lf 12148056227)) (node (lf 68723570810925) (lf 138553095848026) (lf 68723570810925) (lf 68723570810925)) (lf 117112149942421)) (node (node (lf 1712273) (lf 141303956299961) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 3252619) (lf 4094042157) (lf 4094042157)) (lf 9371810785588751483038) (lf 139103053766861)) (node (node (lf 2214797335) (lf 141304224751809) (lf 2214797335) (lf 2214797335)) (node (lf 3959840787) (lf 12080021511) (lf 3959840787) (lf 3959840787)) (lf 14295867589) (lf 59930162274341)) (node (node (lf 14832607389) (lf 3391779) (lf 14832607389) (lf 14832607389)) (node (lf 35737953542169) (lf 136349643374616) (lf 35737953542169) (lf 35737953542169)) (lf 14832738501) (lf 16040960203))) (node (node (node (lf 1368199) (lf 13577312605488242360368) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 3211609) (lf 12282290339) (lf 12282290339)) (node (lf 139101174472877) (lf 139654889193596) (lf 139101174472877) (lf 139101174472877)) (lf 52232641372183)) (node (node (lf 14161207443) (lf 2072701) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 3506557) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197744825) (lf 69825364418639)) (node (node (lf 828750302635278472) (lf 3293443) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538661834773) (lf 15435874311) (lf 33538661834773) (lf 33538661834773)) (lf 14027382981) (lf 61029942616163)) (node (node (lf 12819112095) (lf 3178801) (lf 12819112095) (lf 12819112095)) (node (lf 12953526453) (lf 105565330604086) (lf 12953526453) (lf 12953526453)) (lf 16040730831) (lf 62129722662989))) (node (node (node (lf 1286277) (lf 141303419117745) (lf 1286277) (lf 1286277)) (node (lf 12416589989) (lf 3309923) (lf 12416589989) (lf 12416589989)) (lf 35738356211743) (lf 104576584816600607743361050)) (node (node (lf 99516339626131) (lf 69826438225983) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 10201636888) (lf 11745452199) (lf 11745452199)) (lf 1597507) (lf 14832771233)) (node (node (lf 102814874558611) (lf 3293453) (lf 102814874558611) (lf 102814874558611)) (node (lf 828761849185206420) (lf 12482723857) (lf 828761849185206420) (lf 828761849185206420)) (lf 50033081294923) (lf 135805189808295)) (node (node (lf 106113677910169) (lf 3506487) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550600218) (lf 131953878499386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1712333) (lf 16980484269))) (node (node (node (lf 1695889) (lf 2023603) (lf 1695889) (lf 1695889)) (node (lf 1342104577880981547) (lf 3342701) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 140200686117051) (lf 51133398294605)) (node (node (lf 30238650327059) (lf 1153061708850118878) (lf 30238650327059) (lf 30238650327059)) (node (lf 16174686383) (lf 15301910628) (lf 16174686383) (lf 16174686383)) (lf 15235342531) (lf 15504023779)) (node (node (lf 2214830101) (lf 3227927) (lf 2214830101) (lf 2214830101)) (node (lf 135802505322663) (lf 16643981329) (lf 135802505322663) (lf 135802505322663)) (lf 5167996997) (lf 136905372803303)) (node (node (lf 3422904355) (lf 3408193) (lf 3422904355) (lf 3422904355)) (node (lf 846779546229620890) (lf 126458065109076) (lf 846779546229620890) (lf 846779546229620890)) (lf 14295916691) (lf 69826438291503))))))
set_option maxRecDepth 524288 in
private def p2467552 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35945844d538ed61e443c28dc48c672c246a9863315c2048456e8027004a0f446eb888d11162b94580830f069627444a48a67115e1dac681879115f9375e0908ca715b933564048cd49aab179440388609aa72c243198ae101ea375c495891d124e244c5768b0d160a2c446a9845308c2116c5728ae9111a35526ebc12107a22b726eacd17069d374e23088e49b9b2a9c51c463382422b743198dcc9ba32b1451a46338c66373e4958aec8c67048456e8dcd0c662c444448d649b9b0f246e4c79d115d18ce0908add079218cc572888d1a531e74455463395ea18dc23088e51586253c53086331b9234a45824633945a18cc0908add079203d45698029004a22ac43e888b19d62bc430c867d123a2c340238dc78d022be409f86db0dc619cc2ac855b09ea170429e4ceb90fe2b6401080e919d60d7415c835e9a531dac3c987871b8e2bf4580836b0de61fcc6948d029b9733b45304dc98ed61dfc3c58dc59b8a2c026e3c76b0f261e1c57e8b011a061fcc53388e312922b2a6e2cd0315f9370e03c847512d22a0c4fc4dc190f608b43c7873493e32ac44f84dbf8fa2234a6dec5e519e936ee38088869b7308b43c787010f9e1cd26bdc5ab1af534961df8d249b6f25345564a53955e294a52dc325084e0d6a4b6ca5b128701e44a1896c9b6b103c1ee4db391061eca6d8c30f0695368e1d888aa8243047c57a80fd0242191c6d18ae49b5f10cc46c4dad82d610026d5c7e300d136a621e88d69b4f1ff44704da59b36231a6d1cb0919fe3632681c029004e340a6d0c5230e65367e3f1886a9b3b1f9c6ba4d9b98ce273a6ccc7f31b2f1bcc3a54d958de61d3a6c9c6f30fe61db43a64d9188f235526c7c2470ec53626195848f07f5048607e8ae501ea191c31b8121161222346c6892b122636245768b1108a6116c574832b07760e226c6c88d1b170eec4544d89925624744898aed161a2c444728ac3129e27f425684191aca2b826c3c82311fd3616172808c9b071dfc4524d818a521d2a6bfc3b1115135f66bc89fe9af716b44704d79957227326bbcab914c535d63f48068930729744c14d1198be1fcc6884d738f2e22926b8c6a31adf147c3114d6d93ae2b144fe4d6b928e2a926b4c9bf130b2abc4c24d67954a2a9c5004d658f3a34626b1c1cd0941358647285b511c5259603c815512ca261e55889869abf1ef43b68ce69abb343c4724d5b8ff223826acc30909b5355e21983fa9aab0cac1c44d53804e009420c834f139627344e7894f128a251c56189ff1576238c255882f118935363658d4c9aa308b46a7c7950e69353640f88fe9a9714940344d498816231a6a3c87913962b145494d458a32188a6a1c7ed00d135063c38d3f879a229a69ec9cb129e2b0c4704d3b901e240269cc6ad11a534de4638d35954634ce55c8ab69a6324ac4524d2f8d662392488c911114934b664189ca9a5711fc63d4d2994c61d344a28a6e9a4f08b41ad4d2586121372690c5fb1a41348e2bc867a9a431a4433a4d1f929a275268ec7070ecd346e21f806894670c8c1d6838a9297252c5194a2f957228ba68cc3c71155345e65a89d09a2b1a943114d13877e08b41384d1191c6343e5508d0d958a2b0a685c7bd15f934266768aa09a0f20fc682caa5154e2a3249ec93d02a9340e37987249a0324cc4d9827c99ff244c48e8b1111622c3267ec32f065a007a4d6ca9f135933ee403876293d3253c4f44cf9804e00941a54cf7876e22a267ac5230ab5331e3eb88d494332a7c50c4937926e26d413e49b9998e273249ec98b127a26e413e4cf3924e2292678ca83137133be188840f068d33b65628a6c99d721fc43e86270c520d740cf8ce98b3e01a2673c6f30e45339644489131151338e21c8068999f16546674ce1861e2b0c564894f128e272c4fe89db069212b408d837099bf1cdc39a85a10fca01a266bc5c919ad337641285c90119336e14887b899b3222c4434cd785d2023266ac889122223fa669c597056201a2668c5970cf1333e2cb88d2999b22141f686749997205448588fe9993298c663cab915453316081810118e1330e4ee8cc1952229ca65fc347197b084439c40bd817a221a65dc0c7069532e61fd81cd0ce932de0b58674996b25245334cb381fa0dc2658c5a30f6132be4a289cd069132b6383888699571e744524ca98f261cca653c3d1115132260058217191132963018601003d328e34f8068994310dc63f4c9f86620ccc00f4c9d8f661ee415e859700d1326e063862899330b941074c97846608441074c9592ca324e02b8959926e2562648c9310015323e38685790f6d3236386870f003d322e0058c8980ae24c45578956990f0dbc642caa119072b144eb4c818ee61c8a63fc7df0fba01a263ec5770d9e19ca63dc325084e0fea63cc88310fe317263bc46b11c531d63de8c7388322312638c235046e31be0058079126a2ac44b24c6d92ca01e2635c8790f7a2a5c634c8c318cf251c55d4c6590f2316c5498ac51541318e27c84f50f6131861dc813e98bf1dc444d4c5d848e1d9a62dc773113531663b58c578a461cda62ac21f06bd314e074862898a308b439b4c4f97661dc45da4c4d87422efa625cbff0ee23002624c5230c45311e6228bbf07422e92622c39707362ea2621cc41184e30bc3b68c34988331046118771184931063b787731859) (ReplayFast.packedGroup 6 0x368247bc8f716b13a7e74d80c3013e026c03e807f0e7a209c48686ec9d37030c04f809b1d353a763c68da09d3724843764e998dfe08b43be87369d2f116c4714e938f1a21aa747c371198a0dba4b3c96700f13a3640489049ca71ddc3994e51911e392640c88fe9c87243c6f44e1593fe12b26c5c8850af2323c1fb867a991b1a4451ac64316d1253e1488400928f1ef4390494596322b6c64640c3928a2d7474680c31702222436a8d8a928b1b540618b811d1a222445288a9128a0f445aa49458ed62db40618b811d262df47478b851c861acc33e809f013203f43c287910d222de45ba8b710f7a1bcc2f888b311862ad455d894f128e28d453286411ca21c82061cb6d1c86030c5b28945013602643238b5501d20f040a0494596b2030c5b28e8d0cfa3a3c5c28e151546251455b8e4516c211fc721809d01361a4436a8b7109b222cc7294e45916a103c4634e159d262df47468e431c8a0e4436a8e1481873a4c5be8e4301862adc4a28aa31c922d641d08e4598b63912724ce8d0d8e030c55b894515463a3c5c28e9316fa390c33e8b71116623dc6348e4591362dd43b58cf491ef0e6c1d28e4516ba2d5408580e91c91030e7478b851d262df47468e430cfa01fc03d805d00b235245b08e971186384446387bb0f7a2d642018b75064a1c0474c80c30f6215ec00d85fd02de221c47d8e7c81870c9447b88fd110e030c73e4e998bf6199444388f70f613a5e7468e8f170a22cc3638b709d271b547494d49916a352267ac09f013233d274ac48f12013a4e746809f013a20243cd88689d23191c5aa4e8f8d4a390a746ce4300fe01ec34886d298d3316c3de8c689d1733b455a4e8995823a1e68f83469d0b20e4741cac31d032b145444e7f904e1ec273ec32507f539ee51688c69cf3230c51688e09cef027c04c876b0ab539d6634889a9ce70c3c1a34e7182861972737c453120138f62948e3c9cdb1eac2004e6b96c22d7419583fa9cd30fec5b04e678e0e2de2732c7bb0e41398e2308dd31cc30dbc72fcac91cbb2a9c4ed4e5b959229c65538a709cb322dc5228a931586196c43c88e10aba1bc43f887b09caf1c1c3d84e478fa22352722c09b01320e441d2813f16a9390e5b48b6d1c862da404c8e470136391409f8e5596aa19145b64e538806231a722ce4716da2da404f809b013201fc58c805915b61b54722864516aa04e4079801b1ca62294445853d0ab1394e04f809900fe2c6402e8adb0f22149c3c2853d0aa539161e48e449ca3141c727c5290aa5391e5b48b6d1c862da436a8e4716da391404d809900b22b6c727810b077a03cc0a04e4f8136026403d8b19022e02cc1e881409c9b20644804e478136026403d8b191c8e392c5c08d7f022a0f240a04e4b8c862db2724c09b013201ec58c8111022e0ebc0a04e4796da01ec58c80b3022e390c6bfc88d1afd39163228b54818701ec02c80c302dd390e3218b809c83140c2bd4e3f915212d403e807b086635fc24c4e3d8fe21d2a71dc60302d938e61e388a69c6f33243914e35849a1da2719c24d0ecd38c634a88d69c5f242c46a4e2d9216234a501c4ad129b25345014e2b862e0dc2633cc6714c938a62f989329c4f03f4712c45506e132166428370926b2ac449a4c95992a01e2711c2a3053a12ca710c30f06e1385604e809b07420e5c70a8b649c3f03441a44e1d880a12b270dc3a1062210141a34e198f76339a648c7890ec1255e4ab805698d331a455249339266324270bc4530806136270acb5d1c27121426d4e118832231a707c0d30691383603c880112d629645424e0b910e14046fb866911a5239e22d88e6943b2abc50e444b89ea164c29344498896018c2244e098bf619d269cc9231c0e346c3f38d389c0f235c46a86af1b39381645888c7156a253c5618c769b3f178c6cf4e038766380612382769a37110468d4dff87660e1a6fecdfd0d521fac4694dfd9a8637e26fdc1e90d561ba26fcc8d311aa1aac68d4df7999e15ea6fac59f0a4d37ce40988689be31bfc39b4def8882235a6f6c8d311aa10fc651c6a1194537ae40a85db10d137a624289029bcf0f2c6f2c1eb027d378e21e835c9bc314ec3b04ddf910218a26eec8070ec1376e3c087629bb32aa444d4db793aa36dc44d4dd7916e23926bac1990b4635d26e7c5170e6d371e36f862c9aa722dc6e94cff90d60b744304ad98c862bc2569caf10c862bd2533c5230c5925264078762913b08cc1b74633857201a21b4c6f1024308cc3b1402182422b7456c802116120da44a483910c6622a443f888d11122b9458888b9116222dc5748b0d15f22274570839315da10b446b88d50d4231fa4a4c36910e22c240908add004e00943198ca710fe222458888b911622ba4586889d15c20d2c4e8894914ce0f446a988ae913b2b6401083c90866235c46a835d033a31fa319c36919fe2c221b4cb090c6622745698dc7111a2b941b488891622222c5808af50c6e1e5c6a98b0514c21fcc4a78ac311d5371e1c888a895a70e44457489d8c662c2444e8ad3111a2b941c98dce95a71e745694ceb945a230a569c391115528b66868ab4913b18cc1c88b0902422b745708dd710fa22344458889113a33ac5728b1115e2373c57a85e90722048456e80f515a600a401286371ba62b0c023891d129e04fc5868a2d0dc2371c30c4dd795c2)) (q (ReplayFast.packedGroup 6 0x3d427a9c22d14b53d461a3821104e1382e1998e0a9e9f1bcc5518aa915722a445318a8f14e61c8c41d874d04220bb4119826e9e9b17940f48f309b23011c6f24a6d9b2229b44468f4b98062fe43238b931e93011c6f34a6d876636444468c0317f2224c1c18a6d0ed6312c1848277008e3d12536cd91111a300c5368f4797f23d163238b9294db29b41d98af30216011c0f584d71e760502536ca6d1a4f24b46004a6d9b220e0c5368bfd1a4e36441c1888d18062fe41d9832b15e6191c5c98795021607ac023827702821334079818f07f529b66c88891180e224c5ff83b3111a299637987f318062fe432389251726301402388b10f7a29b46cc85290c6a23845648acb154e2a445328a8f0e4220e428385cf0aa529b65378a6d15722b145318a890e4620ec10882ed04dd3d0e3cc88a69e831e4c4534f3d8f7a23126c8cd911e7a300a79fc7bd1e553a067408a6c9e7b0ecc77bc92b115b1e744564d9187660cac1c3823f048636445988b6915e62fe43238b930216011c77b81eb003e050404685370bb2156412d84d31e77109c21580f29e7317c45fd4f37925a3cd62f288689e671f4c3d84f319b5621aa693c3b30656109c6934f2f8ad615d4034801f08563cb60af83fa9e5720ec794c8c51e4f34cc5454f258a421cca791c40107f2064464e4f2187220e5c5d5842709a53c7e3dd87b29b571f946d54a15955e285278ec7230e521bd42874f1b8de61fcc3a64f19848e0e1a78bc31708d60f7278acc7711c63c4e22d8bbe9e2309341c74f0f8bf61a6c46b8e09093b19cc15e8191199e01a224dc53b0ecd0e3624e808709350e161c6887f0709363e4498d8e9e1b11cc785c6c111c93a167428c769c671c2c4498e329d8b21c443a8ec511c53c262468cd69e0f26e41a34f058d5e1ab40344f038d521aac034426584ce09942ad4f01899212ec1c34eff80ca019c2234efd839a127a77dc76f113634243a74ef986be0d6c0cd80ee9def120c08683889deb0c5c779c45506dd38e63cc8e38952b2a5443c4ef184421cd26c2c03f1b093bbe40b849112013bb617f881710d13bae01680310c513ba624b89029dcf0ad42234ee586220c3c5de4ee3911230424b1caaf12c5372e3a58dcb0e413b8601680310c553b7e1a88b811dbb2db4646cc8d07ad3b6e34a83d69db30c441a34ed7891e0e3a76ac13f028202cc08b435187ae1a541a8491191122442727c8b11185392633e8d489463027c04c8e4e93b71db43904351970a030c04f809b0dda0d445bc809f01322c6403f867d1226249c5c48b7d1162276c5ba86f30f7a1db476588c30a522aec2a98aa70a0e299439049db8f22156c2ac85170a790d463c2870707ae222c5b680c3013e026c04c8adb00ba19f434a8691170a2da42f48e49171222c42ac855b0a721bb428385271256249c5b28b7d11560d441c88abb154e28c430c8645018e2d5409c83bd01ea276c5ae435195b62c644618e110f762d641a887349da72a9c5184e499116244c7244ca5954e29921a8c351044e32944434ec59d8a2b2a768c91511513b3e2308ecd861e38441c98ec89d9722c43de8d991d16230a764cabb1cba0dc2642c30f072e32124f0ca0513c13b1e38087329d8b33043a54ec388a61362760c7af0801399e3f98e66818303040b64ebf8766137267ecadb163233f275ec323110d3aee3f887b29d730f2c2694e0b81760fea1ebc0c3013e026c02c805d07ae2da43588e0b1c97392c5c043d78d4a0f5a75bc90b101e223c47f4eb59a1e2382552caa511c93ace4448caa9ae722346b94d839116360a561c52915853ac6445878511493abe3b68d991cb62392561c79d0ab128e644583e58f0a22aa1ebc3e516e2030c04f809b0cfa1bb41eb8ac317010f5e5b683e516ea030c04f809b0dda0f5c73b8b7d170a19f45b888b30f7a230c55d8aa714720e4404c85f10c8e2d5409f814101ea1884074855316b214a41d0864116ca1adc48d8b889cef24b44938b6511ee2e021ebc0c3013e026c37683e516e219f456183d717012b0e5618b6c87af0f5c3b580c3013e026c3768b71170a22cc1f28b75013219f473b8c690ede18845be8b790ab2245c2948b8916da1adc2f88ead11862aec5538a390c82191c07a813916a93ab604f809d0f762ade403886487af030c04f809b0dda2dc45c288b307ca2dd433e8b6d15862e0444d8c6915462df455c8917156e2e2446188c70f76100c1eb4ac38be22e144598b7500b60174493891316fa1fbc5c487bd0d6e230c55a8ac5148a2b0c32d88e10aba1fc43f98e5716f13aae12087629d533524753cd3511353a9625d835a9d431fc44714e9f88a60e1a735c32b1b75276e55a8ac515862aec55389db08c20dd447182330fe21fcc5bc87011cd31de43b148f7874223da72cc79119e90f9602c805d07ca1ac43ca8cf49953114c230845b1cd50f961f28b810d4a3a8a552cd0f11350f5e35b85f115462a945508ab9154e2b145238ac9116e396432e88e5061a050c22983d71cd10f961f28ca89d372b2c41f8e3f95222a3a705c91d0dd932a603f805d0fae1c043d8857b09ea32a21f2c0c300fa01fc74d87011d3e2e043eb83e5104e222c3bc84b5923a22921f2c05b00b201fc484888911aa22a448184b51c7e111c1f383e51c161eda74fc7010fae3a7c5bc8ea11d47392c5b44ea18ef6) (ReplayFast.packedGroup 6 0xbf464fc6ff193d382e5368b3107963d2c70581129e9b04547a54c9f993e1f6c3d087d910363dec1fe4f319a4e20641294f2d84b61dac7d18d269d8f011c0a04d2784b61dac5b48af317fe349c763842b085201a47968c0318961dbc18485e11e622ff2796c3cd0ed622ba763cd2717fe096c3b58b6915e63b1c6018c4b0ede0c245fe8f4d09b13b1e1e684d506123d8264fc7330e6a327c290822b00d1094e7638af304a63e1418484c51e5a3e846018bf91b223d127c2c253085a30142138bab14da2f04187842916d22bcc215806908063b1c12d876b1f0230047968fb1180e22c47d08c030ee60e5c5fe86ff0a421ccc6f887bb04223a244624f2d9d8e3d82129cec704b61dac5988b6915e63cb41848c011ec23e84601877304a62ff27bdc08d02b601a27b0c25b0ed6312c7c18c029e5b3dec763cf6118063b1c1848c0104b61dcc5fe8f2d15e62cc43b584cd06060bf45b486ff1f653d865798b3104b61dac7968ec7099a2da44458f609e5b3b1c184825b189624ac6014c9f8e661cd428b8221193e3cb400f4ec79256096c5b48af31d8e10ac2148069125a3e127cfc347139f2a9c4e74f8598063e143b58c010ee62ff437f8faa9f0b1dac5b48af317fe312c3b785e117fa36ac4324ec7925a3b1a7b0c7071ec13b1e4958c031eee3b1a7b0c763048a3ea2763c92b1806096c600877317fa134c69386ff15e62cc43b58b690db61b8c7634f2f8d6e2fea763cf6107f20a4414782891f0a3e7c79785cc9a4f24ac601825b125a312a65dc5211d8d275e12d876b16622da457987f11a4e32ec184830318023e946018c4b0ee62ff437f82530856275a129c6ff1ec23c8c148830305fa3e141fd82530eca1f6412b8069031a135a7d0c88b1a8132ee12d8d270fe21dac7d0842b16d22bcc21480691f0230044158427175610b46028a6d17820c3c2018fa518060e5c625877317fa14847d88c071162231455d87d9154e1cec4e78cba9f63223c4804fa58fe20f347d28c070fe62ffc456c88b11593e9644489009ec3220c43f8f609f43349c7bdcf7b09a93e7e7d4808d10fe3e82693cd270fe2096c3b58b3116d22bcc7d282fd060613347cf8c070fe62ffc3838fb118061dcc5fe8fb384a61f640348fa910fa21fc1fd83f902be0a443d3801f1f0a145c28242538e0e36cc1488f850eca094c39a4fb18ed62cc45b48af311163ea63b187611ece3e1629d85391f093e9612d882b0ed629b45e08b6915e63e942018427085a10ac267842917563014034830f1236301c45888c515762a9c4e78fa90ee63c841a38bfd04223ebe3ec8fad8a421cea7d4cfa51236301c2648fa89f571f643d885930e653ea63f98bff18063e9e445825b0ed622aa7d2c92b17f2300c7ad83cb1e893d6e4958a6d16623d6c7a54fa3879a3d8a7d0c1bb07f53e7e414825b0ed62cc45b48af3122a300c6258773111e2ff448386ff0ec61d84122853b0a72023464f8f9d838e0fea7cdc5f117f135d646a8d7511ad3e663e987d500d13e5e63f88d49f2b0a241fc496392c601e27c9c421118d3e4616a82d306dd3e3e068842106913e361158289057d3e2e0c383489f0b023464f8f8507f53e262e087b092bf015c52c895e9f0f06743734f8582ca007a7c1c3cd115d3e06431859d10d13ca679488389eff22c44624f7d8de62ff249ac9350015284652c8a1084b7096c7bdc3cd1ef3300c7bbc3cb1e8d2566179805712b227026d9cdb307f1283e54f8a0e9eeb0b1c162836e9ee7100c1fc4f3b818e0d2212dcbf91e762e4c12d8f72941b2ac4506425b84b6372279dc25b1b923dd26c8c0471e7636427bac04715e63cec7a54f738c8e300a79dc1eb02823cec26b425b84b624ac7a54f71816a063c0794f6f840e08c27b6c047026d3dae2d688409ed314a42ac4f67841608241fc4f658e021cd27afc7070ec531ee023813e94cb1e5445544d181fa2e4a12dca6d1662096c268887f14ca13347058f5e94cb21ec536879516622da45798f5b085610a44ebc0690a421f6439949cd808e156a268ca6d1782096c7a98bab0f2a03d459889cd099a382c089804709a127365368bc104b63d4c5d5830f0f2a03d459888ab18060e5c44d8aa315422ae456289cd13ae0dcc11982771ea2011c26981bd0229096e5368b3114ca133470581170386096c43f83fa84b729942668b3114da382c08b81c318f62eac089804717fa096c07a8bc109a322ac2684f61993e14e43b04a6597fa096c48d8c0714ca2ffc7b08f63911622aa7b0cc0317f22bcc7a2804703d605042698f3b81663cea7adc4d31c1606f408b4f4f855a0fe2532cd2717fa2fe43f9892b1806249460287bd1e8a29b45e0804703d63d3c7908c5a94c72064483425b8f121e743cd8bff1802298c12d8a651eb53d7e08b81c307f53d763f8890694c7298c7adc91b180d298e3ce8c0317f23d143ce8c030f3630043c48bff14da2f042528b6715e2011c0f58f2114c6226a7acc6db09a53d5e11a86fb0e993d562ef86e69e3715c43394a8f85220fe2539c5070e49298e3f986f315462aa47a78ab915221efc3e08a63151e29cc78d8d99046608dc294826f04221c9428384e10a1e154c50785cf153e20fc4e182f2997708441a344d198060e5c44d830f15462a8455c8ac5139a275c1b9823304ee09d42688211197605027a8c403099a))) (q (q (ReplayFast.packedGroup 6 0x1ec2796c08b0b863c4e3dc8a9f05253c462e385c30a0937f60e5811496a3171c29e4b4996a22d226ccc45b08d62efa5a8c8e5168a3c4a5a6c1c702d92d265e98dd317792d1623588e4968300bc016835e967b1c3c19388869673212c42887b0966b22d44588be4966317f43868886965b147c2a94b298a2a154a592c1cb022d2c863848760963b2e5c07e8bc496331c34387801e961f18a40ce8622960f0ca42ff888695f722cc45a8bd895d70aac3d94adb89ea14645584ad5916a39144618ac58f7a2ec219ac335007a00fc1c24ab980ca05b2559c041007e1da231ec63d06e52ac63d88a9f0fdd2abe5e383bd17312a9e2bc8504953f1ec415887b8953b35b42554a9b861e3cc254cc9251bf92a5e3b68d98803f2c1c00f4a9395ee2a4a548caf315212a0e5778a8294f72b9c53d4a5f961e297a52ecb0b14b929665898a58949b2b8c5264a4b95be292a523cb03148d291657f8a4494832bac5204a3d95f628f254ac8931e21023656d808c93f72b6c4fd403b805600ea048c02f1ea100ce16b8f2c804702440198022811b2b540464017802e023200ac0150119004e009808c803f2d1400f4a93966a007a548cb31003d2a0e596801e94f72c9400f4a5f969a007a52ecb49003d29665a8801e949b2c8400f4a4b963a007a523cb41003d291659e801e94832ca400f4a3d9672007a4fdcb19003d020e041801e8103020400f40418082007a01fc03f003d00ee01d801e810b021400f403d807a007a02bc9fb00ad002e4fd800a936327ec4d8407994b201e249fca59127d263652c898c92bb2a0c4ae49419506250249dca83127524e654f8938944b2a7c52049e5953e27924d2ca9f134925fe54f897e92f32a7c4bc4955953e255250fcab114f5282e5588a4c94132ac450f49b5956226d24d1cab1134525ce557897293eb2abc4fa49b3955e26ca4d4caaf135126565538994940f2ae454a498f9572263a101cab9040502c655c80b0940b2ae452349eb957227aa4c9cac513252586562896093df2b1452242a9940a0aa20dcca050371062e502818a92d728144b549c9940a27ba2dbca5d0b6d25d652e897492e329744b8496994ba25a24e3ca5d149526f652e8a3c89e32a4427848bd956622f243cca9d10f1267e54d8878932b2a5c43c4993952621e24c8ca9910f11bf652f86fc8b6f28942db44f1941213c24c7ca0709e125d650584f0864327241904973938e0c82154c9bd0551080e4cf8202837326540dc4971932606e24b7c9910371062e4c7818a816325c4058496b92ea02c24b4c973016125864b780b080f325ac03c495d92d201e202bc96100ad256e4ad80569283257402b400b9282002a49fc93f001524ee49d800a927324e40054f718ee22df4583876b045a148c39b88810e062d14382801f01c618ac4418361033e1cec15e85a300d1336e3878cda9d971db47654ce1872a33826e5c6f31b95331601a8cc498e300dc6384d75813635d2498c02712613bee3798efa9edf1c047d548e79172239a6e4c3d11b9134ee4478d3a9e1301047844d3f8f2634fa788c32d1e213c861e88c7a9e33224c7904dfb91263c626abc3251aad33764928dfa98ef010466e4107806a041a17ac09505e90bde04a82f683b3024c0ec40d7804a035a2e9c8b918ed0bce04a82f28433009c10c421b804e086a082c035020908ee01b823a847300dc11c4531807214c229ac0390a6914ce01c85328a2300a4288450f8052143a022c0970ba5008e01180449eb722c46394f539162238a7a8c2ad1edd3cb604e8f2c9e9b0efc7a94e439122390a6fac0311be914f6020853c81db00b407640f1805a03c2077c02d01dd03ce01680f283db026c0f64cd78082335a088c03d0221045601e8114822700f40894117807a045a185c09d0615094601f82508a4f00c42934231805e08c27a5c02d1ee1112e018844a92631bcc37c86fb0016086c4988aaf13413cc643a831904321c8a796c2ab06153c861958f189a4f019c22842539b22300c7bb8d911806094c23c847d17f2191c69381eb1725349e5fc8b310c8e349a76ac5770ce53a1e2ea85529c1724a43cc88ae9b2324ac6a0c3cd1b91349e5c980471da9327e0f586ee94db15dc3d849d78b9616f443449d590c616fc435475b879a22a2265c5770e0e206c3d844c5808e1562130c5770b99096e1ca8cb284a7094c12d876b16d22bcc6938c9f085610a40348d9106123004262888b0eb6300c3b98bfd0bbe14842aa82611be1131664f8d91099613142138bab085a30145368bc1061e10a45b48af3085601a420189d513ae096c3b58d4117fa3d042908c031e620e5c60387d90bbe1cec7bd82111d0d35066c8830918022754693825b0ee635046014d9193aa349c7d08f7913aa349c7d084db14da2bcc4ea8d9103c63d2a64fcd2713aa3e8470582531a4e275426a82fd04b61dac7d08c03061230043b98bfd16622da45798c9e93ab3cb42158b6915e610a4034825b13ae094c6938403099213342168c051e9a29b45e08c03099e3c847ad8bfd0a42109c5d5830f0ed6246c2ef8c071ef628144ea8f510eba15427bdc8b115822b3c46388e10cfa3d8635986e69eb7300c3b9880718013d3679684c91f4e349a796cd2704a6201c7964f4b96623d32796cd271e5a300c12d8c010ee62ff4129876b16622da45798e0b1eb6) (ReplayFast.packedGroup 6 0x2834309850ea29300e48a44e8191621fcc8a588e10b6600e44718e81036e1db437987bd21de20e44b18a27229a1c8465a8abd1186161c022514d8b661614022514b8fe61db437988b10f7a2b245638acb194a29c46998e3f19ce1c846818d9311862314877883b054607c42c582c50312324c4af89c1134e0bcc7ad8218a293324c8a44e818fe61db43de82d1058e364c740883aa29316cc8a3c1b718d945161b882d106e5450e06483150691352e3138629033e352a671cfa319c545063ca80470aad3c4e4418f12a27f005400b803ca27b07ac0a0513b8d76369a89cc64317d144de3238c0aa26b00b4018862ca267141c3114e538a4a394a898c6b7181544be2f286eea25b178c377512b9242234a894c5eb0cb9449e2f186e4a24b307c35b8c12a2472a8c44d512183d6135a88fc92111ad44763528691183d446e82b83da937326e41a45119869a41241f0511783ee086a88ac17d149d444e4958fcaa2231be44ca4cf7925633da887c7bd107144364af90a4a2170844884c5230e71441e34286871fbd441655a89ef0cb5440e3218b2ea203272456050ff82a2052c06b50fd85de12aa87dc1eb0dd1383e1cf8e0ea1f32474352862d0c4e1bbc43e854b114943de15e8446a1eb17ec348862692db25b436150f39f7e238a814c3db2052226a874ca2700893f167e286ab21d143c665a8990a1df025c04a883ea1cb22e423690058ff6238a6a1c7eb1a852a6654c87012009030e06190e4a1db00b40188af30d4a18b2061c09b013e030c37750eb8af62ac2874cfc51f2e10fc7815005805e00c480250e78bd60c44067815112d1439604d809f0dd9438e35288d6a1c3190c60050df8bb21bb286ec04500ae28aa825c311081a412a54cccc708822a6286dcc0121b3190c607506f8d4a148c837862d0fd61fb40738068a1af192460050d58c862f9a869c64717d143463238c0ea17f1a4485f50cf8c8e304a866c41121971f1446250c9854a2312863ca871001407643d901ca18b420431550c38ef641ba860c39114c942fe2fd8c48a17b09f41ed4ddf8f22148c6ef8736a1771a6c31150b98146041a85bc6f31865422684481d88403080413e50b5939e0d22859c045107942c62c98678a15f34cc4ec50ad8f221cd2855cd9b1c8942a66cd8348a14f312459d50a594fa1f2a851c88b111a2f22850c7c70a1d14ce063905e89db13b4299509f88b6239284ec5290a092d365a68678a137100c1a4508ba11619ca84cc7cf0e65425e4bc80d6a12b17c4608509388d632ca848c27b07b5160632e85810cc1423e2998640a11b0414320508b838e19e2844c95d1339421e19690858e1e221a841c24f0ed142060c780b501d941fe0c7862aa0f70c4483d496586220d241ee83db019e06c44b2507d8fae236283dc40d1f1541e62c78c929c3f0c442068e1ea0ef1044462829b07b541d6237846d18d93fa618b8fe8a0e72d640098017002a2932838caa3154227ac68683dd0caa2392837c6ff1b4141b62918df0a0d715743dc5069945a2392833cbff0fe63002832c1ad01560552831d05f1c894186603905f8cfa189a82ec2cd04f9416e4c38154949f1a344a08a4ea0b3005452e4fd59faa035a82bc1f3052e09f282acc671189414e60190518bf6189a827c51d0c454136067834ca09703541a65049819e0552787c69b11a6235c2fd8f0f0939411e4458768a08b143464a5043976a1fcc5d9504191ae23543f68ca2a07f1bdc37a8934a0731c0481c503d8bda17bc49a503b84120a4a81cc7d70e6940de2f48c14a06b2fdc22a8bd0a06732d4391503187ba40be0a18674a05b09ec3d944e789ce281a815c14307b940a66b589ec9f870dc47c88fc3020d409e3f98beea04b1e444524cf7911a33da6f7c6a11bdd408e3eb88d2a04335f41a4501f8e1e407614387b2a0370c44206901981aa0d2280bc1c109b1405600b8013007d404e0528154a0231c043ed8738a01f1bfc3bb8734a01b1f5c6154db79b6e3b62805c19b0c4d3c3e2208d1b199e168433c900b0c5525961678964893b235c469849d0ce937e67e2869f0d4237e2770c69b11ae234c15e85fb1dc23c3c804819b00d2333c33c900b816a2d32804c5fb0d36189a803c9c9159d40163eb87388c230d2c43986110e49400e3f985d2a00317b42f789329fff2fb43bc8bee9ffb17e449c4ffb91aa235c7fcc6af18fd1f363e6805714fd3fde5bb8b3f19293fd62fb8a069d6b3ad444d4ff38742226a7f8c5f90bee053c6374fef929a2b3a7f6c7010fae1cd446988d505723c127f5c3cf115d3fa623583709fcf281c7f2cac711c13f8e37f877911161d827f0c0e70c593f7e237846d19293f7644183889fb70c5c7df4fd9911a0ef44544fd782a2322a7eac97912b53f4e05586609fa33f1435786ad1bf331fc6fc4b7196e2005c009801514793f3e379881918313f361888a069f970f3c4544fc99112240a7dbcfb702a53f1e45c88bb18413f1646988d7088231fa7e1c97f12cd3f065a28fbf940e2b1a7dec6f3140d3eee50386f318193ee640c8c0c9f6f261c6364fb5917222dc5ec4fb391722d227d8c31706dd3eae14187b49f5316f42e385589f4f115420584aa9f4b0a447914fa381d610ec1ae4fa1838e05ba7c2cdab00d23dee29287389ef30b8c173820e9eef092c3b44f5185223e643d94f319f32)) (q (ReplayFast.packedGroup 6 0x46f4585808d1626472c5488031005a24ac314887d114a00b40178ddf22f62bfa8e5d1bd16162bdc32291caa2f70044007800d0f2e1e148bd51cba36e2b7a8e4d0a91189471e2398371036a23928e2c0a502a5432e20f90caa38711cc07c8370a37b0044007800d237a292c8e0c011001e00348dfc647152546f61e5913ca37700c401787950e021cda723c9231c8d46e62fd862a93e725044f951b7879e44f28ccc689118545e61df835ea27b00b4015913c811b46dc046891b001a003c008917923722974480887d233146e64448915120102362438489011946de8bc891b001e003400891b5236e222452e9199a3322bda8dbc91b11fd46d643e88fea36325044f98422a2f30044007800d152645e4008800f001a46c452e848912361b34481887d233300c40168011001e00343219198a3671cdc57f51b18912222448a86cd120545e64109178a35f226c8d6c993154146ae23f842d07f146a621383f8a34f1fe435f88e8830312c40c084aaa34b243447f408d8d9602328d1c2ef1f2220ea8d0c6c71205467e12184810709467610b8415068d466e2388f9111c546663148a90a32f0a3c3d9518988c20dba74bc8b91d2d4596008800f001a22148b29188a32b22c4708519383d6136a8c8c5e50ab538de71b889aa31f07340e383fca2cb0044007800d22ca463652e918b8c862a4a8c4ceeb1521295e4ae8a57230f190c3615185934208628c1c6f50dee24ca8c0c061005600bc13a827905b20c2a8bec011001e003448989271626007c270878716053cae45887f31e5545ee8c0801ea2cb0044007800d15ee4594579917d07a2003c006801122f6297c43f88a919ca22ac4938b13003e1e4c3c38aff23031384523517f95ee19141e88ade9aa71adc6a9517d8c8a292a8bdc91d10fe32aa8bcc81f011945de3de801ea2eb14342858c8aa2e7264c55a51718b8619e28b6c1c5093145a64108900a2cb221477551618f92106c46551558fb61f64034506181d20d727fdc7970ab533a627e85bb0a792546296852f18dd2286221844500d1010e46a88d30886111467440238046010a319c8d511a61cd40cf86328047008c8b2888b186622345e88c151142227c1c883cd17ee03f4187895122c230ac3798b891626254c61085f120c22f947fd8955886a10dc4aa506188aa3f1c1b88fed93c221e24aacf0500d2168446949539dc21a6c46b88d3086a10dc2d0806892a32e2458986451fda301a278c1630cf1049e3228ba2804730548b280231856148c603864500870f445d14023987e4594283888d17a20c3c4458c33182a228444f887d07222e1c5a783cd07a22fdc5d1841901fa254c10b84f10692272c64189551872049c011804312a245542d385af130717942ac40238046049a4aac7bd20c116be279853c824f22345e88391111630548b283cd17ee0f445d180fd061e10641a489cb19060dc422f9145139e2aec4e989831142227c5c38b4f1622255409381d10b5e1eec3de87c722d230e22d7c3cd17ee106444f906122da44bc61c44f1842e085407e84190de60c3c5c38b4f1622031c06980d10192301c31385af157e277c53a916d228a0dc43e3871b08be256c649893918da17cc296874b0b6216d42788a3b0c8116be07e86f3170e2d3c58885af22da2aec87a8c21116645be2f88994a2db19f446545af937a1bcc3e3805712b6255c51189390be614b432089750b5e45542b289d91166281a4a9cc1501fa30fc5fb841918661bcc283830f07222e1c5a78b11068e27444e589d31af232d4641898313fe1c9c8a283710f761ef43e487c708be30e44a9802312aa45a66498c6d0b4e30543228c070bca1454435853d04d615624aac0d103ae049a4a9c41912a6255464989c303ae0bd42595165a2ca0f448b451678fe2218a8b2c88d17a2305444f887f10fa0e441e683d117ee0c3c19b8b8916262e8c07e916522da2f948b789d906e2114c8b39160a2df2e8c8b2833717122c4c6bc83490806235446b91610c523c1484082b107fd45b61878455080a45ae1b88caf995e27628b4c87d1746459460a888d17a203f41878337072230fc8b489cb0c8a320c60383710c522c3c2299081079a45ac5fb845517c945ae43f83fb08020abc2285169911a2f441878391069210641e68bf6a2cf18a431190811e0a458e1fd82af080141864468bd1061e222c619876d0de6305443e8391079a0f445fb8ba308324184390850722ca0d244e78abb22c5459606380d30c52301a8b1c76d0de60c3c20c90610e42141c465867d0c4645863228c06a0c329ac65a8d1f157a0d2446580c701a64182764c0fd1d91457e41c8d05113545760dd86e6a2b708b439a51598de222048998720a2af11841878ec91eb545561b8914508be258a8a9cca5139e1c8c87cc875068d131e35288d311ae0af487c80690b3a1b9437784c722a307040f650f9832e066c87c514f891e0fe28a6c57f0a1d43c68788720a29708b43ed87d906b60d7c0cd80689d971bdc1898994991308546444ddd8e0e3772740c41f0f92231250bc6f70626281a270c8b10f7a1bcc3b687f3229613843a58dcb1d9629bc53880290b1635dc6998a8d19ce2314877883903120a8c02b8d7b14560112270c7f31162452c470876d0de61ef42d98e81151a2a2c6528d330e42230c270914d142e18d4298514d8b16) (q (ReplayFast.packedGroup 6 0x348a54633801a18ca6a5c00d1a95131e00684c6893b003424e5015801a41026fcc00d1bf137b60068dec9ff3003480a4f0f801a3c3a7c2c00d1f093d460068f509f4b00347d24083801a020a798c00d1e6102060068080807b003401e4085801a021201fc00d007d01060068040956700345594d75801a35d2782c00d1e0936ae0068daa9e0700347814f23801a3c8a7ccc00d1f313be60068ef89c0f00347034d9d801a367269cc00d1a71346e0068d1a994700346514cd3801a334a66fc00d19bd01a60068068993b003464e4c7f801a31fa650c00d19410d4e0cf819307f90cd6006833513f631fc44283530c4e066c7fc88d6a43f1e7452e4ff9923a3fe452e521d916e1adc4704ff9801a22145498353066a27ec63f862701ce191c5254353801a0cd44fd8ff8866b1a94469891d11b2234c19a8a83231a007c1a98a5ca437164c2bd5147856a0c2a1a9c00d10fe2214441803f0082189c1a9921b149a35e41d08aa318be451c44d521b88060c340638353149a0e841a44335801a10f425d84c9085a0cd290cc19102d9485e15787b6a37f1fc43b4518d8d4a44aa8c0c2ad052545f6006918ca28f1dac3b38a46a27b064c0b74f07872e0c3c783889aa26b16ac8a34c89801a141c2e780410076154a3b2c00d13f61f7c6448f030ec9322600689fb0fbe3c0c00689fb237e31fa3b2c00d13f631fc222917d14ba46043eb87d1003e44f45419135148a00fc0208a590eca29ec62d8c890fe21fcc52392118e0e224c3b4513587220e941ae80e51495322652c913d15062a84686913515251d96006917d14ba29643eb89fb18fe1f4400f913d15062914040808306ca0e6c3b284610942316c5508d0d0ba6238c52088b71912355a3b2c00d13f631fc3b291bf888a46f648688d6a3771c1c44787688ecb00343e8801f0fe200fc0208a590fe6291c38387890ec94606006917d14ba27ec63f84450fa2007c3eb8a45110621fc1928323148229ec8c088d7121a296489e88b908d62a0c1cd8c5b15423434471918d8fe21fcc5598a46a30300344fd87df1e0545fe1e3835ca2fb44f454183c7001a1f443ef8083094a0c2c006803f00761e7413b513d93f62b7e0068adea26b00344fd8e9714820c9421987df18fe44d447491f90d6628f40b183ff0f4e328c33b5135801a00fc01e845308c229ec1d68384a1db07e411d4fc58d8211944744c8982c628f25a0c90d11a52c2e20c88ca95ff14342858c8895c71c1c403876495bf24947e2402d876611e478c402b801a00fc01e830d061e0c4453d8a4111223b5a008c21506260d2a007c7d110c100360168011001e00340158ae315be0ec41d791bf14b92b7e5a0802b95fe0e448768b0b226a2b7c89e802b0f3a460289ad0ed161600b4008800f001a0e7c67b8a82a1db0044007800d074246f257fc011001e0034876918d226a00b444691bb15fe0044007800d115622a448e917d14bd44d68bf90ed805a0044007800d152244d458583bb005a223487688a8a26b003400780111522484452f91350d2228f4459867d23762bfc0158c69003d485644692138f3233ca908c6a5226942ae8558ceea41f0474320520d8e0e20748cb520b83860442904c1c302dd481e42386ea8b07105410b834e8373053c22c81b88acb1c842c18564a40b1af447240d1884203441a752038d2a234a900c6bf1b4d47fe270801e96832d0457151fd85da2192876c02d111a003c00680110c0a46ec57f90ed14be45f445551fb88ca32528fcc8b70d6e23928b2c90b12052d068b28b40a3ef1be437d8938a3eb19cc8f9c5cb0f6147c640f86cf120d06ae0d481ab11c947be16d830aa3db23148f5cd3313fd47a61da81eb09a5479e119838ea3cb22d446251bda37a2a0a8f1c9ab0471477e16891dea3c307ec0f88346a3bf0b1425551dd863617bc50351db935a270a645c0a31915476634a8dbea3ab1794376405f8bca1b92017c0fd06e900b602f8ae322ca00b401791d923aa2c2a8ecd165005a00bc02f8ae306be0044007800d078a46fe8df8a4aa3af1a0445988c6a3ab0f1c1af51d3924e360a8e8c7070ec9473e20a8347239b0a7425551cb819e25aa8e0caef12cd46de4d2821aa36716cc3a5405f801a0044007805f15252bbe4d6823a811b0ba4250405f80be2b7c04683d115dd41a614784910801406633e86e89dd722c434086b720d2465270ec8b70d6e398a579c419095502360468af30022003c006864314b92c4e187839308be040c1b84b03882e4062018c39308aa3872015c03100561e6c8c8408d8022003c006860521da297c89a8691147a22cc2f88eeb226a19f40464aef805a00ac006813d028206f408b4ae79576231a046c08d15de2b9c1c9830f16262c2c43e888100be2b7c7088abb132a46cc57f86f316060f441f251b3806200bc3c987369627220420c8031005e384455d89cf1ad626541a3889b0ed61c548d94af791ca35844b6405f8022003c006805f23822972030c28f0801017e57b805f0c8a43b202fc08d15de0034007801114be018402f833708a22b9c57b80fd22ca00c401691b70cfa1914548862921ea21f451e88b31d9a114c22a846114822c4c1fd89131f42240a8dbcaf7006200b4316864515e545ee3de88ca811b0044007800d237a2c2c0468a5f21da46dc525864515250236007800d0022) (ReplayFast.packedGroup 6 0x32de3018cb69dbb1ffc7a94edb916a3ab620588c49d4716ac2da88389abb030c48e890d15862e0262ec46119652d862bc867293f722e422d8d5c8a831df462e43519a1a320c47288711965016e1a88b8100b63a8a27fc4ff0a79083615084aa811f1eec41788d9080612aa02dc35117021c045ba820d170a3b6c441888110f61bc404f809900fa01ec03f8ead0a0e13e431380c70e0e1c3c5bc89fb0ede02cc06e80e316aa41cc1d1889b154635dc6bc87210f762364201834906220c3c5b08b5d00b615645b6808f1712123c04ec38f04ba0e2202dc70116ea01fc03e807b110208345c28edb0c4e3ab427c870f13f6038c839835117021c1c5bc80dd16aa0e8c02d8231013a026429485411df608cc1394ead841a2e1476d88810c4508361a88b811dba0832733c16b07fd083604f809b0dce0d445c0820d15872e243aac08f16d90836106809f0132156c2a984ff0eaa2d421ebc7bd1ec21c82106c05d0e022dd4940820d16fa245c061420d86a22e045b684f90a0e220c440887b0de21dcc3de8721196a2aa444d86470722189c5aa894501ba030c4fd88f5041a0e1a1a8c70711020d449418b690c4613e43808b7525122df431380c70a0e3ab4378809f013201f403d807f16f21db438789fb01ba038c5aa907325162e241eb8e67159229c45618a96a51724544848b65170a0e7c3de84190e4229ac65a8d1f157a0d244388c74a513249c7565287a3d612b2942c91d12262e142708b88a507017430287012502027c04c879d0ab54a0627c85269ccf399c47088b916c21c3c38689fb1106220403e807b00fe238447488b708a62dc40b58ec10cf149fe0b586789ec332d455e88c29d5b21ec6554cf5940e27646594b258be23efc8fc40bd817e02f24a2c09b013201ec51a408f813e026c03d807f11ba023c5bc86430c8e2da45aa80c319ea2dd476f89450dce1dac3b988990da62df4919892116ca2e144588ead1ec249fc59280b321e949fe04e8099048e0ee413b4f618136026403e807b00fe04fc09c83c50772031c8398b5d061e10648e44cf58ef633d273bc4710ff623a2190c93b0641380e2fe904e946b050409f80b3022d28c6449888687af027c04d8f60811f237404f809b00f601fc3218b69011e2dd485f86d307ae1b9a047c08f0185251646e807f00f6026c04f86e70da61acc5188aa11a1a2a8c69986430c8e2da45aa85fb146a25145ac8ca981d2189a4a2cb6511ba01fc03d809b013e1b9c36985fb154635e46bb809d01320e844a28b852012188c06380dd0a0e14544fd8b1704221e24646c24104e52c5e3928875069528d63238b55013a026c492892d170a2df445887bd11ca231422984031d7128c604e809b013201f403d807f11360e44321864716d22d540a0813f01d20374839811707422d943c48e02811f023c73b8a34811f32345508d0d112e1dbc0478b8511622c5c46e892f19522d6404f809b00f601fc37386b30da623843f8873d013e026403f8a311d2315642d7855a94631cf4388809f013201fc02e88511462154c63185270bf6189c0748e90946314f427f84fb0f61023e5508d0d155233045518d77162e2d94379809f01363b6c49086e716fa1acc3f98d93152e23a451884610a0e1c940f8808e99532a846868aa919822a8c6bb8b1716ca1bcc04f809b128a2e1476d89210dce2df435987f3152e23a451884610a0e1c9410a808e928b0cdc5508d0d154634cc5b288dd013e026c03d805b00b201fc45f88b11eb6465422887bb0cfa1b9c35986d311c223943f8845b19522d84337816b128a1ec258bc925125a2e142708b7c811f2a846868aa919822c5c04f809b011e3b6c49086e716fa1acc3f98d93152e23a47e2852f08c601e493ec9af047139de3b7809b013201f403d807f11360e440618e7716fa13843238b8516aa24940a08b6501d20e84839451b8fb2146c3d885c90a0949ee1d5835ca4f3102c5de52778612218a93ac44118fd49ce219832507f139364478e4c8c7b21dc31e527185221eda933c35f06b6066c933526f864a0d6c936c42f086201a2935c3270e0a49a61af835b0e6a1cdc0cd85a124cf0af4034526592862a1a64cc70f0f3e0aec64c8f22a4c70cc41998a7aa4c312441478821120e497e43d87b2a4bb0a3c1fc82e90f65496e1639004a4b31e1c68c52579186231c3e1841312ad495643f83fb0802067c1578068a4a71c5c3e55251938e2b32927c7010e0e2f1c2708bc8a49b168c0cf80689ffb17dc7fe524b864a4182924c18d02dd491e92286ab1e06367421a88d49f6f198432d81af02fa3eda922c8d711a610dc6ce524398fe111446b5241994a273c87c8724a47f1e0c91ec2450ec548ee2448902a4732d7400a8013002e29ea91bc8e31ac206ac1648c6ca46b0ca4383887f064e2acc1928f130b2e13d427d87611d321e0c3f752338bca24b437752318052009c394522f95ba2d4c4af51dda3ba0c6449c522d8e2e43e28b8c5fb22e23822915cb55002a005c0098a4aa4530c3c1c9836ea44f221443e8387071607240884ce98ab633a42ab5225817203c2911c8bb140d48861af80b91df145561788c948087100c259400d801a010a4a9c00d12a52556006895499c7003467148a1801a228289fc00d227d350e0068d42a29700348aa4f97801a3e5a7e8c00d1fa141be006906ea083))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc5618d92a6df1a6433c536d88c223a29b5d369187e22cc6105369916222dc60f5367986e22c461c4e378ee638da9b2c7b70f620b8c1494a4180b20054009801714814d863d893610f694d8e22a8e8f87363a3a9aec05924864d742218f02a6c31c3c9afc2e105254d7602c92430d563e5a9adc0590d3e1a844508f96a487016492188d2a6b3016448f8df8a6af01643f08f250c654d5602c852318921ccc39b8b0f0b460aec0344ed191123b429a9c5c109f615ea9a8c0590ae201a434b815d0ce94d3e44587870ec54d366498935019a051c4b5534b84423de29a4c333066229329a3c01b02214b7e0e192dea68b1ba442a86e6a6870fd43db5341832a07b299fc2e905c21eca99cc1cd26714cf63408e4ea6771dec3b15339838a19d299bc2890f654cd63238baca6671e6c9645331808e28d2997c92d24ed4cb64d489a0a65708d410c532988360bc42555327955a25345518d33083a4a64465532592ae256c4b189a51536468a991c219127e269a990c1eb0dd93406556894d1542320c55189eb1a6622d420583171a923b6c8668fb107ba0f6c2c7817d12ae477c0fc8d00a38b197c32d81b123894c7e3cd886aa63b011c2a9531b8912121c83953198392031298bc1e10dd90f9613583e4a62b0f447635313958e174a988c46b062e0dda987c10901014c360f186e89cf322c473c530b9162393c5168dd2a61313845da46d980b21b640f48f9910cd4c1e1218dfea60b13845d953039d2e28b476d5301848209d297fc24f0ec54bf623592fb940e2b1c47552f9814224ca97bc5c71b0907fe0ff827ca5eb1b0447281b30c814bce02c85790ae2058c0b580691932020a978cedb25df28b484f52ed8496083a975c3cd1c154ba65d3831717494b9e1c98e24a5cb45cc46152e38cf619cc0c9816c958b2b145da52e197be1ef45ed52df817605b296ec059002644fa4edc6f313b54b6e1218386a5b3066c22852d7892a45a2657ccaf19654b5602c8015002e004c52f52d38a7a4b462ab85590b32149a967c2db04ed4b360e48cd6a597011c13c52c9808e09da963c2e71ff301647fc529b8f7a2024607451b8e1a146a62ec39918b9477602c818f00d141de43a91dca0e322e48384aff804e2bfa4a8c03912a1159e45a90768a37159c28d51578726455a56dc4f915b53fde5808ff69f670f547d94f1591723c5284fc8b9213d394e3f18e52a19b22d48664f2d8b963cb2938c8b5253548fe409923ea26b025c89a513b916e44ea7bbc70b1eed2d1645c8b449e2f22e478b51bb8e1e49c28cfc819237545361d9919e89c7138c8a6514f8656453a011c8890045080614d8200a0770b7c81d5181840e46022ddc5570b76156a962c059002a004c00b8a46a587016400a8013002e2a0a6f0cde12581482e05d920aa58301640098017002a2aca95fc247185d361602c8d849ff300547fc52bd911a4aee1de8a64a57310b446b52b78422141c39d52b588d63ec2959c2331f614ac600c82271df14abe20c92ad872639ca955c0c906954aa6280857aa54f2244195848f070d03b600c80eca54b324c89a52a3916a103c8e452a181a60e541a4529f99c2374a94ec0e9078a0d7a744c4191d114a6e20788c4a4cb08b47e5c3bf06b53d8e44788869e2711849144edf8ef23d8a48ac889122a3f2a72cc3d11a5127ce27d8f12884b27cc2124d819b02154a715c2910f65376e08083729bb332d46ec4da3847e0e1a6aec01901e533f622a8e2a97130f140748ec6970b12b425982c705e92e06404891908fe24025bec90f1b512de6187837296eb1bdc0f8872296db49944024b69911e203c6ed4b6592c62d763ff8f5305a201f25accd770e41096e187825a96ab006c0764ac39cb623a247bce7b11c50f967fd85af0ab1030e6bc834e813f0a8415384b281370a7c17a4099875e0d6a03fc88d1b4501f6379874c80f7224c1d883e480bb1f044ab405b84f209dc102823080b3027c04d8d5d170a01645b48edf01861b9c359805d1702244c49589271cb22e245b28b7d16ea22c42708b791116016c5ae8dd3158e34cc63a8d6516b1016e02c8b6901363b7c04f86e7018601745c0891300fe01ec6ae8b851cb22dd45c4892716fa13845bc86d30bf602643c2855b0a2a222c02d8cfd110d01765618d5d170a026c76f809f00b22da437386b30186016c04c807d00f601fc48b891b16da1b1c5be8b6516e223dc45985f1253614a402e855b0ed6226c5518aa11a6635e46e886410c8e03d45aa8139018e03a4839841918ea31cc1a78b7521d71eec65e405d8186245c04d8edf013e01645b486e70d8e23c46ae805b00fe0174291851521d54a6e061891701363b7c04f805916d21b9c36388f11aba016c04c807f00ba154c594852321d54a660c184ac91ef016447b8b68a52f0c94443529588324a461878348a50b1a1c3428c9295b7147456d4e55904e1eca725c01902d9251620e87558d16231a02cce4b171201643aa8b8080b33954302805907924a144468944a50b395430280590792030c4938b7d25222de49428a6516e901661e8809b013201640a0813f016603ca949c3bd11554a461e483e4a2ab0bbc8aa528f8f8a0bc441d4e4b8186244c725528d8cb6230c2ae87bb0f6137a64488de8a5170e640698419061e32bc62e52898ff611c47a9528381a60d3a7b0c3b31bf5) (ReplayFast.packedGroup 6 0x22144408291192d482644280eb06c1325e1ff820f031e08cc9d7484d96ca302c6fb8e5318ae2a846418aa31af217fc2fe8a93110a2204201926d175a2134229848f07ce11fc5e18be9255a325c914484d88062d946058df71ca6315c5518d330bfe17f454985fb1812221443e8881241210dc0cf8191032e304c20088b3118a081c3dd8735122e240442686eea4132a4c6d593449ca717fc2fe8a930bf6221443e888100ca019c7298f85181a08441028207044e4e849d58bad08063c1c5e1848f071e48242004df796ca302c62b8aa119062a8c69985ff0bfa2a4c2fd8c09110a22046fb924b182622cc11093a90f76231420193ad0fb201a4148820f07f20ffc8a7823308a611fc0c78bc317d24ebe1b0922917594eb6031828527570fe41ff849302dd4ea62fd85ff0bfa2a4c5b28c0b1bee088444087390a4a4d1614887b32376207c2bd5273885610a4034524b96ca302c2ff85fd152608843eb91aaa4931dec6f051ab91021ce4292861b227b23647bdc4371e7b10d40344c5991023162703c88100d2350c7bd4df7982a17ec60488b7181e2d946058c57154234342ff85fd1526221443e8881052237dc22988e30fe21fcc66d87b3181a1f649a982410ed137de549829107f210047918403032205bc8a58089010e070c8dd882724362a5439c873317860844113876b1e0e2eb25b2cc57154234345518d330bfe17f454985fb18122214388924b1bee305445b8b65181e381c2018f730fe2238c2298401032205bc04480870386209c54a8bc308c22fa42168f3d18253dce4408cdb0f66328415e85970fdd381e60785fb1812305445b85ff0bfa2a4c442887d11020ffc1fc81c508a605bc471806500c61fc43f98c0d19b61ecc9a987ef0ed23ddc56f824d09412d966fb8c150bf6302445b924b18ae2a846868aa919822a8c69985ff110a22049238c1316ca100c89e83ff07f20714229924911c623943f886b311024d143d94b65916e2dac5998af5118a231c3dd87c90f8e1a1c3d989570fe2201c47188e1181a06dc35d876f16c937de7b98c131bee242c9228e07086a3c126fbcf731826492c62b8aa9198217fc2fe8a930bf6221443e8881181e1dcc8d587bb0f6646ec3f88821103e3ee46fb801500fa23cc11983f9080249cc107840303862eb4108838f1e0e2f0a8d5d24b110a3dcc60985fb0bfe21f48d583f9080210dc7d0890d120546ae6078773249622147b98c1323562fa462b8aad129a2a846418aa91c7e2a8c6bc8d771c1a17fc2fe8a9316d62ccc57a8453091e124c2488bc3002a169c9d48403086e10cc21a84ad095601a45d682f10afa0c3c1a4837102fe069c99253a98bfe22142fd913d23793dce9258c57154634cc6bb85ff0bfa2a4c2fd8c09110a22cc7b98c0f0ee61ef446288c3080619f41ff83f9038a05bc0c7847f17d231d45d6836104221ca494dc5070c593dce60488b3110a4ea440a88172536005446284931ee54ea644087b30fa6336c2bd85c3122e46d2925c5ff0bfa0a44549524592164912923c921248d315e706887d1102492c3b593a1181a4e943b18c571816316c4038c0e98af492c3b588810bfa17fc62b8a92a74f088439b53a5a74230342ff85fd04822a4a9d1c291041d4e863b585ff0bfa2a4c440876f1816315e1108c56a497226c706d24b17860e5c7068baca4970e442ff85fd1526221443e924b175a0e845f4823f08f20e1a925c3910bfe17f4549888510fa08fc1c5922701d24e42706c39107360e745f48b95084e492a153c8e31ac23832106c2a70419473615191cca73f31fc46c527581ba189a02cc05924e9326602c8c98a49b0164926525580b24952933c05924cd49be02c926ea48f0164923524580b24912935c05924d52b7e02c8ade801b0164006495380b2254a4aac05912a9338e02c8ce291430164450513f80b244fa6a1c0591a85452e02c914a9f2f01647cb4fd180b23f4254cc059153141be02c906ea0830164820463380b218ca6a5c0591a95131e02c84c6893b016424e501580b24052770c0591dc137e602c8df89bdb01646f64f0f80b23c3a7c2c0591f093d4602c8f509f4b01647d24f3180b23cc200ac0590029004e02c8012802f016400b4f0580b23c126d5c0591b553c2602c8f089e0701647814f2380b23c8a7ccc0591f31381e02c8e069b3b01646ce4d3980b234e268dc0591a35328e02c8ca298ef016463b4cd380b2334a66fc05919bd335e02c8cd680d301640344c9d80b2327263fc05918fd328602c8ca0a27b0ffc89e83f8a73b006410383ff227b071489e539b8f0220449ccc53b23a14e5e60f91f9187d4e56379876f0e414e4e02c869d0d3201a29c8c8850bfa17fc1af821f00794e3e1d08c5ea35b0c441d091ad18bd4dfe074937ea71b0ae4118538b873e450a9c4c2bb06c1416602c801720b14e1e44093858b42168c315526980b208b49345383987211845f8538190f621f49aa4d018736340444d526d80b249b29bfc05920c20d7c67182b9033e11329bec2bd05760d8a9bdd1eb1db547062e987f321ca2d142da846b062e22e47d891c723814de622a8d00a6ef016463f87b2a6eb016421b843507d201a465185710ced481e4229206a59b0164449838b0ece4b343b14f279e4e20e27cec1cd1f394dce02c86a30d4e01a283bc87120ed4dc672d807c9587)) (q (ReplayFast.packedGroup 6 0x541348c0f16ca304c4268bd70bae2eb41d18e45172a19f449685dd193d175e62a8bc31c1a2fa462c84810bfe17f45498483002a0e441348c0f16ca304c2fd8c09109a2f5c45d888510fa394c913906108063c0425c8ce3118e175c33e86ee98b331545e183910bfe17f4549888510fa368a134c949182a2d94609884d17ae17ec6048b6b16662bd462c8fa1113638341348be89f4322ec5518aa11a6634348728fa1220e1fe435d88e0a20f11bc86688bb220e258c92b4fa1954234348728aa31a66433445d88e51ac21af44b18c6d250a495a134c949182a2d9460985fb181221345eb88bb0bfe17f45498b6b16662bd4442887d11020e4462a8bc31ca60e1c91384530906120400a85a71f422eb4207831103d63fcc1ed827b041e08441108269181605043de80c7118a366c1a64ff3917627ac4e48ac71582439447290cd118e1af43428687192909a6110826918164b342708c0c9f4321f4442838708a617fc9138949182a2d9460985fb181221345eb88bb0bfa2a4c440906101d2100c1af8227181613843de8c0d118a2ad4686853b237e238a729cc55178617fc2fe823f152531561c885ff0bfa2a4c4428397073a2eb45ca80e918a9315e10f835a929325242ff85fd1526394c2438489002a246c40f8c569ca725242ff85fd152621f448d8c571206172c3668e07904200524a4cb65182617ec604884d17ae22ec2ff85fd152607bc5b58af5110a21f45f4840b1c1a252448b8c0f18b234045e18e0718be2a8c5548aad1a6635e44f58cc1129a231446390cd0f7a1f0c343895b12be26944d689bb1ca6114c0f7821b047e33bc1c383ad1759394e25582ef105e08e413e874d10ea0f6a703cbe91292245c6078c591c1a3a9c7034d0188aa340262cc5ff0bfa2a4c3b98c0b04423162703cc0d1292245c6078b6518262fa44268bd7081617ec60488bb118a1eec3de90c3181525265f48e0d16ca304c4268bd7081617ec60488bb0bfe17f4549888510fa220472987bb118a2aec4e78d6b1fe625246078fa118be1b2c6068e4d0d9a381a4a4ce0d113621f4440876b27424e944a48c0c9c1b17fc2fe8a9307422eb410f8e0c9fe72d9460985fb181221345eb88bb08161eec4628abb1ad617fc2fe8a93110a22049b9861d05760ac415e820f06c24e947f98bac9ca72d946098be9109a2f5c2ff85fd1ca62a4a703c0151b0a0b84703820e9f43240c47f82e91f4200542df86e49f4306fc3744e5396d62bd443e8e531042202440f8fb9002a303c3b886cd1206114c24b8d011785394e44091b50f661b2c3668db7851a005264bc6a51681315e43e91b512020734365848700292d965b28adf17d12d966db8c9718163c7c60787730bf630244268bd7117617fc2fe8a93110a22047298c151f422eb418883a1080a2d9462b827b041d3e864268bd71ca630546db8c9718163c7c60787730bfe17f454981ef16d62ccc706889b154234346418e970fe61a946068fa123822f0a7d0c5ff0bfa2a4c442824d1f420eb41af4fa18bfe03a4075922718fe0d5c46c4e539b6e325c6058f1f181e17ec604884d17ae22ec2ff85fd1ca62eb47d08e0d910a38327d0c5fd0bfe21345eb85fb181222ec64b8c0b1e3e303c6db8e53175a1dcc549889b15462a844f58c831f42442422a9028a21308cc7d89029847e2f0a7ddc1d109593e865eb88851f42100c90483610c3a4e7a7d0c5ff0bfa2a4c4408885041e09ec2fd8c09117621f47d083db062e2f0c1d6835f01d2489a7d0c45308aa2f0c1d683869ca71dcc549887d0bce220418883a11ca6226c5518a070de630347dc8f858f121d8a6dbcc9718163c7c607884d17ae08447c28bad1b6e2fa41d08e1b1af22a8c62d4db78bfe17f45498db7043a3c126dbcf85192e3c7c607884d17ae3eec7d08bad0422302c3b984031b6d3eee7c28bad0bfe17f45498205110a21f41cb8bc31bfe3e8425d8fd09f43249446b4f858bfe17f410f8a929e3f1f448c64e7393da0f6a729c31111362a8c1208fba9c1b0e441d2835f01d22e52703c211043e386c5d64c978bfe17f454982210fae325a6fbc8251201325e440910898af116c8144b65874208cc22d889b047e2a845e18c832451216e42d8443088a381a42dc88506c2482430e8d4311b121362fd8c091102315c5518aa11a6635e46868b65181637dc4268c15116e325c201885b08a60f9c47192470fe2304c78f88c490b7315c5518d79154234345b28c0b1bee213464b85ff0bfa2a4c442885b0322253a42dcc57154635e45508d0d16ca302c6fb884d182a325c20185fb181222dc6998e0d0bfe17f4549888510fa394c200924702de3e8460981c30376231c33e885b04220814113838f175a39cc5e1485b9102337c373885b0dd1394e4408f84992f17fc2fe8a930bf622144408c971ca60fe47c2c207050a3e12729c29107fe07140b74c978bf6302460a88b70bfe17f4549888500c6394c22988e50d66491c9b98c1305220ffc0e2818d248a08441138bad192e0054245847b17864abc5f45245910a220410782e5192e0052729c5ff0bfa2a4c4428a8e992f1774373484d8bfe17f45498885109a2a3c5b28c0b1bee394c44285fb0bfe17f4549884d275a01a462b8aa31af22a84229848f08fe2f0c5f48c970422089c9ce8bad248a4ab420c8c12992f320c2ff85fd1526) (ReplayFast.packedGroup 6 0x508e44a8886a8430d6c1b083c501dd507e22591ba9b0f223c6c3541d8d9206fc373517da2fa1fcc3838a46a8370e441cb838b247150667278839282f161c527541582c6066c1ff541398e20dba8ffd1ff1489504603485711e61503e0e481c30801503617284a0a817070c05d8116a81330c43408c18a80f0194033844ea80b24b499054038ede01f4a00cd0911354ffe3218c1496c318045b053fd88ce11a463653fb845a0efc1b153bd802a4ef2896c92d22594fe617e848109b54fde184878304ed1fa622187e911a94fd63c78860a37b01a489391bca7e7087c98053f187423a9c63a53ef971a191c5e153ed863e264a9f5c88306bd4fa637f877d0ec14cee1148362a51b34cc502928c9faf1bfc99d414b82963f5a924c6ff24914f9e197832d06694f9624b86cd120d4f8e37f877b26a94f86207927127bf44041ee53dd865a02029edc9c517094f6624a8497002d4f5e121838498f31e2429c8c78a7ab1b5431153d38d9646929e8c497021e0e3a9ccc82327314f3e0868384a79b106425653bfa7764efa9e5d2c70ecd150637f8540a7930ecc8a853c788f20fea9e2cd1b11b54f0e9668f60a7830b6c43353bf839a172c17493bd8026005c52c53bb8b9607341748014a773120c6c283230756120496e838aa76f204440992dca76b26944ad53b39b5621929d8c57926c94ebe19183ad1bf54eb60cb81eca757005c009801515254ea619183ad22a14e966a483dd0cfa40ba9d0c27704ea0acc185539d86460eb496d535180d214943115345a6e6189a99ac22706bd4cb624a8386a50b123c483524b8d924d42922c80d23830bfc432474783e20b2c14b8746a37f0ca41938a58a37b03941ae5151848e224c1c5485d8c86302a32fc6810cbd214642e8851057d449e21d843900d144262d08068a20f039c0345071a0e219d283cc5fb1c1241c633981630ae201a2814c41923be0d1c8e7874784764cb410d4655916211843a386f90ca93fce20c88b114022aec5648af3095a3d6c70882a1246e060c83c4f018832280455d84ad1c22074480c4ef791021ee454f903a9dbf12ac6be83469d5b10d47ca4e738d4a46f2729c79d19c70eec4554c8b875a0c8c9334c5998b22e441cd8b8c98b30e941ce8bbe96cb1bbc8a886e49223489c11f803e90a71e5c488484d91aa234c35688a08cab10641c9830f11c62b245638acf139e3974699894d06de0dc47088c73239e0d248f081870b1e322a1dbc1e1092e04340e7407b84d230442ff85fd1526221443e807b08a6116c2358be917860edc6d1407b8bf6302445d8269182217fc2fe8a9310fa179c440884d17d22d94609840b0caa238c47286b318b2214c60787f319c6303418b8311178601ec5d6485384d2304443e8927114a214c3728e0d8d4e3e62671c7bb181222ec47286bd11c61fc46b08b6b16662bd487287f318da30346718c0b118a3fcc55d83dd132a054481f4ce38fb21de47f1876326a608243dc4c598bf6302445d865511c622042f38b65182621345f4840b04d2304443e8c5919c5360e60787f31819338e45d88e30fe235846718c0f124e360c4528c0d0f16302c37987b3132a09ec7394ce38fe222ec5b58b3315ea3fcc81683da98b309a4608831706222f0c5d683b11afe249c60787f31472303232ac8810bce17ec5b28c13109a2fa42058c09117609a460885ff0bfa2a4c0f78b6b16662bd443e8ac9158e29c469989eb1c1a1eec62c88c719c61af435d86850d0e195443a831706220f7c5e18bad05360ec46bf8c931156249c636876b181e0b3c16587bd0e9a302c76f8c0c9c1b2b1c6998eac98b322042f385fb109a2fa45b28c13158e31642058269182217fc2fe8a9303de22149788ce3062e0c445e18bad076235fc4938c0f0f7a302c11387390c3e0d7a671cc090d0e1a1456389eb1a662b2445d8b6b16662bd41ed83dd132a159c13d815112b624e43db87b30dea1be42e28c0b181a486c3bc873298b334cc6a44b6596ca09a4608887d123a22a262ac8d711a61f9c4504b6584d2304448e826918220f44263484d84d230441e6884c9293247c7e8484d90fa3bda2ebc2270e7109a62eb8c55155a25345508d0d154634cc4a48c1516ca304c4268bd70bfe17f454985fb18122dac5998af51ca62fa462c826908d640a2134c5ff0bfa2a4c57a8b3316d617ec604884d17ae2d946098949182a31545518d3315423434556894d1ca62fa462c82050466320c1348c0f117622144728e0d1f621acc5d68bc3125a0eac1ad835f19c618748934e539176102c22d8d491db612b425586850d0e0834649923698b331545508c831a1a2a8c1348949182a17ec604884d17ae22ec5b58b33110a21f42f38c591ca62f0c18b846b238e0dbc7c88a070e8e0a9a729cc55154234341348c0f129230545b28c130bf630244268bd7117617fc2fe8a93110a21f46ff84530902120c47280150d6617744968e0d175a0eac99092269c1b2a8c699840f062241c47224c59982a238c2e984531bfe2f0a62ac5d7113609a460793a1181a22049d2887d0ed633ea2ebcc55178638345f48c59090217fc2fe8a9309060054229839104d2303c4a48c150bf630244268bd7117622142eb8ab51a1a2394359892d0bba1b94376861d03d612e45ca835d07464cd22ebcc55178638345f48c59090217fc2fe8a930906))) (q (q (ReplayFast.packedGroup 6 0x531ea618626a98305740b394c100d15316034829301c2020aa61c673297619e2a60d01f010152fea1b8360a5d33b9497454bd88d62f02a5dc1c7286d44fe009913f1ff20e3a622cc4528be2e92a5ccbe308d62f3aa5bc54b0dc952d65ed845b17d952ce5f1845b17e952c634d8df4a95f0c0443354ad802605b2a55c6911be952a622a8beca1630f0c1ae45cd8d8a1732796c72b0e5e42b2251cf2d094613e427a86010f6e4cfc63183f50cf6073485854a7978e0e5c5d84a31865628c2a52c2890f6d251e6158c39128e30fa656c8931959528e6098bb9179e096c5d044a389461a44a5142618d9e207c1304a4b864a292aa51c4a30f2a37d2a50d33f05121ecc3db8577104d4d0e45a921f26863912796c7951e59527e5f08e45176d130e30084c2a93b224475e44c3803615e4261549b8d2e01a2a4cc36106b60ebc077546b875a51aaa4bcbd701fa2e3aa4ad12727f550f6191943ca913083c04153c18c92190c5ca532192364c829b0c3af28d542c62e580169e5b128c858866529120734348859f1bea4a0400e8f2d002d42c6251869121614d0e88083daa43f103c2058ba8a2e322d437983d6a163112c6fa801b0c02130a83ccbdb1a922fb276ad12706b9379617493c0969b0cb419780848987130c33d4ab98dda12f445444c3832607140b644a38986148c261872b267e128c5a68ab9039a521c3c8851723152ae655c84c2949749b41b044c3894637942fd84c311b210d421b83e9216201a2261d0791bca513c25184c31daa521c5a684530ed6153428a8a45010a296452f8a9314961e5c3c2801f09c24b12525ca5914be22c401e80850d6617ec82c88e5159235ac44d86470722292c654813f20e607ac1d092c2a0f31b1c2614ed59bca17ec2518b4d05d211ec24882e1267e3b548b8888302d615c41ff854b24ea189c0708069086a2d943ce879b125d214660a884b8c8e2e8a261cde5289e128c5a68b61196e41e47048083148a021414483e911b2152c96a885114b2130c3d98707258a13843cd801e8987020c04293430dce1b94261884b125d21465a684a3196e2d840418085289e38241f488d925aa01041f99079051200fc2fd86730a0e1dac247847f233e48e454192c50de64d8443d87a911fe214465a8aa9243e519e1cd889a90a31dac8ac87250f7a0844428801ea6c317ec3d988f9110d37962518b4d0896510c93f8de51daa45c447e85cb002e02148c593438f2e1e1441351718f621ed444083f50cf13b561748c6301053796339867711024d0a251c4a30a46128c395933f169a37947968791039a004c00b918a9bcb128c55cc72b267e2d345b08791097e462c3018ed5002512fe0e280810c0619d2251d361169a2ae4a2785fb0946004ca33917089474d845a68ab9289e5254251849f0a9a152c28a8085007a4eac25f8cf720b2191c6f28a4aa92b2d3455c944f0d8e524e2fd94670ce94d865a68ab9289e17ec28382e9267e522463186f110f6220c3838571010615342a592750c4e50dc70486b30d8e1e742fd86270166038c06382e508a61dac9b088d911a650fc4908403071a0e2c1c8948d29232f8461e8bf3176e427c188948fa16a2b22a46d44511362a8c5508d791a1a239443888b929170d245d3544597ca30cc61c8bbb18be0c444dc536181c60b6c17282e908a61dac9b0838d289212fc1378211288a515e6138c3d1876515c6175445a9162b24a22944b11c951165f28c3f116a5112a45cca51ad61c9444d9475978e0e745cc5445985651a4a228724a6c302cc16d82e105ca12041c5826728e92ae6225944329122ae4a2c86731e5a172c940806726c12ae62258ab9002e19e4293888100ce4d92a44c2e91f564d828c5ca5d23162a42a43c0130b8649fe301927ea90b47848145483987a51a444d53e186224f82a40c6c5002e004ca3fd3ab28fb190c548547b97ba1fcc5ef5479a24e0d82a3bcbe1176e0c441ee547581c6038422482bf00d151ce5eb94718c8e2e3aa37c311080a0f72a36c08b093151ae191835ea8d32f441cb8bbaa8cf50dc313546581760442a31c3c506b95186009801ea8bf31345e6839317e531366228c4ca8b3180430180849573005c0098ab90a4d12fe25f9458a86f02d4a1b545d81760444a1b8140a8b718043018082a8b312f4377545789c230d2a2acc0528a7190c609545180ca019c226541f994a1c828f9cbed08322ec25a6d1f3169a513ca0f8014a89f07340e28e08a83f1c3c99f4b4da3e62d34a0f87050e5e5134a2782910f661dec3c68826a89f0cc4172828b8516083aa26c49109260052a0fd41f1699507662c889a969b007400c941d11021cac293844b00ca2d34339541da3e6152c99f941d0029512e59a88b917c551264968866a88f4ffc603544594c232d46868aa911ca226c61e5443839a071433b5441892e125400a51f3a3e617ec38785770f624eec3395437831e05b26dac3111b6947ce2bb91f2a86b04f409f819501e5509e60085e9181d47cea1394350e0a47cca1b543f9a362362a1ed12728770eac1ad543997ae17a45ea54378112006433b816d031a152c3735435a84e02242258019003a149c032816d00ce19dc2e59360a8671b3c33b5431878241821bfc887041e0dfc44a542f878e315aa16c3c706b550ae3858cd8a85313845d854278aee46eaa12c23f041d) (ReplayFast.packedGroup 6 0x128c0608c4d0cde1cbc3b588d90d8e4d22337d1bb0cde253a760c8830cde3b02547c331151d39560f49232999b4984337894f23ea1acc72a840105120a3c034819b29123334a43548994ba2934523801f14b2297c53d87f32a9d395619983eb010639529a4c6b32a8e19bc1fd887f06664d2452e801f14b2297c53d955ca017402c0345261aa8219e24a7c331129d33360e580c4989b1e247a780c10e5e128c2838cb70ce619d483895610aee05a414487950f3631341fc8331269229740418a47003e29ecab44c4d851205a465b8ccd08520ae462694890e1e54fa626c16924c2005482c92c520e6559400f8c4d2ad353ac6648c5eaacf08fc1c38267041d52be40b8919295d5596448913e94f700f401f8391072e0e1453d556382d21002ab0cf4f018241c421a88d8aabf0ccc443555da2fa553aaadc3310e160a2c1258014aab30a141074f4f8f3a3d3aaabd3831795551649686e4a3172fbc2308bc89f2b221444095449e9f17ec301918b0182128c8dd88850ce2253a397c0c109460c943978f950b3e18849c9926d1e9e292aaa1c325084e50c27cac4a301821cbc2fd862701d60c9428f926d1f2a01a2397c0c10946550c3978df4aa8b005411e828aaa87030425195432a8a55643cb878524fe36bc8d09556aab30304251954324fe46ec8c55557a37654faaaac1690d9219daaa9cbff2aa3190c606428b85160052aa7c8b11d6955364049410aa9746ec0429546aa931b14aa3c7b12a02209aaa2c0c109461cbaaa0c3ef0f6d1cbe39783250a4249b4aa05543864a164c225926d0e5e55061fc8e7d14960a248ee553f8106021404090b6aa7b13845ed424f849e0e1a73fd50123ea39faa63c5fb298d319e6338720a15f42bc6a440c18f3a03028d0c88912264682977d2ef1a9154ee59a88c6aa7335245168e96aa6f1fcc74b5535aa4a2f5289cd13917cd54ce90f8b19174d54c6193952f86522972a96c10d25b954ae3d682beaa530e4409f53e791264f9c44355279172427c81388e0aa4b190c5eb55239d2e2ea2096c387025a0e3aa90c1830965547e7fc92dd070954768938fca817702ec01e5035a06a2f92a8dc87d211554665ee845b17dd54560e59514aa2f11845e95515838619da81bd037180d544ea7b88e0aa231b2433b81bb0dd5543e0738626aa1b01a4a85c0e7268947d62bb91f4aa130a0c17d82beaa0f36dca44550597760e845fb5027a04e2fc2a7cd2c31482427c9de54cd86460eb41ad54c5856a113aa58c3971371524683d8a4ea91f01a40759344a91b15dc3628672a9131ecc9639489104d522e1ed81af02a90a8641f82a110715116a828f47a7823d1a82ec3e120ba0f72a11c7ad050e19dc0ae8068a4eb22d4a664b1988322f4a17cccf915c103063ca80c08493221443e8249071d030658c82f9018217ec22586032962152c2938065284545769da82189eef53145e04b19818217ec293806700ca112c301888105f252c43d887b722ba4d92541c3171799251e9608f771565030617c94b1128e03024dcc9b91135030617c94b10f36128c3b594f901822364a498adf08061acc36290f5018e530c0cd857100d222842a682b505720abc3c4948b29964ddca70887b110602749748a8317c230f45db8fb328be523a541d2e9150649d462c8b19291a51146cc947aa9171fc4963826f0722524458cd44511363ad45518871117235e4a4540c1a9f20be4a5884a30ed6149c225806500ce15343398679298603040b692df0d661b1400c936510f6234c56f913f0db604e458c95059822300ca7fc645173d2c6658c8aa128392c6668694731f662142541cb191506291c53d8a4d271e0e6c4dc54e1816600f2a62c45517cd0be617c88810bf6180c6fa85270a96112c03280670f621edc9b2915d28471b24a70515d82da36dc2e5867685f352ac17c89478d9219d42a5915c85f31e6ca7c94ab0946141c3b594ff0d661b143c49457216e15342a5942310f6220c3878083298a147c31392752986038c07087a90f5e01a417c82eb0486251c44d9503a9fa53ce5d694d58c8e2e2aa62c6b30a0e149c22580650cf2530c96f9465128e226ca238391027a4f045fe94d51809508e85b94ab0a0e540422590b72a0215c4a2b8627298a1fc417382dd29e6226c1c8826f2a0601a410e8083016602dc1c29422aa0706540cd86ef09a624baa62d5010ae2532c3d98283298954063d882e30f6d53fea5586732926112aa7ec39707462e32a7dcbdb0ba62f1aa7cd4ab0d8e19cc33a854b08961b9c0dd9492928f2a8c55094f31aee34344a394f7a9ea1fcc5e58b4517bd53d65ee8b45179153ce5518aa11aee34344a3944b11c147fe10e826ea16f004c8ff4947985642dc4a351ffa5aa4b1400a91ff27793eae4108faaa9e308f410754ef97962ed41cb8348a9d7004ca7554eda996020aa75d2d5258a0054522801f0f7a4e52a74c21d041d539e04388269197232c46388b525c153960b38080a2e32f846138c3b185e45c461a53dd865e4f72a71c7bd24e1298e4478a62a9c319dc37381bb02d944fea32913ea9bf319c938546584860e1c1c783b928c9537641282450ed1536e114835aa9b32f1c2708bcaa9af13845f854d5980213845ff54d38d921b1400a54d197a611845de54cf83c648caa66c40f07c1532e3878db70f65532638782870f6d)) (q (ReplayFast.packedGroup 6 0x581461b8bf5177258349c7560589c222c45bd8b0516862fc45da83a111363ad45518aad1ad61ff43ff8d332b7625347f995c12c09591634885fb2b0643d431180eb0a962d92b21c691296e46829f8cc2d184630c45d98bef11624fc2b20c3a1171558ee3cd879528ae58ecaa95537986e2fd4a9b8be2ac771e6c3ca94572aca1e543cd94572c7658f2b1fc6930bbe1b92b1ecc0109c23012b1dc6432c73303c2708c12a17717ec85d56378152035ab1acc070c922e8a9f6d00127da24cab19c3a3174558c6285860d140e0c7c18e8932ac5f08cca01555986625562b16d3ff187958ae002831d03e60f6c1f0845902a958a6296898eac4f0cc41ff5017839a405ab12c2e107f5588e18889928db30c0440686d89c7719cc71d8676ac430a041fc561f8d3636fa061c0c3154518466bb8d790c22281ab0ec01901dd586e1889619932a17a46085617818e26e2b0ac405074212aab09cbd706222eb2b08c1831709368e1968da2ac172b24652960aac1f2e9c84f8ba8ac1b2a8c6bb960b9cca4682b04d2732b85581645884192c09581e1e28b9eac0b38442328a4f00f2060c9ed560380fa0b4447155eb8faa57aab00c42f04520c941ad55ff8f9210447bf55fda3c208e2afdce8112ad57e638792812bf200529d8c01d0e1a4ec2afcc80d299557de4968d24abeb17ec31155f3843a0a1c15f55f1879607ac26e55ef8e1a15e454f55ed8ae246eaa4dc45308014c66199949b2632004aaf5c42f060a0a2411482be9f4b1c3c1988fa4abd346ec54795e78ae249caaf2c3332935578e4588abb1fe647ee23191faabc31ff4297874aabbf01f41198386abbb12342459058abb74e4c2fd95d981d6189aaebc32524da570aaeac6cf2341574e18f8950aba3024c04a84b0ab9f16a43a555cd91422362ae5d12709ad5726406830108f61b6426c55c796ce57163218b6aab870fec1fc81632b7957063e4841b1efd2a9e3868aa6ab7f163c39055bd851201a294ccaad129a2a8c699841d2532231aaddcd331aee1f1c9ca858b1c9d56e601c80370e9d56de4908dbeab6b15c42d255b38c922e62ad8c64317f91d562108754aacb21745fe4e658ed6141c73280c0a3f725148fd4285850a122cab255af8b6618e42758530ab5b24b4ad5c1eb23a956a620b84acab4f248446d55a5837606340f655a39426143aad0c69100bd567e23c83f89917322ca2894ccab3b56741178ca320f9567615c87d70e02089c450857126c9566e5ea8e9717cd548ea918ba6ab332f7c2e98bcaa2571f8434a912aab2f190c60355958d161a244ab5041845a1c048208738ab27042c01e496d96d62ccc4b655918c862f52ac7c0e506c5563637c874a98a717ec629558b853e4522875cd791a6649c48758ceeab132eac1cb8bc0aa8317ec0759540a34317ec8d0558793da2b241ed88e31d7709ec75d5585881e0c441ed55838bf61a44654558199522e6aabfc40f1c0955f693993c6aaf741c433b88850f4e0ffaabccbb9072e2f3aabbc5fb288d55d6ab99367116230c45e78bf50fe64db2ab9c8e511c2555c3f9918aaae310a415883f8a78f0cac9e35349a69230f2ab7d3931c1155b672e9228aad710d46515569891a122c00a55658662100417581690029399e1998e66aac336bc1178ca2aabb49b41fd554f8c062972aa4c5790a0a1ec42e4954699d733ac4715541a72618aaa94c6010cea19cc0b1856d00d1526e0b58cb722c651faa4cc5fb2726188aa43d47f0dd1133e37284cf0dcd46f61e091bca0b3004c82c52638656498a8cbc80d232d51fe349949aa50315dc40587b0a3431a443114fab85724e4a59cc939136d1cbe300801702d219ea367c7890181128e5e18643178103063978695094603048d08b3881831b3c3ca872f0b3e149c300801b0a9a152c22580c10cfa141c3b5867b0d2e2ce47d592df02da06ec3768917123619bc8b895352272352455d8d6b113654a4a224b398e5e167c36787950a4e18040608697089619ec00d854b25023eac0b6808903761bb459c95469f571cbc2cf86cf0f2a1a5c034844b25025292796cbf308322eda626cd99206929ee00a947e8e57292c19282ad290d1b3e348872e8ccb2cd4463840b17c9198e93983fc81831cac36886cf0e5e19942cf80c10cc64a0462685268cc73cb433140c18e561cbc9c986d10d9e128c333866514f603047d5801694f7458c44194a48e571cac3978665295613e453d472b8cc61de439594990e5e1994aa454998f2e198aa40c3232931198e33184f90e5e199453dd50129b919bea2a8c3a8cc71cbc25180c10cca19bc331888306661edca808a5d01020a249c994808cc7167c33392550cc6100453d8289272637d2a6ec6c50d92005aa5fcc01181e19145ce5219a43252fa397c72f09f213d46664df7911e37daa54d4a917b5420e44990829e7b236428c8f3ca913223ca6e5487a4da0fe29a4cbcd08c22fca930cbed1ba62f1a7a7c24305d53b062de85cb10cd3336300908b23ea3136a80801694f71cac443472f8f3a1e247a780c10e5e128c283876b189a1e54337879b26923334760927f0cf2422c52e8a4d0106291c00f808507de29ec62f87b51546209c6bb88f111a653aa666d2610b263dec3638ccca6931e243cd84a30182313433786b30e5e1dac9a48ec111b249fc3639488a6933d3c8fa87890f36) (q (ReplayFast.packedGroup 6 0x2b22b2ad02f17e61e6c61a8c2f0fe6011c060876b0d2a59543dd8c7f0fbe59645f08e971b032b245658ca514e238fc6c0565983ce058cabd81a10d8a1b2406c9059051e0ffc44283310cf215e4041565581821a5446c565385720ad4137502fa05e5954201876501821dac32796530f7631fc65096632cca59aab29d02f2caa100cb2980470eca03043b5864f0d9e58c47bd91a12cd61fccb34844703ce066c0a0813907220ee407a889b154234346418f1517a62e9cb2c8bbcacd72ddc59f8bef17662ffca8c8bdd074222e4188889b13722a8c55080d51af227ac6868e9711ca35844b25669acc21fcc37982b505722a8c5548aa11aee38fc6608d0d1906340c8778d93152e08cc13783b91e2a2f4c5d38bd7177a57842968461198a590a817d6552ca61d94060879b0ed630b45f88bb50de60e8444d8aa3154235ac6bb89eb1a1a399481756678ae23dea817d02f119e31fc65081e717be1ba43599526a05f2fc420196311ef62f7c45c964b08b60c44a9383dd11021acc817565988c2590ab2ad6530eca03043cd876b2caa4e7c0f388d90f76596481596632cc940ae5f78bb32a322f741d08405062222e444d89b91546031c4f5902b0341599602387652cb65982b31c0e721e95986b2f938f2271597e5d5965d8c862eb2b2dc7f30ed62a8c5548d771c7e33046c0c8390b9e3602b2cc1e700c60194023876b02c655ec0d086c50d92039c46b86d72cae0e4444d8aa3155235dc66095531b031dac37987f31cca3602b2bc13f146a4b74195848b2b8559563b5864f16f62d0c5f88bb50742226c5518aa11af227ac686939f02ea59545ef88b908b610141888e972a4e35841ee89650d66050c6908c00acab079c0b181a101ce436ab29c695018159465f783a11765592e45c845b080a0c44ac3476581821d9487a80eb2c891d96060964b288909765b080652b9a11141ad836104ba037c0c787650cee1c3c3d3820eac975924b22c69518fe1b3cb2288d8ac930f1407281e71d8d591634a92431142233cb18c5df2b695266a4c88d8ab6710cc6d79499a8c6039463f535ba6b6490a9f8c22900d10aae9be93928183030461f879b18721e546158c3328ae1dac32795b311360e44b1896451776520c1d18397174607ac0238141027e30540868643180e17ec34893f114de0aac59a948d08f24ef417e84d324e610a4a4c42ab87221ef43798b4f16220aac55d8ca51abe085419d89950c6217d42f98d950e9624d43fb91e285572c445c392711d0223144618be508061084527847906564f1c2be83f909a60aac8ee53f1985630cc37993f0ac8b1e6c3ca9457018221443cd879528ae0304ac19446ac631dac44d892f2a0a5914a2355b38f3603043ca8c2b18661bcca2b8aa327e335dc73292a5982a190c8d08c068c4b34cc4628945140e106c4ad81f5134a0862142cd33118a230c151868b236258c44ab40c1a7e21e6c3ca94570ed60a146128c2318521fcc4588c0b0182238475a8ac7072234cc321864717fa2e642fd86912b0607ac023948d294e050409f80e7021a4b7417e84810486134c1378403271a0ae4462844f0f7657a2060c2850f2a1e6ca2b93f1181630a44588c23184a1fcc59d8b7315fa1dac35995b3176259245cc83a311362a8c5548aa11a6638fc68695b10bf61a4433a90810c4a03043dd88c3254a3dfab24c1eb0d66302c3218bfd0d225932ad9c2850f2a1e6ca2b8c0b2b66591e3238b98ab67560cad85419ab662ff2142d3f10f361e54a2b876b0c9e0a145bb8b01185a30c43de88b12c8e3034b248bb32ca2226caa986430c8e0e441cb85fb0d222e6c5e481eb008e04fc086964b11c22b1c5658d331c7e230c7bf8e8103125062b25c7f1291a592c9625651976630c44588c2d0f7a2a8c5508d331a1a230c7bf927111c2239433e840317ba1fc42298fa52c9e0f2c0f58047028204fc26994e105fa53745b056498f2a1e6c1429457181a5924b27cb9b0c8e3032b24d5832c19591e3598c0d2aa6191c348964f173558363218bfea54b0624458883b10723d4c14f925b0b0e4a92b05c64917350a169f8879b0f2a515c3b586f3050a30dc3f996472c1a226c1c8963928aa191c2fd8691174232a40f58047177204fc1cb8bcf2c16043402381eb0bf61a4465488e111d2512c229948d25ba0bf4121826f09a64e3410e92732933147ca4c560dac72190cb068c04ac8f1e6c14293f10f2a515c3b586b32c8e1a44b06889b2c922ee41d18ba12c9f07acb26c6e70a964682b24d5831742191cb1c56478f360a143ca945528ad1a3e02b8a510d1d2446300860312210a1637993f10f361e54a2b876b09c222c4b2396492c1a226c142960b11c10a161c886910bf61fc4142948d0d9258e43238b9d2b0607ac023813f146a4b74b25c48104860bf4175809104dd592645884e10de61dac359960d11360a14b2496390c6a18bc323874b173a29bcac18a07176a0c341888ec517be114cb0456498a3e4682142c3910d2217ec3f8948d16c2348433985712c72191c5ce81eb008e050409f818f23ba070c96e94e125be502c181823d05095836379960cac8f1e6c270879521b6515ab21c3971c4158ee3248b9cac0b1c3c10753f18f3624bc3ca94570ed658ecb2186b32c8a4fc43b59605184a30a45f68bb10fe622c41d08eb4ac0b18143b5864f0de6) (ReplayFast.packedGroup 6 0x45dca759239116a2a44522831711861834a5bc6f31325524e060826111fe21ec8da879b18fa1a4c62245498d223484a5b86e903761522952c89112060ba49525363880a26e2622c57715610986130949328a9189618b936284c3524caa980c11236524c130879b0ed6189441088f311da311444d839121b65114b308f1b2272519c25153d1a472519c9614f1baa3e0434191809c988b1dac3278aa3155235dc6998cc1050a559441087f10ed61bcc03e8e650e9608cc2948aa72ce64f741c3809d27a2099c01e870f041e1eb4143947f2a291896060891b29261e6c3b5864f0c4a21ec43e887f11220a1444d941d07223114b2495b906b608a4a3f8f1b00d156e664e82af08990a166818aa3155259c466082849a072bf45b98c2517b62fb46808bc6850b34cc6bb86f31a0659b4adc82848c4b030448d949304c21e6c3b589070c4a226c86d944507225984023964920f259d437086e316c238ec29e844b0b9959d683c813f146a125496e5079837e072409f4625920e2a8c5548d33198259c43128afd16e630945ed8bed20f2340433e8bc716c24f9424a96728c4b34cc6bb864f0de6340cb3695b90cfa2d84b3a9673092a0a1631295410f7a357c9ca8edb24e2162c5b1828517cd1896699966d17be2f4c63a8624aceb34ccb36867d0de6193c0e284970cea179c5038ee50c4a550418b87bd1db62efa312c6f31a6635dc5ef8b5f25c2357c4628625272959ce52092c322ee3b6ab38c8b52a6959be83c966d9186231c97087bd08162fc28bbc013002a45dc5225665877e087c1b14ed5877e3b52aa0d4272a822f2a658c5711961524e34894931a41595e65a8aa9271d59362fd86910ce61e7caea5493a92606ecb2654938d22524a98ec30309a538be2ec8089286638ec0c686e68b9b4c74a2245498bf61a447178d2084c303042bb881f0f3602242e6966b1562595c2ec82610a9259929f0c8b527c159ae03285a31c7559960448577110231f433d86970dc24b7ca1b96648b9b595c2bb80c1103e022c04487b10f6a2204387829318fa19ec03186dd25be50dc2e686e10a92599609c9444acb730143228c12acaf03042fd869118f9591624995e501014a063809280a95b06ec0c694acac6341cc2078a40ab0b22d4ac251b99c1246e40e294369c5b242c40487d11c5a23fab0bc40b116a34cc4f58edb07b61eec81655db892a4162aa0c317140d506622989048c4b162c15181892362293c3068624a78b005400b8a44a50b22449424ccb9996224496bc0890116205424c8904a573125448052a5892e4b528f2c1e90dd545661e584daa1bb12447d28082a1af224496b502fa43e4792717d4370c5535a60aa8d6905e938b67178e2c999b1c342bc8ccc9c5b328c7164e2f80c6202443d9377055e38ba815c0632a813c3e43f835c9d7f12243688904954f18045534da9998238fc3fb807d058a20ea45ec2892cca323c52c4765819e2bfa060c79506fe30ac61986f3187a03043b586950eca40bc4928da917462eec1d1889b154635dc73291a11e1d1d961bf8bf70f2a30ac61986f30f3630e461e8b4f16222e1c06088bf0ed6193c75f87bb18fe05d43b28bbb2a0a4e3c71b8aa3042e35dc73293952342301c275850d019e0c542f780571372281c20288bc9e1f19246034ebf8d9e4a926c0c1a703b1291e95c8f0e8d43530c8dc437f86fe1e543cd80c1184e308c61287f30ed61a845d88d8117320e8c44d8aa9154238fc6868a4717da249481587bb18fe153402c883b03d253ec1768ebea057249434a86cf2c624f12523cb9907461a546118c250fe61dac74b8bdb148e1eec63f87df1942153441d81632af61acc36d88e111d2068443884a72c2d36066128c230d422ec434a87f3008e40bc5f6938f1542343474b8bdb148e1f7463f87df1942058c0f3957b0d661b14364936d2cae0ee45e34a478d2a1b3cb18913c8d43591403196492bb65062275c6f309d5153663f86a11942235a275cce715fe1c821bfc37f185e1e6c61a87f30eca13ac060966b0f7631fca2290f523422b7c84080e10a9a14545f98d2114ba36043598e9711d22f84229894e86ff030486b966b0ed61d94275966d18fe2ecc5cd83a311362a8c6bb87bb0c922ffc2fd90f523422b7c8ac90810336065407085070a2a19e48158729148e1e9c108894f06620dfa86bc79b01821d94275966b0f7631fc0ba965b0ed6435c86e889b271e0e8c5c889251fa2511286ec7f315462aa46bb8e3f1982340c673939521de20e454b82170b0a437286bc6f30ed62e741d1889b154635dc73291a121ad596e5da8b8b0ed619245d591a115be15345d4965b074a226a86ec5a921b959b63ef8ca2acd713ac36791a1288959a65d383a3171d59961448e66acb30b7c10482509fcb22e47e68fe489d7030481784eaacab05ac0424fcd91723f32817c3cb008e1a5449281eb1bce1ba436286c9146a4fe496e4d818ed63602275c76501821e6c8178c2f186a2edc5f996592ca90b2e3f986f3176e2d1c5848be11172116c1888e9715922b1c4e78a71132a27ac6c98a9709d651dc1ed80af03f20b2c49f89af137608e482b92ac8d3f1a7c46956598fe6011c3b586952cb21eec4678c7f1942079c0cd8be10dde050445c85cf07723a145e656598d2a1fcc37986cf2c6246847bd8c0317c222e41888e972c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c43e923a82cf097406080b3097a207c41090590912068c3f88c2f184e1bcc3cd8be1186a2dfc584876b187622d43de891116c219d4339816702ba070c2b8879f14ba4c8c03481ef18222f3418183172be6100c4628abb157a29c42a78994922302cc613879b186a30ec3de8be1116a12f4060881f104241640d1825d0fe230bc3798b7f16121dac33e88c315762af45388a77176e24446018c112c3236a43a5831d2ba52446617879b186a1ef433e88c3157632946af821114e2068c3b58699287a54745e6830d1eae244253bc76b0f3630d43de88b5118630bc55d8ca51abe068c188821512231ef44618abb14e22af461786f316fe2c2460892e50a9f36a43a585f512a109760598bf3097a309c3cd8be1186a30bc060881f10422ce46e5888110fa221430085fb0c06300c6088a5d194629dc9ad821f11e609744888c7f28422f3436795cd0806451c18b84550ae256d43db86770a9e09ec104814304de0f641c883c513da2e7c72e8cb294ef29740f78c111042207c82c81a317e61fc43798be116fe2d1c584876b176e0c442029567179a517c22a93dd22d625443a58a6f14ee35dc6bc89e1255a406c914821109d608cc3dd820f11b23bfca114ca3994619a43ef94c89b972ce4a9893df167202cc25e80c1185e309c3cd8be1186a304434a8bf3176e10141888821103e41640d187f10de62dfc5a38b090ed62d8433a86732672576c0ae81c30ae21e7c0f7932300d21b3c5e6945f052a57d422a93dd180645ac4a88dcb0e96142c2868a6f127235e480d895aa7bf2ce4a9893deabb72d84a728674aa630304486935aa7bf1eec3678b39016612f40608821103e41645f98c2f184e1bcc3cd8be1186a2edc18893df2a622d8433a93390286070cafa932318062f34b0c845513da51baa98c69516714f7e6088be117e62edc2028311184e1eec36787bf0f82208440f905903461fc43798b7f168e2c243b5886f0d2a2d8433a86732672059c0e1855d14ba07bc9918bcd28be1154afa8c0322d64f744a8874b14de35e4956901b0e3e256c4c78938a7bb0bbc11b84ab00fa33b44fe532391224f7404e4b39816612f45f98c2f184e1bcc3cd8be1186a1dac61d88b50f7a3b6c2058abb156a1fb465289e91abe1c8459c964d0182208440f9059092e22446178c2714e21fc45f0876b26460eb419195dea647300c61d88b5185e309c379961b176d1d9606a8764a2d70404067916a9c5f27b41ee44bd897a59c406044bd816630bc61386f30f3630d40608c3b0f7a12f444085e7236a246c5f08c3b116a2fcc76d8e2f157645c45418994996332c45584ea5890e122482c44bd8166309c3cd8c3518761ef45f080c11d4a31f433a814322e22f3418b91b917e64c8c5db891b11fe241475f84bca64702cc613879b186a30ec3de8be1116a30bc379927115763294b0c8e652bea300a8dcc317116a102c76d845527bd45c644893e52bb6241a752c0b3184e1e6c61a8c3b0f7a2f8445a8c2f01821dac33e88c322e22aec55a8ca513d2357c108967f23720efc7528cb11562449c2bc953106b53a9643d888311fe3a9448351b99876309c6178c35194a357c5f088b50de603043b58bf308161fb48dc949d16732d1c5848bcd062e11541ee83db132a07cc82b84e5015e2ce28dcc3371876309c6178c35194a357c2838be1116a1bcc5a38b09018221ec387870d120e29748dc80a128fe300c14a850b2c320c74991567f9876309c617879b186a22d43de867d11862aec28386f3176e0c448d0961918051fb617787f71e7d08963f682250e7159f66a188d90e720ae4223567b845a51aaa36c08928d959e683e86752cef0ae40c88068a95b41cc9618e1b148102ce05980c1121a1a543749671103e2084a5686772ce71e7c5a056718d2a24348da849c922321f41d68f1b1221559e40f956718fe1e7c33b815d032244fc47988d6aacf208440f88d311b223cc77f809d25ba00f4a1195668a9309ec2a4493d895612b416181a5127937e64878df8acdb57342b887b0ab7f162cadf563f97621bcc5d9551f84525332a8acbf1080a2ed225ec6750dd250dc25c84bd1e1d52de48d8de8a3731a448dc523b923648eaa43d14b0f3e1a5ca434a7b802e004c53d4e2f903e15dc130947f1c5d29b640f8a6ca92751fc9258672a90f057433b517783ce1b9a644c6f90a21232e3d6820e81671e54059454982860f8a142c227010109862bb8a9e816709842a4945501821e6c13085490ed6524c3f8881f050a226caa990db288a0e440238c8922ee240c43d887f296e0784a4386e90dda050409f80630cfa152c2a280b3154e00f4079821d050e50841078403087208cc4658d031d173a2c03e54b791360e4451a81eb10424f428bbc2e920f259d40f5849899131fc4448951512062aec55e82e927b2510424b8ca51c7e004c8bb94eb191220e2142c5490ed62a8c5508d332a2a0a14a8f8821296e078ca4386e9060619f426c84031195547e1748489296d0a1632782852aa552de52092c5002e00549d58013247222d45488a45062e17a4a5b5515912237a448182e927b2125cb39549381821e6c13085490ed6241447f887f1122524caa995151136436ca2283912c7e011cb3a907903ce07ac6c280692cc208a4b29835aaa2b2a8c6998d771542193c1428ebf090e005c52080150026) (ReplayFast.packedGroup 6 0x3af63808ebc9eef089c9354d19845a49a439b8517237d0f967c183e4995f034c1ca8cae949b1fcc23588e3158e27ac6998ac9081e381434586891eed0f9668c80b3149a2f8c6188c1317ea45acb1e8c3f07ca539c74b8ac91cba593490fce272d322e828b5ca4d1862304c5fa8c0517c602cc5dc8311080a5a7c8b592931742383c4e58d0d243e54dc61f521f911a244c952516b97ea2f8c5dc8405062230142f48c3116962f3cb1e8455072645ac61f944b2a6e2b2456789cf132a253476c91cf126129360598d19149a1c041e3926910fe35928b3c45b0816280455d8ac909563b6c47182ed0f76459a671c3c9115d29360598ce3149936663228b8a824f049c6034a4dad3e58f459a8d1925d229345748b5f17ba2c9ca1c8bd317ca2e9c5de84612d41293659a864f243e29345f78bf117ce2bb45b18be9177e2ea45fb90270bd2366478a8e0515922b1c34586891a6627ac7bbd0cb24e2255c4c289b32d19293690f870101663ddc5268af5181e2dac5998bc3175a30543f9845507264c0c7f987bb139e40c639a821125593dde90f870125d22c0459f8b7717fe2ecc6198bc92d1e54641c98b9b1ff63fcc1e880f5139e4ab41a48211018e1cd409d81e72295293638092e9166a02cc3278f770bd240c45da8ae1163e2d5c5dd87f31d2e4c0ca9c8ac90f761f0c3e2867d0d16265439a8b6112ae1be437d822125f22932818c64f1eee17a490f92e9166a02cc322949110fa5a4c22d96a30fe63a5ca9c8ac70cfa27ac81856a3960a2d0c5bd96a117955a4e05992e90c9e3ddc2f48701243e1914a48887d1e4e2cd40118c3917a240d45d1839322d65a4c3dd8735045651fc034867503ce3d2ca058f6cad270e4c90f902f254646e455d8ab5158203544ca89e9129a1becb4983daa9232cd4a48845b2b6a2b765c68add16362d4cb50c3931fe639744ca865524515246ada8ba29eef487c5788b67165e301c5d58bc11eee30043f98e0507263fcc981858f139e1f14a48569f9a3202cc1f2569da5d22fe45eb8af516d62ccc5e18be9175a305490f84552c36489c5ca568f88b65a3ab4dd68107322e2a1f2c9270bca229445786ed0dca21ec1f281e728fe337c6d582b310d55446a809510ad330f24b4bc8ab10f621fc934569587622992b49d32912793c061e88a649a3302cc7808d19180a304c2f48c3118521bcc5f180b32c7a30fca2581352a6e2b2456389951f9a0c5c5dc964d80fe2f3a09ac927115e04d41f2563d81665a2a7fdc317072659327f5c92b1fd5346668c8f83925602cc7c14f0192563e0a68cd63d1a32302c2f48c2317b62fb42058ffb184a22d45b98afd0166193c780891318565324a5a88e3260654e45648ac70f861f1434589eb1282257c4c589bb2d1a338c5e3568d9cba0c5c78b899507b64194100823726213c0605988af07760e445f68bdb116a2f1c18b94a907a20f1c5cc8bb1196639747804d199ff602cc68c8bdd2d16372a453c88d0762229a68ccd1901664a4c68c80b32d1a011ca5583d12d2222aaa55c6dd2956156ab48c87d0ce619d4225940b008e3c84371855aad1b3464059922787a222ba68cc8b52c7a3fec059922716022cfc5bb8c2d17de30345cd87bd0816231455d8e5d1c4e428c5e4968d122630cca8c968f1a322ecab47c40b0622586ab46c3bb115d389e18b83991c4d489e059922719c7223467152279ff602cc9139639182a5a2e44489131149489e379963d1ff602cc913968d1226227c68c968aad1b1bccb1e8ffb01660f1cb4588891149489eb1e8ffb016622bc489968b115602cc43e887f244e19d433d86dd0896154427d85c10a795a2e2f488b525d2265455d902f0f7a30e45f88b9d17964a2c5da563d9ff602cc5ea8bff17fa3004b1e8be7116a1db437987bd180e102c444891311fe23143f88abb157a32945388e3f0e421d2c41c85070a52173c2a84ffba5d63feab44c64517355a1e5eb96858c8a2e3aae9cc0b0c8a2e627fdd5d301665a1409ac9270bca475437281351ff652ae2ac84f329555a1605983e5924e179437686e5033251fc0f6808907ca5a0e3ea886aaba7249cae9568187260e545c851158ace44541ee567f97d219145c85677ac7a2ff2b2dc9951fe559367f98e5d25cd586e1cf80d32beb42d47f955df8bd2576e84f94519f9a2b1a913c0ef06ba0d7ca2896769df30c8c3018601244e2ce477c55d3816622ba077c0b5031e03baadac3d111554a4e4469292aa2346043db459b8b46166c4355023923a1a548115015a02a059c4504e3b832e1ba26f7ce310d2a37bc68d8ccf0b3a544471d5567923a4d6a54eca9d24514a9695288feaa7b4b740099434aa6319145d052a5903e4a92a8ec2e504a1539e61b87f3187d532661287f3185552f604494e6a8c3596c5d054238b461fba9efcc0727bb049c60a53c5845e40429a6d4fb18554ce600a9460a5630c9c958532385660ad41b04f3f85e23cfa793c06500ce15c434994931c7537e679388c29b97328c5f240b38f3a02ca662c0132789328ea9e8bde9673081401f4a7795763dfa488d4bd17a915a604480650d2615a471d469f903e3a922a7c2b30572136225ec3170de617a44c8887921e23304286850b0e961d347ab852f046e33149a68c6c84bb17ec34d849c82cf1fac34f40b38f2a097425e80b30182207c41090591bf2)) (q (ReplayFast.packedGroup 6 0xd344ad81f3127140c601188ae9bdf2fdc7078ba28a9f17a418883370a9e103c45a8993140e2ad44e58ac7205e53e43dd8cff1bde30e45fb87bd1c1e30ac5d192bd0f221c048188bd099ff249c3cb85e519fd45a65f68e0f173144561888be716ce2bc46038c05080a22e4977845b25e2427c2c78ac71a6627ac88a4e0b890e45a21e7c3cf1c154a065168b448e7f004c00b873e9bdf5144a934deda1ae48aa4f2c9091b911cfe00a8a908a9f2fd460995df187d092600a832d2882092444342cb87ca02cc61782cb0e7e37b461a8be10c9e1bcc6138a991876103c37d86f90de221b425283111822300c2f48b4716fe2c242a78c3d0fe629346f7811925021eec9388abb156a273c686920121ca238c237907512ce24d44f280cf07520d22940d2810c9e17a45bf8b09149a2f345b081eb0766011c3738ec71bce176408694e125ba532c196934aa5034464a3f4defa9fe30422a7c91b288a07ac374891b0d2e51fc8a58a6d1d4a153c39a4ded925a304460186452b562e7a39fc2cb07ca1cfc6138a9907ca1cfc61382cb17c20c446088c030bd230bc61d88b5081e264c43c8995156a272c4e487011bde30f446287bb1bd937be5f083110bd222d44c989cb156a103c19b94b7179a4a846f78b9ea2330c0c11596a09bdf07ac48d9019293d37b65648be1081e22d41888b4716fe2c2419b864f118a527c3aa92012b0e1a247ef907508de0a9414d898722311cfe16583e517c21cfc4928def1bd91cfe38883111822300c2f48c3b116a103c4c98a61156a1cfc61a8c430f7a1c8430988c88e7f24b4ad5944485970f9461780b3066e1cfc34a82cb0de6309c81c907d16c23bfcb3c82212a9d0b2e39f869507ca2fcc5f08c11180617a461782cb184e44ac61a87d7168230f47e687f31d772b1c74b42cb8e7e1a541f28bf3185e3aec1658c3d2ce22434410881f20b251147b4c1e10dd10b2e61a8be1080a0cdc1654ebb8d2a381e490805e8e7f0f946178f690de6309c37d86f90de22f8461d88b517e6304460185e90166511475d8c350e7e381c0ba80d50d1625148a58abb1da6273c30c92b720951cfe3798c27052a1f1417890cd28fe2af471f80470e7e173c373855b03ce1484034473f90821cfc41e4e07986a30ec2028311168e2dfc5848e07187a1fcc9818e970f862b244e796ae9c0f309c61d88b5080a0c445a38b090c9e381c3448e1115762ad44e78e5d13d24d0c4db928120ba4b9c0a18bcd076e4ec42bb8a6d0cee5aae34b914aa76345c44109058a6872694b568938a50326244db906520b9381e61d88b5080a0c445a38b7f1612193cb57894112ae272c4e7898b136624cc64189e91576417405088c51a92050c83287bb0cfa4b9c5368b61179a29748b883b71c0d3aee1f28c2f1ed21bcc61386fb0df21bc461d8be117e610141888c03168e2dfc58480b30f9e5aac9408c3d2c96273c75d86890d165aba75dc45b2a723aec9a145ab8b6a16ac41e52818f9e0f945f080b32d5630f46018b7f16122d1cb478b9f25020a549d8853d098b179426256af92ae256c49989a52d5b033c10d834cad571f3cb54c91710125a9e2f288609ed30f945f08c3b116a2fcc20283111822300c2f48c2f16fe2c24059864f132621e44c88ab5139627246608e0f173e23146a489450b1e18541a4834d07220844152894112b6011c4c589a504ea58ac119821b0f7a1c6c61a874f0bca3da2b52c45928dd5a8e3f98fe4ac371f0410b8ce6a8371064b0d5257a19a495a78dd39d1e354d0e19b9342a6af4b74a0d4b25916e2c92263c91d098d32be1878caea3971e349ab4c9986623262837c77b20dd197e2f5865e9c6b0c548e54c55912638d23f4c9210fd23c0c62a50479032222448988ff0d8e1c1c3658901039a361482392c105c21ee499f859726a5504e1b881030202504a992d231264925962da8964a3f722c48fd55879172561a8b3c8b122cd3fee2308ffaa9d7005ca755257916a495a98cc16b2631195601b8654a46f025491b4f1da4623c7254ec39315393c6e1e28f1aa6870c449a1541b9ff2506a742c8b91d092a6e9188a9aa00f22e480347ed8eda1fb26d4c76d1b5151760e1945ca8cb021ca3250b7802e42da7b9c2911ee54bce3d392f299330a4464c4b5d8ede2d7236cc6db0db1521e36494869997242c665472b80ce1caa25fc1cd097d0a2e198828a8cbf22cc32f52a386224a8a973c30f25cd472e2f791caa1bb208486e523b8d9a48ea127c893049d49d618892748987130c5b04db5916a36d2a17c327285d4f9644893e4876f1b341db4e358e1638d29fcc3b327f14d2e382934aa6df17ec9b74f518e1e3d42626c3d518995a6e252969a844b1c1411256718d8e59c2a2fc33728bd15064498540a66b0c9c99a4e53911a394a54cc9251531512e46e944aa77f23f49df521b89ea486a926c2bd24995a861e592caad3f024c04a84b2ad3322446d1823f092a4e82b49c7f723be1d32b46c7f518d95a1e23187ff11d14a063e79280ac9b029482e43e581660f9448e8695093a21f4452500788b63a5c803946eac7b233c7d688a0aa6f2fe45f38b931c4e2f0297ccc1517ca2e8c5fb903717a20c5c7f68e26a5775a1c5ea44d189a22fe2952cf77045a09e413a82fd04a149ae49588aea37f1c048ad516b845a53327c1d2bb1df23af2714c5f51c51) (ReplayFast.packedGroup 6 0x39743628d8d1f062fa460990bda5e21eec3808fdb8f26456a7c1c7010bd2549c5638d3319fe3f04aa08a07177e2b945ad8b23179e0c7c18e8d491db6251486687910d121eec4ad87332a8e24e4283855d2c513636a9b83c90f265a5a6bfc78b1a33249c1e388ae94ff0f943638a7e951322341d88f8294ff1c041e387931a310dfe473837f17de29fcab38c3094ff2ffc61183e50d8e30cc45c8c0d0bd21b2436292c516ee2c0459f86b325de4bc433e86890d161eec3de87c912ae30b449395f9199a020c6bf80a123063f6a1bfc8e72ace0f9436386c50d921acc1bf8c1517d2304c60593ab25e22a24b1c437f87ca1b1c67f8d8d0d8a1b24359837f0de221d437986f90df62fb46148c2b16e62bf459d92ef25e2116c84f867d0d121a2c3dd8ac7199a34cc4f5856712b6015c49c8a7f01421f2c5228829064e087ca834cff916a22e461f437f9b1a17a41f286c70d6633fc85e837ea56f20fc3df8044a3b3535c5f650bd911a35921bfc37f217a3f045e784e1178d42f65fb8c3f18562f4420587bd062e408e8b988c499ff36341f286c70d8a1b2435989271afe408c2f48fc1177e48e467f8bcea047249c97c879919c53636ab383e50d921b1439f86c7180e2f9c3598c052cee33fe9788a898f7633fa473c3e50d8e1b1436486b315c22d5c5d98bab175241cc5dd82c11172116c6c688750df658fc8118a8917722ed4821840b25de4bc447387c50d121a2c563895713d626cc85e4d8d87ca1b1c5dd8bad0d6636345d585e91f822e9495e8d989b1b2ea41f286c71776116c45c8bab0bd21b24362907317661acc5d891d917721a5448e92b711d62b244ca8d8d25d14ade5dd8dbf208547665d492f109c21eec67f8bb49f8322e418b8fc08d3f240c34f88fea2cf08b43ca87371eee49a428b952ea22b08b47bb909984f209d416c8250a01b1c0484c4fdb97ba2f247ed94f4955f0f1c53245ed864649a21bfcc39117255ccaa08ac68597193c19b82cb0d66049c6018c1116122dfc6178be10bd20c4436486c50d8e416461e837f11722abc2f686f3184e2a6461d840f15ba30d43f98a4d11c22f3417e83b315922b1c1218271139e34cc108949f0c2a0d3256ec92d06021f3c40688628bdb1b1c61e837f182230bc3638c3d0d921b1482c85e90d6617b4b518c348bdb0c042f64aaf824e0b2c3638c3d06fe2f846018c110bd230bc3598aaf0de61be437d8c2715ba1a543eb8ccd11a62d4436b8559008e53fa56ecc3d17e6116c2028311168e2dfc5848c3b25e24bbc84f858f0d162b2456389cf1a6627ac2b396ae955f30f4aed8bf2877b0ee49eb412785961acc36486c50d8e0ef44368875024e2f7452086f30df21bec6c88bdb20462f8c5f28bd516be2ba45938bd315122f7c3f988e115922b1c4e78d3308323d6c4a28e112196163cb5741279b2221d436386b3066e049c34a891d1c62234c20182bd088e065c6df8aaf17fe30cc5f795271592273c7078dc917352abe43a86f3155e403448e912f0fae53245f688e71592273c6e49168955f1f5c5fe412790ea21b436386c50d921acc3279115024e2c045bb92c518662fbc61882c12a324bbc97888e50d121a2c5638d3313d6159cac285af92be26ec10041278de6193c35986c7222a0cdc224887510e61bc443686c50d922abc093952715922b1c3ce89cf1a6627ac56e86db0daa1b5c8b385af17ea10147078ba1257a0f4499845af866e103c81787bb0e661cd429085af0a2e084411582210ab20d34034803b018e05840d051678df61be4379887510da0cdc61494b516e62cec57e8c2515aa103c3aa85670d125aba56ec79d066e22bc6e483bb189a2b74b4e8c1295bb54c43228add1721049e60a8bf7187e30ac3c881270c8a4af4a4880231b9237be02386db14692abe37986f1124e1e5c4578def155e41163e789270f2e22bc2f2886b04be1cd2557c3910de621d46148bed16e62cec57e968f22ce2abc72e86558caa46226f7d3bd18562a263e78cfe877b0b2c36386b3077a2ffc6068bdd186617a47e68ac7151237bc9ac8c309bdf2ffc60685e91bde0f3cb444def97ba103c61988b90622264c55a8fcd158e2ddc5808b3f185a49c47f2953b0eaa432c472858f0ff23f7a544d09f17dd153e3cc9226877b0b2c36386c50d921acc2a78bd728722f9452083bd26b2512ca1c92eb17be1fcc4708cf715923b944ca43bd85822f945ea833717a60ef434a891d11a6235c15e844702ea065c3dd891d17ca2d7c5748b27225e1bbc5ef85cf0fe61f5c5ed876d10722a345448ca514e23434390961b2bc23f1482243bd97c6512c19b83bd17be328c3f9879111c22b244ca92e925265a121decbd317c6512c19b892719fe1e5c3dd88af1eb62aec4ca92e9077a5a122a7c2cb0d8e1acc2a79359123a1a5446988d7057a100c19b8447032e066c8ec891d256e0c449a18def206e17a4a138be90fe6239c5649315139e383c5ca534391724b9e3ce9031a06222926f7d2b70622264c50389cb158e0c4498a8d8d1bde3134a5f87f311d54ade5f38c07180222e422d87f311d62b2472e93151b1a54da8ecc91d23b1153e16586c90d8a1b1c3598d910a9d17b64068f368a9f0c4432791150a9e2dac60a8af516662fa460988b925de116c20286890d16427c5648ac7139e265469989eb0bde17b4307856707b6))) (q (q (ReplayFast.packedGroup 6 0x359443d94410f3a0f1c457891d07ca323cb3c887d2bae4af403386930ae241c4a4695470cf21acc91387bb01de3c3c20193dd2d465b32647c79d078e22bc48e8c131aca21f4aeb92bd0d265234913953082cf323c7298f6702cd399e53f8bb482cf059c7298c8f08a64d2ca30898d285247cc7648419260a2ed24c6cc07182a2fdc5e88bbb174610646574167991e114c72981671ece5184380898d05d20b8499f87b90f761f6c8a5857928fe058c7ca86750d66399c20196cd27bd399eac68e670662020a7cac0870116516c1108f94931b1c0464784531ca6059c7b394610942022436481690e5e209c4c687bb0fb651fca499555097e55ec44287a70442100c10782332d6a22c47bf8abb156a397468688e32086409c9148fbfac8a2f0a4c6c6c9294251fc4c64f67808e0f4483c84a10116489a764d4d717dd362e1878fbe991f3d9c729952f26960f949ee94290806239c3ce94ab051e362c3598a8f1cce55d4a9f8ac7191e34cc3dd864529fe2e826c5d52f26965794a55828f1ca63d9ca148403151e0fe4a9f830d10fe2d846c588ab0cfa1eec1c88ec928c150a6473967907ca534caa596a3195e2ed4a148bb2aa5f52ac043808b1ca6489e3ce8047244e0f4474886e3146952ae3ce94aaa9a72fd423096bca95752ac9a58f67257a42dc36285772bca534ca9f8a8f129e5b1c8dd54d38aee1b149a58e531ece1c345b096ad0cfa1a4ca3f95c3294a0c3443f87bb11560e44a3093df1d9359e4473954b2d463b2472754ab9ca63d9c3ce8047244e0f44a5588ab27425a44a698250a697247434a88d7086e3dec2ef8b649ecf4d2c7b354ffacfe3d6c6cccd9917594d2e147934b28b653fc6d68082a9ff1c042bc85172a925aaca97534b86624d2c7d24f679ca63d9c0b392bd29fe4a2a6d6c3331b59059e34a8166a9ff1b142bb94ff0d2e5adca3f56d38fe6398295ec6c91c613d9e95e8791008e489c1e88f67010e28d436d95e5022e50d27b3d3a104a208847b3914704f15b4693683e9249a165c33b56cf88065b3645888e5145a3dfab65c87f10f65b261478f22ad8f058caa7498d82d232dcaaa8675131a22043d948f7916223dab62c2b507f15b0e2689156ad830aec1185529a8fe54a2b5fc02317755ad66038c1517a25ad45dd56bd982630145dc8caf17415aee16d8868a5174b0c96a93ab0e7e4ef491c922b251641cab5ccbdb17ba2f945ef84e117c55ade380828922961edab5accaf1745059e48e816711ad5a26b4487330b2e01a2b59c8b119d5239e4738c0ca5430c3c950554b97362e742708b98a9ff2d8465b87012a9653fc33b56b1a8fe41c2b56c57916c251fc92694a4ad47462caab84612d4547668ec8beead4713845f6569d835612b2b4bd4a105125a5692683fead131cdc15d8732ad0b1cbc0b48cb7288619d425f898d110a3dcc1ff567997a21d245e4565b861e0e4c8545645978219145c64e318e5e05a4af2894f01011cbe04380890e5d37be48e86951c6237bc7bd859d0dc958a661c87bd18554c265d98bbb17724c245d8562580ca018c3f755f995fa2cec5b98c949e870f344948f42abbf0f3453255db85fe56ae1218276ab1b58941ff508586624212a0dc30f2835561e0cd907caa2f0dc47f49516a9ef53dc7d994d111d155ae3c983c72229559e7fc93a09e830eec7a052d18aae13e496852db8656122c96d4e2187263882ab0c8bf116239ecaba42dd85ba09daaa7c2bd08a1550615c925caa6f00f401f838aaa5f1c0473f94ff0cf1398673088e2a15342a446355078aee516433c54ff82c6452aa7cc42b229553d618d8938a9b3036c08480c4a93f0f1c3ce93a087cb0f945ff4cd18fde508c66854918bc221aaa28c701064a089c9d1527fa4fe2962a20c793078e49a2a1cc7010fae5584931c7390d9e1cd254ec2c905aa0b4c54e4ed79ff2005c96e923924c63b5a9ebd28517954ec622e82ef09613d963dd82111ec94d0e296958ca5f322341dd8a648cab0c3c1c9865514fd487e2498902a1bb0c3c4ca416782ce3dea85ec94d0961405618784610726504a7c1c2ef107537be469956b11a936362498d8c9aff35fc199816b20d136360b4894f010e1b44b22872f8af21cba6bfc821051e43743868ce38af21ee2544c8e511c2114c3f88fa494ff22c418784610726596a4c6c57905220202473d63918151d26a6c8bce87cb59dc603437f9b220f94364837f174e2f543a492f917ae1e443228b8f079237bc671474987ca1b1cab38bdd17c6372c2d7c7971a310dfe1f286c70d66239c1bf87490b5e2fbc61990bd18611d2648e90148b5f2a247c18d7f07ca1acc53f86c72a4e2b1c4f58d331592397443a8cff0d8a1b246268d8d0e922dac57a8be918264eac6a48edb081625142b382c10d1216bc1ed47498d661b1ca938ac91cba33fc36287910e922fd490f8bce8e9331343599527158e27ac6998ac91b9a397443a8567131a1bec37c8aed16562d8c5df8bf10e920404499893924ae1a24345895a8e9321cc3208749262126364f58d3310ea159c43986f10d66193c6a48edb08162514b0b867d0d121eec1ed83dd104e3334aa3873502860b043368571045e089c1008069010626ec4d980df01420ca4062898d01ea0554320806b0e92255c9888ae49f073e0c97cc88d2d293e0e6bf83e50d6629fc36395271592) (ReplayFast.packedGroup 6 0x1cdc1139458ae2b08b4b89c3c506b55c4611b807cadbb0c8cb6e570f848e3f5ab6ec10d2db95c363a383daae17190c59957098e16090424d570797fe2f9c5e08bfd0ede519ab82cd3313d64e9620593a4adcf011c88a56db87362fb2b5dc22b00d15a164d18218aaf72084abd5607aba245546498407095557ce2038c92946728cc83955a18e0e1e1c91e472d8fae40e43968738a9db3b6c5ea54df89aa136c9399127057a065c22752b991224ae2a60c5f510ee0e6cb6d9412a89f1e24b42416d82da1b1c48b95a0a60b021c045888f14c61c1c98253d185da12ca9cccdb70f71421e5f0960717e5407e12393989e9f0914681c04704e53326023813895270ee402395da84bb0bfc7a7416d8d8e34840b680b521e905b62fd86c70d2219cc2b88f0f217e0974690814316c231f454995832342189c283816d1b1a0204a2781bb167a421c53186e911da310c48d94c10f765b7cb5d941d154635dc9ca8d0282db05b47fc8cc520b20054a1b801f0082575c3b9919f08fe123ca758cc927a12a4e3638d21217e09742fd869118fa2d840b68f0f2342141c5498081289e298c363825d0bf61a4463e8d8d1a4206ec374891b08921b9c2e78f0f217e537c62194930ce6189c84380c725d2311c44d8aa3155235dc6998d791c7e5b9c80f87f10f3e57cc176883f2de653ba549d07325ba3fe482c80150076007c0208a93233e4b14a758647196a48ac554938f1bce4b0a0b6c087104205b4041870f29d9340e6818c28adc3087c1b054df986a309c61d87bd29bd407e387901f0f764e545d88bdb2dc230a2562cac51761537e61a8bb717c2309c61d8c2f29be276a9c4d24d27115c0e6148d971861421e4489086a5c702242bb92e2ae03011c74856ff87a609c20b6c0871afe05b2b7ed45f188e2edaa76c06500c62ac43f7857929d94e9e3ca93a6adf717642e086e70262154ab7cc5430ecd5bde1e58c7aac431244b1056f597723c1c5e756f3986e2ed42078bdead8f5b1c5ee56f18a8609cab73d6e7186152a629c8504958b2f1ca548ac4addf2ed43b98bb0addb1e2413842d785ae4602b75c48710422412b74cd8d20b155ee448957aadcf30b45d98bdd29c6308ab72cb610ce619d42b8815d1f325302b71ce29140d5b869388e450f7619f43d88b610cea15c4a6056df97de30c45ee91b917913b5e76b8891247147ae86691eb26515b761d78388adb7117c6385607979a389cb0356d9860a08a413c56d79a8601a446c82b90e695b56182827905762192b68c3c524d15b1e5d9840f1861531626b94c509b55af64aa88d6ad7730ec5f08bf323722f32b5acc370ee630a2b56c30309a6095415f472d8e5a1b3a12ec90d04b90bee21482fb09a53ae60ef8eb8ad5710644dc5697848a3f5ab48d27307f15a1612291d0ac8b0c94525842f055a0ffaaf2d20b071d55ee24a8906aabf1064b2d55558026005c01d554983e6029449e553f8e024d5216ed567258e0b72629d46d0932361496742ab8bf632a407483c905560f2462986cf115554c61e39600aa5f0dc46b693cc92a7254c85d4df7890e37daa7fc32919b148f640e923ca9af206c62254d3a59a37eaa55d67f17cd528640e87b8928f251c5d85435879228e2913c707257945a629c8b20a08f0b8c7b9d047024d0b8e093870705c539ee72e8e209bdf22c473d88e085c70dfc364837f024e222c3c286c5260a41c491386c505c536b65fa8461179d1cbe46387bd23e50b8e171881d051e1ee46d6857900810b8e36494dd00264af216fc2df05c61d8a1bfc1270e0e049c397837e958b302c5e3825b1731263660a8bbb17a2096c5d1494797fa4a2c8b4472fa79615dc40d826128b251fc339437f824e474c1bf466985121f543d9437f824e1e140938def06fe251c148833111161cbc982848d08fa05a41ff84031ee61fc4334898d2da257b4936498d824e222c98281bf0392114c455839104823c8410794610422263445888e315922b1c4e78d331efe2b141a3928b061e1ef45e54669824e222c4a39305037e521c8dd87350e6619a410286e70a7e1d9a7b9c2910662222c4a3930502d20ffc0df8cdb0ec21d8c7b98669040a37c4a15c53f0dcd251e71892268e5f0dfc198942b024d0dfe09387851bde049c445931906fe5ac439793052bca251c95e87db0af2005c40e8ab08e5f049c44593190e5e557c04054298eba2192693c0651a4d4f2e2bb881b19b54d2e2e285c118a94c66300860325794c168388d8519ae1d8a964d58d26314af601f80410ecd4a2e5d8830f178d251eaf28e31241a005c00a8041128d489e7d2881d0029251e9e58946a0e31d9c96387609bc3206c6f050458a72145c5534f958b8a17043b04f678a423dea093c1271e1f22244898caa9d931e741e892c89a33249c2a74c8f9d9247ca1bfc0670d2641c209ac04707a250d2093c897026a049c1bf41359b2204d20b3d54b174104d60b387971a32059c3cb8927114a223443d85e5191e411409a86c9011a5aec2504c8f82ce1e5c49388a5111a21ec45792470bca4af482281350d8a3a443cb8dc904d64a2c406886882cf059c192879d1aca394c1e3887b10fa22bca20891d191e0c947878f6705d20b6c17282e104e21ee411485710fdd3d9e25080890d9205a441396852d2e524a787d33f29421284a3f86c920e1323e0b38e53064a)) (q (ReplayFast.packedGroup 6 0x130c43d887d10fe223c4488ee3185e02cc1658bcd0bd22edc22a83172e0a27648439269184e1bcc3de9022898704840fc816d0d8e130c8b88e312af623cc82c82cb176e5b74a22454d87322e7a261c917024224340fc8c3b1236130c36380b30a9a41645f08bcd062e2fcc22a816d180630441658bb7097a241c99c81bf13b2389c8438b9f0da3011cb3a44bd8346102c45a8c350fe21b446138c431e7e12f2368d487237d12f661788b5186a2dfc5a38b09184e310c3de84bc8987048448681f917c2246c5f98c3b179a0c5c22a8819267227642a686c714c645b4261870720b230447138b9f0f121d8c119824124524c645598bb7065253622a6c121121a07e45f08bcd062e246c5f98455187605b436380871042241c99c89d90a9a02cc5e68be117e630441658e27176e2e7c843804718a515363638789260907e60908d7f2dd10486363812103f2022c40f8e2525c623fa0fcc12103f21b1c7288d8d016605b486d880911fe46d443d828528fe553433a818d0dd10a163ea8aeb10c507e6090816d0a9a1b1c72882851bda3634414864f0da207e4716887d1e4e5bac75e8a7b11f21cfcb9c9493052a3afc76b972b0ee24ba40d187f1116a193c5518aa91a6627ac71f8cc121de190c57a8bc32e3a2eb492b8f57081e26e43aa89851366412482e4ed78c863ee275fc6c72926078c893830309b11cfe090816d0a9a38b453d88f90d8e193c4148e511b1a0a146f681f92dd621f47938bff0e7e078c76b8c5f1ad62aec75f4ed78722572cac44ebf824205b42a68e2d10fa1b1c32788291ca2363405982851bda07e4b75873f29261b4475e88b510f63afc33e8e45118631a45d587bb17fa08bc39a4ebf824205b42a686c70c9e20a47288d8d050a37b40fc96eb261a1cfa53dc6c70c9e05b44148e511b1a15341428ded03f25bac75f8a7a9d7b05b46c695349c5b193c0b686c7105239446c6854d050a37b40fc8e0b2e66190cb984deda1ae5cd2368c54d1d790a162a68d8d1d7a12943638e51016620a40b6864f03f2224486b86d12a6a240c39f8015258a0a14186831127b20e44779454d8d8e38b424e972d120631f4519854d15be4b0a2a6c4a50d8e05b4b38869526b61274b9688191206114c2a680b318fa290439f801520e64b1424c9555271e10141d08aa3155a19246bc894d1bda52b4255821105da0ee413c4c7d8d2a59c4b3994428a9b15349ba88da824305b448b90db02da246c89c890d02423b5c48d891723d6486495991f1154634cc536cedb1a921eec33e8a6d110231f28f8ce250d8e02cc0458089103e4b8c8f88499098615a40b696611e8e2d3429396178bb2273299cc8b52e0a2204b0b52b3824238940b69534a433048448b891b121a05b4aa991eb8116389404486c7103e4b8c8f884992492535a75ec16d28a92d3671286c70116207c97191f109862d342bb80890e023af453682612e2e180c398947f243138962bb881f0d8e336ca2c96b10cf657bcb2a412182da245c09090da9467005c99c412182da246c89c86c7024255ec7128e31016622440b695351dae47ac9598285061a0c4477983911466125c1c4810d288928ce96e8ff914653bce62f8aa31a663b6c3dd87bd0c864eac5d68ef318150a1695986c72af6224414283a1074a190c9d58bad2e322e52960d15b16ad0a163b892b3081622d4363957b1122193c62f8aa3155a34cc6bc89eb129a3b6c86689452d3e1eec3de97390346190c57a8c0b24ae1c044c289b3050a2eb44dc8347019e58ac0aa905ca5671b1cabd889102da1cfc24b92b307420e945d596dd17254ace0b68b6715e222443278c5f154634cc6bc8d491db643342c787bb0f7a293c5fe907b0e020a145d551eb8d8e38c40b695529de71c041424ed782da2434a2a42859d7a180430182850e6938c653184951dad38963638d7f1c6104860b689170242436c48b891b121a36340b6864f03f3515425191392e4a07e418b952483f35c941cd972f155a25345508c83154627ac95988b5081611548f58ef31c4a4a641ed83dd03f202ac49e52b3aa4a5c92090c91702da436c0b684a302da246c48689171b1a51540909138a2b31df48ad412182da048418b953482430e6c3638a6308a61c1c40c888f22b2190c57a8b6b17ae585c68089d90ed604847d8515987361b1c53184530e0e20640b68bd522b2585c96089d9256536360b68d7f1b1a29eab9cc64327554226a0984ab105e4d0a0bbc1a502ee4222b9bc3111c1d5cd636394b70da24b0ab99d3ab24762fa2b98c73f24762f9ab82c6c72e095cbe3218c5f181946663e1919886d3281c1b4836eae5b1b1cb38849d05d2240ab95cc5f2e53190cb8e449d90fa1b1c34a849cae4f0c4c10d834eae4b2bc45b38bd51782312c6804d098e963424a33566ba2e63b6a8accaf116ce2f545e08be718022ff43b98d009dd3077c8ac46d191221b4477454d78e0e298c76b84970aee132cb3594d6ae4727aca37571184822da2971c57710f621f413087b925c60064149559582aa07cc1f05257a19a565492b54338fee5c42746c9191d19486690c9432a583223c40c8fd69daf224453188190e0e125c9604e3186ca224424791f11c623b5ab90d6a12e3f0814128571d97860e5c5d6571b97960e5c5da553782aa0f829ecc891092e4f640099536ae33125cb6e5717a93a) (q (ReplayFast.packedGroup 6 0x52b400f876d198a155c72985232ad62a4409a922b0c8a4eaaa56c015002e004c020876b290300ec4c14a5d802a005c009948114ba222c3b580170026005491354818026005400b80410ed64eac01d94810c86155c00f8a910ee6148c6625493930628caa40c015002e004c020803b0bca1e042ac54438a46010401d87950aad3a6e45b86b70fe63a6c47054298d4a3122806c5230f1a4032a10c06305124dda99bc87b0fb64cda9fbc0f50d6641229efd71f04f116662cc859f0dd54f66048803304dd3d563518f54a6f74dec7d35375808e211c424855b0e625a829adc87f10f60efc934533990fe5572982ce9101123ea40f6c6e50dda06640f652d984d2189a69bcd371135485e926819f0e1a1ce42cf84f5242e01a2969c5fd0a3a18ac9268738a4ff333493f52d196de02cc5c352b391662f440598bc494ef454c53b52ab9a1a374a952cab51a1a2d22204c4092be54a8e6ee880726a61ec293cd39b25b948666e98bc2a06f40dc8f8c0b31d7947ae3dd8f7ea06b2efc93c8bce9e730ffc1fc81c501193af679c8ebd17f1313681a8c4d29a1476e58e8c08a36b2f142308bea9e733af479c517197ea1a045f3516f989a3ec2810c30f20412c669518b19239142668b192d907f5421e35296bca093374c2308e7b1591408e5fb8bbb17a24a5461f5021880a40840184f159e2a53444714fb9aaae2fc45da8e2117953dcea6d80689c7b2a9c71e95ee9e3730849b5916e80bb1efc02e4ef391ae3b5e3ef8f029d0f08bc0344e2d9cb22e8a6f6c11927bd0a76673883b16ea0a748ae4c5391aa234c21a8f0296731064afa484da49a213242ac51f0c59178613b8275060608c227fc6ff1b1e15042418cd6887b01a46a18f24855b011c1e58ee306124fdcb508ff903be10f415d82ad057241e4b56443d808e042418483cb27ee5a84120843d03be01a411884ff167214e428b85550bc23ba426e81c9033604da2f0c855169913fe1e580d918a510f603280670bc208c42908dab285215521bec883110a14120f2c5e10fa62192094c3cb008e5c8413b410982123d22085c1e51d8d04261e58e2d021a37b40728129021217642ef92dd09023bca084c04707960df4716810b06463b5c6f680e5025210f43ce879b0f2a04247b99321112212143658f1a887b10f427f948129c208a4131806909a6144c1c093b90a6e3a1a793c5370aa53b5e1e580e9272218a476a859f195138b61e58e2d171203a49c881df0c5232a408b859f1dad38b61e580471c5a07ac51a40c181660302716c37d0f3a1e543cd81090796011c0e481df03963b1c0728ef300ce38b42a28f271e064c847b9c3e528ae3cfe3218e309e4f072c3734e2d83923bcc71694e10a26177c2a94e2d83923bcc0e58795003a38b275ec5eb0bd23022716c5df0aa637d437344ff843e0c9c21e942086fb04241e580471c5a022408681df254a2e241be801d25a50df61e58e2d03be3b1c0728109021a011c0448e9103860724a70837d2132155c1aa822906b213fc27d80690b3a0feca884e2d8796363408483cb008e036c07281291c5a53841be85570a6e4b7408b82fd2b550df6a708513224e01a4181837c82130f2c023878927e63b8c08492dd0a763af42ac855701d2036ca7085bf0a2e4b446c7811682131e241e5804727e604240e481df01023b1c29c80e50ab2155c2cc8ef3a24e4c740344ee3848a0bf413b4ed786523b521becebf04ee134c1be82509d7f022c04382fd04ee36142694ebd8796011c76385590aae07942cc9127267601a2718c8e7182938b608b8e25843e08fc13a4ded879636360f58ec69aff006c08b4c7d8b424d92629c10903be3db2622c3a3062a4aaa5a6c6ff0ef61cca575c2112a221bc43924ab391a616743774a7b8b7e172c3764a598bfa17fc52c4a6d8f224e02523c5eb184123ce35488a08e7f0f4451c42e385c628e409342e387760f3439f82e3206a2fdc1e38bbb17a2301c1e88ba317ca10146578c148e7f0f1c5dd8023180e0eec5e883d11746034c1e68bf7184212d461f936b08321a04b2d42c583e20b1414e823b23b60bca363c88b1fad1a7e1cf846118ba130e72e8ff2897b2f649388bae893b2ef49388ba48417082c43f88851106126c3b1881d0f3e422c00a449997c24a8c5db43df8e02452c39c822f044e4d942ca806883ff39cc5a0819b1a8507e60d481a706e105b64928695148d0486a338d0f26d902ce0b68f730d8e05b40908b09168e300c0fc80890116207c2bb8e252ce24b8c4838be10ad230ec47f8453116a245c48d8c3517e61264608840b14da17a455d8ab5194a27a424e8c2f01660b2c5db8b4d184e311462186f30f7a1fb46af88810e4226540fa948d0cf6142c18f947f028624fc14a83df137607fa24ec1f91c4a207cb3886c701164b8c47f891b120e022424c89172e1e535a0fcc49d02421b1c2618e5102da12f40fc82cb176e21f47938ea52dd63afc82c449d82421b1c2618e5102da12f424e81f905962edc4488bcd17c20c5c61d88b5016621fc43e887b180630442f48c2f17e61154b8289d9210e49a461386f310f226544e48abb274912f609084c30d8e3944608816d18061a7c47f890317e6208440490590926125c63e8be101660b2c5e68c3b097a2eda261c16d0242300c36389171236243461a8bf3187607e45f088b50816) (ReplayFast.packedGroup 6 0x4e6a01fc2ff0026132cae584a100ca1e0c40387071f4a4a8c3d893530b8615d44b4803f02be495437341378f06201c61e8f35060a0bfc12b8069026e004c2ee8c150c8e3d1c0f38ba2826f3cd418288070f06095c0348c3d0e0e04dc4b4876310fa3054af981dd0f6221647a3c643180e4dcc37742578fa6178c43041379e6a0c143c1825704b230f440396a71f3221640ee86ed0dde072c9b9819d026e3d1a8b7cfa71ada45ba79ac783100e3cd23afc75f2c5558c63c188070e0e25a43b1887d2be61ee2b15c70726a64c64af955f5a4e611f426c55f3a4964d4a7c4cf892421572e44982472b571e0c67d557398061a0460e481190262044009556b924a346c26b4cfb8e0e33eaab3c7071e61557661d8def187937de48d8df6aaab2ff43b98c0098fb340cb7f44f989f200740338c7caa9b2f5c18b8bc29cbf397c8fc553d9a1a320c5a2863b1fd153ae35a93fc9307011c4c154d98d0a2322a6bc0e9290153462f592e4a95b07843734fd5842a00140088347030a3f52a49c3ad2c023c146d7547d917222ec5fb80b317d5407e24a8497203e004aa21c3c5008e1e5411696d11eee44546f8887f0652145c95e53ab81664eac3d987b126be019c9a953ab81661f643ed935326be1ee2350d3930d414d5e01a803716f22c8a16ac8e105aa23926acc3cb1ab14b9e4da893502a2417296ec7951b4135366a68012a5ab3f345d252c598a6350c355843711ad4b0e5e8921d178549ae1e1926aa4730f1c09a46338e021f5c46987330b3e18ca915cdc91739489e5a98dc916fd45f641784b28047181448e88a31dca43cc2018adf22fa347c7588023024e2f4c5f78beb0de617ac45d8878a2fb383c9508bbe9a2f345c4ed4023923a43cc20188a31dca383c4e58d0d0c0a3ac4093917d123a3ac43ce88a5115e40c4011845b0de630648fc8c0ca2fb181475881271dca2f745ec86f30bd6264c7da92e6a1ef125c00950f391ae1aac7cb4023923a228c56f887b111a222c4448c4d21ee049c75e917d00463b947da92270d563c0c7cb8c7f055e1ecc3f890f2a44f247445190b7111643dc093917d00463ed44468ee5066e3af456f888911ae234c15e8447032e1ba43598995159255ca87bc87d123a228c56f86a5098e520465488d711a6039c87b517d95be24744518889111a31344458127244e490c8be52279116049c56f891d114622244468c4d0d563c0c7cb844322fb5afc9748baf164a2eb285bc5e5123a36fc3e888d51e060ad43cb96828a071ed464e88670a0617742bd4e4196821ecc3da86a91c814166a3689010b96240a7fcc5a10c453bce04584a09b8f23a46e388e4810724740414ed18af61ed26e3c8b70fe6306a662c08b0af5021631186270b424772041c43311ae0c947cb819d22fd020604280830102004a596c433198d2b8e8cc8c929523369c3fe85b30ea129764868b4111e6235251ec90d114528ce15b830a9147228c62949d387423fca14cc3e31e2e0a6413e49838bca1e6c2ac496f86121e6c79b49698f062b8a451cca11de5227e1448f028d3f22ec0a781d508b21ae407d972312dd03de18885f102a203dc064914312d2274a020c30f0d3d00ee4c98ab51c21004e0098a5d146500ae2308393061e2ce200fd6b700d1004e414802b003e005400b8013008200ec4c1889f147a228c2ab84b50a46244c91390b6947b20a44c1889f1956007a44fc02b003e21f4536888b1112227c85b89530d4a520426386d302661ba24c1c829003e00ac51c813513064b0c7688949216d260e00f8829094a005c00a801300761e74ab3413594da2992015c01f002a005c009804100764b747fc8a9127561914915802b026a04fca9e81eb293d04d600a8013002e007c54893ab0c8a0f44915402b8f2e260a00fca3d110a21f400a8013002e297400f9059026a00ec96e93ab0c86191c548922b0bf62dc430d802b277a1adc8be88b711c22b246b5889b07224d5c09e80e920e5186e07381e7027100ae82c80150026005c52e8a3d2756190c5488647245600ec0208a5f0bf6221443e813525ba05bc034861b0aa6291496a802b1b8e04e2015c017002a004c06380e920e64d5c01589b92d56100cb1892c308fe0fea522ce730d4a0af45a0461b802a004c00b801f008200ec96e8ff90a0e148c30d861f148a04f41c88c5b154635dc8cf94eb18fe2d0252fc5df165928f682c92c5002a004c00b8a5d003e4eac3218647152248ac52f9073198a28f252fc017002a004c654958301d219f43528b710c524b54459852318d2291251ed47d24724b0c82c93ab0c8e48ac00a80170026190c54892c514ba007c09a803b25ba0c3c44d8aa3155a34cc4a69443148a297c09c81d129024b549e68c7508c222cc9de80b314795206352862694bf031c07389b92d56297aa3ed2c320b24eac323922b077251f2a21c017002a004ca21547da0b24eac323922b002a005c009864315224b1409a803b25ba3fe409f813d070a07440f380e908a641cc44d8aad129a12b49e68a5f8806297c352939ea58b005400b801300764b741c88cc525860e841d29073245604f49d580e928f9331600b8015002600ec96e93ab0c8e379c9154a5d8f36005400b80130082520209ac015002e004c020803b0ed62974962813520b21dc4a49413594ba4b143b58015002e004c020803b25ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c5938078aebb07ac49684dcacc3168c9269660aeb707ac9195755912237a491d9754aeb31adc84f55a78d4a569aac7c3c52b1d5d5e2e2921aaeab1b2c00957538af20202928d2510cb50ca6193832901015d4633e865cae9f5d3c22184451a865d32ba7c90d198d2cb60728b2cae9b3c0c5a04b2d875e0d721efcb2d0fae490c663800d033e0f7aba5c0df01015d0e3659742ae9321ec43f9440ae8f1c043eb8cc711a6067c03482b921595d1600e850126c95d0e3668012ad131de4b44433386660202b76c5c7276f072c0094547848e1e0c6fd915103924b349db870b048e1e0c8e8939b00260bfcaed96ed0a8e5b0443253cf87724f3aba0c03f18655cfe4939030ae7b486c2e287b285af218443185dd24360b5c3da573b90162034009508ba496422ab9cc91d1fb15cd648e88d2ae6306fc0de838ea20b441446155cf8eda1fd4ae78838a69b1bcc37b823a95c7280455d9329128a2b8a779c0891de533ae5d78ba917762e945d68bab0d6e1a0498549dd963a2fac8ab8bc4914f24d42848c92908b1e6c63e48438f9e1f443dd84530fe220343d0880b100e210c4228849108e1e7c4048013038a07340df9731114e33ac6148c31269a27741c683ff110a21fc33d936b114a5ce24eec1bf09ba27741e68c3a93bb114c1e594a3186230a43b789d913ba35dc66093952e06141c2948550a69b481c692838ca40f0c941ff4ceb9012201c3e887cf101a202c0099731114e06fc0e28849108a210c3d087f10f7633ac9039735071a34945f2838d08a62eec1e68b35269a49c2b9ac7d10f9e20343d088071086211442488091016004c0e29731114e11f4b1383ff04a20c94b608bbb206231f2903c4dd071a589c1ff8251064a5b041384ceb901a202c00988b119d53a9e18b8fed1f61229e22987bb0fe2210c4228849091a5cec75392071866229c6154ea7891a481c5f248a78de6123422987bb0fe2210c422884909065cec9038bf71d4e229c61e8edb0ede5cd455d4ea79ae630f4817876f2a0a3a9a903c48d166a33ae0df81cd0fe21eec2298ceb0cfa481ab9dcc3f185230c4a258d732e731bcc61f8c3b11c61dbc5649735994a29c46b58ce70e9a226c108973384660e441385731837e0734b96d24d240d5cae2f88c12a69b2aec55a8d6b1a1a238c9a68c3d18661dbca41572591025c8e3d985c50f6d5c863d987b90b2e15ea6c5cd8b1ba55c7e0e68012a50710649415719a1020fea030c48b00c15c5e073819f0c4d5c16044808b093d5bae3ce96ff2dd62eeab7fc79d078e247445756eb923a40c2b74c9db0f7e158ab72c1fb0eda1bcc33f8683053a256c8ba89ad0e4a457419e96e4853b1db4b0d87c105395b960fd915d061e0cecb498238ad5b0d0430c568387fe0fe40e284a0aceb1fcc90e4f41911a3d02b39c4930922004ab38c81f0025247e48f8dc8acc30fecab8819300d1413e9a88627209e59560708080996f2d8465b8080991f10646474f4b9e964262691c6011a45589e1489626ac631ffc23688e2a3cb24b48f24ff58df23fd2b15c489090e004aaf9d3a1010e0b72a85c5ff0bfa020444093a78a464e9a9fdc5390a2a1542868d0d117390bae009824b1b6e207417553b98e16092c7bc8762a0db1dec8365351a6e64d429c2c1bd0dcd41b6a22906d27c54d4e8a587350e6608bc98cc52500d14af607592a38d4e189a836c5ff0bfa0204113906c90af1df442b5221910a4882940caa9154238fc686883b2b3230e242fc85f182d0cd6383859726a60cd291fd23115f948d60e58a34a2f321fc1ad516f9036424640e80129e8f11f40094f3580ca018c21d80e527f61fba76ac069060657c26f1cba3073a2f426eec6030c02020252ccbcb073a2e724b4cfb511c1217e3b98c1a90af1bfc934405980b21d7c2d085a310be215c120821f0e16083c3d0862310fa3e1242fc0e30bfe18aa42cc89327724eba42bc08100b21d7c2d085a30bfa188a3afc3bf1f46449c7b940598f1201622aac8850c45132e72786b72501016602c832710fe22140718707257a145429c94a9066b1e7c3b040598e0e1e24265855510fe48f402c9385066915561df835d1daa49342d0862a899721f444285ff0bfa45e410f92bc866b0efc9be94951daa1fbc403923480b30efc9be80591e0a378cb32888506520cd428a862a84b307142694137900e1c1c3e988650b221ec201fc783100e30f409b803f03ca30f409b8783099633ec120825914b2511a12cc78319f600fc383923f048215543ea8f9904b2305236ec15d0cf11556403870710ca1b7436b85dd0026155498c96e48aab1c1c95144cb8bca305443e8c3d026e00fc3c1880710ca3e643ea82598c86191c603950b174500fe496892110be215c182803f0dc2096403481e710a10966403870704b221f43d88555182909663c188070e0e096467d403f860a201c383803f00d21e0c265876310fa1ec460a85950aab164c3218623180d132e18288070e0e00fc034878304b309643d885930ab500fe18295cb17a22fdc1cd8c3f0f06201c3838065007e022426587b30f620a4442c82590ebe377443e924b2436155242cc783100e1c1c4b4876310fa57ca265c30505da2fdcae58bd117ca2cd4626831708163e9c8b789ff046627ac8489630807f0bfc17695cb17a22fdc1cd8c3f002600fc5f2916f0466) (ReplayFast.packedGroup 6 0x1eec3e787d7229605d432780b306fe082c00a80c501821f6ca3f80e10fb2092c16f8c3d18be2a8c69988c51db649c42018bf701be2eea16fc7bb0f9e1f5c32780b306fe038410580150496452c0ba80c501821f6ca3f87d90fe64c0c16f88e315922b1c6b58d3318be23149388bf308062edc06fc323075646f47bb835d1df2037cba994c285bf082c05980150f761f3c3eb864f06fe038412587f32606452c0ba80c501821f6ca3f87d905be2fcc1938ab51a1a23843598b6105962edc19183ab224e0ec67bb974b06b90c9e462927108062edc1918b2d28890b7e236846f0fe6317c3b88aa91d6a457c71f8cc11d46025c3a8803914ad092e61f8b4b170630eca738c5f0ee22aa45508eb51c7e343475188e321ca11bc52b40c581c2092c16f8c3f179e52e418b80c485bf0b7c5a78c3d25a22c445e88c5f0ee20c5c5518aa9018a34cc660846908ce495c4b187f522be16a43a842df85be2f3418b846b01890b7e3f98c5f0ee22a8c5548aa125023ad46998cc11a1a025492d9199219a1d447a985d315ca4522125c0e115d22d7c5f08be317ca317c3b887f315462aa45508eb5250234cc6608d0d24b623148cc87512b163d4a070ccff166a2f8a062c36f13c22ab462f96d31879005638080c501c215dc3d3879f05be00541258fd710fe088410742df81c21e7c06287db28fe452c38081dd0d92492c43e8fd7040a1dec6f8942b0ec1038606287db28fe0dfc38080e105be1ee481d832701121b149719248864f0054a8d8fd685bf031440d94870029038614694a0818b1f6c1bf914b018a0b7c04080e121e90b7e2fd85790a3a1a82062c0c5208a0202062c7db28fe180ca46914b02c2082c33c879f0fae0dfc3ec87bb02c251fc30186750d9202cc35982df10fe224c19380df018a04540f391bd0342313420183b118765b3461e43b18d6602ccb67977c864f19bc1e183270c862edc61e8be107622f32193cbd51756301c488832687872eb460a8bc317ae0ec62358327881e5b3216fd6970025082e3ed947f06fe452c3eb87010416006430181610cea413c093888b29fe221c75880b712561b6c22481a084171f6ca3f8701041602043008b610af25374827812711161de416f94a084170dfc059914b0fb2082c3638327044e499c1e483c307620e3466c812701d643d266cc227064e1c044458cd90ef24ee4a0a81131bc207740e7420b8fb651fc1bf914b0fb21c048ee815d21ea049c44587790416221c33892c910363bdc24d46c78fb651fc8a587011c7621f42fd81270ef2505433b85770f3e39a47f186c7040a00546f881dd2855505636486c50cda4b260098db7294138ee3ed947f229619e4a46924b0f3e004c36381272cc638ec87a46c784961b1a71dc7db28fe31240784b19a896544c7728c4d2d022b2458c8e5d29450dfe1bf8e3b208d0dfe1bf914b02c602cc3ed947f0d921b14009828f28b615e41999415259230f460a864321ea301a964c37f0d921b148a581630fb651fc009945b0af20ccc14794150fae1acc964978798765df6609864321ea3012a2dd45928b619e2b67d6cd288d55be0599446a8b3253c9dd8cdaa5931eec2bc87a7066610041ff84532d9d38ee8a581630fb617ec9c986790af21e9c19983ff282a352a1bfd14b02c64b24b13819f01661f5c3e787db2ade0dfc3ec9273125e38ea964d14b02c6348c19987db196e5164040924d033a180c9645459996e51642bb867b032605ac034851b01010cce1988332acb707ac3734de19bc2004a9b3c6610b02158a306c87310de230c3068720a6c3168c26b84d503320adc03453158fd6149435685a4a45730dc45993670166306a88ac0e926c1399e08c922b1256399c7298bca9ccf1e740238dc907a22fc439f83652f12306c7338f01222a04d44448bb51802303c61c95572ef9399ebc48c1b06ca011cbc38bf10e7e30b461286f31cce4c545da8e59181e21ec43f88891872555c59286b7062e4c2cab08dcb0f76100c92e942f293f0944a4f53159cce1cfc6168c250de65e1cbc48c1b11662fc45a18b0508320c3c1c98e112cb6369455d8ac1018e085c10a8995129a4c547fe81d113862e12bc4d78717e21cfc5bd8b43160a02cc09397891871399e6e4978717e21cfc5bd8b43160a244c61c8e671836049cbc4d58321ea2ed4063802a9ccf5e1c6e48913187219f439f8c2d184a1bcc5f88b7b16862c143408c011cb2303c43e85f11952399a8e2c55f2389130e2619228af0f30dcbc2c91d1b915e0e871843519423c144695781916e362abbfc07300ea2002bbeceeb123a30da7d5c69b2012039c9cf4da59b4a0d1a7cfcff308323e7a744ce891c210aae1e385fb055603a4654887f28c63eac1af56a3843a09e2647d6a3191e5b32bbdc81123a15a06b408b8d174a0e7c5df5779975211845dd525991164962bbbc3bb14715dd60cd82b906b2111a456c3d111595dce8ec8bf4aee30ba4009416782ce2e8a795c7c508363caab4dc81f1042004ab40d69b2d022ea2bb7c2112071131e26388a89d4f1154753576d978617c45e2576b982a17c461049119222301a281c2af056a140abb4cbeb08b62f62bb3d1f917595d960628080aec724040e688feaec3122426c410f97ca0c445dd403d821e00f2523ca47180d44c660686b718310b9e8988c1685b30b9c16c8862aebf)) (q (ReplayFast.packedGroup 6 0x1a54adb846111d212948158ba728963ed434a948710e20d945ef94f71cee1c1ca7f8bdb126e316c5518d791aee50cc556894d0ee61fe42308ae916be2c9ca7789ab135e5d7c04780ff034e56a454e54ff8e5a41f410884031dbe20c478354ef8fe611843b98c5b15462a845568d77190625348c4808f29832dd411d502ba8963ed434a88dd290e21c4436836515d22d7c59387e915be2f7c5e98c4d29ee4db438387f10ff259b43dd801518fe2f6c0ba877318b638dc5518aa915422ab46bb8e3f190625343909517231247342838b7520562f548ba850d01fe4c92a43c39b15be2f4aa3dc5b50592258aa2dc22b1e05216e42d822701e150563ff9414992b56ec5ae8c94a8671f0420a821721f23202785c4651e15506e3fd941588c6238a9efc3a10d8f316c69a8c7484ff1b1c481420384fe080a27fc77d09fe3d829eec315019e0d2a308c86f10e621dc30853c1921a1b1c86b8fb9ae86240a642c9af04752a7681f87230e420854453493791ba31349748c472782321449b89ed14022b2444d96ef1f66590c4ec8d791f722d0c5bd8bdf2b3254545f880310b6a3c5ca778a9d024605da7dcc8dd189a316c5ed94fb17da20c4b0a4fb3978e1dcc5e54937a7822b2450089ed188e237462692e915462a846bc8c831f72545c5de8b23178e2e945df88b91c3658548728405239e085425683db126e48da642d3c11592311c46e8c4d1f66583c5ef8bdb177a321462d53c1988e4ba446e8e5d1ad63ee4a8b8c5b178d4ee6384870b29c14e969389101a2025612288c5110c314e0e48d8c9ea2b701648ad52e38c4e380c06e508981e2221a80dd69f2111259680d8964853b015414e52c9916a4e92261c39309854a4e2f994c0a5072374ab05281861e54ba93fc6f32b9d492e059927e917b02cc45e4e7f816639fa350c5fb0d4140861c99020a1270c5c849521f917258c28dec39f25050b8e05982e2a1171db4b0d4b2d86462cb27e7c8072acd381e3528e0683ff1a940ff4e578eda50ca030c32b00c131e640c8e568bff31e4071432f81663f3a078c5fd065d038e19680f08103038c040415f82be02020acc159010105960b2808081b3036404040dd81ba020206dc0db010105ae0b58080816f02dc04040b981720202197c5ff010102d605a808081e30cbc04040bf817e0202050c0a10101006e00d80f081e7006c0794171803605c20b7c01b02dd006600c816e82e700640b9411180320442089c0190225045e00c8116a09f2e4c5cb91d7174141168b88bea9fc7582c5ff4fbf84421e541384f35a6d630fca738d4d11c5299e3eb8c13061630ec53386471741299e3eb830b1876299c8a54f219236318686b975494cf5154301c0e70d4e299a193c04718c10c2e062914b0fb61f5c3e787bb05963a14301936b06162ee460f8c13187e1adc6c892f917ea2f3c824946101ea079c790430b8f260c9c1e88feb2526079c023830a9d1330845e88c0717ee1a0418783931d110c2e51a808706164f7c9d04327a6d6364497c8cd919d63cd49ee83270fe63efcb3f4fc98c8a2fa27dfcc73156a343447184611f7d3cd66038bc12d862f9a77ccc0511662fea77bc3331b753a163c98e69aa1654fa71dc8e12a4e51ea6f0c197031a589a6d6ce67173916f62de86e89a9b36b461f4cffaef22e9266ccb0516862dec61b8c391cce2ed45ce8bcb27062fc4a0d8c00960f2fac2f58be694af487c0094911803a14f23bccce92a7d02f605e81128db7031c33e862c8d8f435c24b8d4c8c071e44b454469922622247e4890108cf2084ba143c395f6230a1e0cb07166202021d8c6b7178611845f4432798622f245f78bff281244c498542cbae922aba125d40917fd082e73394be82c348f46f040c5a17e0312072d47f2115031610587cf02c203141c8820b002a0dfc38080e50596459c5db40e5841600543eb87cf06fe452c3ed87d92aa602cca3f80e10c9e55bc3dd824b01ca5152125c7f30ee22af455a8e3f1a1a20e447094450b9e1acc8bb40e5aa6a1eec46187f30ee24c0c866927101ca1a242c38be717563a145e08323237a5112072c17501ca2b6412582df8c862d9a125c643149d03965fc8be9175a3cd49e040c5841602cc00a87d70f9e0dfc070864f229605d43dd80c5006e058412580e518262bd460a8b6b182230345eb8c5f0ee21fcc5518aa915423ad46998e3f1a1a3a8c8cc90cd1fbe238a125c0e118062f546028c0715e22d9c5ff8c4b18be1fcc8af8aa31a664334a0b88c281cb1eec3e787d7229605d4059837f04160054062803702c203043ed947f01c21f642f48643187630f45848b7f17c230bc16587f3176e4c0c5f981e9224e092c16f88e115922b1c5658dcd1a6638fc8cc90cd192627045148327008a14bc320944501ea03941e0813a864f0bcc41e42df96fe2c240598c3d0d661b0435f8b6112c6495c55a8d0d0ba62f3419183ab0761092e11b8bcd045a50f2062c20b0f9e03140b0cc0121b230d206fc1610101031600a820b018a554c61740c5802a1f5c3e780b304160dfc327914b02ea1eec0628c0317aa30146038af116ce312c62f87f31546457c6998e4f219a505a062c20b01661f5c1bf80e1229605d43dd80c515d22d7c5f08be317ca317c3b887f315462aa45508eb51a6638fc6608d0d118a466441d87511ea60a7c92d9148818b) (q (ReplayFast.packedGroup 6 0x43e2b9ad48700264c741219652ada71e2470052d3a10242626a5c35f045e352c314835d0a3a0ca21afc35f25a60d8ab26c0d7000a5932b67c6b50d72259ab61d6751cb6364ab4ec7891b1d42464a78fa5279605a4848568b916e1fe435d8eb4a5a7220c96983288d5f3c1422186ae90a71c1442946af8d5e3c146a1822f2d160d84b46c8830652147439c568b9e0a08bc3578d430c421ce4112885294af5d0c52b567f923a228ab36d36b2091586e1fc961b07f958c63fb968cac3705bc199560b8806103c1fc83ceab9f1ef476d55b7920223fc2489742a57323fc95c9742ab534f4cbb192b9002504ce0998ab2ab331a046a4558b972e034c5fd5567a08e2eac99e8baea20344047224e839d064872982c7970bca21ac457826b84d64c12ab0c5b1100538960238e250bca13142ad84f301b6564c09e42d38e9e0b4c3a5553f88ca5a72a97c3af20c14a1e94388c6aa4f037409e551b925a0c2498f5515a6e6017a98fc5e5263d3e4e3438f92a9ff4dcc87d4d47861e351c95054f7922e3bbca77d74311fd280e20e8f5311ee2b3c0c18a02909f078c496884f0bc657d2a61c783048e4742a58cdf50dc9525e4088864a90f12042418012a89724b489384d709aa07a41838068a6b35d0c48240bb8176070c00c40bb8176070c0b752cb90fa188a7eec87b1fb9384e48d8e12a577078cbb051b39b4e1ff48d95203a59a0e1a884c789018140ae5d383cf17c22ef497494b0a0130e5c18791c69f170c3c1cb84211f1634da7d5c46113a53dde35e846511c93b863798d771a66281c6af833d11893ace0f5892d1ab13ac620c91d69d471acc3764e41aa164d526efc2111bbd244e0e48110879f0f3cbbb83cf15d22d7c5938bbd1c822474489892b17c62f946268bd31d462e9c1c98ff31cba388439f94969d4749641e74e77967a0202720ceb1079d356e20184ae91f324ac75846cf8d7e356a1e7c8f9079e1e447f586ce91f32e3c47c8e85079d33ce07a864099cb1e2c6794a4194da409248fc5ed2cf63ddc429c70301010f3e42983ce909b438c4269242879f247c5de8bd7079e42dc5f18be515d22d7c59389270f324bac68c88af17a62e3c1e38041174d247e90a83cf97ba372c5f183cf0d4a247448f887d2902188c46b88d303360af4884491f879e2b7c367891d098d0f3e95d8bdd10a60f3c36748fd924e22ba429c91f17b6214c47e491f92123aca1e7c3cf1b96247c5f1493791123962367c6cf17b22f7449b978517c524de45f8d1917c62f7c0118bd307a22ba45af8b2719ca2f946e587f325f23c0478a8bbd2e922b245eb8ba71cba17c432a46cf97ba2ba45af8b270166049c1558be5174e24dc5e986cf17c6346487a8dcb018e4be40158bbc8d9f598c1e88fab2176402463f9775088e1b3c15a92ca926f02cc1e8935925d62f8c09a8dca85570aac09348fd97ba1c445f18f0f1b95184610a8611142d22b62f2852a8e5b07ac1da84da8a571e6c7764023804603fe5f180e101662bea011c0ff0e5a2f94486846926ba2e9c2958be111a6222435486a52e8e2f545ed8023194e2e3a295c72d17ca24340598adf01fe22b478186a90a562f6c3808cc71c820abc15c881f0f6e485c2bd452b915a1a945ea872d17ca243456f850317be2f4c9ae8ba708d22ef41c9887110da2ba45af8b27126e316c5518aa9155a35dc6bc8cc1129a2c0c8798e4108061fc440c8821103e3c1c4dc8bdd14820854067874b09d65a4c0d1805d12c614ac49948ad8e5a2f9407f8b408e5b3ed434a80ff2e6a2f8445689210e5922b607f92031f6903fe56f80ff08d22f947da88ad17c22474b9c8ee1257523e65ea864517ad22b607f846917ca1f44396c1a72a6911a644893c081ff2f4c63f81750fae2f6c3e887bb177a11a45f08937290e03fc486872d08a639045eb88f9205503fe4368bdf17a6316c5518d770e422ab44a68aa1190634345548e3f1c6e2ef44388b5f164e2f9462681a701fe545c8e68bd5036a3a8c28693248e5b1eec3eb8bdb10da11a45f08937177a521c3e88bdf17a6316c5518d770e422a846418aa9198238fc71b8c7f02ea2d7c593935d174e085c3968be51c9a2f745eb927f16264c942c2915f0fe23902396c1a70e5911a663f87df1e061f5c5ed891d21e64d740cd8197174e23f42348be51f6a43d45ea8127004622b45c748fd871a390447e86e89c8302cc57d8be321e6100c281935d17a639043dd87d718fe49340ba819b1cee24042298bd7205702cc57d8be327822ef45ed90f308062f7c9ae8ba720562f8472c8b8f098e008c5ea502b872621c44368ae916be2c9c49b8c5b1c6e2a8c5508aad042e35dc641894d162632ccb2184ad0202076454e89989cef2f6c5ef8ba710e221b45af8b2710fa2224448888f17c2311c6218c5b1c6e26e45518d770e42141c3b2862b17a9390687980b311a65d3435582af1c824ddc43d93d28a0702cc3e888091b7e1aac78186a90a0643ca6aac19b18fd24de3b587730ede2f7c5ee89210fa23552396c8b92a69069e45c8bdf1f6a512c438886d0bf61a6c56f81a711b224dc380872d2eea520249bc69b11b2100c56f8bd30bf62f6c3b99009298639dc2b883a1126d39de06394c3137215c449bd5cd174d069e56f8bd30f76031463f8bdb2cc61dcc5c783a518b62a8c6bb87210a0e42ea07fd44b1f6a) (ReplayFast.packedGroup 6 0x337a583d2eb17d52b5e03981548eff1dfc56b88f9024d1dfe56b8127122a35e4699840f06222f9c58394e317e21dfc49388af07220d24069873f17212c1e093888b0e7a35e4699840f17da3ffc37f92710f761cd410890c11db12b5e48a8d33117e2b5c8228e4495af23e448a84af1af22b5c5838bfb182e30645f5892b162a2e5cba98f4117892c564958af917f622d47ec8feb178a1e2c75e8a4d18352c1e48a8b071b222f9a583cd33081e475a56bcd33081e2b5c5ff91d718312b5e48a88b5062213843798a07160e2b5c9758c1a95af17ac9758c00922b27ac69988b506223d6c22d91950f7656146da827b122a2b5c58a904f1c1e2ffc09386f32fe62fea707c45b13d634cc7ad8e0f062217ec96491950cfa1eecac2827b122a35e4207879920be3cee455862707223cea82fc87b0f661b24b9d4e0f9a6646547ad87bb13d6116cac2827b122a19f4707887b10fa1ecc3db880b2436188a707d21312292c566bc840f062218147078b15024e413e3839746962b34cc20788bf1a32413a56bc915105234cc8ca89eb08b636d40be8f5b0b1e0c442b384af1af22b5c67c910c95af34cc8ca8f5b122a0e7c41489eb08b636d40be858f0622159c68c922f21492456699919513d6116c6da817d1eb6163cac283110ace12bc6bc88b5081e245401280a512be256c4ab89a7137625e44c28ad7162a31d482f8ed9073e035cacc860f02aa01cc1008a06a0bf07cc10d4b159802383c6d64ad79a663d6c8ca858f13d6116c6da817d0622159c257840f116a35e4ac28915004a256c4bc895f134e255c052860501ae0e7c67781f30436445c3de8b432dc6303a48ac349069a0e7c01381f31b5a257c63a952c895f35e469988b5081e0c4404980952f3e2d9c56b8b7f122a2d8cbf88f5b08b65f2c3dd84af16f627f463a8d0d16e62c5438080c720be0d32bf8cf0f170d5f2e48a8b632f3e2d9c56b8b7f012a024c6bc840f0622116c25789fd1a1a1e6458a80c706920e4447e4b1596d647e487a8b6e922b2b5c5bf92eb122a031c56b8b7f19ee2d6c5bd979f16ce2b5c5bf8d791a6622d42079271118e1eec3de867d16e61c0458a90ad99de417e10890ac962b0e545a98f0110fa189a48acad716fe01bc036806b009a01240258d791a66103c1888349069a0e4410892eb16f633dc5ad839516a61cfc48a8ff7170e13845b992710f2629943dd887b0e692b5e6bc840f0622417c063834907462d4c1d08b63072e2d6c026804900da01bc025806b2fe257e41a6821504220e4444b979f16ce2c5456b89eb1a6622d493888c70f761ef438b867d16f6281c18497cb16de195c7fe89b720b95f2e66697cb01ba08fc13857f38cae281aa77ce0b29dd417e82f839107420e8c5b18d8d16a5417e699905f16de35e4026804900da01bc025806b2fe257e445a831119de5fecbf98a06aff71c5c93857f98f0649da82fd79f16ce34cc45a840f0bf6417c46357f1af3e2d9c6bc8d33116a103c18897f116de17ec93888c70f7619f431397f7818e0d3410897f58e02498abf8d7f12fe717c45b557f19a6649c445a8311140e1bc4bcf8b670f764b72bf7c52321d55e7e6998e450c0a35e43408b6f2b8a2dfc093979f01a61cfc5a9579f8c0a049c049979f16a61e1cbbb8feb16b640845b1579f8c0a049cba9977716b5445e38b911689cf148c314862d110219f4bcf873889cb139427357ed984230fc9b597eb8d0e34dabf4c9251fa15f9e05997e5982a02ccbf18c3d0d22565abf1c6912fc3049c3c382e2afbf14545aa8628ad7f0f1cb5f57dd96620202bedc3b924155f3660397cd18795f662058d36af8730f4be18bf6afaf483400957d586660ffabe9c0c50e02498c115947eafa330f405997cfaf9a1a4460357cd81664ffabe5c78301815f261948886a8770c8ca1d57c788f654042b89608af8b341442057c3883234dabe0c701018a498abdfc6f72f7b0c744c9552d934e086a65fc883061a32fa36ecddd033e066c36e85792ec9093e449824f2a5a0e22704c69102d21b2470457bb81ba18a2bdcc01d0e1e5e4ab33c2b9033601a2a08cddd02d619e4b338cb8850720343d9828328214a96952966eaf6f23841d888e285cf38c417391310d6e5ed62708c1ea81313843de94091c9d5ece3228dacaf634dac82380e0af5f28b499e57ad973a2fc45e58e27181d0ec61d891b4af57177c290855a9e5f3cbc5fc57a98b9216fc2ac573dae7a1edabd3c7912f4b1c0481c87d72a221ccc90d85210a2e022c8c0979292532fdc3cb892920615e8e1998886af4303a483086290a3e49b279ec5fd0c4e188c0738c7f1e79352e0748d4aaec75d8c5e8579f8f762322bcec0dd0c4d5e6e0f195f4af33141c8d05797838a0062bcac32507820a4464e9626af271ecc3db85c50af55e467bc8826af1f1a0479cc6b71bdd0b961fc8f392d060b943b1578d92a6049abc5c3f9091a5e262458012aefb022c04386d2aec70c3c4c9576193b630ca6f8c88b1be23f5abafd01f275d37c69f1852301e208146f850e381b65d92843c08106b9131e23281d5279904ce48e88a90d4a421c87184c70c5a04cc7bd57558be20e541878cf4837303ec0dc54e7a9ce30c2ba9c40f25415d1e40387b2ae83225c3b79740997332e4ac686750cf2170c0094cb982d232e2b9cc08b047a0a2a864c41f2192)))) (q (q (ReplayFast.packedGroup 6 0x34cc93887bd116a103c463858f219612bc4f583111282257c454898b134e26ec503821b059a02bc0f9948a95af34cc45a8755081e231c93889eb0622183c0678a0702aa06bc56b446d9a6622d420781f7118e19f4938858f0f76432c25789eb1af20c4419b8ed9069a0e441d18025030e25044af895b131625ec4dd964d0c1e033c5038ad708a608045a78c2128d233340718dfb23ee30ca100c46d08de0804a9b4ad7ab0a36d456b8200925334cc45a840f0efe231c938858f219612bc4f58d790622193c8eb86872ae62bc4597894112be256c4bd89bb08b23b641a683a32c99116669988b5081e231c34392710b1e12bc4f58311125231820fbc4af13d635e469988b5081e22fc18880b3162a07dc93888c70b1e37a47058cf919de0d2483d82a51282257c4c5897b13763d0482282cd014a11640aa91d721fe39bc5fc445980e611647ecd0572b093d0669988b5081e2c540fb88c71af202cc6f48e0b20f612bc1888cf924e2163c67782a50c0a293c4af89bb134e27ac16686571d3f445c50342cd916a103c18883dd24ea0b3482b4e6f8c8e37a2705c8b5081e231c93887bb117e0e845f890450f7a2fb438092dc9bd337a469988b5081e2c543bf88c724e202cc61a95730f7a309c38097ee9bd31dfc0fb8bf31a6622d42078b15118e02cc60e868724e2163c2578b09186a432c4af89bb128225ec8eb89eb1af20c441cf964d069a39bc630c8a9140d2b5648d8e0b1fb107de3bf855f123627ac69988b5081e22fc1ea81f71e422f341ca8b9f18c2121c7529743103e2b543dd88c90cfa43ea630c39112360cdc0f584db09ae0ad4227819f05fa5d0c37441f78abe246c3bf8cdf185e31840fb4cdf9236223c40c94ee83ef35e467780b30efe157c60e8c110be222d41888a0703ee2f3458a8c3516122d1c2578a0513d634cc2078ff519be232415287c325ce052c1ee94eb0cb9337e2af877f0166307460885f1116a0c4450386f3184e35e42078349018e33bc1088d3309ce55ca2afc91b162a02cc2578a0513d635e469988b5081e0c4466f8cf919de3a7cba18de91ca23f6443d8f411686306c5e58c2d181e3fd42f88a0703ee1bcc612855f103e24142298ad52b0a36d43dd829729b2052a2afcc1b0be22d0c10888b50026078c80c88c90f760a9439c92e724361edc13d83db07c24ff40a586b50abe196a7ecc91b29de48ecb384f419af20c4467c88b51a66432c257840f118e49c42c7907b00ae29440598f410d1a3d963218c089e8322d469990cb081e231c938858f095e35e41888cf920f6257c4dd894112f619f41a480c70efe27ac8eb964d0232191c96c94449d3f022c6bc840f062222d46998cdf0692246c4108e0b10f621f44638615162a02cc4f58d33116a103c1889271118e1eec33e89152436188c8758cf798021ef45fe4cdf92360e444638cdf2e86121c17e84db03d6435ca7e4cdf8cfa246c6f490fb29f92c5669992710f762c547b28f411d3e34cc93887bb122e202467b8cde9ecb3d0474f8d33116a103c46392710b1e20a42578d7906220e845038cf920f64324916910c9e833a7c69988b5081e49c43dd891713d60c4450386f110121ecc13d8f4128320f6a7a0c311081e22d44f589171a6649c43dd8809118e02cc48a88bf208a19f436586cd2996486c07886229d3f02cc74f8beb0be22fa274fcd33116a103c46392710b1e02cc3bf84af13d635e41888e9f2ae60e8470d8cf9069241ec152860f149e256c59789289d3f1814737c0b30efe39bc69988b5081e231c938858f095e27ac6bc83110742386c67c907b054a293c4ad85f1166624a2737d0951839399626a940729bd39165fe8681182d383e3798c0a9a7f1bc45034c6f968e2c246374cf791224ae266fc77f13d622d41888bcd140e1154378902d2b092c5648b89eb10122b549ac85e5295d2b5622984872b0a5d0c13d925f11fd290643d89029253195c7fe81f324e924563da87b104f621ec73783da8eff3c3c3bf48a9854a4ed488b477f8efe1d6c6998c2b24e21ef461c87992e7d1e4e3c9875b1a66103c7878c2123ae301a3c9c75b0f261e1c171875b0f261e1c44597e31af2103c18885fb1e751e4e3bf875b016630acbf18d791a6635dc20783111866049c37985fb0c4e188c0638e6506923cec446927117a21ef41c9892918711dfe97c877e8f1709ec1048e9f07b51dfe6bc8d330efe1e4c455839124e23d94677477f8eb635e4699887b11122f443c9903124e21eec39a8211255e24ac5fb475b9af234cc20783110efe22a41a480c70eb621f4831475b922a24ac69f891512561d6c3bf8d79081e0c444548349018e43d448a8cf70f1623744f58d33116a22fc43d887d1116189c31496790cfa11ac46495850f7609ecb9e48a9922a24ac3bf8cf70f1623744f58d33117e0cdc1c888af115221ec4458a412cf211ac1ca95851b5a09ec56a92710cfa1eec3db87b325965754bab4a419256290248ac78b0efe24546bc8d33116a103c19b8bf124e2231c3de87bb0cfa2fb47018701215a0e443c98a6525f21cd443e968104425e723c5c77f122a35e42078311124e4bac66f8bed0f1622bc1c88cef069208440638b1499bf1dfc8e9891525d62fbc6bc88b5081e0c443798a07124e0cdc68c8d732d022fa41a485f1018e43d45f54b158f16339443d887d2546) (ReplayFast.packedGroup 6 0x598c02380dd2d4601a20d7c5fb16c219cc19485710ebd04962bc8332800707dc3bf8071187a0cdc0d781252a0a000a092c1f7059a01c461c83090efe30f419b892d024a0e441d1946917461cb4a43879b040104960fb82cd00e230e43bf8c3d024a08446bc8d331aee22d420783110692031c184951b0f3625bc3dd96a111922e8c33e80d3180e139c615862d299e141c408939518650a5ea8d924d246506be0fb82cd00e230e43bf8c3d13d635e469988b5081e0c4419b88c702fa41ec1ee83a32a0a51a4229872d174501c669988b500e21d540d74071852e34cc45a840f00e2231c93887bb024a27ac6bc831107aa06bc0be907b0d0e0f7493a83a117d607cc5f38b2b17d20b5c38b94b4835f34cc0389271116a103c463858f024a0a9401384af13d60c444a088a91316281c14d846f08b62cac3c581af000a565214dcd33116a103c463812513d656146da81f305350a5e699877f00e249c445a840f118e163c09282a5004e0b3425789eb06222fcc22d95851b6a07cc0be895f14fa0a5c503829b8cae06ba14bc2a524a501c60388297024a27ac69988b5081e231c14d83a92b0a07cc6999271116a103c463858f024a0a9401384af12b61dfc5a38311115211640d78a06875304940138d3324e222d420788c70b1e0a94257829700e20a6c4a089e712f604642528d79062211ac45483a90692281c307963685371dfc1668c3513d635e445a840f117e0c4419b83d502ea05f483d83dd072224b40f58453298901c614b84a513d635e469988b5081e0c44463892900e205f483d83dd08a60c24236829a835f04946999271054a22d420788c70b1e12bc013895f137625044c589eb06224174057815500e606bc7ec4071824a009c6999271116a103c463858f054a12bc4a0898b12ae24a414b89eb062224b40f588a9140e356422995851b6a07cc0578657149e05540389000925334cc93888b5081e231c2c78125004e0b34257831116861e2c49486050eaa22a4a138a0692530b3460d8b431a6649c445a840f118e163c09282a50f76009c25789eb1af20c446008a4f02fa49d460781f305ae309438bd7f721e90b5e152802713d622d438b905d140e26ec2fa85f3127d0a5e166877f052e30d45a18b9d0f1619246999271116a103c463858f024a0a9401384af1af20c441d18f8f149d0a5e3bf893b173e24a445f833707aa0b5c5e68395052d0b5e49683b305ad0a5e49d877f173e35e420783110692034c8a18f8f168e049401384af13d634cc45a8bcd1e2e11acac281f3052e25dc464897912b6293c4d289390cae086c37a8a0692f334cc20788b506221dfc49d8d79173e0d240698c0312ee232433e80c70d0a414460e49778f76546a49dc9291af234cc45a840f117e0f54463893b20f6000a49dc92d066e0e4416b94fc800722d418884af024a009c699840f118e49c42c788a9140e0a944af89bb13d635e41a4860f149e1e2c32b800320b91e2e0928d3324e20a9445a840f118e163c01384af0f1524a649685dd011234cc93887bb2e760c24433478b8d0e11644ad43e181e24d12100c1eb04025d7216bc309290e3994a8d42018bba275443489d72e5904966bc8311081e0d3401282cd095e34cc45a9271118e163c0c381250e2244346bc8311081e0d3469988b5118e1854100429b872e24ea100cd790622103c1a688b513d634cc938829b07c202940a18567035e114c1008125118e061c3dd878b018e3b641c889291c360e5c1d18a0701ae1bc44bb898502aa193c16b893b977e3acca7e42d785ae2e4c5f3872d861211b6496872c85af1e3c1ea846d0e6a1ccc110851d01c65d94ac9803d17225cec49682d692531dfc601878b1a6649c43dd81250e023a72100c1251af20c44207834d1a6622d446381870cfa49c40638ed9059a1dfc25789eb0c1e02a4100829b0ace0f840d7865702aa26244bc80d70746414c60e42018e22061c2c78025221904966bc8311081e0d3469988b5118e061c0128ed90402183c0548929024a035a494cd33116a103c46392710b1e07dc25789eb062225dc4bd898512823a0414d856718560f84237865702a908066bc8311081e0d3469988b5118e061c938858f004a3b643bf84af140e08041d180c9168e309c8c195fa840322d41888a071a6649c46bc840f069a231c0c3858f0f16009476c82cd03ee1dfc25789eb066e24a46138b3b18564434a53829b0ace572c1f08c23014a1bec37c893b127e262c4bd89bb0402475c06b49299a6622d420788c7030e49c42c78025095e27ac1888e81142e25044af898b12f626ecb26905d0d022b5a3c5c2cd081e35e476c877f186a0e8c5ce8e1b17e20c441a680c707223632236c88110fa221407882210f165092166c4af13d635e469988b5081e0c4493888c72196163c494860508da1a1c1668ed9069a00944a0895f12f626ec092964c859b11b44f58d33081e22d486588c724e2163c2578687004e257c4dd82cd0cae269c1888e9e88db11b4699877f24e21eec3de88b5081e231c33e89290c0a35e41888c1d184e5fdc82949299a6612bc3bf8de9161207dc60192571366261445a8755187a24a420788c724e227ac6bc831118c20d3430780cf15ae281c10083dc9bd324a4236cd3324e21ef445a90cb081e231c4f5846d18c205f493a82cd03e646dc4db4c61804e)) (q (ReplayFast.packedGroup 6 0x1b7ea658f79277915a666683290aee52343628677110215a4a1b951128f11a86a7286098d9219d2267c0810c4d1166191927a87070ca43af425983c61b7cb9d944881cb01fc61e97cf018a30ac3dd82d717ca0e0403f8c3d01ca3e64ba082591776043c001927115462aec55a889b194a00fc1d18c3317461bcc9ca89930a0e18247f08c0684b301fc61e957701ca279caec8f9881cb031403f88bf0706039412c84cf291a19e433a8cd10af21e9c3d186c905760ca400983a90c4e221c04092ed1129096616b807f187a031445f82590fde15c42d086a1288d096616b8383077e0adc21c937d286e078c12c40e5870622fc16b83230756133ca46845901ca0aec21c835a81cb03143f780e500ca004c96f914c899f01fcabb8c3c88b30eac062948d0cf219d466894870ae210e415b8f5929bd0e0e03f8c3d018a30ac61c8773117e0b5c5f28bbb00062a8c44d948307220e8c5d181eb182a190c60385fb1e92011ca46810d28ba5cd466842d78702129403f8c3d16222e1c16b87bb018a30ac1c18883110a0cac192833317a251a45dd857908b219f4339867902c60fdc7cc87b918721fc43b98c5b29ba457c5518aa9058252842c38d771af238fc619908b1f16256441d445980fe30f46348e752e8230e21c1c2d707062204386870f0f461e940b596950cf10e0e16b80c518561eec1c0807f187a133c147847b07f23c8c2018427101a20744628c391866310455d86f3194a35ac640889b290608441d4838308b1133e16b84cf1bba1dfcb309609196e15c433c94dd02d51dfe2678ddd00fe30f423e93bd0aee1dfc54f87b907ce0fd465c93932add1dfe2bb8ddd05ae4efc33d96b1127605aa267c2d7018a30ac1c0807f187a0a4445e8cdb148e4ef4b9d93cb0b9616fc6198c410de6133c23c97e7291a19dc2f383e90efe087c7e544cf85ae598426783f8948f11f4ab148bd8f3e15dc7a38fa485af0b5c198870f2bd246ecbe3847d0aee4ef2236c57708da465c00942d7917a377445a947f066605ac16b95e71971279e03f97cc870301fc61e8381288d24ee2bc95ef2ae24efcbf38672917b10a445e48b58e1a15e466694a528fd19961df8a5a88db1c34387816b11061ebc2b8927307fd0e0645f936b070242fc6154381917e4dac2fd8b3500fe30f43488e09116a52349de847b070211642368c330e0e1e2491e446d8ede226c5518d772f324e5222cc07f187a0e4496d8bd128d20e74ac18ba2870321fc494960885c7116461588b50cca1bcc03f8c3d0ede21fc1718c0712521a448d0875f0a0e2eec3908cb515522af444d9483118a0e8c201846d17460e0403446658cca0ea245ac7bb0f7a546c61c466588b201fc61e8c2b0ede1bcc45a88bf26d6308443f887d16222e1c494893b066e4af494e875f00d22e8c5fb8295074a226c5518d771a6619944bc89a7043207d4bb58a0692f325e4343868512bd25e646388c3083a1f1c4af466598561bcc03f8c3d0ede21f43928d5f0a0e30e431195eb0cfa199249dc45900fe30f4615876f0de622d445f936b10fa2eecbb5877f182a0e0c44d893b154635dc3928ce71abe141c3dd8c390c46546c33e97c287072eec494807f187a0e441d19505174607ac7a480471d8e0e0c073826f12eb0c0c034493b842e085445f936b18421bcc03f8c3d0ede2c445a78b8711362a8c5548aab1a66281c660833d062a231cbf688c50d0a1ef438f8c9312ae2a04499852d268625d41699560916b5dac1718c07125222d40488211117e4dac615807f187a21fc3bf893b0a0e1c945308cb513262aa4087889b2a0a49ccacf493b925222d40488bbb117e4dac43e807f187a188c58786290cfa4dccb3382bb12760e04a8297c287030ee40f58f4907024c7249dc87d10f65f7cbc9492990fa35c245ac87d257a08a43c5c06926e635ba3bfc07f1776520cbb18aa088db21fc43e8403081e2f940b18cb888b31e549c083a9980e0b8eb16807f9b221e74b758bf7187e01fc20c83a9180e5f8417197b11842475c55a845910f622344458e892ec630cc10886f318560c2c39a4459875237b471643a99b222fdcb758c3f00fe106419b8b11169e11647298c3917a23a14187839318561ef41d48e59174611b463991c91576031c0648e5d21ea30544c680fd1e3611741b9903f0e2f26ac9a6446d87525bac61f845918723a1461587bd00fe394c5e8830f1b222fdc20c879d166a4dac34885fb234252347048f3b0a0e004c4e895a1196a5d821d4d6eb187e116461c8e8518561ef46c88bf700fe394c5e88393066e222c61983a926d643d48d080c70a0e345c81143a988b23a14615888b18661bcc60a96eb187e30e43de8d9117ee01fc7298bd107260c3c20c8c7323922aec06390f51e3501feb758c3f1b222fdc3ce8bbb078e359403f9259115e21f443f974917a230cc60a892718561bcc61c87bd0eda11b495e84af2c0208a45f280e1253a0ea45d18c831c4d12be9b980690a3e4b2a236c79d17760f1c457892724b230cc6b29749185630e43b696eb187e1ef43798c1500fe2f4443f8b11169e2e1c60397e105c65ec461083a90d0233b44c983d71186395c18d83190a1a142c55e89391c7e2884b67927f0ac64412171c2e3148d11664938799114a5afc45743a994c22ad439188c50422100ca1642d7a376492a100c79d07a2) (q (ReplayFast.packedGroup 6 0x1cb45af888f170e11ac5b586471ace2d4c5bd939b05591cb6ae3872d08a621fc1718b5b07c20254037806d00d60134024804b1ab2223c5c38b6b0c8e2d4c56b87891ace2aacafc8b7b16ae4e6c923830f055a2e0c5b188b10832345c3d2871b1dbd3566396845300de01b4035804d0092012c7fb8d5916c601bc036806b009a01240258ad72bf21dbc68bc2e316b60f8468b4d598e5a0b8c44b847f112931865a98c5387964cca396c3e1012a01bc036806b009a024c024804b18c235647fb8c531a0e2dec6b88a01159212c45b1872d16ce34e45c18f531b1b1fc44b7472d812602541f08c531ae228042588b630c921cb45a94d7198a6341c5bd879b10f60b8c5ad83e10126273c6b5889b0ede2dcc9c08b670c922d4c92394430e5a2e0c5ab8b631162106494a8615250d341e1f08095012e341a6accc61111e2e1c5b58d5916f6359e1f0809500de01b4035804d0126012404b804b0c862d9c56b89292bf2316c3b98aa915422ab471f8d0d129a21048fc84b10f761ef488e8b63287e2e0a6accb6b111e2e1c630887f05c62d6c1f080930c8e190c5a98b67248e3acc5558b8316c62d5c9e69281116227f431b92aa9a2f519c6b395d08e5b0f843968eb317062dec4588d1098c33184ae34d078fe61dc46838c5e98c30b8c5ad8c5308c22d8c43f892924e60fec5b582e30c8e502c7a48b5298a721fc1718b5b07c201bc036806b009a01240258b8725a2223c5b58ff70c8e190c2f88b5316ce2aac4948b57061e2b5cafc876f0de62cd45c188b3235d2cd67bd8e7295af1e549c04a7d82be01a245ec3cb22411cb643f8925085a314cb3088d686f70e1cbed838e85c70dec5b183e116d6191c3218b5316ce0ee4171888110fa2214078823f1b46114cae88a011ad6226c3b5872d259a2dda171cb6b0c862d9c1bd8b6305c62d5c1f08095012622f4556894d2d3e12c44f38403080a114c5c18b5f0d4a236419583f907f60ac404248bd96d6191c5a980470772190c5b382e307c2226c3b5872d16ee091c9f18e0104ea0acc118870b0bfe534a396c76b16d6191c5a980470c862d9c1bd8b6305c62d5c3b7938f16e636f45bd456983d60ecc3ca8f49008e3b1c88c810d2f5601a40cd819d1d7e004c2ec8fa92cb50dee5b5837b0c8e190c5a98b670c06542c3ca911926a10dee2b482e3110a038c45e872d06f63d22396c72d16d522f65a9864916ce145458797de8e5b038c44283b305c62d5c323864316a62d9c0f5872d008e14545408ec716f62c3c9b986a314fa4c722b4c04b009a01ac036806f009257e41d988bd18c22dec5b586470c862d4c5b381eb008e3d2476380e71a2e2b5c5c185690d4a2cd2630c72d148d22f6025804d00d601b403780492bf20b8c5ab83e108a611e4242948716be2e1c45c8c611fee1dbc3798d1116f6448c2ee80031f9a2e0c45e86c516d617c45b748bd925a501437288bd16a53186a4382e307c2025404b82471ab22dec630889b155238fc87788410fe21eec3838f889ab30ecc2a34d1787c2025404b8c6118b61ef4be242e385c6291e5238b5295572d845554cd18f1e367a4f9c707048e224c3b4802d1ec2368c4f980e298c31dcc3b88b7316ee13fe2ff84fe98831e542f64b61a53a087c0784aab81d24a74114934487c32aac5b183a507360e845a98b5b16ae0b8e1918b6b0c860b8c5b3929d043e08a41f04aab96d60e44323864316a62d9c084804703d63d245ab8141072e039c5ad810d15562b5c2b48b3526e65cd42ec8f26966b011c7a481eb0282039c555862295af2aaca70823f15ae01a47aa85df14be156c3c48b5095af0c0c8ff4aab8a3e145403494e1060608fc8ff4a8181c614542aa4a7d80de01b4035804d0092012c68d927300d2599c5c18b5f0606594c16682791c265b4c1198a6f0f2a2e1c7fb8d932bf1296e5bf8a478c8e2daa4f3c4192d3d24ee28a8622917b19243528b668f4f2d8c20c8b568f4b47b4b4f47a38f9e413a3bfd0392f4a50e4ace46df855e3c0a350c91d21e515a62fe95c68703145431442e38c86191c5b380e916a50a0e47188e1036e0a0c16b8c6d16de48745b542d7966e487459942838d7e1aec60441afa4b60bca072c07f187a21440d7870f11020394bf28ccd2f3a0ea20d7c0e52fca333416b8be5070201fc61e81af1776000c55182830ad230ac1b1889b29060e4407183a90bf647d4a438f611b460b8c61945698442498a141c2d717ca06bc5dd80031546039403f8c3d050615a45d183a30d42226a2b4c28305ae2f940d78bbb00062a8c07297e5199a01fc61e85690d430d8cbfa8c2a8ad301fca4195931e910d8eba0877318710a0ebf280e51bba47d416b8be5035e2eec0018aa3199a01fc61e95110ae20a0c61c86a1277a4cfc17e856900d207a41b18c150c8e2e8c1e58ec68ad32eec03f8c3d04560ae46158c5b28d20e8c8f48ba28507039416b95110ae25f946ee91f517ca06bc5dd80031546333403f8c3d061215a4031822b05720a0c61580132e8212fc75c9633113515a66ee80e52fca333403483630c4e279a1b1c07f187a595406c9634835f0394bf28ccd05ae01fc61e81af2a2215c41c1956e835f5f9407281af1bba47d41df8ccd0d424ef4a808571224e0d8ca84974b00d106be07297e505ae087c6668329035e15a436f41af80fe30f436481af288d) (ReplayFast.packedGroup 6 0xc3c2158b57240e063cb32442d902a2d8c025804d00d601b4037804905b257e41f08015046604dc7fb94030fe20b7c5bd82e31f4a0944b658b81170e10b45c188b108d910b62168e4688db012c026806b00da01bc02482d92bf20f8400a8233026e3fdca0187f105c63e941288087011620545b1965905be2dec44d8aa31a66213c20192730856327469b87d3110219f43da846d24362dbc31191d716cd213e025804d00d601b4037804905b257e41f08015046604dc7fb94030fe20b8c379965905be2dec44d8aa31a6635dc1fe83f91b66220c442830d06661eec3e98f990faa1ee450384f523ba0d4c306862b16cd2056025804d00d601b4037804905b257e41f08015046604dc7fb94030fe20b8cb2c82df16f6226c556894d1542320c5ad8ef52d3e345c5af840308a60fe46d983250fa22d5c4f38b82826f0b7c5bd83e111362ab44a68aa11906005411982e316b6205409b8b631dea11045af8a57170d04de00a823305c62d6c1f0813716be4ad47d88b8708a6246469d41378f060c2409b88070e0e0054122866900d224b40f488692bea314a40ac807111e2e1c220896f16c50b7e1f0804b009a01ac036806f00920b64afc889b155a25345508c831552330471f8095012e248c42087f10f761ef45c1881516ee0b7c5c3844115be2d8a16fc01504660b8c5ad83e1012a024c44782df08a612c47d88b6308fe2d7a40ac04b009a01ac036806f00920b64afc89230fe2005411982e30e7a364c5c396590f6621ec387951d05bf243448042d9802a0b8c1f0806f00da01ac026804900960b645bd881505be3fdc3b8870118be2aa471f90ef0fe259643d94815902a2ddc16fc2df16d520563dd82d916f60f8404a80970ee25f1462f42d98f9e20545b1878f002a08cc1718b5b07c20254049884f170e0b6422984b11402397477a922916be2d5c6e08a56909f20545b1878f1a0a46fc5ab42d9922e0b649ac9743101e29046308250902b24b44278815170d213eae28b670f1e24b41848d9f1a0e2e0c458884f0fca36ac9b98e5493ab2a8c5508d331a1a3dfc70b8f5290d7211c377484f925a0c2400a823305c62d6c1f0927713aa21ac3f892c7109e2d7c18b846b1cc1341e3f08d1b2b4d341600a823305c62d6c22084612ada2802630c2050e69275e2ee89d70dc9314e2ee801291ab1a8c896444185c62d6c1f080950126118425842df8c862d9c0f2d50b27c5005646a8b7b03ca1fc44918b7308822ddc04a809710322e1c5b582df002a1eec5b78e831079248e1f0877318b6341487742dfa1860b7a0f2c44116ee1e240f28f5e91ab11045bb878903ca33ea40ac79b0bca3bb4ba1896f2a360c2440a801303c64aec92686ea888311040f288d50f362d8c1718b5b0bca248c5c1892118a62e1c2308d170ede18cc5b94c5396c623543cd85e512462e0c52dc9210a05248e1f08923140227fc4fe8e5d1ad634cc686889b14b62e1c48b8eed14ae5d0c5af8e490dc9296e3b78b7305c62d6c2308f530e861f3c38092292581295e48b94f71dde205452b492385c62d6c1f08095012612c47d3845308c22d7c5c389171dde3ee246acb6307c2025404b8b7b0ee2248c5c18c5f15522ab471f894d1082279c3dd87bd11aa2d5a491c77105c62d6c1f08095012e345c62f845508c22aa45af8b871c7e243441f87f12b6d2456a858c4890a7214c315444183ca0f8404a809708822d7c48a8b7b0ee2317c5548e3f107e1fc43f98b8708fe246c4804915948e243e1848c52888311045c1890f16f61e6c491892d1229248e2208b83121e2dec3cd83e1112e226c3b78b7312de546c9ba8a5b16a5245618482e316b601bc036806b009a01240258aa3154235dc0018d0d16ae0efc68982712bf208443b78ce70f7649dc3f888090ba62e1a487c3e1012a025c3b88c5f15462aa40018e3f16ae21043dd87bd11ab2dcc3ca91be8883243c46a84031a36110448a490f9246243c5bd8d07170d2456667891516f61e6c1848d9d292124561718b5b062e0f8404a80970ee2317c5518aa913d638fc42090ef0f761fc43f98b8725a222ec48a48d5812a025c6308b87121e23543dd8d39155238fc6b88b7b0ee221026b8c90f0f360c246ba8deb2c56136269cc3e118be226c5bd876f0fc22dca630c2e316b60f8445c846b1a222dec1848d39124635d45b384dd0c920f2c5a947a58f2a08b41ad88830e5b373c19441e580de01b4035804d0092012c39687a51fee07945c392d105372d7c45d8b6b0be20a6c5b180b305c62d6c18b83e118c2226c5518a070de62dcc3ca935b2f4a2d5c2af8b8298c32dac3b5876f16e6190c9c08b6685370b8c5ad831707c21154ae88a011cba35ac77a889b0e8226520f2c72d16be1e94035806d009601bc024804d1fee0b8c5ad83e108d607945b195d11a2e28044fe8e5d1a1a3bd43a185d283cb1cb45af806b00da012c0378049009a1e947fb81e516ce341c5bd83090c9231820f2c2e316b611ac6838b7b0f3622e418b887f07c201bc036806b009a01240258ad72bf21dbc3798d1711362d8c5518aa1061234e45038d0d17060a6c2e98b570fe207943af4d67808e0f2c0f58f49146a072c0e494ff06063ba26acc80912dd1e961718b5b0e5a2d7c4478b8708d62dac1f087a516c6574450089fd1cba34347f48637213d1e963c482e316b6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cfc01a977724b22c8c8ab8b1e82db05b4599472f877e1e943c7822d224e1f8c7d643e1993a0a44adc416d82da2d3c78783e08a67359458f43e18a660f82006c22d001a1cea0b6c3e102da14ce5a387710ede2d0c59d87010f9e3a74881416d807205b459b85f1006a1adc3208dcd15920b5c299873d0fe21fcc5a189270bca34646a0826b915e09ac43443e182da2cdc2f885330e7a00dc01a803907c22d1c3978641147633046ca875116761fc41858f0f169e1fcc5a189272d4d1cbe35b842d9e1e01fa1f0c16d166e17c4299873d006a00e4b858b2f0c8e2c6c3978a6f14ea33046bb89bd1552190435986b7169e0f8459d86f3085a4e54283875d169622cc699889b07222314503840306720c348308b1e8ebb243435286e90c4618b40988ce8885b1eec2168c97169510b63dd8b3b0f7a5aa45a143e18a661c4429183e1085a4d52397c533006e00e46ca874f16761bc429183e126a905b63978b470eba2d2c3b680b3169e00dc01c87a716861fcc3a8970b14de33045978d7715522b2c85f90bb02da2cec2838b2b272a4e3c74b94670f762c7c593949316451e9e3978b470eba2d2c490961f22051db63b8876f168644ac59d475d8e5e2d1c88186910bf652343ae8b430e5e2d1c299873d0bca3a44323804716351d763978b4701662d3c270970b167642fc597472f81662d3c299873d024e17ec348872f16861cdc5a584e1214d1cde48e978c8e5f049c87a80c70d2217ec85b88fd124e2d2c1c888a5111a2c8c2a78ca91fd62c7c59593571a5a4a522a7c927024e1a4487a85e5225e06546c88b648a6714cc3ce8b468a671dac39e8037006a00e444b80c1166e17c42668b1f0c86191c5978b1b0f2a2cec6ca8a75198226f455486410d661adc5a7879b16864e3c59581eb12360f2c6b394ff0606384a266c6430c8e2cbc58d846d81d22e245558047078a078419483231afe04f2220c881085b1c1438197ba87c321f44408b3b0e6e0f840788b2f0c8619145a38e5916350f861108b3a879b0c64a7a43bb90fa4dcc49486270dde01a4073934085c72c544ff8aa3113658543b582ed10d10b661918247275e0eb49d492cd27720d72155cafb1176307a14dc86d11661d2c60c413582b64e7a04bc76b0e66310a04ac291051205940ad856f00d1024e0ef930f2ded01be266827704f209049c6406d80d6411463a8e4480d71cbc727404daf6e411c78a404b8eba57ca024c0912d821eca00acd652611003e0258049009a01ac036806f001e2dfc00a8ff7012e2e0c04a8b6f25a2049c3ce90bf01260a6a04ac00f16fe3c3c5c382ab012e2e0c035806d009601bc024804d002a3fdc04a867d0d022d9c0498b7b09c224545b94093801e2dfc7878093170d02560078b7f1e1e2e1c155809516ce04d45bd8093a5d6249c47e8b63114a35cc1e3887d012504d60078b7f1e1e2e1c04b8b8311662dac035806d009601bc024804d002a3fdcb3a813507762b1c1e38b631a6638445ab42ab801e2dfc3b5879905c5025616c8097170601ac036804b00de012402680151fee2dac0078b7f16a60f441558b67024e2dbc34083cd170e1adc68c8b7b09c21fcc04a8b731bde1dac53297491fd61e9a1e6c00f1e1e2dfa155c00f16fe0aac49b8b868557003c5bf83d1055604d44938b7a81272d6c0498b56826b025c5c1806b00da012c0378049009a00547fb800f026a2dfa155c2ab001e2dfc1e888af0a9e1dac171c09516f50aae968800f16fe0f4404b8b8300d601b4025806f0092013400a8ff705564bac5bd813589c204d45b942ab802a003c5bf8b6f05562d5c2fd92d116c6024c7298b5a8127025c5c184191162024c1c9846105c614cc94342e3812e2e0c20c83932d3e35f494a4097801e2dfc04b8b6f05c624744a94097801e2dfcbf8809716a60b8c0078b7f216e2dec5b5806b00da012c0378049009a00547fb88b70d6e02543b5876d1ca62dcc5ad93812bbe2abc07e8b6320922d5a04bc2e3001e2dfc85b8b7b00d601b4025806f0092013400a8ff707a2025c5c380950ed61db44558a6d16e5025e00789e516fd02565b5806b00da012c0378049009a00547fb8095012e3a6a1ddc00f1b222dfa171c2e3001e2dfc48e922685c72d9c16cc64516d50a6eafc84e116f504de1c99280802b003c5bf8a39002a003c5bf809501260e441e383d1079a0eec5ab8b5316c62d6c230830f0962280472e8c5d16d5005600797f116fd003e025804d00d601b4037804905b257e409b877316f61dbc5bb876b002a003c5b1896f0eba1314523400f801e2e0c025804d00d601b4037804905b257e409b877316f617943b78b770ed60b8c5ad83e1012a0a6c2168b87122e0b7c4308b5f0f764dea216c00f1706005411982e316b60f842208461116228044fe8e5d1a1a0dd46e9863716d50b7e4478a56801f012c026806b00da01bc02482d92bf204dc3b98b7b0bca1dac490800f0537012c026806b00da01bc02482d92bf204dc3b98b7b0ede201c5bb413785be2dec1f0804b009a01ac036806f00920b64afc889b1542320c00a823305c62d6c09b8ff728061fc440a8b63085a2d7c95a8fb1170e4b44229891905362402216c81516c6012c026806b00da01bc02482d92bf20f8400a8233026e3fdca0187f105c6596416f8b7b11362a846418b5b085a114ca8e836f1ea2) (ReplayFast.packedGroup 6 0x3c2614b6b801e00d47cf429d801e0a72204c00f08112da601a800f2dc90176007805c914f003c01a88a696cf003c7ea4ae3801e2b8a5b1c00f006a2db24e9c00f006a274a5afc035001e45d2015c035001e00aa59cc035001e2ce2020c00f006a01020bbc035001e05da5adc00f22b92d5e007929296a700d4b034b4f801e495a5a5c00f28252d1e01a8e28968700d400796ae92b3003c4ac47cd801e1f3259fc00f202929360078a4c967700d40078ffa94ff003c01a8a7e8cab00d40078654966f00d40079154966700d4007968e965f00d49f64765801e00d43b2468f801e1a3a275c00f006a13aa595c00f2361189600780350c492c9e01a800f1d1d2c8e01a800f2bc52c7e01a800f23f50a9e0078035054d052e01a800f02952c6e00780351fe52c6601a9182962b003c6804aff801e00d47d04ad1801e4de2541c00f006a4c92212c00f0849293e01a800f1f6d291e01a8ffc947700d483b49e7806a48da4f2c035001e2bfa4efc03522692546007895092cf003c8a44965806a40f24b1c0352001257e01a903e92bb003c01a896492b700d4007907492af003c01a8fde92a7003c5274943806a003c7e1493f806a24fa005c035001524d601a8934928300d40078ff0927300d449c4933806a24ca49bc035001e31b2498c035001e259a491c00f006a258a48cc035001e250a489c035001e257203cc035001e01e247ec00f128122be007895e80af003c02b48a5801e256a40ac00f19251cde00789568a9f00d449843c7801e31c2100c88b024e43d406387370556222403f887b0a9e22941e39309061e080445783cf1b225dcc1c9964b080a42d2100c8a50a9e222c40a887d291a049c8d08737111221fc2d087ef057a0804413879f05d2570ca6342018a9e222c39b88a5024e46842d087ef056e0af43dd8889078e4c2487a80c7102a01fc446887f10fa2b6c6c882012102348465c86b316310f1e4458127234221fc43e92bd078e23f42d093f124cd23f61e3888b024e21f495e854f102a523487a8737111221fc43d95d5199a39fc93580810ae2087ca17926f2f2256e2457c88b102a21f4a4681271c12004c147854f21ea1cdc444887f10f6333473f933f24ba5f1c3d985712132599cbc880b4914b222c53681268a9f222c68c854e8557223444588a5179e1cdc44688af114a2f3cbd3888d114a2f3c85b8bc3111201fc5e286b7111622bc1e782ab158e5db48518bc70de64b5444688a52dfe2f3a457c88d114a59fc5e748a591fa22344578bcb124e229443e8f990d4e189c0ca912e91fb22344578bcb124e222c68c8d91260922be45288bf111a428c444807f105229b43a448a5911201fc45f888d1786428c445887f10f6049c5e08bc50d021adc452874917961fcca208def174a10646c88bbe914b22345e18bc10c8a34645c6484f8b961b4a40ac691024d0c8601a83208f4f46ec2ca97b88ebb066437645b58716244c1c345339122202495c44cd95062f821c0c79b0aa10b8e61e8be1185e309c5e686f31f810b5e3dc85c32e410aae45c951282c31e24383816081ff0aac07f4299801e00d44f583170ba62d142358fe92336471c2da8fc300f202ac4dd8298852f2bec463424f87b60f8c0bd9064807300e4a18416d91624aca0acc1cd0da500e6194888501d20e0201bc7bb0aba1ed201ac037072200d459582d7168e05b459f8b330c8e2c6c0f58039163e0e5c59187891e923b1c44985ff048e4ee4966812c80730b5c5a384cd166500de01a8b2b05ae2d1c0ac8b43049e2cec3b98039163e042401b424f8a6605b40f28b3e82b300d4595816d167e0c2449685e512de20440f18297202e1bb201cc2d7168e00e45a58035165605b459f889b15462a840018c83164e00b49ab4137acaa05640d040398a6600d4bf48b2a806b00d416b8b47006f1d7458d403585ae2d1c1278b23073614cc01b8035007204dc58f82e316962aac654830d064a19f41b990af164d0b8e09b8b1f0072535c299413780721e9c5a182e3169e093c591846105ae2d1c1cd93571cba2b246418533166647e409b8b3716962484b0f42e380721e9c5a182d7168e093c591839b094a14cc0b68b3f101e2054122876d05be245c9ac85e516962c9c22982e2902b05b459f888f2b551e9e16b8b47049e2c8c1cd935713c22ab4299816d167e316c9f18b3a80730b5c5a3824f16460e6c299816d167e00d401c88810bce221413480f10bf62d841208b37163e4d5c4ef89e1137a2ab432086b7169e2da4a858b4318b62cea3b6c90d148a1a9473994d70c465c5c4aa84468ebb191c599424f82da2cfc12387890bfe1d7429d85390eda1e9c58d83b9049e564c3f1c70b25991e9e59982d70c8e2d1a3b6cb3302da2cfc2ff82d7168e45441dc864716351d760b68b3f0f12091c4498d1c8a672cbc16b970b168d0b5e0b68b3f0f0a222c78784b5169e2d2c8e98d3116862cac16b8b3b0f7a1d7216bc16d167e1db47878b4f0a6634343c290bf1be21fc416b476d96663c3c5a7816d167e1e142998c83006e2cbc3228b1b286a3fac58f8b2b1e265ddc591453382da2cfc3c2888b0a6634c459545339ca62c8c0b68b3f0f0a222c78784b5169e2d2c2998137801e11844588b33139627f455a803515a241248ca8f5b061e0e4c20c81370d6e060c106858f06921854527475d82da)) (q (ReplayFast.packedGroup 6 0x1a8614896048b5f37740b5867889a313344c943998bf632e2173cf5712a2365a155cbad0be22eba111cf7d17fd082e7078c0c8403364410082231d7a0aac444807f10fe21ec44b820b15e22f9c23082e7180a09ac5d585af288259da173c88900fe088c100820b17f622dc1558be71e5e2474b7f8bab20923724268420b84020aac444807f111a082c60491b505ce24741cc8baf1b922e5c3a28cae87335bfc173c88900fe080444691b517d62be444b82231d7a0aac43f887b183e09ac5d785af18361384a208c1684d70e4c58d8e5d0ca9082e11182010556222403f888d111621fc43d820b08a611841d88c4d17d259fc6a6904504d62ea43228b911a32409cbb992831cf21e44201960b0f76011c1e8925d2cb24e82105c22304160b9c48e8dc929550b9e444807f04162fa435b8aed116e225c10082231d7a0aac446888b10f62fd4822826b17520c3c3228b911a3233648139773250639e497d87910842107c3dd87c30df61be439987350e6e24cc28b8221014109ae444807f111621fc43d85af28825dca105c88900fe22dc44b822304020aac446888b10fe21ec350826b0b5e51041cc82e704161a0427092a526164a0c3dd84032ba650bc92e8047293d0e6661486f3161a01fc8928c13116e3af461b8f3529ce2b0c7578b2515922b1c5658acf28c21e7402385290a5a14bc18d8ca514e2281471f894d0aae28ec5b4865b0a0e2884b74426b8d42222403f88b7112e088c10082ab111a222c524826b182651841cc8d1915923cd2135ca490d42225c111888900fe222c3408a6d0fe21fcc10589270f2e179468c826a94db01fcb5988f70f76106498489271a324c12524c6a1112e088c4458a49124e3464185930494931e44444807f116e0aac446888b10fe21ec66c87f311c62b1c6998a49061e4ba45d68bb92ace475c3dd864508061cd45c5925d04420f44023825127412926444807f111a33643f988b711c62b3c4a68ac71a662b2472e89cf0f22080475e888b10f626547fa86fb06161ccc39a85210a2e08ac11080a12f2601a4b2c803302ea3b24b4094a326520be48cc897992661cda350d0b7123a251c35087910c65251ebd98c0e8d435bfc48e888900fe22dc44b820104463af444687f311c62b244e788a30d424ba420189951b921bcc4a348978446222403f888d11162ffc5f7918b112e2e6c68c9785111201fc4458c0d040230645ff88971736399c8fc8ac71a6621fc43d8c3128123bac61194411765225e445864518191d1620186a0879b2bc45c9804117550dd64918736844729b411185af0446346411190b711120aac03f888b06ea2c046188c0d17662e6c02092eb17dd0dd611192eb04460dd433e8897216e0aac444807f11160f34379963f15fa30a45f6804117310f36446968106ea4dcc33e8223216e2224100936b055601fc445887f079a1d145d48b910d6e17c41878cf5132a114c6268a491ce2458a1e6d0b7124e0f345d78bb90d6e0c1498587bb263d0f36230830f079a2c948ed43cd88c23b3c1e64897a16e2224100936b055601fc6098bad172a0e549758be908c20f24767841902364a1a1bac223216e2224100936b055601fc446888b10fa188c3138507018e0dd444b92eb17d1225e1118d1911162234444807f0556080411190b726d621f431185070c4e031c1ba87450be242044bc8bef17522fb4b408b91061e1bcc07e889710f125e69758222912f0aac187888900fe21fc68f89e106920dc47f4840308a60fec1e74745844608045834375a16e0f241ba91250d6e2be40158bae87932bd4609802b17590dd623084a5216e0f241e688e520922b245638baf17662b84b1f8bb1194a39746e68d330be25704320800f134e12bc68c968106e912be3a2932b0e490f366188c29183e2ee437985f1061e3fb471043c981fa225c0108461216e23945648399005634645c54399986230a460f8bb90de617c486e422384020aac444807f111a222c44b887d1b2229b41e6936b1c620b9cbb9957508c22b1c6998223261231841879049072619f40108627018e2ce4629422392f2364444483cd111601fc446820114da0b9caba8ac91cba0aacbb984611c6221f443d92bd0792189c654816701fa389c1cc8375079e08cc25785150102088caac43c99b2222241e6888b00fe22341008a6d05ce55d45648e5d2ee638c415593730792059c7139531079d0f26351887f10fa0f24bd0937e92f325e46c88889079a222c03f888d040229b41739575158e34cc5648e5d2ee638c4155887f10fa21ec96586290cfa4dcc63080e902ce389c1e7842f05124974b414c6188c24c24187919518a730c46148c1f17131bcc59249799b2222241e6888b00fe22341008a6d05ce55d45658e3f159229c472e8ac705565dcc2308e3126d621fc3dd962511ae0aec15e942d261225e4187825b191e00a42728dad186230a493f8b3e92f301fcaba8ac91cba3294bb984612612096c6478dad1862276c61448d790fa4dcc7fc8068879b21f4a40891d0d4a234c6aa88d685cf38c435b82e7183500d601a83cc801f003c4bc4b87801e31ba454c00f11512e0e007910c970300d40078faa96ff00d400796ce96f7003ca0b4af7806a003c57b4b77806a003cb184a9d801e00d454e4b73801e00d4a3d4b6f806a003c6e14b6d801e00d464a44c3806a) (ReplayFast.packedGroup 6 0x4c0c9788abb07221fc435b8e5d0e0e0b2c3b18e6f04664ad45d24ceb9566251c6c89533079e080472c8ceb0c0a1e4c56389ff1e1e01fc45f97b11cce552c5cc8b912eee1ef422d9681171a43948dc8d6102ee4f32733cceb06223c3c03f80d31cce3c3c03f88bf0c0a5ec4bb98bed2eee1ef4b4091c89ccf2ccc3228af499d73c3c03f8b051cce2e745998bf0928f364445f86051e1e3994559904705961a04bd8807f0402251c0358abb156a273c6868ceb1cb20b2c3028e89295533ae4a38f0f0c0a22fc9848bb12eee1ef46754e899e1e22fc20c8e891c622e54bbb92a117853a2645f86051e1e5ec403f86b70c8a374caa5977717193a1e01480250c313a0e052817902a51e960aa8987126d1e763d28e990a42449a25ac01504021e7425a4e7f82ca0fea00ac01504023964a304e719eee0b5449b46a1847e1a82737d777024d391e72381d8802b0054732c201242539562bb80129c8f244c4ce4015982600541e88ba11e1e30fc100878724b25ddc6988bb9179e35345fa830f04b6276472e8d79159247e49cb911d0bf63cec7248e469c5b0604690c04500ae28aa00acf0f1a420b2c7168c2918621bcc61f82011b22394c00a8bcf1a9a0c3c5928c129a433c3ca7390f507a23c3c61f82011aca3644729908117ea35345e78d2129461acc72e8ac926d93926383820123421a442fd8e09291a5e8c27990709c8f10141e74e2da5f2080472c8e2d1c8b0804aef4e2d979e304c5d080fd1e1e30fc5fa9461247242fc5dc91252cd935b60188d6d19f938a62478fa49c4b1c0c27a8732991b064405d4c858e9a4a3c9954c779db646e455d865913292df649f8c84956708046b249fb89123ba2278caa315423fd46418b4a87332fc41cd8bca824b17ec34d939f02c613c409283988c3f3f1c7da8be48217039c0854447876617fc12393c28263233c352819b057a01a4559859d0dca07042d086230bfa03c446b8131275a2df407641318dca07040cd8069270603a4098844714be56dc63b8b508227044c35288d8822707fc35290f3124a248408991a10c4609a430f80f0931b1adc75a461f8c8e39cc63f80e7031e222c8688b91172e2e8cb138c5b0d6e27ec5c74113a1e6248449287bb03fe39cc35285070c3e145463f92bd01ce59540c781951116434438796270ee6316c5518aa11aee3434641872113b621b4b2793e7189a0e34089898d16923c5435987f10dce34840e785d91b6e5c82583c047191907fe583819b2852350c0ff88810bf609a4078885b0c3e463407687330ed6226c0618aa1175e2eec686906f0c3b410c90e40c39a02031c440861d0e72236410884030186226a70bc87506260c54392800b2b45110629184411d39383e440862682170f2c085418d82720634bb24e0b8772564c1c54e0181e2189a406c2512cb220343d94df1915e27126f7c53b0bb615622eac10d064d16ee02383b90baa01a42dd8515056608fcac99526856709d415982768bab147c2ea855a9bdb0ee47634de98bca011c3cd84c51526156cb7684f32961377e3cd8e249a530b2c60e8cab9eca2fea401d36b2b6e200c653d6cb26b10f8638783e093bb51242ee85e32f36004a48ec07f26d659fc7da47998ff224da165c2cb182e08044ee8b97194e1cfc6948c190f32306c787891d2f6a01fa4eec1190596305c787807f1956249c48e892b1836307c9b58beb0f7a138460c92592eee2ebc5e291b5083227748ab8ce101f2506c57b4d29840256d21e8c3d1040234a26e4d37111c50b2e10082cb2bbe2faa6e1c471200910b67ba8958859710b46e18c1f094a080457c8e59172e0b2c5d7839f25f22f148da830f00562dac0638ddf2b15370e48e8201204932ae1008caa900722fc9b58afb09261244009881f0b4e22cc2478bc508fe2fac2298af926d221c4436887b0402223c4778c1d183230244018c171b9248ac6e18dcf8c863be26e4c7cf0f1e1ec42dc88609b8722cc4368871117e4da457c845326d62bec23f8beb091e2f1424984910026169c1008c1d111e30646048803182e0e6c62f8aa315422ab46bc8c83129a0dc41b7932923b6040c11a8237192624dc5d789a30832086c1a3480387361dbca338aa315522a845568d771982320c4a6837106de2c9c0808103046e4d0c49b891913462a1c40187bd1c6e4ca49938a9d26553706483887b1e450df61be83329b7b0c948d448f3a48623cc7cb4db5926226b411c4dad83c24c3c09c4d75839a4bda2dacd75103e31b2196c32d0b691de629187789afb080419282912111325664a85629aeb52f424f4d73921a21326b8c70126a5355610f946a9a970c8ca974d41878a4cea69dc48f2bca3622696c7071a5934e60748d4b266a03c2696c81b0f713476466950f18fd345e3838a309a270a441724d0781e25f22682c51d0665340631686291e0a08940784ce981d20f140238ca9272204f266cc70929512d864428b60992b282449b4c9381d20f14116835e98e31e3c48fc3ad123d31be743943c98db125487b4c618ebe0efc292904098a724e45bf4b6981d6452a2ebc8810bae03c2583c6a520f92b0ebba873894db583c5dd4a4981ce068251dc70f0f6d2886381870501b5225e449970e911b087c332488ba26e2e62444d26d2b191e5e0c489528dbb05a48b183fb0dba11423c8c7f71f051d1611983c70142))) (q (q (ReplayFast.packedGroup 6 0x209a0aac5cb048e20749db838e814b0f5425280a52ed2308422a8bc511221f8455180032782307a052c2cb183a1f845518d791c3608440018c1f07420c442028349155a25345508c8313d635dc39d91cf095a12ac42282ef10da029460b8795207102960e8817f080a0c441658c1d15f208543b9890b20ae0f640d280a502aa26244c58985127223f402e85090e41242e1658c1d0ee6031c1d08af9137626dc4d988af00ba1c8428489390146032467e8b971bda2f12422c405059630741d087e1155a25342568311154635e41a4817f239e386c4f583db2a9251ba3f0c73b059630741d08c5b271e305c3d2cc1903ca32aa39dc2cb183a1cec61083d50c3e1294bb482c31d2e10141d0909f1ac21e943f084ac8f4b10141888a0113fe273c4f5834907b651bc16781b1014a05e43d247e18596307439d8c2107aa1294bb4861f0586358484f8e97080a0e840d587e113fe12ac5b982c9132e26fc57b82f50c8e01440ec47e1880a0c446bc89eb06920f6ca378123059e05da161c40506220e845648ac7159e273c4f5894d06920f6ca3784ad239e12ac0bf82c3034a02946b4473b98360f541658c1d07421cecba18c091d36226c3b582ff1bd51cee60d873b03a2245c8ea473b880a0f541658c1d074212947b2889b0ed61cec6658c1f000627fc25982ed1bd6302239dc2cb183a0e847b2889b0ed60f5419b84a5178a00c48108d6d140227fc06380f5139e39740018e1b1dea307c108823312163adc60c876f182e1f8439d91cb108a145c44088830e0a290417f916d2ec93d961ea84a515462ab4001894d183e00c46658bc49bd70b2c60e8647122e2e5c2f28deb10d2205cba1931700253d7e41f883b054a162440a4f359e6a2fea74dce9b1ebe3d927bec9bf05e93d961658c1d07422f641888405154635e41a48aad129a2a8468689eb094a308430f97690d8212ac256946f02fe279c052905a9ebf2f64551800314b6307a74dcbd91546000c60f8aa11a1a427c52d8c20999722448b28ccb18d92bee74d8afa9eb322fc7a0cf2126d53cee37d89388133100c10882cb183a19245cb8f3b178a0c8c04c4f3b859630743b98649172e04245f58af9162a2f64192840304225c4a79ac649172d3cae1658c1d1136519c1d083a5178a2ebc5cb832b1e553cbe05982cb183a2be458a8bc51e4e2a8c44d83a1074a2ebc5cb83231e572aac6554f278166237469980032b9e2ebc7678f1b875a1c046204eef8c862fea774c647172d3b3e60b80b318553b2619893a29d7f223c3bd86ff103205847eb8761092609049d5425f89ae097c26c472d877e1cb275ec7b70f6652f42e292c69c931c149d34d3184421df49804d0583964e1265fc0f10c46189c28f965500d1133e07884ce9927011c1398f4f0482004c34dc0dd1b590496bc1869b024a0ccca0849c78dfe456c6498c58933f341465f44c78de636541698db4824b1a6c09288cf19990f464cf8787040212d46989259174a3c3c5e883d1171a2efc51c839123a62f2c0b689c7178e31d4560894d098e2ad46868bc328361b3c49b84b5133e01345e091d3179649645d28787040234c45df816d138e2f1c63a8ab51a1a3c3c5e88e49249e0f445c687f10ec214e49a7824101e25e8c5a492e91786106455d89cf27162b944af862f132939263c382011a625edc7248f14938f267c25a804d03ca2f024cfc201096a3c3c73288bf2cf2577c5578651174900de45d8879133e26544e489c715760f6c32d88c904f600da75ccc6d12053abe11b845d06dd3a7e344881485371cf45bb8937107216a414d41f9955a25345508c8308be07e42564e9d85963d9460e482f905e2ddc0d4c4ab035212ca74dc8bf26d6245c40488029d331074a90482d905a16b4462892308361cda166caa3059a2bfc5d7472d845a1cb49344a2194424faa020c04109693a3e43f94ee9d130c3c8a24e6f80f22712680cd4301ce3402733d373122939662dd8a93002539567bd907d28b640e2722c3ab0bc61774a43944a91b70c24af840438bca248437781d103ce367443388db05da010a672ce550f69323e1488a8f1a4e5ee2328c041024e3c3c03f88bf1cca3a14bb94041824e3c3c03f83370ca201046118b011ca62f24732802b185a031c3de90f52262323a020cf0f00fe194420c88b1040222fc7328e531cb259e4aa5846119c2238c3f98b05008238c2328ce85024f01340938bff19ca194268cc461098533960268be7009a3c3c03f8ce525f22f02672c04d15e2118475e826a8ca33394787807f009a2ffc0938bfb17ce106457888b1117e2ff41f286f31a322e4c90a8bc114fe1184328929e9b333ddc89d892299cb3c3c0268be7117e33943888e6507c933960268bfd1e1e01fc8ca8ab51a1a2ffc0938bfb04023394600967517f133ae2308bc094cb0bc47954947af5e47e23c9c0a306e11e16147949a84ab0784086813e809b22fc3028f0f2f6201fc100878514ca39147298e591566251c1658127208e0f3c12a804d15922b1c72e879317522eb45c58e271749095637f82010fe23f5c062825524c5251e45f8f0f0f0a391410086051566394c03f8e592f6236644a38b9517222e342308eea928f1a040698fc92abe19145e147858402484c45f86051e1e2acc4a383cf00fe08046c88ceb26122ec45da8ba9175a1e143de95cf1156) (ReplayFast.packedGroup 6 0x34cc6868c83097a3d4c47284790d662f14375830f238e590c7c881eb163a2bda2d6cea31d6e16b2760c1e918fd3ade4928d1b09721aa43774ea38b5a177c68d480388f63d1a2d6c92521e512262298985175e121423f8489090e5d0c7728bd900262b7c5e282cb183a26145d78c1f0abe2764551964306de08cc2ec84c1280a476a260c2cb183a306c62f889b1832217c4478fd6896f12dc26082ed059630744c28baf15f20c2460d8ea3182e217c8798c1f0f7a316c5518aa9154234cc6bc8e3f1a1a320c25e883b108211e423f88030b5a2f146108c69219640241878f8b2336161c1ba4ea38606117a74dcea311c93a3e66f8c209cd3305c3b78c189ccf201c60c4e598f8e20524c2c2cb183a04244c24df7911e246c7478df72476208c009479d877e1e72720cadf183d267647e899c9bd703a442a4d4590663a745fd8b0b17d60b2c60e8d45178a0e745cb8d6d81d22aac4429345087235026a2c83306460b2c60e8e9d17f62aac4c2c985172d2d3e191875f0d46391401c892d225a1b940f18b4f09722d8c11f811107092d8e0788d45099d0d6610f83591c012d3e191875f061213541ad9487043e3b040788ff8807307ac46a912700712c2e1658c1d07360e945e28b9714430c8c5554a0da1ca248c5a749f38de646cc5b6483390662eba2eac79b1cb1077e0ef85d490670b2c60e83a117d60e5c5e2839107462e5c694883300062f6423c8f1918323acc60d87711a6635dc7ac85690e76305c3de89b18e460d0c46248339eb207ac56389b110665df448d93f8936307ac4d88c190ad256b40858f55182e306c03484e10606384c61049b1848e23060f580470f12042c7aa82b300d120ce35997431842238447287f108a63acc60d87f313e63062416c3092eb91f963ca822d144217b4a2144418596307460486430c8e117c5fd8b970fca110222fc2cb183a30243218e6717f5084e080895081330b2c60e839b15f21dcc3de829b03ea026462d8cb51c7e33043798009046a0c645518aa1272a339c7ab8d331906084c1b7845f16ee2834416917b1a5256fc302850e905b107425388150b0a210214dc2cb183a1dcc5548abd2b9e3cac5ec4099859630743b987bd28ce2a8c6bb81f519ce2aa471f8cc124fe36a427086f31542320c699839b06ca2be44d88b6310662104178829b2b7e45ec58584a7175e086404c837113422e5c07c892285371dcc3de9467154635dc6738aa91b52330471f8d33073635b446081f9053620b4b424d6d8f7a35b48bd4833859630743b987bd28ce2a8c6bb81f519ce4e546998af90b0a20cc8bd91611adb2c2c20e8b5a990b117c49b48338f7a0b2c60e877328ce2a8c6bb81f5272a16142708b631362339c5548da90de62ab44a68cc11c7e0e6c46081f90536268c505882d190a34a441986051d321a32416c77328ce2aa471f87bd198249fc5508c83154635e46bb839b28665aac0c38a8283eb0b2c60e877328ce2aa471f8aa31a6635dc57c8b1517b20e6c3de8c1903ea4a3c8878d6d136220b443687230e4237ac2c28baf2d562c2c3b2818712a520b61658c1d0ee61ef457c8b1517b23064a338aa91c7e07d46b6910f073631a42c3882c9bd70b2c60e87730f7a2be458a8bd91832519c5548e3f03ea20ec6b689b105de443c9478aa119062a8c6bb839b117e1c8c3908585105a4dac40c8dea9adb0b2c60e94671542320c5518d7707361bdc5ba8319150e1c8c8c48453042a30845d783250e0e20646b68a6283eb30641658c1d0ee6519c5518d7715f22c545ec87bd03ea1fe46108707111e39040f786f70e4608545d78cab064a0f02720c2cb183a1dcca338aa91c7e1ef40fa85ad10820bc457c8b150ff2308403b87f118322a846418aa31a6635dc5ec839b13622d8c43687230e4237ac5d796ab16161d940c395bf12a537ae4478707066e0c9410c89a1135208ec1b78453120e35b67918ccb851e5d0a5b1caf9059630743b98b151842519c5518d331aee2f641cd87bd117e1c444148c7318d22ebc192882d0afa56fc2c386f10de60cbc8af8c1903ea3d8c55885a7255120b657c82cb183a1dcca338aa31a661ef463988c508360e6c6348189155238fc5508c831362468c6bb881513562d6c673823b06de129c22f883b105a21024d8c2cb183a1dcca338aa31a6635dc1cd87bd15f221c443a830f18d2231439195bf0312106c5ad41f5859630743b994671542320c6868aa31aee2be41cd8365094a1ef4665841d136222c4a0d91b5150e2d8c43a81f50e452d8e458839b06de471c577caef12612a1e5ba831906dd26c63b994671542320c5548e3f154635dc1cd87bd150e31a443889b0950f1dcc1cd94671996106c20e84191542320c5548e3f154635dc3de8a8710ea0c6439195bf16b52a1e3de89b1a34620145b18a8708be26c4a60836e83eb0b2c60e8c5b154635dc15187bd0ee62be4438887503ea0c6c634872116be35a6adf879699972a846418aa91c7e2a8c69987bd118a3dfc43891a303f22d8a04ccaf9059630743b98bc5162a2f64192809915562fea500c3c50f2a5b9a4c2c6471811242e1658c1d18be2a8c699877115f21fcc727915f0b0e1e5a422cf5f107e365c2d489368fc31e54734473b8de21bcc60b87951c810f669a1854f0e9a1d2c0f88951126a2c4c8f141a590520cac2e581552efa)) (q (ReplayFast.packedGroup 6 0xeb460c876f00fa3ad411983a516160e1c1c28b971bd213520e0c2cb183a305c1338beb014a2ebc1b2839b1fd2519c07a885f0ede306440891db03820f1463d415584ce2fac1658c1d034a1fc43598155178a46d41cd88e9159235ac197876b0c3e307c31983c7087d187e3b586b30fe2099c5f582cb183a23a4567894d159235ac4e7861f1832201c42f82cb183a1cf41cd8af90e221bfc3558baf20da0c94b6846ab8832130c1879484865f0b2c60e826728ce2faa0aac2cb183a1fc4359832b065e307c9b48d4511c23ad45648d6b0c3e306444981548c3f35141658c1d18be1dbc60d855f8882305a197c8a3034b099c5f582cb183a23c436a832f0c3e4dac0d2839b07420e945e28baf172e0cacad941a591e20cbc9b589211836308430f87f10d66099c5f5843f154234349b68bc5034a135644994bd109d10fe1658c1d11361dac42f8e550fae32ea197c8f118421fc435982cb183a23845648d6b065e248460f8d45113611041e3cc170ede399a197c7f1059630744788c210d661b542e5826717d63024bbe884f104e0cbc75a864310be24545fd432f859630741cd83a50abd099e1658c1d04ce1fc426a832f0d660f1c61086a9087e249436a8c1f26d2351475a885f122a32aa2c2c2e92e3d10fe26a8c1b059630741e38c2104ce0cbc2e586b30fe226145d78c092efa213c413843f11c22b246b5858518b6190c60b85ab8fc22fea2c2c2cb183a0e5c1d1855f978a1aac5cb443f8c3e228c9b543c7865e119c133432f930a2ebc1658c1d087e30841978833072e307c7218bc4865f135460d82cb183a157c60c8771087e308413387f1130a2ebc57c8c5f15462aa466085ab182e0cbca018d970b0a3c84b4d8c09178a068c9a1852f061e0f1c40bc5f5140d161621f8c2104ce16ac60b82cb183a26145d784d51836157c60c8c5f1552330448d94b7178a395c72088710596307462f8aa31aee422c5548e3f1af21dc43f884a515f21ef4887883b13b6161440f882105da256400989fb1f1e2e5a2d5c43f1842302456a82cb183a2b5c777455f9d1e10fe26a843f183e306c2af87bd182e1c041658c1d0b564b7465547a5ab7a5e4a21fc2cb183a249421f81eb172e19247e88bfa887f0b2c60e87a50d4a10fc79a47a5924a1ba2355c247279d16ae1658c1d130a2ebc3dd855f183e24942d586ab07462e5c0f5843f0dd116ae3dd855f183e3b042d546ab8f76157c60f84d50596307444d885f19ba350a2d5c7bb0abe307c49284d518360b2c60e82670fe22aa471f8ed70dd6173c41c8a9910bd157e26a8c1b0596307413387f1130a2ebc252855f0ee21e9442f455f916235141658c1d1cea226c5518aa9154234cc71f8d0d21962314210855e89ab099ca8d88470d56307c2d5867d09aa47947cc44d584ce1acc26a8c21102e5d0a26ac2672a361aac60f85ab0cfa2bec6a2892d0fe20b2c60e886b09aa3ad2355c847109224b43f38d9d1a361aac0f484d90dd61aa617485bd839a172c00945ab95f63514133951b108e21243dd892d0596307473a84d50dde29ec376924d202e5dc426c44d5aa36099c1658c1d03d2078c6d588111cd113061848cd088bf0c3c8cd42cd8bca4fd2141c92d120a57249ac426784ce25bc60d42679c82117c4c28baf15f222fc1418c2126d6135455182cd1a6635e45ec8fa50982432c13344c19a8a05d421088c7118a1d540c387bb0f7a2fec1a78c1701e2267c10887011b761ce499b93188507117c16584c11839099e45f845f130a2ebc57c936909aa2a8c5548aa1059a34cc71f8d0d19062f647d285ab0f761ef460b87010f621ecc14785bd0506231c201809507f60ccc712857518c6004c39c81e304ce098c2694095851e0a2404a80130ad615d453e428395f21f0c39b8a53102a22fc9b482cb183a254c1418077230e0b52141c9370ff20a0a2dec28f05120b2c60e81a32012004c5e2856b0aea29f4abe45ab9a6622fc9b482cb183a20a44c28baf094a2314461855f0fe61fe43fd8c190e0e16f4344858717f603c45188bc5201201e44e282f30b5621022dec8bf26d20b2c60e8985175e2be439b8923201200b45e2455f917e4da457c88e11ea616f440a855f145201dc92d90b28b7b0b2c60e8d4510521a242c38bfb121620e42d6cc190b57079442f455f836e1cdc40a8923138206bc2d544d5859630746a2882918be3a6a260c985175e246c9ac84bd1546157c5ec96cb2b6d12f61658c1d1a8a20a462f84c1048a306225bc8912b5112264928d1b2ad613540f4897488bf0b2c60e8985175e117c41983970746307c5e28b97124a521c0f5843f0b7a327a21fc9250d563c0c354843f1da9117e25b845f0bca306a22fc4b7059630742448c210b5a307c9b58453130a2be44148d111832117c1668bd90bb2200a25bcb1d091216b49b58c2108a60b2c60e84b71836344425e8e9b88be306258ec2cb183a122461085ad183e4dac2298985175e2be44968c1b1a22306422f8aa1059a34346418bd91ea6239423c87fb178a0c3c8e396430c6e2bda22fc2cb183a226c3b5885f08be079488c9444897b0b2c60e8c1f08a626145d78af915420b346868c8317b23d4c23c87fb178a0c3c8e3964315ee2c740f58e9a896f0b2c60e8489184216b460f936b096e114c4c28baf289221a43dd876b1cea226c33e8aa31542) (q (ReplayFast.packedGroup 6 0x2cc4148813683eb5cc4ad2958d16e1065621982d882b323741658c1d04ce2fac60d81e510be224c60b8043183e24bc9b48d4511361b1c6348aa3175e19f469983230b0a1ba437295cf0e1609342ec8bd92e62087c14541358086308409a8c1f065e2f6440c9284826b224c4868d871d7101263c48bfb009204d460d815904ce2fac0f28c17178a1cf40fa8c1f223a010c5a0838d11b248347bd84a1037e3d520acc2cb183a099c5f581e5182e2f141cd8c1b18b62a84641873d03ea307c2298c0902b223741c688a30e0e328463f8195257a34745d7825b172d065643e88851a2603c20acc73d03ca305c1338beb03ea447460f8c211ce6243409883df2d7a18b209acbfb008617947038c1f02b2308448b880f10c2545415b886880932fec1658c1d04ce2fac5e2839b03ca305c021873d032a179460d81f518b6307c5508c8314c630848da804901ea502c67e8e2117b2355c5d7404984ce2fac0f28c17178a06542f28c1b0e7a07d460f80492f060f7a024c2cb183a099c5f581950bca306c8da81e5182e2f141cd8c5b0e0e1cf40fa8c1f155a253455189eb223a217c2ef85d90b9e010c37182f509560bb409a8b7105d6091440e8585009231f209ac1cf02863c5c5ec8f7b02690bd638382cb183a099c5f5839b080623643dd915f0fe20bd443e8eab01e10bd61658c1d04ce2fac1cd8113290106561658c1d04ce2fac5e2839b03ca305c02182f5183e447470386e70dca306c0e8890d18b6308455691b5129a12b4201939f03ba06540b0887d29010bd65e281e5182e099c5f58099183605646108917101e3bb49ac415984ce2f148da81590596099c60e8beb18122be43238637172e11b45d78e7b170105661338beb03ca305c04c8c1b15f60b2c45f8c1d0736302457c8dd3078e2b1c6998647172e11b45d7830f16d61c6c7ad4043859630746048159097a5df42f2804318321e04321864717f62e5c26280470b8e5bb42ad861b24363f3a021c15900862bec1338beb097a308460486b30abe14cc5508d0d1e16369c16a82f48b0b03c449d84ce8a6735141658c1d0a66226a2afcd45117e0b2c60e91b5078e14ce3b7855e85eb24645288079138a0bd45d781590596307460483ad1bbe3ba217ac15900862bec6a2826717d60b2c60e84bd184220a460484190c862fec17a84d58fc2305a17ac76f113634dc5518aad1a6656ec4a695c10d1a0bd474c41559232431a021cc1f04ce2fac1658c1d097a30840ac8c0902aa1acc321864717f62e5c923911d17b2427c0528acf175e25345858042897b056448b88ad2e8507fe48b853282b30b2c60e8c090c8e2e5c3218bfb03fe30840ac88912e86306c0aa826717d6435c9e086d5183e2a0425e8aa309aa3c9c5ec44d5912238a407886271662037221fc28f0e023c8a197c2671e5e2faa0acc2cb183a099c5f58bc5073607fc6109743183605640aa8af9065e307c25e8ad117b210fc44088852d9110fe1338beb18362f141978c1f0132305c0ff82cb183a2be41cd8c212e86055425e8ad117b205646948c490daa4dcc99b8900865f07fc6108c0902b20554486890110fa0cba1a8ce73192e04c4a40432f84ce0b2c60e86430c8e2fec3b68b9683ff306c359826717d60b2c60e81ff18321fcc3b88121178a0d441658c1d03fe30646048c1b0fe61dc41978eef183e0b2c60e826717d605640aa86b3223a2a043118515087e2f647da80a51d6a11065858bae887f3e947568cbe86a30b2c60e81ff183230243598c1b0fe61dc41338beb02b20554440887d110a0d445fd80f10bfa04845e2843f04120b5a21fc38f070e072c1dc811083ff0b2c60e8c0902aa07fc777887d110203c41208f8486a30b2c3218c1c83ff099c5f5815906a20cbc60f81ff18350d461658c1d07360e845e293af175d07fe1658c1d181207fc5508eef04ce2fac3598d0d213e2f640aa870728423c0c0ac8fa5181228c45e291b529020d445cb8f3d01b907fe1658c1d1812190c62d8bfb182e07fca40432f8596307460d8c091a8a0cbc321889b18be16b45fd432f91620b2c60e826717d6306c604815902aa1acc5508d0d213e23944708bd9236a1fcc1958fa51832224c383888701e23bba0e0c32b2f1632342004159839a0cbc04586d302b2306c197815511f623d424a8491178a2f640e083df182d07061658c1d04ce2facb4b81c11832307c3b88f2e87bf0b2c60e826717d62f640528baf0736302404c8c5b183e2a846418e27172e59244794159865e056447a88ac82b30cbc0458158878f0b2c60e936915490cbe0e6845302aa099cba18b711dfa12842e3832f1836110460b83c704ce2fac61086b31e562a8468688e5248e4daa1e3c2cb183a1dbca618c18865f0cac1658c1d02aa1acc41483c7065e217c3b8889718310f1e1338beb059630741c88d4507420e9460f8baf172e10cc1ad82291e065262197c82905963074610889b154234346e38c19048e48420aac5cb0b0a05542338c208383099c5f5974f258a06965d780a517b105561338beb059630740d287f10d6605545ec89692ed22b245678d6b129a070460f8d451136102c98184ab0f760bb441b931f183507061338beb02aa2f640528baf034a0f7c3f882cb183a1acc1338beb02aa25a45648d6b14e239745ec80a5175e3ed446e81a5182e07045e293af0646) (ReplayFast.packedGroup 6 0x10ac25d9273097232742ce93bb0dd51db674296248eaf0984b138ca10106553c09282910e1e00747298f0f1de65c840468843297a0794b12473b852249343d34261840204cc13046af80c61392130c2010d5e2cc41f8870d04c203c42298e53002a1cec3dc87b70fe202343dd849300fe5acc33e893a8e77005410086af16621c3413080f1010604942298e5307a213d42ba967300fe155458786290cfa031c371c55d008622cc3698bad05561adc92891f88da7157445986512abe474cb448bed17e22fa43de85f10d6e4412357c6d31e1e1aba369c20102651abe130820101e25e8c3838ef7010611f6357801484c30984401820116621c342ba83f10f721aa42df892b1571098672983d108fe04944a4847d01e2020c10083331dee5e8c378870704c25d9408a86c78402444a130d36b0086114c06e92eb2612059cbaa8e30810708041928b310106109c8589627017239da041c1250086020c00a88b30402114c7298261110203c46be9627080649b421897950fe24eec04681bf092601fc4718ac71a661b1c3d391bb0b221b9a363d1eb0029098610083251662394c84292971cee5d940e48261011a1b1c1f3917e8d8f481c3da938724d90236b4d808c84c31ebc903926d0b2a164c31541259ca6080405985fb1c12421413084a1024a0b84903926d0ae24dba130c5fb1006541c2bb8699272619ec93982890d520ffc4418260824b08042fd9085024a005405986910cf215e477b97a30e0e1abe3288e65261118fe48497828c67067c2284625aa9e323a30fc70f1d9116b63288baa89fb13f43ab80bf071d16ae188814f132a38ba2c6c025004e0d3a2afc3cf17c114ce03f8c3c89cb3c140fa44d5a4ba1edc3d996830b8a5e2a262c3a1233912f620b834889371c3c715444192a20c5440b43df8b1a1f32053c0a70f250f1e19188a1165a3dca14ccd61062e0a640028942865f2204357852510a502ee1928891075e123c5968d8901760e2217ac70b2e210b2e18a8938858f11fc531429b82fe0d22145d0ed049d09fe4ac884484cf11c476e425b884e0c941df835c83f306ec26c419585225c920acca8f129e071c0c88018826f08441148c811e061eec6d74135933a3602021ce9d008503a68c0900e814b224413f4099875e34e2024caa1190638841878aad129a2a8c6bc8d77095a0d240fc811b0146076454e899880872fec021826717d60b2c60e8af90092306409a8bc50736026460d8e07183e2bec0528c21236a03a45518aa1155a35ac6998d0d129a274c7a98baf0fe204dc33e86a326e6231c6a487d508062f6419282890cd25a0c3da870d198904de13380431c0e307c2f28beb0b0a1b9c0e884ad08162f646f08f5081d3010c7038533183d02960218e07183e179448b805f2a2a202402189170dda074433e8afb04ce2fac4828453037e4a1c0f6840b08322f645d7832501d24c8c9c4886681330b2c60e826717d62f141cd8c5f1542320c09b8c21032a302404c8bd9014a389c5d7846d172d02661338beb0fe2010c0e084930922004c2ec8099234a056204cc0430382124c1338beb10fa23bc1a883bb183e4cdc04c8c168383241c7d2887f1b820a240d2d37303e9065639d82cb183a1dc41338beb0736317c5548cc11a1214a460493430a5e2be41658c1d04ce2fac1cd8c5f1542320c6108c090c4a2f643238b97008e297c59a8159983e026426a4137859630745f58bc50736317c5508c830ee246d43f98d11024221b44388d0906e218fc604413580922fec09a85ab0596307460b8c1918361dc41338beb06ca010c09b8c1f1a8a1ef414d84e1196a38fc6608da9184249fc1978bd9250a1fc4b4d940303462dd46da41379832306c60b8137032a4dcc64b81f518422364387815917b236bc7bd8437052246ec28f8c9d0b8a18b4ab4882701da07041de4159859630741338beb1172116c0ac419584ce2fac0338063032a307c88e939f2b9a10d40d24195859630743b880431a8a13846108891065e2f641959285091e0a243f8881f0382479ca014137982e0b2c60e8c1b0ee206543ef82bd0562307c2708136832b305c1658c1d18361dc402193731502065460f87ef09c23d54610832f17b24a14247969b0f4206ec2004195a6e61eec1338beb0fba31fc0ca81f581e224ec65f4195859630740ca862d1aaa141c5d7965713b506568ee819b01d6589c0d24159814a1104688413798420cbc8a78bd8826b2fec09a900d182d04d60218bfb1c0e307c57d8d45059630741338829009230645f58af90ede1bcc44d8aa315522a845568d33198234344a68135118a34dc3e487c70cfa254c02f929903063a6448b82c7184246cc232807927b504d613382cb00862fec7038c1f15f630740248c190ede1bcc6a2889b154635dc1b28beb15f2100c205841d083610645d78d691cea1f1c39b8057142604d4392850f000e00244b984e4826b0844a6640498092572c0248bfb03ca0b2c60e8c1b10be04d40ac86a51502099c5f58789048e04dc5ec80a5175e16149d783ad0fc504de12387890d4a2a04449804304ce04dc7bd8f550a3e177cb9889cd275904de3c4819504ce010c35281f5026e23620fac2470f122a0444980890bb25c2424d86e727f6382c9a08e0e826f091c3c48a811126079402182672f1600cc15880911a0607d47aa806902c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fbc1d8924d2b86575c1ddc89b065655e21d8c86d15462aa46bb8cc10e42141c71e4355802a02cc070835302d60cd461d81692e765ad43f88c290e1a19ac0b1886d1036172461880c1154e141c2cf8069294a0adc15d87bb0e42298465a8ced15521d34b99889a86a7005433580b301c205a40b18c3f10da30ec19882910e1e336c51d973b0f76168c92680c5186e01a4ae18c292d6a0aecaac8cd7046636149e585bf186203046c98a6f1aee1c842838550866b05a40b186010af21c341bf96b72a0201a428d80128617005405980e102c605ac6668f99018a32dc2bc870d02d237741308c051afe4d1c654948d29ba0a3c8848243008e0ee43dc85e12be5098600a94531875097600a866e84030a3c245825c8333011c3cd83b901661794ba182550dda1b942ad81990b3e175435841f9802a2fcc0d6c647172105662ec83ba826700545fb8bef17e22fcc5fa9773116234441c88c590fca311a093c70122961e9203fc3171fda33f2036c403042250ea00acd9100290136059804280830d54bee4015896a013403680151756496425a804d117e3c3c1008e65155e0f9200ac4b5009a01b45788be70082005439f8b92802b12d400a83cf1e1e01fc3ad89ff13b2102c22d839f095a049cbbb83d0824f0e7c7f4811b005501b61009213002a3c3c1008127026601b497c8f0107a23134b40815880db049c09980151e1e01b47298a390e7e0f44626839102b312d400a9533117e3c3c03f83cf17d22bd45d68b9507e61d6c59d811b1c2904ce25a88bf1e1e080492c8aaf1c61049e1008d651e1e01fc25a8015079e04cc0368e5314721cfc1e88c4d25d20e44093873f040217ec87a8691210218240b041339e1e01fc25a8015079e080497c8f0107a231349749681217e049e02191f915922b1c72e875b19662e2a036c4b5117e3c3c3289308802b049c47c801500da12d40268f0f00fe394c1e8820117ce2acc78083cd17f1049e036830b0e0212d4026801504a63f6c2d6406d896a0134b3f8f0f002a0804129806d07ca049c4938e39175501b672983d11e1e01fc25a804d002a094c5f3846115e2411c48e967f04021c1c3c392591756130c119934f0fe233ec4718c01158e34cc03641258e0e0a3c9068335294102ae4538936804322dc18783931ba64124bc08e6315922b1c01081fd139e281432e865b015606b4277893913123a0c25e8152810704044af401581060054078894f0bf62a3c0c8801903761cec0ac820102661b9c374892b024a49b42ce8591237504964a78a8f0322189200ac1250106080484284b9002a0ccc77b97a3016a059438387ab2d360fe40fc813326e610a4395847c83f3080484284b9002a0984bd140158972020c1008b310e1a0fdc00a87b709ea07e41a9907e83f312e41008b3107ee1c3400a87b709ea0c943718628802b12e41008b3107da0fdc09287f10106394c3dd893b06a6168c63f8069056e18fc00a90f5125607e40b74015802a19f478790f500fe39e41d896b28c7f020c25c820116620fdc49d8353064a31fc09287f11ca60f440638b550c421b1c78791a10da512e61008125010612ec25c87a107fa0af492686230a32402a25cc2010106049425d8b310c7e1d5c3148519097201a23abc2010106049425d863f16620c94371c0c716aa08045988325024a1fc472983d11e1e04cc45a91130da701fc1f98043040204cc787936b00fe1adc69e820102663c3c1928e5307a21b4c3ab83930dc51d5e3698f0f040204cc25a83251ca60f4494a86e38e7e399478093088da7080488984b5064a2ea439f86508c7f080404181250976145458744bb866639b4bd144b991060ccc27a94a487e70f245f4412581063e94092828903ea0494144937284c302d4707412581063e94100812504c2220c671833284c32cc40b58400824b020c7d28201024a098459880b50801098613080831f4a03c444183330f7213d43114261824a031c02180831ca60f44100867d06a61884130806907e60af463f83f907fa0054441832521023c3c3dc911300fe1b4cbbc86e287e73e946d987b324da3dec93988830e1a02d484c412587e60494130c5a30b2a1ed2092c08307e60d4c7d280f1024a252493983f91b660ccc7cc826087e7020c7d28e00824b020c7d280f1040201a409297a326ee19a4130cadb0c51049604180690e56220c38387011d5a3c3c23e40839ca6080404183f307ea0714598812502d602d4844815f04c2023470784b90c7e31fc3568ef31da112e6729826109723c3c77944b984c2394c04183f504020fcc598812501e205ac05a815f038a023484487071b760fa4b3982650f6a4e1c03482bb06c211f2132c57b2436165431542618402020c1f9812521121c1c3788b3102d6010c0788dbb016a0fa42298e5307a2252423f90b11e8601fc9848e31061e2c92092c20101060fcc59883f5210a1c3c2fd979700ca5e4c092894910060984421881b06165892130c201210a04942fd80832f2e0fcc40181931bc21c3c59883f519b60b5c2dc86e6824b020c1fa8201210a17ec1f98b310e1e5e5c0329793038a394c046972105ae3bcc66a863f0ed9020e100812501060984842870f0522589c25c97b92376126c99f97250b261644401944d1a4e42dc413820104821e1c45582650c3d12e609282612c4e1cec148870f0eae) (ReplayFast.packedGroup 6 0xa3cb658901120e246c36a961b193a0af4228870d05af133ca2a428397722e84aa1945484c3005c02188b318261eec0558bcf01ca00540458017008622cc61d80ff26d65d0c0e08dce83275d0c483416d802a08446098c2918762c3408180fd17420dac77d8213042a2ee402383c504dd04beba18a6281cb005400b8043116630ecb5a922b1852021407f936b10e221b42298491092611fc0098bf50b4e0e6ca338e37011a2aa455081f11c7e320c8d183711826040c57780e1802a21c461d839b28ce2a84641837101ea21b471b8aad129a47345548e3f23462a8c6bb8721011a2c346598b2702062e8426f850b0a12248c6028a83134203749958cc9082e3eea062c8911d2902ae00b80ff26d602ac44894f68157005c07f936b05be005c02188b3185202ac00b80ff26d6114c07040ab802a005c02188b3187630c43b78bcf1f3205d43dd8b0d01fe4dac438886d018a2fd41cd9467011a2a8c5508aad046e08d46bb8c83129a1c8c3908371239a039424884930026169c6098103020202aa072c01701fe4dac070c917194e295a062c47f08560a0a046c8710736321ca334085802a005c02188b3187603fc9b5887105221c3c7148cdb09363e945e7859708a611fc5fa839b010a589c2018c9d24da2ee40468c292c4a0bd4618876f28ce3c1c55082111906227430f408d802e007407f82910e1e5c8466d936b008622cc24d85c10119021600b8043116603fc9b58fa519b60074148870f2e42170416b849b010a0236533888f27d102162dc801726d603fcbcb81931bc2589448b86ea802f02cc070812f02d2005c199816b05221c3c04287b91e46126c9798577100655a4250408581660384097801702d60a44042866b011a28ea042c0b301c204bc0b48085002e0ccc0b588b1018a03940b6870f02c60c2ca4680131ef20ba415d8a8f08a20d64ab74085825e02cc070801702d60ccc0b4816306a602141bf91bb0ce20c2a042c12f06a602cc07081692e76005c0b5833302c60314185879f0ce64eec8488a8f057a0214130430b8e1e57b48fa8069002655047bc40c5816603140b6c0150a6622c461d40c58bf603144589454818b02ccabb408d818a02cc070812f02d25cec00b816b06660d4c926942311622a3c15d80e50d42023200bc3550166005c299864f01c204bc19a83cd06c630fc2bc870d02c6199c66680e529ba2fdc14794a10f7230cc3f8830b1136519c0b6950517a20af4a8f430b8f7618042bc870d10da2aa41d88cc100d21d2c2d0909c802f005432780b301c204bc19a83cd0c0215e4386801d02d2058c43688b118760d4c65b8ccd0f763e6491596b506162a8c5548d7719821c8428385051e2214a400b8a97051e5284618430b802a02cc070812f066a30ec0b18353199a3e64b5a801d196e0c2c2bc870d02d2226c0b6839100ce0a24af785cb0d52005c96395d729420e1498483972cf10f3661488b11d9d098600a80b328ae55bc1f288b104c10d5600a80b3025e15e4300867306a622c4be8416d81660384a94801501660384097816300d20cd430085790e1a05a43338ccd1f3216847888017051e5284a2b816d116209848d08c0482db01a466685a1234255ba097c35501660384199812f07fe589c1448ddd28fe32e2097c3cd016603841f088b109720f4405980e1079a0f84458853308062eec0978cdb0936122c2bb80c502da0fb4615821106c63c1a097c0b301c20f341f088b10972349c23e833307ee32dca83812f00c2004c0e681cb0db904be00a9507196e377405988b117762fdc29984030666193c438816d025e01a40cd976501ea072c009828f0802114c71089d913c235e45568347290608441b197c11d9d04be00a95071bba02cc4588bbb17ee14cc19988710512458c15a82b9057a1ecc25f8d850e0e1c040608c2b06c65aac1388273018e0f4c097976487ef377405983e111622eec07083cd097211f42998403066621c4319924d2fa60fdc14491631856031c3da845306c65d942bb889b01ea503c550801319060184b21816c897302cc072447d81660f84458853308fa0394a82447d81660f34070842707a10f8600a83cd016603841998c3b097a2fd41f083a507420e6c5d08bb9179e122c25c8ddd21c50f8605984bd079a038423e83d1885e49b4218857107c20f4225ec3cd0166038421492730ae2336c1e8447d879a02cc070833308fa01842458ddd09725d940cd90992a9e0f9c2468ce48973005405980e1079a122c61d9593096b433c5d0448b99b6253c2bb956888fb0f3405980e1066611f424543ed816603844a7861f07da3612245c0152f0d11f600a8d27177230ec2018871018e066cb339099137201a4aa783e107ce1dac15a87b30e0e547463e43cd8166038419983cd0aee1ea43d6879f08024cfc00983ed9c120fb21fbc0b30a665f4c5dd8c2b06c626e21f6c015016619bc45883a8879b02cc07083cd0cf619dc6ee829114764934b1343cd8166038419983cd28b20f46a3f85ae879f0e945d143cd8512458c1ff82e9057a1edc44085bd0cf50d5605980e10af21804691867928fe57bc2e5870d0512529415e83fd231e0ba400b4353816603840b1866b06a605ac386833506aa3cc46584355802a02cc070835302d60cd4614870d0cd605a461d973b2d6a0d5400b881d05d2540461887bb0b46)) (q (ReplayFast.packedGroup 6 0x2ae72b82e6811b005c07f808d0f6e5294055826507de0a0c0e08015002e4dac0428819101203fcb4d808d039606f4410801d06ca094438882d7228e0494936809118f90b5e939923b123621f42cc85048383005c9b580ff010a5a6c24982d7039e065c0e042d7802e4dac23380848507005c02188b326d6021440c8c3101fe5a6c2498bcf01ca005400b936b008622cc5e7808518760a0cb4d4261802a005c02188b326d6021461d80ff2d36124c1c88261179e22441c48283821a12d2130c01504c230ea132c01726d6021407f969b09260fec0ad81c180d2049600a8017008622cc61d85130a0a17f4a2a40e5802a1fc461d889107120e3c1c8962e81c3005400b804311661c449b58085103230c461d880924561dc43f8970319822aa40b694550d461ba2055c01701fe21fc192832b015502d6a00970281570054388801726d6021440c8821003a094404888092d3648ec0198c7c811b00543888017008622cc9b58085103230c461d880924561dc407f969b0926068c40f87f1161a21c443787ad2436140404683f907fa453c8c7887f064a050c5e789031772304c1cb816d28062aa45568235046e3304b8182e7042638d44b58c9b1809023600a856f010a00743888017008622cc9b58819186230ec404922b0ee25a6c0d188210fe203fc436840324e649b45fa914717724e341d0938f28062a8c5548aad046635e4660894d23c25c0cb498c130a5e31f41b28db4810b005c9b580ff011a02ac042870d01c90216042808d002e03fc9b5833320d25d0a042c015002e010c4598c3b01fe021405580950e1a02d4440808d26d6332c3da85c304ca515204ac7b3012a1ec2046c015002e010c4598125185202ac0428c3b161a03fc9b5887110de21b49428bcf038221ec441870d0e0e241c47f80a11862114c248849308fe1dbc0098bf50b4e0e6c0469467046a08dc5518aa915422ab46608c83129a0dc4141815f07d20fd405a87b50aba15ac0348c13052a2c9c65980e10206084c4c78ba1126e518c453841717710a0e00a8017008622cc9b580ff250a2f3c0e0887b120e114c61d847f17ea0e6c438812518521c1c618876f28ce2a84641837101ea1c344418881010a5d941418c13294603746e74283802a005c02188b3038221ec61d870d1102021406d8e771742192477c426187360e5c5fa8d2b1771070600a8017008622cc9b5826101fe30ec0e0945481c3005402188b318761dbc586936b10e20dbc1b88237020604041738917123648ac5fa87f520360382130c01501561ecc00b80ff010a1ec404a828f008622cc9b59285179e04946148c3b08a6124c23f83f100262fd42ba856b07361e94130887d111e304c618876f05060b1e4f08aad28cd0a0e4388371196603d41418ba084c3005400b80ab0f6203fc3d9828f26d6124c009856b0aea1e9402188b3250a2f3c61d847f17ea0e6c2e085a707e2114c04280950aba04946148b0d10e221bc43688ff182605b45518aa119060dbc1b88cb3046603d40818ba1233e036461897651d5e2c9c11a821301e2263c2858ef882db005402188b318764dac62d89172455049600a8017008622cc61d936b01fe049405587010f6602143d880950512304c130859302da241c92a81f51b9d05b600b80ab0e021ec4130859301fe13d43d2921b0b7205b49b58125250a1ecc042809505ae0b1c6a742d7802a005c04280ab0e021ec407f80431166098427a833305ae30ea130c015002e02ac38087b101fe1ecc147936b04c2124c009856b0aea1e942dc83f1008622cc092928502da021404a8c3b0e720b1c16bcdbb01e25152163c01501fe0fc4229804311662fd461d8bcf07364dac438887d111e23bc61893f52456317c5508c83045a0dc4a5180f505070364bb24261802a005c02188b318764dac07f8125250a2f3c05587010f6602143d88095120e21fc39c873307f608443b584031e0e08b45dc416d824a005400b804311664dac07f80ab0e021ec43d98085012a3c845e78d2b177211fc61d8907058e3a3443f8c3124560fec3b8840324e63c1c2c98cbc824b005c07f936b01561c04072cccb0f6502ae00b936b008622cc0558a6719be005c9b58043116602ac53380ff01ca223c3b581251d7e064a072c017008622cc9b580ff0156299c44780e502da1dec092416d802a010c4598c3b179e2fd49b5888f0326114c04682331fad0396195848f018b10fc0c940ab802a021400b8043116630ec07f936b015658940728891091e4a14062816d0326021c14780610daa453c0b782bd05ae11420b6c0171e81039600a8017008622cc61d80ab2d6a48ac61487bb01fe2f3c13082f5002603940b68397073a0a0a0b6c015002e010c4598c3b1136005c02188b31542320c55481a326d605b466f8c3082db330471f84a5008622cc60988bb26d221c46d4927f122627e423b8371196603d47a48ba081cb005413082f50026068c00b804311661eec0558bcf1826039461d96b52c4a48ac614808501fe4dac438886d17ea28cc09781930736519c618825110f621f443f8e3715462aa45508da91e4635dc6bc8e3f1982320c144872124fe01a4a1185071232248c070857d145626840b6837306164cac5418b030c463012185c2f1008a210217ac015002e010c45987bb01562f3c0728c3b2c4a021407f936b010e) (ReplayFast.packedGroup 6 0x17c43798a0713b2389c07f8b9e81cb202404681ff122e356405596730a061794072876b0ede21844348c2917b62f1c5f687bb05da0e6c9bd40e5901207fc48b8d59015659cc28185e5016603945f18bbd17a6519c5518d3302920f0c3dd81258f362182072c1ff122e356428185e5024a2f0c072867d0269049604681ff122e356422980ab2ce6140c05980430be204940a4c67d0bca245c09ac6e50a565d0a093c5e5122e1bbc37281e72e863e646f241258bca1cf4092812701fe07e2093c3170bca005c39e839b2fb230a43798cf501fe2e82092c5e5002e2f3c81a8d37019603fe3cd970081cb005c6098be907365f62070c40b095a159c09a40cb802a31645e6854d17e502ae48b86cb0bba1b944048d5903fe245c36592d711fe21ec33492470bba4dcc3ae80aa816b2a8c39e830f09e2082c50340ab901202cc35885951e61023648b88090f9e0b32042d743296d01f638184f70e71005e00a80ab002e010c45980ff010a4dacb4d8493011a01f46148c3b016a1474a2a40b5802e010c459936b010a206407f969b0926023403e8c2914ce02c63ca87328157005400b80431166304c07f936b010a5a6c24980ab129e0ccc8b18c3b0c8e2e84a2a80f101ba4d12055c01701fe0ccc02188b326d6021440c969b0926023403e8c2914ce071c0e1815b0376059409382910f4e46ec2c880ab11da1baa055c015002e4dac042881f01fe010c45988192d36124c046807d1852299c8dd921b151e100c6188c3b101248ac3b8873904220814113838f2de9023643d88810e1e1c340b284ba80fb00543888017008622cc9b58085103230c461d880924561dc407f969b0926068c3f88b0d011a1eec3d0962501560fe4a078401249a0af40e381bb00d203942ce8bcf05ae02c460981c101c2001c297807d02da1bba03ec86d15462aa46bb8cc10e4601f410887448163005c07f936b010a5a6c249808d0f4202ac1fc88090e22589415e80690f3e0492055c015010a1e7c3dd80b5002e010c459936b103230c461d880924561dc407f886d066a0df4551809d8a0e2d62046c015002e010c459936b010a20646188c3b101248ac3b880ff2d36124c0d187f1161a21c4437886d011a2a3c066809d17ea032c442832506560cd45dc96fd179e2a8c5548aad280634246608235046e05243d683fd0286070c0ad81bb1826084c0558e35016230140638cc92fbd052600a8017008622cc07f808d01964dac042969b09262a3c06680b518760df428a94548197005c07f936b010a5a6c2498a8f019a02d4065409d802e03fc9b580852d36124c0468a8f013a03361998e7e813b023400b936b010a02d407f969b09260274065c3f905121eb4132409d802e4dac042969b10fe48ea046c015002e4dac0428809103202d40468043116630c461d922b0ee203fcb4d81a30fe22c3445d936910e2100c04e82610506033407a81bd09be226ca018aa1046a08dc641837102921294939842708ee15f45dc89f7019624d20a4c015002e010c459936b010a20646188c3b101248ac3b8809d01fe5a6c249940f0f5a0a240e18261080621c40a4926d177218cc84c89b9002e4dac042969b008622cc0e080cf1a0a30142a5862c829306f4092c0b50249033600a80b5011a0274130801726d602144048819008622cc6188c3b24561dc4b4d81a30fe22c3407f886d182605245fa8c5b280634245518aa9046e38fc66082e704fe2ee4936857d019909fe00a809d002e4dac04288092456010c4598c3b18b62a8c6bc88191862100c3b8969b10e20bd44dc4149802a005c02188b326d6021404e82610806202440c922b18625a6c0d187f118762c3407f84a524e6109c2be8bb90382032e3b888711136500c4dc8f07155208dc06582171c7e330413f40cd9aee08dc11a887110de21b405582130a5e14b448c8923142628ac4d0804510720a8402e84af0292143c06680b085eb031c8a18ba103c23322141c0b5011a02741308403002e4dac0428043116603fc40f8871110a0c941f5833517721edc5518aa9243635e46608349002e4dac04288092456010c459881918625a6c0d187f1002a031c61d8771161a304c05580cf0c523012130c017008622cc07f8bcf06560a0a04ec01726d6021407f969b0926010c45982d7179e0cac448809d0386098216bc01505ea30ea05ac0150e22005c02188b326d6021440c8c3118762024915877101fe5a6c24987f10a525c0c6608aa9066a0b5c05a826103860c2a05ac015002e010c459936b010a20646188c3b101248ac3b887110fe214a405a4335802a005c02188b326d6021440c8c3118762024915877101fe0c941dd42d7802e4dac07f80852d36124c02188b3103230c429483f91f3a0fec14481c302b606ec03480e5179e038400a8c3b07220e6c5fa891b09ad023600b936b01fe0214b4d8493011a0ccc16b8a8f1cfd0b5e00a808d037a005c07f8333008622cc9b58085103230c4b4d849318760b5c185c0e5179e0bd61cd839717ea109c5dc42d7811a005c07f833326d6021440f969b05060b5c0b2815b23761e9490d85910aa10b5e00b80ff26d60214b4d8493129e02840e0c015002e010c459936b010a20646188c3b101248ac3b8969b03461fc45868c13280202aa0dec015002e03fc199804311664dac0428c3b2d36503c148930f0969))) (q (q (ReplayFast.packedGroup 6 0xc4c00041318262325a33cc5c32df516fe3be85be8b6b22442da41b983aa06e204ac49b0129018e03196b68c9f193c35840198c9e00620b9c64f02e505be327816e8af7193c2bd40438cf2010a339c673008519d633a804282d705ac02140df81be010a2b9c573008519ee34c80428cef1a74021466b8cd6010a0aec15d0085058e0b1804282d305a402146718ce2010a336c66d008515b62b680428cdf1b2402146678d8a010a328c697008518fe34a80428c4b1a4c02146098d22010a2bbc577008515e62bc80428ae315c402146019bba010a2fdc5fb008517f645f801718e917b645f8017118d178645f801718d10a7645f80171c21013e027829c84d71184135400180022d9a22fc39708bd132645b8e70826304c4739406f899201ba2e6d2311539172e45991048493224412445bf923e271a2dec8b71b3116e61df8b4e8b6b0cac69d41b98d7206e2174c2e90b6916be1d997348b5b0e84a1945998e024eaa2cbd707037902ee569824a816702cc05d459581c6382a2c8c0f12f7515d645b8f768adf0ebc6ef456791025d12156c789055915560148b5e8aa31e247a7454d804e2d6a2a3c0672c8914ae1d096aa8a3b120498343c7875e0f1a198c3310d41146e3c08dee8a271e24baf44478f12111a284c3ad188114161c992948a07009c454450186565e2a27dc0872e7113e648d92ba89ef49349b044f591264bfa268c789203d133e1d685ec899b164c27c42fb88f60bea261c707247912fe38394a0897b0f143f244bb911604d21ccc39903f112e6b2781488947128c0ff42a5854a445a25bc90d096d0d8e1b18532895f3ecc0ff403f806e00fa24cd5550379125e37f915889235bbc0dd448bae3a070223ed139044d119eb28814888a35ad40e143f7acd2157a1facad904950fc6a53813487df56240de43eda8d214ca1f5d5050a650fa662581bc87cf313c0dd43e18c86092a1e8c517228107de00a8ba907462e4412180470722435cabd83d30dae038c5949138818300545d48be904860f0c1c880c106562f4c1e88bf70166010c24a84692af617c41c283b10d6603d40fb8a370c810f460718be907a2145486a40c1802a2ea41d18b9117e22fa41218047078659443b8839107a6541481380c1070a0e1c43d887d0c862f9c3f0977327b21a94a40862301ce14543c594e92b25030622982db1d8a09dc060879500862e245f643d391224cb21e8d1390fc215543529772879b24fc93e43c397520e8c5c8801507220a5e0238255052d0ede40883c2852f091c0238296831f011c3c4818e855719dc02142978bfe1e248a8818f2bb649e20c7c2470bfe5b4c15991ef1bf505c60b8801517520e945c583b1002e59441c880b31122010c01b9743250a313c5da93e52a6641cc2d38ba705562eb41b280470bb2063c55d8ab5194a3734538864317561f845d8963f0f7a276cbdf89950a0e0c342a985291b2a131c11986b919e60e2a0c7cba7052e5664ae7867d175624545d84171802a2ea41d28b8b072205c402383cd04aa5ea4839417197520e945c58015072202cc448969b092e04340f083b707120cac0718171031e04ea1e6c79b0f2a4c220ccc79b1526245c0cc43c38f06091c4498fd71b1e0eee441854687632ee40e183a117e90e3e3b8874c86ff22e44724071968a01c45634015802a5bf21bec01509a10dc600a84cc86d700545c342e3802a0b8a04bc015012d0d6600a8c7c807f005401f4355802a55721a9c01520d90cd600a8498861700548b342f5802a1732173c0152bb90b8600a96188183005406042df802a3a9216bc01526910b3600a8f2c85430054a2f4283802a515a13fc01528ed099600a944484c7005495f4261802a24ba125c0151611089e00a8bf2842700541e941ff802a2f320fcc0151869070e00a8c3a8383005460841bd802a300a0ddc015176d05b600a8b9e82b3005444a4149802a30ba09ac015184d049e00a8c4281c3188c28393948157087ca78408d8e2a43e201bc80914b600dc48b88ad26b100de00a80ab08a63564404891703fe02340598017006e295c16f84932ce621ec43e8c2f18622f246068bef0cd2038409a8aa3024e34cc18788c3176619f41258ca92c9d04d600a8c0d185e190c0ac9706824f0054617839b1862005c5518aa11a66320c63988c319662ecc33e95810495038600a80b3008602ac4048917006e0b7c60685f114ae21ec33496730bba3564617808d18462fbc0ff8bc918622c0400b87bb0f921f1c24d87b30f62219c43083e70aea15ac13682630ed60284034917928ce05d45d98aa30e6e0c3c58c8a06806f02ac6ac891703fe2024a3680e517de245c6ac81ff28da00dcba18013037e475201bc0ab1012245c6ac81ff28da03945ee8bc9062e02346118c0d18622c0400b80b300860b0401b86b30d6a1ae447f893710f64cfc3dd96df18ee05444af4037802a02ac40489171ab207fca3680e5185e2f241cd8bdd1862102c0598043181a17c418b8b01002e114c09386f11a7e21e44c9803700fe33d44ff89c9156a1a1c34280e0824f005417080b3008602ac4048c0d0be230bc6188017267e1ee43dd855d220a593c33e812681cb02cc3838e51039a5d0c6c282e1233e528427d9720815700546ac891703fe023405980430e7a02acb398503002e17940728bcd099a30445f98be1184e) (ReplayFast.packedGroup 6 0x167c2a98087810e28d22a9c0471bce07ac91a804703d605042a9965b0dda0674492874504a259e47248d5c8e8b07ac02382410a72024c51a459f808e07ac0a08de70e8a2f243c48ee3056615642ad8a350eae5bb468288c1033a167c32786dc890f540c00a84872e864c823a2c04703d605043a283030eae1d243ca97ab0ab209d42ad8069044213cc06c4757924a3c0c377474584ee136c3ca89250e9118861c88047002a07ac6f381c91469154e023965b0ab2154c0ce86210f2a03cc6fa4589aa0600542c495ad130635d4487473f82c6010a39dc6090bf6312239cc1c107462e5239ac79503ca011c3bc472ba27a069a384c1eb04c914fe31f853e89fb13f4b9b470582d619d2381c4531dd51b8ebde8b2e8dbb189432880688dab15642e48e908da7078c40844c1925a1302364c92d0cde4c32363c5dd0cce1baa362c1690cde0fec44286748d6b18fc6d746b18bca3a4a354c78f125a0c240f18d9f2be91a761ca816c8d2b1acc33a4691880a157a2e1c22d06c114fe30086728a1f1df437f8813048a0bfc8e888650a7e1cca27ec403080a45ac0dd44f98e0a3bc227ac16b2ec903be2198d5701de0eb41ae44f18ce652ec0214379837607fc00a9290851b291c45240bf865a02fc1c5425f8f76224402b83230e0e20643d9825f09ea1254841828d09fa32b212fc7bb0e0e20643d98c7911220c8c9f29743025e004c94285c126964d7c8c08769055e0de41ad405782e2206401b8bb502e2015c38484df111e097c5d481bb15c2013427887690ec252249f48233048e1dacba18bb1002a2e948d2889b0a1e005c5dc8aa3154239d46998c830d0a1a1c46281930836114c452803506dd13c602b853902e1015e02b84f889a3223c261812e80af015c5d881bb02e20e1e0f2965e80af06ec2688c5b154634cc2878387174a143c0b8825f175206ec570804d175a17c432184f118b62a8c6998d770ee622cc2f088c50d0a1a1c20d8057115e284c4d38f1d04322a6c37b8a06870f05c444781bb01c6091c2e18387077253ca2e1c171111e097c5d4848f18da2e9c41185c289a305c412f8391002a038c2688dfa8b874f4c76d8bb88a1f05c43de84f19772039640c888f121a4f4c0728e4c82e300dc5da85c3176206ec2878c5b154605c4b1f804d08d21a445d392e9244613c40264691947a05c2287c17104be11a400a41718376097c5d48037176a170cb1f8bb1009a005c5dc87bd0a1e0e4400a8691112202940b888f525b6090c5d68387174e17c4186966a8a1f2b8412f8ba90b8606ec5d98bb10ede00dc5da801717721ef4b1f8e37009a178434086850d0e316c5518d331aee1c84462841b114a283c28780090a99029605290d72e851a4612f81bb002a55ec0b845c38b862eb22e2c6810bd64a322e1c1bb0fc2190c5d5425f9e42356412f45899d66540a12fc25f19be0f9a12fc58904be2eb40dd84872e86540c48d85510c860c0ca7f8baa8b13097c0dd84872e86540c98d85d92641097e01b825e89e317c45d6425f809a2eb45d28ae1176a162456f825f002e114c23f931b25d2169c2788cdf1765162644d81ba89f300dc5da44879236121c17e855084bf2b7c5d688291772005c5548e3f154634cc48d8589148224143f88a6307ce5a6c0f1825f08064064463425f83c62ee448d84d709f2097c176826d10761eec3de873517611626ba181bb05fa16241e594d48b135d0c243891b0376136c0f594d48aa30e448c9950287ef0cdc1d183f700062e8225bc5eb22e6475a118c83b0b1220fa08bcbe9044e11f432381e50bca2e444c1804708da156c28f83c326e601a40f3861b01ce37b437381cb2dda045c17f82310aa10f0e4c1853b008e17949fd830519260aec10e886501ba36b440840c1802a0f0c5d483a3172203041c8879b008e260c2f28e910b9214dc5a896d508fa16ec9b9917687a7079c32886e683ef16ec304917681832ea41d18b91002a0f0c1c881f701822fa4023825500261a54283869d07a6148c23e43d397de2fc43b88bed096e170c5fb83d30d42199a2e1cbef17e21dc45f684b72e86207c34844b78de617142e185770d422fdc94284b717a6005c5fa83110f7a43c2350ca971cb659d234ec5e70be211f430486998cce1a5e2bb86728d2b17642a9855b0b9214dc2e08b510f2a1a442f385f108fa1824311469197de2fb43798bf107a62fdc94284b717a62fd434a87bd0b232ad493843d397de2fb45f88a9719822b2cb3a847d076317ec304867283ef00545d483a317220e44023825507862fbc5f8852917d21a441e9847d14be18c41d8855322821764009824303ee4f645fb97730d4a188c2c8862d110253a488343b187862fbc23e852317da1bcc2838ba907462e44023852914be2fa45f886350762276c5308cb51a1a2af434a8bd30d2e005c5fa89930672231234bc6a5166a3decb5e8bf711b259d42fd8d1c8d2b51f4b1143b197de1bcc5f88ba90f761ef41d886a5192e23645fb8f7b204e3f945e94693808e154c8a085df0bb24f647bd850087a700541e18bef17520e8c5c88bf10722011c12a85290d220f4423e801d0a2a2ca407885d90026090c1e98bf71a2a5dca348cbe9061a0cac0718bd307a251f45f686f308fa2a04352867d0c122fd42f88c6a85ef22c452641af835e0bda027c051009d003e459800e8003)) (q (ReplayFast.packedGroup 6 0x237434e8047010e00541c881c103d63d2451a81c9039619ac33e8f690dce177c17b83f105061ef43c4806f263a01a4085815b07de2b1c3408b4505fa157a17bc69d01260e540e181f90376092c0ae8087002a0e4415687e102920fbc2f4868105ee1e9a335c69d008e0e4400a81eb146a024c1ca81c303f2237400b81bb02ba021c33587bd026a0ab43f08701029252f41f787f32afe23842af8ac70b8a1d12335c09303820e540e181f9010e06ec187815d0d3a00541c88e4f1cf22ad43f887f31a1a05245a282ad0e0e157c1f885530199071e1f6857126ca010c33981c70eb5198e14494a5100619ac33147ab948e444449c47a988d64e923d3c7450abd1e966e188e113be238a3ccc2210482187a3b6c00502a510a618184291f191d1638081eb0a92200c2e784292639173e0f586dd0b1215c493982fd00d11626a8091bb0026180433786728a9315dc03191bb090d134e03b86c2819b4834383849b0f6215dc2bc85711006004c93980cc89171fec3cc43ed8e0e206c24542df8b9e1ec2049c087072e0b7c5d3858909a6100c34e80150722011c3c48bad03d63d241568377146a502c1fe809104ea09043a2930f0aae14540494377808e41e451a42df86ee0fb2156c1eb05bd04a6156808902510dde0438317072e015c5dd846b072a2ee400b858902ba1db47a98b450fe21acc3838bad06ee47e44f685fb0c1219d42a487b28edb2b241bbce5d0d3a021c1cb801503d60c5c02b8bbb08d616241c880471e9228d407a81cb06ee08cc460458987da021c1cb80570b121e943b693088f4b1f841f647878f6219a42e7c57100d1134e3c385cf09a61fc41f68087072e015c5dd815d0d3a00541c881eb265e410c023810b0f273d2451a81cb03923d540348d6700de4c723c3c79b09a6021c1cb805717761e248214779836224dc57b81510cb2257c4ca45cf89a6021c1cb80571776173c3c7877d2085173e1f684d3010e0e5c02b8bbb0b9e079482145cf82ba134c3f8932f0029134e44c85892e360fb43b68087072e2ee400b869d002a0e440f584d3008e3d2448a83f10f7a3ca451a85cf1a09134e02b8bbb26e60c0c33e93731c0a23dc5d384530852134a3b6c69d002a24946b343edae520fba0aec69d002a0e440ae83ed06121d723b4c7210e521bdc151854c8ebb011c3cd805b057609e234ec0872a061a740dd475b802636dc25f4103820604041b547578ff60bca2a9c6b70be2070c00b81f9118639e497285cb156a1fc43fd87f90dea15746868ab11e1a15f464a43ed872200540ae855307d91d2697285f10381154e02381eb1236154c56f9423027d0fb61f6815d002a0e4456f83d10505167e37987f31fcd13b650c84ed0c8115166bb8d3313610fb60ae8087002a0e441cb8057072a4c241e8c04703d63d2451a907903960f44926931d28450f463c486e90dce01bc2ef931d0fdd0e5656f801485fb058cb1381a10c0203642bc804285bf011c76396f71a62538429c83d082bb0b7c1f7815d2a060054085914a85bf021c0ae83972cb905763e787d703860b7c00b81f907da021c0dd839502da15143dd8015072207ac0ae801305fa1d24563875709a6114c2cf4757872200543dd81bb0fae005c16f81c3010e0e540b681eb0a8a057400982fd0e922b1c0fc83ed0eae157c235859e8eaf53e400a47499a66000c462855f080611ec269459f91c61fcc0a4877d008e3b8a0aec08703760e540b6801503d61f5c0e182df002e07e41f6830f0a8a1eec0d1859f02ba100c7bf8abb156a397468687d9229649cc0c8855f08d64e941bf90e5200635843598931039e26b407a90ed06ed05768a580150722021c0dd839502da07ac2a282df07da07e43eb80170386167c3dd815b158e07040ae85d3243a157c32886c482b7021c0dd839502da00540f58d330006393c2af867d02b61b14524933d07dd05760ba81a304961fcc3fd87f9029224dc0ae8ac71a66000c8658e4f0abe205433e86850d8905763be87f10382057423588df0abe056c54483fb019a21fc8b4415d91ca47e4359865102ba19d40d081cf0c0204ac698459f83460c3c3dd84531006157c001840f24e24f849d28ac72d9a2aec6b090e5139e244c49b914b131626d40ba905703820d3435b901285bf00542a282df010e06ec1ca816d0722167a310c8252d2d167e0f5891b09b613dc17e80132e863da22a9c303057a57c22a2c391002a1514a8181eb2296154602387950bb23b1c7d48f868a8b005404381bb072a05b40f5808907224cc2245c5770f6112263e18814890f1b743008698889f199c3394251885210ac9a8413f827e48d437441298f360c2404585db292e04a2043c1ff2a06011c0ff8015072207ac24381410c42177c244808717a2246c2a884d70606066c939844e810f237404381ff0b1200541c88621090e177c244804703d605046f38251091659e43ca83d104ea0884a70448b808e379c0f58a35039623042514251808e0e4400a81eb091607fc24385df02821514159806901ce024e32183ee810f00541c881ff090e17640f5808701261d1448882508127011c00a81ff090e17641c881eb010e004c2a987890482155c04985150945154e00a81ff090e0e440f585890c42177c244808704a259e472484a2810f011c0434487aa0616243108047002a07ac1c8848707da) (q (ReplayFast.packedGroup 6 0x14cc11380490d4a52043118491018e039c28a855f273e1e2c06e88b9080a0abc387837926ee11144e54097809201ec03786a502262eec61c8bd1061e025c615836318b62a8c06181778ece1e4c9cf85071fc1030e04b86a50922159a04bd42903ca148c3018d431102025c0614113809201ec03786a50e6a05dc17292e9189a159c43e85fb04d247e456489cf1cba35ac44d8113095e049ca8b804702c215ce07a81e10271159e352807b290235bc31180c701ce01a428a939f057203742018ee713721dac583812685cb01ec0378f3d06661244440887d0bf603c413488b70d6e0a445448ac9139e35ac44d876b095e049c172830f1ef6044c42a4491af0635bc68e913c82ef012439a811900f601bc3528bb117522ed42488cff175a316c5518aa1155a27ac686894d0886469c2fd94811ade031c073939f18fe100c7bd872b095a40ac974941b02ee0f72089c0c72136044a222cd0d0fe23c52221ccff2ecd01263528049124217945b286ef032e447a024c07b00de012411381ff05ae14cc0e081bb061e05b43528c5d13b239746bc8ac923f217eca4080c7086a1a441a440bf97ca0d8c9b140498fc201ec03786a506ae2a846418049177630ac61c875b06c610d4313808f8c5a141c3c9404980f60d5c55080bf155a25346418d0d154635e46bb806f0d4a22dc22192e9189a159c5628f1505f20b6c8fc8773175a2fa45e18bd70b5a023c2028e1f0091110e45b84350c4e4b6407886b7151110d68408443033610d407684e488874e7cb1386ae817f320c68686a500f617ec31194810a2a420402186750aee1acc3378013017e1d6c0d38b48817f02fc199958c86af507425d877321a102fe2fd86a51ef6164c6678955218a010a03dc57311421ab46f58573017e01ea104c513024d02fe45086ad088a243452e859d16c901ee03d83230ae6228435684450886147c3c5892916c618b44408b310fd21f741ab80bf049a082475e4753972a2e3cbac8ba2865f30e422d8bde85b72e548fc8ba2858f30e48fc8c0e80f735cc2b98433189a2284356832f088a110c03d82db1e3e1d4c3c582690f9a2fdc6158bd10eb60d8c16347cda3f22b2425d8e5d1ad6316c2b3475b97ee2e8c3ad8bd08ea7228435684330bf615c427887528eb72f947138c148ea71ab43a945738d4a4e7c0758573290117e66ec872883bb17dc2bd875b03ba068490581c5152917de9a58d2c89c71c8c3908219134e2844271865b0bf217dc49f457381e2087c904444f8ae6113a2b3d7ad17bd01ee03d87cd08d2228442688d11bd6147c21988cf088a110c1918f1f0f1624a42c2862d1102159c1ab80bf2076093475e47cd80f61a949cf858501d63552197c8a10866216c3f58525065e2b0c315449f96c601a203dc7cd109a243416b85330d4a07fc113816d0b0a127c2198443088a0dc42af878b00f617ec72f8c5c893f0074194939f01d65b821b0cb311cee0d821c5c27504de1e6c019435d90fa0e2a16dc7e306460e4416d8f05093e21f41ae449f87221f8c16d8f0506460e2c1aec35d01d61e2a1aec35d0c56147c450438b81e22d84196c23f06590b6e221951e839308fc6d1838b04de072416d849e8fc7032c3e6cb6129ad1ebe0f588d48f5b32946b589950e460cec44d479390521a94078888510fa2204299879315be30ac62d8aa31aee1d9c46c87bb272a1ca4619821104821e2410787a10ec51d9e6bc8bf70a660cdc07885fb110a21f42f3888108061eb4063862d0a3e3dec5f2810f1176386c50382110de630cc1208789041e1d9c01996f08f5b0cdc29989b9069e043c187821106622f423c9c33715be0fac29987d70a46030a2c9c5fb0ea6420402186750b264f523a9c5fb0c4d1c2e05380d688bb11746424085a7f2021234ec1ff0abe0dc497e466b8a2a33621fec04319a60ff2327c01d1ea2336c032857a84b3189436e9127060e1f5412c84dc84e31e6c13844718652315c04043f191061c3c386908687df15c43db4395845a5a3463043458d02534217bc42707da4834401801302d239f20aec163033a3d440b5406f80de0574a8d8014833b15e438687b082f711c43ff82371b91055e3858eaa8127000c989406f872a0e4400a869d012601bc299815702b7013402381eb12363b1c09f8a35033a193c36685df2641055e049806f0a661a7400a891b1acd021e0858789008e07ac3c9406f8126055c03782f7038101be0ab867d0cd61acc0498395038607e446e80170d3a011c0ae8087002a0e441f882830f7a1e2438381c10d6e07ac7a483770dd21b9c7638a35281601bc2ef8675263a1b1443e8567017201a42af824102b611ac3b18ac71d41055e33586b301260e540e181f9002e06ec125869d010e00541c8834507e21ef472781c1156a1adc35f86c103d63d246868ec701ea502c6e180c7126e24c44d68157037a18242fd867482af261c7278abb1cba273c7698ab5061e17a4972861912be4d3438c896126220d340bd8156868b19ac1ca809302ba1a74043801507221e543808da107de0ab438881c303f2005c0dd824b072205243f9957f0abe0d143a947a78ae2551a3a9c7452cea07021a2c30f15922b1c5388d3321961d548cc88c70e6e22941a28a15141e1e9cad7887312c608d43a947a79da6265464486188a2317ac7fa85108cd7024c1ca81c303f2) (ReplayFast.packedGroup 6 0x4de31c87930d6a01240778ac9194a35ac42e864908660c943b9864318b6519c1c88b9517860d6c14b820b026d03be30188b7064a238c22984611d5a4b0c78180ee8c731e4c35a804915e212645fe8bf90ece2eac0618c5b15462aa45508aad1aee35e471f8cc11a1a320c4a685ad243a3f1421b822317fe500caf09343167e081423182ef107e08c4716420598b62a8c6bc8d77124636d45ba820523c1057631c815c8ecf01245fc8bfd09321e4c35a83250866180c3b3921d116e1adc3798ac91d6a32941c8813706b51e4e35a87f10fe61e4c3d0885d0fe61f7c5508d0d0f9a22dc21b95508fbf190c62d83a117591f363f995510ff61fe43f987f10e0e10dc2f5857500f226bc3218bad0186316c5518aa1142e320cb4e823b1e262f0a3d0c04917fa2fe45d58bff01861c1c21b8c5b116e1adc5508d0d1ba61e7eb4e8bc08f271ad43f9876711461e4c35287072aa11e4e2198325119a190c324949917291d9e45186030d6a012424c8bfd17f22ffc38386a5119a1d9c5648d6b18b6191ca33839117260a5c5e047678d6e22dc8fc8dd308a603bc5e046b58092436a301c4330c7e1ad4301939f0f42058c903460388660c9431f86b5273e1f7c0b186032b1a3e7433380128ea70c7418f83cc8e57129c8f047058bd2265418786e983fe063c322816c8cf3289c33c46a5864a10cc6d7889f09a91a5637a86f70abe1a446868c830c9a506c4988103135a4d3498844378e0e18fc35286950cde199ca1082df002610dc0b1828f2b1a1ee42bc83328d9b058c03440ef865610cc0778b2d273d1a5640e881b033a1a52357c06100250676337801280473a5c47188b70b3a008a06fc7010fae067416f860101be19d2356cd21107d1a9631f87070d2a50843014695903a206c0098169055615c43cf913c8d2322e4011440992da102457b467980ba011459b88408c9b1b047858409a13e008a1eec40907360f72204cbc3177a22e478543dd8c862f5caa688b9238d0b7e63f82de828f10245a9814707b918764af848a8c0718fc30185710af23dec034840d02c6589a301ccdb0a7d167638087d70a9218fc2c985890ae23dea2c9c63f11b11036300870485370c44206829a8acf17049f444e597ae2f0c2028e1b08aa5c347d842cb86260b2a248cc332316375a233c8bb029e5a9222bc819086b1c1cb4e436388ae43f2174c6f516f9089672b8cc31d5d081620b805c83bb17fc65641c98af219aa0aeca17088104b690c8be881db15c402180e782ba05a4b9d40c1847e0ee46d1887b041d01ee8408b552fa9012602484691e3e01ea05fcbad0d6e29b2047c0c1074a590203dc0490d4a01ec54080bf110221f4078808f0a4618b411280e70c063404b3e80692356177c1029315025a19e4ab440e78d4a023c291862d017e03c403d958701d9023e05f80f10bf6179c024807b011e14cc0fc81bb038204d445b86b701ce07242af8311031e167c0a441c9826a01ec0fc804909ca2b24652818f024e052435096c30de614a4119861f07721a4c0d3c21114e5039e04781c1017e17ec29986b7116e04d403d81bb03f2089c12580f103de05b41cf80e70abe0c44202845b213e03dc5928ac9158e2b3c37a89cf13d6253449c834707b612ac4db82ef20ad039e0478135038207e4299807b017e03c400e85fb0d4a01242728ac9194a10d4148862d0a0e147c7bd88d9273e1eec0ee89db0291023e03d80bf01e217ec43e85e700921a94134808f01ce069c5dd8bf707d630e4615810f17ca316c3b9840511762a8c5038d790f261c6487c41a79502069c35b818f024e38ec5648ca51ad6226c1c880c108ce011c0e48da304aa0e84108970505d2532c70c8bb081cf023c05f826901e217ec43e804901ce08745508d0d0c8e05de3a98b90811f02fc352807b011e0d8c5dd83eb187230ac62d877302ee2a8a1b1c26900f603c42fd887d009222dc35b8a8905222b246528d6b031e049c44d8331008e0ee406084670422095496d83a100262ec470c9724831f0ee40c7408f817e09a407885fb10fa1a94024807b01ce0d8c5dd8c3918561dcc21a808e86c721f4073821d15423434272421da1a2316c25d40e787220cb205fc6a500922a0403d94292902188c28a8491017e157c11385330376070418888b9080a116c1b180e701ba011c1dc878b047e4f6410e94e910f607221b1c1bb018e05b4840839f0692272c68691f90d2a239205fc07b0092124435286230a2a52040639429150202fc1b180e701ba1e2c656939f18fe1c3c14397751d7a083a05fcbbb17ee0fac615810f017d0d8ea4080c700f601240d38593195a049c1b186b70ace38ea2c9c1a7290201ec84080c700921a9433a8cad0d66049c71d83630acf2b246b5889b21a2191c25c80c1271e2e2a248c6a52902124421a44e58d6e22dc544444597d2116c5eb4363ac262eb439c8be926c62f5a1a8c48d039d0b961638131a3f222dc6888c0c82272eec30e8bac81870e840604049809224343528a451ce601342728351026218b4707801d10fa147c4aa905900d215ec0cb86e90d9a5a6c9cc40979176008a024c6a50092025c49085e50dde079c6ce88d2812f012439a807b012e06ec0ff830f038214cc16b82270496012408c8605026a030c2fd80f1116e1adc59281ef20921bd40808935147e1932061c07b0376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc5eb8c0d08b63a5c6888ac907220e841d2839b194a29c45d68b951786365c6c98047078e14a411985df0fba0bd4283844b099a2baca35838b1476036a09bc69100920fd409b8ac9159632945388d6b1c7e316c32183a117aa088c5ff859704ca2eac1c7874b26860f1c02785290c6a18c42ef859f05ea0c7418f85071266461439240ef81de303c5fc8bd70ee63a5c5648d6b18b61924a338391172a0a5c5e140ef81de04de321959a810701240419564824307f411d4083809211f40418d830092190c83340838fe201cc02487070106303c5fc813718b6343c0904137873604da090cbd708b61fc43488c5b15462a8464181210c920a6409bd69d17850486b4e83dc8107012404180ef959235ac09086470c86519c07741218c861262041c04921c2190c041410598fe0b7c03395cc81071934245869100922f5404183a5073603be5c9818f1781020e1fa87070fe2316c5518aa10f3e320c18b953d19fa020c503407380e6092c11381f9026a070409080ef037604145648ac715962b3c6528e5d14e238fc4a68137024e05243798d971b264d0caf0852904662cfc0ff81a7037604d4113804907220e7c0b680470d264f64283844b0e4a1c8410887bb0c3e1edc43d870d0b29069e12581c114e205249a182270376397437995e1167e07fc0fc8d930466365c2948ca52116273c02481bd048621c4581842505da09941dc80470d26069c1374243849629c40e081490de657840ca93431cba2cfc6c985e9142e0b8418a83cc826f01cc0e0812101de041456489cf037601240de85e9026a089c1ea8437116e1adc0fd8265026e1c140c788750e2a07fc1a58615004104de0de81c10bd22b1c45b8a1703f6099435b873d1592397409b8077031e17a4113824b05ae07fc71092291b16040417441fb844e0e7c0fd82a0826f2b2472e81c1037a089c09b8b130dd107ee0c7816c826f092c11381f9159638fc567894d032a070445b8ac91cba2b1c0de85e9026e09920cac46305de060441d87c1084904de50b873d044e01e44d7823b031e3c4c0ff4105837601240de85e9026a07e4113824b243a10dc09381490de604141c8839f054205b40238255026e169c35f95e10a5e0b9c0098a75077a26f46794137a43a0e44150804704aa06541c98437024e18fc7e28049026e29bc6cb8d930a5208cc6da869303de112c300853f00861cfc333816b18fe1c34aa341379f8a48746bb8d79026e21c40fd41958c7e0b04b4380130d6617642bb83d30d2e14fc63f819483f7422c1c9839100f2248c1b389af144e014c20b80d5008a0d341088215066208e43008d9314e22a3441f82ed095209bc47482430d661a5c0094137a83604da082d21d086e05243798fc50bd2092c45f832110e207ec35f91a72bc214bc9b68a6f14ea29c46bb8a2f1af226f45468645211619042198b03102a1a3c4be810527ba033c1a48619094e1c7c41d41fb8496487421b8149064221c40fd89d913fe29bc5458d971b264d0c59f81ff065614c423182ef23be060420a84248a6321c47e2921d124618d447484531d5a14c45358d1f1606017441d872b1b6914c6379863f21160d9c0ba8c7f00d2177c2b885a50a0e36d40f8872483f73f146bb8d7921162c0c1b382ef2d0e10945468a7103f510ce28687bf0e41109611886ac86cf24dc491881500ba14344ed43219f8a4874470941b0d9e04dc53781fb8c6a365a09bc937141224c437985e91aee285c50384410596142c2b2898e81df04840248073037a07042f4813503f2089c12583d5066e0c94219860301de228c45b86b715922b1c5658acf194a29c45028e3f129a04dc09381490de6364c9a1859f009e07ec212839106ce0d6c1908211015a1c94309865c884b364c0e086b7116e17a42cf81fb0de657849a18d97066e092c45f84250a62068c322816d0a6a07fc1908b2d015a5d449cf453586ca52641e280470dc228d2212c46305de5a4c0c08231084914c64a88937015a28249b34137914610cc19280490e0e1a9446685308243012403981bd038217a409a81f9044e092c1ea87f10fe61fec0a48707086e22dc35b81211592273c29a81bb1d96160409b87052d3a21d437a871503fe398c9ee8b7c8b035a74150413783822b240dd8e5d03f21fcc0a487f1044e04dc589969d03fd04de0dd8acb1c7e2b1c5028ac9139e3b4c0e086b703f21fcc0a481bd0bd2089c1258137082e0354132818f06f114d603981c10fe207e43f981490e0e50847818049037a0c942198645293205b2298d49904c904de45b87fb0ff2122c49189870cf2143433f85811d061862090c1490e0e47e4b4e82d680e7012423e863910ba04dc31c87930d6a1dcc3ef8aa315522a845568d771af238fc6608d0d1906190c57a8bad018614d44368871116e2c0c21b8c0d0e96500c039807724fe16cc2d4805d024223a441f89a9094e57f2039d40319821dcc3a5861100e6119447481b1036a590c71a84eb00ba26a450a8239001214c2308d4030c225a1c6d486c314a60172308c773040a25b4090453595ea1dcc47088e32836184423284610a6a30341059403236636d229acd771af216b451787730e7a10dc2f5968b126e24644988a1b0a6a194c43a895f16064f7406788150e3219fc30c46538bd628bc6bb8a070596142c4c787250ca65ab23b3c5710b49) (ReplayFast.packedGroup 6 0x1fc42f28124816b1fa43e88921248e1c0466388d302723bfc05a8f02832f1edc2bd82b9242d0656006813d8fa2201c38387b3027324846df86df21e5012e00689210fa21fa402592470e02331c4698eff1e0618fc15780b585725c8c3db92170af5012e00687e900de1f4449080490096037c0829447001a1fa45518d79009201bc97482f9189a2a8468686911ac204c405f91f917f22f0c60685eb016904c6490863f1b7d0416923800c81bf226c132876b0bca011c36a886080970034024804a81b30e44934806e80971e042f2892104ca012c02389831022156c29c88610fce149a05ec8e308c24b0a025c7810bca0994023898303c2156c29c8df50ddd008e0b4866f0ce9008600c894e801b012c024802100460e4405e87d70e02037c08282270a6607e40de855f02921a4422d87f311c62b244e7800d03761e5427e84f920721ccc0b6822b0a2e011c21e959301b204f2082c04900960084011800d0203030cb2f400d8f2a59ec116916b033658f46a1800c8047008402580490046089c29981f9037a07042f480bd0abe116c06f81490fe63a5c5648ac7159e273c4a681011e3606ec20283111db23f3480391cf02a2153a080c7d70abe18fc2c980b10806228409c81ba817b02f402540238092008ca2340df820a037a05ec7010fae1e547928e5480470084025804900461a4405e90db02020414b978aa11a1a04c471d86b70889041638087d70ef6224c5a690390a42145ca888f950af504065f38bf917aa116c688864717fe063c5c940bd80461a4402587d70042012431f85930162100c45090db017a037cb978aa3154235e44f58d0d1c760404a91810517a604e676c87952edd0416b978aa11a1a3a5ca9241018fe6237c821895d17b9037e31f87d70162164c380877b169a40e4b6b85172a22065c0718cad0c0219b4a158e32817b1f5c0248be717aa116c3ca84f91a2218040ee8bfe8047012c380802100920cac2ce8195116e090c3f890db00465cbc5508d0d11c6114c7568795087a019472a4023916e2fe41f4898c8043012c010806f097a032a010c04b0e22012401182270a6606f40e082d703fe00842af83710d2202f48fc8e1d164a2b245638acf0c8a273c72e89eb129a05b467e8101097a06ec20291cf1db20f6c2a78746817b012c38087d70a661a4402481bd044e18fc2c98403016222840dd8caf0f2a13e40b690392dae18040239775032e064409c93f70ce902c62ef85210ecd008602481bd0bd207fc16b8533044e092c02583d50fae1c042ce81950d4a22dc8fc86b7029206ec5648acf209200846c586fb0df20c3c4e7894d02021a0c33f91cf12f1008e0249447034e313402580490d2202c423e80230532344408240b1834e1a441c68c4d00961c043eb8f1516921fc435987b10f6602c4172877b20723dbc7129181011615ea058c7010fae1ecc3d8863f0b2615c42bb82af00d2037c05881970322532c1038675039e40e443e80bd0a960f4a14cc0490096069c62690d900471a446008bd51782344418b8bff0ef61dfc81c8bab0422101470d8f071dbe272c4188d0d0045069e02481a7288d090e38087d728423c0c0588f6720f9069e024847d0096167445b81950092069c86c8643178630342308d10832b012c3eb8194834f167445b87d718022f042308d1117fe06563bd8b4d0a423952082c71115922b1c4e78e5d13d6190c132954d09ca12f45d640efa7ba257a04dc5d90ab1020e258809b0959012e024804b075101ce4498160809f0bbc8ef84170849012e02480730d22020c11381bd0382157c2f480ef1d2e2b24082839100960d940fc8e97159638fc5648a71194a2b1c09a824b028e049c0a486f31b264d0c02795e1140e3f3418e831f126624fc4d08a27135e086411c8ce705de4ada0a3c70711261e2412385ff2405012e1c8813500920dc403780cb132a051c02386f10de631fc0a4878903021ecc3db844b0aae5c8c0254181806609dc13c82292075041604181f9044e01cc2af80ef1d2e2b3c4a68acb1c7e070402481bd0bd204d41258691020a060403b8363032a100c202876b024e0b640dd418186ca07e41138e97159229c456381c1037a17a409a824b026e049c0a486f31b264d0c3a98a06826f063c1324105844e157c74b8acf129a2b2472e845b04960dc40ff8e61132a545c62e81fd0de61bd4080895f13322df417793b103023602077c083038204d40fc80730d221fc43f987f90ff6052438380ef15920414b4e87070b0206ec1c88e5d009206f42f4855f0d220dc40ff80cb028e2654023878926ee1bdc37a8033020609dc1199310820b1c1c0e08049037a17a409a969d1cba0dc40ff89952a2e1bdc09b40ef83f21fcc0a487070fe2089c2af845b23f218fc077858103760414b4e8147ac92032a077c1f90ff61fe4113864d1246265c2af845b0fe61fc402481bd0bd204d43488243028e03bc4fe8831096206040d34243886a0522077c1f90ff61fe4113864d1246157c245909f009203bc0de41a78c8a07620a3c1ff06e2157c64197bf1326545c09bc6f5020503be0ff8371132e268c2af845b0bd2092c34880ef14c227f432286371fd201fc4ec86f712be27ac0a3805500a614343df81d90e5200c410c40ef83fe0dc434886951325020e0398049010611f402495650d220124077812721b6)) (q (ReplayFast.packedGroup 6 0x39c58f827e80b700342f2803b00de0e440e481350542052437981bd03760c4419d83390abe0cf4113839f02da1e6c023898301fe156c36a85370b82141cb6a85270b420cfc0cc853303ae016a19fc00d002e070c82a872680b7003409a81490de6070c39291bb196a121c55e91d6807700dc15081c9026a052437981bd00b60cf400680170376070c11382cd00760d2485489cb0c0e264a01dc0170c2a182c01d433d81a2099216cc0170692366c46440d1871a546a02dc00d002e0724150813501a21dac0dd830f03fe179429981c303ae09940238983077203fc2ad86d51f5214dc4b796d51bea089c16688c500b61b9c16c8ac084eb24b423c951b12de0c241d98dff09ee081c4eb92c683af00343b5830f03fe0c442af85e5037a070c3dd951b044e099402389830772070407f86d50a6e170424d96d50f62564c24387031fb903460dd85e504ea141c068879b0725034600b800d029214cc19f824b037a142c16589c30c26185c18a81c3105205b40688217067a27941a088c9044e2b040eb894d1709034618a831319ce29ac68f834f01a2107c2aa4341862a27940ba8f992a350cfe0068313062a06f4309861703861eec3e4871f0aaa10841a789cf15764654a8d822684eb00340dd88770a66052437981bd03860cfc13a872114d232d44a58abd0c323d6c33e82272eb6099213ac00d037606f40a486f3067e0c3c0ff81c30f761f243e382652a36089c16682751baa1c9213ac00d0bca14cc0a486f30386092c108879b008e260c1dc827501fe14a411985a70e9e29c4591433f802e00340e1861506820cfc9208ae68727585c07f438d86120f2c3ae4367802e108434580d521510c8620f821714ed0ae600b87ff2c05072615c8bfd05422ffc1118bab03920c8401b8c068643003400b876f180a2bc444d8aa31a6635e4add8e81064221dc17c873717f200063238001168d0c8600b876f11362a846868aa9198246cc5518a07061e0c54006801717821dbc602889b1546285c0018bd515e22aa46608aa11a1a2d746998dd117f209941608321232a39d469b8be70f76100c07393c68643005c578867d2eb62f9c7858951098d0b0600b8a1716ba34cc74095bb0006281435b8f9323f21cdc5b68a4f126613a497a41c997560b040e442f9802e108469b818713710ae601b82b885d3058c7cc80e685bf182c01542b990ba597413282c105420abc15c876f2aa10b660e8894d27a10b0606195ad1306243c6ba8eb285734ffc00b85e511362a8c5548aa11ad635dc6998cc11a1a371474095510de656ec8d98b2308fa24b40f5896f14f603fa157c00d04b9076e496951b061225bc3dd8f990fe25cec0ed89d4855b25bc103973a854309943c085e50e0e201c02389830ab614e42258f330a4d0a665f48b81178508de1dc8237052d0a1633985790819095e32281c0840710ac101419d925a201c38387810bca3cdc12b8285060201a436e81e923ca1b1c0ce428b925a0c241d98207076d090e8b186dc846f1e044968309048e111c1d9896f040e1d64bbd4017801a005a112c7090ddd082e401801303c6135a103c1e30906136a101c80309b103264af88150192085c1a540638e02198c2bb806283932e4c1d18baa835322e480192b51fd20c5c235828a833f1a5c33a81690025065e2fd81c8832b21fc1998539192104f61e582ac824b2f2c5da8c2d061e3ef2090c121256902e61d98146816b17ac7cd400d95be0032024ca81088e4f249dc8e0e801b02e40068049009a24349628cc71dfe1f5c38080b516825d3440f82af032d03960a98660812f08d4101405d9fea3cec5034049801a11a4006804d009204940de85eb026a089c12580b900ae07fc037830f006e039451e81f9024e05242af8097044a1bcc4c9899508aa101453089cb13da0d2476c83db1606033c82b84eb13660172098c217082a4ab2092c00d0172015c02688dd0092049401b8a3d012e11f481b81310c862f5c606820b235a303a098c22317fe30048d68bd4824b039400640bf91221b2cba18c6d273902e605f800c80fb59ec116807d0171041619183ad10ad037e285855512660bc420381a90cf102fe486935c816b1f5c4698cc7033e1c043d987b1055e333c03440a9805200940138b1715c1012e1f08af4801b0124006804b044e14cc0de80b5026a04f408287e90376157c188845b0d22052437987d1124207041708ac9024a04c2025c049288e012423e800d009602a40ca86430fd21f444908049017e2eb406180de817f003402580a9032a041409886910fd220a45518aa1155a35e44f58d0d129a15d40bc9415227624dc4da80bf2a4a116c0d341cf851213520d3c311080a446c70d4179aa322f745d982a711c604e61649614815302d43f4804917ce2eac0618bfd2b962ffc111876f11362a8c5508aad1af227ac686894d248e1a445ea845b0622101470d8fcd213e51bc8e680a8816b1f4449080b481530f6c1a48215015219640bc893c820f142c2aa893902961a0c5bf912880ff190c605876f1819012e0068921009614cc16b87d100fe02d646980b50c7d01fe0ff87e903760c3c03787d1009206f41138921026a04f40a486f3248e157c3488405026217ac4ca88791d4e01fc6a385ab13da2b2468f823704fe0f6c0928ed902a2041c82b8cf11301049645b86b711d6) (ReplayFast.packedGroup 6 0xcd45ef802d007643441e58086866b005c13f829f918619f40e9427f8f061eec403932e8317003402a803b186e09fc5fa800d002e1e0c60986b70c8e2e8411b804707862f3c0c590490a3e03d430d806884ff00ec0068c372a363834006824f83a630da0c6c295042e160c9b990f9018e4a6c393418b8f024642079c18703120d3a02ac00d002e1cf401d860517722b845d88bbb01e62e940c687bd0bc2316c33e8aa3154234cc68688c5031617ec02a84a508c2374ca9988e30d661c1c3f886730cea067c2b8857902c605ac04a8c9900d1015600b818b0bc21ef462d8aa31a6623145508d0d2512320c5548e3f13d635dc3b980548317005c2f087bd18b62a8c69988c503122a846869289155238fc3b9968b0d0a093c40a818b0aea0d02127c0170bc21a1462d8aa11a1a4a246418aa91c7e2a8c50287bd0ee60a8c14f8e37107621cc43a86f5238e0d044988a0912be26b42b1934d06de0dcc46f8fd2831b00ec5da818d175a5354101c5e50bf61e0c02383c30ab6147ca86418d801a2ed40798bbb177200ec101824f04fe0cd45648ac71b9a34cc8178ba70f0617949fd83330e0e201c3348bad0be21adc3238b8b008e260c28d855b0a52193c28f864101e2037403480f503190cd62218bba84ff2ec4079820319fe1e0c5dd803b0f761c4c4038bad164a191c9748b8b09364834023851b002617949fd869a849f2eec44d8aa11a1a110a101c12929e5074e91986d312dd07262ee81e90405062e00b889b1542320c6868aa31aee205459589ab062e11ac95a919b028b2a1c11d4055802e06243de80ef10ea1bdc8e38341130e26d44f88a0b0d1a015413e842308d6093c7f440f3801a005c5dd8bb1177200ec30280f30f7a178462d8aa31aee34cc4628403031205140c5827f2a65062e006801717721ef44628773001a2ee43de8ae101de1bc42234145801a005c5508d0d155238fc5518d330ee62b845dc8aff0d0a2e9c0168ba92b82506c2ba8815068103ceae58bb481df062439195bf0546254a046c301002500ee006803b039204d40dd81f9011a0a0c09380ef001a005c0e181bd009a1a0409a81490de61ef44618abb194a357c19d82e081df07e40068017038606f4026868102921bcc3de81bb07ae230c2858abb157a2b046528a711c7e357c10a876501de3c8411382cd0f22472418a927f09d60dac0e98145031503be0068017038607fc1878344811b023407781c9007607ec0dd40ef817201ba046c00d002e072409a81c3007607e43de81bd03760234026868111862aec76989cf01de337c11383b702da063c0ff81c1255e1c5438240ef801a005c0e481c3026a06ec01d81f90f7a06f4046804d0d02230c55d838d156a27bc55e8e3f1cba273c7698ca50bd61cf41258ecb067e26ac66f87071032089c166969d03fe0de418791a301aa033c1a2823b16321bd477a92290e6e24e422e8989238902360068017007607240fc80f30a6606f40dd813503860cd456383771576273c07782cd0382023438243b78d0217ac06991bd0e3a1862077c017026a07e419a8ac706ee2aec4e789d9049607042f486cf017207fc18791c71b86265449b871501dd0dde00680170386092c3aa85fd29c60ddc113855f005a07040ff8f0d0d9e370c49b4335801a005c0e1824b1a6635e400187551d0217f48cc855f044e1cdc01681c103fe17a41878a0716321c549ee40f3801a07242998135038600ec0fc87bd037a06ec12580f313fe2a2c5638335044e0b342fe8a771576085410b8ca51da60cfc1d0c01728360e4c1a0433f92ca0cfc34580d506ce186418a850b12690cfe74f833e8727005ca9f433f902a17342868392866b003400b80f3158e2a2c4ec81c90a6604d40e1803b03f21ef40de81bb04960cfc55d8ca51da60e3419a81ff061e471c6e18367068220542e686890a1a17bc1c9c0cf0c310cd600681c9026a06ec0de803b03f2070c3de802d066a031c069816d03d637b219fc00d002e14cc0e187bd04961d5499e833f06ee07fc18791c71b860d021c6c41f042e454a1bbc0171d02466440a4341802e24dc2458d7b221d0cfe006801703861ef4a7188c50abe100c13f40f3801a005c0e48533026a070c01d81f90f7a06f40dd8d33000617f446188c5267a157c113867d080609fc13281eb07960ddc76382fd2dee2a3c07994e0867b005c2f5805c8393003400b803b03922eac5fe8c0518024f7c3de8be7067a088c1f2804d04a62f541889271157602d44ca433d83922ff401d8c0103ae003400b8c0517564f7c5f38c5b1546000c1298bd48393072442e42a18df608e20e4c03b03925974157801721b24f7c23e427f9a2e180454782910bee55a20e4c85d0392246c13f80a500dd09fe01d81c901ce013434085e121b501de00b807724b610920e4c00d0076072479f425d802e27ca0e4c1d7039221720ebc391028e01ba0e4c00d0c86597401d825d04ca436c3de877318b6178455186810c2635dc00185f90e421e241e58bd704221bc4b50814707a20fb418185ce8253016c1c6812880b70ecc02d40e7801a514a02dc3bb088d00ee0068017007601bc0e481350542052437981bd0376070c12585e500b60cf411382cd073e05b43cd8199008e260c17080ff0a66156c4f68abb0b4e3ea429b85c1096e3a048ca8f5b1bea0aac34487bb0286))) (q (q (ReplayFast.packedGroup 6 0x4a9c1dc85b482bf223c3c48161092613420aac07318b62a8c5508c83007e015c006801710321c1c447804d0f125a742688c13179e114c2f8830f06d101ce0068073007e223c026803b02aa1dac0af87071032130c0b084d10ec25d0c04481bf0a723d542bd8ab082bf00dc01f4155802e015c026889b154634cc6bc8003006e2f7c66f881917e210646398c0f245a1eec2f8920d140e5d0c18793d680e7003401f8037186d00fe00680170e7a015401f8073187e30ac9ef87730f7a178462d8bf715462aa45508d771a66000c71f8c83219623145f2842102aa161c2c595bf221e2104394887505920b1401682f317a226fc1b78b7913ea06cc23b4155802e003461f8c5b1546000c5f28d3321962a846418aa91c7e2c443b993df17ee1ef439e802d17a205161878145085a20ea0a2c8af150a3e444ac8f6b100901ce0398155007e20a402a803b034e05143b5807b17b6000c0af8ac7040501ee006803b032e1c1c30485fb004604e48b781612c4a24a446b862715620af414482b7057601ec2bb8c9282bf00fc4148145034e2bf403980550e7a000c93889ff154612ec55d815f031e273c5f6812d095d080e00b86090bf61eec41588e3027252d402494fa828b005c0d38afd0076055430480730bf600fc02a860511362a8c5548aa11a66000c71f8d0d1906432c5ed802301ca1eec73a8c73118a2fb4210802d16f62f1c945915f028a21020d3c00d002e05543838073007e20a402a803b0c0a4f7c3b987bd0bc2316c5518aa9154235dc6998e3f1a1a320c91f90cb118a03bc210879716f615f42c5910f10821ca43f887fb0ff20bb40d78211156226fc2bc857712462c640d190090142004caad82eb2a66120424e41458ff61fe40d791c71cdd03360068c1280e7005c006803b02aa182401f8c2918b62a846418d0d154627ac6bc8d77105211442fd80550e7a304c36780cd17ea506c7858079135e26ec0d3802300e603945e78d4d0f76051478941a7801a005c5fa8be32966069a066c00d0076065c38387890c1217ec2238087294652e4229802306660334ab881612c4a235a0e9c0170f861a1473a4155807e01540aa80bd03a6005c8f98bed15fa00fc41480550e7a302c35b8203043a063c5e392611702118456789cf129a1aaa101c0170d6e2a8c5508d331a1a3e4c86588c50d9e122426441d380aa00fc0aa80bd0f12021c44540bd8ee602f20aac00d007e30a462d8aa11a1a1c1c0aa8c13001a48748fc87f12d3a35320aac00d0f12021c25a40bd802e226c5518d3321963e4c5548e3f1aee5a2c9ef87bd0bc248c434288af102a27145148045221e1d5c420403f807e074c05e4139804603961f697d6817b003401d80bd0c1203945f88b05186e17ec02a873d181e04e401180731796189c063802a8273003400b8c3717be0cbc00182c31d2e35844ff8f0b027205520e9c0e5017a074c101824e836b343400b84611ba6238c6b081b50c6e250a101c03b0bf6182401188110f06080c2f282370cce004c12282ff289e37ccae5821304ee150c9ea424f807654cc3c182030bca572c62682370d6619bc33396cd00261eec92242378c1217ec37395a50ce9074e05e803b001a080c25a412d88c21aaa072c0bd01ca04b461240e5817a039402a4117802e11ac95a8d61150e2bba072c017001a04b45828117007618242fd8605181e057c5518aa11a66000c6868c831d022f7c01680e51796393c462830f2336402420187970afa074c3b58087173a32cc22986c50e0e03348b781952ae21fba0e9c017001a34cc7408b0500062f7c0728e4f118a1e5c2be84031aee1cf407782a70de2033422996250fde1b1454783fd056245bc0b5818b8af21ee20afc89b043a1dac043412d807618240e94117801a00ec304824e81cb1eec066c0cd241a45bc337819e817b015405e8c2b01ca003461491f317da309460585f10d6e045c44d84bb001a30946148afd0e7a1dd453c823713462f1c945846114fe5b341528b6a822f005c5508d0d2b964982072c0bd184a302c0949646817b02f401fc03f187102f609680e51136062c02a80bd002e2fc420c8c0f21a217c435b818f2aae2f2cb6687131b1502f600b812d01ca226c3b5818b00aa00ec2f2811727f60a7c6398ab5158234344a685752b96201c14c87d51f324dcc05e80170e7a057c57982c9054d057e383873d08a6313423181951f4a057c0aa8f2301e25954bb285a7051e3414009429f802e062c02a80e511361dac0968117083200ec9fd86050f761f243e3871b2b96201c55b82ed05322ad44fe89cb1f2612cc2c68347069e229418a8123212d0a6600b873d1a1a320c2ba829923f20a9c22f8bc285330034383873d08a631342308463032a0254961815507f61ec42d38d270af504b6072818b11361dac096821d010f00ec1e5810b1e92011c0438ee3021a16ec009412d84fe04b455a8d0d125a0c244b7951b03a61fc4408924d1ea6078c761412d802e0a7a072c18b00aa2a8c5508d6b00060cd40728b0517be2fc458d84532aae3c641dc90d081cb000c5028d791a6600ecae580e5004a2bb42828ae481cb005c3c18e811f2634342f293fb01ca31cc08b40e58e7a1f1cae588af11fa2a144c580e50d6e0a62072c01711c20b545a4812d15125dfc40085f1014216c40724335831601545518d330006) (ReplayFast.packedGroup 6 0x5c0008c0b017a30ac01f803b013e28dc56384bb0bca260c02380ff0a5202242e385c107621adc2f892610c82175407a861a813f00340008c0b017a2fb46148c2b105200fc6118bb1007634cc001829d1eb62f6c33e87bb013e226c3b584bb0bca260c02380ff0daa14dc2e0849b0f6203be06e8e0e813f005c699829d1eb6163c5508aad1a1a25349008f0b282a24dc4918a1f132e1f2c028809f0c8e0762068cb3902464f3205ec03b0143546c7068202812f24b410e404f861e1bcc45288af148e26ec10a80968023188c314867d018e0b62007c63d1df5000600b803f00761814000804d00ae00443b780a101a2226c5518d771a6637140278f93017a3a045f8800f18e626bc3e388a502ba303a027c03f0002015c00880a101a2005c006876f11362a8c6bb8d7917ea30dc2d68dc5155a25345548cc11c7e1bcc0268c130be246b45038a1717c60c341878bcf1122123c076974303263d74b4d838f2e06068c297804f036503b6247889128ca41a2068c001007e015c008876f22460344000891b014200ec01f805700221dbc02686051aee371405280ed0be202f460740ed802e04943de8ee081a30004050803f00ae00440068057123603b461b804d2e560342076c00d061e02945e740d1802e1bcc63240a1806e0002008c00d002e013446e8c31160200dc0938c2d11364f7c3de85e103a62a8c5548aa117de1a1c6998e3f1906246c74080a5028a2f22000c00d007e00ec302801101a2049c984889b154635dc6e280a1017a30e4041800123b102f600b86f311362a8c6998e811aee1ef42f08ee11abe2314adf821503120a343cb400181421814093889b15462a846e88d0d1552330405e85fb0c12000206bc3332d21000600b800d024e226c55180032d7235dc6e284e11af234cc718800108423e2c69b8f7f2cf203cc3dd821121a20cc40f583272b2615e4386844f0b11000600b889b154656ec3798d331d022a846e88d0d155233046bc825d0e6e22940008a0725ea14b416540bd802e003409386f3236635dc6e281a72c71028600b800d0c0a049c44d8aa31aee371400196b91a663a045508d0d155238fc6168c3327be1ef42f091d9118a062405e895301de2dec2be86f1221e21043f881af156226fc2bc85771632200c7d280a0817b30b405e8c3281a3005c008803f0076181406880d70ede1bcc44d8aa31aee34cc6bc8dc5042603b45dd8bf7000631cc14e8be50f8e19f40d585fb05d2254c01186751f165cec3338bd10402004a0d5c0170ede226c5518d3318e61f1c3798d7704263e4c00788a5135e30540aec0170ede226c5548cc115461bcc2f88a17140e0c3c165852d1df60b4c11c40ed802e1dbc44d8aa11a1a2a8c41480ed0bf618240418ba900062f4c01182e90cea010c35986670af2239400983330f09020e00b876f11362a846868aa919820ae455195bb0de635dc6998213155a25340ae81ab08ca4a646f8808282bb005c3b786f323660ae412e8079083a2714b088d3681db005c3b7889b154234345548cc10de646cc15c8aa32b7635dc69982131ba205545d481a717d1035e0688011007e00ec5d98c3301ae27fc551889b0ed603b430485e517de12e407f866703ee1b9c8c581d1279903b601f80d1002230cc06b8aa311361dac563803b0bca30cc60684b90d6e011c07f84910b763ea4353917681af005c01f8bb317de2c0401d86051a66000c7408f5b232a2f743dd87c70cfa035c2fd895300460ba40768175030e5cec33a878700d200ac333888322c65e245e440d7807e2ecc5f78b01105200ec3028c0d002e34cc7408f5b0f8e3e4c47e897b1316003c54288a5102a35e420c922d0006281435b85f1140e0c54165815d0e360d3c32380d682bb005c44d8eb515425dfc68681530992158433040d182ba034460a415d82ba1dbc0ed8010843b51244ee85e3051e49cc6d94213802e1f2446282a30e45081600b876f11362a846868aa919822a8c10284132fd5081600b8d332bfe1dbc37991b32b762db44ab920483b7076c44d4185925a0612068c64701a22e8a0c2c8db0f5e49ca0aec03f01a212e2008c00d002e00fc61886f30ede30fc5dc8b0d0076226c5548aa11982343415c91b302ba2fd40088c3729ce34446c98eb5036e11841024011801a2fd43b7889b154635e46bb8bb9161a20a40088c13002e1bcc3b7889b154234345548cc123660ae478581b280230034379876f161a0c4c10a8011098a0d1c6738725030a0f7a0d9c0170ede226c5508c831552330455186f308823bec263830f16ae281a0aec00d002e30c43b786f311362a846868c3f1552330415c8aa3161a304c0d98c3729ce2a5c6888eb5036e05720d9c00d18621dbc44d8aa11a1a06cc304820392de533cb9d41b3801a304c6c6921c811b24b4b9d886110c6177404641a7802e1bcc2f88a07062a0b020aac01711362a8468685bd0e6e1074bf540a9925a17ec304802300be48cc33386d9002501ce00b85f10be617d4304893500be256c697403f80e600fc447803b0e0e2064054889b0ed612ec0ab876102c2011c29c869a8153003461480571546000c0af8bda80e7005c01f8057009a01cc3b98c5b154635dc6998d79015205549ef87bd03a6000c8658f93118a100c62d8aa119062aa471f877311ba1cf466f8bd3034e05145df41a7848e)) (q (ReplayFast.packedGroup 6 0x2b044a68abd1c7e0e8419089b505921c1c2af807b038219f430493731e721adc2f885cb05121fc4835407b800200ec0e181bb044e07e409a87bd06420b3453b82150bfa2ad46868ac1129a2af471f83a1136a0b242af81c106562aec4e7824b031e05b49c5895f03ea1adc3c4807a8593121c22d827d27490a2e027800103860b341138533037604d4125803b105204a42af828b059207fc3c182d38496070c01580c71a3208cc383880719f619a443e93448593572c145c001009e089c29981bb026a070c12581490de6070414581ff05ae0c3c1358b1b0be6397453895e116950a2e0008533009e092c0e181350376089c1668829025207040a486f30abe00ec0c286b70be20a2c15dc55f0a66070c33e93730bda0d543ea828915762ad43f887fd0ffe1ed41628d0d13de157418a83b705190a2e00081c10076092c0e181350376089c16688290252157c0c286b706560524379828b02ca07d617596cd1576114c65284e725361c820b2c5e5030a0cac3dd81f50112123468284e70c5a145428f857b237603c40b2976483eb1e6c2f287bb2e76126c432830503e90a2e0e4803a81df1c3407741c98bca1e6c02380ff0b763ea48bb41858bf6182401182e90d321aba094c3110006116c4ff8ac706fe2bcc1518b6b07262dcc16482171ef9022e00081c30376000c4ec9093025205b2039c08b10162772027c001038214cc0dd803b009e0a0c03981850171067681982d2830b070c09a81f90f7a0c8438384e1094a092c01681ff061e00343428687102a26ac0bd8ac91596329472e8e3f05e505ee90e82bb0915045e6868dd109d2423a05cc7070bf61824011869922de004c40196cb097d01ce00081c3026a06ec299804f03f21ef427082830abe0c44a718003157627645638ca521ca02e419f8116809f00040e0804f033a1adc03981758abe201c49683090f065fe443481c91f3101ce0dd81c300e20a2c0ff404f925a00040e081bb026a070c01d81490de625dc039855f01521adc2f8804f0d0a05142e58abb0afe507a027c001038200ec09a81bb125a05244bb80730abe02a40e1832104960614184951b02da3e640ba81e90856013c26e83b303fd01ce0e186f304960c44001840f24e229bc5638a771576578410a80730589013e39b817b061e1bcc2b0804f13b229bc2ac456185860b4c15e89e11982156656391c3096a248a2abc1b1053d0bce4e0836f10763dd4179436f8ff6122ca60847306dd02e605c81fe897f0a3c25f85792f45017600189d901261d0c95a4017802e01720bcc01702f1041e00b81068a23005c2884555802e1e920bdc01702f5154e00b8dc2868b005c1a2454b802e167a271c01709c5151600b86e28a87005c34e453f802e1de229ac0170f5514c600b87ac8a4f005c2a2400d801a154a290c0170e91056e006815a833300340cc44fd802e3e4a25bc017096d13ee00b85c487ef00341fb44f9801a5ae2099c00d02650fce00683f289d7003431944e9802e1b3a273c00d25a51396006962486fb005c1be44db802e31da1e4c00d0791136600b97be89af005c73a41af802e06ba26ac01709cd133600b8d10898b005c8cd44c3802e402225ac017236512c600b8ee0894f0034a73449d802e3e2a248c0171b49122600b8f0a890f005ca0d4167801a059a241c00d1a991206006977288d3005c7fa445f801a3d2a228c01715c50d560068354889f005c548444d802e34da225c00d22e111260068e30888b005c78a4443801a5b1a220c00d2de510f600694de886f005c8cc4435801a5c0a219c017215110b600688e6884700346934417802e557a20ac00d2cf1101e006930887cb00341f24405802e2a221fec0171bf10f8e00b87ec85c3005c17043e1802e59ba1efc01724c10f7600b929887b7005c3aa43d7801a322a141c00d05050f4600b8eb4878f0034a5c43c3802e41721dec00d29650eee00b92e4876f005c5274377802e25121b4c01707ad0d3e00b89e68683005c8e4433f802e471a19ac01721950cce00b91ae865f005c7654327802e3a02186c01722510bae00b8c7285b3005c87842d5802e3582169c01713210b1600b89948587005c43c42c1802e264a15ec017140d0aee00b8f0c8573005c76642b7802e374a158c00d16190a9e00b88e08547005c4714261801a098214fc0170cb50a6600b8660851b005c4724277801a2f3a0e1c00d0385093e0068bf4848f00345dc4239801a2e8211bc00d180908760068c368403003461841f7801a30fa0edc01707c506ce00b83da8357003422441a7801a11320c4c00d0fdd05760068c28828b005c4614125802e231206bc0171191027e0068be280d71f2472c4001801a005c01f800115fa30a45d88c23013e30940938c5f15462aa45568d331af233044a690cb00d601340e98f93114a205406b8bed23e631cc4178c0b0be24d0c16591af0247140c1a340d780d63c840358001123600ec6b384ba80d7003400b800118522ec401f8c23013e309462f8aa300062f6c69990cb154234346bc812715fa00ec3028c2b2992238435980d717da01aca0d8f5b0cfa1f0c0aa85fb0762254c0cf86750af203cc0b582110e1e13ea06bc017001a308c6128c2b299230a462f8aa11a1a23843598d1108a62a8c0018bdb181659d405ec5fb0c120ec40cf85790ae20a3c06b409f806e) (q (ReplayFast.packedGroup 6 0x2b1caf08b5d039224c450781cb001208541a689d1196a1c8c8508724839718242fd8c2d098e14a452f86990b5e01a20e4c6c108de0dfa0d2c05b000205fc39a90da82ff1f84a5f4129915e22944d3812882f3224473541298436311449c40f9846a3d5c1b980f916ed047e40a89590aaa20fa068c201012f133410e405f8d9a55f202dc05b00de572c01b805b00de0e4402f81bb012e05b41cf822702fe017c04b803b0376016c0b6839f0142089a02fc09700be53ca04bc05b00de034402d806f007603fc3cd85bb0d4e072202fc05b0746030c08f8b9b1746016c061806f072205fc02d83a30186047c5ca892d00de00ec5cc86f30ede025c09486b30d6e182402f4097874608e41c8892d0612081c1fb852708f21eecb9d809682532b1c6c682a6823f24b4184805b00de3acc46d81eb290e177453d86ef249a5122074c23f1f7d016e01b805a80f734cc8eb808a80b7072c1d480e902f2072c08f805b038606ec11381bd03820b5c775405b81d205e40e5807b023e039c132873d00b61c44046868108fa128c321846107922eb415c80c7034a011c2b9408d816a2eac5fc8be715e22f04046830f0d6e346453f8461139e0adc0fe8fef205103a60e5826501d204a402d4103820613b449840e982f2072c08f8265023203a462683a904ea070c0dd8227037a3bac0e0427581ce4ba413a86b70d7a1aec23e84a315ea2f5c5d68bf907e62c6c04980cf1cba250a13ac4a304ea190c5eb8071175909d65d5807117a9093637f8d8f0a820ee47848f1884070ef40f1d1f90199022e0458baa8397016c0f2807a82f3572c03d40e980b603a403d413ba58648742e98bd680f7047c02d813b038606ec299807b044e0b3438087cf03821adc2f8900d037a1a04bc78eb10fe22ad43d889ef0aba0a7a0b2d7af054d04ee03d811f00b64034b2f900d288e4034157900d2aa6403423e900d016a04ec7588abb04ca190c72e80d115ea19545e1413ba01a02d4578826b17820994068c78d0bca03fc4c1804707721724bd596d500d2079c2a8408d97ce2bc45c08bc080f7016c03d82030d52016a03dc07b011a022402d900d037a070432280ff02d901ee02d813b00f6016c80680e680f7059403d811f2a6603445d4845b00b617943c6900d17561a048eb953915821fc44a687cf23fa12aa068c16500f602340d1811f00062b1ca99805b10524034068817903961adc84f847c82f3000c56389ff02f22fba0e5c003158e0c4490f913b1226290c325868123ae10cc55d8abf004a093203dc05b00f604ee806944680f704ec03d965e8277023402d8165201a0abc207831103c624b42f294cf0dda19f413286b3039610cc03880c709460ed409d416580f654d2046c1650abe016c0dd81490a661e3480681bd011a05d20b2c05b201a039c02d900d2cbe016c806944700b640343c685e504060592126c003158e487c126893081a3046432480d0849b28944bf840f062242e432590e7096e1bec29a416580b60594a9a847d13fe116c57987cf2e7647f2101c78d0119034600189ff06222f9c5788b9308b603420fac7990c0106962f288110eee1bfc6c78983008e14ec2ad8013048a143c17f873106b104a649684c124e6236a08fc11f00b604a402d818d83ca0992094c7770bca1f3c1f68ab70a1e0c1400986dd0cde52b2074c7770f461f3c56e80e8823f016c08f807b0251061603080130cde0784086835082531f3c2a4826501ff179407f406380c61b7208fc07b075201ec09481bb029206f42af811f02e905fe496878f0612081c04641758386000c56389ff081e0c44125822706ce2ccc22d8e97072612b416a87ff1c8d05960019534825301ec02d85e50f1a047c09480e781ce08da094d65f2a66016ca9a800313fe2b1c132847d08b6427c74b84ab0d661fc417683d32765047e02d892d0f1a17943e7808d0d62078c33783070dba1baa054d27300d20a04280408d8f9e0232053c2df04d5022e11b800317a901ee806805a80bb19dc33d806880b700dc02d4049861e1ef4a7180030f52024c038846b1576276456382cf0ff24f84849853e805b00b41d984470bfe01242af8dfb03821bc4304831108a62c9202dc05d1052013c3b580010a6606ec09a81c3049600ec02d8227059a04a42af807b11261c1c4038cfb0cd209340d2407b8496070c09a8533044e20a4094855f05a607fa02dc00102ea000402d81ff0116070202ec0010292013c29981bb026a070c125807b03fe0c3c02e822705ae34645b587430e360a8c51682ea80bb00040e181bb0a66013c0a4807b03fe01742af830f007604d4379951b0f76070c05482030cfa148203dc03b0002013c09a876b0a6606ec03d855f014e070c1668227037614cc03d855f02921bcc414824b030a07042f886b7057607240b6816505d65b3455d8ab51582118c2328ca5139e37341978d0d129a16f40c6938b137e25445c2811f0c81029e195892d2a360c241d9847904ea24a421e407b8bca20a40e1824b0006103c5638129044e24b44b7951b07661fc415382a30d66114c27b86e4809f000429981bb026a070c0278227059a0a2c0fc82830f7a17f41908abb157a2ad45608ca5139e397471f8d0d129a0e8403d81ff05ae0de405393cd02fe173203dc03b000204d40dd822703860b340fc87bd14ee08542fe8ab51a1a) (ReplayFast.packedGroup 6 0x1c04f8027009607dc02fcf210011012e003809f004e016c10e82010ad201bc1e384cc804f001c06683cb03d600ec000806f004e246c70993f9060603ba013c20102ba1bcc123831100b6087425381f7002e152c7e6863514de2a5a00bc15d040218c43178a971cb60a9a004c3cb0fc2056a003c01700de009c0038f211865001e013801700de0a2c013801700de2ecc1d18b9b0722002401d8c230f7a001c02f8479181a07ac7a480471bda042c0ef81cb1a6604942018a8f278e05bc06e40078012009c61187bd002e2ecc1d18b9b00b6049c0378c0d03d612945ee84430622000ca718a8b158e2aec55a84e921ca072465289cf13d2248c03c8931126e3d246f689bf144e26ec50c80f5018e0d3410b8215035e210441d804500a60f0c82b85cd015e561400388df022d009e025817100b6101c00b802700dd012e004801700de0e8c02580751e4230542f88077036e30aa03bc7710de61ef42988abb024a0ce41a1819c80eb005c0378075004f15a4013407580121dc400b83a3009601d427087f300de11e402d803b2a9610b457e921d0d6e17c45648ac7159637346998e3f1e92011c19a84fd01ea1904294852f14be109493982ed23d101d600b83a300de01d403b8f21036d01de004801700de01d4025805b00ee17c47908be5021e30ac37987bd0582164203bc4490e72246c0f5808480eb012c00b800900de01d408f8ac72cea01da03ac8dd00de0d9402d80748097005c1d1804d0096028c5d18021009a028c00b806f00960e8c5d1839100be00ea054c6090bf6069434c92db125202a2051c01700de012c1d1800907221384051811308f2190c12985fb0c12094470193c7151e05aa089c0210e71028e01d8b9900bf17ec30481eb034a0bec96d892900bd012e0268017074600243b8806f06ca012c5f2810f1622000c5378c150c86301c14c8ecf0de61ef49388abb157a32941628da91abe18c42f985f5042a0f346ca404b809a005c004877100de0d9402d87f300ea028c08986c10d7e18d40948a6f158e1d443a58f5305a2012a094c06f023f15a41fb41138fe60a9c32182bb158d028e03780778ad21ce203ac7f30ee2372c224800314de2b1c153921f039213a431a87510e96012e0fe8db4802f016c00b817107ce226c5508d0d02260b240008021004f1f84132401785720b241ea80010e220024252877118be2a8c5548aa11a6635e45028cc119060cd402581d309fa01dc0a680250e6e229408f8a1d04ce17c49a182cb002e01d40028025114a0b2c47e897b115e269c40a89f707aa1c44252821b0c8604a41a582530146009c39a8b8c85331cd45d1426798be2a8c69983350ee2074c27e8d79004a12941ea80771542320c5548cc1182a2f0c1878f5708d2099cb4d81a3114a24e418788fd12f622bc4d3881513ee25f410d80f91b624f7485c80278e16451423b4025804a009c6d88ae4823f012c16484a500120f5403b87f104ce317c5518d3309fa1dc40e98335102a002462f8aa30592047c0004267982a246c23f8ca715a9053625283d500ee3c841338c1480eb17c403a86b9029a158c14c426798be2a8c69984fd066a1dc40e980011e422c4445288150be22aa46608d790e22047c9a182cb002e001409481b78ad22e8a08fc7f116ee1c0435c84fb0fc2094a03bcc5f154634cc27e877103a60cd45508d0d155238fc3f984cd2cea5a2c15381b715ea20544fb8937251201da025c04d00120004164804b017b305439d95968097317c5518d33066a2a846868aa91c7e35e43b884a50fe61334025830f04ce127467c811f0f8610dc26b8b7b1071012e5508d0d0fe60a9c5518d3307aa129405e825300960b7c32182d2817b2a8468687f3054e1acc22980bc81f30c3c40a877101f204a2140c4cd0ee21fcc1e88c5f154634cc19a8aa11a1a2aa471f8d79086e0f6c179830f19f20a02179cae505a60b7e19a843707b62052169c1b713ee2954269847485930004004805b05922b840b883e717662eec5d3889b2086133457f8aa315420f442378d331a1a2eb435f8a0d0e762eaa164c00100120ae462f8aa300062f5c32182bb8fc2022a15cc001181a190c3f08bfe851715a425c40778ee21fcc26683d10d7a01dc23a42818ee21fcc944811e84eb1f847f141a580461a6400940efae8653fa010c3cb03d61d143ed914b0dba10ac17e4009834a01bc790805b034a01bc5da83a3173a15a401d8c0f021607ac6f681df1e92011c6168c250de622645828c39001217c40778ca308f2072c15e833b0041072e2f886b701ea28dc5638641080a14a4a708a5f02de55f2010c03b0c0a35dcadd8e1709be0084ac940ef8be21adc37983111fca2c9416287fd12b62aec93884fd00d5002602d8c39176a06941d18b9d03d601bc2b4803b181e37b4063810b03be011c44c83970722002423c80ef0d663d54939931d00bd03be0d2806f08f2016c5da83a3173a15a401d8c0f0c122a042fd81df185a30943798899039603bc5648ac714e209d2077c6090bf61014153869901de1fc4b64801284eb016c60786f3057a18c434c8d97030a004c3f896cb227d072e01d86090bf63d2407a804703d601bc43b81cb146e1904294869914be16bc02f41cb867600ec30485fb1aee44cc392400980b630e46168c250de600ec3028bb509f21104188800314de))))) (q (q (q (ReplayFast.packedGroup 6 0x273c538934305960b8437d8b428043121c7e284e9126d0026054800780b60014043801500021c4400381f7177630cc61c8b1117ee2f443b8938f08320c3c5518aa9155a113478382f91a6633044a6833505d61f0c05188a51eae46da003c005010e0054003800900c6029c0108be70c8601d2010c0a700c6021c00280150012001c000871100422c045ff8bc923160c3c5c0802b0c92273c72e80cf025a38840da89fc8043106400280150fe61dc49c78a65099a00841e8844d15462aa423084630d121a2c6998d7919822b94452896705d626943a582a521f101d6002801500b62fbc5df902717ce1dc404980750501029e0318087000a0054004800700b630b45828bf11802029c5e540218832001400a8771271e2994266844d15462aa45508aad08c234cc6608d0d129a2b9401087c305d5021e0438c33288e00141f5805b18722c445fb8bbb03ee10643b8844d271e2ab44a68aa31a660cd417587c301462a846418aa9198235e460a80af05f23a64079831505de0f62057c00517ee2eec02d8c39271e2aa4660877107d62c440fb8419089a2ab44a68aa31a660cd417587c301464d0c6bc8001114a0b2c2958347018e084426a40a3a2fa20bc0c18814810f018c0738063000a0404031836500b601dc043889b2e5e0fa2043c0a300ee554c5518d33066a2ab44a68aa11a1a2aa46608d791ad61dc40578419053a0bac2c6858f00420ddc0438b22815f001423e40a380b6001457083e717662ea45da8bab11362994266846315462aa45508d331982343421b8377163e229425a844f135a0a82043c4b50a0643e2031c05b00921f84203402188320e4c24387f30ee20082024c005005b030c3f08000804305544a982f910ea0c4c1c784b51b690036002805b0772380c03880e3047e088406083851b4600cc43e826f0256189a004c00500b6120c0684007800a016c5d98cff099a2ed2002c00500de00240038df70019001e004800500de13fc003803b0a660024002806f005a06ea004c00500de3c8400480af04c9002600480050ad201ba004c007000a01bc02d8f21050500160028cdf001100362428f608013001c002800d1e4200840de8007000a0704322800902d900863f0800c8037070c0dd855f221642aa008c9b307850036003814900b600ec09a812700b6001c0fc8005037600342af8f2103fe1bcc02681c10be20c3c0e187bd05b2141c23f891b15aa21f443f8011058a2aec1dd81250cfa100cb8c862a802321f445e8403002100360e187bd0de60134188840f038217c416282d905862aec2838d1f01ae1b6c1a4400580b6001c29981f90376092c0e180210e7a003438886ff003601241ea81c10d6e021c0de80a303fe0c3c002836700c5028e003853300b6070c0fc86b707aa1bfc252836511260cac23c80dd0fe21fec3fc843f09f62b1c8fc8b6f03464922043c00d03ca0082038c0f125c5018e34085eb0e7a059415387c30f8a2b2456388af11fa0b1450284fb13160c3414f916f09de068c3b686fc800b0c3c1b386810bd61fe43fd87f109f62764563833f091601e44c382df15762ad416289ef061a0a7c0a984ef000a1bf2024c01b001a008400385330376070c2af8003158e070435b921d00e21fc444b81fe8037003401080490172028c939801b0a92039440180630d89006e05192730fb6452c36e81e902c6068417e801a8093001c0e0800d00421cf402d853303f206ec0e1855f0622000c4ec8ac7039243942748079122626bc4c584ff03fe01c47f48121035218ec16289ec801b02c4003824b0386016c0fc804f007614cc01081bb005a07fc09a876b010e05b4024855f061e1ef438381c1001a03f42f886870d0a02dc90e8ac9139e39741628e8916f2032438b40b78d6e17c4383830f0e7a092c0e187f10ff61fe44188195016e2b2472e8dcd058a0cbc8e186f5020502de35b87bd051a05ec22988151e460c9c20f821704f60aa456040b1800e092c0e1805b03f2013c01d8533004206ec01681ff026a1dac043816d009202e42af402180b6001c29981f90376092c0e1828302921fcc05781bd038217a4077855f004259d435b8681158e05941aa8a050e021eec3e187c508420a7c06e87370aba07fc50e9547061e169c23485628147189438087d90ae215242c44021800e06ec02d81f90a6602bc0de80ef0abe0a0c01080a30dba02c4939806903d2058c0d0801bac4e489400d80b72b1a0692058c7d9016103be0e081490496070c1888003081e2b1c0e490e509d2283455d89cf05c20d2437c86fb019e0daa06ec1c30d0214cc1538355158e100c50293c702860c32057c0070153016c3f0828281471f6c214403f8622103c2194007807e075c003407780b6436a01fc077007d02163238b9c807f001c0c6803e80ef001c09e803e80eb1a042f5889b2d162a8c5508a2f1a6634346418e8705be154c261893680bf07c411d404bad16074c1ba40178c8e08e2003c007048e005c11c83a300021f8411c8649046d009e32380cc802f005c02f8017004e016c003821d04021dc425381f7019a012c03783d10d6e0082025c569002f001c02d821d0076091c00080cd004e01bc79084a703ee005c0ae83cb04021dc4158810b009629bc56384350c6a0a9a025c6f300de00ec3028d77057a0cec39187bf0152385c29686a0804f) (ReplayFast.packedGroup 6 0x34cc6bc829d05d60cd43e1882b00421a040464021804a128c2308505140618544a94015809201dc00a800d08320014061889b089a2a8c5508aad0d0e34cc6bc8d0d129a0cd42c68393003f121c025401b80920014003805b026d005600a80050186226c5518d33001a106422682eb0f7619f4000800703ea04e200ac0050186226c55180032a4a022a008c12f0ace59ca006c005009211f2004c1e5000f016c0028007009a05c40048015001a070c1258227059a07e40a481ff061e004401d81bd0e223ac434084b706ce2aec55e8ac1082e124437c86fb1cba38fc4a680cf01a614d449989351336268400d87410a9e2de46c08e2280371bec10d9329251e1fd422e4011801a001c02681c3000a089c0b8805b001207e40a481ff061e07042f880110fc204d2008c6f3008a17f2006c021055e00840168005001200540008711000e05c4026805b049e2fbc5f88aed177e1dc462f830f03a62a8c17c8a2f1a660cd44528a0f001a2f9c225833d019e1442006c00702e20014127805b17e2002400a8bef18be2a8c69983351542320c5548cc11af21dc45df830f05f2013423481d315da000438880f90e6a2e42004c00702e2013402d8005003e070c11381f9029207042f8800907220e7c0b680110abe0c44029800d026a1dac0239699014a095400d86cb0dae3a4200dd69b112255ec48380130b32026a006c00702e2007c0048391000a089c1cf816d0022157c18881c10292016c0fc81c3059a013400681bd096e3ac434086f90df62aec55a8ac1139e27a44f78467003600fc0a88e350c6e0c3201fc1c3000a089c02d81f900062a2c94786fb0df2092c499854f20961cdc3e1879107fa17441b5401b86221fdc3fa8075209a0daa008c891091e0cac076838903260434b4d400d803e001c0b88005044e00241cf816d009a07042f8814900b607e40e1855f0622014c39a81348013001c00f81c100b600144488009024e00440de800d0abe123c195864508be03140b6969b077204340f08f6c8023016c00487e1024d002600f81c1000e2244004803b037a19140b6800d0abe123c19580c52d3604341dc8388801b001c026801f03861a040e0817100b600141138eb115761914560894d156a27a46e685f1029207e4166824b06ca0c4401f846706c612dc06786f90df614d44a8893516fe25f48464009800e013400f81c10be2052402d81f9038600141668227049622440b8800d091e0cac00481350de61ef42fe83e309622aec4ec8a6f01da0b148a9838d03260c543f883d8801b001c026801f038217c40a4805b03f2070c00282cd044e092c0b8855f0622000c4ff8a3714de0d8c006816d01ee1a7c0088abb139e0b141a486fb0a6a25445bf920e8023007c0e0814900b607e40e18005059a089c125800702e2013419a82eb053a13f43e180a3102a1cdc9a18937126614bc37d874a801b007c0e18005044e016c0fc8149000e01340e085f10abe05c41888053026a1c04166800313fe0d8c54581ab0496018c55d8ab5139e0b144f48cef0df21bec2338075251e004400d87db22964dcc0f38a4900e205cc0e2800c80231a1434387370296004203ac1c30fea2ddc1b589b502a2415c93a4063803e070c002822700b607e40a48007009a07042f881710622014c09a800314de27fc166824b066a0bac14e84fd0f86028c33e8737268601c44d981ef02960f0c4f689cf058a140c67740538de6573c022c2c11569007e01082af0042007c016d55300b6001c026817121b6237481b8419000a030c3b8938f03a611345518aa9155a1a043438d331af233044a68bf915e20cd417588a501464d0c1658123057900860038005005a05c200fc005000e05c4061800100b6093c5f78bf118be2a8c0018bd308fa00261958005091e22440268b3102f203c47148a8f129e207c21181910af6007a003c05b000a001c0e1824b0376089c16681f9029214cc14187f3001200540ff82d7061e09ac0158d1901260a8c47b8b6b0c1e08cc2af8ce10cfa08440de816d0c3e01c2004c0070a66016c0fc81490fe60a0c0028227037601141c8839f02da00240e080530ed6011cbd5825500422ad46868e970546157c229832b08be05040f38069045609e401996c48043070c0028227037a0b34bc7805b03f206ec125812505be1eec0108701158e000c2af8549030a0b7404a4053800e070400481bd008a14cc02d81f902921fcc002822700c62af455a8e3f1a1a121c7e282a309d212a4491823121d220fa022c0070a66016c0fc81490fe6070c2708283000a0b3411381bb049600240de81750abe0cac0e080750ed6021c55d8abd156a2b044e78e3f1a1a25342438fc5054613a401084531246117c4cb8a27008a15f4029864502da076402383b90966050417681e72d7609e2022c045014e1f14178883c814f268c40a8b0301aa5c9a043c0070a6605240dd8005037a05d42af805b03f21fcc0e18227059a5e3c141824b024a0cd421b82df0f7620dc41a80210a921c04aa38acd159e15744a68af3163e14bc35f85b680eb001c0e0853300b607e40a487f30386001416682270376092c0318abb156a273c5388d0d2686121c7e284e912620b2c17083490df6033c49c4063800e070c00282270292016c0fc853314ca07043f984e1059a06ec1258377086e0b7c45280211592)) (q (ReplayFast.packedGroup 6 0x404438081090a2e0ca4a3c88872c3a1802018c001000a0eac39d803108761944596845925625d2c30080398af213c2018c001000a00ac6378625002f1c0400b85710062452caa340318112199c72582aa80570004015802d82120992015d00d000900965728aff1795005e0338701229615c49b2400f80020efc116835f01d6452c1ca4007800a2f5c003889b2b222f5c5ee8aa11a1a1cecb3a900d17bd001e0008bdd0ee21cbc5ef4005800a001c100809f03ee057412783bd0ede133444d821d1542343484f8e9704061acc3f882af000217ec30483b10af215c4a4786270faa39dc80e8080800f001c60a9597000e000460a864708da2e8a003c001000e302c32184bb08da2ff2004c4cd11363aa45518aad001e34cc4a68edb041a163c5c1400780660014379876f11362a8c5548aa1155a35dc6998cc11a1a25346e2821316ba12d40039535040a00240e4825d0076003c5f34007800200143b7889b154234343798aa9198212d45ae8aa31aee34cc1098dc5155a253400382050bf600240e4825d0826113433e8ca9035a003e22d83dc80132fa4205845b07261022003c001000a1dbc44d8aa11a1a1bcc5548cc116ba2a8c6bb8d3304263714add8bd717a612240aa825d0bf61074226867d195251c2002c0050402027c0fb815d019a1bcc3b7800704ee0c5c44d8aa3154254f415e4007800a0abc000800502ba08043b780cd03ee226c5508d0d000e48742dc84a6800f000400280cd0bf618246548016800b00040028c0b0c8e04245cc4005800600240038c33162230545f28bd10de61dbc18b889b0c862a8c5508c071aee34cc4f582bd1906084c2f385f50be217cc0078235168e24e44d089b72656339c6af87bb0f8e30e40028737080617b40be83c2800f00ac016800700561dbc44d8aa31aee37141028024800f00ac016802b00121bcc3b7889b15462aa45508d771a6627ac6608d0d1b8a084c25a8025004207245b68413007617b40038bc0805700040188c0d0c8e00aa018c00100721dbc44d8aa31aee371410284f900622f5a01cc0010bf618240048159167a0052010c021178500562c280008013005460595b1000200545ed8039001216e4093400998562bf4004889a8073000400a85fb0c1232a425d4015802a00ce606960d000211b425c4015802a3054acb8001002a1dbc44d8aa31aee34cc0198c390f7a357c03681248067000460a8039109500563b7889b154635dc6e2803309c2005486d8001040a0eac4968e4504b2089201dc68b082617b200ac0010ede226c5518d771b8a0814add8aa11a1a005427085fb0c1232a401d90d1000217ec30486990756006ca2583010ae2004c33783b08077114ca43828d0d661a5a019c4f917ae56440008031807251c2010c46b062e34346418021168900b60008bff0c9200ae0848b9a8043131416a8020804b00045ea864902122e3a010c33f12d9006e0008e45125a0eac10387bb2e76219a00ac76f11362a8c6bb86f31a66084c55084d7024a4e5420987970a161cdc306854480230004114821f26e6127a006c5e10f7a19f40704009955a25345508d0d154634cc57f80090816352476d845b095612b43438685041a20541a74009800200241028bed0b723092004c00117de16e4616400782fa3c5a002c001077e0fc4002887f22f21d7c2b89510800b00041df83f10612221c59e8329101a15e4a88827080070cdc000c05b000a001c00081bb03f6000400485330006057c003400380221c44000800d03fe001c0048533009a001411381bb03861cf42af800308aa276400a81bd0d0242ac88087472451005600381e50023000400380090a6600440af855e802300040e1800d03fe001411381bb00b607e409a85fd1576273c95787bd061e0024299804d2372004438a85210cae0b12008c001001214cc02681c300b607e409a87bd000a089c00681ff237205440dd85fd1576273c560894d00620a6c1668363156a27a4233845502623974652830f0682001c39e85cd133226ac0ec94c102360db2006c001000e002422b85328013004400480110e2200040e088dd00b607e400282270376092c0e180070e7a07fc16b802b1636273c72e86ab162627fc4fe8d331a1a0bac14e833509d2121c0064009800e1bfc000877d1b1e1fc400a855f049a00241324015800a000411381bb0386000c75d40118002070446e805b03f2001411381bb0496070c003873d026a013c2fe876b15762ad44e78d0d091213a42438931135a00442af801503fe346402f92ae802b0014000822700b607e40dd81c3026a17f455a8d0d0382237413080070e7a063c131801508a60b9c24691f90cce17640f64015800e17fc02d8005031e224c01d84e706f60fec200916309d600cc0488e0f0c5a5be41394011800a0004113805b03f206ec0e181350bfa2b044a687bd11ba013c22d8025260500363e1818706e90006003805b000a0004037818f011d00060008057000e0e1c02a4001800201240734001800a030c000800700920054006876b288e3afc268400d801a012420c800501860004003889b154634cc17587bb00360134447807b103231e49068010803700540249446802b012400d800d000a030c03b8015004227fc56384a308c23d4c012c83115e5008600a804900ee006c00680050186000438880070e7a) (q (ReplayFast.packedGroup 6 0x343404593ee803b000472781250cfa100c00a9665003a11c2045c005004200e46f1805708d60e7401682db00b1008601f80210059015e02b8004805b00b402dc093000100b6000802d001a0014084808a807335b4000402d800200b401c800d0076059c02d864907c9016e000800506460e441ae8fa30ebe019c3c54059800201640cb805b0705024e3ca87010e59022e20a839d02cd0036002800d0126026202ac0012c923e6402a400d8126022c0028391014a378c04f800104fe0034a8d896f0806449c2d187f11022049405186c8814b000449683090f063acc41691270bc63e042cd8811039a5512051ca2d0275027e13b839d0471024eae5808b800a022c04980998132001404dc4a3073611f204cc00108da032a049c00101160014049824f074a15bc11c40938126099404bc56f0001024e0008323011600145558c71011e024c3b7809597320e945f640938002001404583231556023c0008005072231c41ae8323155612ec043808d00221e6c2f2878b0cfa0d6c1eb8305080609c4432953b04661fc47454091879e2fda047cb9b074a2fba046c00106ba021c2c2878b002208fc1828270811700ec050826480f72e6c1ce8bc880df16e40004057971e0e745de40078bb6202c432400580ae001c002806f055d015e00380050116001c02b821d03ee057462d8aa11a1a023403d83c703c502360038057043a057462d8aa1190634340fb809f011a09dc5a28fe90c6e0332046c007000a01d4157408b83ca039a02fc05f0289021e95e8000810b125c0004063ab9e2ff2025c001075a0d74a4e40459a1648fa010c00100b2224c19188590a3a1d7c40d80670ad61ed48c08293222a0122003c001000a001c25e8352800f0084026806300ae001c0228065154634cc05d83e10d02112c24c8bc117aa2c546004045804201bc002400780060004002805700c6008440c804d04be082444d8aa31a66049420193e5008a001ca9a404580020c8c40c8707111e0f046a58c55022214ec124402180c6015c025806515462a846998d0d07c20114025805700ca0084025805700c60214032c89b21b6126462d885c8043015c97087bb009601ec0318261000a2a8c5508d33190602ec1f0867d00ca00843ad406580021e243838047078a060409f87b303c245ba025c001009611b4031807b189a015c1ab8aa11a1a320c0bb82c70eb6191c57a806480970004002819700f6015c031846d06ae2a8c5508d331a1a320c1f0875b0cfa11143f8878900960052042caa31a6611f476d953480f701c40024077a1a21ef425d40758bf60772038c001075a051a037c0010f12223c38388191922055c29c8d0680db1e740004063800200b4000806300b20012031c03b00c60992032caff28e5018e00080050f12018c442887f06524af43c585390cd62c840088439060654aa031c0010f120efc383875f1f4624a4351851f0bbe2d8c00885a50482232c0ab40219a1a00840e4808509d228347a2405b8bf61c1c033867b038d015e000805b00ae3e64b24826480bf112c34094ec80ab00042f28781078a011c4c193f30a3614e402a80db1b59016e02b800504ca00043c085e5156e0c1492283c5008e4fcc149904e80af013c002405590224704009404f800217943c093fb0652201c025801501024dcc9919389156d012e0008707065209040ab821f10fa24a41078287291d01162258681180e2f54bac8bf8801b00044b786d32bed0016002800d004f009c11c400d800a0abc004c46d000100160068265000212f40068009000a0134093804511362a8c69983e10d02112c5ea8bfd2b9e3002022c00d007f099401dc10900010036000800d0a4600ec624862d16d2175a01dc001278a4dca006c0090076049c44d8aa31a660f8433e801503de001402686870d0a35dc01f90d1008a012c0068c232b9e2fba006c89b154635dc3238269001a302a025cb912b9e2e62024c001075a0cb2022c003024e2f745ed86f31abe084c2a6403f99d2000201dc00515aa00ae000887f12521d7a00bcd510001002601b8004800f135c76d844a800b001c002820103ee0ef40158096800b00040038005001200ac00b8c3316222f945fb8c390ee22c547548bd10d02301c04c8850802f00040028017097a09d200bc0010056002400380050e2200ec01f845b099a2c1400b8f71097a52fa01fcae917be1dc426681d314ca118c0aa403b97a62bb45f88aff18bd002600280bd0002001401d80090fc228047f14009800200ac003803b189a04cc0028711099a2f7c58280091ee20fa4500963a8077001401d8c0d0e76583201dc02b000e00143888701007e012444d8aa3154234cc68680bb008a549400b803a809300043b584ce807700ec5f88be9099a10dc86684e912ad0116833959a807f1cec002402b800a00966dc8000802f116c0044007800e08040fb80170056129c10e877107a21adc0664007800a001c0079446800f000400280070056005c01f80251136042425c8f7104c9009655080251a1a11ac172403f802e00ac0038005007200fc44d828b0ee2436a01fc0bb15fe436a01cc00107560c8c7d18c6f0063000429280670fb2175c3c5401780560014018862500ca005a018c001000a1cec1df822d224e00c43289265292a563c9108039065100c6002803102b21cec0008069045e) (ReplayFast.packedGroup 6 0x434200dc00321a2000c00280e900720e4400d8063019500e601c800311362a8c5508d771a1a371400d803300f60104428807f8106011203dc00501d2022c031d37301190106001806280370014184811f021e04a4020801b02b1019635e8473051900e63dd8003000a00b46168c252c5200e40488b0501062fc201cc5fb015e02940478103025204dc33d81330f4e49740cf85191e2100b600780048007000c03d82ae80070014057802d01361dac059807f029a01ec04d8003007600e424c80990d02019469a814481671bfc07a409b80760014057814d00fe01ec04d864317ce2f04a338aa31a66049420180b302562ff2059c0030076053403d809b0c862f9c03f8bc10736135c34383f5028e074ca338aa31a66049420d88a5135a269439b80b528ce2a8c699812508362a846418aa91c7e35dc1cd8a9b0666468c58c934d1bb5026e03f814d000600ec5f48bc317f20e6c34084d680f700140578110808b302c35b83de806b223c05787071032126c8444003808a00b401d8039000a02bc03e812100fe000c3b58099008e01940698aa3154218046998d0d006a051433e809b0ee63b3c1ef86b3050900d605787bb01ca04e40b490790485000e03f802d000a02bc03e8121009a02cc04d807b27fe190c016873d0076302c5f48af517860e6c230946709ae0f745518aa11ad61a246bb8d331a1a320c22881252b820a8c4d58003114a00d41b7407b813602cc03f802d000a02bc03e8121008a013401d8be715e22fe45fe8c07178201ec1cd946709ae2a8c5508d771a6634346418a87024a570415184890f2e122c2c589a3016e1ca201ac50b006902ce0168005015e01f40908045007233dc0a5809b8072011486d407f805a01f401d829680c302bc03f848f11220e2407c969b1c52064cac98061016606440b7402d82aa053401d8005015e044402b802d02b6050404d84d682b7015c0ad402d800a02bc016848f112203b407c969b032500b602b802c82b70134016c005015e044401c802c82ab00e402b8126829b015c01c8005015e044467b814702971ef442e41478072436a00fc575003d050601c812700761a04342868708962bc46008bc117fa165c1118bff07362a8c5548aa11c6e35dc6998e3f1982320c109927f102a03f422e8a86827f01f409040e58f760392082c0af0bf6221a01cc0370071000608280008007000c3b4413d85ee000209dc361000104de1f88000826711c4000413186ba0002096c5c3000102ae055800080830104000412bae2a0002059c0b3000104a612d800082473144000412190ae000208fc88d0001046e6a08000822f36f400041138a120002088caab0001043e3328000821b5e54000410b9ae20002040c0810001036e06d800082130ca400041038ebe0002080d339000103f6001854c81f35b7400040f78a8e000207ad6d1000103ce185800081df514400040ebac920002074d5eb0001039eb00800081c7536c00040e1a8c6000206ed46b0001035e525800081ab4e7400040d3a7e60002068d3af0001033e9368000819b49bc00040c99f460002062cb3d0001030e7a68000818339f400040bf9a4a000205ec0eb000102ee1918000816f000c10c40b180060e9a057c325000102a62178000814f10c400040a5884e0002051c22f0001027e1168000812b087c000408f877e0002045c3ad000101fe1d7800080fb0f14000407b99d62f9a02bc4bd000100e600084bd0071011600086090bf632a201cc001000a0c945558039288e0004002832515561e6c2f280470ab6260c2798df500021e6c1e280472db2592403485e50ab616844c184f300aa15bc0028325155600ec04d847d16a2128c36a889b0dce11844328aad03a20bb485e400f80020c94af582e9001e1b743008043034a15c444440398002015400283251556008603f8020801f0004174800e8053000410f8330801f0a44b13870f24da1f4c1f7400d808a2c12002c001000a0e44006800f0072032c1918891005208b4b3d916b07ae066c0d382b501d201f46dd4029807209940008003000a2264007803901960e441ae860500ae022c04a800d11220134289808f065a021ca39807721a21bcc2c280110f1619f4a35829507c20da40408abb157a2ad401484df194a36a44f7807b074a2e542f883bb09b20c7c62984e280f700e40078063a1a62e4202bc039001e001412783a5047100e600084bd000a003c01c8009013500e6000832315560abc000800d0332144c09383231556003c026847d21b654d401c8abb194a29c4ab2800106462aac007800d0a26554c0cc90db000a0e443de86f31abe276c10885070002011c12a80bf06462aac448957b0026176417a85290a6e1d3c11985950716581201cd59900c500865ff876f17f9003e01d8265001e003466f8021000a022c093803900f6027c02b8a5928ea1bcc9f780030f7a00340268005073a0c5c5ca85f1058206741dd8ab50cfa1a1c34290cd002a07bc2a6408b806e0032010cf21001b000400280210116032c78d80050042022c065800d00e202460488481074a059a045c009000a0084045809a81330e6425787732db5022e010800d031e000425e808b14420002049c81b0aee2a7a045c00d005b112432183e4804300fc0008005004200e404f800d14b200b42df94750f7a378c1c8801d156a)))) (q (q (ReplayFast.packedGroup 6 0x27c0798795002e015c1c881231f5e1eec0b685070a2e006402691f10d02051455d8ed31cba1864063811d01ae33f42af401980360014001800b0e0200440de80130042089c0a4853305ae1fccb5993030d02157c02081592f4500463f0800b800e003400180050036004c0ff8149026a0a0c09387bd0de6013400881bd0d020d141b4814506360c64285850d15762af455a800b14e238fc6d489ef144649fc1b58563000a1a042f585570cbd00460038003004e052409a86f3024e0a0c010801101e2025430f823300321fc440f874d2ce629bc69980248033001c078887d110201347d2849b0926139400c810c8023002405780870f16004414480a9027658841ff83f92e865694b3988ef21bd009e0038003000a006c0068283009a04d43de8127002607fc01082270292157c1b895cf081611548dc805315762af455a83e3194a29c471f89e919ce49fc0d981f31281004e0338012804b000c00d8005026a1ef40928145080619f454780148027004c1328007000a000c00d82831122004c024816d009a07042f8808b029204d437987bd017600841138131010e00543c580110cfa038c07380dd028a0eec201855f01022aec55e8ac1063e0c741f181b909be29c471f927f06d5004e00380050006006c0068283009a07042f880250116052409a86f30f7a049c05d83650042089c08c80610222011c2af805f037a0954205802700a62af455a8ac100260f8c285850d063e0c7471f89ef0a8a25342d3810713c6014405880de804b224424a80d48043008401d8ad500560992010c0070006016c141401b800e000c0fc40078036099402a80068037013c003400f80060b5c2fd8533001e05ac018400f800a17ec20180cf2d9a1acc01e840c800f00dc0128005001a000c00d8227005204d40e08533001e1adc0de86810292179401083d50de61e6c003978f243a0594201841b083a2b2456387bb0f8e23f41708a05248a262c1868143015a03040a981a304ca025c250400780521fc41328003038214cc00786b70f36006c1138021015e01f404b80ff1306011c07581ff05ae0224b0b84f31f323d4415b8a35000e036c56781d105da03844a68d5a8053000c00780210036052400181350006070405782270a6603a4088937302da00cc90e8ac91cba005401480950c3e07fc06582d7046600ba019c005007e57043f887fd0ffe00e401981448073001400686870d0a00cc40a8038807f000c0e086b7156a343420280148073000c002816d03821adc49b84c908ca075407d8acd2d9a25c420181432c4e0052019c7bb09360052007c00f0041009e0028c671db500860108265000600140068021037a14cc00d82270abe116c2058149026a1bcc0e085e9012e0dc41be82e305c22ad436086bf13da2b2476d83770366111403582cf126d008600280030036089c2af8533004e07042f886b725de0b8c33e8020804f17ec3048015018a0564010c08b0119006e0138003003602840de892d029214cc047830903821adc15680030bd604d43798d8d0a85006e01f806f02b218242fd80c500290036001824a800b070c001c01b000600840af800480070084001818d000609940108033001a01c4001803901060d5c5508d0d21a21dcc0224039800a02bc010801f01e200cc0388003008602e40cb835702d6020455197651a6637f40a2867d050900ce01c804f004100c6057958d0182358c33a4021806200cc00680210006554c3b8817e806700940104031806200860198021001900ce0068127006e020c0068127000a02bc074803302b22cc49b985e5002a1c3c14880ab2d06033c0538c9d0a3e202c29e8380808b01146154033801a01ec093400d80720034018c005015e01cc09680bd0062042c8a5806901460a24019826d057d01ce06780a70061019e3808112808302bc30080ef052208f402080c3019e5a0a020c7010fb20fba01ac0cf015e00d201ec67b0ada19ca01ac0c107f2058cade403380ce028c066402d8e0e00b4057803d027a0694b3086dd0126200a013c92d005a02940478032801b003400dc003004d00360018265000a003400d8073111e01340578707006a206484484e51f4a04342498018807b029430082912c4e2a3c3388d2d1005007e38380af012a09049d1400d807201d4002801b00e6000c01e806300ee0d5c0658aa31542135c6bb8d331a1a1a1c006812521a2010420d801f10a101de04581311a2d00f6039803c80eb17ec00d8075000a02bc38380030c12008c0d2916f022a0a3c055818b010213d2021c707020a17ec03a80af0f76039409e920d02d2010c33d8677019e073c0344043833e010c6b18571020101ce0018265009e006a01ec00300ed006e00d803980060992019c0bf0612082c0f48f9900e500b623d828f022d006e01680830036000c0028037006612ec0018357154635dc0658d3300721bcc25c4039809a135c34386850e46084c07e81ef01e200e2019c0af011600a4025848f112203b43868389032600f4b4d402d800600b40b38647089100b6041801b000620a4016804100f6032ca0e84d715462a8434286871aee34cc68680331b8a049403f841b185630545e888a50de617c44d28a9b0579020e0028063815e023c0648011021d00e626b889b0cfa2a8c04e86228037000c00d882900ed006e001801b006e) (ReplayFast.packedGroup 4 0xc00281c10d6e004c0ff801f00220054031867d2616089a009c00b000a000c00880d100ee114c007c1bd128e0702006c003003600340028007026a14cc008855f002606f42f58681267a2aec55a8d0d13d2003c0ff837108d6132c2a985d3168a136403282d5091614fc4da8f1703b6104413e40138006157c00381350a66004400781ff06e211ac00b8013044d005e002801b001a4c0c8dc92f1029e054430e84da8027000c003853303820014047801123f22b1c699801c801f01c40054007800a002c0018533002201c40e0801305ae001c00f8601001e06f400c96b30cfa0a14337864522de005c0b640198016000c00880710a66004c16b8007003e003c3f88265002f002c0018071003e180411381ff0f1214cc023807d002e2ad468682b70d660a1431286dd006a0acc83c940c802f0014005807d008e007c30087890022051433e8023034a0584b658245259d003e0058197010205ac00780f700b9001e00d80050006002c0038013044e01c40e081ff0f1204d400887070abe0dc4ae7840b26062aec55a87f11cba27a462e81b302da09ec023807d01d61ee40c58c9d0f66034c2b880db02360622009c00b005a002c01d805904c9004600d80050016000c3dd87bd010a04d2005c0050006002c3808011037a004c0ff8021044e)) (q (ReplayFast.packedGroup 3 0x7fc447878902c21d8c0e080890466005c11384d11c4e3bd40df816d07221b42003c01b000a000c005813500021c1c02581ff19be0024113816d2b9e2aec72e8e27038100060058007000202bc09f818c80030014001800b000e000403682d70a660044006800f00160794003400d8016000c002801b000e01b4113855f081600041b882d703fe1df429980110e0e049498191b925e22aec55a87f10ff61fe40d88e5d1a1a27a448980790366262c4d7827b0352062c08480d8800f00140018533000e004400a81bd267a2ad4686800d002607fc00b82271aa6070200bc0030076095c0b64015800614cc003800d0016) (q (ReplayFast.packedGroup 1 0x223c40c80030efa18849f48157025e057c2cc4003801600040af80050006000402680110abe001c0de8681028a2aec72e800b0006000440c87072d3a) (ReplayFast.packedGroup 0 0xb0002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467552 : (runProg 6 (evenMask 217) (s2467552,get4 s2467552 0) p2467552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h44 h58 h59 h64 h84 h100 h107 h112 h117 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467552 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2829 u53 53),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3616,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1480 u125 125),Z4119,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 Z308 71),(R u121 Z2942 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3820,Z1032,Z1032⟩,Z1565,Z2335⟩,⟨⟨Z490,(R Z3259 u125 125),Z490,Z490⟩,⟨Z1198,Z3927,Z1198,Z1198⟩,(R u65 Z1684 65),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u6 Z647 6),Z3427,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1367,Z4010,Z1367,Z1367⟩,(R u6 Z1914 6),(R u100 Z2679 100)⟩⟩,⟨⟨⟨Z35,(R u117 Z2847 117),Z35,Z35⟩,⟨(R u84 Z875 84),Z3665,(R u84 Z875 84),(R u84 Z875 84)⟩,⟨Z1500,Z4139,Z1500,Z1500⟩,Z2161⟩,⟨⟨Z368,Z3087,Z368,Z368⟩,⟨(R u6 Z1073 6),Z3858,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1585,Z2365⟩,⟨⟨(R u44 Z537 44),(R u112 Z3304 112),(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1237,Z3948,Z1237,Z1237⟩,(R u100 Z1731 100),(R Z2562 u58 58)⟩,⟨⟨Z682,Z3488,Z682,Z682⟩,⟨Z1388,Z4030,Z1388,Z1388⟩,(R u70 Z1950 70),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2885 u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z928 84),Z3727,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1523,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z411 65),Z3168,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,Z3879,Z1110,Z1110⟩,Z1622,Z2401⟩,⟨⟨(R Z579 u108 108),Z3327,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1277,Z3968,Z1277,Z1277⟩,(R u100 Z1828 100),Z2598⟩,⟨⟨(R u71 Z721 71),Z3546,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1413,Z4066,Z1413,Z1413⟩,(R u71 Z1997 71),Z2766⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2906,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z989 84),Z3775,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1541,Z2302⟩,⟨⟨Z454,(R (R Z3232 u59 59) u64 64),Z454,Z454⟩,⟨(R u71 Z1150 71),Z3907,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1644 1),(R u112 Z2477 112)⟩,⟨⟨Z613,Z3380,Z613,Z613⟩,⟨(R Z1320 u122 122),Z3988,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1863,Z2641⟩,⟨⟨(R u112 Z772 112),Z3579,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1453,Z4087,Z1453,Z1453⟩,(R u100 Z2049 100),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2834 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3627,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1484,(R Z4123 u107 107),Z1484,Z1484⟩,(R u44 Z2119 44)⟩,⟨⟨(R u71 Z312 71),(R u121 Z3026 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1039 117),Z3826,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1570,Z2346⟩,⟨⟨Z501,Z3291,Z501,Z501⟩,⟨(R u84 Z1207 84),Z3933,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1699,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z653 6),Z3445,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1371,Z4014,Z1371,Z1371⟩,(R u6 Z1921 6),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2859,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z882 84),Z3690,(R u84 Z882 84),(R u84 Z882 84)⟩,⟨Z1509,Z4151,Z1509,Z1509⟩,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨(R u1 Z377 1),(R (R Z3101 u108 108) u122 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1079,Z3862,Z1079,Z1079⟩,Z1592,(R u112 Z2369 112)⟩,⟨⟨Z554,Z3308,Z554,Z554⟩,⟨(R u121 Z1252 121),Z3952,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1746,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3498,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1400 u20 20),Z4050,(R Z1400 u20 20),(R Z1400 u20 20)⟩,(R u7 Z1965 7),(R u117 Z2738 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2889,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3737,Z935,Z935⟩,Z1529,(R u44 Z2239 44)⟩,⟨⟨Z424,(R Z3183 u58 58),Z424,Z424⟩,⟨(R u7 Z1120 7),Z3883,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1626,(R u112 Z2412 112)⟩,⟨⟨Z587,Z3335,Z587,Z587⟩,⟨(R Z1292 u58 58),Z3974,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u100 Z1835 100),Z2610⟩,⟨⟨(R u71 Z729 71),Z3559,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1417,Z4071,Z1417,Z1417⟩,(R u71 Z2003 71),Z2771⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2910,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z993 84),Z3782,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1546,Z2307⟩,⟨⟨Z463,(R (R Z3236 u59 59) u64 64),Z463,Z463⟩,⟨(R u71 Z1156 71),Z3911,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1653 1),(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z622,Z3386,Z622,Z622⟩,⟨Z1328,Z3994,Z1328,Z1328⟩,Z1880,Z2646⟩,⟨⟨(R u112 Z781 112),Z3589,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1457,(R Z4092 u107 107),Z1457,Z1457⟩,(R u57 Z2067 57),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2838,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3639,Z845,Z845⟩,⟨Z1490,(R Z4129 u107 107),Z1490,Z1490⟩,Z2126⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3038 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1048 117),Z3830,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1575,(R u112 Z2356 112)⟩,⟨⟨(R Z522 u107 107),Z3295,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1223 57),Z3937,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1716 u36 36),Z2541⟩,⟨⟨(R u70 Z667 70),Z3462,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z4019,Z1375,Z1375⟩,(R u70 Z1935 70),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3710,Z896,Z896⟩,⟨Z1513,Z4156,Z1513,Z1513⟩,(R u44 Z2172 44)⟩,⟨⟨Z391,(R u57 Z3106 57),Z391,Z391⟩,⟨(R u70 Z1093 70),Z3868,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1612 u64 64),Z2380⟩,⟨⟨Z564,Z3317,Z564,Z564⟩,⟨(R u121 Z1260 121),Z3958,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1768 u36 36),Z2586⟩,⟨⟨(R u7 Z701 7),Z3506,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1405,Z4056,Z1405,Z1405⟩,(R u7 Z1974 7),(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2896,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z950,Z3749,Z950,Z950⟩,Z1533,Z2277⟩,⟨⟨Z433,Z3200,Z433,Z433⟩,⟨(R u7 Z1127 7),Z3895,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1633,Z2424⟩,⟨⟨Z599,Z3351,Z599,Z599⟩,⟨Z1297,Z3978,Z1297,Z1297⟩,(R (R u100 Z1846 100) u108 108),(R Z2619 u59 59)⟩,⟨⟨Z739,Z3568,Z739,Z739⟩,⟨(R u84 Z1421 84),Z4076,(R u84 Z1421 84),(R u84 Z1421 84)⟩,Z2014,(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2925 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u84 Z999 84),Z3787,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1552,Z2320⟩,⟨⟨Z471,Z3245,Z471,Z471⟩,⟨Z1178,Z3917,Z1178,Z1178⟩,Z1661,Z2488⟩,⟨⟨(R Z631 u69 69),Z3403,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1345 u59 59),Z3998,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u117 Z1886 117),Z2652⟩,⟨⟨(R u1 Z795 1),Z3599,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1465,Z4098,Z1465,Z1465⟩,(R u57 Z2076 57),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u117 Z2843 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z866 u20 20),Z3645,(R Z866 u20 20),(R Z866 u20 20)⟩,⟨Z1494,Z4134,Z1494,Z1494⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u44 Z3072 44),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),Z3839,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1581,Z2360⟩,⟨⟨Z527,Z3299,Z527,Z527⟩,⟨(R u57 Z1231 57),Z3942,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1724,Z2551⟩,⟨⟨(R u70 Z674 70),Z3470,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1381,Z4025,Z1381,Z1381⟩,(R u70 Z1944 70),(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2880 u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z919 u20 20),Z3719,(R Z919 u20 20),(R Z919 u20 20)⟩,⟨Z1518,Z4164,Z1518,Z1518⟩,Z2181⟩,⟨⟨(R u65 Z403 65),(R u57 Z3118 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z3875,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1616,Z2395⟩,⟨⟨(R Z575 u108 108),Z3321,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1270,Z3962,Z1270,Z1270⟩,(R u100 Z1775 100),(R Z2592 u122 122)⟩,⟨⟨Z709,Z3522,Z709,Z709⟩,⟨(R u84 Z1409 84),Z4061,(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u71 Z1988 71),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2901,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z983 84),Z3756,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1537,Z2289⟩,⟨⟨Z448,(R (R Z3209 u122 122) u125 125),Z448,Z448⟩,⟨(R u71 Z1142 71),Z3900,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1637,(R u112 Z2470 112)⟩,⟨⟨Z607,Z3373,Z607,Z607⟩,⟨Z1312,Z3984,Z1312,Z1312⟩,(R (R u100 Z1850 100) u108 108),Z2632⟩,⟨⟨(R Z761 u48 48),Z3574,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1449,Z4081,Z1449,Z1449⟩,(R u112 (R u100 Z2042 100) 112),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u84 Z1003 84),Z3794,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1561,(R Z2327 u125 125)⟩,⟨⟨Z480,Z3255,Z480,Z480⟩,⟨(R u84 Z1190 84),Z3921,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R u65 Z1676 65),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z638 6),Z3415,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1353,Z4004,Z1353,Z1353⟩,(R u117 Z1895 117),Z2675⟩,⟨⟨(R u1 Z804 1),Z3610,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1476 u125 125),(R Z4113 u107 107),(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u57 Z2083 57),Z2814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2830 u53 53),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3619,Z814,Z814⟩,⟨Z1481,Z4120,Z1481,Z1481⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 Z309 71),(R u121 Z2943 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1034 117),Z3823,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1566,Z2336⟩,⟨⟨Z493,(R Z3260 u125 125),Z493,Z493⟩,⟨(R u84 Z1200 84),Z3928,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R u65 Z1685 65),(R u121 Z2522 121)⟩,⟨⟨(R u6 Z648 6),Z3437,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1368,Z4011,Z1368,Z1368⟩,(R u6 Z1915 6),(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2849,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3670,Z876,Z876⟩,⟨Z1502,Z4147,Z1502,Z1502⟩,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3096,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z3859,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1586,(R u112 Z2366 112)⟩,⟨⟨(R u44 Z540 44),Z3305,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1246 121),Z3949,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1733 100),(R Z2563 u58 58)⟩,⟨⟨Z686,Z3489,Z686,Z686⟩,⟨Z1391,Z4031,Z1391,Z1391⟩,(R u70 Z1951 70),(R u117 Z2732 117)⟩⟩,⟨⟨⟨Z141,Z2886,Z141,Z141⟩,⟨(R u84 Z929 84),Z3729,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1525,(R u44 Z2226 44)⟩,⟨⟨(R u65 Z412 65),(R (R Z3179 u58 58) u64 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1113 7),Z3880,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1623,(R Z2404 u48 48)⟩,⟨⟨Z580,Z3328,Z580,Z580⟩,⟨Z1280,Z3971,Z1280,Z1280⟩,(R u100 Z1829 100),Z2601⟩,⟨⟨(R u71 Z723 71),Z3547,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1414,(R Z4067 u107 107),Z1414,Z1414⟩,(R u71 Z1999 71),Z2767⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2907,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z990 84),Z3776,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1543,Z2303⟩,⟨⟨Z457,(R (R Z3233 u59 59) u64 64),Z457,Z457⟩,⟨(R u71 Z1152 71),Z3908,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1647 1),(R u112 Z2481 112)⟩,⟨⟨Z616,Z3382,Z616,Z616⟩,⟨(R Z1321 u122 122),Z3989,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R (R Z1875 u5 5) u53 53),Z2642⟩,⟨⟨(R u112 Z775 112),Z3581,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1454,Z4088,Z1454,Z1454⟩,(R u112 Z2051 112),Z2791⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u117 Z2835 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3629,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1485,(R Z4125 u107 107),Z1485,Z1485⟩,(R u44 Z2121 44)⟩,⟨⟨(R u71 Z313 71),(R u121 Z3027 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3827,Z1041,Z1041⟩,Z1571,Z2348⟩,⟨⟨Z503,Z3292,Z503,Z503⟩,⟨Z1213,Z3934,Z1213,Z1213⟩,Z1701,(R u121 Z2529 121)⟩,⟨⟨Z656,Z3446,Z656,Z656⟩,⟨Z1372,Z4016,Z1372,Z1372⟩,(R u6 Z1923 6),Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2860,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z884 84),Z3696,(R u84 Z884 84),(R u84 Z884 84)⟩,⟨Z1510,Z4152,Z1510,Z1510⟩,(R Z2168 u122 122)⟩,⟨⟨(R u1 Z379 1),(R (R Z3102 u108 108) u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3863,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1609 u64 64),(R u112 Z2371 112)⟩,⟨⟨Z555,(R u112 Z3309 112),Z555,Z555⟩,⟨(R u121 Z1255 121),Z3953,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1758,Z2570⟩,⟨⟨(R u7 Z695 7),Z3500,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1402,Z4052,Z1402,Z1402⟩,(R u7 Z1967 7),(R u117 Z2739 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2890,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3739,Z937,Z937⟩,Z1530,(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨⟨Z427,(R (R Z3184 u58 58) u64 64),Z427,Z427⟩,⟨(R u7 Z1122 7),Z3884,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1627,(R u112 Z2416 112)⟩,⟨⟨Z590,Z3337,Z590,Z590⟩,⟨(R Z1293 u58 58),Z3975,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u100 Z1837 100),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3563,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u84 Z1418 84),Z4073,(R u84 Z1418 84),(R u84 Z1418 84)⟩,(R u71 Z2004 71),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2911,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z994 84),Z3783,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1547,Z2311⟩,⟨⟨Z466,(R Z3237 u59 59),Z466,Z466⟩,⟨Z1158,Z3912,Z1158,Z1158⟩,(R u1 Z1655 1),(R u112 Z2485 112)⟩,⟨⟨Z625,Z3388,Z625,Z625⟩,⟨Z1339,(R Z3995 u107 107),Z1339,Z1339⟩,(R u117 Z1881 117),Z2647⟩,⟨⟨(R u112 Z784 112),Z3591,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1459,Z4093,Z1459,Z1459⟩,(R u57 Z2070 57),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z852,Z3641,Z852,Z852⟩,⟨Z1491,(R Z4130 u107 107),Z1491,Z1491⟩,(R u44 Z2128 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3040 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3833,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1576,(R u112 Z2357 112)⟩,⟨⟨(R Z524 u107 107),(R u112 Z3296 112),(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1225 57),Z3938,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1720 100),Z2542⟩,⟨⟨(R u70 Z668 70),Z3465,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1376,Z4021,Z1376,Z1376⟩,(R u70 Z1938 70),(R u84 Z2688 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2869,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3713,Z898,Z898⟩,⟨Z1514,Z4157,Z1514,Z1514⟩,(R u44 Z2174 44)⟩,⟨⟨(R u65 Z396 65),(R u57 Z3111 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3872,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1613 u64 64),Z2382⟩,⟨⟨Z565,Z3318,Z565,Z565⟩,⟨(R u121 Z1261 121),(R Z3959 u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1769 u36 36),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3517,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u84 Z1406 84),Z4057,(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R u7 Z1976 7),(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2897,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z978 84),Z3750,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1534,Z2278⟩,⟨⟨Z437,(R (R Z3205 u122 122) u125 125),Z437,Z437⟩,⟨(R u7 Z1129 7),Z3896,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1634,(R Z2434 u107 107)⟩,⟨⟨(R Z601 u5 5),Z3352,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1301,Z3979,Z1301,Z1301⟩,(R (R u100 Z1847 100) u108 108),(R Z2620 u59 59)⟩,⟨⟨Z742,Z3569,Z742,Z742⟩,⟨Z1424,Z4077,Z1424,Z1424⟩,(R (R Z2033 u36 36) u48 48),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2926 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z1000 84),Z3789,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1553,(R Z2323 u125 125)⟩,⟨⟨Z472,Z3246,Z472,Z472⟩,⟨(R Z1184 u20 20),Z3918,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R u65 Z1670 65),(R u57 Z2490 57)⟩,⟨⟨(R Z632 u69 69),Z3408,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1346 u59 59),Z4001,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1889,Z2658⟩,⟨⟨(R u1 Z798 1),Z3602,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1466,Z4099,Z1466,Z1466⟩,(R u57 Z2078 57),Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u117 Z2844 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z868 u20 20),Z3651,(R Z868 u20 20),(R Z868 u20 20)⟩,⟨Z1496,Z4136,Z1496,Z1496⟩,Z2148⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z3840,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1582,Z2361⟩,⟨⟨Z528,(R u112 Z3300 112),Z528,Z528⟩,⟨(R u57 Z1232 57),Z3943,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1725,Z2554⟩,⟨⟨(R u70 Z676 70),Z3471,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1382,Z4026,Z1382,Z1382⟩,(R u70 Z1946 70),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2881 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z921 u20 20),Z3721,(R Z921 u20 20),(R Z921 u20 20)⟩,⟨Z1519,Z4165,Z1519,Z1519⟩,Z2183⟩,⟨⟨(R u65 Z405 65),(R u57 Z3124 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3876,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1617,Z2396⟩,⟨⟨(R Z576 u108 108),Z3323,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1271,Z3965,Z1271,Z1271⟩,(R u100 Z1778 100),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3524,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u84 Z1410 84),Z4062,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u71 Z1991 71),Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2902,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z984 84),Z3757,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1538,Z2297⟩,⟨⟨Z450,(R Z3210 u122 122),Z450,Z450⟩,⟨(R u71 Z1144 71),Z3902,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1638,(R u112 Z2471 112)⟩,⟨⟨Z609,Z3375,Z609,Z609⟩,⟨(R Z1317 u122 122),Z3985,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R (R u100 Z1851 100) u108 108),Z2637⟩,⟨⟨Z768,Z3575,Z768,Z768⟩,⟨Z1450,Z4083,Z1450,Z1450⟩,(R u100 Z2043 100),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z2936 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3811,Z1004,Z1004⟩,Z1562,(R Z2328 u125 125)⟩,⟨⟨Z481,Z3256,Z481,Z481⟩,⟨Z1191,Z3922,Z1191,Z1191⟩,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z641 6),Z3417,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1360,Z4007,Z1360,Z1360⟩,(R Z1900 u69 69),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z806 1),Z3613,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1477 u125 125),Z4114,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2096 121),Z2815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2832 u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3620,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1482,Z4121,Z1482,Z1482⟩,Z2117⟩,⟨⟨(R u71 Z310 71),(R u121 Z2944 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3824,Z1035,Z1035⟩,Z1567,Z2337⟩,⟨⟨Z495,(R Z3261 u125 125),Z495,Z495⟩,⟨(R u84 Z1202 84),Z3931,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1687,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z650 6),Z3441,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1369,Z4012,Z1369,Z1369⟩,(R u6 Z1918 6),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2850,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3686,Z878,Z878⟩,⟨Z1506,Z4149,Z1506,Z1506⟩,(R Z2165 u108 108)⟩,⟨⟨(R u1 Z373 1),(R (R Z3099 u108 108) u122 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z3860,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1587,(R u112 Z2367 112)⟩,⟨⟨(R u44 Z543 44),(R u112 Z3306 112),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1249 121),Z3950,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1736,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3491,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1394,Z4048,Z1394,Z1394⟩,Z1952,(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z2887,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z931 84),Z3733,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1526,(R u44 Z2227 44)⟩,⟨⟨Z417,(R (R Z3180 u58 58) u64 64),Z417,Z417⟩,⟨(R u7 Z1116 7),Z3881,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1624,(R u112 Z2410 112)⟩,⟨⟨Z584,Z3331,Z584,Z584⟩,⟨Z1281,Z3972,Z1281,Z1281⟩,(R u100 Z1831 100),Z2604⟩,⟨⟨(R u71 Z726 71),Z3550,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u84 Z1415 84),Z4068,(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R u71 Z2000 71),Z2768⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2908,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z991 84),Z3778,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1544,Z2304⟩,⟨⟨Z459,(R (R Z3234 u59 59) u64 64),Z459,Z459⟩,⟨(R u71 Z1153 71),Z3909,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1649 1),(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z618,Z3384,Z618,Z618⟩,⟨Z1322,Z3990,Z1322,Z1322⟩,(R (R Z1876 u5 5) u53 53),Z2643⟩,⟨⟨Z777,Z3583,Z777,Z777⟩,⟨Z1455,Z4089,Z1455,Z1455⟩,(R u112 (R u100 Z2054 100) 112),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2836 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z3633,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1487,(R Z4126 u107 107),Z1487,Z1487⟩,Z2122⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z3029 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1043 117),Z3828,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1572,(R Z2351 u48 48)⟩,⟨⟨Z506,(R u112 Z3293 112),Z506,Z506⟩,⟨Z1216,Z3935,Z1216,Z1216⟩,Z1710,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u70 Z661 70),Z3447,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1373,Z4017,Z1373,Z1373⟩,(R u6 Z1924 6),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2862,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z886 84),Z3707,(R u84 Z886 84),(R u84 Z886 84)⟩,⟨Z1511,Z4154,Z1511,Z1511⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u1 Z385 1),(R Z3103 u108 108),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z3864,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1610 u64 64),Z2372⟩,⟨⟨Z556,(R u112 Z3310 112),Z556,Z556⟩,⟨(R u121 Z1257 121),Z3954,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1760,Z2579⟩,⟨⟨(R u7 Z697 7),Z3501,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u84 Z1403 84),(R Z4053 u107 107),(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u7 Z1968 7),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2891,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3743,Z939,Z939⟩,Z1531,(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨⟨Z428,Z3198,Z428,Z428⟩,⟨(R u7 Z1124 7),Z3885,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1628,(R u112 Z2418 112)⟩,⟨⟨Z593,Z3339,Z593,Z593⟩,⟨(R Z1294 u58 58),Z3976,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u100 Z1841 100),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3564,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u84 Z1419 84),Z4074,(R u84 Z1419 84),(R u84 Z1419 84)⟩,Z2005,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2923 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z995 84),Z3784,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1549,Z2313⟩,⟨⟨Z468,Z3242,Z468,Z468⟩,⟨Z1163,Z3913,Z1163,Z1163⟩,(R u1 Z1656 1),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R Z627 u69 69),Z3390,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1343,(R Z3996 u107 107),Z1343,Z1343⟩,Z1883,Z2648⟩,⟨⟨Z786,Z3593,Z786,Z786⟩,⟨Z1460,Z4095,Z1460,Z1460⟩,(R u57 Z2072 57),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3642,Z854,Z854⟩,⟨Z1492,(R Z4131 u107 107),Z1492,Z1492⟩,(R u44 Z2130 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3050 u107 107),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z3835,Z1057,Z1057⟩,Z1578,(R u112 Z2358 112)⟩,⟨⟨(R Z525 u107 107),Z3297,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1226 57),Z3939,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1721 100),Z2545⟩,⟨⟨(R u70 Z670 70),Z3467,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1378,(R Z4022 u107 107),Z1378,Z1378⟩,(R u70 Z1940 70),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2871,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z3716,Z913,Z913⟩,⟨Z1516,Z4162,Z1516,Z1516⟩,(R u44 Z2175 44)⟩,⟨⟨(R u65 Z399 65),(R u57 Z3112 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3873,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1614,Z2393⟩,⟨⟨Z570,Z3319,Z570,Z570⟩,⟨Z1263,(R Z3960 u107 107),Z1263,Z1263⟩,(R Z1771 u36 36),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3519,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1407,Z4059,Z1407,Z1407⟩,(R u7 Z1978 7),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2899,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z979 84),Z3752,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1535,Z2280⟩,⟨⟨Z440,(R (R Z3206 u122 122) u125 125),Z440,Z440⟩,⟨(R u7 Z1130 7),Z3898,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1635,(R u112 Z2464 112)⟩,⟨⟨(R Z602 u5 5),Z3353,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1303,Z3980,Z1303,Z1303⟩,(R u100 Z1848 100),Z2623⟩,⟨⟨Z745,Z3570,Z745,Z745⟩,⟨Z1428,Z4079,Z1428,Z1428⟩,(R u100 Z2038 100),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2927 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u84 Z1001 84),Z3791,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1555,(R Z2325 u125 125)⟩,⟨⟨Z474,Z3247,Z474,Z474⟩,⟨(R Z1186 u20 20),(R Z3919 u107 107),(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u65 Z1673 65),(R u57 Z2496 57)⟩,⟨⟨Z633,Z3410,Z633,Z633⟩,⟨(R Z1347 u59 59),Z4002,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u117 Z1890 117),(R (R Z2670 u20 20) u36 36)⟩,⟨⟨(R u1 Z800 1),Z3606,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1468,Z4100,Z1468,Z1468⟩,(R u57 Z2080 57),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u117 Z2845 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z872 84),Z3661,(R u84 Z872 84),(R u84 Z872 84)⟩,⟨Z1497,Z4137,Z1497,Z1497⟩,Z2150⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3083,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z3841,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1583,Z2362⟩,⟨⟨(R u44 Z531 44),(R u112 Z3302 112),(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1234 57),Z3944,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1727,Z2557⟩,⟨⟨(R u70 Z677 70),Z3472,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1385,Z4028,Z1385,Z1385⟩,(R u70 Z1947 70),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2883 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z925 84),Z3722,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1520,Z4166,Z1520,Z1520⟩,Z2185⟩,⟨⟨(R u65 Z408 65),(R Z3129 u53 53),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1103 70),Z3877,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1619,Z2398⟩,⟨⟨(R Z577 u108 108),Z3324,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1274,Z3966,Z1274,Z1274⟩,(R Z1798 u107 107),Z2594⟩,⟨⟨(R u71 Z717 71),Z3534,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1411,Z4063,Z1411,Z1411⟩,(R u71 Z1993 71),Z2764⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2903,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z986 84),Z3763,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1539,Z2299⟩,⟨⟨Z451,Z3211,Z451,Z451⟩,⟨(R u71 Z1146 71),Z3903,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1639,(R u112 Z2475 112)⟩,⟨⟨Z610,Z3376,Z610,Z610⟩,⟨(R Z1318 u122 122),Z3986,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1852,Z2639⟩,⟨⟨(R u112 Z769 112),Z3577,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1451,Z4084,Z1451,Z1451⟩,(R u112 Z2045 112),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u121 Z2937 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3816,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1563,Z2329⟩,⟨⟨Z484,Z3257,Z484,Z484⟩,⟨(R u84 Z1194 84),Z3925,(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R u65 Z1681 65),(R Z2511 u53 53)⟩,⟨⟨(R u6 Z642 6),Z3424,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4008,Z1365,Z1365⟩,Z1905,(R u84 Z2677 84)⟩,⟨⟨(R u1 Z808 1),Z3614,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1478 u125 125),Z4116,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2098 121),Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2833 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3623,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1483,Z4122,Z1483,Z1483⟩,(R u44 Z2118 44)⟩,⟨⟨(R u71 Z311 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1037 117),Z3825,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1569,Z2339⟩,⟨⟨Z496,(R Z3263 u125 125),Z496,Z496⟩,⟨Z1204,Z3932,Z1204,Z1204⟩,Z1693,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u6 Z651 6),Z3443,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1370,Z4013,Z1370,Z1370⟩,(R u6 Z1920 6),(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2857,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3689,Z880,Z880⟩,⟨Z1508,Z4150,Z1508,Z1508⟩,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨(R u1 Z376 1),(R Z3100 u122 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z3861,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1589,(R u112 Z2368 112)⟩,⟨⟨Z548,(R u112 Z3307 112),Z548,Z548⟩,⟨(R u121 Z1251 121),Z3951,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1744,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3495,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1399 u20 20),Z4049,(R Z1399 u20 20),(R Z1399 u20 20)⟩,Z1958,(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z2888,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z933 84),Z3735,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1528,(R u44 Z2233 44)⟩,⟨⟨Z421,(R (R Z3181 u58 58) u64 64),Z421,Z421⟩,⟨(R u7 Z1118 7),Z3882,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1625,(R u112 Z2411 112)⟩,⟨⟨Z586,Z3333,Z586,Z586⟩,⟨(R Z1291 u58 58),Z3973,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u100 Z1832 100),Z2607⟩,⟨⟨(R u71 Z727 71),Z3553,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u84 Z1416 84),Z4070,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u71 Z2002 71),Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2909,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z992 84),Z3780,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1545,Z2306⟩,⟨⟨Z460,(R Z3235 u64 64),Z460,Z460⟩,⟨(R u71 Z1155 71),Z3910,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u1 Z1650 1),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z619,Z3385,Z619,Z619⟩,⟨Z1324,Z3993,Z1324,Z1324⟩,Z1879,Z2644⟩,⟨⟨(R u112 Z778 112),Z3585,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1456,Z4091,Z1456,Z1456⟩,Z2064,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z840,Z3635,Z840,Z840⟩,⟨Z1488,(R Z4128 u107 107),Z1488,Z1488⟩,Z2124⟩,⟨⟨Z315,(R u121 Z3036 121),Z315,Z315⟩,⟨(R u117 Z1045 117),Z3829,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1573,(R Z2353 u48 48)⟩,⟨⟨Z512,Z3294,Z512,Z512⟩,⟨(R u57 Z1220 57),Z3936,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1715 u36 36),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u70 Z664 70),Z3458,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1374,Z4018,Z1374,Z1374⟩,(R u6 Z1925 6),(R u84 Z2686 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3708,Z889,Z889⟩,⟨Z1512,Z4155,Z1512,Z1512⟩,(R u44 Z2171 44)⟩,⟨⟨(R u1 Z386 1),(R (R Z3104 u108 108) u122 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z3866,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1611 u64 64),Z2374⟩,⟨⟨Z561,Z3312,Z561,Z561⟩,⟨(R u121 Z1258 121),Z3957,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1763,Z2583⟩,⟨⟨(R u7 Z700 7),Z3505,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1404,Z4054,Z1404,Z1404⟩,(R u7 Z1973 7),(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2895,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z942,Z3746,Z942,Z942⟩,Z1532,Z2276⟩,⟨⟨Z431,Z3199,Z431,Z431⟩,⟨(R u7 Z1126 7),Z3886,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1629,Z2422⟩,⟨⟨Z596,Z3341,Z596,Z596⟩,⟨(R Z1295 u58 58),Z3977,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u100 Z1844 100),(R Z2618 u59 59)⟩,⟨⟨Z735,Z3566,Z735,Z735⟩,⟨Z1420,Z4075,Z1420,Z1420⟩,Z2011,(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2924 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z998 84),Z3786,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1550,Z2317⟩,⟨⟨Z469,Z3244,Z469,Z469⟩,⟨Z1172,Z3914,Z1172,Z1172⟩,(R u1 Z1659 1),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R Z628 u69 69),Z3401,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1344 u59 59),Z3997,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u117 Z1884 117),Z2649⟩,⟨⟨Z792,Z3596,Z792,Z792⟩,⟨Z1462,Z4096,Z1462,Z1462⟩,(R u57 Z2074 57),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3644,Z863,Z863⟩,⟨Z1493,Z4133,Z1493,Z1493⟩,(R u44 Z2132 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3052,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z3837,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1579,(R u112 Z2359 112)⟩,⟨⟨(R Z526 u107 107),(R u112 Z3298 112),(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1229 57),Z3940,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1722 100),Z2548⟩,⟨⟨(R u70 Z673 70),Z3469,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1379,Z4023,Z1379,Z1379⟩,(R u70 Z1941 70),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2872,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z3718,Z916,Z916⟩,⟨Z1517,Z4163,Z1517,Z1517⟩,(R u44 Z2177 44)⟩,⟨⟨(R u65 Z402 65),(R u57 Z3117 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z3874,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1615,Z2394⟩,⟨⟨Z574,Z3320,Z574,Z574⟩,⟨Z1269,Z3961,Z1269,Z1269⟩,(R u100 Z1773 100),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3521,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1408,Z4060,Z1408,Z1408⟩,Z1979,(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2900,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z982 84),Z3754,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1536,Z2283⟩,⟨⟨Z443,(R (R Z3207 u122 122) u125 125),Z443,Z443⟩,⟨(R u71 Z1139 71),Z3899,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1636,(R u112 Z2469 112)⟩,⟨⟨(R Z604 u5 5),Z3372,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1307,Z3983,Z1307,Z1307⟩,(R (R u100 Z1849 100) u108 108),Z2630⟩,⟨⟨Z751,Z3572,Z751,Z751⟩,⟨Z1440,(R Z4080 u107 107),Z1440,Z1440⟩,Z2040,(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z2928 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u84 Z1002 84),Z3792,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1558,(R Z2326 u125 125)⟩,⟨⟨Z478,Z3254,Z478,Z478⟩,⟨(R Z1189 u20 20),(R Z3920 u107 107),(R Z1189 u20 20),(R Z1189 u20 20)⟩,(R u65 Z1675 65),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z635 6),Z3412,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1348 u59 59),Z4003,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u117 Z1892 117),Z2674⟩,⟨⟨(R u1 Z802 1),Z3608,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1471,Z4101,Z1471,Z1471⟩,(R u57 Z2081 57),Z2813⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u117 Z2846 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z873 84),Z3663,(R u84 Z873 84),(R u84 Z873 84)⟩,⟨Z1499,Z4138,Z1499,Z1499⟩,Z2152⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3085,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z3854,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1584,Z2363⟩,⟨⟨(R u44 Z534 44),Z3303,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1235 57),Z3947,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1730 100),Z2560⟩,⟨⟨(R u70 Z679 70),Z3479,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1387,Z4029,Z1387,Z1387⟩,(R u70 Z1949 70),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2884 u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z926 84),Z3726,(R u84 Z926 84),(R u84 Z926 84)⟩,⟨Z1522,Z4167,Z1522,Z1522⟩,Z2188⟩,⟨⟨(R u65 Z409 65),Z3158,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1105,Z3878,Z1105,Z1105⟩,Z1620,Z2399⟩,⟨⟨(R Z578 u108 108),Z3325,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1275,Z3967,Z1275,Z1275⟩,(R u100 Z1826 100),Z2595⟩,⟨⟨(R u71 Z720 71),Z3545,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u84 Z1412 84),Z4064,(R u84 Z1412 84),(R u84 Z1412 84)⟩,(R u71 Z1994 71),Z2765⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2905,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z988 84),Z3773,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1540,Z2301⟩,⟨⟨Z453,Z3231,Z453,Z453⟩,⟨(R u71 Z1148 71),Z3904,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1640,(R u112 Z2476 112)⟩,⟨⟨Z612,Z3378,Z612,Z612⟩,⟨(R Z1319 u122 122),Z3987,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1854,Z2640⟩,⟨⟨Z771,Z3578,Z771,Z771⟩,⟨Z1452,Z4086,Z1452,Z1452⟩,(R u112 (R u100 Z2048 100) 112),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u121 Z2938 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3817,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1564,Z2334⟩,⟨⟨Z486,(R Z3258 u125 125),Z486,Z486⟩,⟨(R u84 Z1196 84),Z3926,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u65 Z1682 65),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z644 6),Z3425,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1366,Z4009,Z1366,Z1366⟩,(R u6 Z1912 6),Z2678⟩,⟨⟨(R u1 Z809 1),Z3615,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1479 u125 125),Z4117,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2100 121),Z2824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467552 ok2467552)
