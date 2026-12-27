import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2473823 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 132507057873101) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 2031751) (lf 6644129827) (lf 6644129827)) (lf 855787295844155546) (lf 1744981)) (node (node (lf 1302673) (lf 136904835801273) (lf 1302673) (lf 1302673)) (node (lf 31339370061863) (lf 128654135607336) (lf 31339370061863) (lf 31339370061863)) (lf 4765294659) (lf 423388948615282714)) (node (node (lf 30238650327059) (lf 3195163) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685025453) (lf 117661971955796) (lf 12685025453) (lf 12685025453)) (lf 8486466157489772093574) (lf 123710025195727)) (node (node (lf 1286173) (lf 12080021509) (lf 1286173) (lf 1286173)) (lf 101716973625493) (lf 13758980293) (lf 131407277777063))) (node (node (node (lf 73733) (lf 1957999) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 13422960712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021037) (lf 990910679573102740)) (node (node (lf 1319057) (lf 2072797) (lf 1319057) (lf 1319057)) (node (lf 128105521160359) (lf 16644472884) (lf 128105521160359) (lf 128105521160359)) (lf 46734412128323) (lf 68725718605909)) (node (node (lf 7895918115861830975622) (lf 3178801) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819243183) (lf 138552827412566) (lf 12819243183) (lf 12819243183)) (lf 119311039013063) (lf 53332622835744)) (node (node (lf 14832378013) (lf 15033171973) (lf 14832378013) (lf 14832378013)) (lf 105015642742935) (lf 6375989319) (lf 136904835915945))) (node (node (node (lf 1630343) (lf 132507192090831) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 16107315312) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 122060220711062)) (node (node (lf 10403111059) (lf 138555110064320) (lf 10403111059) (lf 10403111059)) (node (lf 58827831861283) (lf 109963645616186) (lf 58827831861283) (lf 58827831861283)) (lf 125907840344261) (lf 123709890977949)) (node (node (lf 101715631349911) (lf 3162443) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783085) (lf 131956697071716) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443753096) (lf 7181492323)) (node (node (lf 10671579287) (lf 1105937) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 62127843434569) (lf 9150666052578913616040))) (node (node (node (lf 1417361) (lf 132507192107217) (lf 1417361) (lf 1417361)) (node (lf 100617059377319) (lf 126454038577176) (lf 100617059377319) (lf 100617059377319)) (lf 864796144030826654) (lf 136903762026649)) (node (node (lf 117108525670547) (lf 3260685) (lf 117108525670547) (lf 117108525670547)) (node (lf 1417261) (lf 15302393956) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 9298167940976408625308)) (node (node (lf 32437673615379) (lf 3309933) (lf 32437673615379) (lf 32437673615379)) (lf 3691405347) (lf 129207314768067) (lf 130307766132901)) (node (node (lf 123705863938201) (lf 14228185172) (lf 123705863938201) (lf 123705863938201)) (lf 136901614182553) (lf 132506252353737) (lf 62129722712141)))) (node (node (node (node (lf 9518817198302440767492) (lf 130307900350637) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 50583239802900)) (node (node (lf 1433735) (lf 2072763) (lf 1433735) (lf 1433735)) (node (lf 252227970163589156) (lf 100067638165556) (lf 252227970163589156) (lf 252227970163589156)) (lf 5570617411) (lf 122610379350219)) (node (node (lf 84022336846697872777953286) (lf 3211553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906349229) (lf 126458065109076) (lf 15906349229) (lf 15906349229)) (lf 40136939708425) (lf 122610245099727)) (node (node (lf 2214830101) (lf 12482723845) (lf 2214830101) (lf 2214830101)) (lf 101167217803412) (lf 14832771277) (lf 130857454854310))) (node (node (node (lf 1122437) (lf 62129856897103) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 14362484822) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472885) (lf 51682885648406)) (node (node (lf 1543675923) (lf 16980353213) (lf 1543675923) (lf 1543675923)) (node (lf 6789194545579406164104) (lf 109963377180726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042054213) (lf 53332555767885)) (node (node (lf 1253401) (lf 3227961) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 128106595147913) (lf 15101321425)) (node (node (lf 8117414157133615939732) (lf 15435874309) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855785096552431766) (lf 14027448519) (lf 132506789388457))) (node (node (node (lf 79791760605864921497911300) (lf 131407411994799) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 16912621692) (lf 30239724216359) (lf 30239724216359)) (lf 4228309039) (lf 119311441764505)) (node (node (lf 46730922074131) (lf 3162371) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816082665643) (lf 123157785346106) (lf 102816082665643) (lf 102816082665643)) (lf 8412634141899923931268) (lf 139103053766861)) (node (node (lf 119307817394325) (lf 3178833) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751766697) (lf 131956831289446) (lf 106114751766697) (lf 106114751766697)) (lf 58829979639883) (lf 7181459491)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 62128917192781) (lf 59930564976683))) (node (node (node (lf 1417373) (lf 16175177961) (lf 1417373) (lf 1417373)) (node (lf 127005338427555) (lf 138548666662936) (lf 127005338427555) (lf 127005338427555)) (lf 12953575609) (lf 136903761928345)) (node (node (lf 117110136316053) (lf 3211535) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703013) (lf 2031808) (lf 3288703013) (lf 3288703013)) (lf 118210990497987) (lf 53332690034719)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482805) (lf 1679437) (lf 129757943210148)) (node (node (lf 8264866511433774596240) (lf 14630838362) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9150449853405299277976) (lf 8855446076609906933904) (lf 68726792478797)))) (node (node (node (node (lf 1204359) (lf 132507057823949) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 12080783412) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 121510599237829)) (node (node (lf 1695919) (lf 138554170359994) (lf 1695919) (lf 1695919)) (node (lf 252227970163572744) (lf 116560312827956) (lf 252227970163572744) (lf 252227970163572744)) (lf 3615931174303144902723) (lf 14967070923)) (node (node (lf 100615985504407) (lf 3309861) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719399) (lf 138552693194836) (lf 3288719399) (lf 3288719399)) (lf 360328107062231048) (lf 1008928926708908190)) (node (node (lf 6241361941) (lf 13422362629) (lf 6241361941) (lf 6241361941)) (lf 279253966913945638) (lf 15906611405) (lf 132506789404901))) (node (node (node (lf 1105927) (lf 7449960551) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 15033573472) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 122610110881991)) (node (node (lf 1812127763) (lf 16980582593) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123400) (lf 123157516910646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926681115943859833552900) (lf 68725987057693)) (node (node (lf 31338296188951) (lf 3350935) (lf 31338296188951) (lf 31338296188951)) (node (lf 8781505959783715651750) (lf 125359358771296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502109321) (lf 15101305041)) (node (node (lf 2080595991) (lf 16107044869) (lf 2080595991) (lf 2080595991)) (lf 31339772813337) (lf 14966972619) (lf 136905372803273))) (node (node (node (lf 7379454313395251101828) (lf 1974385) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628003266595) (lf 102264782405656) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405471) (lf 136903762043081)) (node (node (lf 46732801155093) (lf 3227907) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816082649251) (lf 131953878499386) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 139103322218653)) (node (node (lf 6789122479188201341064) (lf 3277139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 16644915306) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 113813212455107) (lf 59930162520101)) (node (node (lf 53328528793625) (lf 12214919222) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703129) (lf 114912858317001) (lf 495454789460115498))) (node (node (node (lf 253969) (lf 8892402629997261095088) (lf 253969) (lf 253969)) (node (lf 8486285992611741450374) (lf 12886278184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953559225) (lf 9150593986187708924056)) (node (node (lf 7822230220957683957892) (lf 3195157) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7315234853) (lf 119860189937736) (lf 7315234853) (lf 7315234853)) (lf 127008023060679) (lf 6510338127)) (node (node (lf 102814874558611) (lf 1089543) (lf 102814874558611) (lf 102814874558611)) (lf 33538930286629) (lf 7315497035) (lf 1892455)) (node (node (lf 2617548835) (lf 15301927012) (lf 2617548835) (lf 2617548835)) (lf 32439015923739) (lf 5704933443) (lf 62129722662957)))) (node (node (node (node (lf 1597587) (lf 9298240007368016167116) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 12483436602) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 120960776315076)) (node (node (lf 270353) (lf 8389361724) (lf 270353) (lf 270353)) (node (lf 128104447402149) (lf 125356405981236) (lf 128104447402149) (lf 128104447402149)) (lf 111063963566275) (lf 53332555817045)) (node (node (lf 118208171532435) (lf 3162411) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243495) (lf 126458199326806) (lf 4228243495) (lf 4228243495)) (lf 114912455614661) (lf 53332690051105)) (node (node (lf 12684861595) (lf 14362001413) (lf 12684861595) (lf 12684861595)) (lf 279253416822489110) (lf 5436465223) (lf 136905372803303))) (node (node (node (lf 581639) (lf 7449960495) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 15436226662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298010295745849426076) (lf 122060287959238)) (node (node (lf 5570256915) (lf 16712081601) (lf 5570256915) (lf 5570256915)) (node (lf 58827831877675) (lf 131953610063926) (lf 58827831877675) (lf 58827831877675)) (lf 117111747289283) (lf 105181121517887267174711324)) (node (node (lf 88520954929301) (lf 3162439) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688745) (lf 16644833376) (lf 62125695688745) (lf 62125695688745)) (lf 7969930299079227113608) (lf 6913040483)) (node (node (lf 10805829787) (lf 16912449541) (lf 10805829787) (lf 10805829787)) (lf 1405154423310975000) (lf 16040845519) (lf 9150666052579048063176))) (node (node (node (lf 368669) (lf 508967238280806448) (lf 368669) (lf 368669)) (node (lf 88859811120685952352403462) (lf 117657945423896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309471) (lf 136904298930389)) (node (node (lf 86321931657363) (lf 3227913) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053937981860438178) (lf 14228652116) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 8265136760400524181660)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959857203) (lf 16913465468) (lf 3959857203) (lf 3959857203)) (lf 129206375243971) (lf 55531914428452)) (node (node (lf 88521357631641) (lf 1572999) (lf 88521357631641) (lf 88521357631641)) (lf 136901614280857) (lf 132505178595529) (lf 1071986469458493610))) (node (node (node (lf 385055) (lf 6577340466) (lf 385055) (lf 385055)) (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (lf 12953526433) (lf 51133398278171)) (node (node (lf 47830433718291) (lf 3211543) (lf 47830433718291) (lf 47830433718291)) (node (lf 11611234469) (lf 128656283091016) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 6376087631)) (node (node (lf 120407194820755) (lf 10200743941) (lf 120407194820755) (lf 120407194820755)) (lf 252230719546621972) (lf 6241755205) (lf 56631426072614)) (node (node (lf 2886000675) (lf 15704580202) (lf 2886000675) (lf 2886000675)) (lf 279255615845777434) (lf 5839151123) (lf 68726792429613))))) (node (node (node (node (node (lf 286739) (lf 132507057873069) (lf 286739) (lf 286739)) (node (lf 3615787041520735256611) (lf 16912449543) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1548349) (lf 51132995624981)) (node (node (lf 1433745) (lf 136904768684216) (lf 1433745) (lf 1433745)) (node (lf 26940786663433) (lf 131952670539816) (lf 26940786663433) (lf 26940786663433)) (lf 5033730115) (lf 423388948615217178)) (node (node (lf 47830836371475) (lf 3244315) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906250925) (lf 119860995244116) (lf 15906250925) (lf 15906250925)) (lf 8486466157489704943750) (lf 123710025195679)) (node (node (lf 1946378261) (lf 12080685108) (lf 1946378261) (lf 1946378261)) (lf 103915996881045) (lf 14832738507) (lf 128108608413863))) (node (node (node (lf 172037) (lf 62129856929895) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 14227767313) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 1761367)) (node (node (lf 1450129) (lf 2072765) (lf 1450129) (lf 1450129)) (node (lf 128104447402121) (lf 138550545711156) (lf 128104447402121) (lf 128104447402121)) (lf 55531042021443) (lf 51133398294557)) (node (node (lf 7896026202252887867526) (lf 3211569) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (lf 128107132035271) (lf 53332488618016)) (node (node (lf 12684861589) (lf 15033475168) (lf 12684861589) (lf 12684861589)) (lf 104465954168998) (lf 7449862223) (lf 128108608430249))) (node (node (node (lf 40134926082057) (lf 132507192058063) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841275035683) (lf 2031633) (lf 25841275035683) (lf 25841275035683)) (lf 4228341815) (lf 123709622509781)) (node (node (lf 84672462880915) (lf 138555109933248) (lf 84672462880915) (lf 84672462880915)) (node (lf 10994520702001000833058) (lf 116560715481146) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377215173) (lf 121510733455565)) (node (node (lf 119307817394327) (lf 3244363) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783081) (lf 16644866148) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 6913024067)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 62128917192783) (lf 1925227))) (node (node (node (lf 1679505) (lf 16175194345) (lf 1679505) (lf 1679505)) (node (lf 127005338443943) (lf 128653061865496) (lf 127005338443943) (lf 127005338443943)) (lf 860289795624386718) (lf 136904298930377)) (node (node (lf 117110136283283) (lf 3293453) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703019) (lf 15436611686) (lf 3288703019) (lf 3288703019)) (lf 98530627489893313900199942) (lf 1826911)) (node (node (lf 50031738740763) (lf 3342701) (lf 50031738740763) (lf 50031738740763)) (lf 3691405331) (lf 981897982156300482) (lf 128108474179749)) (node (node (lf 123708011454621) (lf 14362001415) (lf 123708011454621) (lf 123708011454621)) (lf 7084382990303170461848) (lf 8265082710607389065360) (lf 62129722712109)))) (node (node (node (node (lf 1204357) (lf 139104127639757) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 11274616849) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 46734747664404)) (node (node (lf 1695879) (lf 1925339) (lf 1695879) (lf 1695879)) (node (lf 216195324652584968) (lf 102266661453876) (lf 216195324652584968) (lf 216195324652584968)) (lf 6644359235) (lf 14967087323)) (node (node (lf 87421443301523) (lf 3277089) (lf 87421443301523) (lf 87421443301523)) (node (lf 8707709976289488486564) (lf 128657088397396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120437257) (lf 122610245099679)) (node (node (lf 4093911069) (lf 12483338298) (lf 4093911069) (lf 4093911069)) (lf 103366241058964) (lf 15906513101) (lf 1071984270166769830))) (node (node (node (lf 1220741) (lf 62129856897071) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 14630469649) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 47834259308566)) (node (node (lf 1812111379) (lf 7449862207) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123428) (lf 116560447045686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042086981) (lf 68725987057749)) (node (node (lf 18143619768341) (lf 3277113) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 119311039013061) (lf 15101321377)) (node (node (lf 2214846491) (lf 15436128358) (lf 2214846491) (lf 2214846491)) (lf 104465886920854) (lf 14966989007) (lf 136904835899593))) (node (node (node (lf 110512261243017) (lf 1080995317913796814) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003282983) (lf 92369177608216) (lf 56628003282983) (lf 56628003282983)) (lf 4228309023) (lf 123709622509769)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361732267) (lf 125356808634426) (lf 129204361732267) (lf 129204361732267)) (lf 8412670170696942895236) (lf 123709890928845)) (node (node (lf 101715094446217) (lf 3211601) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030833321) (lf 16644882534) (lf 132503030833321) (lf 132503030833321)) (lf 58829979607107) (lf 106993846205060452603936802)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 62128917192777) (lf 495455339820105802))) (node (node (node (lf 1679517) (lf 16175177937) (lf 1679517) (lf 1679517)) (node (lf 127005875298467) (lf 98967321215016) (lf 127005875298467) (lf 127005875298467)) (lf 12953575601) (lf 8265118743802991411352)) (node (node (lf 117110136348821) (lf 3244303) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094042157) (lf 16913006716) (lf 4094042157) (lf 4094042157)) (lf 127007083520195) (lf 53332690001999)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (lf 33538661834789) (lf 5436448843) (lf 127558718357668)) (node (node (lf 8265006124671624773776) (lf 15033171975) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1531963) (lf 8855446076609772716176) (lf 68726792478765)))) (node (node (node (node (lf 1335431) (lf 132507057823917) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 12214255633) (lf 55528894275619) (lf 55528894275619)) (lf 11658617006051033448476) (lf 121510599237781)) (node (node (lf 927837191354318982) (lf 2072701) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824421) (lf 117659824472116) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 14967070875)) (node (node (lf 118208171548823) (lf 3162407) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (lf 40136872591368) (lf 1008928926440472734)) (node (node (lf 6241624093) (lf 13422862408) (lf 6241624093) (lf 6241624093)) (lf 279253966913945622) (lf 8707854109071898132676) (lf 136904835916005))) (node (node (node (lf 73735) (lf 61030076833871) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 15301640209) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697964) (lf 122610110881943)) (node (node (lf 3422740499) (lf 16980517057) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034107016) (lf 125356540198966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 68725718556749)) (node (node (lf 252215324504653832) (lf 3178821) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 15101304993)) (node (node (lf 4228112411) (lf 16107217008) (lf 4228112411) (lf 4228112411)) (lf 31339772715033) (lf 16040714443) (lf 136905372803241))) (node (node (node (lf 237585) (lf 62129722499121) (lf 237585) (lf 237585)) (node (lf 56628540137507) (lf 12886147096) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372719) (lf 119311441666201)) (node (node (lf 46732801187861) (lf 3293443) (lf 46732801187861) (lf 46732801187861)) (node (lf 129204361715875) (lf 16644522042) (lf 129204361715875) (lf 129204361715875)) (lf 43435608825923) (lf 139103053717709)) (node (node (lf 7969714099905612644488) (lf 3195229) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497320592) (lf 138554169589866) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416455883) (lf 59930162274341)) (node (node (lf 53328528777241) (lf 12482723847) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184565) (lf 123709085573325) (lf 16040960235))) (node (node (node (lf 385041) (lf 811091) (lf 385041) (lf 385041)) (node (lf 8486322021408760414342) (lf 109962437656616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12953559217) (lf 1794139)) (node (node (lf 7822230220957885309060) (lf 3227925) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7315365933) (lf 123158724870216) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 6510338079)) (node (node (lf 120407060603027) (lf 1187845) (lf 120407060603027) (lf 120407060603027)) (lf 33538930286613) (lf 5436448837) (lf 56631493189671)) (node (node (lf 2885984291) (lf 15435874311) (lf 2885984291) (lf 2885984291)) (lf 279256166205636650) (lf 5704933395) (lf 68727060930637)))) (node (node (node (node (lf 1597603) (lf 9298240007368016167084) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1572881) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 120960776315028)) (node (node (lf 401425) (lf 68726725247036) (lf 401425) (lf 401425)) (node (lf 101716705222823) (lf 126455917625396) (lf 101716705222823) (lf 101716705222823)) (lf 1613893) (lf 53332555817037)) (node (node (lf 118209782145171) (lf 3195179) (lf 118209782145171) (lf 118209782145171)) (node (lf 4058562945784431853606) (lf 128657222615126) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 119310502125765) (lf 53332622934096)) (node (node (lf 14832345243) (lf 14362386518) (lf 14832345243) (lf 14832345243)) (lf 105015777091751) (lf 6376005711) (lf 132506789404873))) (node (node (node (lf 1122439) (lf 7449927759) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 15704342545) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808193998979228) (lf 122060287959190)) (node (node (lf 3025491222364862709779) (lf 16711950529) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 32438747488291) (lf 16644489270) (lf 32438747488291) (lf 32438747488291)) (lf 125907840311491) (lf 123709890978005)) (node (node (lf 84122774184073) (lf 3211591) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695672361) (lf 138553498501216) (lf 62125695672361) (lf 62125695672361)) (lf 8560226109437932765320) (lf 7181475939)) (node (node (lf 10805829783) (lf 16912523388) (lf 10805829783) (lf 10805829783)) (lf 106115288719541) (lf 8781650092566125297862) (lf 9150666052579048063144))) (node (node (node (lf 630829) (lf 62129789599792) (lf 630829) (lf 630829)) (node (lf 96218610196643) (lf 119856968712216) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299327662) (lf 123709622493337)) (node (node (lf 99516071190675) (lf 3178765) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053944579064430763) (lf 14362869846) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630151028807) (lf 9298167940976811344028)) (node (node (lf 7969822190145161560200) (lf 3162467) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3557187619) (lf 129207314784459) (lf 486444291670442020)) (node (node (lf 106113677910169) (lf 13422362631) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 123709085556937) (lf 1941613))) (node (node (node (lf 647199) (lf 16712016089) (lf 647199) (lf 647199)) (node (lf 26940786663461) (lf 123156577386536) (lf 26940786663461) (lf 26940786663461)) (lf 12953460897) (lf 51133398212635)) (node (node (lf 30238650343447) (lf 3227927) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992683) (lf 131954818023496) (lf 12684992683) (lf 12684992683)) (lf 7896134315035445444742) (lf 6376054863)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 270245118056103956) (lf 7315497029) (lf 60480052314150)) (node (node (lf 3422871587) (lf 16107044871) (lf 3422871587) (lf 3422871587)) (lf 12819341499) (lf 6107586627) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 548883) (lf 139104127639781) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 46734814781461)) (node (node (lf 1695889) (lf 2072811) (lf 1695889) (lf 1695889)) (node (lf 31339370061861) (lf 16644374568) (lf 31339370061861) (lf 31339370061861)) (lf 5570601027) (lf 414381199000682522)) (node (node (lf 47832446984211) (lf 3277083) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992677) (lf 123159530176596) (lf 12684992677) (lf 12684992677)) (lf 1646665) (lf 123710025162959)) (node (node (lf 4093878299) (lf 12214255621) (lf 4093878299) (lf 4093878299)) (lf 103366442524836) (lf 15906480331) (lf 131407143297191))) (node (node (node (lf 303109) (lf 7584211051) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 14228267092) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 47834326425623)) (node (node (lf 1712273) (lf 16980484317) (lf 1712273) (lf 1712273)) (node (lf 128104984289445) (lf 102266795671606) (lf 128104984289445) (lf 128104984289445)) (lf 46734412161093) (lf 68725718605901)) (node (node (lf 7896026205551489900678) (lf 3244337) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 15101321437)) (node (node (lf 14832345237) (lf 15301640197) (lf 14832345237) (lf 14832345237)) (lf 104465954168982) (lf 4058707078566841499718) (lf 136905372803301))) (node (node (node (lf 79790579942186610048679940) (lf 132507192058031) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 2031761) (lf 30239321546787) (lf 30239321546787)) (lf 4228341807) (lf 119311441764553)) (node (node (lf 1220629) (lf 138554573062336) (lf 1220629) (lf 1220629)) (node (lf 10994736874783114616866) (lf 117660227125306) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377247941) (lf 139103053766869)) (node (node (lf 119307280507017) (lf 3260747) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030849705) (lf 138553766936676) (lf 132503030849705) (lf 132503030849705)) (lf 58829979623499) (lf 6913024035)) (node (node (lf 14966579355) (lf 10200743943) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 53331750395977) (lf 59930565173323))) (node (node (node (lf 1417349) (lf 16175194321) (lf 1417349) (lf 1417349)) (node (lf 127005875314855) (lf 131951596797976) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421881) (lf 123709622395033)) (node (node (lf 99516339658901) (lf 3326221) (lf 99516339658901) (lf 99516339658901)) (node (lf 3020251173) (lf 15705047146) (lf 3020251173) (lf 3020251173)) (lf 98531217785703672605851654) (lf 53332690034775)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 3959840803) (lf 1053955576194228418) (lf 130307497435301)) (node (node (lf 123708011454617) (lf 14362402902) (lf 123708011454617) (lf 123708011454617)) (lf 9150418326558640242840) (lf 8855378520966094717072) (lf 68726792478821)))) (node (node (node (node (lf 1335429) (lf 139104127639725) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 414377900465750036)) (node (node (lf 1433759) (lf 1925307) (lf 1433759) (lf 1433759)) (node (lf 252224121671548936) (lf 12886376500) (lf 252224121671548936) (lf 252224121671548936)) (lf 5570650179) (lf 14832853195)) (node (node (lf 100615582834835) (lf 3195173) (lf 100615582834835) (lf 100615582834835)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (lf 43985364631620) (lf 1008928926708973774)) (node (node (lf 6241394717) (lf 1572869) (lf 6241394717) (lf 6241394717)) (lf 846777897163456660) (lf 14832738501) (lf 127558852591782))) (node (node (node (lf 1351813) (lf 7584211023) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 14630920282) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 51682885550102)) (node (node (lf 3422724115) (lf 16980582641) (lf 3422724115) (lf 3422724115)) (node (lf 8560081976655523119240) (lf 117659958689846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926090784102505085681668) (lf 53332555767837)) (node (node (lf 13745439023113) (lf 3309881) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452263) (lf 16644784218) (lf 16040452263) (lf 16040452263)) (lf 128107132035269) (lf 123709890961617)) (node (node (lf 2214846487) (lf 15704342533) (lf 2214846487) (lf 2214846487)) (lf 1515577) (lf 16040730831) (lf 136904835899561))) (node (node (node (lf 6198790635083801870468) (lf 1080995317913796782) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540153895) (lf 98966247473176) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405495) (lf 136904298930391)) (node (node (lf 29139004497941) (lf 3195139) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172895966150788) (lf 123709890928797)) (node (node (lf 119307280490633) (lf 3342673) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607913) (lf 138553901154406) (lf 132504104607913) (lf 132504104607913)) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 12080701492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 101553310987325458780586000) (lf 495455339820105770))) (node (node (node (lf 1679533) (lf 16175145169) (lf 1679533) (lf 1679533)) (node (lf 127005875364007) (lf 100066832859176) (lf 127005875364007) (lf 127005875364007)) (lf 12953575585) (lf 9150562459341049888920)) (node (node (lf 6641530511650192507012) (lf 3260687) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7315267629) (lf 116561655005256) (lf 7315267629) (lf 7315267629)) (lf 118211393167559) (lf 6510338135)) (node (node (lf 102815008792731) (lf 57349) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834773) (lf 5167996997) (lf 129757741613220)) (node (node (lf 8265006124671490523280) (lf 15033491552) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064487979) (lf 5839167571) (lf 68727060930661)))) (node (node (node (node (lf 1597575) (lf 139104127590605) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 12215001142) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 119311307415701)) (node (node (lf 1187857) (lf 8389492828) (lf 1187857) (lf 1187857)) (node (lf 101716168335525) (lf 119858847760436) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 999920078253801626)) (node (node (lf 118209782161559) (lf 3211559) (lf 118209782161559) (lf 118209782161559)) (node (lf 3154468903) (lf 123159664394326) (lf 3154468903) (lf 3154468903)) (lf 43985364631560) (lf 1843297)) (node (node (lf 10805813403) (lf 14227767301) (lf 10805813403) (lf 10805813403)) (lf 252231819058266134) (lf 1695823) (lf 128108608659657))) (node (node (node (lf 188423) (lf 61030076833839) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 15302008932) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697948) (lf 119311441649815)) (node (node (lf 5570224147) (lf 16980385985) (lf 5570224147) (lf 5570224147)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 68725718556701)) (node (node (lf 252219172996694024) (lf 3227973) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 26941189365801) (lf 128657893703776) (lf 26941189365801) (lf 26941189365801)) (lf 119311039013001) (lf 15101272273)) (node (node (lf 6375596059) (lf 2031621) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 14966972615) (lf 132506789159081))) (node (node (node (lf 368657) (lf 62129789829200) (lf 368657) (lf 368657)) (node (lf 56628540203047) (lf 109961363914776) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372703) (lf 136903762043033)) (node (node (lf 83417800140907063963435012) (lf 3326211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129205167022243) (lf 138550948364346) (lf 129205167022243) (lf 129205167022243)) (lf 47833655337027) (lf 139103053717661)) (node (node (lf 7969822190145161576596) (lf 3277149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827363070096) (lf 16644964464) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206509478091) (lf 59380406698052)) (node (node (lf 10625473221738958618640) (lf 12483354682) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 101716973658265) (lf 132505178595533) (lf 15906726091))) (node (node (node (lf 647185) (lf 811059) (lf 647185) (lf 647185)) (node (lf 8486322024707362447494) (lf 116559507521576) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12953559201) (lf 52233044189211)) (node (node (lf 1237015) (lf 3277077) (lf 1237015) (lf 1237015)) (node (lf 3984766962290204688420) (lf 125357748158536) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 127007486173379) (lf 6376087639)) (node (node (lf 120409073885339) (lf 1089553) (lf 120409073885339) (lf 120409073885339)) (lf 270246767524986916) (lf 6241787981) (lf 60480052543558)) (node (node (lf 3422855203) (lf 15436144742) (lf 3422855203) (lf 3422855203)) (lf 279256166205636634) (lf 6107619411) (lf 68727060930605)))) (node (node (node (node (lf 873787397950718084) (lf 9298240007368015970476) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 1573009) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665309) (lf 118761551593620)) (node (node (lf 663569) (lf 68726725247036) (lf 663569) (lf 663569)) (node (lf 128104984289447) (lf 128654940913716) (lf 128104984289447) (lf 128104984289447)) (lf 46734143692867) (lf 68725987057755)) (node (node (lf 118209782210711) (lf 3244331) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702699) (lf 131955757547606) (lf 11879702699) (lf 11879702699)) (lf 128106595147973) (lf 53332622934048)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 105015777091735) (lf 5302214727) (lf 132506789404841))) (node (node (node (lf 1237127) (lf 7449927727) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 15704662122) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 118761685827734)) (node (node (lf 10134659219) (lf 16175079617) (lf 10134659219) (lf 10134659219)) (node (lf 58827026554915) (lf 138550679928886) (lf 58827026554915) (lf 58827026554915)) (lf 125908377182403) (lf 123709890977997)) (node (node (lf 101715094462613) (lf 3227975) (lf 101715094462613) (lf 101715094462613)) (node (lf 11215841098488869093392) (lf 126459138850916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8560262138234951729288) (lf 6778806339)) (node (node (lf 12819112095) (lf 139271) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 1712209) (lf 8855486620552901755048))) (node (node (node (lf 9887797121271134814212) (lf 62129655382064) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100616656707747) (lf 123155503644696) (lf 100616656707747) (lf 100616656707747)) (lf 864796144299327646) (lf 136903762026697)) (node (node (lf 117108257235091) (lf 3195149) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944578930204834) (lf 14631305306) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687899719) (lf 9298167940976811278492)) (node (node (lf 1269787) (lf 3228003) (lf 1269787) (lf 1269787)) (lf 3557187603) (lf 120410416439491) (lf 59380406452260)) (node (node (lf 123708011454623) (lf 13422878792) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184553) (lf 132505178579145) (lf 62129722712165))) (node (node (node (lf 647215) (lf 16712016057) (lf 647215) (lf 647215)) (node (lf 31338833174565) (lf 125355600674856) (lf 31338833174565) (lf 31338833174565)) (lf 7121298999747529801888) (lf 50033349713947)) (node (node (lf 47830836387863) (lf 3277079) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218155) (lf 16644636744) (lf 15906218155) (lf 15906218155)) (lf 8486430125394151096454) (lf 6376054815)) (node (node (lf 981871590655615122) (lf 11274616837) (lf 981871590655615122) (lf 981871590655615122)) (lf 270246767524872212) (lf 7315628109) (lf 495452590436827174)) (node (node (lf 6644097059) (lf 16107233392) (lf 6644097059) (lf 6644097059)) (lf 12819325099) (lf 6107586579) (lf 110016824881924623227781164))))) (node (node (node (node (node (lf 548899) (lf 130307900350669) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 50583239802948)) (node (node (lf 1302663) (lf 2072795) (lf 1302663) (lf 1302663)) (node (lf 31338833158153) (lf 138549740404776) (lf 31338833158153) (lf 31338833158153)) (lf 5033746499) (lf 423388398255423514)) (node (node (lf 47832447049751) (lf 3178785) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218149) (lf 125358553464916) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 123710025162911)) (node (node (lf 6241361947) (lf 12214902838) (lf 6241361947) (lf 6241361947)) (lf 103366442524820) (lf 14027432133) (lf 130857454854342))) (node (node (node (lf 565253) (lf 7584211047) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 14362001425) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 51682885648454)) (node (node (lf 1204243) (lf 16980484285) (lf 1204243) (lf 1204243)) (node (lf 128104447385737) (lf 12886392886) (lf 128104447385737) (lf 128104447385737)) (lf 55530505183301) (lf 68725718605853)) (node (node (lf 7896026205551422750854) (lf 3211577) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 119310502125705) (lf 15101321433)) (node (node (lf 14832607389) (lf 15301910628) (lf 14832607389) (lf 14832607389)) (lf 101167352037526) (lf 14027448523) (lf 132506789388489))) (node (node (node (lf 79791760533807327459983364) (lf 131407411994831) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56627600613411) (lf 16912449553) (lf 56627600613411) (lf 56627600613411)) (lf 4228341791) (lf 136903762043093)) (node (node (lf 29138736029715) (lf 136355549806784) (lf 29138736029715) (lf 29138736029715)) (node (lf 96218878664867) (lf 119859250413626) (lf 96218878664867) (lf 96218878664867)) (lf 7822338331541218279556) (lf 121510733455517)) (node (node (lf 119309428007063) (lf 3342667) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607919) (lf 128658296356966) (lf 132504104607919) (lf 132504104607919)) (lf 50033081278531) (lf 7181459523)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 62127843418185) (lf 59930565173291))) (node (node (node (lf 1679493) (lf 16175194289) (lf 1679493) (lf 1679493)) (node (lf 100617059360931) (lf 16644243480) (lf 100617059360931) (lf 100617059360931)) (lf 12953575613) (lf 136904298930329)) (node (node (lf 117108525703317) (lf 3162383) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234859) (lf 16107700336) (lf 7315234859) (lf 7315234859)) (lf 113812943986883) (lf 6510338139)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959840787) (lf 1053962173398221003) (lf 129757943210180)) (node (node (lf 7084274890716363292816) (lf 14630469639) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150449853405433495704) (lf 8855446076609906966672) (lf 59930565189677)))) (node (node (node (node (lf 1597573) (lf 139104396091621) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 12080021521) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 50583239688212)) (node (node (lf 1695903) (lf 1794235) (lf 1695903) (lf 1695903)) (node (lf 252227970163589128) (lf 109963242962996) (lf 252227970163589128) (lf 252227970163589128)) (lf 6644392003) (lf 14832853147)) (node (node (lf 118207768879251) (lf 3227941) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719403) (lf 16644735060) (lf 3288719403) (lf 3288719403)) (lf 360328107062231048) (lf 1008928926708973726)) (node (node (lf 4093878293) (lf 1572997) (lf 4093878293) (lf 4093878293)) (lf 1499191) (lf 15906480325) (lf 130857387475110))) (node (node (node (lf 1613957) (lf 7584210991) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 15033171985) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 423386199232135190)) (node (node (lf 5570207763) (lf 16980582625) (lf 5570207763) (lf 5570207763)) (node (lf 8560118005452542083208) (lf 119858981978166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926681079912863791333380) (lf 68725987057741)) (node (node (lf 31337759301653) (lf 3277117) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 128107668906181) (lf 15101305049)) (node (node (lf 4228128799) (lf 15704563818) (lf 4228128799) (lf 4228128799)) (lf 31339772813353) (lf 13893198023) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 1080995317913600174) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239724199971) (lf 100065759117336) (lf 30239724199971) (lf 30239724199971)) (lf 106115691405487) (lf 123709622509721)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172896167501956) (lf 139103322218701)) (node (node (lf 119309428007061) (lf 3162451) (lf 119309428007061) (lf 119309428007061)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175328513094859710530) (lf 59930162520133)) (node (node (lf 1318945) (lf 12214255623) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 101553901283135817486237712) (lf 495455339819909162))) (node (node (node (lf 918828892453732484) (lf 16175145137) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6715398561535624495238) (lf 102265856147496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171377) (lf 9150593986187843141784)) (node (node (lf 7822122132367603810436) (lf 3178773) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094009381) (lf 117661166649416) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 53332690001951)) (node (node (lf 120407194837147) (lf 1105925) (lf 120407194837147) (lf 120407194837147)) (lf 29140480991253) (lf 6241755211) (lf 1062977070777794724)) (node (node (lf 1335331) (lf 15301640199) (lf 1335331) (lf 1335331)) (lf 33539064487963) (lf 6107603027) (lf 62129722662989)))) (node (node (node (node (lf 1335443) (lf 139104127590573) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 12482723857) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 121510330671253)) (node (node (lf 139273) (lf 8389492796) (lf 139273) (lf 139273)) (node (lf 92919941079177) (lf 123157382692916) (lf 92919941079177) (lf 92919941079177)) (lf 13624729795) (lf 1810525)) (node (node (lf 100615985488019) (lf 3227943) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243499) (lf 125358687682646) (lf 4228243499) (lf 4228243499)) (lf 43985364615176) (lf 53332690051153)) (node (node (lf 10537361557) (lf 14228168788) (lf 10537361557) (lf 10537361557)) (lf 279253966913847318) (lf 5436465227) (lf 128108608659625))) (node (node (node (lf 319495) (lf 7449960527) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 15435874321) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401632412) (lf 122609976533143)) (node (node (lf 3422773267) (lf 16712081633) (lf 3422773267) (lf 3422773267)) (node (lf 32438747504683) (lf 128655075131446) (lf 32438747504683) (lf 32438747504683)) (lf 125907571876035) (lf 105180088500219139439820828)) (node (node (lf 252219172996677640) (lf 3342661) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 62125695688749) (lf 131956428636256) (lf 62125695688749) (lf 62125695688749)) (lf 8560262142083443769540) (lf 8302034753247350751392)) (node (node (lf 6375596055) (lf 2031749) (lf 6375596055) (lf 6375596055)) (lf 1405154423445192728) (lf 16040714439) (lf 136904835670185))) (node (node (node (lf 630801) (lf 62129789829168) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 116558433779736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309487) (lf 123709622493385)) (node (node (lf 83418980732527781374738436) (lf 3211529) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 837765199746654370) (lf 13423345736) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 9298167940976811344076)) (node (node (lf 7969822186296669536392) (lf 3342685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691421747) (lf 138554572243056) (lf 3691421747) (lf 3691421747)) (lf 120410282221763) (lf 59380406698020)) (node (node (lf 10625756950164884652048) (lf 1572871) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 136901614280873) (lf 123709085573321) (lf 15906726059))) (node (node (node (lf 385031) (lf 679987) (lf 385031) (lf 385031)) (node (lf 8486322024707295297670) (lf 117659019165736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953526449) (lf 51133398278219)) (node (node (lf 30238247673875) (lf 3162391) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686315) (lf 126457259802696) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 52232909938719)) (node (node (lf 102815008776339) (lf 1187973) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524986900) (lf 7315529805) (lf 60480052543526)) (node (node (lf 6644080675) (lf 15704342535) (lf 6644080675) (lf 6644080675)) (lf 270248416591036442) (lf 5839151171) (lf 68726792429645)))) (node (node (node (node (lf 1089541) (lf 9298240007367613317292) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 13422362641) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021045) (lf 120960574849172)) (node (node (lf 1187977) (lf 2072813) (lf 1187977) (lf 1187977)) (node (lf 101716168335497) (lf 131953475846196) (lf 101716168335497) (lf 101716168335497)) (lf 55530236715075) (lf 53332555816989)) (node (node (lf 6715326495144419672198) (lf 3309867) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702695) (lf 16644751446) (lf 11879702695) (lf 11879702695)) (lf 110514274869385) (lf 436900847076114464)) (node (node (lf 12684894365) (lf 14630821978) (lf 12684894365) (lf 12684894365)) (lf 101717107859607) (lf 6375989323) (lf 136904835915977))) (node (node (node (lf 1368199) (lf 132507192090855) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 16107044881) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148527) (lf 999917878962077846)) (node (node (lf 10403094675) (lf 138555110064352) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 12886425658) (lf 58827831894059) (lf 58827831894059)) (lf 117111747322053) (lf 139103322218715)) (node (node (lf 119307280507029) (lf 3342663) (lf 119307280507029) (lf 119307280507029)) (node (lf 11216124826914795126800) (lf 128658162139236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8560262142083443769480) (lf 6778806307)) (node (node (lf 14966595743) (lf 1187847) (lf 14966595743) (lf 14966595743)) (lf 101717107974297) (lf 53331750412361) (lf 9150666052579047833768))) (node (node (node (lf 1286289) (lf 16175194349) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 125354526933016) (lf 127004935774371) (lf 127004935774371)) (lf 864796144299262110) (lf 119311307448473)) (node (node (lf 99516339626131) (lf 3244301) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053944579064422562) (lf 15033958496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 9298154428528259072156)) (node (node (lf 50031738724379) (lf 3309923) (lf 50031738724379) (lf 50031738724379)) (lf 3959873587) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 106113677893785) (lf 14227767303) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184537) (lf 132506252353741) (lf 68727060930667))) (node (node (node (lf 9961593105864873607174) (lf 16711884985) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 22542605918217) (lf 126455112319016) (lf 22542605918217) (lf 22542605918217)) (lf 1597507) (lf 423388948615282762)) (node (node (lf 47832447000599) (lf 3162395) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 138551887888456) (lf 11879686309) (lf 11879686309)) (lf 8486466154191170060422) (lf 123710025195735)) (node (node (lf 981886983952629915) (lf 11275378728) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916265447589) (lf 14027432139) (lf 131407277777095)) (node (node (lf 3422904355) (lf 2031623) (lf 3422904355) (lf 3422904355)) (lf 12819325083) (lf 102157552558725185994768402) (lf 132507057873125))))))
set_option maxRecDepth 524288 in
private def p2473823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19845048659146228a44df8973012a17e400488c91196236c02e81d319322824514820d010602044e18c9b142a0e241c280e30806048444b8bf514923276233841f08bd326e1d980ff026932661e98a1c992f19443238a210952289264ac73b19271f743aa48cd92d623325bccb7900fd324644b8a48991f03fc3154c8d8b962152644c20d191221fc5224c8b8fa21f342b8854c9913028c04f82b310f62912643c8310eed32161eb82b2990703341bb4bf781a22fda640c2410eed31fe3d1878698fb236c02e4c7b8bda31e6068860896e7232c5b94c7789ba189a63ac0d106ed31ce254875498e30ae416086810cfe057c0b2854b0a8a2dc25bdc11516f525064b48940886b12542c084cc886710d4034843298df08141cf838898db0f0c635c265056110ae216842a98d3162c2c3876698cf2114134878898cb0f0c1d14c4389f2310a631c58d098d318627b8c5f0f0e19044228843023a024a62fc01b09ee1e1c3c6884504dd3176598864d162d316e3288663162931662c684cc826f0ed4021813698af221c62ac6e71659314e1ed81e502b131462148386989f13bc3c34c4d8c9218f2625c2251893096c1574c478e0a3116276863e9887210c3c34c3f8fb61d9a61bc72b02b130d6372871c985f130c3104be988ea0e1a5eac241074d2f0e5e189b517aa0eb407a802500462fa44c688b1137230bc4c28c1d186d30be1d78c3497d30eb45f48979185e266461f8882985f0eb45f48979181f19544414bd5936a2f0c1d68981185e263445d89a110f60eb45f4897901ea25cc4b7801f17aa2f4c6074c2f97d225e44418655187e2662608c767114a18625e1c9b5178630446218be912f2263445c89b1187e009c0108883185e2f4e3d5879f17a52f0e5e189b498872fa44bc83df1319310626e86ed0c4d303e028815701d2303c4ca4c3f8cc22ff44ca4c3d839e05625f4cbe9136930ee3a08c2389ba1dd25f7c02700462fba5ffc41507092fa65f480ff130a03d45ff8131184530e620483f4986f26241ac840906f5308e611898d117622c445c89a1137226c437687210e3a172c35589910cba2652611c3ad1106308c4c083b5186b2f544be4c23875a220c4b7802700422fd45d7832b1846263445d88b908ce26844d88385040a09c43cf8c2e97ff2fa407f80f517fd30464d08c03917626325ffc98517fe21fc4c688b1183a26e44c48c1113022f745d7824118052ffe4c2898d11620f1c4dc8c1d131230444c08bff110530460128baa97ff0f1c012802117ba2ebc2338241070a0a645ff4be9933203d45e18be90c9a191c4d08995131a303e013802318212fa64c683ad004e008431e888309a2303c3cf87b712fa0ecc1da898517d22602619c49309f92f0e4cc802700462f0c3268647134226544c68c1191622fbc4dc4bc3933203d40138023131a22ec45889a11372304445c89b11176268401380210c7a13445e189911863172c2874bc3973618f42da84d109e22f0c4d44c2f979e264260ac3c11105301e408806e9787209c5e18985180e1dea5e1c3c71786220c1208c14985b072c195845e985709041464c2989861d9a613c827184b1ce43ba4c23848209943db87ad135226444d284dd18431ce43bc4c1f8e72209c3bb4c1d889a0e9260dc2650f1130662788786982f0cac0494c15804a00843db8bfe98271bfc31d4c07976213c44d4824d12fa301c1ee888298232fbc4ca4c0f8a262642606c023004204da605c8310ef9302625f8618980f09045d68c0691ff25a447f4c0793521edc126897c980b1edc5e6490192d62402601c3c7089a262445c8467136200940108bab13022ebc1c28bff004a099411989a9134a1fb45d14c01897a154424c4bff851a25f25fec02700462fda5fdc2330f5e1da25fcc4c500dd2fde2f6860a97eb0f041d24bf3897218625f8c81700dd2fbe355860e97db081c16c4beb8c8e220a5f4c3c712de2ebc5ee832b04e22f9e1028be588ce0e125f1c265074d2ece013802317652f863238bdf8f26220a5eec3bb07492f6e385864097b320843c4442b885601ba5ebc3bd074d2f563d687a117a726944d48bd18e72009c0128758979f172c28b4bcd87ae220a5e5c3cf082a2f261198384978f1a7444c4bc58e721d6248bc967122d2f0e4b9896f078e0ea422a845301252f06012802306f12efe2788bb0977b13445d84bbb898615025dcc4f10f1924f64b3893c976f130c3b64bb58c4e13443c64bb38bde182a5d8c6450c792ebe1e083a6975b13c43cf878c97570d64204837497530d5c5d3c3af06f12e96254875897471ce43ab4ba1898a18541c58427173f10940374b9d8bde21e25cdc6470c752e6618782c2972f25044b48932972b1dac3b4858f102601ba5c9c76b0ed2163c2634b8b8b6e2e2a5c8c73b0fba1f325c7c25f0f421e325c6c73b0fca1f2a5c5c32f01252e26083810516d52e1e52e80d1152d2e160628608970703fc1c94b818952181a5bfc24d07212df63b687670f5a08da406c009043620325bdc6530c792de64748b7780ba233e46788dc96eb208c3bb4b73919200225b8c009101b0174464896911b5202e406880b00dd2dbe278863896db157424c4b6b84a609545b4c00900fe23344b588e896cf23a403f4b65822a18f25b1c2650f192d86071861c96bf08941c44b5d81d218725adc2330ed5) (q (ReplayFast.packedGroup 6 0x20de118876880ff36c441b807f11d225ac46e8dad0fd61fa402e4db789821dba401c801100601ba473c8e700fd36d617e82d89b3b36745874db38a2a145c24084b09b631ac46d7c411113136b644b88950822103c357805c9b57033420883769b5306441bb48e380ba25644714da78dea36962fa86269b471f7c44b4da18d3a2c0a6cfc35701fe0ec41ca4d9d917222c445d8b0d16222c14447888d1b372c0c6cb8b0a9b331ce458348cd919a00226cbc69d1a0d233e19e805d119e248a49ac96712690c4e1898311072136563ee8b0a9b2702fc0cb80f09b23081c11e4d8f809605426c6c4d10f0d362e025866902b1362634e88949b0f03fc52b4d858cd2220a6c1c2530e8a1dda6c0c5db0e6d35fe2c2881c9afb08341594d7b8f6e220a6bbc4d11aed35e60e787209aef16f429c4d7590e61dda6b9cd4b161535c63db8cde9adf22ec5824d6d89e618e26b5c55f093135a62fa8b02980f13043b3481b9026301a40cc81900da206a49cc9691271359e3ab875d0e7a12b26b2c2650745358e1af844307e9358613583aa9abf13bc3c6445d838e072c5cd445b88ba023422d4d5d90ea1dd26adc4fb0b5216dc4384d5988b22e2a368c6d50da601ba367c6cf0da201ba6abc6eb0e4235562cc86269aa711c423383a29a9f0f3408a8d4f02b23546294863c9a9f06740f581bf0c7535360e5845e9a97172c4118d498fbe21526a3c389070a068c0774d4588aa04441d24b93972600bc3b54d43844e1da260bc03f182d3506015802f0c3934fe2f78b809a6f1e943b74d2d86b20d5c5524d278c8e186a690ca010125347e39c873b168d239e4b488e69a3312542b24d17965a19745784d09805600bc30f4d0586b20dd2030ccb100c133e61ab8b8280c301846614cc98fca225264cc7db112901860308a39104e018451c8c991992288426e8d271a5a1dd2664cc9900c228e45248d1919922eec51a87390fda33e467a849b0ea933e60308c25147133d6052809f09a213746824cc980c228e468c865d1442326426e861114921a5c43d8d1f0e72225461f8a34977719745dd40619a6e349c51e80610f261e643cf8a351482288439d87dd19921b146398a2499931f7452489c38d2e2252030ccc1147a01844e186971492341c52049c39932349c052809f0d2e1afc3628a31144a17b44568a410dda189c66c84d11991018643d8cc100c6018467a881d0106017c042884f0f0e270c370861119f1270e64c86231386021433184fb092633e63b3841f146933d64568c991a4e1b14512887b0bda1afc5188083010a213c3768d170f0d32665228cb119322914514805f00c6191c32686e099331a5c6938a49193228444478cfd1431326669f8a4519ea28a431d8d210d2e342430e8639142a29242688c9911060e2467c8763146934fe5228d1980be018c68c86e09a43291468c8a49145229146938cf500be018c34b86e10c8e18e450e8647078e22e452088831a7e28e45208d211a5b1d046964d3f8f2634c451a4d3d8c8a2dba69dc7411062336a69cc0e3070d34de4458d269a6b006427b811f0c8134ce3f68c729a631fb444a4d2f8952183a696c88b147934ae1ed847c9a4f349c5224d2984320de2693ccb100be018c68d86dc9a4b029405187db0fca21c441f8a3c9a47223451e4d2189a228e468fc8270ee934763c987889a37291468cc8bb1439345e268862697771eac052809f1775345626e85cb0a19344e3ca8c289a2308cc3cb876a9a1f1e5c3b348eb91d601fa686c7910ecd23b603f88ed12ca242c0ea4d0b8bea18a2684c081138603a4071811e9a0f1f7c44a4d058a722882681c4bd0ece1dfc24c4d018142027c1ec866119ed33fe2fa8cca99fb102444c4cfb8806226267cc8950fda29043d98799141a28e439c88da99ef03a40ad4cf5810a0204392868b0e2133ce4418cf1878e2312677c3cd02b133b641187410ee933a60628ce899d7038c1c54c4d822a3132674c49b0c39339e13d885699cb1f6c3aa4ce3814a027c670c4f10f3e194429f4cdf8ca2220a66ec0d106f1336e126877699b3172c38d4cd7822a33561e2815899a703143064cd183121c72667c5ed18ed333610c8bc4999703fc3144cc98a7e2882663c5ed0c0d3246268853a883f28f420f873b198a29046488756998b1cec3ee8756992328f43f28c9099872904660c8b9143932fe2f68608997b172c65dc82510a932e60e88720996f09ac3c74cb584d61e32659c73b0ead32c64588a1c995f20c43ba4cad8bda1aac3044cab91722902654c35f0725329e1e08384994b172c42e4ca3894e1d5264fc49f09aa144a64dc5f716e5325e5188c898d56225220fc41f148925de3f2889691b709343bc48cb8be217cc5b8441f947a1cec20f87550fca1f7452488ad148123260628388883f322450682191422084410b820d147a1cec4df8973012a017c4bb8c971452107c510865d0cc619a45128a31141212ac25185ed19361824356805d11b6232c4648009014e03bc1c483c1142a0d8c43c4c9b937e25cc04a80c9019e2dc2648c8ad1491107e6448a0d095228943308a090086127c2538c970ea608645088211042e083451e873b1936324450a8c99193e0e14524841f143232861af8878993f225c64ec40307093246330808113860f041c4838501c6100c0908bf51922020c0408c9c9937) (ReplayFast.packedGroup 6 0x399643c867f0d02393c3a1856b0b2e057c2a78e63928231f2730c7930f4a39542e58b489c6717b471988789cbf182c1bc8e5d893608343b54e5b8d32182272cc443075e395e1268e1a9cab1e4c3d58af69ca70ebc5bf4e5188860e4a727c74110f139362db84fa9c97332c55c4e498f261e1a71dc00916e624fc47784e519b21a7c34d8e3b042a31f2723c4bd093139162d485e29c870ce442d4e41888e11145bc4e3f82ca2dc271ec8f311bd38ee1ac869f0d3631f4202837b1a0a02a41da80d69c73172c28a4e37813a02643904e35945a0054008801312b138ce3138e2b0e3538c62578e2f801224da715c48b0b32182430380cb0a0e15cc7154e2d86b221e2715c4af126624e45b9874509c938a60ea8e2791aa242a4a2c1d50a9e25144854e25807216742728009127d388e3548e218956181a70fce1f16461bd458a4e1f8dce1bb45894e1d98ae2ce270dc35f0721386630e84930c79385e59c869d165938562d585b50a7d384e4da8b3913fe290c5aa8a670e3a1c6c0e981d11c2317242e18b789c1f14ac29788709c1b03ac21383869c1703fc3164e09956e1f945594e07837e07a2702c81b00de380e262876c9c030ca4196820a9bff09a43c74dfd8f4e1d9a6fdc79b0f0d37e62da85b1093137de020803d0c7937d65328a611a9629526f9c5ab0bd1321e3a08c869be32cd434e8b289bdf110c5534ded90461f2a6f5cd1f1bd31f943aa4de78e761d526eacdd5169e1f945a04de58b96378e02185148e1f0234389470d8e1e023c3864de18116021c3894ddf839204826eec4bf0a71376e25a85389bb3027c0284dd78c3a186c2c686dd0342056c29980509bab1f7c3f68b3e9a9f28146a787ed1ba72cc434e8b249ba3296c07f8aae98c72c4c34e8b1493a3274463188949b9f373436e86189b9b18740d286189b23046c1d24d4f940a318e44b8409152e1a7454a49f5802e27d2502ccfd112a1fb454c4a0180d605ea4fec041007e1e3a4eac20713a927e610c8baa93eb038c4f8c389070e0c1411c49ed899218624e8c9d1112927a632e89e58f3e220a4f0c65f110604546a78bb102ae147c30e45618ac212624eec65d13b31eac44149d585f208da4e8cac90d3a2b1a4e6c217174500764d9801c9393266c4ec4997932e27524e3c98f13a127064c389cc937726ec4e449af9346271a4cfc9b7138125be4d7896e92d7264c4b54969930625a24b3c97b12cd25964d5896492bf269c4af495d92fe25724adc98b12b525664cf895892a725d44a9403b805200ea018c971006124c600f8930812f00b46c84093863a318a028c02900a10136014804c809f00a40274047812e011a022c0970089012604b8048808f00cc023404580660112024c0330091005600a80928027004c04940118022024a00ec9fd003927664f2801c93ab278400e49d193b200724e6c9d100392726502801c938f27b400e49c1940200724b7c9f9003925ae4ee801c92d3273400e4967938e00724b2c9f50039257e4f8801c92bb272400e495b93aa00724acc9e90039254e4e0801c8113022400e4087810e0072020c041003900fe01f801c807700ec00e403180620072498c96f0039022e045801c807b00f400e405d92620172004c9310011234e4ac88d291ab259446a494592ca25124a7c967129d23464b388d09253259c494490f92ce243a47dc96711f523ce4b388f291b3259c46c495192d6254a48dc96b123524364b5890c91e325ac478474b92d21d2a470c96911c124664b48918922725a448948f792d223da3a5c95b0e95253e4ae874a91cb257c3a545ff92a217fa470c94f0bfd0176472805c91bf237c02e48d591c20172004c8d50011234e469800891a323440044ba1805e2e82630c01518c1317e00a8c5e971300d45c44b6b806e2daa6adc0411ab534d600a8d349b97208c61d4c0b8e82302a6acc0411ab1357e3ca8d5e9b170f846c54d45878a351219fc09b067d075604c81d483af02640eb40d78046035a19ec09b067908860128220843b009410e421f804a087a084c0350211095e01b825684b300dc12c44e38072138a272c03909c912be01384ae895b009c25644b1804e12c22e6c09d0b99011e0108046808b008402245cf813a173a024c0210091035601180d49b931eac66f4d9185f236426e2c3d317fd318e0518dc4986701046194c59805e318a2f5c02f18b117a605285e88a07010428144fb808213ea27fc04109fd1406020850089fb010427e44cb805e132a028c03b00a1179e05285ea8bc702942f145e5814a179a1aac0a50bc903b601580ec81df00ac07740f1805603c21a8c0a306a10d3e051834e83cf028c1aa40a18142079a026c03b009907b605081ec809f00ec0274b9985c62e620f4c0a103d12e2e0208b8a823f00f408f4121807a0482092c03d0249048e01e812284eb00fc13a426f807e09ba093c03d024d131e01784c681e700ac079435381460d4a11fc02d047d07ae05081ea84e700fc1394277807e09da138c03f04e1133601784cc899300bc26444cf805e133a11ec02d047908e60168238847700b411d4237805a08da6c9c02b1b2534662c08d18886b00bc21a4dc78f5a220a6e2c2f706a5370e036843a9b83012c0ac4dbf8ba214e26dec4f90f1d36ee3c68241072136e6249878c9b5b0a5c29d48e98096056a46ec4c10ed5))) (q (ReplayFast.packedGroup 6 0x38ee5df84f11a7a19140e4811b0e2216ac2dc8ddb196e267a121cb55076a39ac6418a4313fe26d41ac8b1f0bea18a443c862701f203f42458f6100fa0ce471d820f04860a227b0cb55076a04a452189ff136a384c708869b0e4231f40958f6116e53e364438b589f171864783849b199a2d0a0c6c5cb19b2063439049578afa255a668c359080e36a466883769f13171c3f088549f0f057c3404f8586b20dec06b800502ca153c3434f83910a2d42289c0430a253e060e280c29eff384474f4f7d84321ce46744f7b9d4a15e438d4f7984da1e3a7bbc48b0c4d3dd613383a29ee7065c05f80ec8b8b2ddc0ea85c50e413dc670e8b589edf08645a24f6d807200cc71c89da9b530d646d44f6b95723a0c58e4f698f2a30627b3c4431d022ac26d4c4071b513d960ea8e110e41246e5b3891b05893d8e16283f89ec3083c1bc4c8386b2101c6414f5f813a02643914f5d91662ba27adc40b112e0b9c1f94f599076360a721c82f1c853d5e223844516cd3d561e38a88939b1fe44e64f5386be39427a8ca110022005400989689e9f06b40ea4f4d9c362a224a2c12b0e3915ce247871d0e3607542cb89070ae61d245b945738c0e1c7438d8573128936863558da09e97385c67e4f4994be2acc58b8af51da62cf27a3c69d19f93d162a7894700ba26f400441b19dce2c3a058c1b1016205a27a1cb671e8316fc79fc4d90a293cf60d98efc9e7702ac05783f710f20c5c7884f39945e268479bc359081233f444b857d1cd61adc79ac18707e93cce1ac840919fa225c2be8e6b1b561ade35b88d512a93cc63308f131c6e25e446f88d511e624147934d218ce62aec4da89ff14862ba453388df11aa23cc4828d211e4e2c7a690ca451d0639b4385870908a63482797c013133d3c5e55d8f1714cd04d66d88359081233f444b86af1cd63cb45e08d0506ee0fd41f9820f015638dc5bb88df11c604d2796ccfd0d2e0d6420486ed17823cac5138d27018a0dda795cdb11e493ca63398359081233f444b86af1cd6290c7958f28826b3bf44a588f3123e04d2795c9b51e493ca65e08d0506ee0fd41f98b7718fa235410780ab1dfa252c48c88f5026b01e403d81b10356035c16287df0e4204d402185ce9e4f3c0406b816906f606c4107862d0c5212244684f258de60d642048cfd0d5e3bf41fa4e3d9c7a035a73bc6af1ced355e47c890916ce07546ab4f2391162a0205ac62d0c4e02d40844f2186f6035c78fc0a90bf218a26abc7211aae16642fc81090c593c264188b4a850f0ed458784431576299c78b8445088e10f41ac840919fa36c444b86970d5e0ed45338a4313fe26d458782870cbe2bf478d88f116ee3c2478ec21506f53c6e4848b6703aa3c662df8720850f0ed45338a4313fe26d41d68e6d163e0a1c10c87f906f62ddc46a890916ce23d40ea80d70bf2355a143cb0f148627fc4da8b431e1a3c1c062861915fa0dec24d8215050e2ddc28b85bf16cd3c5e37186ed1d062c7a78acaab15b22c1c5808aed078e3722789c6470cc22962788c7c705893c3e261876e9e1733f46d886970d5e3c2a786c61b161d3c2e5218359178239ac46a88f508120ddc0628b7713f211142238b0f13fe2d0c5b386f10c36187c24d84c315fa16fc78480c700863c14269850e9e132c3c06b8a67015e02a43248629163d3c1e26186189e0b34147358f03841e2dc2780c5f9016218a277fc4bd0c313bf61ac8e6b06ee2354055890502d13bee4458b508bff000c00385fe9df307546ab4ef186b210247578e6b19fa0fd43598ef111fe31f277bc88b16693bd6069837a9de719547404ef186b23abc1bb80cb02d13bbe2f980cb0c113bb637d86269dd71fe43fb8b709dd30b141fb4ee78d5633f2250c8e709422d9a772ce110e353b8e54e8825153d3b863cd8c18894331f425088cc9dbf1cfc39e88cc9dbb1bb47594edb966e209459a4ed99c9213dc5c94ed78f26395c5a64ed584120b5a769c1151d9d3b46766826b0c821c247564ec986b22ddc46684051d913b3e32984f10c793b3613584f91d593b2e254860710e62e92250c5f10942181a764c0b107e93b1e24d876c9d8b12a43ae4ec3904e2b8a760cae11d1e1e944138ae69d7f2d044128b3e9d7b2b944128ae69d770f7c1e38a4e9d7338dc714871c9d6f215c42a83391c213ad62f8874710f13ace2f686289d6303fc5254eaf86b2101c06983769d5b0054008803e9d571f342b887d09203240448d82c507ee02ac0b44ea991162d4a753c8090ed93a9602185169d471e443b44ea18fde172442a4e9f83aa1c7a74ec2190eb9255e02e89570d713a6e41f87869d331e4c3d28e979666209c59b4e958d5a1aa45bb4e6b86b239aa302c37910e618143ac4335841e085446542f5891e31c43a485450a921f144668b7318fa2d9c2028215066a0bd22b5c48f0e761cfc46680091212251c0ea871f0ad6165c2a74e938be217cc5b94e918d5239da747cae10f262b8a746c11502a93a2e2fe88d09d131f7465e4a37946e27cc5bc4e87843233a2742c5070e3533a63ac8ce906f13a0e3248e81822a18ea73fc7471cfb17ec43c4e7b8c92186273cc69b1cef171438d4e75841a1da2739cd3d177e30642dc81c90e2139c63b58767060e08da737cc690bc539b608a83a49cd7101410a83749cd317f42fd816316d1399e5a785cb15f1) (q (ReplayFast.packedGroup 6 0x216a763c0f506b20de468280c50152101c0a980d7039e23d438f869b11a92ed6373879f177e2b6c2fa8bb493c3198437388b1079a220c76389e11bb22b5c2e5885b10aa35e40628f1706f20a044428ae5190e1f747474f17843209ec747877b09ba13445b28ada93c319841e68883143a27a44f087ab15c62b6c57085f51e171ce443c4d799af2056a480c1b1115a22c40948a1d009a3b2456e86e715ce286c1da8e6b19060d645e089011f222b5a480c3b506b21974480879f0f563c5c571490195ce24043ed8f0a9e2f3df4570490190aa16f42a0849b09862402785cc2915c208646628d209d9322b44588ae71d8f209469049578e4239e4455c1d116f117162d485e480b71b9c56e405983620d6402c888715d622e402d8a690cc20f7c2e28abd075e0e4c1c880f5049a2d344f488831bb23b5c0ab8f8f168917165ab89b9148e19cc300835903123b2476388ab0b8a3be457f85cb19b221544ab84071e693be64dc8a030c0214144f489dd169a2d1439c8c271d42307c43c875909020a0412384ad10b624cc2e1893916e617e42714ec9831219845ab89b9148e19cc30083591cd63b247638aff0b96336442a8da912ad016e5ab8a47140619cc3008359076a320c7358ec700b62af41c9839101ea03fc07d824d16422d345cd8bbf0dc62bfc77c8cd880b72d5c4dc8a470c020f1c13f86470cba2c8402d8afe84ff0ed4441827f0d2e3b2457f80430b96336428a86e30dda134431c8b209d9327a44ee8b4d1efa2d1213fc3b50c361864062849b06f208645a287ab04fe2bfa763ce3b16ad3a5645c8aea9c77209475449019d3a2b8202dc6ed0b9633644ab885480b306c421e84470886111448083ad076a221c5758abd14d222e45ab805900b6062637186ed1c75016e2e283b514d219841d6835900b6101c1bd80c50322062430e871f0936172c57f89e913ba2d344a8cbc5168917161d6828504323b1c42d405b875a22ac1da8a690cc226e45238a0306b2016c2e248ab8676216c42b85cb0fe22bfc4ee8b448b8b0ed4534866115d626e45238a03075a38447bf885b0e3e24241998285039e2ddc23e8ea108062d141bd89dd018a37640ad405b8ce6180434b8ec90c36031462a40599372291c50186730c0222ac41688270b8a3d5c5a6805900b625444f486b919b22bfa62ac359080a3c72480c1b10886221c5758abd117215cc5ab89010dc61bb45908c551d0629a2480caeb148e280c735835917821114223843d0ce6180474a85c51df2240420383771a0a062410c871f1d8f2d142e58ec6920339ac1ac8bc11c223dfc75b885b0e3e242419981cf16ee11f43f0840306ee341410789009df339ac1ac8bc11b523b264ab8eb68b8b291c5018445088e20b44138f5711ce2d3448389e915fe06342e24e95948e280c73583591782111422386011906384474a8eb712ae1c6a763c9dd15fd3a565238a03088a111c708882d104e3d5c5a68b7713d23dec57f4e658cba3c1a71dcef3164134864428ae498af191c5cd8639023623da62ac129117222c42b98b57157a2c843238b9b0c72220c08d84d111ee1b1c076861d0a3a379457f48f78c8e349c30c8f7301da124c34a806b111616bc2b24573878e090e4588abc8363090c0d88b0f1dce2ce20d8c24303623d2a143c7ff0ecd06c6542824303620ebc59c83b51e2e18041d6840906b233f46d886af050e3d6c69083f4850f090c54281b11672180414341b1967206c459c8a850ae63d1c59645739b6218047858f2884872ce41218a8516b223dc1da8c57161e27fc4da8359110e2cb42f7869910f2389c33f86811dde058c2b948f784862c3c52189ff136a2d6454283591d5e3e3462a8b2d0bde1a6443c867f0d0205940b182f51f05128637886f31d5e39ac1ac8443072209141248b671d2a3bbc25045118c1e182c354833484873dc4121427f8b963a92121c3591f1a2a145ac8b2d048609fc5a58e5915762ba44598a6716b22d5441385111c9e3e0a288c8730bea1dd458f84d1189909fe7ae824314ce2a141ac88c716aa23dc58f86491cca38ec6ec8afd0b96394455d844307220e4c07a863b0c7a13442da8711037e054c0628379041a086413d827f1686217428887db1d8d394632483c5022a39447364e658c922a141d683af157604547698e6d1bb2394623681589c773b3c7698e5091ef23dc5964e278d3e3e1a709cb7718fa2d9c5b9882d0a8e1692668cb510e762d0a47bc3590bea21e43b88a67148627fc52289b7136a18a4313848b19a20ebc7138e1315fa172c73c818d09b21c840d681d5120e242447b88e7021211140018ec89c27197c7094e278d2e3e1c34b86d105c235d2709cf071686221410c8cc516a133462fa86270c5239ac6688d750d362ddc484893b1c2613942e58f4f0e41384e03d8ef89aeb1c7438d81ad03aa17247134243965a2a1457488b3048635d45a54bbd977a1dd26bac359076a320c7358b55104e38ec0948a43136a3e4457e86451f161a5c709871b049635d47324e3b96aa290c4ff89b5163e17d4314887901f203f43a287431ec22dcc19c8c7d0b92216a121cb55150a0ed47358a45025201346418b2d148626d430083590ee2090c71d8f9115f938ee5df8e3b1ca303d47288aba9f230ed430080430b9639e4752871b11be126c34b89350c3e36cc7c7c0c51a51) (ReplayFast.packedGroup 6 0x4d65d58f3d1cb1000602c889303620004462860108120d6425882f51e8e294c67e86610d2e04d430d83ad018a0dec10c88830f4a2b8217ac447088a37bc4c68a1b13ae294c33083cd11061e943cc87b115c22b8c56b8739127a239c17a493d9076136c3ba44b18c020ed42588f47026912c62588f4715b91446261861c8963275c50d898d076a10241ac84b106ee27e467e80c515c21a5c4ee8d2715ae144456d48f78bee189a288ccfd0d5e010c2228447176a3d0a258ca1d131e10241ac887f10fa0ddc5d589f9018a0834570861b0d8e2e5219ac88b15c900060d880590812224c1ac88b900021b8c37383351c3e28b459586470962144452d88831d06375c55780c50ae70ebc1bb44b18dce28ac4f3899d0de20ed46d885731e490cd637388b90962258447b8335075e3cb219acebb066a33f238bc0030156315416243358dda3c4c371896d127a1bc4379840906b21a5c35786b10e2e186c062833506ee0dec142885a866b1024417882716ce220c44b87f50fda0cd45bb48f78dda1b9c37189b1147e23dc1d78f2a92c31bb478986e308863aec4b6896119f9273e4458b1a937b0cec3fa8856930b008c012837a92db27144e78e8313c52586221843d0dda1ac4371893d0de238ec7ab493d940e284c7418a2691ef3dac53244b18dce0ed479684b119f91c6604d885a8963110c1da81290dda1bc437186970d5e1c6460684b111ee273c62b89e291ef2ed47ab44b19426315c51341899736349c05e88f68003016420481b106b20fac00084b10312144467e8db113a2353c357869d0fea26745158a5b18fa23fc49e83f5016225846778aae92c3198434e89dd1106376457887931ca22c9c63184dd0c5924f6357869d145626745bb890913ce111c2228f648ae70fac67e8db113a21abc34e87f5133a28ac720451187be3d1c52d41898362016400088b9031112c62048359076a36c41bb8bc119fa031406386970d5e1a7469389e71456318c78285f71eee21e20c4cf47165500060d888b90c0201642048673031233f46d888970d2e1abc4b087f50fda3a44288803912da26f40008033138a27bc46f86611e0e24d44ed84b11861144620488970fda1fd43ef8cfd0d5e1a5c6d886730c020d64288813507ea0fcc1d78f310c3603141bd802504fa0a141078573104e1dec3bb885b0e8602742e185cb11be24f44688f0109c515ce34b861b018a0dec10780250ce61804441857310b6027446f88d511e6241479389848ae720bc162891f11c615ae4458a3a8a23102444b87f50fbe33f434b86af1b620d6421e8447088611142888f130ad6186c70880c506ee0dec142885b105a209c2b94511888a110c223840906b2355c30d80c506ee0dec01282851c22216c41688270a21384604e8e109aaf198471b8d5712f22dda748c601075a3aec221813492c30d644d88a3f14ca19841ef861b018a31541bb837b11c609f410c896116821fec64388830f262d2272cc3f7041e0b1271dc6970d5e186c2b580c518aa2dda4c2c5cb1cc23d222b9cf131106102467e8db1112e1abc3fa87ed0ad628dc3c98a5f156639b458b456b930a266473689788a2338dc6d8840906b23d5c47886010a22086479045118a22222c59f451191061e4c250c88b168d0cd64d2879313510bd62048cfd1b62225c35787f918f9062633981b11172180402c840906b20ed46d88bab17820ddc7358cfd026a225c10780c5018e1a5c3578447088a349c71b8efd18fa0fdc48c8f11058a21e43ef89fb163a17dc78240598362016454388b114e101660d8805905ea2c4457589b914060d6445c8b5703122cbc37385ef0d32144443c8a691c4e19fc3408cd907be05940b18aff0ad62d147198dc91641062645c8b571372291c5018e3b0dc61bb4590857315fe172c19a8a6903122af41d784a0866b0d641da80d119063a9409b8379094a1c6419a8c788ae722e45ab86510c7213442788b4d104e309c3bd8b45049a15cc6e44e3b9372291c50183590a2229a41ef8e3b1cb2376457f85cb19b23a4442d87210d5a0ce419d81cf16ee3c6c22381ad1d662c8432a8159022a33bc55e4e5987be0d643348f17169a396455e89d9168a309c39c84d110f217b45b28b209e2f0f7c4f24ef98482307a76bc5ed0c4d14464dc8a4714060d641da80d119060de410682190a222d1424d876d0ed61f6c3d5879315fe2d342e58ec7904e21526bcc79f18313486756811707490bd6458888706b22b6456e898d1436275c37385ef0d3221e4713867f0d0205940b182f51a4133be1d7839293cb19a44f24c3d822a19546774bd99c362a9a480c5cb10b509fe3288b6e80b301644808aeb00b2240459786e7036222e45ab827f14d219841ef8bd91bb22bfc2e58c3d164239444418abd08860ebc76b8f6f1af130f62fa86290e4203d461e4d7994d20d641bc80c51af12f660d8805912022cbc13f8a6907be198445c8b5706b227a45a689dd168a086439c88271df233a213fc8b916ae1b9c4dc8a4706b20ed46418e6b04fe3e4457f427f876a0d6413f84430726396407a80ff169a2efc590427f8cba22e45ab857304fd2ed61da8c8313c339ac5bb49018362240430088b1115a2b9c1ac8add131a286c52986e70cc227846f78aa7075e0e4c1c88e591cd603d41208ae3176a376456b85cb1d8e086413d8e8f17b2)))) (q (q (ReplayFast.packedGroup 6 0x2c7c5a18a6715763ca40f2811500a23a3460980c5165a0dec350820d176e2c3a786c18706b210244c28bab06ee083c5218e6b96ee31f446a894b123223d4162807900fa0ce472183151dfa173414786a100863d2a72cc43d088639641d683b5163e2aec7368a669cb31114204835917820ddc73580c519fa225c52186971b521fcc3ef81350d423c3247eca1116aa10241ac8f49076a0ebc4da89ff148623f467e889713060fcc1fa87f30fbe061c5bb8c7d16a223e47a681098bea058c0b2887902120804317848b16e523f622284471e920ed452189ff136a0ebc20483591ece2c3c2f68cfd112e260c7b786b50d661f7c41688d511c6241447e891f1cb21a847b8837a9cb317b40658e589ee30d641078285058a216c1fb8599016218ba7b7ccfd13063dae35a86b31c813d9e7a483b5148627fc4da840906b218047b08b2d19fa225c4c186a50d4e1f6c3f68f6518fa23545a1882d123223d47b3837b01ae000c79d4f67841a0a143b6885b0986170457e4f658d4a1a9c7204f61912e1f7c77d4f4988120d645e083771cd63d247a78cfd07ea290c58786b50d66180c3508c7d0c5223fc0584f4f9e9e33f47aac6a1161d3d3e2228e6b06b22f042048cfd112e290c58786b50d661f7c09a4f4d91162cb27a4c40906b20ddc0628f489e9705940af80d69e93353c67e4f43811e0482746c3c51d193cd645d8f349e7b147479cc49309913cc67218b6683af1aec30d413781a20ed475781d7026d284650880471e623cd64578aea9e632844796c8bb008d331610c8cc49e571c1c3828eac8e330314305409d813a1c625f8c81517e13ca61da83af14ce2aec793c1e50c9e335a19fc291051a0c4419f4f2580ba253277ac359080e3bd2791c4ab0fde3a72790ce81154d3a463278e80942328440234dd78cae1aec7834b6f8c962dba508cb59116a2ba2023c0011bae011c45c8a8c939713743ba88730c4d26063cc8882808f375c74888930002283c4e58981152e29ac4628a9f008e1b8c37986f10dda2a4c5088a8f0b96390c78ec8e71e213c6e43d87669e23260c7828c7d0d5e1fcc44a4f058d623b9620688989423194431c84d109e22a6c4138c270ef62a641268f551b91011e7488893118a000454f8dd7152e29ac02385cb1dca21543ef8a109dcb2a7c54b8047104a28465088a9c9a43172c66c8e770e421ac44554a1199b21a744458a949307102c46bc7f5112d011e50789cb13022a3c4c18d21137a3c14544835f1dca2a6c728824d19ce1dec3bb8a111c360e6454c848b076637245498107020a138446988cd1222235c5b38221008e0ce41454ee586be3b941d683df14220e4c526824101fe2eb45494f05930634841e38ee51536339c54c89dd13b62a4452686ab0e3a04ac6e48a9282573acc0958cbe99cf307c3f68ce717453b963cf89e915221aac44a8a050fb637243b38a930936331a690c821104e2a6c3cf8d790f121e1c549824109a228444f48ed7152128461d683c71e99260e50789cb130210f42238443088a2a241e38983137a284435886ab1d6e2a443f689dd1531284644c840d1dc9260e50889831042209c54d879f0f121e1c135826d09d613bc690803e928b32fc4a28eb29dd31e9c6144ebb8fd6225a748c0011546375c4588a8c9cb304243144e518e8a091c3bb4e3b8c32384e24a85810991375e0008aa09aaf13543134d4f8d2e186a677c4dd0a1931d646c88de98c7126c62bc5ef0c0d315626a88f69863130c516c6450c3106c6324861a816b1b1430d40018362000405a896d91722b7a05ac0010362016459d8a7b166e02d44b68a2c981b222c5914a2d960a102467e88970d421f7c77b8b2294270804788496d92da1b8c50983b5075e29745588e831c3e10244f04a1392da18042048f390ceb33f41ac867507e925b63008409145e26844f5835919fa225c7ad83f507e61f6c3f987df0fda061c35b88df11c601745988c7d02ca19e4479891f128e21e410082c516e601f43a18b330f261da41068bab076a3e1205ac1b1000201644628b37167629ec2218ab1078e25b458280b511f6297437184431562102451789a113d633f444b86b30d6a1fd47208ef30df62c5247dc40906b20bd205ac0010362016459d8359081229ec58289eb134228bc17a8a5d08862ac4222844719fa225c35086b30d6a1fd43ef87ed11be390459888fb105a04d44ed8dd915e6170405a885b162a0a1408a865506f603140ab40b589b202d24edc66913b104d6471891f08120d6409a496d8362000402c8b37167629ec4b689db19f9279e3f9885493b71b8c20489db14ba19847b38e1f13c3225c3ef8ef693b728bc4d089eb076a276c37c86a70d4a27847ab49db876a180451789a11e6525b60d8860100020164462844315620f1c2228b371676102453d8a2f134227ac1ac8cfd112e1fcc3fa87df0fda2cd459889dd1bb22bcc2588a5d0cc2220c74c87931666222c5918e510d4e2c547208c7d09b2170449e89190b4a1d1433d8ee889631114223840906b20ed45da8dab17560ddc7ab86b711be083c06385c111a2134c709405991622b7a000c00100b206c42588a83117229c2258cf4714f2102444b87df1e45000602c81b1000225b445c84b092db102467e88970d56368458687df11162c2a4b0c7690eda1eac26344b19dce2b6217ac3b518e9) (q (ReplayFast.packedGroup 6 0xabc159831f06a53ca643d87369e431e7c4d54f1582b6055c0dd81ea9e1b00bc01480670b8b14f42e285409dfb1fb400e4ef18956128c5b84e8d8bda332a735c6430c3532ce10d8cb29cb32024403806e9b670f646d4c0e9070d355e217843100dd343624985028dd71bac70542c3862a07e41614ce784661da2601c75710ea0dd25fcc56d09592ede1198809100e0e141c481a300dd26be5188013002226ba406c21310192ed62078b9f8ff2225a5bac73f06b621e2508c3c10745281e41387390fda2e8c3aa8bd1183e339c44a8897013a215c17785790622064c46749c58c8e18e24c2c40906ed253e1e88bfe9237070408f431987260c641ca49178bee1354315490784ca0f2c15748fd8c3618740d38bf890a738345cf474b8f5e012c29e47178e822dd237cc7610ec6164a33ac4bf145917360098015007916960f2815a8a8f22f457442e5907e1e2215dcae9030e22f402342858c7a16d46194259898a3432107c6f5162d08062f7868083ef02f40764187808e01440c341b583e60b94162418794e222ec542412d89b2189a03ec1f7043d01de4458a7880a328441ac80470e2a014403b810900fa04b433386590c9a198c0c38979076a2f020c3c359081209640c383b5138a295c52c8a55050a1bf437a82ba830f0d642048259041e10241ac8cfd0d420bd452c86fd1de104b66018135081204b43f68896825b06d41d788f9076a061c371840906b21c5467e8897130619d435986b50fbe235402e8b7718fa24144a6812d0dfa1bec2f68b67105e0ce443c83f307ea080418a8169000a1d2c42d877b09ba1732096c12d11763c8456d4187980604d438a840906b233f444b89830cea0fd43f981870d6d06d609a854719fa300c20486a106b206d22a3cc03026a1c5433a8f36850b1bec17a8a58841f0d64204825914ae2c0437a8f3280fb042403e840919fa225c35087df041d01f60848077026a23e460184090e2a33f444b89830fe61f7c03e86a7041f04dc45d8334826f22ec56e412d9176294a03ec6b70df2390203bc40906b201f433386590c9a198c0968259026e261467e889713060fcc1fa87f30fbe061c46a890500ee0ed452b8a590d42396203bc359081226140c388e3123e237c5d58377041e02ac162807900ee3bf446886a10cf22c046ab8aec826f0d642048259026e0ed44e2897914ae29645db8a54826f0d642048259178204da12cca0705ea288a09bc409112e1fcc4c18cfd13f236a412c8cfd0d4204da12cca5713be265457688df1c82010c49a85c11b6504b6204835914ca0bd4586407d88120d6438a8109025a261467e889713060fcc1fa87f30fda1f7c0c3813511aa238c5bb8c7d050a241448f894b11f20964350807d04020b147498079105e0c5443c8169000a032c3a5877b1e621734283860a8403083c100837b0c0621e203ec07b00fa1c5c0b4425991f2061c09a8c7d06b21c5412c86b7104e39442a3428586b210241bb8bab041e061c4c287151cd504b6084812d088a10241ac8cfd112e260c3f987ed0fbe23e46018135050a1a9c7b288e318fa20b448f82591ca20b141fb854782ca19e45b9848b8e8621e2142c409112e1fb409a8c0311f21f7c3f9898319fa04b4222844709161ad47b588d511c6241448f8284896322ec5704285905a0d6412c8e51058a0fdc0b480cb06f609f4142877b0b32216a245c135180623e41ac87150d6e06440c38259104e0dec72883f70916246a12cc3ad04b1122e142827d075a20b442d85990ef6096644188bb1d1d04b609681359176286a096c409112e1f7c3f98cfd0d2e260c22189f9180623e422283590e2a36a472088d511be238c41688f5122e247c5d58377026a083c0628f3b0d42234406b85fb0a8e12c443c848b0e86169412c8853051e04b43158f151a4e22ec56d48f99176275a09bc40919fa225c4c187df1b521fcc2228134821322ec57340519422011c0288b55136a27fc5218109026e23f447c83b514ce1994327865b15fa2c7c58786fd0df60aee2f6840906b233f444b89830d6a1acc3f687df11aa237c5bb890516ce21e41f983f5057605a405880050c5613744a748fd826e19d247cc137148626d420483590e2a3cdc17a8ef114ce1bf43278b1e826f290c4ff89b5026e23e41da8a670c9e196c58f8b0f0df63dba09bc445088e290c4ff87150df21bd44738b1f120e192c327864315fa299c09b8b0e91f3290c4ff89b508120d6447c8f6f0df62ed247cca43136a1c54587865b1e66299a084c6e302120ed41d78a67157623f437a88f891fb2d5459684091ec1042608488fd0ceb102433a48fd948626d420483590e2a3cdc0dacef1036a0fd2084cb55148627fc4da8409021123e67408b1e821333f444b89830fbe3bec59686f91ec90146508840906b2011c38a8ae900a22d544da89ff148623f467e889713060fcc1fa87f30fbe061c5bb8c7d11f223fc78683b5075e299c327865b163e2c3c0848e5981623aca47eca4313fe26d447e83b514ce1994327865b15fa2c7c5878bb78bda189c26c8f6e91fb3d3c32b86430cb62bf458f8a67008623f42e08f3e91fb290c4ff88fd1ead2ed617a8b1f0c9e299a47eca43136a102432d8a67176a1fcc44b4051942210241ac80470e2a2d5447e8e5919fa225c4c183f307ea1f6c3f987ed0fbe3c341da83af148a) (ReplayFast.packedGroup 6 0x81411c500d8fe231f2805c2b30562081411e5009892e13f2803c65b19ed40162fa90038dea31da800c6b51131129635984a50c0d3ffe1e688829ffb03f437e86289ff70f0c6b24ff9845a0e2a7fbcfd50c0d30fe24d8c3e9feb223450c45a3911638d22cdc59b0b4621527f9c20d17452d8e3cb8b629fe30e2405e8d469fdf074438e42a187560a841d24fed8fca1d5a7f5c7f711293fa635288949e4b3c942e7494b9296173a7f3c7ed0ea93f9635586069fc71a8444a4fe18d56341a7efc5f510f10926224882f0672092418d4fdd89f61e1a7edc49b0ecd3f66120878c9faf056c0ac80bd024d3f5624d8fd3987e22527e8c0e90c35343629f8d0d0a812fb622683bb00d23f3c0cb819d080211f4446831d17da0e127e7c3bb070d3f363ee87ca9f970e9c01683a49f93069462c8fc7803203ba7dfc389070a068c7df4fc5870a3f0e20d841d00dd3f061c483850ed21dac0d1858f1f7f0c240374fbd8f422f327ddc89511321fcc2068c7c9f730f5c1ec804c9f6f0cbc231808f109d3ed63ee8c729f67191c30c4fb18b22069c0374e8b8bf63a2a7d7c695111e06e40ca817a9f5b1e747d5c2630f11328e3fb8ca29f5339dc38d871d0b7e062c5bc4fa79a7a2efc0e4811e9f4b1aec7354fa3804e00943ae4fa18f121e1c275826b00813e7e4c9836111a13e7602e89630ff53e6e07180eb02f9259e5048013002a00444b34f998b921aa47c54f9791ee0e441c9824d01fe298247bcb191cae2b12429c52f18b1120624088f68017002c4294d578016355a795c00b1e55173600585cc97e3002c5f84e59801639625dbc00b176d23f600588fc9d9b002c7664ead80163ab2768c00b1da138160058e048113002c0444de180163782043c00b010d00f6005803c8117002c045403f801600fa6fbc00b1bed0106005804093fb002c4fe46d180161b4240dc00b10351b3e00586ce9007002c4014d478016351a215c00b08552e560058b9496fb002c5be406f801601ba405c00b10153e5618083529f2706640bd4f9185f20b5a7c7c00b1042209c4fe89649f1b0e1c1c583d704713e2e376871a901b12ac251880c8423085c1088b709eff0f0c2268d649edf084c1ad83789ecb0f0c1d44f4b81a20032790c1c102413bae3ce8c1a9a5313742fa86e50c4d26de35d861e934f1a9c44c437d823a0eaa066c411019a0df24c7ca070039007e458899e801f17d4775400d843234a443a8ba48017263c4db88b900160034007898f116226ec00f89a7003a22ec7b28d309e1b127c39e875897ab03d45ea4f0384820aba775c6f50c510a4617682909a8317d437286289a131aac66349a38cc614f2483c7a1120d25a6190835280cb0f1408a8c1c805f04543278c12805b0cac138401f801a002c00789b7003e25a4017802d1a12268c3d6895d00a2256c032876c80570cb4138401f803e00ac01683c10711019e43e83a280cb0194033888d1112207269bc3c503ca11f2684c02f005a1db4434876a9367077439b49a3805e00b43b5499b877a0e224c9c3630be621e24c5c49d16e1261e350889892f717bc3508608803f007c4c74215842a3c0a4bac1bb024d25c63d08882922f128c46840298dca332a00fc00f001a002c4db8f6f001a002c007898b136e261c01489971a120034005800f005a37144b488bb1a8219844b383b11346191c4cd86ed0cba264c1ab869712f6257402186ed01fe25d44b8801f02663df41ca83191e8218a448b80af048a2da24bdc00f001a002c1ee8f8b19b20072014c9b700523e3a2d2c24d1b3d00a6006800b001e00b44db85a512ce261c4bd89a7005e00a438a897f139234dc4d9896b0f5619443b7854110d63c3269bc98b001e003400586e71efd26ce355802f005a225466c87db1a6e26ca4bfc6ed1d1916964bd89a7001a002c007802d131626dc6e28969130e0d5c4b8801f0b4a268c355897f0caa266c4d5c6ed1c6525fe4db85a513460f7c006800b001e00ac014815702b6073c0ed88b9024e00746e489930b961c8a4bdc00d0016003c016898b136e37144b48987135625ec1ef8f21132612a4775897f1f1600743f6875510e62e0435589a30b4b199c2d24eeb89520d5c4ba8971003e0ebc10c8ba51a523a7439f873d01a6032c7754f21801e003400586690b4a22e400e8f0d140e3c824d5c987001a002c007802d131626dc6e289691f1a26ac7a58ba912b93d2e007800d00160f743d08f4b003a1fb444a86ab1f1f22ec4d14f8d940e26cc5d4897f07ba3e2e3d98f4a9753034410c8ba89f0f20945c84f8584de1e3a7c1c7f71d3a15e444a4f7f911e256246bc40f11ad3df622580fb81f60e4a7b2cf651345262e4c5800f001a002c4cf498b80160034007898b1edf22c44dd45a587be16924c5cf6f13153dee35988949edf003c006800b1176267a2d2c02b005216924c5c98b001e003400589a31ede25a47b28cfc9edf003c006800b1ede267a232c38908ca0e2a7bbc4830a9924be08386288827235449784129edf00ac0168f6e9ee310a41c54f6f87a60e2237dc193031e32fa096c6fb02593dae3728cd89ecf098422983a89ecb003c006800b0d2e1aac68489968e9f1d3c44a4f61907e3b823a7c8790e9e181a7a7c2110ead3d2e014802d1e930d341594f3f8f0e3cee3c6884504dd3cde08981ea9e671cf439f8b729e63))) (q (q (ReplayFast.packedGroup 6 0x3f0a84dc05f1b520e240059099860a425e0d38436a12b0c24183838ca12703941e88386a123017c3cf853b0a6e19a4026508f8c721904329811e9d5b017c1d3878d1d5a1e22846c63b211702f408f45bf89b616fc28a5089865a09ba843c019002e1334036823ca10b017c36586cd00dd420e02f8013002200544ad508180be130c78387670ed637342c8830700dd419e1ee8971153622e454f8dc71162419a83fc5af092e158a83ec7a10f112ee63d18bb8a0f7046c1d55079844e380283bc08d012213ec83ac019024140a60e09028a0e7067405050718fbe2a72837c7910f1141b63ca8788a0d713b431c506987de1a02712c7b51c49419e54c8a071545410e0e590429a37171c253850c83fb346c1c8839310f202a40fe8b72a0cb04640434f258d561bb466785ed198e32fc313889511323e2c255818f09c21fe4792506387c223a2830c44306be0e6282fcfe720bb21cc5c0505b808e2a2a82cca07153d415e1308c649e8b060c7a2505584be0aba829c11902f2030a828c64d0c71413e1368788a09b1aac664504b8b6a0212824c2eb10b1411e26e904590623092821c7011ea141061e383a29bd31cec6f4503f89ba309281eca8b06be2a2281dc6e50e3540e6565821914dd40de03486e0a06b2b443f68acaa05303040bd5009912a2b9c7e6c7ed15c1173602f80110b993ed639c87549b43368458286a116453eb62c486e09f3f169c2bf85e49f23044c31d4f6784c20e8a790c05f0026005400889ba9db3140c76ac53d0a7e161c2664ead838e2e2a715c04b0565389602582b09bd70cb40414d75823a18ea041c05f010533e64398e2a85770da415d405184f20142000c369000132be3c98cae99671f0c6f5484d876233e23f3c7e71965212e02f819700dd1b6e425809110991b5e36b806b0db5348e71b8d749a3721d47cf42bb84f20aea108c02504212036012880c91db0d644c2418786d2061a04cc09911d932be7b48ed8946f26a451b4c4f8e763f3212cc81104b1305e2438e2497f31d046574bbb8e763ed2524c8451f5929161e18f669483120c5fc4a1385ce284a51ec3251da928d62d790089463081c7c8491b8182246a514c53d0b521502512c05f0026004400a8964938f017c0098011002a271a510cc4f143128760608f209433017c0088015002627f2506ca8504ca2d2a042c05f182d020e0098eac81032c4476e8b2080c30f344ed405f80be28745228a0d010a020c04080611ea222e452088b100a229246918a1894131aac7fb405f80be28d451e8a21148a2eec5128a1d07ba372451485ed010a020c04080611ea2346c51888b113b6292450486ab18f1348e8148d22a067130c30f406180be28d451e8a21143a291445887ab07a629246e48061145140c62218e1aa05f227c40e406180c21f6c51e8a2100be28d43b3902f09862892817c05f146a346c51880610d561f6c7ed8cc6a05b005c1168d46947b28f450e502b818a183a814c7df00c128f668d8a31148a020c0408085117222c45208a490b9601843ef8a3d111638d4813c6e70d3a1c6a812c0f520471bb43165021822a0efc1d34c97802e03b2642cd471fe2005c7e5489d803205ea051c403113901860308a251a36325a04fc0d107620dda04ac7ad19810186042808301020184522809f1ea2225471c80951431027e02f8a350f5a028c04f8c84a03f03a4763c3d5071132161198c849c73102444b4cf584660f3c1c24cc39a4e02f45cd4cc18cc228e61f08882812b346c51880830102021434e809480c329145068061198228e467a84d100be28d43c987871042407c6614cf59986283402f8a351a3628c45dd8a211d8e37945044cc18c8e28a468d8a3100be28d45dd8a211d8e282402184dd198238e4520406180be28d4506902117be28e46618d1b1462017c51a8bbb14423b1c504804300c2172c7528515093633d47d98a28a04328741e98d1b198229040238a19203e2094691501f9a3628c402f8a35177632345104ec79986198402f8a351776288468d8a310b9628741ef88830f263b1c51c501b8e7231ca7fac5ed1701349610382389a0309741d14ce3802e03c2658c3d50cbe03a44744cab89c21baa5cfc017040a351a4f6c357072926fe12b891312420cf220fc73f03e21d5a052c40b173d02564478e3480bf017c522406387a236a202fc0a5144232c45128061143a1d3468d8a3100be018c655841f13da186c45888b9012a292452080ed1a4a32344128a3d010a020c0408f511a360f7c44187a100023fd204ac0a51442287445c8a411a3628c42e58cab1162292469280611962289420f83d31a02220c50487a1141a02545148fb312e7126c7524095941222c452488b91482346c51889bf012a25cc3768c8d105a20bc44b8ca505d634822d1c403112d107e6588a250c8e28a468d8a310dda02945108a1d0106020404288b1117229245208cd90d3a168c20f4caba03628e24f6c01913d9285600c80ec814b28740528cab147102966588a250cba287468d8a31014a027c67189e90f3e28a41e383df0a7e1bb450a8a09203b13447054cb19a3628c480d8a39196229246928c88a0372874655ccab11622922655ca1d140e32aa80cc1211f95405e33089809e331bc478c50158e721dda692c7ed14821e6469250138fca1cec4bb87572023100c1068384a01f) (ReplayFast.packedGroup 6 0x223c048808f0036126c8dd87632352154c2d785a70b622584263852f0f5e118c22f91d70c72221c8c191dd88da1cda8edc15702b2067407851d98e821dda8e7cb0d0bda2c728e4cb0b0e822c228d4d1bb0ec6223c048808f0036126c231845f239246a43d28961078e01b48e786e30e121c0444582db0416090445887ab0f5a1e948ec8385008e2b045628acd23a631da8ecd193080610e487480c5231a47443058da30bda2c6a8e8cb0b190e2c228d4c88f2376023c048846308be1d8c24d91a923a21c24380888b238e1ebc26091d7110e460e8c1804723a5475e86c91d587760e128e9cac50bda2b0a8e3c01b098e42ec8e351d1a392473e047801b002e222c34a86db02f601ac263851d0a5a16ea8e6c01b002e1a540bd806b098e472e297851d0c7147263b180910036222c3ca826b098e471e105806d05b546a644791bb0ec6006c3d38791098e01b4048888b05b6082c120888b235146ee4478091011e006c24d84cb08be46ec8e2c7b10f3e470e44588872383347c45d91bf992637548dec755112a45e68bc8b06a377223c048808f086a005c00d84cd00d605ec231849b2376428434a51bb911646e644391aca36f347c3ac91b5967e2c5c59e8af5236713745fc51b196a22d0c6f48b58a35f32cc57251ad96a22d0c6598b58a357347c8d34f099e122d428d4cb51190e2d2a8d3c7591685468e8d19192a34b0f5c862519395fe464c5ab51a39a3e46866ea90450eaa2cfc58b8b3d1b962bd28cfc3d7070941165a48b4f16822c748c59044999b2d145a68a87199a2a8a8cecb210dda2cea8bdd17b162d466e59986ed1631466658e86ed166d465e3bd8af9232b137458d519396422d4c6e58b4ca3232c748c7d18b0c4d46365a48c87169d37d66fa8a62a3172d2426e8afaa3132cfc6438b3c99272d5c5a98c931689347e68f8b3f0e822cf28c3c44d118946165a98c871699460e5ac9181961e3f9459c517f963e1bb459c517d86920c2a8bdc6ed166145e63558b30a2ef0e141c583d501dd45d65ab8b53192a2d128b9cb151fca2c028b8caa915722adc55a8d4b156145be1ab8e4ea2db2b648b5c6ab15bd45a62c384c6a2cf0bac35b51658aea1ada8b1d0730e6d263e4c7895ea2c307040608126a2bf0d5439b85651f5d45765a686a1164d10e6035806d087111060ad8dc71bb110fe21f844116cd456e11983cf071920d612588350eed45661a6879d0561455e259853b22ab15fc24c50db80de436486d5153844a41528a8c58d21b1453e32b913ca29b03140ad514b8f0e1e3c3cb826ea29304643205147844e2e4a61fc855187e14328a2c6491fa1450e117838ca28303a48554e3f8f2e1e220afc15f1c7d43b627890eca27f0cac137513d8f2a42026f2ca6916ae379459d513b87421e3a89cc85f0ed144de34c8c78a26b04541e283a8a26710246d1506b8c8a41aa898c04f055144be30e8dcd01d944b630f813f0c3144ae39387250c3144a61a182a8a24f09945dc512582220ea2891c0d1157e23b4575512189ee01026acc4f91ab2115c22c8a18a23f1e5c3c6510f89f21154229910ea23b13dc3c7511b87862f8a88ccd3d0c8a16ac6ed511784d632d43c785b9222e35840e485cd2216380411687c0a22f16e40e5832f0025445608d8640a2270d2416d511188aa02141dd84530b9a0e9a887c0132205443642488470b99442e42188450b99442648788dea20f206c4385105877a3592881c4f709f2004402049c9802a004400989c8a2030ef45f150ff84da3b3432045518aa216ec2c38498a1fb069407750fb85620abc17f83529ecf0ef47b350f9a1f2069484280eea1f343cc07790f780de131430c50f380d6067487950f5886e01ac0cf81a721e70d5439b4d479a8e03bc0348238a1e31e241368a20a1df0bfc1a850ed8f461e2a875c65b210a186a874c22d0711439e6ec8158a1cb08d47df876ca1c70f6c0f28154a1c32c945838b170bde189a86fc31f06a143761e28c1ca1b703941c34c478cca408408a8e6d1a8a311c04246858d421a1286cc427084a01ba86bc241049a408455950d59a4e3ecc0d1858f00dd434e073806ea1a31edc32e83cb1105433e1de8fbea19b097401f503b8d3240ea865c2fb05b5432613683a2a18f089c3b550c5844a0e12726c7891c9a1e32861c8b1164143063ed8c8ca17f08b43b643ed90f20fb43e650bd85a6004a85dc26b04ba1efa85cc419082e01ba211c79514411086211842100dd42de22683a29f632ce434c8b2c80bf017c7d84fb980be3ee27dfc05f1f7d3f1602f8fc49f83017c7e0400b80be002a6abc05f1aad3cae02f8f2a97e3017c5f84e5980be39625dbc05f176d23f602f88fc9d9b017c7664ed180be3b42702c05f1c09004e02f80128023017c008401580be0052368c05f0da1206e02f881a9ab3017c6ac46cf80be1b3a401c05f1005318602f8c608857017c2154ba180be2e825cac05f1729013602f804c809f017c0274b8b80be2e2a037c05f00dd202e02f880aa16b0bcc20950b38f36210c277878aa163017c0418011002a004c020878aa15f1c9436b50ad80be1b1c361806ea157192430e50a9833e36a2853c3bf213703a484d4fed8e763fb2852c3050479428e183838a9e5f017c00a8f2ea14316d42dc8cb6a13f017c368881ca13b017c1198ce70ed6163c7df4fc380be)) (q (ReplayFast.packedGroup 6 0x48d63d091a2a45347c48fe820d0712485a6f0c7b90b62446c24d91b1078e186c2339229234612d43db92371bc148a68f8879f0f4247f41068385242f011c81cd0391515468659f8b31197a2d0288dc453245248923dcc4530b62468445d9233246a14bc32d87c11c261a5490b911b0f7148d62d8922f1a32169c8ee52338c8648828d0c4530b62126c9198d1f246a46b41e392390a5e46848c9523b8eaa46d291cd22f0c36346424a8e1301161edc91bc0bd1f9548d6910852f0c8e1ee2919c4530b6248c43cf8e130d2a48bc8f1921b01061e0c3c085bb0b0e179a918c49b236148be9178694a08f2d0c5a88afd163e411c5a5484d957a2a8c590884d14d148be8f1861aa45b0eec4f8522b8a3a12d45d880bd0111488e8d7849b244548a622987090c8e489e0088f2ea447488c45c91aca44b1c2400a80111bed488e3cc91b0a44318ec31c85cd23f3046c2798040a35f16c422f832f065648048d788c50dfe024490f849b22ea1e3c68f91f8a43f147490e498595a2261454f51afa35e22dc2d8845f065e48048d786ff0656024424d91ad0f3648828d7c49b11861e6457591af15c116c604785b0a403218c048808d065e0cac68c869523c6186c2979201243e196432187b9244348743c7521f9a321a548f1861b10f622fa90ec49309f5486e693866111020e9c90bc0c102414806431808d23c6186c90088bd093611a443d8467070e47843ce91aca403218c04691e30c3614bc195832f0936471432c8643242e124c9005217812213ec900c78f235947fe5a988311699471643d88c2a387372c58b4863911e218a11dc23b06153e163d08f84a3830054008896f12be325400e4a01849a1c5a431c8872382482490084350446470c0e18693241614bc2998a010b761a4c31c81c308be118c43186db0f0211a41d380c11f5e47fa500c01500222804266486388be118c3cd87b5005a486443185baa387470421a849b0d2a072c22f9217238a470421a86950396117c2318223242e126c26584cf002a01b445c86950e0245d41e391c30f42119c11c83852436011c561521b808e2b3c5658ac115a21cec69952178396117c2319217010a48662e68469074d485e3808b0f16862d445ac904d1671478e05f91e2a4230d7c903c5ed1c9d46065878b59163e17b48c051ff818204848f1815aa3830cac1979201110e1e3c903921123fe126c8e051bf9a3e46fa90acd1f19264664503919aa3ff4804195832f0f1e347c443849b23fd484e6ea8896a423481c44382230f621ecc26788b9116e21f4036920304720e14907c047157d48365038b54a40f221c900832b065e1e3c903520b8996133c00c8a00a41314b42c384cea40f126c8d652059f5e1cda901c06b00da10da900c51d0926132a111c88f044547fe64991f99baa1d5457051ef84520c2a11fc75d15c1088e11185b100260c9c042823f0ec6082a2d2cb4915062ae453285a5163946e63938712a1af18c427d45b18396070c86b8694847f222c193832b093647e411f820b041a16c43db8d1f0eb246ec2298ae0a36f114c46245b186560c9c10591f9093647ba11fd1f904463464046823f0036005c24d84c900d605ec34a85b1237208348db820d110e347c37f864723fe1ecc11288c520ce1d645658b41167e44cc5a251ff841a1ef445c8ae11a3e1d628fcc32f23f214746ff51f984463464197808d0036005c24d84c900d616c40bd820d0d2a221c6ff84fb0dfe47e43cc91fd23e337548f88b44a3fb1d745a091fb967e2cc465e8af4a3f3221c1068b4316a23fb45ac423f911e08fa8fbc2d1041547d668f91bb23e71d546ea91f196a61f745ab51bb94fa2cf459f8d3b156508fe111823f0ec616c486bc88b1a31428686c81a9018a182c587423f8446428428e801b0936133421a87bb00d616c4036801702f61a544458013065e083400b8dff1a3e46ec22d91f10f6e08fc1e988bb08ce1c4c1c380ef0eb2435a8f8c0131bfe47be10691aaa1af2cfc53e8b3d21ae321a8ddc32f1bfe114c68f820d0eb22b82850c01b0996131c3b185810b6316c43ddc1cb03861a522d8c013010a0c9c1054223911e16c48dd852f0a66147426184bf1116023c048846308be02440478017110e186c8f190a123d61eec3848701044647843d891128f77186c8f588870c72088c3dd87b11176444e8f390d3808e2b2c5668a0715a11eee8f787ba8447005c12e83c3074e444c11190d3024147be3da91e8a3d7475c075822900dd428665b90a10b661a528f1c19702f546ee047888f0122118c22f85b123761d8c26291d723be478c3848701111647ac8f6c7a50f5a47b28f5d0bb0f5247828f1c88b011e024423191df08be478c8f590bb0f5a22ec8f6c04715822b145668acf1b962b428f2d1a9153d42ee3df90bb23ca0f0c1d3804f0276051430d51eb8122023c22f87a90f4a47a645e91e0a3cf011c56a51e3811e024423191df08be3a0c02791e323ca06260c489c4a3cb1efc85d83c32227082c88982a8a3c7023c04887a90f4a478c34a85af0c72190c8f051e388c63a0c7b98fa523c3011c56951df8122023c00b888b04d6082c85082db00d205ec34a85af0b6632da8ddc08f111e0244231845f0036005c24d84c900d616040bd86951116221c38490a1235a22e48d14c3986b230e28d4ca9b15262a746e58a8e8b63) (ReplayFast.packedGroup 6 0xefc1c4423b911608ea7dbc1c30186021a4b7c4091519218e5698a851696395c55d423b82761a2c11d45b1a1b20e3211dc13b0b621b1430b86bb0b1a1a5c4b7823b0f621edc80c88c507a60b7e86c8386847725bc431813b0b1a3cf42d886110c721b1485686170d761a5c264801b235e23148d582df0f4208ec7db8f84847748b42358467047546be3d98799005a22e422f845b038e2ebc80cc047159e2b2c6648ad492df04ec2d8849b0d8a46c2431c13b0b1a3cf42d886c70c2218e436290ad0c2e1aec34b849b011a0cbc1958327064225bc00c801b096a1e3c4319019117246ae8f888952325406622d81eb118a1ecc6ec887d235e4062431c8c323560834431496f827616c435d858d1e7a184431c90ad0d8a126c264853312de1ec43db879f236e116c1908327011a10f4233846d08d20c2c7eb920d045227d4044520da1a621324b7c32b065e48344b791e8a4930244231520d8f1e347a8f4cb4316b23f9c5aa45b1910e126c09d858d099e1a5c2d887b10f3e259668f8964a35b22ec57545b18d2e2d642d8896f8f3646b24b2cc930b6347c444a413b911604ea1f4cfc30715088e5a18b59241a2d2a09dc88f0275051e4e0896f003a257450089648277221c1f485b102761d8c1118147097a130c26291e90f26492423180910112346427e8ceb24b2496c45d8712a4b7349c32380bd0c7949663c9922f138a494e32c91eca4931e4c2298be5117647b43239225244147a609d8147098a12f41f485b10ec6088c8f4924908c60224675924aa4931d8c262921997ca492a8f4c13b028e131425e83e90b621d8c11187a92432118c04491e919d7436467552118c8247125f2c3bb00160e12431c4670615051e1f4813b0ec6218c0a387a50f261eb43d5921117ca23ec37f91c097cb0f4c5f2522ba39e17b491552479f4a48dc920cb53157a2d3469d8a86a46f22643558b0b1b462c32908c5b108c602446198d190d2a478c2329183238348448e08a92a42334b40c391dd959e474c7278acca3832a2c5448a9d1522484454d51838c8218e432a891a828f218c1f4813b028e460c920925723ba1bfc8e051dda3c21ebc923518387d204ec3b1846708d20e12821c7df1979051e2d8846301223464190832b0ec61a548f18465249249048ee876320861ebc61986410c72246c0a381450551410e3df851d0c8218e448d864f23c1218e1f484530b6204ec3b1822323061e943c987ad0f56493491b886324a2410c8f65251878e2f92431c4530dfe1c24790911110c548de3c987ad0f4a1b6c1e387ab0ec61a548f18389246e493e45d91eca46f1a5491b91f90c9a3f2c814863500d6490e2f385baa3070fa422985b102761d8c24d924324a2494c90c9257249e460c821c7012086061c84152578f2e46a292ac84f1431486609d876307d2490c111925308a61ea43c882710b62114c8f087012431494e1dd8be4a4a3114c3849226a3bb4774927c7af2389477624d87bf230614bc29691dca4931e443cb92492479490e09d87630b620fa49149243249549362c08495098d492e9248b58a3f318ec8fc8638a4932b4c5a88b5522662a82923cb5916962d4457e8b551a962ce2922c115023600f433884930c71490e09d87630b620fa491492418f5247a291fd0290d2948de2e68c330c8148a68eb83bb0b020e248dcd1e30d2946a65698187154123de55688f714ed3e9659b8b33166a2ac45008a7a886743641c543e9910e0fa42d8845f0122088c190832702761d8c7d284bd098a0224219861b0d26030c31991b88867038c0708433061601ba7d2c3e90dc616c422f832b08b604ec3b1849b1f4a1e943c987ad0f5648a491b91a8a47b2b540c38aa2a3532b6491c85ed231e189c8d48ae309ba061c5605239958a061c5495237975e0f0407a8389070a0314201923716222c8457f8ccf169948de56c860b1d66225c8e7922b8fbe2c6a914c6ff11893e961f4813b1f4a16c422f832f0656024490f878f238a1e9c460521b81be030a7d2c6ff11850fa62d8845f01223464195832f08b604ec34a888723c60fa430d84c324363e9490f878f238b2d4457e8b1f23662d2a7d2cfa52389488e56787df15a1485e8e98ac519962942900cae515b62b5c5718dcb15cd16c60478d190f750fa622d813b0446117c048832f0656346434a91e30b6200640608173074e0fa490f878f10fa1d8c24d91c107160efc90180a1098e14bc296873723010fa63b186410c76147444084c709fa480c3cb838b07d200bc90745b188be024468c869523c60c84195832f0ec602247d7817b092612dc25d81990f1e0e2c2d891c10f4a47b41aa8f28a3832c3c5698b51163e2d2c5508359240d46be0a9839d02b516c63c7845b0c7219041ce8115009e0aa42d887a52237193447dd1e710c71ee40c38acf15822b345688d4b15911ee654f8a9b151e2a5c6a58a9c8b632bac5878ad314ce2a8447d8a848277223c44388630b62088c8d792230f72118c900813b117648c209dc5b10f72118c0488713117e349c915846301221c4c3238d2706420cac8f8849b22361ef461983dd0c7a422c09d84671b660aa4833820d0eba2b2c71c8b44a237191c8f887a11bc2485c8fe4de19fa2186c84580e3224218f23dcc5b10936114c3dc8de10e0247026f0c7b90b62126c88d8de10a5e18548d883c72452))))) (q (q (q (ReplayFast.packedGroup 6 0x100c63e88df1d6a182c06281fd075a0e324fec7950f5e48e227fd19511164a343b1813b09fe34dc4fe87bf226223041e18d9125ba3dd485d51318f7e23041e18d9125ba3dd48e349fd8ec604ec898811b007a477c68c92551c0227f431b8635245e4732898d2f31da20eaa69bc7630f5e130496f8ae889ff4654445928d0ec604ec9748d370f2e13fc2629219118113fe27f86db09364934263858715d24b848989273230144c61e191310b9a3dd496e52e18b0e49345228f65010649cc45f4d3791164a3409d8763232a4ba469b84c525c223028b3cad1030e2a7a2bac7df1b46341c412885710aa064c2ba9166a5eb2b3c0c38a9ca22f030401e5071a0e22a7a69bc7bf118234dc8d483bb17ba48a41c487130b6a445c95f4d37898e161c035924d0f7e34dc81486950e02495413683a3077646a269bc06d25e62f7492a835108721c0469b83a50cda11e439b52f384da0eaa974d28d0ec61ebc26092df1181465694691950f22222c3d392e8a5e31e443d391c4a5d3023c68c92e325d14bbe56a8ac90d562b0a976c20b04824bae5729211990e2b8a8cac88b011e3464971928d2422130c8ca879725d313f4973cbdb23894b8e0e492e2a32b222c94692111182130c3b1919524c94b9655886ed1559465604784c3098a0d548ca8ba123514b865f291a8a423023c68c849b25c21e5c3d784fd24224b948c05211811e13f4381869503824842972c70b0c824b8e0e08694a5c3023c68c808d0ec64b84263806d0b0e0b6c46088bf0f7e1c0c8ca869502f20704043820b0f0619043368b5116b22d548d483d1070a100c6d152e18a5e14b44609195117d4b7e8eb91a8a5bb00f401f8f649d873b0c57352db877a0e12898c3c3002209845228343021a44c28cac703136514365a38af91cce465428652d987e606cc0b452d79632332c53052d59636332c53142ed90b60bb442a42c587ee0fd418b82c4a5a72b149608cfca5a325bc55f4cef95522ac455685cb19dd4b3e14e847ca59b2aa463b8ab499df2aa46778ab4832b05ec0358195098e4b2e297852d0e6d4b2658492c7960231dc5764dff9bfe2b0a962cb350e2e2cca961ce37145d4b0658a86ab160137fe2048a90843b442410e4a1986be2aea4feca191bfe27f290bd21715494afe05e803ca57b0d7c5535231911648c295dc6ab16654ae61e78388931f00447908a250026263a95bc25b04154ad65908b1115462fdc53452b395a233f454f52b182f2021a957c7ed1c714ab61178384a5572acc5038ab8a19b0a8463280bd21994aa657192a795c22bac952ca0715cd4a8e71c8a96a5430f0c574529f85420ef41d1829904ba00fc05e899aa53b08a4105529b8b663462902c9fd1bfe4814381870100254a36445928ca53303ac07190d900de47bc043529788120fda94ac63d017a37da81ed1e3071534b6696903ca527093455d5291874a0e8c01e82670b994a3e2218aaaa51b221c918528b88862aea944cad508862af24bac15b13ea25d40ab5287a3d6038c01e503995962b3c81c873b0eb14a1634a8737037248ba941c21915454a0635d85eaa4ff2b8493eccc915c904ee447813aa4f749ec4138825168d49ee5a48831169d49e6573927799b22b5a93ac3d3070d49ce38085baa4bb271492e863ca4e31e943d884c8a4df0c9c190830aa4db2c3c6638b1ea4d72b943ef8ae6a4d32d0c5a88c9516a947a65a18b510e7647a2933d1f10eaa2d0a932cb5115fa2d5459c904316b1498e3ef8c8ca4c32c6c3768b34a4bb1c242e6525996a22d54924cd0716b149160e385cca4732d445428b4b16aa280455d5223956e1f7c55c413b911604ea0a2cad319fa2a8209dc13b0d16051288dc6c100dd1afe5778b1516362c646a58b1c873b3cbc911889484772c442f68b20828b08ec3b1813b0b1a1a5c24d86bf0032006c24a8493096e12f44439259028a1e4c3d6839d223646bc6639238a237446c31c439d8d2e46dc92e845b0782497c64284031de622648c94145910e1d8c2c6926124ae1efc8e286390c820e740e3845b2492047c2318085028a0f6c19082a89e5f33f4396ca9f1a0e2a721cec6db0c7219040e39245073a0e8408a872d009e16ec15483211e5d498634b91b724c2497422d5261a4be33ec5ac525f87160e141df80eea4b31afc09d8887047612f425b84930ec616343d487910f4a496292ec46521b203bc1e88384a4b3483439786392389483637091e1236f06940d3838a8d7f08ec3b1813b0b1a1a5c35f86bb0986185c30886c5236e48343c9925908b6492423284fd0c7247b292cc76324b2496e3d68047159e2b546838ad0a4b32f94462520d8d8a185c26187630b1a48343df925908b6214c9255249811e492292cc99b2495483635d86170ec61e5c906845b08ca4782906c7970c2e1d8c8d490ad07121a3c1c5839b073a030c17d820b133d46de09d86bf0c2e08ec35d87630f521e948f091b708ca116a8dbc6bb23c216345f286bb0d8a230a66acac501fe2942429d0d922b51afe11d87630276163462c885312c214cc28e852d0f2a1ebc3d38cd50d7e231c2158469070a46a266ac58d19aa116c31c84692382420e86c838499ab163484181a50dc223048eb80f101e602f40f28cd4a1071b6c460845308aa420a8d7cac3030e2a42841c68d08ca16ec84181871ea146ae1af8e4ea033) (q (ReplayFast.packedGroup 6 0x47c481c52818f3e1e6424d888b23e223141e9901123fb2bfc5ab8b53197a2cea808d213202247f2939c5a308f9494e9718120a01f379c57244cb8dda2b6a21cc51d032a051c09d84390f66132c80751739116411402383a3159a2b3c866c241190d403e45c920e8e1f024438744cba4e21ecc45c84ca9e870d7c23744cb80da126c901888b10fa0e148078a11208910e628e81950996051c09d849b24a6384c264806b0b1a45cc21c88c51e86191c44591a29e871ef41ee861b111643348d18f4323a21c2c384898f09fa0d0c31e9255827211f28b9ce13099201ac2c6849b10f61ef430d8fd111164a7c8b991a2a4a714740a381950f6e444c92984cb097e06543db814707a643644fa92550c2e42b41c6822924b702240458087131d495692984cb097e43640ca83d30a5e147409d861b1fa203ac037838505f20bfc23e929903d1494e28e88c4a43f281c5655045a4822b9465991ba8a3b0654265814709364a0432c851d0f3e1e6470984c90b0e4a149748701243e4114902c799111647c43d09039a5ea40e46f39083830e2a62822c65903ae222c94287010e0649548f880e3117648140448e01047f083411f451d832a22dc0ca84cb0cb2051c940851d1c2613242c392e9117633be4458ae115d62b8c50390448a3b065445d81950f6e46540ca88bb032a132c32c81d701c6051c9408fd10f6e14b428e813b093621f444591f10db6347c8419273250a1c0c94887552375132e0a3819509961ec43db879f19de444c0ca88bb19de06540a384cb0f6e1ec48ca4cef832a051c265879f0f6e1ec4266813b19de126c03688c5249e222c8f88d1f237a4902927c3d30936284480783850806222c909917499df06540a384cb0f3e1edc3d8813b09361334677888b23e933be03683c1142222ec35fd00f24060e120a3c887028d16c61268a708ae72b8c286cfa50a1a2fe4643857323162c722b9ccef25c2093426e8a76828f06543d287630d7e13140a386170ae616c2923cd2d169a2a1c5518abd2512394a535c187153629ac5268a89242309341d9916388860e422d8c7a50d761a5c445925a8ae715cc1e985b08ae71aec46243419ea645c2163d1cd2325051e35f84c5032a1eac3d687930f4a1d8c09d8147248e222c908861b018a494c92791631c0e4ba47a180e701ba01bc8e88df70e121c2c0098341058e0c2c20185729e873dcc7a18694a5d31bfc942524f8f561e4c92752538f561e4c45d83c723da0e946c88e6d22c604747b986950e124a422b9cd2d008e29bc54585731549491e0a381950f5a1e948ca5229811e478a908c7ab0f26191c9295163946a1a444e250839a321a4404785a722c5051e35f84c5032a1d8c0a3896187a6420a237c3b31705051e35f81950f561e4c3d28763027611bc4458961028d45ce8e88f438e161c2484584fd0c79381e1aa808f0b5648ba0a3c4c50c3603ac03780e30f261e943d6876310fa0e1417d92ed028d258630a8881071111be5fa83c10712185407480e3111623144b092e308de04824b0c88b0d2228d468c86391e851afe0ca87ab0f5a1e4c3d287630276258462c924d00d601b444586bf087245cc70388fb24221e4c3d687a52381381e3d587ad0f261e941e383a3074a437c814847d0d2a22ec8f68e6d1c0d45ce3d587ad0f261e948b991c111f6484632686ff23a145ce3d287930f5a21f41d1824124224bd235fc7ab18b21eb43c987a50ec648a41e983850d7e45ca8e8d23f0c7545ce45d8403248d1afe1e9915f190a28448b988bb0482464c8e885ed0d7d48a6901887d070945ce24d8bf51422351407a8241245222ec371919323a23acc8b952e195f2280453952df8d562baa95dd26b16114ae69608b20a51b2d5c3558b36a4d74aec5a6486387160e141ec80ee832b221c0ca858d251a1d8c43187950f2e49aa431c1950b1a4a343b188630f4e1ea4935cc590c2e1aec569804724cb10cc5744863832a1634946926515a61d8c3d791a915d243648eb8abb0886218c1d68384a4cb316435d88bea4334b4444c4d15969a2c845ab8b3b1a2a2bfa8efc1110b9947369358894832b221c0ca51c795b617b456c5195957e44c60c38a8c9a6f03fc7a94195a51a065469b87910f52222c85dcb51150a2d2c69d8aba9a6f4a340ca87910f521e9c8ca888b0ec604ec85d913108de47849469195217604ec3b181950f4e1e443d49131098a34da898c4c722621bfc38484fd23c201ac8af83bf077619c4901863d0236497a8afce6d190944c6263806b249a473434a90290c820eac27e809104e142ee946819511164bc269bd1d715d113fe32d8fd083fb020c2e683a8832b4654445928d027613fc0fe819508de22fa4fec5b509f911be37f8643245e34642d78638832b07f44fe8763249a23040ca88bf0dfe1a548f192b92495065693287bf098e01b4035924d0dfe1a548f19029032a190400b87830efe440c16e833108de46a2675c7df10ad11be1c4846f071507f64fe81fd1a6e27f493289fd0f7e1314460876315a62d445ac8b55030e20943ef8aa110aa33ac85d85bd133e1c040098d19243e2e847009204a17713146758ba121b248bc8af85a70e6e11e41c241fd93fa07f469bc797238907f64fe84c70ad21d8c24d89b513fe290c5698b5116b22c3c5aa926d15762c7c8d4835f08861ad42f68da31306) (ReplayFast.packedGroup 6 0x3aee35d861899e3103c75d4cef881e22624b2c6190c3e03a433746e1846a0fa22bac06d206d15ce53d8b351a762ac221cc305087505be5a58bf916a104ee09d858d028e05bc3c9879f0f321e842ba84c90c2e1b1435d801b1116223c4629281032b0f4c4f8416f910e051c0b7813b0936222c447843923621a5c24d84bd24da124c31c8791097a1e5c3b1858d235206548db864f0dc1065625e87950ec616347e49264828f221c0ca813b0b1a051c67785730936222c34b896499df051c24d888b1a3e499c0ca813b0b1a051c26787b51116347c447849b0a8e1b848f091a7041a46da0a3c88719e204ec2c681950ae6223c0a384b70ec6222c67786e111763e12677c6c1236e33ba7c2c697239a2baa678c88702761a5c4459259032a223c3b1813b0f522ba445e858d2419324e53b8b1916362ab45edc24d23b1258658285cb15d9218e53a824d155519b68ec877b09ba2be20cac19502761b140b7858d0936218c3368f3d138a222c4478439096a468a431c19502761aec36286170b1a1a5c24d87a50f6649c400d888b111e22e443189f107824112431d21923cd065609d861102de16340ca866d1e7a18e2349c041007a18fa0cac66d1116223c0ca84b5208d19b625e92e88aeb1e4c3cf84ce8ae71e943d884ce8a5f2a0c5a48ab9049a4632296cac119b22b22286c87d08f9125619483250f1d05be345813b8276126c974801900361254249866d1116221c2978695111e05bc2ba852d0ae61a4c3db879f23961b6c889886302f6023428646938936482c047808d25c6213c8df869290c748548bd46938f7a4a045fa8f848ae7124c24a801909361d8c25b87930f5a12ec677903d22964b8c5ed8bf50ae514b644786951f5e3ca4828852d0b0e0d54904808f01221d8c3c987ad207a09c48e083ab07460f34929457582de125400d888f00323ebc249849b097a12d44e284b90aea48d4349417b82f6478c7c980691f191a4e3de8693011e0234971884f1f0a33c41d2469390f648ba2bac6591c0e1cda0b7c4950036223c34a80190f4a1ec43d985752416133c0b7806d047222dc45c88628aeb1e643d987a5092a006c44780191f5e126c2ba88b90d260234971827107564112440c6611fa11a4e3cc87b30f4a1a540bd91e31f2648bc0348f8d110245ca2bac659246114be447869325d2222c33684930036006409d849b24ba0244046857519261c4c4b090110a5e1edc3cf863d23ea045488988c5078e493c03480ef13e1404624d84cf237e01b403582392022218e9018863241d404685091f120720f4c80850a1a3e247f24b0c763096e1e4c3d684bb19de258485083c122bd42869208fa515ca2b9c5718d4b15ad33be3c987ad11f5324e2ba801b00321bfc6498cef0f3e378645d92a899df47c424d84cf19de1e848f44cef80da1ef411c806b1176480c4319204992712dc37f8793117648022bad25d011a0244249801b0032126c25e84b50aea1c4c3238d270c7a33bc3d088c5192602341ee90570686495408f4cef8c8e02343de8cef04da432450883c7214133be6f090388aeb12d425e849b0dfe21f445d85750f4233ba2bac7150c0219cc3de920515d62b9480989a5146615d45a0525d8dc6126c91d925724ba4b2c949850d237f1e848df450d89364a4c8ba801b0a1a4b3c3cf82711422434a967c49b22ea47c494083c120214b2e384870b00294a4e00d87ad0f2609c425b850d142247b292ed23b0926125400d8019093612f425a88c524ba48d492e92570f7a3e141e383a510f6494c7e89281a3e2011c97a9167158232f4564525d8e16191c92e52578b72213a91dc7010e0600528decab10d562aaa72ad28116691436249801b1f0a126c920850d23e2347c8de450d9f4a126c25b850d16923954584926b19b147a668f923aa14347c45708de99bd2379c54e4c938806324a6f4cde71d3a2a02349c66d115a19b444588b90f4a126c6f4466da5d204ec34990a1110e19b445f514ba1b240f41c5838502de0f44077466d803212547d792cb111619b424d888723d119b624a88870036222c447869500323ebc24984bd09764a4c92b808f011a4b8c1aa884f17b61cdc8a588c11a8a19b292bc763207a495a949c8870d2a3ebc94992e325cd4a4e3df8f93238a190431c864f023e23041e192cf18c9428697486930276151c443888b093642848d85269869a0f0c23e50a1892a006c445888f0d2a00643b187910f524784850903d9f2640f2918c86d0e6d428604692e304e20eac85d4693910e223c97492310d26222c24d92688d2722fc25d84bd096e1d8c349801909361bfc949879715d246a421990d9070a0f44077819d21422c3c2f68b1ea527222c8e25231a5d2223c4459293246137a65708aeb1bd22b92984cb59161e2ce46568b1ea5271d8c25d87910f52151c5748ad316a22d2c5428047190e475c94953079d1a294a982c21915094c0e58e8b0d15723a345325301968e2be458d927b1845324e68f921319254bfe45c89c6a5fb209442b52fb8b6a16e43c752f9a3ee09a400952f7859a082a979c357157233145364c4195f2310459a5283a5062a1a978c82516ad4bb69468b0ca5d3223c21c529f882a018a94ccae10fca2b92940c6ab161547de8fb80128873221c21c451d89962b7a21cc147032a126c28e84390f321e84940888b2073))) (q (q (ReplayFast.packedGroup 6 0x46648c741e187b2199c07281e10881149688d8894896321a401784b10a4a2d5c5a2882723761edc4458c2509a2414485051bb8a4a2d144348b570962209c01787bd0ca218e42688c249a2b0f049ab4525896200bc4348d15168214943db8af511162cfc6a58ae111762cc2292c869005e1ef444586510a4a46ec31c811d20022b829b7d2bf13e13456434802f1a2a1edc44591f1140e499480d8afa9a2b21a44458d1526db281c9b0cb4f150634ec55c4d1590d2222c9ae802e8963345425891ad005d12c668a9361096200ba9b5cbf526d303d43155361805e345443488bb25493456434802f26c22d145888d150f6e4da268acaff095234529b4ca870e722cec5ab88270102307c66d936781ea09045d78abca6cb2c745868cad166d4c96008932491930834464536190d2222c9b0521fa43e2b429b1d36315ea2d04598917922f633629b1d25d24ca281c57d9199199d4d869ad935ea6bb0f049ae535f96822cfc8bc8d06a6bb281c8098b4ea6b749749328a07136228fc7928b36a6b322e45714869911621a24bac0e907b219844ba5291840a00fa46dca7b162a2ac426e88da996744449484869805e22e45758869027600bc45c887b0f4a32cc30c869724fd4d5e7798c84996700bc3d287b115b22b8456b8cb315c94d56644889908060e1c06287e919121fac7828c7d0c1239447494cb3895232ca9a9c6ed199d4d4600c811ea51f4a3c561534f94e62be469d8aa8a69b20c4585400b80164ab29a5c3af15414d2611a876ca68f2b645468cdd14a54d162d98564a6872c6c5c18a62933708cc4cd4ebb860a066403745798af23aea9a0c5b70b661264045533f85fa0b6a99ed2d315254cee6838b46a2974bb48a592b92576372c99051b1879e46c26f6c7411bd94ce60de81c702b13bf600880131dfa257a99bc3cf044a0e3216fc3cf05bd4cd65a48b3d257634c2999c3cf070d4cc68e78ca115714cbe1a4847ca65b40d444a532b96222c8463d8aa2a6530de454653278d562262992c013002a257a98fd31f15e94c8e30f89f1071208a485653219caa2d4a98fcb3d160e333c58b531d95d64c6e93f91791caa2b648268adea63326dc55f5317968a2e9458842f580d20bd298ac3d502b60a9c1c653138e3a2b7a988cad709522b82987c10f00794c3641590150622215a128c2512029348e6918eb2a6171ce45d1880d0ea94bd62f68e2ca5d31ca429c4ff38fba321c97e824106663fcc15452e7864a082413b52dd8fba2b92967c30506020aa2965ce81204239b4384870b0109425684a90ac86df0dbc3ac5293940e2cda8a8d141249e454403152818c7213a41e18d911a02496a938c25b225149b64478ad4812f025c15442d585aa082a933c19d033e0e1a932cb0d140e2c4292ecb1d140e2c8292cc0af01ad495621292aca49f197c7e849af802a26ba302c60510f148e61e7822f055100be443802ea46b0f0c6808d9125b90a0e4c88a1f15f220c41418bf8a46313747055209917a2ce28f7cca310e6129265ccbb518f905be06d8ec6805f00bc5a1867316b2222c5a58b511062290c4da828302dd253602e8b77129a32e28e2c83b09c21dd265ccb670b9e32e2867c24121770eec1d1503d859e47ba2ccc5990ee93b9635a8ee4a0030eec27684e9222236449484feb849620f480a4ebb8afa1d52731c039006e1de2692c411200133963578fea933f195c75d4147893633940a346fb85f234922a3c6b50df62262150c4ab0fee1d52141ccc91fda32cc4bb8b8d0af20bbc0c9859d1cc63dda05dc2191fd900be443888f1116457c5a58b5916a22b4c0178b550fbe02ec3d78a852472061c5508ae90776439415091bf215a299c30f80c525fa321c1408283048204cc07a83a685432d645a88b5515d21f7c5878c890a8e0a8459c454796a22d543ef8b4b10621d0458f85ed07db0fb46d142a18776192c62386ff182618e4816811b02c313a402040bb910e2d644458b51005e2d543ef888f22be19cc3df924b207a08cc3b680bb077a4b6c4cd9209219e4394213805f0b0a1a5481491e308aa0a8205dcafd16962d44418874113fe26d48e28abb10aa17042e3816f23b2360c3e687cb09a2135c12082b50a861534320820b0932251c01e80a7001100be4478ad3110e222c8af87a90f4e42ec0178ae90776439405d8e0d215a47a430f806f1c0a03a41168fcb133e40a42ab8e470d2a18dc92940bba2be222c443888f15a61ea43d390bb005e2a1457483bb15fa2d2c5a888310e822d6452189ff136a2c3c2a38b390d56394441a816f23b222646448f0509ae136c120840308161fa446f83a7070e2ddc63e88d101ea03145b38e9306ce058405d402f950a2d64550804708120d6401791c4a42b323459d520da2220e92872c06d21c94826867920325b548165668831159d47d65468e3915d547a6071861ea39737bc55f51c18d6a1acc63e51bf8cbe2d728d8c233176e1db28d3c10d0079468e3b088071f7d41163a187748a4b1904292863a936f38e454642f581d64112017c02f14ce0ed417a8377161e03144db517388120d641f944ff8d7613fa8afc75f028d452e57f911b95da1aac57950db95fe1374590504788b2115c0095045a15a187a81ecb4b15fa2d545ac8b511b96352c58f86ff167140e612d8082a06f11d439b501187a2436a7c2c6bd2235) (ReplayFast.packedGroup 6 0x4e4e67e8a92a71b22e44b7caeb271a232c005896f116e4e4c1e08fff11063aec331872f0d2a493444590e51afe1d9a9c9cabf15c62b6456d8aa70bda0d7c7278334a66b08cc1eb8fc092df2afc005938d12de2b6c9c98ae315ce2a340c383cb1106198c56b84dd19da0cd27ffc6671ffd25be9c98abf0ce625bc5718ae715b2263450d8adb154e2a342f68def11321ad435988d71c7231f447f891926694e4e45b938da71a2baa9c8c0db070d4e3e1168b92a71b002c4658ad915be4e0e3558adb0bda3fda9b1c3d913b545ae8b59218a5270f844ed48cb919622ec57588cb11764a4c570533586be358c43c83f30162284c12a9060a5272b8c94992a4a66313442de8536a52722dc4655281837602827a5c3b51e953c0e1068f02a37f0ec452948cba706232c6998ae31a662bac699932a91974e0c82e88cb1189417659d8b3125262cca699c3d307ba444a465c8cb27064cd45a64c83a0ba34ca465d383237e444c9988ad51372280c5238b11168a2d5c3468aa30e720d649b3936314d203449408abd076221e43028f6f1906086c75088caa5032c449c18ad526ce4a049c5c88b21414d9e97a8b20a66346fc9984a05940a4aca9b1c00b181d4cc69c192650d56487c5029330a503194431d86392502047427684e908a6263a8dfd383237e4d8c56a8b11168a2c845ab87390bda21e40408c1f06be4d9a8dfd3830016220c32891bea6c74e0c932936327161aac58b8a5f22f625129c5d25d140e26c451f8f24a6c74e0c9b1800b1b0949969328b06a71337bc55393879cae29c29c1c8b927062b7a75dd37f070e0e249018ebaa70b0c14037538391722bac45c93811172222c93f53818d562b629bfc0bf032e03ba9bec88b159d4dee43b9379970a0e1a9bbc8b915b14db656b8a5326d30344697400b910e002a9b0c11b1f954a1656092f515dd483e457920ea42b011c566520f9162483a730c8b115cd21a64588ae280174a14017800b242a457c7798b331cc221a45a68b4911162d1c93d8d48a50b21a40058b4d16922b3459e87ed26c238e454d4e079c0e4a129b0c00b169a2cf4017888b168e2b8c9aec3d320254856017800b10d22d244458b47242a2d343ef8b0919122cca90ac8bb15c512c61d783b5149d002e005802f09621eb43d588692386222c47d51c3917646524cfc6ed0a5912c601791c3001621a44cf802f238612c43238869111620648f8813b1de6186434b889516ae2bfc3469214896300bc8e1800b10d212c44cfc7b72226267c9abc13b111620628fcc13b0c3112c643484b1001621a490f888b23e238e48f251c3a6ae00bc8fc87b7001621a444591f12386414426888bb26ba2d143468c24a6bb26dc90f51c3896249ec9ae8b3f1682470c57a535da4ba281c8c58c24a6af21a401791f90f6e46fe4459179a37e4bb48508a0722f14cc697692b2a3f3002c43491f8a6572b9c5038ae0a3f3459c91e921f140e420a8dfd1f1112a428246dc32b04ed1a364138b5689632d5c5a28aff16420d06413903e858f4cac53442838b22207a005c02f0962002c8af90f911b600bc00587ad10d212c48af8ef3111649043d58697215a43941d683d3058e2e6c07a8341157d002e017868d07ae1edc25888691116206409d8ef305063ecc36190ad00162312141cd1f0ce646d48c9927b0506308c92e468d896200bc43487bd0cba236c44588190276186430e80e3237e0f4c36191bf21b242b468f868d070a08a492d849909a249ec3ba51bf95c24db457548db896200bc1e088db22be439485690f990f6186246dc02f096221a41e0888b103204ec77988db0cba43448df86190c3a27d436188c523d63f2c87a81212002271287ac08d08aa2f961388a1091b7222c40c813b1de61ef446d8be523253bce35d86590c31236e46d8be59f661b0c85688c5045e2f9246dd35d236912c644584b116a61d044348b57104e00bc99888da8963236c445802f09621eb43d588691de606de0db88bb20a213449b08ced15c906de9b0936924f64d840db8d4b1f4906de9b08acf13ee2a049908b35156e2264733844306be093420683991c361dec42d8cd90e4606dc1d984db06720262779c02f11b612c43d687ab10d20f047798d15205a08d47e5811b26ae3bcc1e088bb0c9a47e487a90f9070d4d5e434888b24f600bc25887ad07821eac8dd935726d32be488d8d06a6631dd42689330a6af21a401784b10f561eb444583c111b649ec8dd8ef3205a3f2c08d93570fbe225c44a84030d2e0e1c07781970d2a28d499853579de62a0459a8a631cce010c998934f89a21452998c87b0c7146ee5688b4f136227ec51f8b0d15064bb49aa8b3691b7222c01784b10f5621a48c9888b005e12c43d687ab22be21a433993570a4a236c9a7518f91762afa46dd27b11b6324c6e5937091b72b445a78741266114968c791bb0e821f7c2928d4b11b54d5e93d935726d22bb45608aef15f217b49bac74126e71f7c1f65369a2964d5c93d83c126d24dcc562899913c62c0453b8b1b0e820fb42f985f117f239446f68f8911a2136c4a1854ca6e713749b980f51b962c2c2f6862aa6e74c049b8c8bb15c94da63ed87df0eda2c2c58d822d245613749b48fcaa6af49ec58e8b4f18762bea8a5d18f229646ea980cbaf04821c5a8a5d14b1a0d46ee9808b1b10e631028c7cb1d239e)) (q (ReplayFast.packedGroup 6 0x463a717c8271845288e43488bb23cd21a696d90c3144621a45118acd27362d32511c8750dc61ce49cc88b11446274c562898915862b249778e329b1722e45684a2394464b4c5904a2390e64e6439c874111720da40238a230e8a1d0c43a86e31c5e362c98f87ad2746282497a53a390e631dc57f4e2f9dee0da477389b9140629a463b8e330d524ad476e84af01f238ba511ca2316094e669cc933d910e231297acc7715e5430e8618b0916324bd456650c3a5b60da49d193a5267a430a9d2c8b90dc64e949d388b10a5b2b442f68ad525de487c29687ab1fed4e9e97a93a591722b0c58288b11447288c58853a3957e479e8f38ad89b1719a402587b71c2a1c4c0e481bf1b1525ae0088015002625aa9ccd399115a2baa9d0c58b0bc94e6655f8ad91dce2b7a9b0c5f710f14cee1a482311c554b6e0db8b4b25b63bee3a08efaa5b706dc5d1cb0f17462b4a912c0d30d5a18225d1d2f5163d20e63f8821b174501fe41c807e9f471e4c7d14fbb93063eea8f6c01726c143563859224a127109c84946858bde1a1271bc05f21a92fb620e8bec929b38dc4a64fa99c6e3ea275bc09d1d6d3e8e3d591ec99f300e467c4d679f46359a96bc3bb25b53bb62708eec99670eec659498f802a263a879c1a521e511064ed844080a30da40284efd802a3bf2915c601245544662769118906b1d0441a4c47877e311a768c26d1da14b2e1df92caa4730d2491c529786b24a5a86ac30921a944de2f79136a13f164484f4ecd84da3b3295dc6c50c31415e2299056a1af0eec6284f778b6a435a2b6c56d1eed3f2630b8fc880bf0c2402f4e2b87b638aa902c0ab0589479e97a8adaa3772ccc5a48b4717b62bda6dbc8b1154d229e4538db71aad392e8e78b1d14ca46647255195a5ae2ad26c3c2350ed1345656f8ae517b62b5a0dbc887036d2f6e3ee8c8c92df361c58041b7801625bc0db864d1176220c31d83ad01ea2f6c1e0899297b725bc00581b70c9a220c45b88bb17b60f2c8ca4bdb92de06dc326863b01ea002c44188bb1a2906de0db91bb078e0f741e9888b242a011c5679205154a2f6c53751bb92de06dc43f863b01ea267c1e08d15875a264e55f88cb9ea62a9a0dbc96f1196002c4418dc90caa013c4c98d2323ce22e444581b7169a2d5c5a991bb25b64c0468a93610c6a00f411a93991aff1d9c6bf8498a3774e3492041b7a3ce22e444581b7257635ce99d8b48836f232c4b78dc90016479c45c888b1326348c4418655009e35cc0db8b37166a4b6c68a9361046a341c6d1869708060e1c9bf80ef0d2a01ac926881d0ecd35ce4b788cb0016479c45c89931a46220c32a8dc9009e49ec0db92db1a2a3f2c9b08235007a46ec6b986ab1a0e399c42a87db0ece4e6692684bb21b201bc1c38197034a1a526b9cd7315d94b6e11992db272f11cc15941b79172220c32a8dc9009e06dc9c6cd2304660acc157834304ed4d565768b0d24c62c2a8f3caeb15be2afc571800b1196264c4458ad9213a2b943558831131a286c4eb935514e144ce99a8ae50e8220c45538cdb14e1264e4b788cb0016220c32a8dc9009e267c45c888b24f644cc5a68b1116762a8c5ab8a6915fe479c5a985cb1326476412082b122d711ac1d14993969a2d4c3a08ad506b2291c50189b9157a0ec442a87e10fc63ad44c98eaf1b062dc2899c96f1196267c45c8dc9111645ac3dc937515922cdc8998b34a6eb1aac1ce516b933e22e45618b051522288e20491dc933f2b648b58aea92df25bc45d899e93532b0c5848b0114ae2aac43180ff20c1267e00588cb133e25bc1e98d2313522d345888b3b164246742f68c7715fe020407a9375157a288c5fa5375962217b466589db14d126a69c689a926a74ae458e8d07139d26a600588cb271a0fb44d4906300c22824599888b2295418e1f685ed111649ec8318a09166a2b249ba8b32a50b33ec9bd5063966e4bb48cc894514c926a600588cb271a0fb44d48a09159126a600588cb271a0fb44d48a09166526a600588cb271a0fb44d4862b025217b45f78ab106be393c77b4a239f96119c4efc23325b50fb65848b0d104e2c0458289df144626545618f1111162c2c8e487df0f9a0b041f68c9b8bf2326a691c22d1f812fbe4c186ab0dda2fbc7828d228c5717b43158ac9154a29443768cca8c5717b43158ab523364b5a315c62b06be293c55891bd273d18ae2f688791fee28248de8a5d088603fc3158773073126a65048b36933f267c56a8b4d16222c84551835920c5267e4b788bb267a25bc46589a911764e64030899f15362a4454b9353151d267e4b788cb135222ec45c939900c24a1456492ef133e2b42942d28525762ccc5a4919b272b336457b5285a72a1d3444583590bda31049cb87411b964a129cad39515854e664b788bb27322a4454b8a4d0d564e7e3768944a73325bc45d939915864bbc8e98c7914a14e664b788cb117622e43a6939511164e629cec46b05614e661ac9399272d4e6e95d8cfca733102467e8da31ca94e5e59b89b113f64bb48cc8e32a72b102458291dd911648da4d4c96f117634b44d48b4d16222c84831c5ed1c9e3aa24d4c8cb0e9a4e3444589a8941317b450449ab8cd2418a4d4cd2d23ba4e549cb89a913e62c2495d89ab16654e5e9cb8a91161a44cc58553978bda393c9908f2e935726ac54d5395a572) (ReplayFast.packedGroup 6 0xaaa9e6cb0b166a32245a953cb802a004c9c453c99d8a2be29e3ca9906ae2aca9cec78d0f0e0cb442753758f42098c3c65355904a2c2a995c8830a4e0ac298bc78d1bd61e1a315c7a109f62e3c31545af8b6616bc3c345b78f1216dc3c6462b89f600fc3c641b783fa18ac37f888f036d4c1e6998a68a5eb1d043e652c78aae164a952d2a515c5496e56c917995b64c1c5535039a4ba4bd27bac0ff14a521a600d8e708c5707f444788690c5535463ef92fc9a9723ec3b3858500dd2fbe5f78b18813f0d5c04f4d3394c229945038a5e99674cac57148fb8ed60c1c3b34691939e2ad21f6c3e11b8d07f61f6888f036e1c2c3848bd7111607f432888b90d224c5c932898f20ba47c440c8d331ae2220c09d92c71aa247b4229804d1eea496c27485390f733e7c24c469197ae0fb40fe88b9111e06dc38493c683fb2f5c45c888b17ae07f44588d4a83fb223c44583ed036e1c2c38486e317ae22c40fe917907ba371c3d68655009e4e943dc8691041a0abc81c85248f7349ec582935516211a4669693130f7245c49ba8ac914ba102404f41fd97ae22c444583ed111e06dc3858709078e07f48f688fb19664e64319863711061a448af849883fb0f1c6e387ad0caa18cc0278a4503fa020c9ce53c78ca2372495e87ab078e0f4c1ee9167242a011c026882714de2a949d8824d09a21dea82cca9b1546416454c53c581a20dea9e1c3b107214b1e6449240a2f33e94920917122f22c249638b0aa78326b44fb8a3b16f14efe4d289ef14662de29ddc59110394e26020803d0c814c5e4588bd6a6272a8c55e835715462af45348cdd87623372969c27705614b2e08a83cd25a639b28a6c345226709841584bd7911e06dc371933d07da4eec4568bd725964534445913315c516c62d88aa6a2671e94899514da7121ec46ec8ad715c64c5c32a83d915d62b7c56c86ab15c24c4c25481cf229a183a9c4d3ad15c64c5e55f8aa714a629c41d99388a5972f5c99e93bb115a0fb43d98bcd277a0f5c328804f0a5a222c98e4bd7a67a4eec45683ed111e06dc385870907822f5c44593bf1a3e4b2c642820d273218cc44187b126364c5c56b52cb8caa4b2a9dfc3c10f4a348c44186331f952f5e3d98bcd0c662f5a9dec7b3274d4eee447899f115a4cf29dcc11d0b994ede1a282b0a76b2b948268ae0a5bf4b7c56c53b390ce0ac29d8c53f0a7a161c2f253af960e218c60f53ad87b2303a9d5cf53157d4ea63db93a787c2303a9d2c7ad07ae14b29cdcb31166e2bcc5dd8b349aa3194408a83cd181e35449cd5399a7322eba9cdd2cb022a0f348f691da97af2f5c9ccc08517e94b8604190faa3770f2c6bd51798a5e490435592e09a97352c8bc927b23754356384870b0026435268acae71a2a2b823b7c2310edd4d961ab8a4ca5c333649708af6a6b72b8c5388d3b15c94d4e44988c4a66b0c8c15852f5861210ea96dc58f099d4b4e04283a6a58f218c6435041889a410295ec3df13b5245e43c860706c60d8448b52ab9a0e2b92953d36516ad352e5a08b3d16622d1457a8d4b167d49ae22c811717e949969328b0890232044603525d80d601a440e519380d208d45ca514b8f5a4cd2831c76d02761da2822c35b1c610fb644783ec9df72af40308afe9c5f31ec5fb80f91c5d3bde26f90449d531e941434e2f8d5238c26c2c35710f135ce35681d383a61c72640c66914731edc51c4c418f6236125f7d25d162d273e9558abc8c5722ec55f8a8d0c5622bc57181b70dc62fbc3a08c410782288c6408ad7199e273a640c3c1144621cc9634c4197de22dc0db8ad915b62bac6f786e310ea3d6c3a28743131a275c50d8aa715ce31040828b7311a23eec35986b511bd3106439862f0ee641825f7c1b70dc622dc5f783c11446310456b8ccf15b531065808b0d1c5e2bb25f7cefb15b1288e33189d88c572b8c45788b7254d0fb61f68b0f163e2d2c59c802f0c561ce45a1888714122d62315c3ed163e2b4c5118aa10c562ce44438b0f0bda2d6465086ab15760eec8614ba38f5e4272315c3ed15d114b61198d230a4b0acc157831f04ed0fb65118ba30a4a21cc43a88b107da2ccc5848b1924d62d343a78d0919122cf424d87db0ece1e944458d7287db2e8c511852511621d047548a2317461494296874110e618ac4e783ed1dee2fbc4458c4097df1eac504462b9116347a296c8b9174514962928b0916322b342f688b1169a22e45a4888b168e49ec9b94525836e1b8c5f788b111721494562852d1585149645888b90a4a18ac59d868d010203d46408bae8c5722c49a988b10c56452c45893630f56418a315c3ed1162417444591f11911149645888b9036e1b8c2928b2116222cec4dc8a470d1a2af42f68eed0102189c083810509be2dac3bb4525917222c49a981b7117222c4371919307da18ac3d587ad11161492315c5ed0c5631dc6508aa88c574d8c3155193a6b6499455985ed19412fbe0db86e315162a4c54b88b9153e22c45488aa317de1aac4a24ba395c62e8c95e933ca297222c8a59192a57b22b456c873915c21e9456f938315d52e8e5d18abea3cf29c45008aa69747288c5d18ad8a1874a1443c4ba3836e1c3c6a686e3151a3bec5fa8adb0bda2e8a77dcadb0bda4af443c4ba381ea18a2511c86916963bec5d1886990d2288c45d8ae30e820cd2511c8691446)))) (q (q (ReplayFast.packedGroup 6 0x2c7a21ac9ab003610d42f592e31db2100ca4c4ed9844a45da658c5ef0bda2c4a624c5db0a7217ac39b49ab844a214e21491768a07133406083db0096140c04781130222076c9c68cb110a6006c76c48538a0603041ed81db11d24afc02584cd01ca214c29e8497011e044c68681110a4a08bc037858925c6176c65880f5180a387ca484503899a03041ed804b135623a4a4785030b9a13b4273948d002e043413b847b0561140e060948f099a0f6c02583431c560ac411282610a06043c2748637271126ae26680c107b6012c07480db01ca04e44d592bf10a614f427384e90b9a049c1a191329357006c1128d231892004ca4684ed1da9214e95f84b321b201bc1a49494899b03041ed804b0f46529c26685cd09de523c29f80db0b5a306c60c8126899b1e8c1ed804b22a6030408581c703b6021c47484eb01ca14fc29e8587071b4364997806e81830f6c02589ab0f46454c060808f2946529486c40c180960f6c4d587a3294e04fc329865f0cca19a42e684ef0182436426694a1071913363d194a70b9a13bc4298c6d024e006462884cd0a76176445f40c193561e8c02580c1293d529e1318343056152960859489010d528e09f89ab0f460f6c025915302860e34a4985cd0216071c043847d09d65286149878ca93f13bc885c5d10a75030609f89ab10a61e8c1ed804b22a6197c33286690966163c2c6803d291603046288387086a1e8c201949f117e442c707549f868652642e693eb0d29214e42984c11a215266a4c8b58a93b2cac59b8d41163952666d088989357012c1ed813f293a19a44d59499071a10a4111549d93361ebc9c6549987b619a409f89ab0466314411149ab82860f6c025834d0f6a38947158205292a43641128233027e19a4a4c803d293a12cc4d58222a93b04fca4dc3db18a126ae02587b50bba26ac29d5499846604fc33483db0096043462882230f6a17744d58225046614ec2c78c5104460d3443882b1065a09daa4bcda10d322cbaa4ad493056211f41d08276a927024404683430562021423e548f87b6012c474853f0a7a077c2c38c4ba1b2450c03749ab87b6012c4d5810f09da13a4089803d189617324d5c3db009626ac1588e2b040a140c6a2810d04c21734273948c8a0709dc048808d0a0526ae23d89ab291d52465878eb3163d523e1a683db18a25044111548d807a049c112825d055d140e2818019024d522e08581db1b1d522627591569acb35941328eac86d73fb410987e70e7633244bb857906d6104443c88df1d161adaa43c7950ecd52161e98e0ca15303ac1ec86612152056aa41c10f22421e3a8e0c63b022647024dfc1f106220ba44df5481954a38e454440298bea00a2a3fc2410f1551f63848631273906be0d781ad072551ee3cb9410a8ab5154587546f954e294c1af946ea8f32c443c9879f23e250ac5a28c7315fd51de3cb8ce6a8eb1fa43f588de9aab0ce4473459b8b36355442a4f7b8fe63deaa39c01527fd514e1208398996b2b64a298ade80cf09ac0338cb4a8e32c34a208854a8df2e0c56d546d902621c29e5c7910f0d470600893ca9f77260c8e08fba905720aca2f546b841209baa34ce2b040a09daa33cb7311a231f448182b9080a51960b483f6a8c70be416c546184660f541c2545f84aa4052a2ec20d20c5516e1328e3ea8b31f8c19d8856a8af097c2db5451a8a22b92a2acafd09522d0aa29cc8915d5514656b8bbb15c124be5ca823100dd1bbe377892ea89f1e4c98b50e790f6439aa26c7a11f55512e39d8ca0a8933314570544799422aeaa22c93909c5510e59a8b31152e331453d544192c22c32a1fd39b160950f65828cbf162950ee40d8ee8a8730f24025914ca147017c8515437968a30945a6543591da2afa863c7af218d50ce5a98b571bda2d32a18c231055550be3ca88fa9b830f6c6e0542d83a238425cbca41172e15b2a15cb530e762d12a14c4eb0931509e026853aa84b2a7454f8da31545508e23884751fad50865a48a9b159a4abc59e4ea7846a3a9a9b0c74326c1507e7378870a83b0904610490d921a2d9aa0dc34b045e0acaa0ccdd902a1505e1158768a82b03a41c6541386960acc1838870a8230f5484e540f8b5e34643b3925d1a950c2e1a4847d052a0c2aa06c75f02752e365c68ae0989f2d5c5a98c4f16894a8e9518ac8a4fb49f45754d2b83b634aa3f2cb5116861f945ac5403a8062baaa05cc8d15ad502624b8786a66b099487d4d4f818a353a0cec1eb033a068430d52e1a5c237ac99a540781ba187284ac6611fa203a41ec90950cc20f645ae813b1105501632e8c04a8072afc4768a8ca803206409d4fab90923eaa9ffc4fb262d4ff65c98e71046e01b426353fb84ca0f2c7568d64a7c316dc27785d727c14fe62d78497262d4fde3d08265079641f43c68b8b1ac9351e6a389f0a7eb1c9c44153f38fb61d9c8f849e587b227929f8c3d726554fbe93381eaa7db13d43c34c6798ce004a267c58d099d4fae2da85b90f0d4fa6191831f0f110ca619283290f114f9e5708ff515ad4d569aa8b0ca7cb13e482853e3912a2baa9f0c6630a7e0a7c44153c99fda4f229efcafb104a2be29eec78510e1370e0358dc2a7b71cec41287caa7b34c5c0428b8b0f114f5e197884ea7ab209462753d3807e01043c653d189de42425b6c4f516d94f3e1ee82630686) (q (ReplayFast.packedGroup 6 0x44bc05e801913fb2e6c4fe863c816b3e9c5df8d3d017a046405a87111c2a16e414f90ec98a71984a0347ef8fde4032236cc3d08da39b2628c23500dd312600d8c45840a393226bc4d709b62da20e9c69f03a506b62e5818d0e4206b404c81d512122ddc3f8833710b930d67d88b0e980f36845978b3b0d322c42294c5291bb126ee79987470ff526ae5ba835b0ff623263a4887890d71b945a48ccf19022bea3dcc3cd0dca1c543dc8c8115f61b3c5868ccf16921e846b246cf879a36cc0748661203e220c14c82a70746354c367815a8f7339841e687150f72005c00d886b1b6603a41c492911aa62312435cb570d3a0f345868cbf018a0e1c429c403130d1ee63a68e6116ae1a741e689f1018a03a465f8b0c8e2f36cc07488a91aae12fc31046d78f424fea367d33927dd17ae464860a8a5716bc2b2452383921c4a266c2b1055e0d2411e44b398362d8c22a8b8a8293030402583db294e11ac23682b101064ce40e386690cca197c3298151029222fa185c4eb096e14ea13bc06f17e2301a0a4c0c5110e043e5878fb119621822060c04b07b6529c00f834d22b238ac04181db018201a418382f9060a08c41859339038e197c0a880f1210e043c3c285212825043e29d88651bf50306025801f069a0f6c8ac8e2b04be0304037823d021e4a4427584b70a7621aca43410f87b60364a4540c180d601b42ee823d0982206c9ee853a803f0f6c02580c10a4605243d194a722a609dc037801f069a456471584b30106076c0a880db021e13ac94844b38bba527c421858f10e1007e06083db003e036c6c7847507b64e4400fc01f0a4609dc037814907b6012c3d19153294e13343d184c10966022c29544cd803e148c13b806f02920f6c02587a322a6529c688949f099a14ae043803f1376007485882b11dfa2084281c33310ad1336291827700de012c0a487a32911007e291827700de05241ed804b0f46454c08588b30a56526c06d801f09d612cc29d427782921e8c3674149821619a40258503116605243d783db110a2d445aa8b4b1fe62d0a0a4c5031166148c08586530cbe199433483db009605241a4806f2936036c4d5801f0a5612cc29d84d116b6221c70f84cd21c1052628183db18a2148c715822f00de08941ed804b0562140c214810b01b60524948949304ee17aa295c4290cca14ac2908f9f070e126406d801e8d272c445908b2f0d3230d22f5c4b3002a139c885450387b6140c06283870a06031406083db08ea363a281c10b0ca6197c3328669261109de149850304ed17463d794108a4703041ed80e503be363a281c4551a5510d61ed804b28d20ac2087c3db0096506c03783db00960d342ee8e250a7612cc01f410b81820f6c025815718a610d46e080c501d2036c0ed810b021e174428185eb0d261c5c29181fd005e1b5a38bc6930ba203046e081db00960f6c0ab80e90f4651eca5380151da9148e29186d79a1a14f49d88587283601ba349c0c100960f6c0ab80db021e37040ed85d10a0617ac08580e9018a10d4629804109d6125c34986d70a471edc29146d78182370402583db02ae036c629843501d2042c08785d103b6140c2f5804109d6125c3498015148a073c6868525271a16f4117806f0bba387c390905c8d2707f40178faf1f5a34322f5c63f09d21a4a2e8c10f0182311436b810f00960f6c060815701b603a46e0843518a617ac0fe802f0e2e0d2403785d10aa615042c68fae8e2f1b5c060804b18a60f6c0ab80e903fa00bc06d8435056238ac102803f045e139c8ab806e8daf10d402587a309de14fc2e8806f0d9f08bc1a48e2a8bd702440608dc103b60f6c02585eb0f6e46eca11847b234a4b4a2f5c10b0182012c1ed815701d20314629852396723b64587410f8216012c0878e150f5e1ed43d187b7044505865038b2a821f03046e081db00960f6c0ab80db18a61c4c2818161009603046e081db18a6043a281c22524e2004a087c63d0e25042e0858887021d13365aa8c271695043e0608dc100960f6c0ab80db01d210d44d5801f03b6139c00a8a4509d213ac44488b1021e08cc4428d1f161e32c4a238ad2821f012c1ed80c102ae036c074843510a5042e02583db0182055c06d80e9086a26ac00f842918a6042c037822f22ed042e259853d0a721ed43dc40c18182042c8a8810f022a044c21a8523135600f4274908f0182133428187b7005e042c8a884350a46043c4d5803d09d2044c08a804b0bd622d438845eb812216ac13b8539247212cc037443587b603941c6c1df11d104e65aa8b4b0e2e2d42085c04b07b60304281810b021a10d41c680e5027217ac3db87b50f5e133411145eb885226ac92f92bf045e0a94037847d096644442738dbe8a47133428187b70f6a1ebc111438d899a140c3db802f018203d41ed838d11d110d6060843482170304085843581d21874927858d05bd042e26685030f6e00bc06080f507b6012c0858fd7071b07942f5410b8a061edc3d787b5099a03041ed804b0216071c0ed81c911d203941c6806d086a148c62486d70d9e088a36bd133111e222436b51338016228436b4c49838e072439b88bf085211f41529176886b071c1c68435257e12cc8aa8538886b071c1c681c90f6e1ebc3da80f50036312421a85391f3e162497185eb8bd62ce276cccb1292e18222f5cb2d1a82) (ReplayFast.packedGroup 6 0x4184705824109a24ecc3c54c5f915a22e45758697175a3e8484b869d18be38244c08fb907b21e6445c8e1309a22b6c3768f3f154d384e3c388650a7d38263cc88b915ba186c30c8e1301c638249e94e1393020f641d687991172006c7268241111e472c1cb8aa698bf1a5c5d68fa1212e1a744c083d90f3222e408c8c5f1a4e3ecc07180eb1bee3e9c7098c4318ce2b74447870b23a13e8645c88b7175a22b45758adf0d3a191c3308a53154e29c456d8add076603fc44793aa9e7f382c5294ecb80363932704c4931e7d2eb64568e091172425c5d68aeb116e301c08c879911722b8456c8add0bde3b2c74d904d15c93b2e2788d2f97022b5a5d6c7991172046470493ad111e3e845758abf15b2472c50d89d714a62b845538a7106be0ecc4c98393048203dc5d68ad7095234bc76591ef0c0e033c2f882109f4322e496f90969c1322dc45c8adf1c12046445688b915d6294c5708ad915b6279456b84a91a113826704888f116e22e470f812924b5382645c91c71c113e0658a85ed1609382645b81190f3222e44568adb15be1bb431384d11d362a9c98d942b19422b526f7c6ed1dad35a637a8ed6996335a46588b0097b3382455e43979c3633541cb489b9ba22c4a0e1caff09522d1208cc8b7023208b4751880f0fb61e6469183d907820eb45ca91b7117221fc42f906f0482070c65780eb1a4d070e8db81c301d6186a0e1cadf0386223c0ecce1f24b5070e0e18def17b104663cc8119003222dc7c0889b182a0f049fd8fad1c9241bc7d084f7092613d4136866b1bb21d9ca3981d910353eb645b811910be423a44dc1191136124c3cc87670fb622b47c088b9212e3eb45755097916e25b27d6cc8915b1226e3cc93cb1f5a226a6b4ccb11ad13fce25b84eb1a22226a7c0c1190f32464c12c84bd00de1d9c6e680eb10fe3cee30f805f070d37ae57586a115b1264e6f78e1a91373cec9e5434f8c4e226c59041c39586322456a411982321e649e9914b232622e40e1808f011a0d3c0b590e101ea071c08b826f0f121e3441f885f09f60b643b38c2921da146c56c8f8113020eb45538f531dba2b121a7c1c3011a023c45681190f324f4c8a59193103601bc3b384c10b0213ec74d878d04de49ac7f98890838704643cc93d32296464c45c86311326070c40d806f0ece130490e8d5b01220d3a4c9c7890b6e21140084631a796210ca2741c38f324f4c06f806b115a04648a5878503860f041ec826f024a024419480c302e205cc2b188910ffe1f620e1c78501be01ac456914b0f32464c45c8bdf070e3f0c0cc90970186070c9b18a21024a0cac86441c389f63ddc04885af0d2a0d3c44887ff1ab504663cc93d31886070c08c931700224f646f584f127d20ca4318881b01be264c43f8635070e066406149938f3222dc06f8ecd275a22e44c083ad216203d448d899321db107420050b1818618ec0b987108c6321c445b8e6e82331e64621914b232622e40468119069e42c470c90e11ed239bc88341c38f324f4c45c87890f1a21148818119175e3864870881b0ece18c424d81c2a1c305ac90d4e198e0e193431d46318f321d9c27893ad117222b43188e19130118c608c864710fe18c4263806b03da07340bb8eba8387046422d845d0396070c444888f0c76030c3268c07018a183c56c50b182321e1413790e12291423e41f87990ece4a6c422884319ce464c24984b7097600543c68dd900de09bc60a83c124ce42c48478c61023a43860e58bf4a163044485841d982220764858c0e502a1423e68184b70cd53fce08b817917ea030c3dd80df0b1a01ba7d6c85f19cd3e0645b888307a62b7a70ccea3188608b41c093d31c324c5c00884f1108a4fa4a0f4e1982323e0431d4dbf8f662f32619c2851866023c84544db849a136c414877a9b73225444c8571030a42d26d5cab10dce2aba3b7c6470ede031430d88a18d2e4862076c64701da186c30e858d099200642498e19023e072431c40ed8c8e228437189c5173602f489780ed092601ac26448a1816a191c44183ad07ba03143b788c5009e2a345758a53154e2b8456f83571ede0de41bb8dab041a0bbc661864711060f7456b80b515d626344eb8a1b1cee1c7463e81d1114211247d44cc38d3a223c56e48a18c8e220c1ee898d13ae0eb41c9839101ea03dc1208b9b0c7a3ccc5b982ad0b6a21e423f8867068a17ec27e90b10e162b723b7caeb1a5a2a341bb8409157d02d645080b486a71b9c66c40b58ede3fcc9d3864711060f2c4578fad016a013c1d68bcd116222b47d98d27110e36e46df849309f21324035806d01da330c388808d06a60ab412088891a5a2a9c1c88443157d36fe31e8639039236fa6dcc295114a36e426448a580d601b4076801704791dbe7f986470ede131425e88a51a4e421c118822700de03846fb5087913e1da2452c6d1114a20da7d6c6471fe6220c1e593a71f5a1dbc26182851142349c806cf9f21151dbe7f98fb30da222943b74fad9fe64e9c3238bcd11060f2c7d688b1115a40345d884d115c62b846138ae6a01b03d47f9864711060f2c1d688b11112264a7d6c6471a1a3eb41424ff3915a1eb43db87a1115e22c4442927b1a293ec634b8fb29f5f4ab403742858c8e0a145cd4fad8c8e36fc7cfc08f03923b5661989c49b7f422c08f861b00321b4c2644d0d8c3a))) (q (q (ReplayFast.packedGroup 6 0x84c0018f6f06ea063c71e4931a8b61fec1328b631716071c1d348ab87961eb46b246b98bde400a31fc7ab13ba130c7dc85410e623992315c58f0c31173604884608a530f041c341ad8b9640ea0a3c64709e21e7c69e80839c2a4ec2020cab717762aca01dc7ed1b1100c69d68655037a408408a82a30a5218fa00ecaf50fba2be200acd95160d004e9138011938e004445d89ae802306b44b580130022005497f801d007628944138011002600540d6896b007600c4512403b8f3e4f4a018c1ad12d61c543b880311bee272497f8013002a0044020803b10e617b42fa899712b219749d887ab12be263c0a392ba806337dc4e48ef70dda06b40098011002a254c49885cd01063bb431480310eee2e244e08baf1ea238b44ad83ab089a271a018c96b0e2a37dc4e492ff002600540088041007624c401885cd01061ce43a293250f564ec4334865d12ce265c6658e2f13822ebc7a841ad9bee27240098011002a4bfc00e81ad1a8e28920d6c013002200542828df7035a18ac4ae41ad835a010c0098011002a4bfc00e8041289e257c2e58df71392254c49880310dda3e3c7a08ea5094e0bb442d818d0e420ce445541ad8026005400892ff003a0104a27895f0b9637dc4e4895312621bb47c781ad00f6136468d818d1e320bb471441ad9bee27243768013002a004471a8041289e4bfc00e8f8f0026004400a92ff003a257c2e58df71392254c498803105da3a8442a818d0e3606b477e88d5001e255435c4e358026004400a92ff003a0104a27895f0b9637dc4e48953126200c42f684a90dda04b47118ea5035a3b726fbcdf710f637dc32689af0ca225ac0098015002243844cb910b036e38d42f78699138e22c47908b811fee4c92885c011002600549e94df7802a00440098df6a20f1e6474d50e18c8e37da858c5db1bb91a2630c86890931425e1eb805aa11f220c3d988c4a11318742c68d26a0f7192c278863e8dbf069c36f50798cb63bfa6c0c6cb1b01405e0e18c57165d3f7631b81c9262d3eb61e98a1117ba09ac7094bad80b60f045d64f378c8e0f6485480e91856055c0ad88b11e6d06f61ec8c3d1cda06f49f74fa791622b727d0cb0309522cbc603905e9f2726ec5954f7789e233846bc85ad273926ee45c8adc93573924419d0890f191fee5b184f704ca1e5c2db945b20f64f4c6b0907927711a161e58dc686db152441987ca800b17bc4c388950c0e0bcc0c7857b18fa235402e88f5126e258c342800501aa0db44d589bb10f1001600280ad0e9e12ba342c5ef0c0e15ec254849d0ff626ac06a80ad015621e43e286849357181c2bd8eef13562dca2cfc00501561a14100859f0a9d3826693861d098a1b726a3c82718461bb44398c76993f17d463b4c5fa81a3bca615c661215242548a08fd1171b163436e49f58cb2075a4c0c0690db9125e45c8119027e125c446927e8c6700a452f449780b60f043cc88b9075a04fc08c927f154e20fc3c4824113262afa02dc8b71172125c56f805b117222b4575888b117204fc08c927e8aef22e456f86ed11722b6a265c6e7165d125e24b88b915b222e42658adb1172046409f8981115a2bac32893110c1e031444c8403070d132e45688b915d61e6445c8119027e125c93f8e9b09a23b5c56c4497916e22e456f89810c8e22e426588ad11722bac3cc88b9116e04fc4c090170c8e18cc4f4804f092e0da4961871d0e36226444a818b0aee2a9c4c68e0907d642d235fc88d15c918ce3198497916e22e456f88b91302191c56d88b9023222dc09f8981115a405c4f48647092e1afc70f8a1b13ae2bac5298ae114e22b5c56e80431cee1c740e98c9f001e03d407c8131074e084461546bf95ba2b6c70f85f514a6332c55344979302405c3cc88ad027e22dc08c88b9092e1afc41f927d15c11c4e67d83848d7f27d432389e90d7e1e243c392911eee13ec1c2808f0712223c7c986130d291afe323801b0f0e1e2424984f50d7e1c4c4fa93230c26223c0bd86948d7f27d4323808d04de1eec3099322892f260432389e90f32125ca0485af1fb9125e08c8543115a22e4410883f171904fe08c879911721a5c62f8c15078222b409f90170c8e1afc4fa8d471f42222c3dd8543092e20845c644978f121e1c1358497007d2e365728b8d15d51eee92987bb17e93e8645688b711722b7456f8ed18d3a2baa6a6cb1516421a745894d4798be0f0408c813f0d7e27d43cc8c150c8e405c0909399074e210c13593ed007d1afe62f86338f324fea09fcc5f115a1e6445b8119117218cc9fd8c151a8e04fc35f4d4793ca305432a83c1071231244f846bf982a19544f28c0707820e9c13589f1018a222c98d8b110476070c3054633916e317c1e088ad180e223c3cc8c15023222e46b286bf1a9a18cc3858ed1074d1afe3cc88b70d2e317c1e088ad180e223c45c8ebb1aca046434a888b0b5e3e841d3826b1a8e0064295806d0d7d3e861e081190f32384c633826b038e2842709c9f1017a351a6a6c3c10e1e35345088bf504d64dbc00c8dde98bf22dc3cc88b918be2f34709864722da22b474a4e13915a22e457588b711722b7c62f8799179a384c33088b927013cfe8de8abc9c2722e455388b9116e22b456f8e131987330c5754e13917222dc62f88ad15be4b7c3cc83d7117250140278e0994a62b6c55f86ed01fe) (ReplayFast.packedGroup 6 0x1c6a933c6ed1525497e48d940f1f0a1a52798c3d7046651dc15983031e61456e8ad8882a473301c2658cd89e6308cc7984083810618e2913c6510f5633842788f690b5a4ec290dc01b271d47be3b384bb00dd474607283bf070d471e06f8086a36f205c6c351698a3245a28bbc3d90cce2f7a8adc64d1189455e07a800ea2ab31441c2430b861613ac2f285ad1c9145263d093a6a2671eac13b512f8c32346434a51258b6a0724009510b877a3ab488250fb8792449287bc65d210143d644187b1118921a62db878d1c9a48744344c2d8036005c94887810ed100c61e68e6d204230b401848298cc623122ccc8290b3221522e6c08f0b9936f64238dbca1c30f0c60e50c78b1a187285ec0e7034e186a7d0c66107b203a40ab4f1d89f24fac4e24e638cc20f7c4414c27811e024422f491d80b627943db9101220a09947f881c7045e117c4b4832f27e21e2a251c739094612ac01385ef183e209c61388791cc607ec100867f013a02dc2ce88d1123a250c2a787dd25fa2e446388b989d3300ec57a429d853a337466c890c853b1b9c14e8e2e9c072bec57f8af5140e2bda66ecb2b1f422c925f2cd71009d2e1663c8a52929f4e545a4490d95f634fc5a047d5833601ba389c6591ea2186c77f80e181c2021a2b0c35719b914263798f1c89b72c145819441204d0a2e3b387db0782348c11982891f96305409080870c9a191c31a81b70932227c2a187d5051606dc26d8b271b122d3226dc4db191247249a687cb1615136e8ff8b530e821f2a145cb0516463f8c59d428987823f2c04681c717c9088643d822083d3499c0f442218f26141413c8dd91d322b7c1e98221156211b41448241074e0e8c6a99111070a0e1c1168763257e13cc6fc863885131e4c1e991ed16663a64962877b23461344144822d0ec643d404384990ac218e42af87108513321470191d684432ccc72883690e9a141413c8dd9145e27ac12684db19b621cc43a828906720cec1458a5d00860ecc1468f7d121a0882145c8b11e6e06dc6038b05170a0f4c5f4844085132ccc126877b19b621d443983d311622cec28282791bb20a241d98a5d1e6e06dc6038b050e26083414585090c0d0a26126828f16fe0a240218443041a29744a78ac8931717bc4bd8607094a033c064898aa137222c83f87d89cfb1d0c73e503ba1f6023497050178986431a134c01304d242f4424833093671c1c4d94e0184d238043c4500389ee3f0e31c87051f1d2d862648b61010d3ebe03682cd1f8610027c7c63d1fba18e27a8d08521ed3d260098f418e0e18ec0dd87369e431da43b38235098a01ba77ec0eb0d9a186a6e8c82514c52ede3ca834fa7d64c5a01fc03f111622ec44f8089069e201c0368c07234a1f6c7c680c5176e22545884bb7980e2edc2f78608976f2cbc6448b22869f00fc44f83cf070a2edc183881e807f00fc44f80890fb6109c72c888b0f42119c8828403079e220c45d834f0ca23742717cb310dce2c926e8cc07112e405c588434f9962387c14cc897035b29a45908ccb157900fe44f80890fb6007c01f840305321e849d388bb111632c470f8c07035a20843c384d1069d06b660394711ba222645ab8aff165e06b459d4dd191322c8214cc089113e374472c888b003e0a6458785ef16590a8e5ab8b2b12f62c3201fc3cf2666036c01f90c5010d0a765958fa115e100fe01f9333018a022400f889f1ba2396427b888b19623bf445d8e1f180e50f430494410e350a665ac8e2f161d00fe1e7803f108e0a641c2403fa666036c044801f113e374472c92db079e1f4c3c3878f0f42098c12f82a3007e0a7400993390ac222fc3278efd961e32c47178b589c7b097c1054e35908e212400942998f0e0a643c74e2f968627045c08afc9bef11440094dd180d601a421380e522b6207a6cad1210f0e4d049ce429d84c60a7469580129a374ce40424bbb963e003c5964b8b8f1216dc4274089879e022c2c785850b2247a40448429070a089404394290932448445a88b112c92e264128b548113022c2c7859123d234441e7808904be0894105857f0fae20622bfc79d069a0aaa044c0890116163c6888585079e021ca1484990afe13d489080e90706013c1528b6317121e747a44b89971620625b1c3cf0f424e5a152d11122090226045858f1a2216442c283cf070e0e146d480e3044a021ca1484991712186427a91210f3a1e8415288190cde222c044801303ba11f422a8b628113415c5b14087810e02225c4c3cf070a08941c380e31b52022c2c78d110b221614a1484990c3213448908b8910322eec32c93fb1116387c68d8b1716422c5458e803b1625346e6d28dd10c592eee045858f1a220f3c6d485852852164430c838701c60e14112849922422e2440c8d651717222c5b14b89879e016c45e866e81170f3c70690d91f5d0226045808900252d8e5338b2d15762c7c512c6f519fd15fe1e7838705be017c2c7861e85cb20fc036880110e215fc44687d9147a0b924e4c1e50cca37024e3c2650f3a0b924e0cb0f0d422cb24d7c8451086004a4cbcf2b0c81263e37a8b2e92d713bc6fd496791322d621a8c2f706a1257e1df8e6c92bb186430d84bf01d601ba21fc6571e0d03ee1af885510ae1704189843f01f62d9a4adc019225d028693380a092b3081413749559fa245042c6909a92a7)) (q (ReplayFast.packedGroup 6 0x4fac92b87030dfe0d3c69682630646487428f82ad041a4ca20bcc0ef12e20f2c1ee83ad110e3ef43d08301068609fc293801302f61e243c3824104be0a6c275808702f207b435d8703225d07b64438aeb118a07b428c88710fb6223c8e58397290107b604381790c3218746e692bf03da223c345845b0399149e277878b053e14fc2eb85d911890d0e077818904fe0d0a0c4c97107963ef418087a101da1bfc35d8188868703bc3d0897107ba221c7de830115d61e1c1a1808f09f610de90e895a8687004c9f585af111e228491743018cc20b7e1f0897084ff098c83e40ef836e02f4077827f110e4c7213fc3e10cce25c2077c0bd036e4524077417ba4fa3062077c1b7017a3c5c45c88bb110e223c850935f23e203bc39d93cc81df03bc9928b0c81df4d3464485ed1db62b2459b9373166902f605e88b901dd03ce4838c6b05fe08f2077c887017a22dc98e40bd817a223c44380ef23e24c6457540ef81de06dc3d083dd060222ec16f817b01e60acc9e7804f00261c2c13f40f387ba005c05e81b70f4208f403480f31ae2013ca53905300250b7e1ee80bd036e1e8444788871aca0b7a0bdc0ef017a06dc3d0870909f209fc9f2911502f50c061ee8343117611ec23580ef017a06dc3d0888f110e1b5c16f89711ae251f40bd939d002618d40bc81cc82f7221c85081b7111e13e42d791830d2a1a5c1ce40ef911e06dc293830120fa090405e8d2d110e03bc5348abd25124f0c55140ef911e03bc0db843702f6221c8f880bd11764c62267c8bb1d790c060db80ef086e05ec293888f017a34b43d0830126ea098c9f484eb009e0ac415683ad07ba08349a34301836e1e84180888f2476213c0478b6d27c2133c90586948a4f06dc3d093f71836023c046884e886f006c3d0912126664dd43c682651a6905ee44380ef036e02f43d0888f086e13ac33590a1268205ec29a44378f1a099416fc53502f650ac5888ad526ce2a8a0bdd1f11bfe05ec2048c89152d05ee5288a8b25de474c63c40ef836e221c8f880bd0f42021ca2b825f171e1e24427832327ae0234077817b196a0f74995417b836e1e84a2b825f0f12213c1918821009e0ac41ee8d1481df06dc043825f0f4203bc3268bb91826013c08f83cb056103be0db8087111e048445d8d6123964c6442640bd836e1e8484b8fbd07ae02f421b80ef27d651f49ce866b0a4e13ac8a9808681df02f40778887036e425c3d08437118a0f5c447817b0d2a43f4298801b1aca0e1c16f84030b1a365429a40ef836e425c3d0852b060201ac077853082f702f49bf817b0a632d7c043417ba6fe02f421b81b70f420f5c84b888f110e006c6b2838702f6100c047853522424e7221bc3d7036e3ef43d09097111e221c39386630e5e22ec0279153010e0c0475d86948603155c29540bd87ae06dc7de87a1212e223c4438019017a1c9c331872f1176193475d86950b5e13ec9ce40bd836e0c0400b8b631f1a02f48809097111e221c298843715a22b2c56a92ef1a6114c64438abd1e7e2adc6648ab2886f06dc180801716c63e3405e9101086e08340538887212e0f5c3b88673189e14146b88e4b0dd650ac29846eba3e24d7c44a92b91caa1cec4128f8727b64dcc3ad82c11f0217b40138c1714ae1bac5cb4c4f910e42848f8943f112a322499292ec96c7221c0db9097118a47c41eb888f0806119c88285351ae2225c8504535a3e24a9c90b921328562af4298c23b194110de18081b71f7a221c84b91f107ae223c8cf8389080603140d1843700de22ec5b1804f0a6a35c42988c4f254f225c8ce4c4fa54e206462785430b261a5ca1e92130e3a2c44534812b1641313e9098c4f104a2d4a180c3d7036e3ef43d09097110e01b4117919f21b20c0446282b30cc6013a9a6caef162e2c5458d8e8916394c9600a9324a68b2d3c55c91cf2895010655c804115514d061e58970a64b2c34a20935510a92d7e1eb8b5e8a574c94a04852aa66713dc3c353258b66213c9a2808d27f14c8e1958274853b1c54603829ca28f1eb48a3531b94a62a341da8a70970b2e1456c52ffa5fe2cd2891cad914a6448c5465311956245bc59a52ffa5fe2c2a14ac69906a5016605a88b115b21eb49d380b511620a540db914b00b24c4454651bfa37e2a325f2c7ad274e4e941eb8be480b322bc02c531195ba44dc52952ff94c62ca489b8a9ca5c7097c5dc429591120a5269ad257109e023c69a429591620a547249375110a4bfa14ac8ad016a1eb49d384f109ee2e4c1068233052a13e468e804f20760eb41e58d2d268d0a5627880b50f5a13dc5c9829511624b8c6e35309958e2b0c528913715154bfe45692570c7202d4971c8ad0c9a194456b8ad925c606dc56e8adf0d320d4c57352e38c9a2b7c3288ad7115a2b9c2e58ad90ee2221c56e85ef0d32181c69f849b15c23a3c3b388850fb63af442a4ddf874a0e8c6ef801704e14b8659385ef16114b7e57885ef15d94b6e59285ef160d4b4e58c8c8716354aee74588de8187030c0435291a8de2afa08bc4d128fd00f608b803ca4ff5064335420f841e2c928e4cac315564724650527d8ca21e7c278827f0b723e3a86fc8af159120463d3881085ef2264340840302ba1002086c47d21be01a417b8401111e351486e810d02f9437e86f83a2906720cc3c3527187662dfa935c71d285a) (ReplayFast.packedGroup 6 0x42455c8357147e27ec4d8873919022a0c1d7821906ea103c20888790c0a3e0c4a992ba82172b9c1ef8669153e042c0848ab9053a2d244ec88b116822d5c39c852f0bd21ee6446921e8bd30d7c6508fdf0bde2c748a88b0c84e70814139410995ce0f7c14e80611682042454f8c8111762cdc3dc8b1d022a40847368be71f950426030829d0bd20da457383df11622d5c08490d30e4f11341d18241111a46322f4cae7053a22ec8688b37161a1c9c2f44b8f8d0219fc0c1848316e10a765ec8a9f13ca0f6414e866712e237645cc8cf70e663f4214ecbd9166e2fa414e8b411cc22e3a14ec29d17b22cdc5f48b0d153e279457d8b1d0952331c73092ec97d32a7c1ec89e5053a2c743308301212a2f7c6ec8b2b16821ee44ba4bd995ce0f7c45888bb173219845ef830113d237641b4916711062fa414e9199166e1c740e78bd897d32cdc5ab86970d3a2cac9ab861897b30a740ac80f5111e52725cccae711622d5c14e88bb166e2c745868d0917322d042548f1715f52e6645888bb171f2c3414e8b3716ae2c743c98a0896c708643ab429d853a27d63cf817a853b195414e8fbd1bb22d1c73089f4968f0f6432a8fd11e6e1ccc67b49f593ea2b9a54ec88f15a127d657d8b0d053a22ec94686551f7a4eb43c98b41095237641ec860f018a2fa40ad429d953e2b9c8a48a830caa0f7c5ef8dd91162459c14e88bb111e19545ef8b410432219c55c83af06ae0de40628d272156056c2c681a10db9256e4468b4e853b2bec586888f053a22ec59b4933803613dc4d5490b8f3e13c46dd4867879a19547408b6512163644433490b8caa2d9427c8e8103964b2a450d3d90b6e4fac4504907a21e11543c6834f11430e8487f486b884e11f2433d1210c6e3582393c72727522c344328b2b0d3219541f6890c90cb19541f687bb91160622393c369161a1c545328ae711622d5c97691371656223c95946e9816a11aa2f4c86b1639175e49989371232239c5b9805d17321ba42b9c5fd1c4d0e760db8883281a186434b888718be1e9446289dd1b8e175c2b9888f00163e8c86a8d0d08a644d4120839d230915ce2f48573166517a63d2927b036e503430c90ad05c21a5c44385e9169e28ec4d68b53168e2a047338ab715f22a746a383af049a0d5c58d8899072221546868411089611243f9812927822354378890b1d3d17a634b87a50bd11bae447800a8bd3221c9208d070a5d175e0db8883281a186485688870bae1e944628425046a0e122ecc1890f79175e0db8c5f0a5622dc3de453581d23c52298c65d21e914ae45b81888a4f05e441893590311147e45c8ae48527191c6df418982f203bc443881905261edc09d88871de641748f88189099a2fbc4e18fb2899b47c468f927b1c06308c6468b488527221c077817905260eb41eb83dd20b213344fa8ef3018a126c8ba888f28691336443834b0527221c0778179099a41742358bef05260624441865d1c06147c5a08d471679147e93d903f111e50820c4c88720ba47c468f81888a33136469042938526469444380ef099a11ac40c8179118a2f34a0290950a32329c1178387011642b430a80e3010e155c96392530f7637cc60e91b88a33013c40c8525045e42b428c91e90c3e0bd4043806f0aae4b1c6f985e9111e48a434a45198c2a0e1a266c0ef0cb2220a149c887103203bc1498ef3027627d40628659080605e45e6888320b20eb41e5837706ae1a42149c403110e47c444b829288d7191c21bc88306970f744624293910e05e482e91f11a3e03bc0c4cb45110e18043398b57169a47fc5a98c950b3250cc42a85cb172d05e607788870f420c040bc865d0cb2013c0c4909707ae454c8f88819118a529c14982b3041a08bc85684370706187c24d91fd06961d748d044379a7208bc0438387068742b4075861500de2db42f492c6852711cc5c58293070909fe635846b22090626077830102f2197402786470f4209fc1ee829b04ca1e8407781790c8e1974180804f04fe0f7414d824111720d0c159820d110e47c432c865d099a10dc32e834b03122d3c7f68b4086972bd47f68af8831319640c488251fda323459841898c8e196459a8a6316362adc1a58188899b47c45a2942b0ead0d0e07781790c8e1e8432e8301009e09fc1ee829b0482221c45c91f106660d0c5a992fd16ad0d0e44391f10cb2197421b8343069629741d88ab0869719741a583b114c6295465e8a64886f2a7c7718a8f191a2a5a1a1c6590c020d0c59a89a1145e27ac1b58b308687191c44391f10cba0d0c1a5cab7155232f455c434386ae0e444f68443111e335214dcecb099909fe077830102f2197402786590c8e221c13f887f05350c8e4d7878a85371e8414d88c481e71e841e580f284ff05e407783010482099413f829fa37e2a9a14dc2b1055e3b2c1a5823c84ff2a9c32381ed951a294c56d818981fe27b20bcc17901de1e844b883cb07ba0eb47de8301110e07b457588c5108609fc0c4829b0f1a10dc726429b8482223c8e58d2d07222f64a40427f82f21e84443897107ba07b4462886504fe0a7c3c2853e84ff1e840778179110e25c41ee81ed118a219c1e58aeb075a3ef43c6888f1142186430d851f018a223c156820d1a5a4ca20f6c17901de1e844b883cb07ba0eb47de830113ea3bcc35d88b7018a3dcc94d8695111e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b32605d15315a12f563168bd518154696142861ca33f0f2c847476f8c8e22b49de8dbf11720a7c3b7490991622afa0eac6e70d3217bc2518606835f2b3455f88b9234906ae45c81af158606dc56386e7116206ac56a41af95a20f7c0948acd1312285c330919f13ba29bc5608dd916be209c2e588b1168e2b5454591af158e1b9c34e8c8d0e3e22643f987f5039e062c5bb8c3d12122a9469681d5075e06ba8d7c88b07392d7e38a8b5ea33f467c56651a5a43e46864588ad4a33f22c445c8ad5012a487a8cad095036d1dce43a8773072944d6109913516e91fc63f882171d8946463288c05009a33843cf84f101061ca482841ab931217bc34c86091132063c30388950af6285c1798c7d11fe1a04055816703561c728c1c8bb1591457e135803ca2a722e455f4fef8de63fba8a3c79709663fea002c00512f544d643988770c0944be72c8f20a0a7039c5f88767098a12f4829806ea2431da4790823501d6186c36a90ad112138f61138e3ca22b191484050ff8b1e207287ec4b7285143560448ce6a18f197c840507d846a13048085053a82e037281fc22704be1da43eb820aa03307248864ff382d6030a6b2c3c31ac93efe32d861b1dfe03727d1c3550b521c1431c4fa1859210027c6cb3b0b962d5a5c7c023171d05be433816e923b434448e4ed98c023b62792ca071e4936563118d948b331ce42cc4f5d80363fca4c9c38f13252eb64568f5c8bb31764017436d8036451a01fd097007d05de3a0836c81c7425c5d6408781c6021a0b8c171010d05ae0b58086823705dc04340f18236021a06cc0d9010d037606e808681b7036c04340bf817e021a053c0a7010d006600c80f082fb00640be4017802e05f208fc017023d048600b81208247005c0914f879bd62b72617c0e70d9a30ba79fcadd1bd62252743cad914a62b7456d8deb18f537ce7f18b1298672cbc59d86e5164127466c48a9681bf254c3d680df1cb21ffc4e88df3274e191c6868685050a1ba43668e6b1866422c38389c49be7254c04a895313a2037c4458e59100a3cfc45d86cd0cb2186c34280c5111a0a7c62794351be63a1c2fa8a929e7f254c4e8888b100a1ffc3ed8c4f1e7e362474f4f3f96462ccc78acaf3200a2c5274fcb2b164e2bc46a38b129d0f2b6c6ca8e618dea2b724e8c7ad21ed254e4a9880513a22baa65aca95030e2b1a4e8c88d12a6037c3ed931892a71ffc72c89d112a6037c1e388bb1b76223465a86471b9a1d7c4414cb5808e48545af916692a7201406f87ff12a6223491e49539116037c3ed8953152a3f8c548495393a232d4730888b100a1ffc3ed818712a617bc4468ac692a73a1c1e389529d0f1eac5118c071fed398606f87ff111a46ba65ac7ff0fb632d45868b0915da209c6468d6f9ade2b62532c10b14c932d63ed8805111632d47f181369cbb29e45bf8b269bff1a8463d49d19bfe201444580df0fb622ec44689d1248d37fe06f8dff111a472a729c4dd0ef537fe5718a8d14e22a9c1ab8e529be72a544768ac69b771eac87b4d95a32a4b343148c7701fe29526c8c6cd0e2534e65298a7107662a9a629c22d041526a637a8ada90c721fc39b40df911a396406f948501be396440287ff118a196477e428b94f61b9c53c40df900a222c4048e59100e1ffc3ed914b10c6468c7df87651352436480888bb070e037c1458c53196b301c44a4c5395aa2d345438a6925122af41af92709353452c431915b118a288c4d48c4f96422d34597900515fd26a68a58863118a220c333915b13520a2c06f85a3070d26a64d4895392a62252431c3ad07a60f045758895189e218c4a9c6a115b9218e4318952989f45745844c4b9642332c5344c1b9c7232245484c198c1e39742b0434b869625c260bcac9152e38e459d4be9a3522f9e78b88c4909b4a244264bd99b2234040434b61904e46745b04b99a33a2d343468b6196422bfc9d18c2296bf2b045648d4715892d7619c885682e705cc04349759a46471c1c3495395864a3c70d8aaa8f73079433287368e4f1e5c44f8ce6853b0224a3b410b9cc20a7408481b716562c345ab86a10bde04a451f89fb1362042a0b7c115079a37648f681bd23b5042e0028608821305bc084829d0216459c446852e82df02544a941098cc203a430e81090216049c0b780e907b2198480f8da916be08bc04384b9217a01ba0b7c661002e0064629816f1fa208cc2c68b60824f03a41ec8dd92152049c5a38975098a36a49c28388824f3e841ec866119ee06ec6299141024d042e33087b902162d7454f410b86d219841e68883053a2b9c08587ad0e4e459a3dcc661079a220c4a9829d02121ee458e915f165617d437a919092b703a480c495382162b9a3dcc1150509042e5a0866102120a745a488b116ae398c3de810b00d2039c0ef861b0d2e1b1c84281a716562cdc98a8a9f1e8e487c664895a86eb1984441410b82120a743de83df0cc2042c0748c4b218e3f42085cb5702120a7445d8b3702160dd42f4c88b16550dd645d8b37153e0a745a48f470f71042e5ab85d923e236245954109853a2b9c1ef8109165606dc4ee909502162ae445d90d11162223c889410b95ce0424595829d036e0f7c4ee8b41212a2a7c5a4866902160d5c39c83af1d0d042e6408a8282132b9c08492bd1681042657388b116ae042c094829d1692) (q (ReplayFast.packedGroup 6 0x4f44db8c69835648f40c3918e936f04f40858ae1111a29c45468cc515c9050645d88af15d604f445d88af274e05045708a8d14e2223410c8fed15c9050608581ab247a26dc3f69082827b042c32683ed23d222ec4578fff23da3f0c80184f918d204f40a086970e4a421431d930f282e1f6c9f14141915e193444190031f8613e41d688bb1a4e050406280e701ba1c1c7a8822b25f2500a09ed1e90c9a220c08583ed1ffe47b48018fc309f231a409e88af117637649fe8b9313aa08ac10281e71a3a3e147a093d904d222440a0872b0c6e054c6718d93034610020a0c64d0c7605044314f85972608ac8578c590c763e443b391bf04d24eea09ec64d0dfe304c0a0813d10c6075c7c28c5911f547b645d91db111a2b8c8f38ae4a3d319341f68dd9117621f461b80f5022a2a343a68e8f14e22a9c12683af13d930de61b863aa3b744c40d551d38cee37b28e1c87925e60d5c55b51bf865e4912634cc6906a912c62588a4d07662a228dcc4931ce1262e350898aa31f2a6454f87ed136e3cb455051538356470c02350df8eaa22547d8c49b1f61417e1ef8aa69c2b22e455346f78bea1bdc07e86289bab1c148354d758e0e35d26d7c3bf1b5134d609d8ef281db1ecc14993bd01d924266ea8893121133de4478df099af194c025943919ae076c7408e15002533563538dae9517224c5454997996e4ccc078878b04da265a4b5c84312d52f8e08d840095a3013c8ac4acf8782016a565c6a100092b2602381aa95874ac444848c986c223222bfc2250afd0f261e48ac2958f18f431c8113069d2b1645c8ae0958704545f14ac188a611540094aa5a222257a499c93315174a643f288b923e124ce8f88aeb121322e43f244d9882a2fb41dd844d183a0e8c0e08401064a0824a318bfe838313640e0801689b3445c0e0817c86a72aac7f18aae8633190c27c863883d7163426441af9d5a0e8a0d5c90915aa06bc0d59153265906ae4848ad506a6136455281ab0f3e454c0f58ac3231e2b244998651063124ce3cf8cf286a7463c1a94931879624c21a9cac122a62b4456485cb06a62b54499915315a22b040f58295158524ce563888b159e1f7c65d4353a2a62b4456081af110e0d4c56344d9957e13640f58ac303561e7c5608793159612a48a98ad1035e22c482f8ad489b313644998cd5158a2afc0f58ac311763b745644933957e13648a981ab126629be32884f11176020c0268a5187ba25c2499c93315962afc560915315a207ac56181af1162320c56a49339266452c0d58a6f0f0e2afc49983dd09b2454c45d8c0b009e529c528838f03d62b0c5458cf70ed22e4c3e98d3499ef08342b04a6f957e06ac49984d922a622ec6058a5103d62b0c27b8b93041a08cc67b4933957e22ec564915315a206ac26c8c0b1582172c0f58a51071e29bc499804321be486c9a789aaa1bf07ac5c9820d09b229445618cf78ac22a2a605cdc9244e0f7402644d989b22afc6058acb07be07ac56181af03563c5c6078ac11fea2b12605c1eb15862afc45d83df1592303c18cca09158907ae55f88b1035e06ac0f5879311722b4445d8ac906320f744f48beb21be2b0218cc8b915a206ac0f5879311762b2460581af009a36cc56083190b960f1c67b4db38f261974261853d0a8213bc5af4319917207ac56a8ac115a22b242e58c0b14a229bc02181ab0f2636cc18c8d8b8c8e3c749a78f8e83d7362c42881ea981706ac33081af157e0f7c45c88b117be302a8d0c30123072794093516b8cb20e0411a8765210a18827c5c7691e4208d41168d909b6736cc1e98abe9b67463c0d589e91582016c5688ac90b9606bc55f88b103d61e4c67bcbeb1f162b120f5c1af181504461e089e906021984074895b1b6637640ab8305215233dc088806f08ea07ac4579202a1bf2b14824c6ed19b140d61e083a3175e071c83a49d3878209ac4e94c0ba65a2b52566cef3210a224411482cf0415274e1d18baf1313071c09046af8eba083465345199d9a0eaa0d7d18f18162b2428c81af0d5e136228cc6b109b3242456a41af957e468426c8abf0a3229bc42881af15861a5c0d5865d13d2399430c83d3159640d424d8e9d151514665608ac90d3a2b1c821937c89b32afc56481af158606ac1ee87a1060227a4458804f15aa1a7456384d918da09948b544d983561e841ee89e9060222c456a8ac110a21ba45628a511592262450b89d3154a335426c882526f913662e586ed18aa18b431484d910ee17e428c88df1a422344224824f073114663fa9049112d0c665528cd5158a2b243768a511312285c4e98a8b1a5a0ec418c862d11ae14624a2c205046d06be30091bf0e2a242497741ab959a2b0c0db8ac721be2afc45d81ab159a06dc56481af07a64c220d7cacd158606ac5288ac9035e460c0db8dc9158a387c4a241ab835e06ac55f50df8d421a6486f8ad482df19540b75183957e362c5609183159a2b0c0db8295158d2d7e9d08c28959b2afc45d81af23720f4c4ee915315a22b3456491d30c8e2d7a8e9c1af23720f4c4ee8ac122a62b4456485cb116246bc56a9027158d46e60d78dbb231e2b2456691b914de454c5688abf23a629445608b5f0b96191c4b98d0ca3a706bc0d5c1ab230546e68dc83dd157d46e68a981af0f5a2fac56291b9237f463c56451b9835e27743118ad116be) (ReplayFast.packedGroup 6 0x17ae2f58758921b1a644864b6395f62be45398af5003a2a74547415381ba054a54ec73b16c5255e60b882512ae30dc54e4c5d81763fb454f820d1b8930de60b882524f61e843c98ebf25e20fac8b3935d15cd305e60b8c1ba6e22cd260bc95724f61e4c5a98819027647c438a88950d2e43e472a4957a4f61e4c8f88ebd12ae2d4c45d8df11129255e60b92f08dcb1b940c68956982f3af493d8793104a2cac45d91f11b123b6a606ced115b914d61ec8661215214d25dbc73b0eae02ec1068ca71dc51a363468b4c96bf1934828863d0e0e4d4259fc82124f613dc7244acd835622648e6840324ea3cba07dc1b7126202f407d886a957f1e4c3b340fb8c8e223c0d5864d112619543288899112a100c3ed888b239a3cbc8f880fb0a5221ec7e4876690d72b34595865115e229e443585cb0caa296c0218517093619344498647157e3372566c64710d62cfc586897b159a098259fc6470ca2195443589b715da2cfc52a4a99818a2a6259fd13712f62a3c566c0c510a614a255fc0bd10f63f4a4dbc5cb204d21ae3268b370b661f7c59a8c0d0c8e193458285ef166e16cc31187ed18ba02f443d8ff68b6702f444a413f89b2224207dc3c701f6023c08e920c81f70f1c0fe81e901f62b04864801281f70f1c44780910e1213e43208ff121de03ec89d85b30d2a4dfc81484270a5103ee1e3888f1f5a21ac3c9940f247d02f632386510caa1934449813f25da2b3472a87df104a03ec4db8da1111e06ac05e8adf078e1a5c02386470c9a07f444986550ca250fc44b8793281e100ca3e838726fe1a5207dc0bd1b42223c0d5911b237a2afc35586b50d66297451789a113d629ec1d980fb13062dda566c64d0c8e2b3209fc6470c9a36840fe813f0caa0b2c05ec0bd117245b205ec8931b4202f49768acd1b42223c0d588931caa1f7c60d8c16959b222c6d040bda296222c05e4abf9b42223c0d581fd008e038c55f49b78c9a191c6d081fd0dae26dc35586470c9a36840fe8651159e2afe5869441111639549aa8d489533100c29449b78596368247ec389046a23f41c3400381ae000c902453d89861eac32e85410a7a16a45af4733836e19743998aa7182a1eac3d8888725511cce0db8ae3071e4254a028d3914e209344c982ac8c6f2b6c37186ed15be223c4578ae70c6e30541e08fff0cb2198c3978ad91d761a54445940f28a118de3768adf111e2afc553863715b217b439988830cce294c647896981fe22962688fd920c11cce1d683d90d9734dc5294637954e1bb456f888f157e196484a8fbd14a634e469b45b18c6e10be368842f0b6118de31b8bf101d610c430f8765071518de31b86191e362ba231bc63701d613146ab806f046a46dc1c2887d15d118de30d861f098a355c1c3887f15d116c6368823507161b4411a86d517e2185c3b644958d3a33ba220cecf0ca6044c5db86388597011c156c88f035509865958a65226e2a7a11fc2310559055e16587d881270504326815701261c9436586cd173627140fb8f390c39024e0ab88af117605040278fb31cd63dcc11f8493099201ac03688a51b86325c95f82851c32440c13087a1289a098c8f882ad12d2024c20091f5035509867d9823f092639ac0a08157099201ac64b92bf050a386488180a70ad222ec54688bb263638643268c131cd60314457844118d239ac0628fb3093622341304441917622bc76683ab08ae2bac47681aa847f05040ab8e6b115e22ec32690510c7a09a438287070346004c845823f1f1e4aa211fcf411ee6031498d87bd1ef2125442493d708022bac11f81aa84d3285464b929484c347c4134826122e909a653e8a83192a2a02130cde9146627bc4d28a99278e2c9459f8377082239fc10a8378847f23b48c741e1a1164d44264861c82af193477e8141009e055c828863d0e0a1c1c392912b002639ac84583c1182a07843de826d219246fc3c741e184c23d9c19082a9045e089403784b901e1055e45788bb255219340ab8883200613e40f08fb31cd613241c080870b0e38047a441e1915e22ec34b900915d5055e457864d1dfa0504027887d02ae44ac30e8ef30c322e6c84281c1047e35d413487bd063213dc3c1801303c2021c22b8acc84d34ab4967826104ba48ca11fcef30c9a3bf45cd81c1115e22ec846845d2552078684288af09ee1e0c0438faf1599055e45788bb0282126c79e849300da1b2c2c3858f1cd634d404381570e0a1c1c31b84fd27321e843c181e703c222348fb91f1047d078622d82691121055e3268efd11762e6c9408f28828319340a083d9275a055c7e8914101d21ccc39286cb08823cf44e2415782824eb432688af07b222ec08581570e9a0fb48bb81e11bb206dc4db8d1b15d609f461b8cd3045a08d43b1930f00de156424c84d11d822b8c2d8877a99a722ec0a088af02ae45dc0db8aeb19a60f641c24cd38806334a68dc3d9022a2fd48108c271a3526de8bb88af136e042a669cf87113126de0db888d15d609f67c392aa82af22bc45d8aeb115e055c45d810b15c2223c7c38d3082af055c4578de082af05049d687a11bb2219c32688af03560f6445d810b15c22b5c5388aa715d62b643f684a904fa1d547a9887302ad09f656c84a91d8a1d5413e887320c2055e07a8c1302ae3e1c6694141915e04f40a088bb136e3d063d092a8936f))) (q (q (ReplayFast.packedGroup 6 0x9f40db8353066306dc31b925a84fb0a6404182dd009a0cc41a9827d06fe2bac5108b2a84fb2bac13e8b0c86ff2bac35091cc86a71eac7bb4331866226a456e433181060b743d5843124b50a6604188c50f56020c218833105ba34e444682990f5608b43b4888b0fb606ac3e98d1d04822bac4c9835285331eac0418431111a06ac16e804d0cc6116c1988a23111626ac27584f109de0a64240838b06fe08d4037816b00262124194909b0fb63cfc57544818702471c72c876886ff34e406180f511950a66658840306fe1b7c3b5876922d21f6c72c819f10c61b8c14c445b8bb613042a0443190523052198c88d05ba0c2e69c81ab239629c45538e5715c50b769b18083069609ce44691da8107222404141e7998e126c38d93311dad07666638bfd1f32120477790451c65020e90788870f56421c3d591b7226601ac9b1804d045a079c457830b1162020c60a83c105123f2c3289074810722bc3d59363009a076432884e90105079e44487ab236e221411682dd226610c49b191c724ea14a40f388af08b6076402687ab0ca2020c91384ed04e61b6c198801318e741947f94c5d8b1214e261bcb9f1c25305e1e98455186e41d460b4c3787a60e9c7e58c1b840a494260bc12126dd300e4458e1e97d3045c4344be781d223f25dbc5b525952cfe4038e5921b22a668e3927493ef261c54c897a935b0f4c46241e18c8e271431e81c903c10d2e1a58601135a27dc95e810b069618044d692931442279456e888f23b528860db827c93ef19a459781b7111e279451c923c86970d2c4fb88bb15b219a43d5908093ef23b4582434b82161c54476834b1b362c424d6c5050bde27dc38a8699135a2f9c5108efb16a645bc5a649f78216306c4fb8a3b8d42341a510c10b257a4aaa4fbd1ad167526b69b18aa320e236221a5c669036e223c4f2834b17d126169888b3291db23b495e88c492af0f5c6e348ed93ba23141ee804d0a79052e3d584c317d6052c855452781fa03e45b444fb89a23b5a267c3c721224f442758ac121920e8c1d2915f00250d0e32e913c86572bbc5808b81162d0a8e1e68374822f1dac1028e7080ff133c03f8c3716ad01fe03f9355099e299408b8ee301a20a8c55c832b14ca0ec41ab80d113090a8e03f9355099e299408b8ee301a2224c5a7927b10420d0c8b3945b0a4e0a8a1a1c07f26aa133c53281171dc60344195c88f12f6305a08bcebd104249ec4ab83431a3a133c08b807f021622ec1e98edb1a464274137808d27d20cac0f4847d080648da1a1c4cf14ca045c55c8343163a03fc03f8ebf09f6223c0078c1689f74d140d543439d7e01fc9aa84cf021649ec8c893df09522d3c39d889323e5045e267807f022e224c8f88b4f1d7e1cec4ab8c1526aa322459b866318e64f7a08bc95700fe224c267810b24f62084724811709264fcc3b3925d1f8e168c2944117899e01fc4ab88930782045c8ad91cf163a3054462866324f6208472484d109f64dac03f935512ae309c4478c170d423fda08bd27b1042255c82783c11a46305403f9355099e042c45d8edb022e0d0c93a846717ba03c401e8a210cd50d0e06292bf17ba241c6568b1c822f49ec4108e49099e042c59f84eb0cd501fe44984cf021649ec4ab88211d7a22ec03f8b1d2332045c1e988ed1572274ca4283431c923f04790823509a21d949dd862d0c3e03d404384f524190d0e267810b022e49ec03f89571d7a22ec1e988ed1572274c4f4804f04fe2a0c4418893169e20648f88ebf245a2edc0438c5d084a0d0c44848ed899e299458e919924f6255c4108d8d1c15045e267895724f629945a78ebd117601fc58e91991dc6045c55c88ed104226b4268862d1b4e03d45958c1d22ce516c29349ad899e2d3c93d895710421e2c72482651d7e02ec541411790420ec408b48ed94ca20841d683c71572045e07f89ed022e18b203fc9571d7a22ec76d84cf169e299451f89b113f62fac1d683c707a62ae477183571efa01fa28ace010025133e4ab84cf0a2a4d544d683748a2b20944ab88ed1636145444184cf135b0f7c75e48ed904a18042678c3716a649ec41086551af24f7c75e88bb07be4c845ef8c831d7d145630084cf104a30dc334866727be3b6c9909048899f209428a84cf166914564128c3716a614547718dd10e2a20b4417927b135a4d5499080d11fde27dc36b8ab7076222644768411081e1fcc9e049f7a4f6255c4108825186e2d4c6e889ad26aa1454771871526424e7c58d933301a23af454083b511da2a2c6058caf1a3a08149fe48ed9fc623b41568b28935b14547718dd10e2a209461b8b53135a27dc417927b192e2a0402683b519a647c475f821913f2300c0d58411081e28ec57c814716361bb467b926a9477209451d89ad13ee20b44178d210de63e0c9e04cd3904a2a0438a927b104239246d984d127be399c6f14c978a2a3b8c6e88ebd0e2a209461b8b53147626b44fb882d105e49ec4ab83dd0dd227a458d93df0dda235c69045159ba23af44128c3716a649ec4ab8821192e399c28a8a81204e2ca40c48d111c9208cc24990d51725325e4ab8ebd07a6220c38a8825186e194432e8b1b26aa4c849cf45159ba24f7c0218514991f0cec3fa8ca48a2b209473393df12ae49ec4108d8d0a2931a62688da692af255c61bc8b11d79305e59588251651) (ReplayFast.packedGroup 6 0x25463a487eb12a1268e39c8b16933f27fc4da8b689327393c5a5497f8f520d341e182b292a339fc3e3895092a719e474581f3252d25460af83f68ea30bc4884807c8c6f0f746e3407780ee22ec31b88cb00ee19645738e390fda1f6c5708751075a371c0c3475186d22eac10687690f5a44c231bc8b700ed147e1b484b114da0ec4525407780ee25b403b8e390fb618dc3d28e7500ee18dc20488990d2e232c1ac8d0506f6031428f87a5075a2fac4ee83690c36198445c931b053e2b6c56b88ab0dda2b8c26e8bd48a3f01dc2048bc71376222c28f463788122f1c03b8751137517a61d88f5280ef102403b874d255e484c59b8bc70bd10cd603c816880ef224c204889900ee2b7c5738335181901de2048893113238e42be87db119618042b5835900ee18dc59989a116622cdc47688d700022bcc3d6846b0ed22c54106837b0322401435b463780ee102444988cb178e254447680010f5a11ac74f888b1196102444988990d2e2f1c476895300021eb42358e9f06b238e43ed86370c3619849118769041a34141d88df492a7232c44988ed08120fac5e38369078e254c5958b4922ce1eb42359199163a462c4458bd5169d254e2048bc71196368c4a984a1164d254e44988ed00021eb42358e9f11162be46a38b1a92a310245e3895280ef10244658951178e01dc4a9cb251116484a03bc40907d638e43ed83690f261da41068d0500ee29948b393fb07622ae203bc8cb0812224c71c87db0f261da41068d05075a2f841ac837b004623b444c86b1178e15f4300856b1b46235c78888d5123223d400183b5076201dc91193fb150101de3c98abf097a393403b888b155d01de132807692a338e43ed840916621e4c3b48e63041a297468283b5076229ec36b8ab091971024465895112a625fc77388b913c22cda4bfc95312a2232c5828409117247724a9c8bb12a3232c449836907d6267c20488b715ce0cd66d183349197232c56e88bb1126301c67e48cb8812232c56c8893113222ec60348cb8812261a2b5ca1b148622e451f8409117628bc5e38da30ad628aa3a8ce390dbf222c5454637818a51741bd4135826a290a03ec75100f900b6810802d1cd9189e25a8a150c39185e24d902a8b43185c30888fc8a431e44017451b8f3a00ba274c645228228b430e8dcd009a021c03784e918b9133e3b388fb1039120627184318b3a168433f437fa192477c1d24353860a068c0374331a3e24d7c66493cc858f0b1c4f29191032a1e7c218833105bb2b6c730925a841f083c52f8ab31d1a2c5a163c19501064aa20cac8bb0329085e50387ed22ba22520cac3d3010606543cf81b71162499482e8c07035a0b1c3e1821705ba2d045958b490bde1ce486142dd836e0da46988a33164a2cf453e89ef134a4b6c4138899080649d40628e511ef61a0433f89bd0c1a36e4241815e842f26e45438b4516ae2cbc5a6868d0bde1ce443c84a312a250dc728860d0d0219fc7508217090e16740568f44858f020c0ca879f036e22c416341ada0ba38bc36f86e70996281c5934195810622c41e98cdf110619a40ca81b7260e32c40d68c17142230dc5fa41ad9c3e2fbc6658690832b0f4c441866919be0b7404188b1032a211c1a98e4b035a45ec8ce8e1f25ca1fb4447889503564ae43768480835b222c0d6435395823eb20d6cc071962392c1a580c524ea100c44c81ac8697301c6588609287a2c44581803b160d06561e988830cd2337c45887870f1213445cf8195111603146588e1f180e189c3048b0085bb020c45882dd1e2e0d4c1a5919c86a747c403f834b1372280c5438b5716222d4c590823b167629a47fe8d7328b23ada1a5d1f107a64d7c44a901326410b760db82c7a3e2499482e8c07112a2d145ab8b2f03aa2d32041c7ab010609cc16e834b058e0f4c6e48d2306fe32c41a988bb180e387c267828909b23f2c83a80f5257e18a45668b20899f387c6038cb1099e392c68392d5156d133e5888a69165e2c8455e86f51d190d4e13982c707a637241bf8cb10f56348c04182dd11762f7c1a98c071c3e26ac268851b27e6189c44a8b2086ff1eac163827307a6348c6e4808305ba0d2c0db888f11762f7c0d583531356146c9f9837f157a2c445348b2112fe2cea1bfc37f099e322453a8a57251e3d0c55544cf9562120653d8a5d08df0d7c221846e86ff4b0444a43538f560f4c7e0823506fe521c267858b10390b1e139848101060b741a5804d04e61eac2908353058e22ec603863690c72c346838b0a8a43020c16e834b009a09cc3d5886316220b1c5978b4d1b9217bc1e3852090c7020c13988bb180e0b741a586378c6e20a65868b0b1606365c58246df96561b9c59b4637a5fe341c1308b368a432a8c5a9916f15791206447829885bb09cc16e87ab07a6348c24089530ed21d9c11a84c1096e436454c806e89031eac1e98d2317be12044d584eb0a362cfca4344818f560f4c7e0823511762f7c1bf9487099e14849d088471c910dfe3d583d31a46130425b90d900de471c29442dd84e6223414ccf2d035509f66968a6a84e709f4139808305320b740268353036e2bac5738ae515ba28ec56c429985ba09f402680830f560a648ed888f058e3a1c5488a9520e23f8a163cb2f16420b1c95a8da7180e126c26889a2853309cc13ec2dd009a020c3d584310532)) (q (ReplayFast.packedGroup 6 0x209c3bd459593f622e44eb4581930a2a5a2a7c26522150cd64188bf9090e1f2a18bd267152d083e01d820e826b06ac03b884c8137263c5904075928e153a039c47305620acc12f90a480e33f3444a40578ed6124c5c94055964230cc76b8b1080931acc710402180a6008463a80488067014c010803316f1014e50d8a4311760c5c523809b1416290c1ee8053117228fa029ca4300e201cc02a807500a6015c09a8a370136282c5038a33066a371a18bc8b1148504d65218317026a291c5218715066a290c04d8a0b14a2286a220c4f1088115f6217861f098a355c1c5456b869a0f6c712452181ce3d4228dc3bd1745138611981be888f03a480f822f21d5026e04d8a42837f10a48ea419d9bb222c429a409d8cc23a0c61e81bf0339026e2238a3f00e201cc02a807500a6015c04d8a37104e027225ac3c11f810bc625a8618858b13dc5af409b8136290c17882c5147d111e45c8a1a858b01fc04e409b910a291c04d82c51436290c1e988bb11060cd651792c31ebe1bb405e8a26862f286c45d8a2e858b0bc41628a0e85e3286c45c8a4283231ffc0c88286858b09e44468187142d064641f888b0fb2160483f8e9a826b0b14521409b910a015402b807100e601d40298191277e026c5238135145e290c3cc879f147e287c3f68ca4858b22c450d42bb823a44320f9c4f70f1e18e480c863c836b0b5c2aa87d883671e3c88683a683231e4c521415d9656369c58e412f965e369c59040d790ae166c6aa40b980de421460440b18ece1da426282270462364403740af87c203a46d48fd1212a187485e8b8c81571eb484e405180ee2ba4001c07700a227fc00180250ad6102471c889905e215f405880ab22e607cc057827904323e743e38003004a38e420488990afa0bc42b58c7d06b20da44a88879008e3a4c4f740af9c72102444c857d00060bc4012856b11be01dc4ff83590ea2254c05788788157000c0128e39081222642be82f10ad602ac05888d5125623d403b812906b2110c15d8751076e0ddc43c860324b102c603b805116aa1ac490440af800638e41788409113215f42b5802511c6247c46f890f11aa24141ac821f12ee0b1405c816900f206cc0da40ab80a201dc5aa8077112622f471c8409113215f400182f10fb60094106856b06b2299c70b8b390ce602ac7738db1161e238c48f80af150a1d441a6887901622aec1e182b3009e3c3c5a187e5042625dc18b82c48163000c0128e39081222642be82f10ad623544828d63016217a2057c36904f2011a055c5210a364c145a1407d82a205543328dd8800715ac0288409113238e42be835906f6008c001874d032202ac7ce80af00ee01f455d88790886035a03ec35900ee02bc2b580510812226471c857d06f6008c001874d032202ac7ce89930ee21f6c03e8d05075a2ba40978a6701a20ed45878a85141a344c568412f82520e3c20488991c7215f41ac837b004606442b580ab16ee249c68283b700ee0aea06bc7c722e502ae1ac840906f622640c88e391a0a01dc1738f5b07ee06cc05580d70d424f140b489031252110c0ae40d786b210241bd8e3905ce0fdc0558f5b113206446828077161e110c09780d711e2249c0aec2bb076d04be03e8e390fb6000c03b87eb16a23ba41ac8f5b15d2110c55d844508120dec17383f7015605740d980af018a34141d6856b02520ed40278a8512fe1ea44e382270ece45345a584bd10f21d143a1899f01861654063c03d002502be001835908120dec44c8e3900fa341403b856b015e1fac17383f70cf23d345a840af815e180c0c886970afa031401183ad11aa23d406b812907620ed45878abb15d22a141a687a90c3e186c25e84c50986013c1598231044e22f40378e170cde05cc07880c280070d64204837b1132064434b8e390afa01f406280231a0a01dc2b58a8b0f86000c30180af018e035c1d8812f076a27fc5a18b0f15762a145da89c711c62d2c48f831707ea4a5c1628e41000e07e419a86731c2e39ac5dd4335907631f443988e109c21df218bc6791e99031e20488991c7215f42b5835911de23d447f88d505ce3d6c1fb84470cf205a2001c35908120dec44c81911c7215f401180770ad621e400180c713fe2d0c7998cb880070d6471c8a8b0f8610241bd80771686102444c81911c7215f4011856b06b22ed45ba88d511c6241447a891f00060b14350833480fb014403b8b5480a301dc2b5840906b238e444c8da311ae15f44e0860113c219cc35380511a0a0dec01180c511aa238c47a891f000604bc70b89a9001e2c7a028c9e1081221446d188d7113238e42be856b0d4e0094471891f062e19e4488835910f2014403e49ef8e2a1ada4f0c3eb06d2224c03b8851165a222c92549c18ad601dc4da8851161e3eec48c88ff1a4a270420488991c720d6402889ef13c20dea4f7c0251c721fb420488990afa235c6d1856b06b223544718751120a244448f8879043e0c5c05c81f325b10cd66928409113238e41ac8603019621e40b481b30669278630180cb10f20cd422284471426519219ad17318720cd450949c1881201dc7aa889892a7102444c86a71c7215f42b5835912a627020dac1b522e50c5e204835907ea4a5c18b81b493831d4443c49a98d2e39ac4e049518ad6102471c88990d4e51d42be856b08120d644a8895310f1) (ReplayFast.packedGroup 6 0x3c3a1fec0e703510e5e32f862087171d0441387750b3a37b2017cdd705fa0c1c01784bd06120e2c043888b041601b427f83850c2a0fec38187010026096c13386ff04820eb493d83fd11ee0e5c3368ab4805f3bcc01788fa87fb13fc18382fd061201b46eb888b097a0e2c1c280870c2a314c12083fb0e061c04009826723960f4c09c43fb8d760fec2b285a7011e1cdc23c907287f71aec70342fb80fe0bea1faca8b11290fa682e84cd17dd0bee5c48b5083f70e9c120901483172254782817f8fd61fa44e040b782fe222456987151c3a2cb44da80b70f9a3aac3e88afd0fc6152c2a4818b06ca336434f867b13de0fe20bfc7151c3a1d1c3a480b703162bf205bcb2d17222d0c38a89b51112387456980b7169607ec2e185c905f61f6c5f887cd030221d43a3874902fe4bf419d82eb150a2ba41f99147251505fe0af817e85f72cb438a8d13290e2c3c61a8c6283f71c5470e80b716962e445a188550fb6344c61a871a83172cb459c85cb1a922d641768f89136a2224569815f021e15240bf869f1c4e21dc2fe871f119a062c4f983f482ff27044f789e106ce0fe2087c6870d06283c34f88de816f214459c8ced09a2321c3b88825165a14140878b4304461f749ea8b911d42166497e854b03f20b8c0bf81fb0c4618e432280b683f721443b8810f044622245698b39190e20945a18b9103f22cb49ea854b0fba166498689b5163e0bec2fa89931c4e1a5c61a8985249e2a82087cb3919da321c1208b2d03f62c7c0878a8507d2299c0148bbb157603d495083a687d31ebc3a6850528222a848638b39161e30d40ec410f9672209458f8ef70e82471459685f51ca220d4a2c82fb07d22c3c61a810f198e3e641008f0114650fa64da865f1e0e1a5c340867f0a8a057c569888924910bee58f89b514ce149c5dd41fb8a0a134431180b7098644543228bb10f5e18e40e48a850e2209342d58abb0a72313402640b7965a26d45878c35040217bc33f8e4f0a9602dc0fd8481001224fa16dc947081a01720bfc6e3167226d44438889165a1c34569862309c624ec4668573138d05ae542934b1575021627c84f702d6021c07583e9045a02143b5876d011a1e0c72c8c5307fa4cfa0b5c4f909ee0b6c1fd93d90f261e5c0b580f1261e18d447e861d07ce13143b1843282d713dc16d83fb01860ffc0b5861f03361a3c0bf416b85b613e427b84c502d60bea1fdd0651f6d0b6e27c822d21d202141c5857d08ca02340e381cb08ba0fec901863b05f6190c32482db1c7a314c13583e685b701a416d87d71d46231a1f4c0870c2a02140e381cb0c7502160098085064e314a17dc06f046a0e2c1f4857d05f60c2479090630efe426c448416b818606640b5838b0ec64f6224ac3b106ae3df424a8899141a112412a8390959b19743308a5514ba25e434e85f50dde36c424a8e791d712b2e45c8e9e958f23b40414a9991a223aa53fcd991611268e4d18b1884fb09f40d542e98fca2cf2147c24d00860ecc146828f1b060ba44c54a6f93c22702535c10b15c6209c56d8a7115ae09347294a6195262a548028a8e94a329dc53c8a7f200a29ca3b9ca7f140e29f226bcb19164e289453040d7849a1ddc6c1877b10e621d46ca899915de29641d983911efa1dcc22480f709ad014e5a6868d21b650da01ac03500a6035a4cfc053133d291e0298f9c9487014c71441d9806a076251fc05322c928de01a80531595149e01a80530a4d1b9601a80530dc9175e01a80530bad28ce01a8053171d001601a805300091fbe02987ee8a1300d40298508842b014c01a821489af00d402984d6931700d4029898a945f00d40298ef086d7014c01a836a9457014c01a9466843b014c10e4a2780a63eea511c05328e9288601a8c9a943f00d471848cf80a6233a48bc035122d286e02980352615104e0298412929b00d44a6415f806a014c0af4a19806a3cca50bc0531e49284e02990b4941f00d47454a0d806a3ea2108c03500a60842406c03500a62032505c0531e21280e01a80531a4127fe01a8e9293f700d476f49f3806a014c7ab49ef80a600d472046b780a61ada04cc035013127ae01a8e1091a700d44694009806a0022466c0351199278e01a80531cd1234601a88d093c300d45b949d7806a014c5b348eb806a014c47548e780a600d447348d580a62352471c05311c50176029805c91bf014c46f49c780a62dda4e0c05318f926a601a8e32932700d40298c70931f014c5b54989876629fc53e8a071505261602980350e72209c43c8b7510723bdc1ae8ea116e125fe6db8abc92bb385455c49538f4a254640d8f20925722ec55349299fda247e5a28b112856070c3ac49118cca509a481c3a713120e8a47cd0850cae257247ad0851cd523c650c8ad291df2b4c5a58b4315761ce465048e1879e4272426c0db261e05521a8c0db070d0c7618e83508fcb1a8469847c78e0a1c1c00946df8dbe225201ac03513fd1d4611a85a10ed90c6638283188b2b351401cc9af21e100de3d184f10ca62b1a01ac03713c600d43768750806b00e401b89e3006a18b201bc59510a200dc4f989d70f1e23e47b689ea8f1f1e7c78b8a6e8efb222c03f459b879e2f243d48233084e2e5201bc9ff006e00e44eb88b90b351d4647c89ea8c07014c34e8d89113219fc34082f30ae206147ce459b93f6)))) (q (q (ReplayFast.packedGroup 6 0x4af4575431780de43640d283868007224c371851d18062a542bb8a791c3e07f44478793281e000c18b83d31a46220c8a580830cd615d455f876b099e49742c88695205211d48148b6d113a48340468959171515d60fe879307a6220c3358d23111e2b2c2ba8c590b1a124c86c806f23a226aa565c66b1a461a547e08235202201ac25d902908eb02fc1a8847524fd000e0018e1e94f315dc53c4aaf9d5e270254ac51d11722a54601851d11261b8c70f8a7911da23ee44783d30dd6220c691867b212a52147908aaf010e184c30a88fb1a9635fc34a8a1d23c6023c046920d0a0209bc5c54aaf87a649d41c4805f0eca187a375c7930dd529e66018a78952b387c18b80038a3a223c00181aa94f345ec70f82ad2332281c8cd8e1f02f2498428e935d008d034e29986208197032c0698a6e94b70f44a0a4a4189e635aa1c6c0e707190d3e69e84f10e160d3a1c6c3db0719175e4118ded25ea3a8442b85d714810ac615782ff056126762968b2c913720bc5ae452d826e2eea1f0c241208104de7c9871510a23e9c462813710a20f8465a83e1152a14b45928fa7165e04dc53c888d01762ca21f0c52d164a3e9c5978a07164e0a6c58183d313d22bc41f0888d15e2172c09b8dd90a5a2c947d38b2f140e2c9c3f6829b16061c5453c899d1136387c6468e43105a323c4dd8a0314b526ee08881269137172c2968b250fda04dc53c8647168e296c02188950d2e186443dc49b0a2d0f864288715171d0a6e7d3852d164a2cbc4dd8b2b032b1fb46444161917230740ca9152826f2b74458816110f604dc603416182c2296c66087b316560c0459383e1175614b45928341140e2c4c05a8b2e82c304a414d8a9507ae5014027889b02c2425c3d0910504fe31ac190933482c326ec5dd829b152a501474f852d164a2c9c05a829302c22cba44dc29b152a5014094887b0d2e226c5578b130a333ecc28c8d26955f0a6c54a889b177650143118acb15b9226e094829b152a0f5c5d58bbb0f422fac589889b172614b4592909716561e843f68c8d10422e543c3429b8a5a04a41b48b8d164e1b5c55787a117462c4c56e83dd13d2013c14d82411b3d2e365d18b1313762cac2968b2506822e345d54ba3816a191c5978bd517462c9a5eacb8d12e121ee4dd887b17252eee09b8b2297572bc468b8d7a974714b45928a071f252e4e7d38b2e971b0f7456e487b8a5a2c946988b2a8a5b14b456e88b111760db460388b916562cbc4468d07165114b656e887b171a2e4c01fc3d31b9222e445887ad04664e9c02792d7056614b41a48d1119ce00fc87f4b9395ba22ec5918b930de221ec1e98b8d1b922bc445c8b2b0b9606ac4588b2f133a29e4721850897270db456e88bb164621ec1e98b8d1b922bc44588c07117233645954b8d95ba22c445d836d180e2cbc45c8b8d032a33ec67a4b8d95ba22ec70f88b106da301c59188b916563364578487b83562b7445888bb06da301c5978cfd15290db656e88b906da1eb45c6888d035621ec0c38a94971b2b7445d88b9116223b45978b8f15e121ee56e88bb164622e445888ed06da1e4c74f887d10f623f40758b5f14b61eb45788b2b03562e3455784ff039622440368807098a04743b68fb3045a1a5c2c18cd900561b8c508845324412e3653c83b317190db656e88b1117222ec4768af116462cac5978e6306da21fc3238b131d3e2e4c33d8d2320862ca4897842701d614a444d89ab172b13448114b9395ba22ec59188b9116223b41b686471d3e21fc731804f14b62a545c994a7172a06ac7bf888d155e226c5c583b1048227b25cacadd116201dc5974b9395ba22c445d8b23117223b45978af1165632d4821888d16510db656e88bb116222e44768af1165e18dc44183d3196a22345c7414d86da08cc4ab831f009e05347634631916e36ec13945258f4a0d0c08c8ea313aa0644448852516fa09ac78e8465208e0df2292c1191d46275411b830505fe149422c8be28a4b1e9431884651ab50c7e11987ad07ae0abc159831f1e623e54653852482970164456814b04e52e3e5948b23165601fc9314b8d86be110c72e4b89a3b2465a5becc450ed106463c881908e6b1cd437c4781a3621314045402b947a1f643c0802a885710ac8be4b799dc234f45df879b10863f725bbc2c113c126b64d68be08a33403414242699e3a097c1318f2b002641945cd41f78026115c7b981f701c2068c168840083ef09a40fb851909f92dd61e082351f89072e31d8baf17ea18f40e5904a9153307c17688a912012dce495917096e303c47e54b6b810e0a2483a4b699f3e0a12358c6b10e392d9e5be8b5f8cc20f645f3419d833a1c5e32e8716967f1c4476a414b816a22b4457853d02960132454c311119d0f5607486d111520f524c0c06d13010f561ea914295a3021c30d49f39c9a217c6814985812202349ff4633964a18cc559493f91620f8a47bc15f0d0120961c1861e8fd3187c26290d88297052c29e47d789ee391a381c0e907aa08cc1c4468f8c7643cc0fb467b812a0f744ee804f0b324b5c9d243038ae64e9211fc303047d19b612f8eca8b87217c616439f873e030a2d3c06928da0bfc5ca459984663ef41eb8d110c2a0e222bec0e9077e192447e45738f520ef484e44ff98a2475a23cc0eb269201ba232cc43135e413c00943ff8f4e) (q (ReplayFast.packedGroup 6 0xcec03380f1051a004c388826d0d1207cca00428d950e010c97d824105190cee229913b0aa22b020e5c3c7009a09fc0498647039604740f4833b0c72133c229913b222215464239256899f191c08e833b0c7252141e38beb2192019c00980f11bf212e48eb90d900de0bfc286433ba21e3b34508412f810203cc1238053009a09fc0498aff1f1a2a1c3238a69025e0f4c19d83a98c7218f40e484ce825f2af491e888f15460d5c0408b4525062a1c0298a69076604ba19dc4d11bc509fe45d8146825f2d5c04080f315fe024c59d837909960314693869719b103ce8d68b21048e014c5348081167604bc54387a1118a0f741f0804f0cda03cc55e80ff113a2af43d081ab114a408a079c3dd0f4209fc079412f918a2c8419d82fb1116091c590833b05f6208413c8b3b010214b438683a9157a0f1c4f4812f1a82134407a8cb7183a454c916920d010e10de2af855124850ea6590852d0bea014c8ce8c4a8677014c534833b157a03fc308805314d20cec55e83b31a6e49b219dcb570102014c5348b3b048e26e41e389e915fe3e3418d8b5716760ea4646431b8a5a17d442d812d06760ce4372424796ae014c5348081168a26e45a6868d0e720c6c2968437150e1a7c5908c1f0496091c2ba469f95d622ec040869f1c0619745758053086e0134543831b168a2d5c5a687390d1a309466d8c1f09a22af41208bb10c720f1c85b811d22261c442d58d531bb6377429491eb01e11a7e21b8a8706362d5c0298a6901021414627809316763e340d68a948d17024c4624575a38a3bdc293800e886f2bac13c831b0a5a02045a28b57169a1a344dc83dd07c22bfc627809316763e340d68cd90d3e1a6c45443e18cba35ea18dc0810636380c32e91ad07c21edc21b43e195ba222c040831b1c06490440c865d182a04ec44786190d16002a18dc081168a2d3434685050636417404990db18490ea644591f0863714145a680810e2a15d4323831b0f761ef4679431b8a0a2d3438a857500a602045a287390d1a146436181e109a21dd2029c0810cc20c6c13c8c8119820c0457f87b307522af40298b3b015e2a8c3dd835701022d145a687390d1a2d5c4dc852d10f220e44158d83141e2404492833c87530c6c1808b4d19821ecc640866100a623142ba8d451d022edc5b2405386360c0466087b3190202040a0805286372bac18d83cd054622e41d4879f10ce2c841f09153183a03d444ec88f0c23003c29643e1a53e26ea1d4c31b117622e41e68081168a2d3434683a9222603a46d489f11aa631bc0fd43a9969a22e45ab83cd01022d1477c90b686372a1c0408b45157a0c6c5a6824d15d622e460f8b56866f0264390431b957a460c5518357150e0ebc0408b45250619845758f2d15aa33a4446942a81032bac1f0808106362d3445d889c86370cdc55e8793063614b41f08b2101022bfc45c88bb16ae2cec3498e63005229a219bc793063614b41f08b21078e22e445d8337096609948ab83a8866f2d5c3c9888301022bfc19b86610d250cde0408aff150e2cec3c988831f1a0f84534866b008625cc19b887b0f262afc30f8e5901d62fa219bc7930c22184c55f805f0a522fa218dc08115fe0c6c45d8b3b066e398c5348931169a22e47c68af127f62a1c445897396ae2d4c65e897327e52bc618d88bb066e398c53483e116422af407f8af10cf62a8c2f4926c95e32af418d88bb066e398c53483e116422a1c1d9888f03564a241af8b8295bb223c91e493191760f84040889d917215d65b08b56866f0f8404087a50f262e6218dc8bb036e1e4c58883e11642020459d831b1546486c19b8def09a2452c4d54337836e1e4c040831b15460f4c1f088b916ae2cec5888b2115fe222c84e8b53281e3b7465e80f527e648349f585748637020457f83e1036e22e47c68b57233a2cec44781ab04762c440c386370cd604a436b81ab06b2020457f83e1164204b43c9874d13722af49448def1352134435486ad0f1a392439086ef0482208404c8a43066e0adc18d43e19d2a2bac0408aff16ae0f848d68ac7113a24c456e888f251206ac3c993a7009e2c4401f83dd14d22af455183b126263c0c70d4add81022bfc5ab83e1159746b43494ac7967606dc91c489da35a1e4c44e8c0f07be231244ecb5701022bfc54391ad16763e3453480431bca145c268849b1c922afc41090c08d2748e459d43e195d622ec5ab808115fe191c5758637150e376459d8f8d113a1a4c1f08ac714d225cc7d9869719b2132c37186ea958f30ac1ef846d248d2a567528fb119b10f86446924107c24612349c89d01022bfc3238aeb0c6e2fac73183c707a61a4c4469240913b020457f8f8d16ae191c57586370f2626b45f08f1d1f1e398c1e384d10d26223403f8c3e8d272a1c323827d1e3a3e3c2688de488eb191c77e83c11ea22dc425e90e4868708aca0b82fd04150206040865114f22baa0bdc7ab02f62f5a040ce9506861a4c55e8b2101064a4c53480ff15d622ec0408b3a86870d0c23a469388ea2bac1e388b9228e27a40414475964211d40308a6915d60f1c45d89dd167646740db8b11113a04ac349447588ea2af45908a6901fe2bac45d8b3b14f219740404a79917622e431b8ac6913b1a5c7328c06864b0c94a354577840a09c2267c11f26a24dba146ca8715464a0c1da828c88eb) (ReplayFast.packedGroup 6 0x1aac53c83dd0ca2000c08181b719623fda081c5050c02070c98181030305070e5e48d11098243620c1ca091525040e3a686ab0206076455641038e9a1aac08180d103b22962081c6ab020632fc52c41038d56306201ac601006a25b459b81030f56091c54b8083252629745c381c315620d5c1d88adf0306302c7c08e5e8387040c01a896d0c02020c9498893166e070c4624247820600d43d5896d0c02224c163823307ae2f2446288dd21b1070e8a381828207040c296896d166e1f94598410392da224c300812f006903ce2f687ed0eaa182c0798a26806b00d456f88b9166e070c05ec88b0a5900d656f88b9017a2c5412386011f02000c59a8af313422cdc03f87df038614b444781ab254612942a38eb318aa289c4c193732296237c3a48a7b11a2040c01a42478c0225b4a1f40bd95be22e4300943f017a195456f83df0c022f7c44181b70f4a0a3429640bd95be18041238a9707a625b459b82af0a5a06dc05e8f8111162cd43ef82b10b662f7a158c96d055e14b4300888b287d02f6157852d111625b49cd8601055e14b40db8adf048e2a5c1e9879317be19ac05e8ff6855f25b4146c1c3166d091e56f88b9166e18040e1852d111e07ce46581aa8387224c42888c503861a842f78af303e62e0459841f383e617bc11d87ad0f262ccc78a804703560194446858084771a840fdc5ef1fed07ce35085ef170e18220e1c6a1112a1fb459887db1132100c2f781c303062afc24d871924e9070e1e986a1112a1fb459887db1132100c30081c30caa3c545998793157e486c6c38351097640420e1caf311062f7c30081b70a5a36842f7860916661eb453d88511d2e39444de8601036e14b46d089a10bde129430388991a0e12740c788df138223444a0859e8307297430081b70a5a1a8444988510306020c53c8c5b18f6226454b840319e903ee1e38bdf01f621aa0c1c601036e2c8c57985ef0d422e045988b3314ba268433988511d2e401458a8609170e0f4c01f8a7b051e0884558886b1105032672889bd1315026e35086e7272a1b9c35085ef104e336452a8a730c0e18247288f7b137a032451940818dce1c72029cae515ce2a9c5718a0114e100ce57588b90066014c5888081168a2d5c04d91ad037a2d340db81ad030614b460382c72506128c5e241bd8f1e23120c1c033013619446028aa30306091c55e41838066026c32891ba8137014c04d8033010204be44780ef058e454a04dcb2100a62d5c0198b1101022d14296809b15d604bc3db88bb1676301c0ea8b4d0dae2af47468a690cd2079a097c05300660b1c5518b11025e29a40688b5715d6014c04088bb069504be0978aeb16ae02045a28183183e2d320c1cf17006504be5758053006614b45908b57162202045a2824111762cec0ea8b4d0f3e1e342688dee80ab1a8c30481830d0100ce0298aff00aa00cc0f940f39e3e2862019c03301e604bc6ec81fb00aa2bfc0298b1101c62d3445c88b7167606f42658ccf164103ce551803303f60f340408b45025e376494181c301e6195408a8e6d16ca3a041d39339209503ce079805500a62c4457f8b210136333c76b8b4d09a2441a0e1c081168a2bfc54380531622015429685ef038626e45ab8f230eb23c343f8873f0196182a0fdc0531622015429685ef0102070c53481fb051a2a8a0fdcaff00a6015401981fb159e07ce8d681f283f700cc1e080531622015429685ef0102070c5a28b4d0e7217aa079c1fb01e62b5402a803309b22baa0fdc05301022d140fd8b53250624a20fdc0330dae00cc1e5808100aa14b457f805316222d145a691ff0d722c8411d811503f508ee040823b1546014c58880550a5a17bc0e18a69051b0344305423b80660f2c040942b00a62c4402a852d0bde070c2f58b4481e701541f5889080ab2bac45d8053010203bc16591ad0066014c0db8acf01024e2a019c08100a62c440e18aff168a2af4079812f150e0a343338655164208ec02a81b7055e038c0968032855f015444781ab01e60a34333812f008d0156079828d0cce19548ce8053164202045a28aff025e2c4402a8ccf09a22d340f980e30f324a0c74d891e851b46b40408b4500a62c4455e812f150e29a45d48aa3051a06dc44580e321410a360408b4515fe014c588852d180e34fa097caff00a646b40978aeb117207ce3498b56825f014c04080ef911603ba079c0f3025e07cc16f8a8683e72bac45c81f3111e2d5c57f805311761a4a0f9c1f304f22bac13fc1ab06d23cb20f9c12f01e62a8c1ec888303e62cbc02980e3111651e2019cb2116ae2cec7c6919d1c861fc471185170dde063401941f3954604bc02980e316ae2bfc3398aca825f2af457f81f3150e091c5518dbf16ae04bc575424780a62c440db852d0bde02045a28b4d047b1ce46c241f380a62c4404080f3038609e4666808107b2220c74a87bc81e729a45758aff11722d5c079812f87ba014c4b888bb158d03ce57f80811172014c58881c3150e010c45d8f8d0a2d019e1e5862312060ac4157823d204a2eba029caeb1172020412380f300a61e8423589f50125014e079824700a60134033812f028f051c69e872919c104be040868a80cf03cc123812f078e2fac033910f0f060e8a033c08100a6091c079812f03960f1c5f5864714d2013413f8aff01262d1431c863d0392))) (q (q (ReplayFast.packedGroup 6 0xf04447888b1d76503c34a40c982862b9c30081b70a5a04bc0818143029a29c45298ad715c6263476180c8837b27dc09741838c0206dc296812f0206050c0a68a7114a62b5c5538ae3131a3b0c147401980324c3a0b0c70527c901c6038852c825f0014097852d0d4222dc45d8ae72556001445d812f0a5a1a844469218828722dc002413f95ae2b6c8028ae2825f001445b888f000a22ec96881ab1116180444988cb2849040e4498601000a198c08188b714f204bc09f852d111e06ac4658a8c827f224c0028663020629e445b8601025e2b9c35092191a0e1afa081c005116e224c30080050cc604bc0818a8d112618040028663025e04fc08192d10356454c51c8a5306b2034444992a926820a7c1bb413f911e14b435080ce80e31a84038412f980a0b1a081c8bb000903ee01380230c1903be5548af723562be204dc71b15b616f46488ed680c318cc58b40559fb6181a01aca5900c22bba002c09b1172026c02a80350c02001414d81b7111e038c0d58047115603ba002c0350bde015435588990806001454683c126f1001601a86ab131a026c42891370009026e02a80350c021aac04d800301f6040c0db81430e9a04bc1308fe1027e018444692fe828718040db852d112641645f781830a0a18040db88930d56098410b81d8827f336457781d9151d04be300809b020606dc65880fb006a1aac0d580470f5a3fda081c12f00aa03ec0818893230e454a097c12f006a1e7c3c9809b0006015407d810322a6223c0c1852c825f224c46280551126180404d8103078e04fc041812f02c214b407a800f163a37cc3f68b16827f01543008035013603ec3558103078e220c3358047035643740a18cfb0219040e4498265118a31943d082650b6e2b0207dc09b00aa00d444986ab112a22642018529018a182476c888b2455026e02a80350c02026c1e080fb036e14b437381031ae2060c01f814c820706dc1e08893058e21ac6ec8c150f7a2314236902d190a08d43b08763027e0f045b88289182a22345208ac10e22284431c8a35005503ee02a80351126180436b81bd03ce040c29680fb0305040e02a86010dae040a0f3c0550c021b5c01a86e70536040e44580fb1516322401a409b8206015444981e7013623140328ac883cf040c02a80350c021aac07d83f5111a28140d540fb912603ec462409b806a1aac44986010136020c1fa888d2225026e30081b70a5a00d404d81e715f5040e02a80350c020f2c6b881030dae06dc29681e7151e44dc52a41e7806a18040db852d0dce1aac66c826082f73fbc473410380aa224c01a86ab10ce042c32a8865042e0fb457a8e2f19b10156300803502060a6c44781b70d56015407188b9243101563008055006a040c14d888b036e1e4c44781ab11261aac44c840308121cb444a91cd27e60f4c30b83868207015401a86ab0bde040c3c98ff6820700d435588950dce17bc33f857111320bcc340818500aa1d34081817b004e120c02e8937095e33647428b4917f2180a0bdc0350bde3f92081c5ef00aa00d435586070f4a1aac7ea4055806a05ec296810300aa22e437381838d56243466c8e9882f700d435586de820700d402a86ab02f6040c296417b8c0222640db888f25a2038c80441038d560fd43e18899112a0bcc2f786e70cfe1a042b88185020634fc56b410395ea269466c8a46819f22341fa4055806a040c0c181f31172015401a8103030618040db852d0dce45e40f987b10c0206dc29686e70d5619a40f38ada80ab00d4081818303e61ec44288601036e14b44498651019e1d3453c8055275a1b9c2f78aa715c62634546916f0c05015606788930ca229e455388930ca2033c53c8103006a060c0bd8601036e14b402a81ab23962b8c1af8a53041f49c453840558dce1aac1f58895130e17bc02a8607176615ec50940cf806a040c0c181f3158a00d4081818303e64d6401a81030306083c0f98601036e14b42f786ab0e7222e411e898d14a629c44e680490c12245c06788de847b00d408181831c2a07ca107c1f30f6218040db852d11724eb45718ae10bde2a3439c8d85154d07ce30081b70a5a1b9c44986ab01060b1c348905906ae07cc094810b0ee60ebc1748a07049a22544d2889907221fd43f984110892112c52189eb0e3d07ce44985ef0d5631e4983418383e6040c44986010306083c163888d22a5060e45c818283e7060c0818601032b22e404141838f3e040c01a86010306020c9c1879f09e23da44d585c30f19060e4fa879f006a1aac80486010d56038c56d9219111e14b46b484d11d360fd2081c195030607cc08188b9111a083e01a86ab0c02224c19841839902060a0cac03503e6223c29685ef032a040c1079137048e22e45718aa7047a2b82123cc811a65083e0818035112606f47b088b9276907ce0ca860103e506560818601006a320410781b7111e06ac4fa8003032a22e40718a8c832b1aac0ca85ed048e293c52f835f0e9d065658e8195162d091e3558e8d157234c4559420f9902040c3db80350a5a091c45c83dd19be18041078e4a848f2a3401a852d19021edc5e6865114a62a9c0148ada82074a4c08188b902f622e43008a53154e2a3407181b717ca32c40018ccb15b505ee01a86010d56060c0bd852d0bde2e120c1c00322f1040e44988c525261edc01a88930c02) (ReplayFast.packedGroup 6 0x36ec28c869704fa22346838ab6848702ec0bd8183026a36ec28c869715522fac12183e31e5a22ec45c81ab15622ae44478176848705ec5f583d3154d07ce5f586471a1a18741c0876a837b05ec0c18135009a06f40f3c8931e6a22b429e41bd915a2ae405d8ab5104e05ec0c18aa9037a079c28c887318462ab20f3c8931e6a060c554817b01762ad40de8519155a4b9463b41bd91263cd455888ad157205ec34b86c502ed02f649f89e881772a9c0f98aa71c2a060c09a804d14da02f445d89e907a622c4544853d157a454c559888d01762ada05ecaa71c2a2ae455480bd1512090c0f38ab30fda06f455882550936091a12ac13514da1fb474e42478cb208c64e18618837b38545538aa9017a090c09a8a6d030612c454481e7156627e40d5888d0379079e70a8aa715522ae409a8a6d0306293c021879311762ac42e58d8b1c2a2ae455480bd154e22ec55885cb0306293c3c9813514da010c434887b022d02f655382431c2a2ae455388bb1562172c0c18a4f07a604d45368043017a1e4c691934f106502f670a8ab9154e22ec5588ab30fda06f46c480bc837b079c55c413592ba25fc428892b156204d455987ed037a2aa46c48c8d0efa14b20dec00515560f841ee8aa6826b001455581bd0f4204d487b8aa8826b001455581bd0b322a240c1892b156208c49728cd911261a74296888f026908c64ae892b037a1e8442886e902f506f60bd81bd15623cd432c88b711261a4431b895700e22a220dec17b156a2a9c1ee88b9037a0f8455c8aad1a8e2aa20dec3dd02f606f45f541f39556001412141bd8f661eb44588690830705ec330818310fa2a9c45888b9037a1eb44b88690837b06f45448aa703e6223413f41f3830607cc3c98ab3037a2a245538a6d11722ae46628ab683e706f45448aa71172061c0d5888d030621f40bd8aa7117222c434889dd155222ec5588ab9157a079e8218ab6837b060c0bd8b5f037a460c09387b10e2e1a420dec17b16be2acc074818310fa19843d9897115722ad439c8fd10c3a0f5424d8fe71579060e0bd866120be220a0bdcaab000a25fa0bbcdab19b10536829861a828737b40bb854b0bad04de0f283bf082a113445e810c825f1e9c26186570bc2040c2a082310099040e32b90851e0d0336459927a819301c4002889315be2b64064809d019a2b6c097810319021dbc661813682070274038812f02062a9a09bc369000a2b643d8812f222a224c29883e3019e1dba097c00515b2224c32e8adf06d2467c02381ab111a330c6dd83f4819b001456c889300e202740648531075a2b8c3d8865d0a0a21444c68adf0dda04bc8cf83cd14e2294c8408ae10e7208644e680cd1fd64714672894c825f01c40028ad9013a2b8c56f88930a620eb45538103154e0d5c376898d1902294c07f93611efa27b46658cab0bf2263a04ec09d00ee06aa04ec07115be02744478136813b01c40028ad9013a191c079cadb15ae2b8c6948ade813b03cc0388893000206ac56b8dd9025e14b456f8c0d111a01c456f8ae314e2001456c898d15ca4d6c975874110622a9c125893d1846226456d84111b1202740bf817b14a504be079807100020ab2081c071000206ac446935a81e72b5c064800515b22b8c03888930f6633048cf8a53154e03cc34b8519000648c456d40f380e22b7c07981371126467c0028ad9154e0d5c0388adf15ae03243d98cc114a62b8c1b4829f131a040c0018adb2432367c4468b8304aa2b94225889919e22832081c88f0edd03ce0028ad900e2224c06487b3233e2a9c5718cc114a62b5c4c68adf0d3a1b9c24a40c991262314038c3691126015c32c8071116e4aa43428187035622340798ad72402050498d80c881e71964342863081932b8c45b80570cb201c444992a90d0a061c0d5888d15ca2b9c5388bf909a2141490081410c7a294c07a80430266353c9554071916e2a9c038835700ae224c95481870356223c1b6888d019101c6553835700ae19641b48893116e4aa404a8071053e03241b681d7111e0314a1a40c995ca2b9c57187df1c9e474c44a40718f5a037c0584057800a2b62020c8d11285001600288bb0286040c002805700e219340a080c90a5a223c60981ab11162b8454580f5028604bc0818601279208347f883ad07823d4c02040c980ae2b8435085ef020634ba038c14315ce015c57087ed1fc614b4038888b025e0f048098ae480e3015c0978601000a03240a6866707b201c40db8971111e06ac56d810315c217b43f68ad7131a29c42548ff5025a226c35a86b3112e102c4e088e70dfa03ca054c0a90725053602b81030c0205342968cb10d424f9c195414d800a015c44791cb111614ac69c92908193050c573405782862b9c09781030192060c3c986011126050c0a6921b1356015c11a800522ee079c0f981bd0a5908f648d90652206085e9ec8329080107ce32687931116304c37f925e83cf2b6c00280c9020604bc0c191770c02050c0a68d390bda079c296888f111606ac8e58aa706be21e49d58bfd2686289c3a48747020a27820f3c0c9030606f63c9823a830704bc08186010286053400281b70a5a060c0a08a6b15522ad48028aac8193040c0978601028600140649177028206dc09f852c819304bc1e088930c02050c00280c90f262f7c9fa872f03ce06f429641e78f26)) (q (ReplayFast.packedGroup 6 0x40ec43f8c1080c3028c017888d110e2b7c5468357133a018456d85f5005221e439d8a62887722c4019441d891e23420a5c14b15c10e7e26c8ad887370c9489f8400872b0e547ba8ada86fb16e42d68736855f0abc00742f78b2218aa157c65901fe2b3452642718b22160c3ec42099b1241720b0c0c91519045e45d905c8213191c84440a3911e028a067c1a70875028e251899d099605840518117078e113485b8c1d055e090406788b913ba2234138820902120bdc323811d1a1a131485c8401002e066e0cb819b1a4d0bde00192d305ee4632084c3c7216e090422684cb00ca042400192d305ef17d417b869d258909c608b83c70996033c4ee80a31172058460e80f5216e22341be8241055e224c1388091011a0e6c3308065234e140425e8eff0932160c6e7439b933a0e6c3238b3f1a190e6e07a800f25a50df64ee8893133a371c323800f00062c5458e8d4d09cd033e08b88b901460584449899d20ba1a740674117822e0e6a0deca8b0685045e4498161118a132c08b87a521ed045e3d280a3099606f42b983cb17d6045a0dec4cb0f4a028c0de8647182a0bc604e8a8c837b132c3d282a3014606f41e08d231f962dac1c3841d12a507de6a08ada837b028c08bc09d14c22a6a051c1611126267426581f702461e4c9fd888d08ae4d4c56782f110d209ac08b84bd0a4a1f6c409881b01c205c456f839f01861a740de80a302490bc62658793111a09640cf93fb05e211943eb837d0a4a09ac4098e370236049222bc4cb024622341e388b9183a2f8407a800f162a2c7458d904315dd07de0b0899d03ee0e6c7bf88b9111a10e621c9443166d10e634e83f4873726740b085110687362456f42f18f32132c5f5845908ae0e6c178801083ef05844498acf055e23120b0c8bb0a2e14ac57084cb1176224c45b86592682048c3c98bdf05463054446816110d209b4135839b022e12f40fb861b0d2e47320fbcf73068603840fb8768868736d481c840083ef275421c840082c3132c32c8793182a048c1518d7502c2400c7e188a103ee3b3447a83ab068603c2295c8bb00e214ac54684cb0cb20f0429690850e2643a40758f508a5b01b45ba452b91762b8428bc4cb1176223428b88b72549145e32c86d70e9a2a2c1fa86970c32225c24d84030d5e37a2288c88d1515132e446888f133a132c01985110a2e22ec6f54517800a22dc4314511806600146038863000a4dda273ccd915dd136634c8ade899f17bc3738cd9151e31e452a44cb916212962528ad889631a6466c800f15dd12be65892c882571a6437383cb19021edc66f871d15b604ac0ea8a5e81372b6c34c8cc70936026a252c00509472224019448393962b6a236d40b2885108e0d58ad287db152c2a28a6e826b1b4409a43e7874e2e7c7e5414f938e252a056c1151d02190427b8d591cda0eac6b0814f073e046c76640a9815a02a21e6c3bf1aae47448aa43a38c8a14421d0c4ed00250e06020854c86db084c468434b84ca36f45608ffa843f07c410f433b8b92279a198c22d18a60e145ff90ca83d30eec4af8bdd08fa04740f442f189f20c8a09ac2f102690cae1788ad085eb113c6fb42e982e2049216fc7f7138d0b2e062807c856334f45df8e6b0e0e422a157c88d09b10ab62738c0083770eec560847d03d206ec906429b97e62b42146cdd91e4d0a264738a26805b00b408a8aa512be443c6fc864084ff1d5c1b88896831f063c20942618f5e420206cc3db01b20542123c0050065073614f912282471e5461481230ffe201413f4125851e1002091c1230f2a30a4261942f024a427c8199017039a01ac92e80e1110e067ca1441cd8f2a4204261942f024a19748a78277117d04963ca8c290246206c09284c3101e096480b942f051e29240e6824704c213ac07090330d8e2242130c1230f2a130c3b58c292796447c4308dac848f223c0cf942901c205c406181c7080107364d78422833f16bc2b341258346017c81941238f2a420432f865d229e4454261876b18520a2440d8247024a08b41038205024642cc8f0888f04c2319c386816d0802067c0e64125848e0a243ca91152102197432f84c31ce230a440d80eb0c3e017c1c383e703360bd43ff880f285e0a3c7ae80c31122049422890ec848f1e5461482890ffe206c40784c3285e091c1468e7101d60bd430f889103360a3c876839b08b226bc837428f86520b62146c79518520a24135885f20dd0a263ca8c29113e1e5413fd0810cba453c45f42619abe1e54836832f18521f4c42f884e84ab348c0438f3a848f1e540d784c3285e1e543b58c2904ca09ac4a290810cbe013479d80eb010e522403741bd87423ab20c1c79509e2047407884b727f212620bdc2270f2e41520bbc83f10e104d630c861b097e038403740bb869a0b94045402f92fe00bc05d8ab5112638544e7402f82f602ec55a813514da060c5278dbb155205dc55684dd005e2a240de8ab11a8e1694289849b1d5246cc55b41bd805e2a2405d81bd157a090e45d8070805f257405d817b1b762aa40bb8aad156a21448028d470a5a2ac432c8c5f111e3bf47c5802f1ea105de553817b0176095406f8243048e1e9455c81831b76146434b8aa907a622ec3a88ab1215a05da12ac0bb04861e940de8abd02f636ec5b94247837a2af412187a5157202ec0bd8183026a) (ReplayFast.packedGroup 6 0xe741ef81608023191c05e8eff0d2e12f430e8dcd014628544448033111e02fc7cd908d1bf21c4400890850592106c11a8401193249ba05fc0bd097a01843238dcd0c3a28546dd81f3111e222477f801b111a023422e80bf173638640e2811e817f02344478dcd1112187444680a3123602fc08fc6dd13020bdc16c876d0706100205fd08510fa439205ec061014602fc6dd80bd17ca049c0cd811f011e072427e89c48337191c4fe40bd817e36ec3238061014602f4686828516d2047a05ec0bf033608ac97b82cd111e36ec05e864700c2028c04a827526460244046840109fa0c2431c876923d21c420cdc19b017e223c4ce8889006601840518dbb0c8e2234017806f1ea2131408482f70eda186468680c50ece083411386970f4a042c0cf8357112a1f7c5d38a80833f41c44e8416180c205820cdc0bf111e2674444803300c2028c6dd80bd0c8e22340348dcd050a2da408f8095217a039c6ec861b11ea1a5c0d08b3f02b60f7c2e68401040e066c3ed87690f4a4aac085419b80c203244e840bf817a191c030888d014602fc07a930f257e41941d1861d0c36066c03486c70daa069c366899d00662cfc04882d9080210f423094850c6e067c2348bea833f0184051888d005e1e947d28d8920e20d5c28f8392833702fc95f810900de1b8405f92bf111e191c03088890066382445d80cf80e22a3205fc64700c22e6c31e85b51b7613f205ec64700c202f405f91170746469205ec19b111e070400b81c51735018605184cb00c2067c05e87db019e08dc0918793157e1da426284bd13aa08f4323826f080208fca0b884b0faa186a11fc0cf00c2067c05e87db046e132c3c9876913aa028c0918abf097a08f413784011112223c0b8823e84df3c7422e93d8847f191c0e080bf17363824392861a847b2df4434898504dd08de44682370179033e05e888d019e08de54584a2819f02f43ed819f00c2132c0918793157e1da426284bd06a60c1411b90b908422df40678d26817b222401985a3017a1e4c0cf806101460b144d591b9099602f43c980a3005e08fc4448033111e26746c48adf1cc608f4192864701d908f605e87930146018416289ab0996223411f88890066223c1578123133a362456f8e63033e21a45c585b7011a08f43888b9a864b0b1426580bd0f26028c0178061047e2224019888f133a362456f8e63033e0e6c0768f7302e23822162c4cb017a1e4c051802f00c208fc4448033111e26746c48adf1cc6067c54b8a7b075e0d5c192824101da0e44323843d05890c9626580bd0f26028c446823f111200cc44782af024626746c48adf1cc63b2c5c585b7011a1c4408f8b9a858b132c05e8793014600bc4468061047e2224019888f055e26746c48adf1cc6067c192820501da10043b48f7324ba3822157c8b9133a22b4019823f068503b60768a5c817b02f413442179b1200ca05ec0bd115a00cc44a823f017a22b4019869d12d902f644682c500fe08fc0cf80610996028c15780bd0f3e398c10b810a855f2d8c1578c8d28850b1644782c5047e00cc0cf888d00c2028c4ce83f51b1235346f88dd3152e17d439d91c2858b09a4446823f033e0184162843900650b164fa888d00fe08fc0cf8061116211b457342af953e2d3c5a08a9d150508fe447899d014600bc44684cb116e3cd432c819f00c208fc091879311762f7c1d683e3027a042c43492ab04821a5c35286a70c36031456d85f5151a0d5c4f68bc106f221e45388ae5020a1d1c10a423f917622342658f350e2a067c3008a8d131a2b941b58ae0842f2a34538944915c9067e265888d111200cc0cf823f042e09a6447899c847f1f6c54587931f15085e0cf84cb1176222445b888d0cb200cc1b483eb112a1a9435382170f262f7c7c5916b0ed6131440e889705c226342094217911a22240cf88bb116e00cc03f88950d4e1a941b4806107d62b94570897714e2263457389bd0825067e4448033014601842659183111a00bc0cf948507a622e4447899d03da362459a8a5d0066404c07689ad166107b63ed89090f263c820cfc8890066125c46241798052294a076c00319fe2c52030c88d099601842cc8179133a22240198fbd0cb2191c5458301014600bc6c48b1514ba03fc44e40618f42132c1808061117622c41ee88b917d625c4058c88f111a00cc001899d01622c6c58e8d4d1a0d02c605182af005d0186030819f13ea132c32387a106022234051804f01da22dc04982c504d202c417b823f103903b626587a10c8e028c46280ed04b2310c4478a491b9e004425e892f03c2097c11391391c7d07860708c72837b191c084861d0992124c0f0419f80c2132c18080a3053e1e84446802f033e196445b81bd024602c4027925d1ea208fc12081ec837b028c0cf888d099622dc447806100662a2c44b840307ea1a5c4ce865906020a7c3d0802f0c3618647b98adb0bea1bd410b9073037a124c3c3837d262d085e047808d273a2e2c26882410c5e0e5407f9364837b1e840de8091042d06f645b87a1111a028c5c5801308c2097c9f0812500da13220cfc88f00c200cc446899d037a132c18080a3005e1e84446845704b2067c22c8241053e07b222cc12313e641ba22bc8c500c3132c18080a3053e1e8401788ad115e02d45468357072a090403081231c7e447c2db804f243a))))) (q (q (q (ReplayFast.packedGroup 6 0x502c00a888b133a2b6434c86e70bde33641008ca101f6389c57a816514321fba00ac887002a028400e417981ae05e404d88ad232201c468a4179910a035a071c0d7110a004406b809b115a04448c880b128164b7457040d7833e075a04dcadb01ae02f44568ae701ae2b6406b81f30c4605e400880e301363ee4026891d05b9026e071899d01621e7c3768623013507ce06b80e3133a02c43768ad9034f1a6493b417981ae01c44f288ad02160f64071899d01621bb46d3800f09a203d40bc81cf034e22149ce85af01ae188c4f280e3133a369c2688cb107b2228c1c283871892031406d84990936182c56c41a78f42439a0bcc7210e3a1a644b040e3910e035c07181d681af069c06b80712679035e06b802f133a004408881790161075e03888c481af035c0388acf0233221446240d78022035c088c1112341035e06b811907822b3c4f481c195c202c45728ae71d122b5a08cc01101ae2b84017899d0356070457240d7933a17d405886ed01ae00bc6658a5281af04643c980d70022309c6d381c589a24e720e0c5f52895069e456819f892e00ca0a3c071115a018432890f482831e4c726903510d1047e4f88b6b1f9503ce03880b50c8e423a069c2a30cc201c4008853501d2256c6ec85292132034a051cad9036e028614a899c80c32b8c456803300ae02843d2801103562fac038804707820182050c8ad0066001456c8ae3115a02846ec8071185600440d580330146222c4ce8ae117a20294058869d0dce2f1c5298a7115ae3fac064cfef141902c60388ade81472a2c68f90df15c10186030802e814301c40088ac880e33cd40028ad9116e01c204ac011035600bc1af8f971ea63ac456d4071802206ac79a80a100e2025403b8a8c812b196479a88931f7a50144ab809317dd01c679a88930cb2028403889571f7a4aa2038c0a10cb23cd400881ab012a01c436b8971060200bc8e58d2d075a028a04ac0a10cb23cd400881ab0d0a025401791cb1a5a0a7c051c07717062932050c0a301422672051ca710162028c32c80110356317c0648adb030e2a345af8c1514a611bc01740c98cb2317c4418ef3098a1aec77f81d70022050437f888b07f502860518ad7016219640088f35112619cc0648adb01422242064c74d002206ac37a85f522622d7c529900519963a3c60a802e8163028c79a80110356024c5738adb131a2b5c5388ae119661fb4898889b1376294c05880c881af455c5fa40b1802206ac2fa812d1b4e003c26a80b081933cd457087ed133a3bcc24d888b201d02c629383650e7e21e2051cf351126028c05883ad019102c60518f35112602c4064c9e9255102c6058801103560f041ec802f01921b2c56d40cf91162672064c0b11f72028c79a8893028e4aa2058c01122a501c679a889300e24162051c6591e6a18fc09180ce814322dc32680930282028c77e8f5100da3e8c050912f1d4e1e4c28c887d0b4102863268efd1ea208d46ba83c1182a2f7c8d180a108ea1d44167820b0e6e099c3e340a38022476a030c01103560e3c0308127008d018652980110356110c1af820e8023032445c811f01620184051888d01ae00447d240d7911a018405880a30a5d00460e2803300221a741344011823e0714019888d0022000c0e083f519b2341c4768af88193067c058c0a3005e035c1ab806100222234058888f196203245728e4f15c5032605881611b3902c608f80d706d2018400881a70cc203cc01980c9117202c2079c1a70cba047c0088061110e267445880f2834f069c25141c5911a221c4ce801111622b6c2fa806115c62b94051802f22de035a0d3c11f01ae0044030888d112603241ee863711720f841f4411f81ae01841218f3481af069c06b8f35000a047c56c8659151a224c03088b712ae4aa20d3c11f033f018457180a3111a00bc538824d25d5047e45d80d781ae22e400880d7115a00cc001800500c2028c0178adb15c62a3456c811f0e66425456b923114a5047e56f806115c6004456d80d7133a047c0c4cd2915ad047e4568033000a2b6456f888d0f6219746c490811515035e0088061111a028c06b8ae715ca2b8c54688890066001456c9201280a479a06bc8b1111a067c6e280d70466047c0c4899c81af00cc0e083d3034e035c44141c1800a2234447882881af028c03080110066000c446852f00fe324c0d383d3005e4a7c02680d713ba2a2c08f8819260e21544ce813b1aee382a06bc88d00fe004403080a3005e1ef41ce80d6834f00cc002801100c222340d3926520ba2fbc32e84cc834f069c447888d002201840198003000a01fc051802f09b6049c06b41a78cba020a06bca5101ae135a0d0c20728c5067e0198005002201844469059152223b48f2419b81d6254a008c01103422b840cf888d0022066c45680331516018468f90de834322e40cd419f911a00440cd88ad00662a2c002888f160636246b7419b894600440cd80611965066e45888bb0022047c134413d9b06050a08fc88d00662a2c03082088023004408f813d1b3a0164123413d823e22e408f813d02c3001421d413d8022018444680a3005e2c2c5848a7514022c3208fc011094902fe02c80bd80ae00ca008c647017a006c25e8eff1b9a00445af80951ce21eac3d2813d023e222405f411f80da0bdc5b340bf96be018444680330dba) (q (ReplayFast.packedGroup 6 0xbc0048015006222c400488b9005e1c5401a8dbb006600440d5930701fe26247a94035801200440d589e907a6011a018c02f002a29cc52a80ff076600447a981aa802b00440d5835f0dda002445c83dd07c2295457d899101fe350445880330886408c83086290bf217dc5058f0511fe24e4510825303f213941fc807b02d1002600881ab001200540178057151a2b6c0188a5301fe17a2018c05715b600245468035002206ac028803319022b5c0188ad9110e0184802899c8063005401780b100ae2b6c00881ab00e200c4573803500122a346408ad70b961474390818d239604a44c68d2d0bda3e64377812d1486026420282b707e5015e0048071002206ac0238057013602fa02bc09b00ae1dc403a803101a5015e5718035013601d40048011002a00bc05881ab00ae00cc02c9149053e2b8456c898d151a2b5c52984a901a24db4305809f1ede1aa44ff8405155d015e02b809b806201c404d8ae3006a1e84374409b80ea00245468071002206ac3b8809d006602d40234075801201c400881ab008e01d401880710f6e1ba203ac015002201c400481ab008e4ea404d80750296073204dc015001201c400881ab005e011c9d4829f239634b448540758022002400a8d2d036e26745718ad900cf1ce45ce4015801201c400881ab002a019c32891bb008d019e03380b10c0201d40db899d0d3200540048071013605bc26780a28137019c0028033002a01641e580750062026a051c03115cd019e01a83cb002a03cc56c4015802a01c400881ab00ea06dc4ce8cb100ce0d640588e1f15b22b8c34c81f710f22f0c39c89a915b501d636b803480cf0024546401580622b9c03380350dae434400a8075012b221c4ce407581621b9c08c4067806a1b5c571406186022b8a029c15f014100d600881ab00e200240234031915a00cc0048011035601445464015801200cc86882f08013014c1ec8009115a3104019806100ad0026029803500121c5c03a400980a6005401a83d913b6002468f80b100e200440d581b7133a2b642f78ca1005e00c49758241175e03d476e8ada806b005403081b7133a014c01a93ad027d00d600a80670f7a01840db899d0012014c0858129016201c400881ab012a2bdc5768af925be03bc0b780350dda4c0407a84b0812b0184029810b002a028c05840678f5a00240e0406180a601c429a86611bb203ec0574053802a04ac02983d700ce0254030809b81e6034a04ac06700a622b414980bc80cf014c095804f002a043c04a87b30606019c56d409580120054095920080c3014c1eb812b009e1eb4691831e80a70054004812b00a600cc071806100e2026c04a801115ca0484571883101ae07f45c49013048246d45d78a11206a066c25a8a1d184e14a429190992406159434a41218f4a404c8da40e383ae014e0718009002a22b402940e3802a2b8c443899d01c622b42d8812081c7221c09588ad01c504ae0a3812b0f560f5ca028bc90466229c05e41478256051c4568dbb0179051e026812b028e079c139414780e223b4139412b802a2b8c00a80091a3e02c400881ab02aa26740a38601000a1a642f78033115a01fc0bc83c102560f9c70981ef173e284448181c719be117c18686e710f20d9c6ae8bd3040219fc0b184870b3a2a62095c005006622b44ce80b102562b9a0bcc00902aa26740a385ef002a347c00881ab194200ba0aac01500e200440d581fd110e501429883ad078200bc8e59386828f051c0aa8ad90cba30543d88121801201fc1e08673002a347c03880110eee1dd412084d1175e284461381c70e222714090811e82ab501456c41478ce6002400a8011028e0f5ca028d71196247220a3c01502a9034e0db899d00e20e7c05881b7133a1b9c56c9277121900260048885017900260699405001200540a3815580220c2a0a3c0d300e20f04442853081a72214069411995ae209c241410f80e21472069c009002a01c4462809b01a603cc0304067809e02c45718a5315ae2b8491884dd005e507403340d3802a02c4571888b01a6267206bc0b1133a005457180d383122b6a04ac011239634e404a409b802200541d683d7078201848e5809480eb03a433083d906ea01c429a80110a6636a41c490990c4100260048b5f017a00245af8ad9016200249b1888b115a042c4ce86e7034d002600881ab00e21f0c00a80b101364654640899d0dce034c01780d7115a042c07d810f194217ec2fe85ef25be4b6c97089952882209c4158d83127a0bb475089e3001201d4050410f94fe1a6466c894f0e722bd207dc3d51101035e0588015232a26743738c8107b201c4019908f000a195433084ae81a700548ca899d190201c400880310d9e32c406988ad0179034e05886e702164b2498f869903aa253a04dc09b110a00cc069805681370f6404d8033000a075c620812715b1026e008802f002a035c0d5807107b202c4456819d021606dc4ce8cb11c3e328404d89a30d3233640078cbf0e3a2b5c07a80c5039e19a40aa40d780e20f6400a81470231026e9d78b08803b00440d5802f06be0ad437d8c9d07e5005606b8ec90136035c45680150f264eb48c88887003a038e058899d0dce2b6434c92788143043c34d8682803b1e4c00888850c8e227c890401581ae22b4573809b01ae02c400881ab01c605e44f28867005e) (ReplayFast.packedGroup 6 0x1dc40418827127a1ddc03a885b05da00cc1888a0280b700fc439877100e20024002803111760054049808300ea00cc82e8077133a17f42fd869d19b201c400280090062024c4ce869d002a24f44d88b41194600440d580a51e0a016c4e0883d04a2278203bc009000a00c403880930f7500fe03b877100e20024002803111760f4c00a8505010601d401980ab17d600fc3de8a8314f6027c058ccd90d3a267201fc009000a1dc403b8075015601c445d80330106005401f905d0f76267434e8cd916821ce443c80af802206ac8348898815701c40188005001229dc5f780938f5a19ea041c00911621b8c0388009000a00c445d83d3002200cc001864717d6002c0d68957051501de00a8623001222ec63b8061800610ea018c00902c2002445c803080b700440d58f05138e3fbc4eb4031801210ec01880150a0a136c5868031160a005444590431615001600488b1000a02c202bc27b137d001603080050012015c18087a10dae22c445d802f00b600ca038c8b900110186004843b00c2224c00a85050012001445c8093002206ac023800911721e842354061800a002400881ab0f2622ec45c80610dd2011a030c009116200cc00287931cc622ec00881ab00b600bc36b8f2c80b7000c0028011035601445498a4d12d2382a002c00911720014445803100b600244588033002206ac03b8a9680b700244588033002a141400881ab00b601dc8f2405b800a06dc00a85050012191c02d85d9073a50341ef8d0c80b700140048715036e00447318beb0dd20f1c13e4005800a016c00480af0875016e00488b10012018401988b900b6267434e8015002206ac03880831a8e4e4a041c0110356014454f4071802206ac0288a9a80c3016c38a8647133a002400881ab116200cc7a3906720b5016e0048011035622c445d803300a22a5a002c00500ea00ca00ac009002a016c0b08aec80b70054004805b00c200bc0ca80110356002445d92bd07ba22c46e48033000a2c0452b896f001e17a44ce8a91038607f2030c0090f5600440d583c7117222c40418033000a4274055405b802a01c402d80091172018202dc009078e1e7c45880b500b6153c16340b5801222c4058c033000a02be00881ab015701445484071802a01c4004802f015601d40198005160e22ec00a8005132a2c0400881ab08860d7c0048003160a01447828f5b19ca2a4446f89c11e2e0f4c02d893514ae25bc586862d199641843f6848910e6288425681f10eb502ae017800900c201c40db8cb1002206ac4568033000a29fc650406191620182038c009116227d445c80618066001493240158012005403088b90cba01c405580af016222ec458915111da417402680b5017a035c5088bf501a6090408e9001138a02fc8c640d7815e00248a8804d0cba2b04233906b09da16ac93a8bb11bba376c94340d3801222c40198a07134a209c057877314222fd4120811d2002271437191891116028e4ce8e510676028a05fc88b0e2202442d585771bba475a05ec009117202ac5a488b1006622ec4768b3d0fda437c59e8b49006602f482e40b5801222e405588b1117623b4019905d016a2d2459e87ed21be02f601d80cf1a3d02d600881ab005e110c1af8009117202ac05888b1117623b48a89307006602bc05a92710ee502d600881ab005e110c1af8009117202ac05888b1117623b48a89307015e49c454140b180ae02be00483dd07c102ae3c7800880e3002445c801100e2197400488b900ea002453c8bee80eb22c40044061802a2bbc3238991001200c4579807511720f4c4588afb17d600cc0308af71c06209c31b8a73013a394419d809f133a028e34e80110356260c78288df178e283c34083ef1cfa057a04fc64700120f4c8d7409d8dc61b9c375899c80c30054577800900ea0f4c45c8031116200cc57d8af3135a018204dc6f10a1101d600881ab151e00244588051006500c645d8008802b002400a803111762bca018c009002222e4018807193d20f741e991528063197400488b900620f741e980578012004414c4031801227644588116802b188c0048715002a0f1c01888b907c219744ec89e9116200cc038899d00ea042c02b877280eb188c38a8071133a002432e83c713b200440d583e113d2011c08f8903040a329c2339157074901c6004865d078e276400881ab07c227a40238883212a002c08f870f1bbe306c48140578066015c413803b1679015e6c487ed0fea1fcc4d28b3d1dee394401a4031801222c400a80310dae00c402b8033001200541e388b915f61c5431180110356061c547805900c32bd43f68d89202626744458af880b300241e38e0d11721e4c0a084ff096a3c8413684c521de3cec2c282550706391c27a81ba80af002400881ab02223cb2018c009002206ac01880571172061c7018b5f151d015e00480571172380a02bc0330012005445c8afb006229cc3118af713220f1c38a80110356209c0c38a8f1c1a3bdc728833b137a13fc03684c5006a2674856888b0c3e23ec57c8b890e1e4c04120833116d500d63768011035617d434e88f6806300cc0048015078e00440d588b91c0602ac0288a8e802b002400881ab002a22c401988b900a200c45478111024e1c0c7014031801222e473188b100661c540088f170f6e4af48698063212a100c5e3899c802b))) (q (q (ReplayFast.packedGroup 6 0xc0a240e3800646a206fc0031c39035e0018a8481a7000c59c40bf800626d205ec003118d02d60018b508163000c1f240af80062aea055c00316a9028e00188be813f000c461409d80062d62049c00315f9020e001866e80ff000c58f4077800619c203ac003161d01c60018aa080c3000c533405b80061efa02cc003169500fe0018b42806b000c3e04033844a4ada018c7f71b1100be2fa8f010d0100760438ad103d6187200ac003027100462c38e0f0bc5002e0018ae88013000c46040058006332c58f4003806a00bc0048031116200cc01f899d000a004400e8111001622ec0768059006a00bc03880091162000c019803f133a005434e802919b2299202cc071001222c445d8033007e26740058015162a26dc58e4035801200c44588033003a00fc4ce80050022044400580711176005428286d700b2018401a8b1d00762c5a01ac0050062004400e81110016005428280351042274c00483d300b61b5c45d805913e2021c01f870d133a01c46d3800f09a203d421b920c80c300d40188005003a0044088800b13a600241e986d711760054282805913e2021c23f803f133a01c44d08b3714ba2c54598882d105e0184007873f0a4d018600e8031000a0044088800b13a6002445d8b15007e26742fa801514ba00d40388b37105e20b428286d700b226841e989f1010e11fc0d58879001e0d9429340358062001400e80110222002c4e9800907a61b5c45d80150a0a01644f8808708fe01c44588033007e267401a89a1166e297458a8a7b166217d400787ed025a03e407e889b13ae149c4fd8f4e806b007401880050022044400586d7002a141400488bb00b222c4019803f00c200d42e587ed14fa2c5c52f89a5063500d6030803f133a002401888b100661a74002801d0022044400589d307a61b5c45d80150a0a01644f8808708fe01c400189b1163a2d042fa87f90fee02bc43c873f0069018601f899d001222c410b405b807e004403a8890807f00140188011003a04440058071001222ec1e980150a0a06ac458803300b62cdc52e8b1511162cd403b8a7b08de00bc02c9013007d016e44580710016016c58e8a65000a00c4008801d0222005428280091176000c1e9806101261e4c02c8d2310664074017406180e200244588005169e00cc1e990131681016e00488b1006600c400a8005003a01c4445948500fe07b4646403f801222c401988bb002a141454591fa803b00fc00e899c807f00fc0058b19001222ec599801500e22d2403a80330d3a3daa00ec03f00e22d2400488bb16660054458803320861282005c0710012001401883d3002a14145f5800b003a027c44585d8803b00fc038800b1692002445d8b33116200cc00180b10029002e00480050062191c1e988b117d601c400a8505002206ac0888be11f7a072c01781bd0752110c075877f09ee1e0c043801d041608a403782f7001622441388e3b0fb1002e01880050c8e0054282800907a62f84008811100e23ef40e581bd01d60ea427b808717d61e0c0d5802f08860074105822900de0bdc85691f8800701c40188009000a0f4c00881ab0dc6000c02d864717d627145cd88b10dce02744ce909500163ef427b87830396222c9b7802f1032110c09d8fb3215a007494e400380621b8c02d8b9b01ea00440d58005001222ec01f8b330222000c03886471f7a072c0178a7b14ba0ecc7a9405b801222ec03040038012001401888bb07a62f8403a8003006500fe0388009000a22ec00a85050ee200fc13c80a30f7a01d4019805b000602741108b3680b701c400a8505007e09e43b880a30f7a00c405a807f01be20ec41e882100ea00cc0028083013e267400488bb01562cdc34e89b100220f4c32388fd01d6016c73b81d30e3a3fbc0e788e713820b8403784c51f661db41388383063a28c4193850c816b01c400a8505007e09e43b880a30f7a01d40198031000a020c04f899d001222ec0558b370d3a26c43a6805b008600440d58d890b7e394473b81d31fde02d41258445106a1ddc52388751eb502d647588e7141e05fc30140ab806201c400a8505007e09e43b880a30f7a0014041809f133a01d400488bb0066088434e8cd8810701c400a803f00ea002445d80ab0066016c0218082815700540388075006602d46a380091176188c00184dd015502d63b88009117601c474b8623002a000c4e540a3802a1dc40388009000a00c445d83d311622fac0198003014602d474b89ca816b00540518d47002a028c26e8009000a00c445d88b100660f4c5f5800300e202ae4e5877d02b9028e0048005006222ec458803307a62fac001803f002a016c021807101072c744cc8b15104e172c72185bf137a280a02dc05b00e20024002803111760f4c00a8a6514ba01d40418d471e26220a041c071002a141401f82790ee21ef453280091176016c52e8979104e00cc6a38a5901060274051405b807e09e43b880710062001400a85050012398c5af87bc807f1dc40048005006222ec1e980150a0a00fc02d8f131162220c05580b501d23cdc0848dd9054e436452d40b580e200c400280091496024c983408380e200c40029095013e4c1a02dc03f00e229940048005006222ec00a805b133a42546a38a5c80b71dc40418c9f002900fe00a80091176016c53d80711506172c4be803f10e6) (ReplayFast.packedGroup 6 0xfc05f87db0b361ea40388db102fe27840f780a1030e06c40f4814d00c21d9c32480dd098a186c3ea80c283d32ef404941b18d3a1b9c02c80bf01e24afc98780af0746018424a8092830f12f43b3414d8d3a1b9c02c80bf092a1c7405781cf089a49a2050c06d00d206da003c889000d014e66c8092800f002c05a80d3084622cc05582fb012a1b9c00387e10fc602dc3e48052800f0a2c01f87db016a002c0c3814d00b222cc17d80ab0fc61f840d884c50936108c04a80d30dce048c04980bf000e17ec3a3854b03d2035c13a806f0302124405b82a309a6028415f816311cd07a60698123012602fc2a587470bf6001c37385cb0fc6390c24884d30142389c0b188e7054506c601f88b301a6025437384230ece1e5c071803f0c3e22cc05580d3024642fc084808708fe1f5c2a18053817e014c05b414d812a061c211800b051600fc01680d3016a1f6c0a680610dce20c43a08893007e02fc72785f50bf617f403f81d31862024c73c81b103d20bcc17387d10cfa0fda0d8c0bf016e2ddc151414d81a620c472785f500fe19240d88e7b029a3f4407384c50ec6011c03781b7019602ac15a80b6830f108c005828b007e02d401686d1085e01c43ed827300b222cc0c382758f2e20da139c0d304521b9c36882e1085e01c434b80bf0e8220c445980ab0fc209cc43c87c90a920a1413a840713dd014e1608052858b024c0918058857b19142618a2d217e373421784e900da0952016c02d00150a8e3f187e1138107a602e89630ff900b6145803f03d20a8c15e8423023e00b404e807501a61aac1ac8071078a4a12016c11f08460d6403883c500ea034c21490d7037e0f34a3080c5045a0d4425d802d00fe025434c8cbe857b09a444482a300ea07a409480b5017e02743ef8a36854707a443b828b007e034c05a80bf05460b1c162929f00e20d5c1ad835d015e01940908889013a1fac34e82bc858f0a8c145803f03d209a4162c423023e0d641e280711b5203a43f442a383d20a8c114823704d2108c08f90a706b201c2151c28b007e0a8c211835900e210bc12842a38d2e07a443b80b5017e4a7c038835706b60d7405780650242222404e87eb057907a60f4811f04d202d4145803f03d202bc08f835700e22f2c06b82c711120274097809d01a61a743f5835700e20d8c1b08877017e1f6c37382a31e42060416242a38f220a8a163c28b03d202bc1b0811f00c221dc01f80d3016a02fc3ed80751112027409787eb0d5609a44c586070126126c6fe42afa00a024a0f4c0b5055e02743f5887701a602fc0f48697059a01c41ac835b06ba108c1638268859b07a4157809d025e0a2c01f80b50fb60eec16687511c1a3c8418b8791046e016412890cd216d0b3634b809d10ee21d4861807483d30abc04e812f051600fc06982cd00e207a4201842521b2109c167932700e90b3e26288251c090b3605a809d0fd621dc06980bf06b20d6c1ae842304d21a74163c6e7057b0af4162c3ed0cfd0af666a809c856f204425d8fc704463bfc0848259093218d47e541e9851600fc1dd8385045a3f3c157809d025e02d405f87db03d20944211836706ca0adc0c091c702fe11fc4f042b787760e147e780d309fe0adc03a86ab26f50ade11680871e42088c43686f883d33f3c1dd844d183a2fb495f84ff09763f1c4088767021221bc0f442af90ee034c05a88890846037c04a88b301560bec05b87c907e21a1a153c8770dce1a02151cd3b00b10a7e2f78e4e815b02b4127c299108a413a101c73b057a084c1278202853308740fe801285270ed4030428b8e9a06260c48bad12650a16142867d0cf209ca142c3f70f920b04050427d8cbe302213ac8770cfa0fe2139c7d10cfe0b042fd805284e309c42a5867e84e321e4100836502bd062605a80ab0fba00fa097c0b50fbe02aa081c103031250ea081c12f0206204c1ff426f816a393c02c41af84d606ba133c7c71d2100b600d802c821b113408642558ce61b72128c6731121092e3398710848f19cc36c40178ce6005a0bec67302f9090e3398562847f4ac44ce417382e6267211ec55d133908de361899c84571b1c4ce417582ea2672114c6c51339088e2ab899c84431b244ce421d8e16267210bc7011339085637f899c841f1b044ce420b8d7a2672104c6bb133907f6384899c83ef154c4ce41f38ab626720f8c71510a2224c05141ed803613dc41941eb86b228aa016c3bf005902de44380b683cf208c64641d780362df2039c47100e504361e2810c82931e8c0a441cd8f6a02ea0e5c34f1ce5070e3cd859483833e8c2f341bd8c92255205cc657017106de3d4892e819701b421540238046032a0d6c9110a6d06ae3da8cd6804b009410a40c18f460302013c027145d069e012821c833f009c50f419d8cbe0e320cdc7a31ac906561dd920c8313197c61741798f2e40fa0b7c6571b0105ae3d7933a82d3195c85841618d3234fa0aec797096505563698674829720246c34147892645a20a2c4b70e9505064d78eea827f1a544ce413ba4f602ac05a8b91007d04e605580d31202024a095c871068e027a001c0031e11049e001816a8243000c8bf40b7800602da08fc00311e10466001899e822f000c477411180063342087c00312cd042e00194548213000c4b240fb80064602079c003044503be001924a81db)) (q (ReplayFast.packedGroup 6 0x49c72c80b517e20274001800b015e01c41d8806103ca02ac04883ad00de4eec2e985850b1e0a4403a829f0e6e193c3cb80ab147604fc8b08d9302a21dac14b8b8a853f28ec10b42918cb61862142c28501a50a2e0288422850b002c45a806b00d2000c40e8273813a01c4138c051049f223421140038fb6002c407881b0ffe000c0bac8bd01a5000e05a81270f52002c0578071013a0ec403081df1b1208fc0fe8c4300b2000c3a088950f961a5c0288543027e05d4211423f80fe225c2018373081232b4211889500ea05d434b83fc843f3d4407388f4843b105c20c8f508033338c00c420f8ca63704089804b292610d40098349145213b403785870a7d03062b587b5069a0cb421a88430181081e3228a2d228213c469e804d0a7216242d585e483f7082421f41d38246074c10387af09862d6c0388889084607ec04a42078f5e420432b80a283f70d6402c80b500fe1d047ef41d38f5e44520c5cac108461d040c58e2d09c201c20a3d0c9028d062e07190cf190d051e9dc83a4824b17bc05f827101b102f6105820f00dd02b61328f648143262c0304045917a002a016c3b100c1001e0058007004a04bc45a809c804b22f4003c28b007e1f6c00380750142009403880bd005a42fc116849b1d4604bc04e800b20563dc2016c0b5000e01d40168423017a034c022812f01560bec04e80df012a17bc04a80bf132602da022c28b000e01d4050802500e200b405e87db007e01143c887670936062c09287910ece310c68c8251015a027c0e284f1028e3164095821d047e04fa0e2c833262e04740ca418b807e1f6c3c88767093602f462b8094824b331c03f40bd81a61aac34c8095013900b6003807501a6062c05e86ab005902f6145803f01421f6c05e87910ece126c003860700e900960928423004a02f6097802d91120272012c0a1051602d40168007008a0494211807503160092056c1ed049e3182012c0d3004a1b9c134402583a601d40698eb510f21d243e281c5007e1e441b480d700ea034c63c867f00c202b4220812703da024c05e92250c0e3bbc304871b0a160094148802283a701d406981d7038b1aac5d6809c824b011400040bd807e1f6c2b484c70ecd011609280bd024a04bc04e804501b322242114045816a049405587db0516001c050812f013a074c01f87970ed208343b3849b04ea350c3f087e328ee01c403a802d017e3bd446f88d901b20244046804517ee158403f80af27b21fea022c091017e237c46c80ab0f2e09e40698061008a0f6ca53804b0126172c0e2850e81b3083403a803f0f2e09e406981e9015e15840228075041a00fc3cb81e9015e1584030849b1716090414b839901ea03640fd809281b312dc13b81df01b107ee5e780aa83d309945c541d3807e09d43cb87671a8606c40e988890846110c05782650b6d074e21e803f0f2e1d9c0e9921d0ff6222405784430845074e01f8797273906c621e8797033612dc13b80af085a110c1748422824b0a2c01f80a10016001c03a802d016a04940d8807f024200fc3ed947700e2034c05f88b3013a1aac4d441b1887a01d43fd80af0886108c3cb80d31166027435581fb04d104963ed803f024a51dc038879700ea034c0d886ab03ae310c0e98013015e0574132811d1ec9075e06980bf00fe04844d441d381a61aac1a6803f0fb651dc03887971886004c3f58279017e226420184090822108c5118451121e34ac03083b10ac2087c1c841258f2e211413183450f1621c40a38766814300b400381b704d2002c145803f005a001c05080b500ea034c092809d025e1aac2cd80ec824b049403a41b7816a016414f8074836322cc04e41a1a40e01fa050c0a1084602d402c8741000e01d40168879031717bc13440a1816a00b400380750142049602c811b853e0252050c0d70006001c03a802d01a602d4050809c81c343644ba84fe8143016405f86ab0316393c72889fe800f00b4145803f016a1f6c0058007013a04bc050842301c201640018ee90236024c3d4812501ae011c03f8d3b015e15f41dd82511c1a053627f84c5046e42fc30f82b716e1046e02c809d0236035c0238f211c1a0eb40a683bb015d05362218b7e8237166c08d412598760162070c423013a0964070808b0237014403840e19d46108c070822d008d03863c8818704b2108c070807f008e3c848c9808721b238348088fcf075a018469b80ae81c31e440c387670236119456180e08237048c3c88c431cde061c41980470256078479040e18f221194078808d0186185412882990c750286003809d025e002c145803f005a1f6c050812304b21e4475190b9030e038462182f51cde04940d0814d023611920d0cea30f22505c1038c6700de05b4200414d906604ac08dc08d02360684200412b935e04ac88141258f2209d40db8d4305d103863c8818704b242e4091814d015e06c413a834d036e350c6ad817101c20494061843d08a203d4a2983228363048c12c8791030e05343c887671d46048c0d8921d189220ca0d8c091108625643c4414da1723a8c3c8844d130a075c0d08401023605c44d793ff00de4f2c2d485a68143001c04e812f00160a2c01680b5000609a402c8741013a034c05f86e71c9e39f42fa85fd00fe028406b8cdb1ca202bc4f0806502fe074c03040a18d3a016444c84030e82) (ReplayFast.packedGroup 6 0xd5c1d68277007e402c785847308f617d4107807e83df002c093800300f222d4057807106ae1b4c11085890b1a01d42f781ef00b23c2c01f87af0ecd07be06986e700ea00b4093804b0f4600dc29d84fb00fd01e60058079045201e405580930b96221405a8007197505e644280b482cf024c14a809480f30274038807904e20bea0a2c797028a1f64446817904ea3eac16b41458ece493406e82752109037632d861b04ea148203cc1450146027404980ab00e2093c46b809d00e2014421180790392215203cc09d00e201442118697005a002c0f280af024e0eb42de85c10b8e095c13f86a100ea196c83c873703921b8c32d80bf11aa241446f805103ca0d5c13c88570666233c15a807908920c443e3839900fe03d42fa81051fbe438c0b380dd0d0e07bc20e427f817e01744a38715013a02bc0388357024e09e444686b7016a001c75a8ceb0a9a233c18787ce84af10440e48896849f02ac038803f013a1fb444b8409084609fc4468110828b01c40a2809d015608fe68380b4840709a42114145828a02720ecc22704be0b520e4c88d000d05be42a8007028b33f412740e783ca19940a240739fae07240e3816f00de01cc99740578f8e4702001c00b005a015c459809d00e21f6c00188970812093a001c0e7000600fc3ed8de70169039e0168057001622f41d6800b024e00b4001805700e20d3402f810b01a600fc24d88b3013a1f6c101864903b2039c3108d890455080e090807f075a002c093802d0006015c057807106ae0d3402f80d3012600fc24f84a71166027405f87db0406073c0ef86b1100602d408887e710f2237c2fc836d0ead080e005802d000600fc02b8127116601c41d6834d00be024c04e80d3015e0d5c090825700fe127c25380bf0fb604a444b8da72046103c208823f020e041446f89c11006290c46880b51e32080c47342578fb6141c8138721039e08fc0ecc803022209fa02fc04b0f6a402c18382b2805b02bc016807080af015c442805f012602ac0058057116a034c3ed82fb1919015e02b8873000601c401f87db04fe027209ec5ef019d015e02b800300be01c401f812700160eb409e80a300060606057807106ae21e40a8c885022104f60f2864f116a0274079815100ea0c6409e834906120a5c23e4151812602740798b810d2e1a8410a86390e6e13e40a84099820e041408c40578016049c13c80af000600fc038805f00fe07640498357015602fc3ed81810522026422586fd020e0e6420f82b7104e095c48a89130506248442e833d00ae0bac3ab837b1e3e27ea15bc0af000600fc055807103b21f6c141885485231704416885483031f6c4178c8d0451026600580af000600fc038807f03b20d5c05f87db13ae0a0c04c88790bee17e446682130ead026609481111016060404c88b501a6048439042838016017c04980ab0b9608a645a80d283b31f6c0ec80cf1031076604e80bf03461a943538bb5112e27041b8800f0eae041450c41a3912a02720a4c09d1b12034a09ec2f7103d017e093800300160eb409e88b500be03ca09ec505015601c405f8003007e1f6c057812701a605240d180b505f604446c281d90bde17d403f8c9525fa00dc02c813b261a0b8c09e41d98fb6010403a865f0452186424d8de6808302fc2f685f30be201fc01b805907163ed43ab93d5042601042b641a3800600fc44281498292034a0bdcc8910f22ed444b8ce51b6217dc02e8371126e12b43ad4149813a141403880bf0fb62ed444b8c8919ca36c402e8371126e359a02fc0370096079433289c91fae4ce40e4814900be4cbc14141498f461cdc03985db265e207a0a2c04b11d237040bd92bf09d6051200cc65300960764118815b002600640d194928007000c057812700160eb403883b10292203c40d809d00c20a5c0ef834d0fb649ca0a4c1490522028a15ac051112e108c201844f08f90a460a4809d0fb6168c0058127015e000c03883b100c2052404e829703ca1f6c1d6932f056a396403793bb0b1e03bc1348fe3052201d215ac07102920274138925c82db02bc03883b100c2002c0f28051112a108c34b816d04d20ff4151cfe300e90a5e17a828a8293002c45a880500060a5c00580af00e20ec40308bf103be0bec21680ab0fb6034c0a4826f991a024a0a4c0af00e20ec40308357024e002c1d6804b0f5e074ca498075002608c403f85ed029209ba14bc805001602bc03883b100c22fc40ef82fb085a02ac3ed83ad0a0611f2118c11303b3194c6e041518b160d52001c0030e9a1f6c057812700160eb40a88715015601c41ab83b100c20a5c04987af218e01d4118880517e202d417d81df053e01fc09085ed1dba076446480f5020a1aa475a8d8f033e1c6214fc04b012200dc2768653086a14fc19985bd10b10a5e00181510e2a0a5c40280a2852f054400182fb218202aa142c07f0dde0cda118c7150145054600180af024e002c1d680ab00e2034c1d8806103ca0a145f88e59013a02d40a886db00b208c403a829f052e01bc2e985850b76134467642978122023c3ed8349061211f444a829708c508c65f8809d0fb6196c7a882a30ebe08c2151c05906924334a18415197e2027400580af00e20ec403081e50122023c3ed8127075a1e5c0a8834928620c2412f847d112a118c34b8fbf00ea0a5e350826882a3)))) (q (q (ReplayFast.packedGroup 6 0xd0464a838b172e4f52033c0ab006e0164413803f0e72006403f80750bda221400380b503fe034c0ea80b2806f002c0ff8037110a066c12b4037807e07fc01b8885000e02d408880670f4602bc069800b019a0f6c02581790cbe06742e2806f09360d246be875a819b0064069807f00c200a404a4067815e006403f800b00ea17b40698edd03b603fc038801f00c100de0ff80d3007e024c44281a50169006600588b3003100860688c790d521ab430585610436203401080f70265006600c827d003207fc44280b5006e0554155404183de00fa01bc8850016006417d800703fe034c055827900ea3234049801f00c200dc06f8040806f2214003811103fe034c05582fb00ea32340498889224e047c43c85ef0129006600588b5006e2214038801900ce01d405a81e900b2222421183590235019e01b888503d2016405a800701a602ac14f81e6803300dc44282fb016a001c06980710156002c0018067026a050c04987af02ce0f6c066816b00de077c00c416781a6072c03a414385f6001c64680aa826b01d4057835700161e5c09a92e3177209040bd83910ed61da440b81b0826b01d406981670155019e01b888505f6001c06980ab053e09ba01bc0ab007e221417d80b501a604d403a8bdb0126001c038800b006e449c016805900c2222421183591e1617cc2f882131435010601f80b5000e02ac05f813b192a4bf418782e3095635cc4674037815600fc44282fb016a034c09a807517b6024c088800700e2000c0578357006e016403381270716361402085f30be201840a191350de6046201bc07501a600dc0e5c061226e02520a1cc950c0a35cc40641358c0200fc44280b5000e034c03880ab017e002c0e582ab0a0a449c0168059026a11342298ac1084641ac14c930d0276325441c82c102850aae01f80d303df02ac74480928397221408880b5000e188c03880ab015e072c02c8d850556141404a8007016a01641c580bf03de17f42fd84e3190e24ec12988cc8557034c05581e783ce024a0e5c88502220bec05a800700e20254057835701a602ac37388790f9619dc66c81cb0125084e06886ad1dea35cc3078fef04261bc43a9930d0231056e71680d881cb0f440ef80e502b50aa67e38b70853f22140e94297897a05ca141cac1028d09fe560837e805b04545bd802d148a0e8209ac00b078619145ec8d01026a189a0aac00b02aa022a0e5c7a3039509f6005842919e9039e1ed80e684ef0c643218d3d0d1d07fe45a800a834320fc8374047808e108a059c0d3017e01fc09081a11d663bb40598e231dae4bd43e584df03fe0e0206dc0db071107ce2ed84c103e509ce10a863884e309c413988490f8d09ce13882bb20f509c62788f790f8e2dba135c07500fe17b413541f383e6164a0f4c79728b61fec19781e884d73ff4030425d91a62392125cbbf1a7a13c4769811d196e31fc12580f1009a446212bc093015600fc05a8e8901a504d60348134849f1b9c38d41c18b0e0702118c0e90461091e14d806e841f08941074231897e0e5a114c25d120508861118086841f097468083a70552071c190845e840b09ac48141ef816a33b402c41d7823e21e2066c8b501a603343738094819b034c02c87c3019a075c03a8007017e4bd404a85ef0d32264c06c41d78f86001c02c86d3116a22cc05588230156034c13e826e82f307bc0eb817883df10a403141d78da6075c13e809283b702ac716842310f233141ab80d71efe02ba0ebc8b303ae069401f41d7902a131468781b79112038a0d2ce89015505ee069800702f6027402ac79509e21e34102844100c23da419681a50306190492b8299101e17bc34c8054834b083405789590ac208cc0384181951605ee64480d282ef0aa415587b5009d05b6862808682a3033c05a4127907a517a077c34d0f3a22f474d82e51c8a05da065cd8904d1000e005800300e701c445e80d3116602740398025012f362403cc051040501ce44684231e8e033a016c1db0461000e001809d00f21414057807106ae02fc016812700160eb4065800701de00fc0798111006e01fc04b807500e605ec06940738cbe067401b87a30096079403989c8812f00b4093807901de032c088803f000e02d4057807106ae025c43c40ef81960bec00380b500060274055802d024e01e4025800b075a05ac3d781d300ea341c35580d303ca199422d815101de3f5c03790b902d905460f28019853e0062065c273000722140018075036e00fc093802d00f201c405a8007022208a404bc0ab0bde0102001c003036e00fc01680790156197c44280b50c32126c64a4003836e00b409380790096002c1d681810da20d2400182f9012e1e8c71540038016049c00181810da206dc065820d02a206dc01f8885000e1d5a0c0c075036e00fc0058181024e00b403c88b5015e01c41ab83ad012a034c2f782471e16077c0d280591b1e00dc07a8d4100fd06de0058127005a01e445a8071015e1ebc86380750f5e431c3a680d306ae221404a81b70d3200dc0eb418180da01ac03c8127041e1e8c13b802d00f207bc093820f006e01fc1108180845301c405781111b09083e02c812700f202bc0388357041e1ebc01f80951e1617bc2fa807502aa01fa110c5ed04fa01d204bd2e7012d083e04a8059001601b40358127005a01e402580af00e2) (q (ReplayFast.packedGroup 6 0x49651d81248283082c40381f2802b03cc014801500ea012c1348133911a04bc7f1405581a2046200ac02d002a00a402380f30156016406b807f104e01c405f804b04d217d446b8cd5111a04bc05a8e4f06ba0152023c07f005203cc03380590266024c8028268802b03cc02c8029008e035c4468141049a00520a0c0f30156012c01680670052190c10e80470282223405a80af1aea11340a1805b02921a5c6834149889a190c10e80f30c3201cc26289d50ed20bf481741438c860e8c7838dd51ee642147d08012828303cc02c804701ae00a403280af049a223400a4047805a00a41f580f30156016403880bf00960084057835704d2223409780b51a0e1d0441386970d4e1a9473580c506ee103c02389c082330464134408d81ba196c04640dd83b23efc842880904e902367df861901ba097c11392f7098a40ba02bc3190505005e32781e502460c6410f821d1bb20bd402b806905920234200801702fa445c0a9413d9b1222543508b048277235c7bd8d25138d04d632d81e5043a0432099c65704c104b61498070825710344d34125911a02d208dc8310e823ad464582c111a104664bd804a821f098c9db407980e201e4025410582fe3fa44e040479232011a07dc22b046e01ba079c045005903be000800a8043008422680ef09e648d2039c4011ee639aa000c02d0e2a01c401f804b017e0004300807306d602d2039c03f00e62234055807100964abc21140cb8392032a028c051009503be8709057277101ee03d81d1029e1c7a00cc019025503b600c81a281bf00640a440d980320942060c01904a902b600c9098814700640de409f8032043a04ec019281d025e00c925c812b006407d4067803203ca004c0190011017e00c809e8097006404e402d8032034c038809d005a001c04b4047990e0b0c3e6402d911a00a600c807105160272013c7f905bd008e3fc889705de1d5a010c64320ae1f1c31c4001807e0004055807500e2006404e87ed1fc6006404e92af0405003600c80a28003002c00c800d0006027403a804501a61aac038803f0002016401180930042009c030806501d9009e00c809d0d564da2011c00100b20114006800301a601d4038803f0042008c0168026804701c40309137019e006404e86ab07e9008600c809d01a602fc50b807e800300340018075007e0114010810b0001008600c8045013a011c03a400d8016006402280d300ea0084049809d0d5601c401f800d00b2406c5c085f100460252006c019008a034c03a8021013a1aac038800d00523264077402980320fd404e400d803201d404e8093021600fc06b800d027a0362000c01901a6024c04e80711a1201fc01480d700023d2c211806500c10086022802100e9009e03280010845008600c80ad00b2141404e80d30d5601c401f802701ae1ed41a68067015e008403080c100be012c2b583db086a38ac438900b04b6236c85285bd265e073c3914021807e034c0688021012b006404e80d30d5622642078d25007e3dbc04a406780e202b400c809d007e034c02c802701ae019c0d58061226e033c06c40278e721aac4e682190c0a21dc1ad835d1a4a009c30340d98032060404e40ad80320274023c0d30d560fd47b0804700fd00a6014804f04ca050422a90fa80471fe43fb91350045017e1a683db00bd02562f980270c1d019e00c807f0bda016439c809d226a21e45da8d2506ba009c1b7860a809304545228266801b019c10c800d174a1cfc39e80490045019e3fc8e9c808f20fc0678c691bf5010610a863a806f08545b74029869a1e746364019801622d444280ad006e00640058029116602ac05780d701a6001c03380b48053025405a8111007e001c069801901ae00dc05780ad0016011c2148bad0156010497e80630eae018413d8029002a01fc64a849b040d02de07b8210815b221404a80750bde034c34c8889084602d400c80d7006e02bc05f86e7175a02ac0568ca102ca058c3a387490cfe264c2a48249023102b634c86e70401019e5008cbd0589011e00c8889008d00de00588b3006d01563a08e5107da1f2a01bc019001602ac0698067006e06fc44282fb000e02d404a86e7197a024c0568889016e108c15c88550b92227c15e807500aa016434c8741024902b60698037110a02d40558007012a32f40498067001606fc11690d7018a0eec03f85f5015a3834043812309fe2224156818b00b102b603f85f501a6396c03a4067807e002c01b81bf041a221400381110ead00de0db8019801622cc01b801900fe002c03380750bda221405a80ad015e037c02c872700e222d41ab807f00ea17b43a680bf01a6048476e89a9020e041475a88c90d321aa435681eb01b1037e0058741015e075c7278bcb06ae01c2056c06700ea00dc00c807f0016037c02c815d015a22d407a8edd01a5037e44280b50e82002c01b84e100e2006403f806700ea17b40ad4067806e006403f800b110a0a7c00380b505f6024c033805901be1c9c057807100060d5c04a88b500fe1bd42fa80930156034c2e5800f025a03fc42c818d06260a1206fc059019b1e5c059cd650015019e6e580aa806f221405a800700ce1804005803f006e016400c807f016622d405a80070156016401f80bf01a60d04643813b19da32541c592fd03f20c5417184df0bad02ce300807f0156) (ReplayFast.packedGroup 6 0x6ee8eb8000836f440400041b5a1b200020d8d141000106be8828000835b404400041aba05a00020d4cff1000106965f6800083473f14000419d9a4600020cdce0d0001063e4f88000831b2f2c000418b87760002075c0eb000103a60748000830f000c1dc4181870e000206ac00301a905fe20a800082f708d40004179845a00020bbc233000105ce1e7800082df0ef4000416987a20002056c00112b636bc056912c818f00040678795013a43f407081691582065486480c681c30384000416d800243648aa416b800207940a58d230c9e03944268e5923dd05a62e9879509de13040d641678416085c0fb813e80fb478c814807c80d3000427f80692021059600082051c1a13fc262861f010e088c72384f5158206548648a1d224a04fa0adc6431ea1008632b802109d61cc46ed412b8122211c0da40e78002079480340db814a225409586a5138d0016000800524aa421205dc001112a225c34b840300424cdc00d816c80670004327823303ca039c403876d0b0e163425d873701b61f1c1698032816300043d788e080c7100c031408b8002037405d8a8b1b1204ec11b829a811300040b180dd01120734545808b0002177425f8d89046e02c2008c167000202ec044834d01ba1e7404581650022004c3c29065097203640ad4167800202ec044834d01ba1e7404580110f0a190406c8298802300040b2933310e2021c00e85890022187a0b2c8430baa21c20b1c00104be15fa0a2c447000103ee00080e9071208d407d8001028a0e1c21380d082bb28f40bb415b844612620acc1fd1ad9055e000864901163f442c69140826b00049dc8194821304d41a58034820b00041de826522020f2488e804f041e03c201cc0010f360eec0e18b79020a081402690d9007225aca44810882ab33d4000415380021e5c470414f8002131486c84bd01d6021c037822d207a11dc1c2414d800242fc3b3876d1d4e421430f8619010e11e42ac8734828f00041e8865b17cd0516000861f0c361d8c5d040dd80021e4447040c38002096486c8791024a01bc0758ff9053a0374115861f070e186c25e83d102e6020c0618c430c6a07120a1c00107760e9c5ee864108aa3b3209dc08b0001018e031800081e7000404482a520ae022c423806d0aaa1f6451882d712b603ca09ac001077606bc4838bdd028e03c44239332800b00043218efd000a0c641e791450c32013c0e089b30026098c89440bb80021e7405d4133a1260002059c7a3016504b6000865709e234f45df8dd502d21f1c3838efd01724d44121884902ad04765df8271023a38d4125412980021e54a43907d0ed104968c9800082330004842823100dd0436000879b077606bc74d896b007213ac084c03d0329041e0008c430389041600081c30f360eec0d781230a9e47544b5823905fe06ea079c001077a08a2077cbfb0001028e00083d10145015602d805481c700041dd8e0d01c613fa073c00121b233d2046c00103ca0f443278158808f22f4023808c81c71314036880701720004790876d0466016a06ec0dd01a2206c071802d8002131425e87630059038e00082090eda187c23c80870bbe088c37c40dd800208240f1842701d606a430f8ff9052d03464a880008163164c110861e811b00041dd8e0d103613fc26282371dd2042203cc00100920eec325851b1aea01345b89001096e4ba431c40498002311c024828c80e70e14000407180a20362032c0010b360eec70684ff103601b426290bf16e2061c06c8559148200ac56090ba80ab00041dd8e0d1a4613fc5b88fcb046e3bfc11186351c8d01463c08000808f00042cd80290776383440d814c805b021c219402980020f443248be68043000432b832a802f000c4c3818f12f50056000864b1aea40041394005800208bc1129085048d000e1b48001800203cc0044001802e00140018001002a04b48a380d6802b00040798017005a0014001914701c604d4134801500e9005e00b806100e200b4002812d01ae0084023807501a2014408c84228043001400b812d01ae0184016800300e200a4010805500e9005e079802d000a000c02581e5002e038c0868403111a04bc44b4017802e03cc0558129005a0014001838f00e202fc0258279008e0edc03a813b124d005e079802d000a000c024806501c5001607980ab009601e40148005024a01d200ac0f30266012a002c079002e01fc00280d7005203bc00a802d01e602ac03880bf0096048c04988d719aa223409780b505224bf4082833911ce01cc09a80af06ae041c225839280e701fc37b8060802f0014014807901de005401680f30096005c0998074802f03cc02586430632005c446821d05ea04bc05a8073071e02c407980ab0096341c97e8697066639ac23e872b04ed01ce18c82f50c86087402580af1aea004c13683ab1386190c7358eff00e60b4495f4005805201e4077874d002a00b407980ab00e2012c7bf80af028601fc2fa86f501ce05140028061029e01d404680dd0d2e08fa0a7c5f506ae21e437a80bf00961a8476b8cf902dd0516079804b10420bec0a481450fb60374151414980fe1bd42fa800500c1039e025812301ce01d46ff8060828703cc016801501de01e4014804b111a04bc05a80f30f2e02ac0258d071fc61a5c03a808d0c860c64735821d05ea09dc03983290f8d))) (q (q (ReplayFast.packedGroup 6 0x854413888d0282108c08f81b50886055444a80d70d2e215493885bd0f720182012c0030096005405787db025e22340a080ef036a035c1268019075a0ecc039806102f606b2011c0bf0bde08040c281c902be0fbc2454019815e108c08f9162802f000c00640118156000e00588bd0096004403a80d300323f8c00180170f22049401281910342223451e40198096004403a80cf000e322200bc00b117a012c00b8019002204f200bc8bd009602fc0178189007e1fdc3fc801100ea006400180d30046024c7b0807f00520fac00b402f8016012c017801100ea3f8c00c402f8022000c0c4810d012600fc03a8019117a058406940198032002a014c04b0bda1aac08f874e803322f4025801101a600fc03a904d02a100460058003002209643c8812501a2048c06181b503fe02bc00c814702b6052200cc0030022048c3c880d104b206d40ff80af024a030c0d680610052000c00881230f22034412c81b503f207fc06180dd024a01bc62181ed020e39bc0f080190ffe021406c4029944a01fa008c00b117a012c00880cb01a50046022805f0022035c06984230052018401f802f015e047c018804b017e0ecc2218391195233940528f05048a03dc4e088df141e28646504031809600a403080d7015e108c08f803f0372033c05a811119ca012c1d984431e0a21e47f68de71952121405b402f809602fc00880d701a6108c0148061007e000c428818b005e01fc1028121037e00e4043809308fe010c02380cf0d3a17d40188e27014a1c7468589c7026203e44918211067d011e025803f031605f2017c0030316066c141808f108613e465b81bf23c6021c01780d9100629042af84b90fb21bec0dd402f83fa056411e8613027d0046014800b0096000c3ce80d302e6058c044804f021e45640088083011500a6005804b117a034c0b480e9005e1a740148898805f012c0dc8063112d00a620181808007000c005402782fe062c0d281370345000e025802f004e2234005804b005e000c013c0071b1205d2001c003005e009c21188bd009602fc3e180750d421d3442880d30dce3624014809f05e6024c2068e79148d00a602580750d421e9c6318286804f002c025802f00060164013802900fe001c6c480d302060aba014c0030ffe3ba40178059004e0abc03f4027884600bc0018065005202bc0138060805f09a4005802f000607cc06b842300b2011c057811f088609341c883ad076603ec030402f819e001c0ba804b191201d2013c00303e6035c1d98059049a40c2001c0030015007e02580bf0d661ad44e34003917a012c001803f01a61a74051888d0006016400f804b00ea17bc21180d30d3a00fc39c889910f20fbc153402382c200fa00fc42300060164428801f01ae008c057811f022e48442fa806100fe06c410981330b1a0302011c04b01ae034c02c802300c2078c2018bc68047012c05f803f08461b9c34e8739004e362444c87f90fee100c20681e911be3fac7288775041a283c2188bc51d0a008a013c0bf0096108c373869d007e20ec41e80270ff2008c0648bc6804f36240254023809602fc01f87f90fee3c1403d8022803f012c05f8423007e000c069869d0146016413c801f015e047c08b84430bfa17ec6c48ce51e0a029401389c1124e27841298e1b0732061c0988080803f108c428801f027615a401740a38096332405a402f809602fc06986e70d3a00fc39c807f0bea3bb443c8da5005e31dc1b284df13c225242e7824e803f04ec400806d02e60d340ab9057026a21042aa87d914620572001c8bd04d2012c05f80d300b200fc39c8423034e02bc08f800300ea0354282801f01ae093450b887919b61de42f880a31076511206ac04b017e01d4355803f0e72024c085901b127a33945c09327024e1fe42f9840d138e237c4eb88f30c1e3fbc06a401f81a601d400f80ff00c1028e025803f19ca028a07fc04b017e1aac01f8739024e0a8443c80a31fde27fc7ac88e68147012c05f803f1dca02944e04003834e047c0578423007e016400180d7049a484403080a300fe045c83086251841000e02580bf034e047c057842301a600fc02c8279000601fc9b081170bf233940528f051382238c4f0892d04a640c483080ff030d000e02580bf04f2180402c803f0e72188c0678007000622520dcc0cf0311069e025803f0316033c0bec1c50169034607580d082e3054c0bf818b089a06940ff81e901ca3074864817921de4afc16c847d080206e40be408582fe1e44092825900de03ac0fc81a502a6041c0f6828f010a05c40d341a383fe06ac154415b8c86075c0ad40e580da05ec0d14023804e275a001c89703261d5c0118579000623542ff81f510f100060728000843342fc000421793be0002109d1450001007600e8000841f1744000420ba176000209bc137000108267538000810b0214000420789fe00020ffcfcf000107e67fc800083ef146c00041f38b3600020f7c351000107ae426800083d34754000414b829600020f3c8f90001078e6d78000832b065400041dfa25e00020edd1c70001021e043800083b3256c00041d79dfa00020ead21b00010746a3b8000803f007c00041a7a1da0002001c003034d073e4cd8000839b428c00041cba2a200020e4c0030825071680980008387468c00041bfa45a00020dec4330001) (ReplayFast.packedGroup 6 0x226c069801b002202fc025807504d60a2200dc015031603340348d4504fe0794035807d02cd006600a80030002062c066874d0a0a1e540ce809d21fa031c07080a7012a15a40cf4017802a062c14181fd09f2050c31c8115035606a40c180f102f601dc11e80bd027e40a40cb819903fd00360058003002a062c0cd820700da08dc262861f01d205940ad800c8027000c00080110096001c17d807f0bda4dca007c00b000e012c0c581c5007d001e00080b4800b001c000c88d0016012c2118013015e047c0028017019e006403a85ef0042024c43c802303ca05a4000807f001e25ec07a82ca8003108c00980af019e005c00c80750042024c2f7811f10f2008c0028dd9003a193c0008e590035008e0258025017e110c35085ef003a1d3400280d70f8601841d9897b0c0e40c4054849d048a097200dc0150026005c06780af0032008401180051bb2007432781e502d2023400081131c6a05b4013801b02f208640398c59249a161c81b87d905a61f1a013c01500da044c71a800503d6520c2ac802a8047005400280d70126376400e81d50ece20cc24d84d10066144c03040218096005403a86a10bde00743ca8ff6803300740a38061144a01fc0ad806d02f60824404814f0379005e025801101a6033c34e86e700a60054025801d0f2a048c01140138006002400a8005002e009c6ec8029003201fc0678013108e003c07a81948027005400c807f019e1bd403a802d002613ec65b4013802a000c0c5801d038600140108ac104fe065410590c90352004c0bd90ef03ba00f4015847d0ab206d2010c01d0122008410381bb036a28c40ff87d90abe076a016c04b0d4217b47fb801c803300540c5801d00920a0c0d58091108e1c1427c8143132e00643b181a8805300540c5801d01ce00bc02b8205038600b40a640278096005400e87950246033c011c23b00e9008600a806d0255007644680110096007403a803f0fda3f8c067401d8016004402580cf000a00846ec8093084600fc3f680d7003a01fc37a85f50522226c01180af19421cf439f80991a15008e008804b017e00fc3f680df00fe108c0c580e700c2003c07e80db13ad0076008804b000600540678005004200d401f87ed021207b401180d30c860c6400e88950d2e186424d81c10eba26cc10685148043002c008804b017e033c211803f0fda001406b87c3004202bc08f84430046226c069802700fe03b47ef88970d4e1a9439e873f081627040af89191ec5009e00a800516de2efc0e58707009a0ac40f3908b039a04b2010c015000a04740c5819b004e034c0148205009a063c0108086805307640f183050231009e008804b007600fa002c015000a054c0054005911a012c06780270546005400180cf007e00a4057800b02e600c401180d3028a00140a44031819e00fc0258173004e008c05d80d28053005405981b7035e09940b781c7036638d40148c2708be041490e80ad20ed00a600a80030166042407940278022012c00a87db0fda074401f40258ee2005600a800a8047004401d804a803303c45208134802b000c025805900ce008c01380af002a04bc05a80250022012c3a08827023e393c44a86770f9500560018011004e02bc0118059002a024c41380670052035c12680191ca601fa00cc00300ce005402c80930046009c014805b0296035c6ec8031003100ce0b4816a8063012c008815b136e034a014c011009602fc0578827031a05cc028842300ea1a8414a86b91132034c03f840b1b0600cc0504027802200540498059104e00a405a8027187601fa013c04b0006019c0c58023005204bc6c480d30062036401380e502b500c6025818d039e0314038897b00e900a60018023002a019c014805b005e000c02580750d4217bc02d8ff6805f062c0cd81de8053012c028821710a601d2011c01100b2209c06780b50e8200a406b802319b602ba011c0cf002a024c02c802f004601fa017c0030096004405f8067002a00a402c80cf016a07c4069812f07161d044138055004e01d421193730be63b945138f7b130621dc4a0811b11bd00a60018011009602fc02c80150126033c05a812f07161d044138067031a108c65d85c7066a1f2c2a68da313060b6a011c0111b9602d200cc075111a000c008804b017e0164057824d002a024c4138067084600641d683b300c205ac09c80d306721aac04d8cd8802b000c02c8067002a00bc0578023016a00a4001804b025e074c15140238006012c008802f015e005400b8059104e019c01880750d4202c406b803900fe1bd47f18cdb11321fd43f98745004500e6001804b00ce005400b803100ea3f8c0258003002e188c02c80670162035c00a803100ea1a842f7802f0a0a2234008804b017e1fcc3fa80af049a209c211811f113221e42068743138e1dec49d84808063130c32b814d0412396484280eb0c4100be0258003002a005c033802f025e0a8c0c5819b040e01b405c402f8006012c0088015002e0164413806701c607dc03a80d70d4200bc03f86f51fc622643fa87f31ca2008a017c00301c6062c02481ab00f100960c68028802b09a4001804b0022019c00b81fb019e02d402c874100ea005403f85ed104e4dcc211401583f6192c00a80af004a02d40148177041e05cc0d48040805334ec06b4025809600440128015015e)) (q (ReplayFast.packedGroup 3 0x1f2c3a488d1020241841408f52802b012c0028007002200040018015001a002c0578423112a368c201800f0026035c03a86ab01a61e5401b807f08de01840b4812900e6067404b876503de352ca14401382a60052007c0030002012c00a8007017e004400282fb1b4610344c18895001a18040918093197a28fc42a400d8406000402580bf000a00440038003022200fc17d9373112a4f54246856f24260294206805d128e15342cb88548017000c004800100060054006800f02e2002a006c2690017000406c800b0006000400a8005000e0044211800f001a01d406680d705f6005c00987470e9200640498c8d0522) (ReplayFast.packedGroup 2 0x2fc003804b0022000c00083eb1b46341c0c986a503920bac6a8400180020364001c003001209a40018001009600440028007017e003400580af05f6108c08f88951306368c206800f00ea007c75a86b3144e237c4a0801301ae00540498855113633ac2e0854d13ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473823 : (runProg 6 (evenMask 217) (s2473823,get4 s2473823 0) p2473823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h63 h122 h125 h128 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2473823 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z2782,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),(R Z3974 u60 60),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1475 u89 89),Z2117⟩,⟨⟨(R u71 Z301 71),Z3098,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z956,Z4043,Z956,Z956⟩,(R u1 Z1644 1),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z486,Z3443,Z486,Z486⟩,⟨(R u70 Z1097 70),Z4113,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1797,Z2410⟩,⟨⟨Z633,Z3907,Z633,Z633⟩,Z1309,(R u70 Z1938 70),Z2627⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2806,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3992,Z870,Z870⟩,Z1516,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 (R u125 Z3187 125) 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z986,(R Z4060 u60 60),Z986,Z986⟩,Z1698,Z2335⟩,⟨⟨Z522,Z3545,Z522,Z522⟩,⟨(R u71 Z1144 71),Z4130,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1830,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z674 70),Z3923,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1365,(R u7 Z1976 7),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z4008,Z898,Z898⟩,Z1546,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u65 Z405 65),(R u128 (R Z3312 u127 127) 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1022,Z4078,Z1022,Z1022⟩,Z1731,Z2359⟩,⟨⟨Z559,Z3661,Z559,Z559⟩,⟨Z1191,Z4149,Z1191,Z1191⟩,Z1851,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z723 71),Z3941,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,Z2017,Z2699⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2888,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z929,Z4026,Z929,Z929⟩,(R Z1585 u127 127),Z2265⟩,⟨⟨Z454,Z3376,Z454,Z454⟩,⟨Z1057,(R Z4095 u32 32),Z1057,Z1057⟩,Z1763,Z2381⟩,⟨⟨Z592,Z3816,Z592,Z592⟩,(R u57 Z1231 57),Z1895,Z2580⟩,⟨⟨Z778,Z3958,Z778,Z778⟩,Z1421,Z2054,Z2756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),(R u125 (R u121 Z3138 121) 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z973 u52 52) u148 148),Z4048,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1655 1),Z2304⟩,⟨⟨Z495,Z3470,Z495,Z495⟩,⟨(R u70 Z1103 70),Z4117,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1803,Z2419⟩,⟨⟨(R u6 Z644 6),Z3911,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1946 70),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2812,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3996,Z876,Z876⟩,Z1520,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),(R u128 Z3200 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z998,Z4065,Z998,Z998⟩,Z1707,Z2340⟩,⟨⟨Z527,Z3583,Z527,Z527⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1835,(R u128 Z2469 128)⟩,⟨⟨Z682,Z3927,Z682,Z682⟩,(R Z1373 u123 123),(R u71 Z1991 71),Z2686⟩⟩,⟨⟨⟨Z164,Z2845,Z164,Z164⟩,⟨Z903,Z4012,Z903,Z903⟩,(R u63 Z1552 63),Z2253⟩,⟨⟨Z425,Z3317,Z425,Z425⟩,⟨Z1032,Z4082,Z1032,Z1032⟩,Z1742,Z2363⟩,⟨⟨Z566,Z3689,Z566,Z566⟩,⟨Z1200,Z4154,Z1200,Z1200⟩,Z1866,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,Z2025,Z2710⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z2896 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z937,Z4030,Z937,Z937⟩,(R u128 Z1620 128),Z2269⟩,⟨⟨Z463,Z3384,Z463,Z463⟩,⟨(R u6 Z1069 6),(R (R Z4099 u32 32) u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1774,Z2386⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1269,Z1905,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z787,Z3962,Z787,Z787⟩,Z1427,Z2062,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2791,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3984,Z849,Z849⟩,Z1500,Z2154⟩,⟨⟨(R u71 Z313 71),(R (R u125 Z3155 125) u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z4052,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R Z1661 u161 161),(R u125 Z2316 125)⟩,⟨⟨Z506,Z3495,Z506,Z506⟩,⟨(R u7 Z1116 7),Z4121,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1822 u52 52) u164 164),(R Z2432 u127 127)⟩,⟨⟨(R u6 Z651 6),Z3915,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1951 70),Z2674⟩⟩,⟨⟨⟨Z88,(R u63 Z2817 63),Z88,Z88⟩,⟨Z884,Z4000,Z884,Z884⟩,Z1526,Z2201⟩,⟨⟨(R u1 Z379 1),(R u128 Z3303 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1002,Z4069,Z1002,Z1002⟩,Z1718,Z2345⟩,⟨⟨Z533,Z3613,Z533,Z533⟩,⟨Z1158,Z4140,Z1158,Z1158⟩,Z1840,(R u128 Z2475 128)⟩,⟨⟨(R u7 Z697 7),Z3931,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1378,(R u71 Z1999 71),Z2690⟩⟩,⟨⟨⟨Z190,Z2859,Z190,Z190⟩,⟨Z911,Z4018,Z911,Z911⟩,Z1563,Z2257⟩,⟨⟨Z437,Z3321,Z437,Z437⟩,⟨Z1041,Z4086,Z1041,Z1041⟩,Z1746,Z2371⟩,⟨⟨Z574,Z3703,Z574,Z574⟩,⟨Z1212,(R Z4159 u60 60),Z1212,Z1212⟩,Z1879,Z2548⟩,⟨⟨Z746,Z3950,Z746,Z746⟩,Z1413,Z2038,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2908,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z947,(R Z4035 u32 32),Z947,Z947⟩,(R u128 Z1626 128),Z2275⟩,⟨⟨Z472,Z3413,Z472,Z472⟩,⟨(R u6 Z1076 6),Z4104,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1780,(R u63 Z2390 63)⟩,⟨⟨Z612,Z3897,Z612,Z612⟩,Z1280,(R u6 Z1915 6),Z2594⟩,⟨⟨(R u1 Z795 1),Z3966,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1445,(R u57 Z2072 57),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3988,Z860,Z860⟩,Z1510,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z981,Z4056,Z981,Z981⟩,(R (R Z1687 u105 105) u113 113),Z2330⟩,⟨⟨Z513,Z3517,Z513,Z513⟩,⟨(R u7 Z1127 7),Z4126,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1826,Z2439⟩,⟨⟨(R u70 Z667 70),Z3919,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1965 7),Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z2821 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z4004,Z894,Z894⟩,Z1532,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u1 Z386 1),(R u128 Z3308 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1013,Z4073,Z1013,Z1013⟩,Z1724,Z2354⟩,⟨⟨Z554,Z3642,Z554,Z554⟩,⟨Z1170,(R Z4144 u60 60),Z1170,Z1170⟩,Z1847,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z714 71),Z3935,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1401 u32 32) u60 60),(R u71 Z2004 71),Z2694⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2883 u64 64) u184 184),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z924,Z4022,Z924,Z924⟩,Z1572,Z2261⟩,⟨⟨Z448,Z3353,Z448,Z448⟩,⟨(R Z1053 u69 69),(R Z4091 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,Z2377⟩,⟨⟨Z578,Z3756,Z578,Z578⟩,⟨(R u57 Z1223 57),(R Z4165 u60 60),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1884,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z766,(R Z3954 u32 32),Z766,Z766⟩,Z1417,Z2043,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z951,Z4039,Z951,Z951⟩,(R u128 Z1632 128),Z2283⟩,⟨⟨Z478,Z3424,Z478,Z478⟩,⟨(R u70 Z1089 70),Z4108,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,(R u63 Z2396 63)⟩,⟨⟨Z619,Z3903,Z619,Z619⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1923 6),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z804 1),Z3970,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2080 57),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z814 u145 145),Z3975,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1481,Z2124⟩,⟨⟨(R u71 Z302 71),(R (R Z3102 u122 122) u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z957,Z4044,Z957,Z957⟩,(R u1 Z1647 1),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z487,Z3445,Z487,Z487⟩,⟨(R u70 Z1099 70),Z4114,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1798,Z2412⟩,⟨⟨(R u6 Z638 6),Z3908,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1312,(R u70 Z1940 70),Z2630⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2807,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3993,Z872,Z872⟩,Z1517,Z2170⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 (R u125 Z3188 125) 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z987,Z4061,Z987,Z987⟩,Z1701,Z2336⟩,⟨⟨Z524,Z3546,Z524,Z524⟩,⟨(R u71 Z1146 71),Z4132,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1831,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3924,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1978 7),Z2683⟩⟩,⟨⟨⟨Z161,Z2838,Z161,Z161⟩,⟨Z899,(R Z4009 u60 60),Z899,Z899⟩,(R u63 Z1547 63),Z2250⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u128 (R Z3313 u127 127) 128),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1025 u5 5),Z4079,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1733,Z2360⟩,⟨⟨Z560,Z3665,Z560,Z560⟩,⟨Z1194,(R Z4150 u60 60),Z1194,Z1194⟩,Z1852,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,Z2019,Z2700⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z2890 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z931,Z4027,Z931,Z931⟩,(R Z1586 u127 127),Z2266⟩,⟨⟨Z457,Z3378,Z457,Z457⟩,⟨(R u6 Z1060 6),(R Z4096 u32 32),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1768,Z2382⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,(R u57 Z1232 57),(R Z1900 u69 69),Z2583⟩,⟨⟨Z781,Z3959,Z781,Z781⟩,Z1422,Z2059,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3981,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),(R u125 (R u121 Z3148 121) 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z974 u52 52) u148 148),Z4049,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R u1 Z1656 1),(R u125 Z2305 125)⟩,⟨⟨Z501,Z3472,Z501,Z501⟩,⟨Z1105,Z4118,Z1105,Z1105⟩,Z1812,Z2421⟩,⟨⟨(R u6 Z647 6),Z3912,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1947 70),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2813,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3997,Z878,Z878⟩,Z1522,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),(R u63 Z3231 63),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z999,Z4066,Z999,Z999⟩,Z1710,Z2341⟩,⟨⟨Z528,Z3585,Z528,Z528⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1836,(R u128 Z2471 128)⟩,⟨⟨(R u7 Z688 7),Z3928,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1993 71),Z2687⟩⟩,⟨⟨⟨Z187,(R Z2853 u127 127),Z187,Z187⟩,⟨Z905,Z4015,Z905,Z905⟩,(R u63 Z1553 63),Z2254⟩,⟨⟨Z431,Z3318,Z431,Z431⟩,⟨Z1034,Z4083,Z1034,Z1034⟩,Z1743,Z2366⟩,⟨⟨Z567,Z3690,Z567,Z567⟩,⟨Z1202,(R Z4155 u60 60),Z1202,Z1202⟩,Z1869,Z2511⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,Z2028,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z2899 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z939,Z4032,Z939,Z939⟩,(R u128 Z1622 128),Z2271⟩,⟨⟨Z466,Z3385,Z466,Z466⟩,⟨(R u6 Z1071 6),(R Z4100 u32 32),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1775,Z2387⟩,⟨⟨Z607,Z3868,Z607,Z607⟩,Z1274,(R u6 Z1909 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z789,Z3963,Z789,Z789⟩,Z1428,Z2063,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2792,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3985,Z854,Z854⟩,(R Z1502 u32 32),Z2156⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3158,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z978,Z4053,Z978,Z978⟩,(R u65 Z1670 65),(R u125 Z2318 125)⟩,⟨⟨Z507,Z3498,Z507,Z507⟩,⟨(R u7 Z1118 7),Z4123,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2433 u127 127)⟩,⟨⟨(R u6 Z653 6),Z3916,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1345 u59 59) u155 155),Z1952,Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z4001,Z886,Z886⟩,Z1529,Z2203⟩,⟨⟨(R u1 Z382 1),(R u128 Z3305 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1003,Z4070,Z1003,Z1003⟩,Z1720,Z2346⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3632,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1163,Z4141,Z1163,Z1163⟩,Z1841,(R u128 Z2477 128)⟩,⟨⟨(R u7 Z700 7),Z3932,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1383,(R u71 Z2000 71),Z2691⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2875,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z913,(R Z4019 u32 32),Z913,Z913⟩,Z1565,Z2258⟩,⟨⟨Z440,Z3325,Z440,Z440⟩,⟨Z1043,(R Z4087 u60 60),Z1043,Z1043⟩,Z1747,Z2372⟩,⟨⟨Z575,Z3743,Z575,Z575⟩,⟨Z1213,Z4160,Z1213,Z1213⟩,Z1880,Z2560⟩,⟨⟨Z752,Z3951,Z752,Z752⟩,Z1414,Z2039,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2926 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z948,Z4036,Z948,Z948⟩,(R u128 Z1628 128),Z2276⟩,⟨⟨Z473,Z3415,Z473,Z473⟩,⟨(R u6 Z1077 6),Z4105,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,(R u63 Z2392 63)⟩,⟨⟨Z613,Z3900,Z613,Z613⟩,Z1281,(R u6 Z1918 6),Z2610⟩,⟨⟨(R u1 Z798 1),Z3967,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2074 57),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,(R Z3989 u32 32),Z863,Z863⟩,Z1512,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z982,Z4057,Z982,Z982⟩,Z1693,Z2331⟩,⟨⟨Z516,Z3519,Z516,Z516⟩,⟨(R Z1132 u151 151),Z4127,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1827,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z668 70),Z3920,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1353,(R u7 Z1967 7),Z2679⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z2823 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z4005,Z895,Z895⟩,Z1533,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R Z391 u137 137),(R u128 Z3309 128),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1015,(R Z4074 u60 60),Z1015,Z1015⟩,Z1725,Z2356⟩,⟨⟨Z555,Z3644,Z555,Z555⟩,⟨Z1176,Z4145,Z1176,Z1176⟩,Z1848,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z717 71),Z3936,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1402,Z2005,Z2695⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z925,Z4023,Z925,Z925⟩,(R Z1582 u127 127),Z2262⟩,⟨⟨Z450,Z3372,Z450,Z450⟩,⟨(R Z1054 u69 69),(R Z4092 u32 32),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1752,Z2378⟩,⟨⟨Z579,Z3765,Z579,Z579⟩,(R u57 Z1225 57),Z1886,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z771,Z3955,Z771,Z771⟩,Z1418,Z2048,Z2753⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z3095 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z952,Z4040,Z952,Z952⟩,(R u128 Z1633 128),Z2285⟩,⟨⟨Z480,Z3425,Z480,Z480⟩,⟨(R u70 Z1091 70),Z4109,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1794,(R u63 Z2399 63)⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1924 6),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z806 1),Z3971,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u125 Z1458 125),(R u57 Z2081 57),Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2126⟩,⟨⟨(R u71 Z303 71),(R u125 (R u121 Z3136 121) 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z962,(R Z4045 u60 60),Z962,Z962⟩,(R u1 Z1649 1),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z490,Z3446,Z490,Z490⟩,⟨(R u70 Z1100 70),Z4115,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1799,Z2413⟩,⟨⟨(R u6 Z641 6),Z3909,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1941 70),Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z2808 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3994,Z873,Z873⟩,Z1518,Z2185⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z3198 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z990,Z4063,Z990,Z990⟩,Z1704,Z2337⟩,⟨⟨Z525,Z3547,Z525,Z525⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,(R u128 Z2464 128)⟩,⟨⟨(R u70 Z677 70),Z3925,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1371 u89 89) u123 123),(R Z1979 u167 167),Z2684⟩⟩,⟨⟨⟨Z162,Z2839,Z162,Z162⟩,⟨Z900,(R Z4010 u60 60),Z900,Z900⟩,(R u63 Z1549 63),Z2251⟩,⟨⟨Z421,(R u128 (R Z3314 u127 127) 128),Z421,Z421⟩,⟨(R Z1027 u5 5),Z4080,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1736,Z2361⟩,⟨⟨Z562,Z3666,Z562,Z562⟩,⟨Z1196,Z4151,Z1196,Z1196⟩,Z1860,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z727 71),Z3943,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,Z2022,Z2706⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z2893 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z933,Z4028,Z933,Z933⟩,Z1614,Z2267⟩,⟨⟨Z459,Z3380,Z459,Z459⟩,⟨(R u6 Z1063 6),(R Z4097 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1769,Z2383⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R u57 Z1234 57),(R Z1901 u69 69),Z2586⟩,⟨⟨Z784,Z3960,Z784,Z784⟩,Z1425,Z2060,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2788,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3982,Z845,Z845⟩,Z1491,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),(R u125 (R u121 Z3149 121) 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z4050 u32 32),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1658 1),(R u125 Z2310 125)⟩,⟨⟨Z503,Z3489,Z503,Z503⟩,⟨Z1110,Z4119,Z1110,Z1110⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2429 u127 127)⟩,⟨⟨(R u6 Z648 6),(R Z3913 u32 32),(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1321 u122 122),(R u70 Z1949 70),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z2814 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3998,Z880,Z880⟩,Z1523,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),(R u128 Z3301 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1000,Z4067,Z1000,Z1000⟩,Z1715,Z2342⟩,⟨⟨Z529,Z3586,Z529,Z529⟩,⟨(R u71 Z1155 71),(R Z4137 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1837,Z2472⟩,⟨⟨(R u7 Z691 7),Z3929,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1375,(R u71 Z1994 71),Z2688⟩⟩,⟨⟨⟨Z188,(R Z2854 u127 127),Z188,Z188⟩,⟨Z907,Z4016,Z907,Z907⟩,Z1561,Z2255⟩,⟨⟨Z433,Z3319,Z433,Z433⟩,⟨Z1035,Z4084,Z1035,Z1035⟩,Z1744,Z2368⟩,⟨⟨Z568,Z3696,Z568,Z568⟩,⟨Z1207,Z4156,Z1207,Z1207⟩,(R Z1874 u5 5),Z2541⟩,⟨⟨Z735,Z3948,Z735,Z735⟩,Z1411,Z2033,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z2902 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z942,Z4033,Z942,Z942⟩,(R u128 Z1623 128),Z2273⟩,⟨⟨Z468,Z3386,Z468,Z468⟩,⟨(R u6 Z1073 6),Z4102,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1777,(R u63 Z2388 63)⟩,⟨⟨Z609,Z3895,Z609,Z609⟩,Z1275,(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z791,Z3964,Z791,Z791⟩,Z1433,(R u57 Z2067 57),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2796,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3986,Z856,Z856⟩,Z1508,Z2158⟩,⟨⟨Z315,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z315,Z315⟩,⟨Z979,Z4054,Z979,Z979⟩,(R u65 Z1673 65),(R Z2324 u105 105)⟩,⟨⟨Z510,Z3500,Z510,Z510⟩,⟨(R u7 Z1122 7),Z4124,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2435⟩,⟨⟨(R u70 Z661 70),Z3917,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1346 u59 59) u155 155),Z1958,Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2819,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z4002,Z889,Z889⟩,Z1530,Z2205⟩,⟨⟨(R u1 Z383 1),(R u128 Z3306 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1004,Z4071,Z1004,Z1004⟩,Z1721,Z2348⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3635,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1164,Z4142,Z1164,Z1164⟩,Z1843,(R u128 Z2478 128)⟩,⟨⟨(R u7 Z701 7),(R Z3933 u60 60),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R u71 Z2002 71),Z2692⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z916,Z4020,Z916,Z916⟩,Z1566,Z2259⟩,⟨⟨Z442,Z3327,Z442,Z442⟩,⟨Z1048,Z4088,Z1048,Z1048⟩,Z1748,Z2374⟩,⟨⟨Z576,Z3746,Z576,Z576⟩,⟨Z1215,(R Z4162 u60 60),Z1215,Z1215⟩,Z1881,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z760 u32 32),Z3952,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1415,Z2040,(R u125 Z2734 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2927 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z949,Z4037,Z949,Z949⟩,(R u128 Z1629 128),Z2280⟩,⟨⟨Z474,Z3417,Z474,Z474⟩,⟨(R Z1079 u150 150),Z4106,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1784,(R u63 Z2394 63)⟩,⟨⟨Z616,Z3901,Z616,Z616⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1920 6),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z800 1),Z3968,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2076 57),Z2768⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2803,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,(R Z3990 u32 32),Z866,Z866⟩,Z1513,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z984,Z4058,Z984,Z984⟩,Z1695,Z2332⟩,⟨⟨Z519,Z3521,Z519,Z519⟩,⟨(R u71 Z1139 71),Z4128,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1828,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1354,(R u7 Z1971 7),Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 Z2824 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z4006,Z896,Z896⟩,Z1534,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u65 Z396 65),(R u128 Z3310 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1017,Z4075,Z1017,Z1017⟩,Z1727,Z2357⟩,⟨⟨Z556,Z3645,Z556,Z556⟩,⟨(R Z1184 u32 32),Z4147,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1849,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z720 71),Z3939,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,Z2011,Z2696⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z926,Z4024,Z926,Z926⟩,(R Z1583 u127 127),Z2263⟩,⟨⟨Z451,Z3373,Z451,Z451⟩,⟨(R Z1055 u69 69),(R Z4093 u32 32),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1754,Z2379⟩,⟨⟨Z580,Z3769,Z580,Z580⟩,(R u57 Z1226 57),Z1889,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z775,Z3956,Z775,Z775⟩,Z1419,Z2049,Z2754⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 Z3096 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z953,Z4041,Z953,Z953⟩,Z1634,Z2294⟩,⟨⟨Z481,Z3427,Z481,Z481⟩,⟨(R u70 Z1093 70),(R Z4110 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1795,(R u63 Z2401 63)⟩,⟨⟨(R Z628 u69 69),Z3905,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1925 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z808 1),Z3972,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u125 Z1469 125),(R u57 Z2083 57),Z2779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2785,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),(R u125 (R u121 Z3137 121) 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z965,Z4046,Z965,Z965⟩,(R u1 Z1653 1),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z493,Z3469,Z493,Z493⟩,⟨(R u70 Z1102 70),Z4116,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1800,Z2415⟩,⟨⟨(R u6 Z642 6),Z3910,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1944 70),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2811 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3995,Z875,Z875⟩,Z1519,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z368,(R u128 Z3199 128),Z368,Z368⟩,⟨Z993,(R Z4064 u32 32),Z993,Z993⟩,Z1705,Z2339⟩,⟨⟨Z526,Z3582,Z526,Z526⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1834,(R u128 Z2467 128)⟩,⟨⟨(R u70 Z679 70),Z3926,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1988 71),Z2685⟩⟩,⟨⟨⟨Z163,Z2844,Z163,Z163⟩,⟨Z902,Z4011,Z902,Z902⟩,(R u63 Z1550 63),Z2252⟩,⟨⟨Z424,(R u128 (R Z3315 u127 127) 128),Z424,Z424⟩,⟨Z1031,Z4081,Z1031,Z1031⟩,Z1741,Z2362⟩,⟨⟨Z563,Z3670,Z563,Z563⟩,⟨Z1198,Z4153,Z1198,Z1198⟩,Z1863,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,Z2023,Z2707⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 Z2894 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z935,(R Z4029 u60 60),Z935,Z935⟩,(R u128 Z1617 128),Z2268⟩,⟨⟨Z460,Z3382,Z460,Z460⟩,⟨(R u6 Z1067 6),(R Z4098 u32 32),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1773,(R u63 Z2385 63)⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1235 57),(R Z1902 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z786,Z3961,Z786,Z786⟩,Z1426,Z2061,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2790,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3983,Z847,Z847⟩,Z1499,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),(R u125 (R u121 Z3150 121) 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z976 u52 52) u148 148),Z4051,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1659 1),(R u125 Z2312 125)⟩,⟨⟨Z504,Z3491,Z504,Z504⟩,⟨(R u7 Z1113 7),(R Z4120 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1821 u44 44) u164 164),(R Z2431 u127 127)⟩,⟨⟨(R u6 Z650 6),(R Z3914 u32 32),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1322,(R u70 Z1950 70),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u63 Z2815 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3999,Z882,Z882⟩,Z1525,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R u128 Z3302 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1001,Z4068,Z1001,Z1001⟩,Z1716,Z2343⟩,⟨⟨Z530,Z3602,Z530,Z530⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1839,(R u128 Z2473 128)⟩,⟨⟨(R u7 Z694 7),Z3930,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1377,(R u71 Z1997 71),Z2689⟩⟩,⟨⟨⟨Z189,(R Z2856 u127 127),Z189,Z189⟩,⟨Z909,Z4017,Z909,Z909⟩,Z1562,Z2256⟩,⟨⟨Z434,Z3320,Z434,Z434⟩,⟨Z1037,Z4085,Z1037,Z1037⟩,Z1745,Z2369⟩,⟨⟨Z569,Z3697,Z569,Z569⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,(R Z1875 u5 5),Z2547⟩,⟨⟨Z739,Z3949,Z739,Z739⟩,Z1412,Z2034,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z2903 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z945,Z4034,Z945,Z945⟩,Z1624,Z2274⟩,⟨⟨Z469,Z3412,Z469,Z469⟩,⟨(R u6 Z1074 6),Z4103,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,Z2389⟩,⟨⟨Z610,Z3896,Z610,Z610⟩,Z1277,(R u6 Z1914 6),(R Z2593 u122 122)⟩,⟨⟨Z792,Z3965,Z792,Z792⟩,Z1434,(R u57 Z2070 57),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3987,Z858,Z858⟩,Z1509,Z2161⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z980,Z4055,Z980,Z980⟩,(R u65 Z1679 65),Z2329⟩,⟨⟨Z512,Z3501,Z512,Z512⟩,⟨(R u7 Z1124 7),Z4125,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2437⟩,⟨⟨(R u70 Z664 70),Z3918,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1962 7),Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z2820 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z4003,Z892,Z892⟩,Z1531,Z2214⟩,⟨⟨(R u1 Z385 1),(R u128 Z3307 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1006,Z4072,Z1006,Z1006⟩,Z1722,Z2351⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3641,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1167,Z4143,Z1167,Z1167⟩,Z1846,Z2483⟩,⟨⟨(R u7 Z704 7),(R Z3934 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1400 u32 32) u60 60),(R u71 Z2003 71),Z2693⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z4021,Z921,Z921⟩,Z1571,Z2260⟩,⟨⟨Z443,Z3352,Z443,Z443⟩,⟨(R Z1051 u69 69),(R Z4090 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,Z2376⟩,⟨⟨Z577,Z3749,Z577,Z577⟩,⟨(R u57 Z1220 57),Z4163,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1883,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z763 u32 32),(R Z3953 u32 32),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1416,Z2042,(R u125 Z2735 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u57 Z2928 57),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z950,Z4038,Z950,Z950⟩,(R u128 Z1631 128),Z2281⟩,⟨⟨Z477,Z3422,Z477,Z477⟩,⟨(R u70 Z1086 70),Z4107,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,Z2395⟩,⟨⟨Z618,Z3902,Z618,Z618⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1921 6),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z802 1),Z3969,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2078 57),Z2770⟩⟩⟩,⟨⟨⟨⟨Z35,Z2805,Z35,Z35⟩,⟨Z868,Z3991,Z868,Z868⟩,Z1514,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 (R u125 Z3186 125) 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z985,Z4059,Z985,Z985⟩,Z1696,Z2333⟩,⟨⟨Z521,Z3524,Z521,Z521⟩,⟨(R u71 Z1142 71),(R Z4129 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1829,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3922,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1356,(R u7 Z1973 7),Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z4007,Z897,Z897⟩,Z1545,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z399 65),(R u128 (R Z3311 u127 127) 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,(R Z4077 u32 32),Z1019,Z1019⟩,Z1730,Z2358⟩,⟨⟨Z557,Z3651,Z557,Z557⟩,⟨(R Z1187 u32 32),Z4148,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1850,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z721 71),Z3940,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1404,Z2016,Z2698⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z2887 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z4025,Z928,Z928⟩,(R Z1584 u127 127),Z2264⟩,⟨⟨Z453,Z3375,Z453,Z453⟩,⟨(R Z1056 u69 69),(R Z4094 u32 32),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2380⟩,⟨⟨Z590,Z3773,Z590,Z590⟩,(R u57 Z1229 57),Z1890,Z2579⟩,⟨⟨Z777,Z3957,Z777,Z777⟩,Z1420,Z2051,Z2755⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z3097 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z954,Z4042,Z954,Z954⟩,Z1640,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z484,Z3441,Z484,Z484⟩,⟨(R u70 Z1095 70),Z4111,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1796,Z2409⟩,⟨⟨(R Z630 u69 69),Z3906,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1306,(R u70 Z1935 70),Z2626⟩,⟨⟨(R u1 Z809 1),(R Z3973 u60 60),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u125 Z1470 125),Z2086,Z2780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473823 ok2473823)
