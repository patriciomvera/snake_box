import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2469306 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 62129722712165) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 3522875) (lf 1335331) (lf 1335331)) (node (lf 106115288703129) (lf 102266661453876) (lf 106115288703129) (lf 106115288703129)) (lf 14027448519)) (node (node (lf 647199) (lf 140203773485231) (lf 647199) (lf 647199)) (node (lf 6715398561535624495238) (lf 3375461) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564735) (lf 131955623329876) (lf 1564735) (lf 1564735)) (lf 14564384919)) (node (node (lf 47830433718291) (lf 210015244501054) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703013) (lf 12214255621) (lf 3288703013) (lf 3288703013)) (lf 55530505150531) (lf 1135028616763637916)) (node (node (lf 120407060603027) (lf 3211543) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959873587) (lf 17046757502) (lf 3959873587) (lf 3959873587)) (lf 128107132035269) (lf 61029808365607))) (node (node (node (lf 873787397950718084) (lf 110016824868412175078228012) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 3342661) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638710399019) (lf 116560447045686) (lf 34638710399019) (lf 34638710399019)) (lf 7583965261)) (node (node (lf 401425) (lf 16175194345) (lf 401425) (lf 401425)) (node (lf 10920724719606218145800) (lf 3309933) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 140200686117047) (lf 16644784218) (lf 140200686117047) (lf 140200686117047)) (lf 1117012018962432152)) (node (node (lf 118208171532435) (lf 17114800369) (lf 118208171532435) (lf 118208171532435)) (node (lf 15906349229) (lf 15435874309) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 69825364418591)) (node (node (lf 4093878293) (lf 3277089) (lf 4093878293) (lf 4093878293)) (node (lf 11363464594523139899412) (lf 14362001425) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175256455500821782594) (lf 132506789404901))) (node (node (node (lf 1368199) (lf 9298240007368016167116) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 3178833) (lf 99517413531813) (lf 99517413531813)) (node (lf 103366643761306) (lf 126456320278586) (lf 103366643761306) (lf 103366643761306)) (lf 5839151123)) (node (node (lf 82814444134824463330082835) (lf 2040023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118005452542083208) (lf 3506547) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691421881) (lf 138554169589866) (lf 106115691421881) (lf 106115691421881)) (lf 122060556427466)) (node (node (lf 10330428900450345582600) (lf 3219847) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819243183) (lf 10201653272) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 193520355377184)) (node (node (lf 2214846491) (lf 3457321) (lf 2214846491) (lf 2214846491)) (node (lf 34638307581975) (lf 17046839422) (lf 34638307581975) (lf 34638307581975)) (lf 1679437) (lf 136905372803273))) (node (node (node (lf 630813) (lf 69826438324303) (lf 630813) (lf 630813)) (node (lf 30239724199971) (lf 3424599) (lf 30239724199971) (lf 30239724199971)) (node (lf 103916399665325) (lf 17047224446) (lf 103916399665325) (lf 103916399665325)) (lf 121510330671253)) (node (node (lf 83418980732527781374738436) (lf 16712016057) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129204227498147) (lf 3441023) (lf 129204227498147) (lf 129204227498147)) (lf 5570601027) (lf 6241820701)) (node (node (lf 1269787) (lf 3244301) (lf 1269787) (lf 1269787)) (node (lf 106114751783085) (lf 14362402902) (lf 106114751783085) (lf 106114751783085)) (lf 8486466157489704943750) (lf 1603340847750594596)) (node (node (lf 14966579355) (lf 3473717) (lf 14966579355) (lf 14966579355)) (node (lf 31339772813337) (lf 98967321215016) (lf 31339772813337) (lf 31339772813337)) (lf 14832738501) (lf 61030076801099)))) (node (node (node (node (lf 548883) (lf 68726792478821) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 3162431) (lf 6644080675) (lf 6644080675)) (node (lf 136901614280857) (lf 117659824472116) (lf 136901614280857) (lf 136901614280857)) (lf 14966972619)) (node (node (lf 1433745) (lf 9372026984762365821102) (lf 1433745) (lf 1433745)) (node (lf 8486322024707295297670) (lf 3506533) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705583) (lf 119861129461846) (lf 69823216705583) (lf 69823216705583)) (lf 119311441764553)) (node (node (lf 47830836371475) (lf 2089183) (lf 47830836371475) (lf 47830836371475)) (node (lf 7315234853) (lf 1572869) (lf 7315234853) (lf 7315234853)) (lf 55531042054213) (lf 6376087631)) (node (node (lf 120409073901723) (lf 3408153) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959840787) (lf 11275477032) (lf 3959840787) (lf 3959840787)) (lf 128107668906121) (lf 1612345298024710182))) (node (node (node (lf 303109) (lf 139104127639781) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 3342663) (lf 55528357437477) (lf 55528357437477)) (node (lf 11584834534455804051482) (lf 126456051843126) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132505178595529)) (node (node (lf 1450129) (lf 16175177937) (lf 1450129) (lf 1450129)) (node (lf 92919941079177) (lf 3309935) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911309471) (lf 128658162139236) (lf 105015911309471) (lf 105015911309471)) (lf 51133398278219)) (node (node (lf 7896026205551489900678) (lf 16980582593) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3288719399) (lf 16107217008) (lf 3288719399) (lf 3288719399)) (lf 8412634141899923931268) (lf 140202699612367)) (node (node (lf 10805813403) (lf 3424547) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 15301640209) (lf 103915996881045) (lf 103915996881045)) (lf 120410416455883) (lf 136905372803303))) (node (node (node (lf 79790579942186610048679940) (lf 9298240007367613317292) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 3195219) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064504349) (lf 138550948364346) (lf 33539064504349) (lf 33539064504349)) (lf 1744981)) (node (node (lf 84672462880915) (lf 2089143) (lf 84672462880915) (lf 84672462880915)) (node (lf 32438747504683) (lf 3187075) (lf 32438747504683) (lf 32438747504683)) (node (lf 12953575601) (lf 139654083887216) (lf 12953575601) (lf 12953575601)) (lf 122060489179290)) (node (node (lf 101715094462601) (lf 3350935) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819226791) (lf 12080701492) (lf 12819226791) (lf 12819226791)) (lf 113812943986883) (lf 6778806339)) (node (node (lf 2080595991) (lf 3244331) (lf 2080595991) (lf 2080595991)) (node (lf 11437260579666835849238) (lf 12886147096) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448837) (lf 9150666052579048063176))) (node (node (node (lf 1417361) (lf 110620845065368920025317422) (lf 1417361) (lf 1417361)) (node (lf 88858040197222780681601030) (lf 3359067) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100906021021) (lf 125357748158536) (lf 139100906021021) (lf 139100906021021)) (lf 120960574849172)) (node (node (lf 99516339626131) (lf 208915598770268) (lf 99516339626131) (lf 99516339626131)) (node (lf 129205167055019) (lf 57349) (lf 129205167055019) (lf 129205167055019)) (lf 6644359235) (lf 68725718556701)) (node (node (lf 32437539397651) (lf 3162383) (lf 32437539397651) (lf 32437539397651)) (node (lf 106114751766697) (lf 15301927012) (lf 106114751766697) (lf 106114751766697)) (lf 12101424440460528091144) (lf 130307766132933)) (node (node (lf 8191210140627843104918) (lf 3408183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1405154423310975000) (lf 109962437656616) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1695823) (lf 13355929156955920744490)))) (node (node (node (node (lf 1335429) (lf 68727060930661) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 3547567) (lf 3422904355) (lf 3422904355)) (node (lf 136901614182553) (lf 128654940913716) (lf 136901614182553) (lf 136901614182553)) (lf 16040845519)) (node (node (lf 1695879) (lf 62129856946257) (lf 1695879) (lf 1695879)) (node (lf 31339370061863) (lf 3424615) (lf 31339370061863) (lf 31339370061863)) (node (lf 11732412989545260630046) (lf 131955757547606) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 119311441666201)) (node (node (lf 84023517438318590189256710) (lf 17114587327) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11611234469) (lf 14227767301) (lf 11611234469) (lf 11611234469)) (lf 97926681115943859833552900) (lf 8523604055)) (node (node (lf 981886983952629915) (lf 3162395) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538661834773) (lf 12215001142) (lf 33538661834773) (lf 33538661834773)) (lf 8560262138234951729288) (lf 131407277777063))) (node (node (node (lf 1351813) (lf 139104127639725) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 3457353) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105016045559979) (lf 138550679928886) (lf 105016045559979) (lf 105016045559979)) (lf 1080978823360086160)) (node (node (lf 1812111379) (lf 16174948529) (lf 1812111379) (lf 1812111379)) (node (lf 97318121808009) (lf 3441009) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551833775) (lf 139653278580836) (lf 140200551833775) (lf 140200551833775)) (lf 12765570287955625000986)) (node (node (lf 13745439023113) (lf 1144052860462170304) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243499) (lf 16912523388) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 1144036915530088606)) (node (node (lf 10805813397) (lf 3309861) (lf 10805813397) (lf 10805813397)) (node (lf 103366241058964) (lf 15704662122) (lf 103366241058964) (lf 103366241058964)) (lf 129207314784459) (lf 136904835915945))) (node (node (node (lf 6198790635083801870468) (lf 69826572574823) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113757855876) (lf 3375445) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723570810925) (lf 14362869846) (lf 68723570810925) (lf 68723570810925)) (lf 1531274456545771588)) (node (node (lf 29139004465171) (lf 1144050660230742198) (lf 29139004465171) (lf 29139004465171)) (node (lf 58827831894059) (lf 3416479) (lf 58827831894059) (lf 58827831894059)) (lf 12953559217) (lf 8389369947)) (node (node (lf 101715094446217) (lf 3514795) (lf 101715094446217) (lf 101715094446217)) (node (lf 1450033) (lf 12483354682) (lf 1450033) (lf 1450033)) (lf 127007486189767) (lf 6913024035)) (node (node (lf 6375596055) (lf 3522863) (lf 6375596055) (lf 6375596055)) (node (lf 12416639127) (lf 119856968712216) (lf 12416639127) (lf 12416639127)) (lf 7315628109) (lf 9150666052578913616040))) (node (node (node (lf 1679517) (lf 132507192090799) (lf 1679517) (lf 1679517)) (node (lf 100616656707747) (lf 3342685) (lf 100616656707747) (lf 100616656707747)) (node (lf 139101174472877) (lf 16644636744) (lf 139101174472877) (lf 139101174472877)) (lf 47834326425623)) (node (node (lf 117108525703317) (lf 1711436585126035516) (lf 117108525703317) (lf 117108525703317)) (node (lf 1053944579064430763) (lf 1089553) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 50031738707987) (lf 3293455) (lf 50031738707987) (lf 50031738707987)) (node (lf 7084346957107568115856) (lf 15704580202) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1477224663142137864) (lf 129757943210180)) (node (node (lf 2214830105) (lf 3522871) (lf 2214830105) (lf 2214830105)) (node (lf 136901614297269) (lf 125355600674856) (lf 136901614297269) (lf 136901614297269)) (lf 7449747535) (lf 130307900137643)))) (node (node (node (node (lf 1597575) (lf 68727060930605) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 3178821) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405433495704) (lf 139650057355316) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 62127843434569)) (node (node (lf 927837191354318982) (lf 1657386792661942320) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 31338833158153) (lf 3359083) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691405471) (lf 125358956118106) (lf 106115691405471) (lf 106115691405471)) (lf 136903762026649)) (node (node (lf 100615985504407) (lf 140203773386943) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685025453) (lf 14630469637) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 69825364451415)) (node (node (lf 4093878299) (lf 3490077) (lf 4093878299) (lf 4093878299)) (node (lf 31339638464533) (lf 13422362641) (lf 31339638464533) (lf 31339638464533)) (lf 58829040083011) (lf 16040911015))) (node (node (node (lf 319495) (lf 139104396091597) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 3244363) (lf 125905424130211) (lf 125905424130211)) (node (lf 855787295844155546) (lf 116560715481146) (lf 855787295844155546) (lf 855787295844155546)) (lf 5704933443)) (node (node (lf 3422740499) (lf 679987) (lf 3422740499) (lf 3422740499)) (node (lf 128104984289417) (lf 3359091) (lf 128104984289417) (lf 128104984289417)) (node (lf 9371810785588751548574) (lf 138553901154406) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 122610379350219)) (node (node (lf 31337759285257) (lf 138555110064320) (lf 31337759285257) (lf 31337759285257)) (node (lf 7449600047) (lf 1187847) (lf 7449600047) (lf 7449600047)) (lf 47834058006599) (lf 6376103969)) (node (node (lf 14832345237) (lf 3309863) (lf 14832345237) (lf 14832345237)) (node (lf 34638441930791) (lf 2031761) (lf 34638441930791) (lf 34638441930791)) (lf 129207314768067) (lf 132506789388457))) (node (node (node (lf 368657) (lf 69826572574767) (lf 368657) (lf 368657)) (node (lf 56627600613411) (lf 3490133) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187765) (lf 15705047146) (lf 106115557187765) (lf 106115557187765)) (lf 1531274456545656852)) (node (node (lf 46731190542357) (lf 16712016089) (lf 46731190542357) (lf 46731190542357)) (node (lf 10994736881380318609451) (lf 3539325) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7121298999747529801888) (lf 68725718605901)) (node (node (lf 7969822190145161576596) (lf 3211529) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11215841098488869093392) (lf 13422878792) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7896134315035445444742) (lf 59930162520133)) (node (node (lf 12819112095) (lf 3309873) (lf 12819112095) (lf 12819112095)) (node (lf 12282290327) (lf 131951596797976) (lf 12282290327) (lf 12282290327)) (lf 15906480331) (lf 61030211084331))) (node (node (node (lf 385041) (lf 140203907735727) (lf 385041) (lf 385041)) (node (lf 127005875314855) (lf 3440993) (lf 127005875314855) (lf 127005875314855)) (node (lf 7084401006900703232156) (lf 119860995244116) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1540278906820018198)) (node (node (lf 7822122132367603810436) (lf 2089087) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288703019) (lf 11274616837) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 139103053717661)) (node (node (lf 87421711769747) (lf 3178773) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691421747) (lf 2031751) (lf 3691421747) (lf 3691421747)) (lf 119311039013063) (lf 129757741613220)) (node (node (lf 106113677893785) (lf 3359035) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107875993) (lf 16644374568) (lf 101717107875993) (lf 101717107875993)) (lf 6375989319) (lf 1071986469458493610))))) (node (node (node (node (node (lf 286727) (lf 68727060930667) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 3178813) (lf 2617548835) (lf 2617548835)) (node (lf 136902151184565) (lf 12886376500) (lf 136902151184565) (lf 136902151184565)) (lf 14966989007)) (node (node (lf 647215) (lf 140203773452495) (lf 647215) (lf 647215)) (node (lf 8486285992611741450374) (lf 3391845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576148527) (lf 16644735060) (lf 34638576148527) (lf 34638576148527)) (lf 122609976533143)) (node (node (lf 30238650343447) (lf 1720444884026638398) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094042157) (lf 12214902838) (lf 4094042157) (lf 4094042157)) (lf 55531042021443) (lf 1135028616360984732)) (node (node (lf 120409073885339) (lf 3227927) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691405347) (lf 10200743953) (lf 3691405347) (lf 3691405347)) (lf 128107668906181) (lf 56631493189671))) (node (node (node (lf 1089541) (lf 132507057873125) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 3162439) (lf 55528088969251) (lf 55528088969251)) (node (lf 34638576115755) (lf 117659958689846) (lf 34638576115755) (lf 34638576115755)) (lf 7583965257)) (node (node (lf 663569) (lf 132507192074417) (lf 663569) (lf 663569)) (node (lf 10920724719606218129416) (lf 3342701) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 140200686117039) (lf 138553095848026) (lf 140200686117039) (lf 140200686117039)) (lf 1117012018828214424)) (node (node (lf 118209782145171) (lf 17114800321) (lf 118209782145171) (lf 118209782145171)) (node (lf 8707709976289488486564) (lf 15436128358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 122610245099727)) (node (node (lf 6241361941) (lf 3326241) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608667668) (lf 14362484822) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12175328513094859710530) (lf 136904835916005))) (node (node (node (lf 1630343) (lf 9298240007368016167084) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 3211601) (lf 125905692598437) (lf 125905692598437)) (node (lf 104466155389082) (lf 128655343566906) (lf 104466155389082) (lf 104466155389082)) (lf 6107586627)) (node (node (lf 10134659219) (lf 2039991) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123400) (lf 3539315) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12953575613) (lf 139653681234026) (lf 12953575613) (lf 12953575613)) (lf 122060556427418)) (node (node (lf 88520954929301) (lf 3227907) (lf 88520954929301) (lf 88520954929301)) (node (lf 11745452199) (lf 11274616839) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 193520221159456)) (node (node (lf 2214846487) (lf 3522857) (lf 2214846487) (lf 2214846487)) (node (lf 11437260579666835947558) (lf 98966247473176) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448843) (lf 136905372803241))) (node (node (node (lf 630829) (lf 69826438324271) (lf 630829) (lf 630829)) (node (lf 56628003266595) (lf 3473751) (lf 56628003266595) (lf 56628003266595)) (node (lf 103916399665309) (lf 116561655005256) (lf 103916399665309) (lf 103916399665309)) (lf 120960776315076)) (node (node (lf 86321931657363) (lf 16711884985) (lf 86321931657363) (lf 86321931657363)) (node (lf 129205167038635) (lf 3473791) (lf 129205167038635) (lf 129205167038635)) (lf 6644342851) (lf 8389369933)) (node (node (lf 17044376608787) (lf 3260685) (lf 17044376608787) (lf 17044376608787)) (node (lf 106114751783081) (lf 14630469639) (lf 106114751783081) (lf 106114751783081)) (lf 1646665) (lf 1603336999258325028)) (node (node (lf 12819095703) (lf 3506485) (lf 12819095703) (lf 12819095703)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (lf 15906480325) (lf 61030076801067)))) (node (node (node (node (lf 548899) (lf 59930565189677) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 3277119) (lf 2886000675) (lf 2886000675)) (node (lf 106115288604825) (lf 119858847760436) (lf 106115288604825) (lf 106115288604825)) (lf 16040714443)) (node (node (lf 1695889) (lf 9372026984762097385646) (lf 1695889) (lf 1695889)) (node (lf 1384489) (lf 3539301) (lf 1384489) (lf 1384489)) (node (lf 69823216705567) (lf 125358687682646) (lf 69823216705567) (lf 69823216705567)) (lf 136903762043093)) (node (node (lf 47832446984211) (lf 2089151) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315365933) (lf 1572997) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 8523604059)) (node (node (lf 120409073868947) (lf 3424537) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482805) (lf 12080021521) (lf 1482805) (lf 1482805)) (lf 8560262142083443769540) (lf 1612349146650951718))) (node (node (node (lf 565253) (lf 130307900350669) (lf 565253) (lf 565253)) (node (lf 55528894308389) (lf 3375433) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584834534455803985946) (lf 128655075131446) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178579145)) (node (node (lf 1712273) (lf 16175177905) (lf 1712273) (lf 1712273)) (node (lf 128104447402149) (lf 3342703) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866551) (lf 131956697071716) (lf 140200551866551) (lf 140200551866551)) (lf 51133398278171)) (node (node (lf 7896026205551422750854) (lf 16980517057) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228259887) (lf 2031621) (lf 4228259887) (lf 4228259887)) (lf 8412670170696942895236) (lf 140202699612319)) (node (node (lf 10537361557) (lf 3457315) (lf 10537361557) (lf 10537361557)) (node (lf 103366442524836) (lf 15302008932) (lf 103366442524836) (lf 103366442524836)) (lf 129206509478091) (lf 132506789404873))) (node (node (node (lf 79791760533807327459983364) (lf 1957999) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 3227987) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860085) (lf 139650460008506) (lf 68723570860085) (lf 68723570860085)) (lf 51132995625029)) (node (node (lf 1220629) (lf 1892567) (lf 1220629) (lf 1220629)) (node (lf 32438613270563) (lf 3219847) (lf 32438613270563) (lf 32438613270563)) (node (lf 12953575585) (lf 16913465468) (lf 12953575585) (lf 12953575585)) (lf 1810525)) (node (node (lf 119307280507017) (lf 3416479) (lf 119307280507017) (lf 119307280507017)) (node (lf 16040452263) (lf 12214255623) (lf 16040452263) (lf 16040452263)) (lf 118210990497987) (lf 6778806307)) (node (node (lf 4228112411) (lf 3260715) (lf 4228112411) (lf 4228112411)) (node (lf 11437260579116744491030) (lf 109961363914776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315529805) (lf 9150666052579048063144))) (node (node (node (lf 1679505) (lf 132507192090855) (lf 1679505) (lf 1679505)) (node (lf 88859811084653856798556166) (lf 3391835) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557138605) (lf 126457259802696) (lf 106115557138605) (lf 106115557138605)) (lf 990910679573102740)) (node (node (lf 117108525670547) (lf 208915598770236) (lf 117108525670547) (lf 117108525670547)) (node (lf 129205167022243) (lf 1105925) (lf 129205167022243) (lf 129205167022243)) (lf 5570650179) (lf 105181121517887267174711324)) (node (node (lf 50031738724379) (lf 3211535) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030833321) (lf 15435874311) (lf 132503030833321) (lf 132503030833321)) (lf 12101424440460528091144) (lf 130307766132901)) (node (node (lf 1318945) (lf 3424567) (lf 1318945) (lf 1318945)) (node (lf 106115288719541) (lf 116559507521576) (lf 106115288719541) (lf 106115288719541)) (lf 5436465227) (lf 13355938164155175485482)))) (node (node (node (node (lf 1597573) (lf 62129722662989) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 3359043) (lf 6644129827) (lf 6644129827)) (node (lf 9150449853405433594024) (lf 131953475846196) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8781650092566125297862)) (node (node (lf 1433759) (lf 1657386792662171728) (lf 1433759) (lf 1433759)) (node (lf 26940786663433) (lf 3457383) (lf 26940786663433) (lf 26940786663433)) (node (lf 11732696719070832476190) (lf 16644751446) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 136903762043033)) (node (node (lf 87421443301523) (lf 17114718431) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992683) (lf 14228168788) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 6376054815)) (node (node (lf 1286173) (lf 3195163) (lf 1286173) (lf 1286173)) (node (lf 29140480991253) (lf 12482723857) (lf 29140480991253) (lf 29140480991253)) (lf 8560262142083443769480) (lf 15638257863))) (node (node (node (lf 1613957) (lf 139104396091621) (lf 1613957) (lf 1613957)) (node (lf 88255274414894044026257412) (lf 3490121) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105016045559963) (lf 139650191573046) (lf 105016045559963) (lf 105016045559963)) (lf 1080978823225868432)) (node (node (lf 3422724115) (lf 8892402629997261095088) (lf 3422724115) (lf 3422724115)) (node (lf 128104984289445) (lf 3457393) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200551833759) (lf 128658296356966) (lf 140200551833759) (lf 140200551833759)) (lf 12765570287955624935450)) (node (node (lf 18143619768329) (lf 139654890193088) (lf 18143619768329) (lf 18143619768329)) (node (lf 7449468971) (lf 17046683653) (lf 7449468971) (lf 7449468971)) (lf 43435608825923) (lf 1144036915530023070)) (node (node (lf 12684894365) (lf 3162407) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163456660) (lf 16107044881) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416439491) (lf 128108608430249))) (node (node (node (lf 7379382255801213173892) (lf 62129856897103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 3391829) (lf 1368103) (lf 1368103)) (node (lf 68723570810909) (lf 14631305306) (lf 68723570810909) (lf 68723570810909)) (lf 1531274456545771540)) (node (node (lf 46731190509587) (lf 2040041) (lf 46731190509587) (lf 46731190509587)) (node (lf 58827831861283) (lf 3441021) (lf 58827831861283) (lf 58827831861283)) (lf 12953559201) (lf 6241869853)) (node (node (lf 119309428007061) (lf 3547567) (lf 119309428007061) (lf 119309428007061)) (node (lf 26941189365801) (lf 1572871) (lf 26941189365801) (lf 26941189365801)) (lf 118211393151171) (lf 7181459523)) (node (node (lf 6375858207) (lf 3178801) (lf 6375858207) (lf 6375858207)) (node (lf 105015642742935) (lf 125354526933016) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 1925227))) (node (node (node (lf 1679533) (lf 132507192058063) (lf 1679533) (lf 1679533)) (node (lf 127004935774371) (lf 3318163) (lf 127004935774371) (lf 127004935774371)) (node (lf 139101174472861) (lf 138551887888456) (lf 139101174472861) (lf 139101174472861)) (lf 52232641372183)) (node (node (lf 117110136316053) (lf 16980484317) (lf 117110136316053) (lf 117110136316053)) (node (lf 1053944578930204834) (lf 1187973) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 139103053766861)) (node (node (lf 10404224882845128286226) (lf 3326223) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855234388183685070992) (lf 16107044871) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 114912455614661) (lf 129757943210148)) (node (node (lf 10625473221738958618640) (lf 3178809) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115288719529) (lf 126455112319016) (lf 106115288719529) (lf 106115288719529)) (lf 5302214727) (lf 131407411765419)))) (node (node (node (node (lf 1335443) (lf 68726792429645) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 3195205) (lf 11476983971) (lf 11476983971)) (node (lf 9150449853405299277976) (lf 102266795671606) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7583965263)) (node (node (lf 1187857) (lf 1657386792527724592) (lf 1187857) (lf 1187857)) (node (lf 10920724719606218145828) (lf 3391851) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 140200686117051) (lf 126458467762266) (lf 140200686117051) (lf 140200686117051)) (lf 136903761928345)) (node (node (lf 118208171548823) (lf 17114833145) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906250925) (lf 14630821978) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 69825364451407)) (node (node (lf 2214830101) (lf 3178785) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782372) (lf 13422960712) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979623499) (lf 131407143297191))) (node (node (node (lf 581639) (lf 139104396091565) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 3260747) (lf 99517413499043) (lf 99517413499043)) (node (lf 104466222637226) (lf 117660227125306) (lf 104466222637226) (lf 104466222637226)) (lf 5704933395)) (node (node (lf 5570224147) (lf 203416228479026) (lf 5570224147) (lf 5570224147)) (node (lf 6789194545579406164104) (lf 3391859) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9371810785588751483038) (lf 139653412798566) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 122610379350171)) (node (node (lf 10330428900450345598996) (lf 3162371) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 91277957943850287122169894) (lf 1105937) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630151028807) (lf 193520355475536)) (node (node (lf 14832607389) (lf 3375401) (lf 14832607389) (lf 14832607389)) (node (lf 34638441930775) (lf 16912449553) (lf 34638441930775) (lf 34638441930775)) (lf 981897982156300482) (lf 136904835899593))) (node (node (node (lf 630801) (lf 69826438324327) (lf 630801) (lf 630801)) (node (lf 30239724216359) (lf 3539285) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557187757) (lf 16107700336) (lf 106115557187757) (lf 106115557187757)) (lf 121510599237829)) (node (node (lf 46732801155093) (lf 16712016057) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816082665643) (lf 3359103) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 68725718605853)) (node (node (lf 7969822186296669536392) (lf 3227913) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11216124826914795126800) (lf 14227767303) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8486430125394151096454) (lf 59930162520101)) (node (node (lf 14966595743) (lf 3375413) (lf 14966595743) (lf 14966595743)) (node (lf 855785096552431766) (lf 16644243480) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432133) (lf 59930565173323))) (node (node (node (lf 647185) (lf 131407411994831) (lf 647185) (lf 647185)) (node (lf 100617059360931) (lf 3473761) (lf 100617059360931) (lf 100617059360931)) (node (lf 9298023808194401632412) (lf 125358553464916) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1540282755446259734)) (node (node (lf 7822230220957683957892) (lf 69826438225983) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3020251173) (lf 11275378728) (lf 3020251173) (lf 3020251173)) (lf 46734143692867) (lf 1135028616763703500)) (node (node (lf 102815008792731) (lf 3195157) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959857203) (lf 16912449543) (lf 3959857203) (lf 3959857203)) (lf 128107132035271) (lf 1062977070777794724)) (node (node (lf 725166411895472272) (lf 3391803) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 136901614297257) (lf 138549740404776) (lf 136901614297257) (lf 136901614297257)) (lf 7449731143) (lf 129758144315562))))) (node (node (node (node (node (lf 548871) (lf 62129722712141) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 3195197) (lf 2885984291) (lf 2885984291)) (node (lf 101716973658265) (lf 109963242962996) (lf 101716973658265) (lf 101716973658265)) (lf 16040730831)) (node (node (lf 9961593105864873607174) (lf 9372026984762366017742) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486322021408760414342) (lf 3424613) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148511) (lf 138552693194836) (lf 34638576148511) (lf 34638576148511)) (lf 14967038103)) (node (node (lf 47830836387863) (lf 1720444884026638398) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315267629) (lf 12482723845) (lf 7315267629) (lf 7315267629)) (lf 46734412161093) (lf 1826911)) (node (node (lf 102815008776339) (lf 3277079) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691405331) (lf 10201735192) (lf 3691405331) (lf 3691405331)) (lf 128106595131529) (lf 1612349146651181126))) (node (node (node (lf 73733) (lf 132507057873101) (lf 73733) (lf 73733)) (node (lf 55528894275619) (lf 3211591) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (lf 101553901283135817486237712)) (node (node (lf 1187977) (lf 16175194321) (lf 1187977) (lf 1187977)) (node (lf 97318121824421) (lf 3211631) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117023) (lf 139652607492186) (lf 140200686117023) (lf 140200686117023)) (lf 1794139)) (node (node (lf 6715326495144419672198) (lf 17114734785) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1433647) (lf 15704563818) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 140202699612375)) (node (node (lf 6241624093) (lf 3359011) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447589) (lf 14630469649) (lf 103916265447589) (lf 103916265447589)) (lf 12175328519692063703115) (lf 128108608659657))) (node (node (node (lf 1122313) (lf 8855504637150434525356) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 3342673) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 131953878499386) (lf 1548349) (lf 1548349)) (lf 6107586579)) (node (node (lf 10403094675) (lf 2089191) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034107016) (lf 3252619) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691389105) (lf 16644964464) (lf 106115691389105) (lf 106115691389105)) (lf 999920078253801626)) (node (node (lf 84122774184073) (lf 3293443) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226795) (lf 11275395112) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579666835947542) (lf 100065759117336) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5167996997) (lf 132506789159081))) (node (node (node (lf 9887797121271134814212) (lf 69826438291535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628540137507) (lf 3490135) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100906021045) (lf 117661166649416) (lf 139100906021045) (lf 139100906021045)) (lf 120960776315028)) (node (node (lf 99516071190675) (lf 2072701) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816082649251) (lf 3506559) (lf 102816082649251) (lf 102816082649251)) (lf 5033746499) (lf 8389369885)) (node (node (lf 32437673631771) (lf 3293453) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849705) (lf 14630838362) (lf 132503030849705) (lf 132503030849705)) (lf 44535120453701) (lf 13134568224772871192612)) (node (node (lf 14966579351) (lf 3522869) (lf 14966579351) (lf 14966579351)) (node (lf 31339638497305) (lf 102265856147496) (lf 31339638497305) (lf 31339638497305)) (lf 15906611405) (lf 13355938164705535475786)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792478797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422871587) (lf 3309887) (lf 3422871587) (lf 3422871587)) (node (lf 136902151184553) (lf 125356405981236) (lf 136902151184553) (lf 136902151184553)) (lf 14966972615)) (node (node (lf 1302663) (lf 9372022478413690945710) (lf 1302663) (lf 1302663)) (node (lf 26940786663461) (lf 3359079) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672815) (lf 126458199326806) (lf 69823216672815) (lf 69823216672815)) (lf 119311441764505)) (node (node (lf 47832447049751) (lf 17114718431) (lf 47832447049751) (lf 47832447049751)) (node (lf 90673421238059478307651620) (lf 13422362629) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97926090784102505085681668) (lf 6376087583)) (node (node (lf 837756402579759250) (lf 3490073) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538930286643) (lf 12080783412) (lf 33538930286643) (lf 33538930286643)) (lf 7969930299079227113608) (lf 13208364209366475784230))) (node (node (node (lf 1122437) (lf 130307900350637) (lf 1122437) (lf 1122437)) (node (lf 55528894341157) (lf 3408201) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584825526706189451290) (lf 131953610063926) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 941365585509941392)) (node (node (lf 1204243) (lf 16175145169) (lf 1204243) (lf 1204243)) (node (lf 101716168335497) (lf 3375473) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551866543) (lf 16644866148) (lf 140200551866543) (lf 140200551866543)) (lf 50033349713947)) (node (node (lf 1253401) (lf 16712081601) (lf 1253401) (lf 1253401)) (node (lf 7449485359) (lf 2031749) (lf 7449485359) (lf 7449485359)) (lf 8412670172895966150788) (lf 1144036915530088654)) (node (node (lf 12684861595) (lf 3178789) (lf 12684861595) (lf 12684861595)) (node (lf 103366442524820) (lf 15435874321) (lf 103366442524820) (lf 103366442524820)) (lf 120410282221763) (lf 132506789404841))) (node (node (node (lf 79791760605864921497911300) (lf 62129856929895) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 3277139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570860077) (lf 13423345736) (lf 68723570860077) (lf 68723570860077)) (lf 51132995624981)) (node (node (lf 29138736029715) (lf 1892535) (lf 29138736029715) (lf 29138736029715)) (node (lf 58827831877675) (lf 3375485) (lf 58827831877675) (lf 58827831877675)) (node (lf 12953559225) (lf 17047683198) (lf 12953559225) (lf 12953559225)) (lf 6241869909)) (node (node (lf 119309428007063) (lf 3449251) (lf 119309428007063) (lf 119309428007063)) (node (lf 16040583343) (lf 12214919222) (lf 16040583343) (lf 16040583343)) (lf 127007083520195) (lf 7181492323)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (node (lf 12819308727) (lf 116558433779736) (lf 12819308727) (lf 12819308727)) (lf 6241755205) (lf 9150634525732254580904))) (node (node (node (lf 1679493) (lf 140203907735787) (lf 1679493) (lf 1679493)) (node (lf 88859811120685952352403462) (lf 3440987) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115557138589) (lf 128656283091016) (lf 106115557138589) (lf 106115557138589)) (lf 1761367)) (node (node (lf 117110136283283) (lf 208915598639164) (lf 117110136283283) (lf 117110136283283)) (node (lf 837765199746654370) (lf 1089543) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 121510733455565)) (node (node (lf 32437673615379) (lf 3244303) (lf 32437673615379) (lf 32437673615379)) (node (lf 132504104607917) (lf 15436144742) (lf 132504104607917) (lf 132504104607917)) (lf 1477220814650114056) (lf 128108474179749)) (node (node (lf 2214846493) (lf 3473719) (lf 2214846493) (lf 2214846493)) (node (lf 101717107974313) (lf 117659019165736) (lf 101717107974313) (lf 101717107974313)) (lf 5436465223) (lf 131407546245323)))) (node (node (node (node (lf 1204359) (lf 62129722662957) (lf 1204359) (lf 1204359)) (node (lf 87650737709102135901454371) (lf 3391811) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9150449853405433594008) (lf 16644472884) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1712209)) (node (node (lf 1695903) (lf 1657386792662171696) (lf 1695903) (lf 1695903)) (node (lf 31338833174537) (lf 3506535) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691405495) (lf 138552827412566) (lf 106115691405495) (lf 106115691405495)) (lf 136903762026697)) (node (node (lf 100615582834835) (lf 17114718399) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906218155) (lf 14362001413) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 8523604047)) (node (node (lf 2214830107) (lf 3244315) (lf 2214830107) (lf 2214830107)) (node (lf 33538930286629) (lf 1572881) (lf 33538930286629) (lf 33538930286629)) (lf 8560262142083443753096) (lf 15638257831))) (node (node (node (lf 73735) (lf 132507057823949) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 3162443) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399583387) (lf 12886425658) (lf 103916399583387) (lf 103916399583387)) (lf 5839167571)) (node (node (lf 5570207763) (lf 811091) (lf 5570207763) (lf 5570207763)) (node (lf 101716168319113) (lf 3482023) (lf 101716168319113) (lf 101716168319113)) (node (lf 7084410014100092207262) (lf 131956831289446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 12765561280206010400794)) (node (node (lf 31338296188951) (lf 139654890127552) (lf 31338296188951) (lf 31338296188951)) (node (lf 4228243495) (lf 17046741118) (lf 4228243495) (lf 4228243495)) (lf 47833655337027) (lf 1144036915261587614)) (node (node (lf 14832378013) (lf 3211559) (lf 14832378013) (lf 14832378013)) (node (lf 1499191) (lf 16107315312) (lf 1499191) (lf 1499191)) (lf 129206509461699) (lf 136905372803301))) (node (node (node (lf 7379454313395251101828) (lf 62129856897071) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 25841275035683) (lf 3424597) (lf 25841275035683) (lf 25841275035683)) (node (lf 11658617006051033448476) (lf 15302393956) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1531270608053633044)) (node (node (lf 46732801122323) (lf 2040025) (lf 46732801122323) (lf 46732801122323)) (node (lf 10994520702001000833058) (lf 3473789) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12953526449) (lf 68725718605909)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62125695688745) (lf 1572999) (lf 62125695688745) (lf 62125695688745)) (lf 127007486173379) (lf 7181459491)) (node (node (lf 10805829787) (lf 3211569) (lf 10805829787) (lf 10805829787)) (node (lf 12819292327) (lf 126454038577176) (lf 12819292327) (lf 12819292327)) (lf 13758980293) (lf 61030211084387))) (node (node (node (lf 918828892453732484) (lf 132507192058031) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 100617059377319) (lf 3375457) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100905971885) (lf 139651399532616) (lf 139100905971885) (lf 139100905971885)) (lf 1540282755446358086)) (node (node (lf 117110136348821) (lf 16980353213) (lf 117110136348821) (lf 117110136348821)) (node (lf 1053944579064422562) (lf 10200743941) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 139103053766813)) (node (node (lf 10404368998033204142098) (lf 3391763) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855301943827497320592) (lf 16107233392) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 106113677910173) (lf 3211577) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288719513) (lf 128654135607336) (lf 106115288719513) (lf 106115288719513)) (lf 6375989323) (lf 130857723322570)))) (node (node (node (node (lf 1597587) (lf 68726792429613) (lf 1597587) (lf 1597587)) (node (lf 93469629776035) (lf 3227973) (lf 93469629776035) (lf 93469629776035)) (node (lf 1531963) (lf 12886392886) (lf 1531963) (lf 1531963)) (lf 5436448841)) (node (node (lf 139273) (lf 132507192107241) (lf 139273) (lf 139273)) (node (lf 10920688686960707141640) (lf 3441003) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115691372719) (lf 128657491050586) (lf 106115691372719) (lf 106115691372719)) (lf 1117012018962530504)) (node (node (lf 118209782161559) (lf 17114833137) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992677) (lf 15301640197) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 69825364451359)) (node (node (lf 4093911069) (lf 3211553) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782356) (lf 14227767313) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979639883) (lf 15503777959))) (node (node (node (lf 1122439) (lf 139104127590605) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 3293515) (lf 125905692565667) (lf 125905692565667)) (node (lf 104466222637210) (lf 119859250413626) (lf 104466222637210) (lf 104466222637210)) (lf 6107619411)) (node (node (lf 3422773267) (lf 2089209) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034123428) (lf 3424627) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9371810785588483047582) (lf 131957099724906) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 121510733373595)) (node (node (lf 10330428896601853558792) (lf 3187075) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11879702699) (lf 1187975) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 193520355475488)) (node (node (lf 8117414157133615939732) (lf 3408169) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772698647) (lf 16912621692) (lf 31339772698647) (lf 31339772698647)) (lf 1053955576194228418) (lf 136904835899561))) (node (node (node (lf 368645) (lf 61030076833871) (lf 368645) (lf 368645)) (node (lf 56628003282983) (lf 3359063) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557187741) (lf 2031808) (lf 106115557187741) (lf 106115557187741)) (lf 121510599237781)) (node (node (lf 46732801187861) (lf 16711884985) (lf 46732801187861) (lf 46732801187861)) (node (lf 129204361732267) (lf 3383707) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 6241820749)) (node (node (lf 7969822190145161576584) (lf 3178765) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11216124826914660876304) (lf 14228185172) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 8486466154191170060422) (lf 59930162274341)) (node (node (lf 10671579287) (lf 3391797) (lf 10671579287) (lf 10671579287)) (node (lf 1515577) (lf 138548666662936) (lf 1515577) (lf 1515577)) (lf 14832771277) (lf 59930565173291))) (node (node (node (lf 253959) (lf 131407411994799) (lf 253959) (lf 253959)) (node (lf 127005338427555) (lf 3490145) (lf 127005338427555) (lf 127005338427555)) (node (lf 9298010295745849426076) (lf 126458065109076) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 12617996332616565440534)) (node (node (lf 1237015) (lf 210015244632158) (lf 1237015) (lf 1237015)) (node (lf 4094009387) (lf 12080021509) (lf 4094009387) (lf 4094009387)) (lf 55530236715075) (lf 995415378645057692)) (node (node (lf 120407194837147) (lf 3227925) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187619) (lf 16912539772) (lf 3557187619) (lf 3557187619)) (lf 128107668906183) (lf 1892455)) (node (node (lf 864779649745649808) (lf 3440955) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 136901614297241) (lf 139649252048936) (lf 136901614297241) (lf 136901614297241)) (lf 7449862223) (lf 130857655943338))))) (node (node (node (node (node (lf 286739) (lf 62129722712109) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 3277117) (lf 3422855203) (lf 3422855203)) (node (lf 136901614280873) (lf 116560312827956) (lf 136901614280873) (lf 136901614280873)) (lf 13893198023)) (node (node (lf 1302673) (lf 9372026984762366017710) (lf 1302673) (lf 1302673)) (node (lf 8486322024707362447494) (lf 3457381) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823216705591) (lf 139652204838996) (lf 69823216705591) (lf 69823216705591)) (lf 999917878962077846)) (node (node (lf 47832447000599) (lf 2089199) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009381) (lf 12483338298) (lf 4094009381) (lf 4094009381)) (lf 55530505183301) (lf 6376087639)) (node (node (lf 120407194820755) (lf 3375385) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959840803) (lf 11274616849) (lf 3959840803) (lf 3959840803)) (lf 128107668971721) (lf 1612349146651181094))) (node (node (node (lf 172037) (lf 132507057873069) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 3227975) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834534455804051498) (lf 125356540198966) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 114912858317001)) (node (node (lf 1319057) (lf 16175177961) (lf 1319057) (lf 1319057)) (node (lf 101716168335525) (lf 3285391) (lf 101716168335525) (lf 101716168335525)) (node (lf 105015911309487) (lf 126459138850916) (lf 105015911309487) (lf 105015911309487)) (lf 52233044189259)) (node (node (lf 7895918115861830975622) (lf 16980582641) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288719403) (lf 16107044869) (lf 3288719403) (lf 3288719403)) (lf 7822338331541218279556) (lf 122610245099679)) (node (node (lf 85837127663781805736280084) (lf 3391779) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916265447573) (lf 14630920282) (lf 103916265447573) (lf 103916265447573)) (lf 113813212455107) (lf 128108608659625))) (node (node (node (lf 40134926082057) (lf 9298240007368015970476) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229502117) (lf 3162451) (lf 125906229502117) (lf 125906229502117)) (node (lf 33539064504365) (lf 16644522042) (lf 33539064504365) (lf 33539064504365)) (lf 102157552558725185994768402)) (node (node (lf 10403111059) (lf 2089175) (lf 10403111059) (lf 10403111059)) (node (lf 1400875) (lf 3449251) (lf 1400875) (lf 1400875)) (node (lf 12953575609) (lf 138554572243056) (lf 12953575609) (lf 12953575609)) (lf 120960977551514)) (node (node (lf 119307280507029) (lf 3326211) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040452267) (lf 12080021511) (lf 16040452267) (lf 16040452267)) (lf 98531217821735768159698950) (lf 7181475939)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (node (lf 11437233557518980268054) (lf 102264782405656) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497035) (lf 136904835670185))) (node (node (node (lf 1286289) (lf 69826438291503) (lf 1286289) (lf 1286289)) (node (lf 56628540203047) (lf 3539287) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100906021037) (lf 119860189937736) (lf 139100906021037) (lf 139100906021037)) (lf 118761551593620)) (node (node (lf 117108257235091) (lf 68726792364093) (lf 117108257235091) (lf 117108257235091)) (node (lf 129204361715875) (lf 3539327) (lf 129204361715875) (lf 129204361715875)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 50029859676187) (lf 3326221) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607919) (lf 15301640199) (lf 132504104607919) (lf 132504104607919)) (lf 1477224663142154308) (lf 1603340847750348836)) (node (node (lf 14966841503) (lf 3359031) (lf 14966841503) (lf 14966841503)) (node (lf 1405154423445192728) (lf 12886278184) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 8707854109071898132676) (lf 13355938164705535475754)))) (node (node (node (node (lf 1204357) (lf 68726792478765) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 3350935) (lf 6644097059) (lf 6644097059)) (node (lf 136902151184537) (lf 126455917625396) (lf 136902151184537) (lf 136902151184537)) (lf 16040714439)) (node (node (lf 1433735) (lf 1974385) (lf 1433735) (lf 1433735)) (node (lf 31338833174565) (lf 3408231) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216672799) (lf 128657222615126) (lf 69823216672799) (lf 69823216672799)) (lf 136903762043081)) (node (node (lf 84022336846697872777953286) (lf 17114718399) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686315) (lf 13422862408) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 6376054863)) (node (node (lf 981871590655615122) (lf 3522841) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661834789) (lf 12214255633) (lf 33538661834789) (lf 33538661834789)) (lf 8560226109437932765320) (lf 16040927463))) (node (node (node (lf 1220741) (lf 139104127639757) (lf 1220741) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 3424585) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11584834533905444192282) (lf 16644489270) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1080978823360118928)) (node (node (lf 1543675923) (lf 16175145137) (lf 1543675923) (lf 1543675923)) (node (lf 128105521160359) (lf 3408241) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551866527) (lf 138553766936676) (lf 140200551866527) (lf 140200551866527)) (lf 12765570287955625001034)) (node (node (lf 18143619768341) (lf 139654890193136) (lf 18143619768341) (lf 18143619768341)) (node (lf 3154468903) (lf 16912449541) (lf 3154468903) (lf 3154468903)) (lf 8412670172896167501956) (lf 1004422578034032798)) (node (node (lf 14832345243) (lf 3227941) (lf 14832345243) (lf 14832345243)) (node (lf 101167217803412) (lf 15436226662) (lf 101167217803412) (lf 101167217803412)) (lf 129206375243971) (lf 136904835915977))) (node (node (node (lf 110512261243017) (lf 69826572574827) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113556504708) (lf 3342675) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570860061) (lf 14228652116) (lf 68723570860061) (lf 68723570860061)) (lf 46734814781461)) (node (node (lf 46730922074131) (lf 1761463) (lf 46730922074131) (lf 46730922074131)) (node (lf 58827026554915) (lf 3391869) (lf 58827026554915) (lf 58827026554915)) (node (lf 106115557105825) (lf 139654889193596) (lf 106115557105825) (lf 106115557105825)) (lf 6241869901)) (node (node (lf 119307817394325) (lf 3482023) (lf 119307817394325) (lf 119307817394325)) (node (lf 8781505959783715651750) (lf 12482723847) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 6913024067)) (node (node (lf 4228112407) (lf 3522861) (lf 4228112407) (lf 4228112407)) (node (lf 12416639143) (lf 117657945423896) (lf 12416639143) (lf 12416639143)) (lf 7315497029) (lf 9150666052579047833768))) (node (node (node (lf 1417373) (lf 132507192090831) (lf 1417373) (lf 1417373)) (node (lf 96218610196643) (lf 3490139) (lf 96218610196643) (lf 96218610196643)) (node (lf 139101174472885) (lf 131954818023496) (lf 139101174472885) (lf 139101174472885)) (lf 52232641470535)) (node (node (lf 99516339658901) (lf 1711436585126035516) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053937981860438178) (lf 1187845) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 139103053766869)) (node (node (lf 50031738740763) (lf 3260687) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607913) (lf 15704342535) (lf 132504104607913) (lf 132504104607913)) (lf 1477224663142154248) (lf 130307497435301)) (node (node (lf 2214846489) (lf 3506487) (lf 2214846489) (lf 2214846489)) (node (lf 101717107974297) (lf 119858042454056) (lf 101717107974297) (lf 101717107974297)) (lf 6376005711) (lf 131407546245291)))) (node (node (node (node (lf 1335431) (lf 68727060930637) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 3490115) (lf 11208532131) (lf 11208532131)) (node (lf 9150418326558640242840) (lf 138550545711156) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 5436465225)) (node (node (lf 1695919) (lf 13577312605488510795824) (lf 1695919) (lf 1695919)) (node (lf 31339370061861) (lf 3539303) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691405487) (lf 139652339056726) (lf 106115691405487) (lf 106115691405487)) (lf 119311307448473)) (node (node (lf 118207768879251) (lf 17114587327) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686309) (lf 14362386518) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 8523603999)) (node (node (lf 1946378261) (lf 3277083) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286613) (lf 1573009) (lf 33538930286613) (lf 33538930286613)) (lf 1663051) (lf 128108608413863))) (node (node (node (lf 188423) (lf 132507057823917) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 3195211) (lf 99517145063587) (lf 99517145063587)) (node (lf 105015911211163) (lf 109963645616186) (lf 105015911211163) (lf 105015911211163)) (lf 6107603027)) (node (node (lf 1812127763) (lf 811059) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160357) (lf 3506545) (lf 128105521160357) (lf 128105521160357)) (node (lf 9371810785588751548590) (lf 16644882534) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 12765570287405265141786)) (node (node (lf 18143619751945) (lf 139654621692096) (lf 18143619751945) (lf 18143619751945)) (node (lf 7449468967) (lf 139271) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 6376104017)) (node (node (lf 12684861589) (lf 3227943) (lf 12684861589) (lf 12684861589)) (node (lf 31339772796951) (lf 2031633) (lf 31339772796951) (lf 31339772796951)) (lf 129207314800843) (lf 132506789388489))) (node (node (node (lf 237585) (lf 69826572574799) (lf 237585) (lf 237585)) (node (lf 30239321546787) (lf 3473749) (lf 30239321546787) (lf 30239321546787)) (node (lf 11658900734477227884572) (lf 15436611686) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 12544200348022960848916)) (node (node (lf 29139004497941) (lf 2039993) (lf 29139004497941) (lf 29139004497941)) (node (lf 10994736874783114616866) (lf 3506557) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12953460897) (lf 51133398294557)) (node (node (lf 7969714099905612644488) (lf 3178761) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 62125695672361) (lf 13422362631) (lf 62125695672361) (lf 62125695672361)) (lf 127008023044291) (lf 1876069)) (node (node (lf 10805829783) (lf 3244337) (lf 10805829783) (lf 10805829783)) (node (lf 12819292311) (lf 128653061865496) (lf 12819292311) (lf 12819292311)) (lf 14832738507) (lf 61030211084363))) (node (node (node (lf 253969) (lf 140203907735759) (lf 253969) (lf 253969)) (node (lf 127005338443943) (lf 3408225) (lf 127005338443943) (lf 127005338443943)) (node (lf 139100905971869) (lf 117661971955796) (lf 139100905971869) (lf 139100905971869)) (lf 1540282755446358038)) (node (node (lf 6641530511650192507012) (lf 139104060407996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1417261) (lf 10201636888) (lf 1417261) (lf 1417261)) (lf 111063963566275) (lf 139103053717709)) (node (node (lf 10404369013426501156891) (lf 3522835) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8855301943827497287824) (lf 2031623) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595147973) (lf 127558718357668)) (node (node (lf 106113677910169) (lf 3309881) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184567) (lf 131952670539816) (lf 136902151184567) (lf 136902151184567)) (lf 7449731147) (lf 130857723322538)))) (node (node (node (node (lf 1597603) (lf 110016382146554406048989228) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 3293509) (lf 1351717) (lf 1351717)) (node (lf 34638710399027) (lf 109963377180726) (lf 34638710399027) (lf 34638710399027)) (lf 62127843418185)) (node (node (lf 270353) (lf 16175194349) (lf 270353) (lf 270353)) (node (lf 10920724715757726105608) (lf 3457387) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115691372703) (lf 131956025983066) (lf 106115691372703) (lf 106115691372703)) (lf 1117012018962530456)) (node (node (lf 100615985488019) (lf 17114833089) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906218149) (lf 15301910628) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 69825364418639)) (node (node (lf 6241394717) (lf 3244321) (lf 6241394717) (lf 6241394717)) (node (lf 11363446580124630417428) (lf 14228267092) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979607107) (lf 1071984270166769830))) (node (node (node (lf 1237127) (lf 139104127590573) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 3342667) (lf 125906229436579) (lf 125906229436579)) (node (lf 855787295844155546) (lf 125356808634426) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839151171)) (node (node (lf 5570256915) (lf 2040039) (lf 5570256915) (lf 5570256915)) (node (lf 8560081976655523119240) (lf 3473779) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9371806279240076607646) (lf 16644915306) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 122610245001371)) (node (node (lf 10330428900450345598984) (lf 3195139) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11879702695) (lf 10200743943) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 1585318752055590944)) (node (node (lf 1302559) (lf 3424553) (lf 1302559) (lf 1302559)) (node (lf 34638307680295) (lf 17046683665) (lf 34638307680295) (lf 34638307680295)) (lf 1053962173398221003) (lf 128108474212521))) (node (node (node (lf 368669) (lf 61030076833839) (lf 368669) (lf 368669)) (node (lf 56628540153895) (lf 3408215) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472891) (lf 16913006716) (lf 139101174472891) (lf 139101174472891)) (lf 119311307415701)) (node (node (lf 83417800140907063963435012) (lf 16712016089) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102815948431523) (lf 3408255) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 8389369941)) (node (node (lf 7969822190145161560200) (lf 3195149) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97318524526761) (lf 14362001415) (lf 97318524526761) (lf 97318524526761)) (lf 8486466157489772093574) (lf 1603340847750594628)) (node (node (lf 12819095707) (lf 3424565) (lf 12819095707) (lf 12819095707)) (node (lf 31339772813353) (lf 139648178307096) (lf 31339772813353) (lf 31339772813353)) (lf 15906513101) (lf 59930564976683))) (node (node (node (lf 385055) (lf 140203773485263) (lf 385055) (lf 385055)) (node (lf 127005875298467) (lf 3514795) (lf 127005875298467) (lf 127005875298467)) (node (lf 9298023808193998979228) (lf 128657088397396) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14967054551)) (node (node (lf 30238247673875) (lf 210015244632126) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315234859) (lf 12080685108) (lf 7315234859) (lf 7315234859)) (lf 46734412128323) (lf 1135028616763703452)) (node (node (lf 102814874558611) (lf 3277077) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187603) (lf 17046683655) (lf 3557187603) (lf 3557187603)) (lf 119311039013061) (lf 61029808365639)) (node (node (lf 864779649745617040) (lf 3506491) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115288703145) (lf 100067638165556) (lf 106115288703145) (lf 106115288703145)) (lf 14027448523) (lf 1941613))))))
set_option maxRecDepth 524288 in
private def p2469306 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x255473cca810ec139de3a387609ceb16f43644e7392522e5a738c85b0f0939be4278e689cdb2b4c735c94d150a1d82734c71111f9399e4968bb499bf337c5424e658c46224a731c6231135398629e87889cbf216c3c34e5d8a0e1d7a72dc63f1279396638286c09caf202472ac6df11d1394e3ff86cb11ed39463ff88f69c9f20244754e4d84be1e22725c6390c7633fa724c0cb075d391e1c088ba9c8b230c5c84e438e8e3906400875e927f2b2c49f4d0d9a1a021271fc1070cf133de29e862311262ab456e8cf69c7b1fac3f385c70b4138ee06b839c9383036c4e04e398cba0ec271bc7050d8525764ae80649c6b18d46bec0db0ca534166be875e927b24f46824e338a7a19d2718c0db07392aa6042886912e229cc5544e2f859a0b4c35886af02d605c42cf859b19fd28d65648a349c5b13cc2ea852c9c571d143a38cb710d632fa714c8ed159a255456d8cec9c4f0fcc13c82c29b0711cc6c14e258bbe176c3b84e238bc2149a710c5e10a59387e64b868b190d38763858ca09a271bd46894e1b88de0eb270cc26f058128c655a8a309c2f1ffc3b84d818a4619aa6b8c4871b953546540885112aa2b6c4824b0d9b020f745958ddd15ea03f45758029004e354446188c1117e22f446988d516022c545908b3306f20eec1ef8af9161224a44968b2f164e372c56d895513b60e84222844b160a35c4586804f02ba132c26b843b058a0b0c10c83430511370e4748d9b9ada2b326a8cb2b1bba2bd457e88c1117a235458a8b33161224b459387111aa136065958d811b862bf45848923125a2ccc59387110052009c46188bf16022c841bc88511b35385656e8a809c2714f43888e119b96383e6ad86749c1b2b1c5304e0b848a0b02704cd190ce937ae56e8a5c9b872c246f58ddd15ea24a4491892d165e2ccc59387111b86354620488bf1aa22c8458888511b4e345c47e4dc38d321a6c5888b0d1b4e1b7c3118a551b861cea6a8caef004603cc6a883ad1c0f0c741d74e059aa62a02701c1eb02b937766ee8b2a9c0302142488a0b92de2a9c5054dff848a1ee43b94a05959628126fec4811b9537ee3a68df98a7a1e126fbcd8d160137d641187729b8317bc6e04df38056009c6ce4df188b20eaa4b9c3ff06de13624a4c085129225ca6f7c44b085137766ee8dea9bdb18f438386b094a7294c5688a769ae300ac0128d709bd7230458a4de990ca23f24e1c83500e9254e4a989c2937f2b1c4df4de79ada2a026f2cddb11d9378e6be8d4e9bc311bc1d54ddf805600a46b3483b8a461dc241cc8391075377608388c31601376e66f89de9bb3337c52a4dd790a237563a287849ba71d143c44dd19b4e2c426e7c74510a21e1a6e6c4ab0879372e38889009b03360458a4dc991fa371e6b68a74931300a4013802502820e8c4ee89889b8b0d2404c4dc3929a29e268bcd1715b537062f888fc9407280c22b49dd95a22772541cad1150520ee41d8074931b29fc4c64dbf90b61e326dec51f0cc5264656489909b7724042fe88fe9b7302140ba896b13272b2c4c94db788be10f26dac8111a9936ce2d384f69b6319d42fd88fc9b5f215c47e4dad92aa2b6c4804dab88ca10f26d4c3a90ef1369e0158027138136962928074938318d432a494f929e27026d1c7230b6e1b226d0c5190cc5367e41f80749b3b1b7c32c4d9b873e276c4aa8adb11f936664c98acb1301365e5688ace9b2b35b44ed4d8b93ce25546c54d9399f2276a6c8c49b19dd363e4a58a8e9b1b233c58a4d8b93760a7a6c4c2450755361e2dc86c893cb254c4f24d85881a0dbc1614d8388e201d26c0c8c1165525464a88a589aff252c54187629afb1954543ca87156a295a6bdc39f1af329646bbca7f13c535d65168d7395a2294a6b8c62310a215c447f8d6d145535be69089e09adb2b7456d4d6b8da223b26b4c53b0f09359e3a28762936f2b144db4d65884e27e64aa89f89ac700a4013839e9ac3148c2ca4a3392a228ca6afc5410cea17f43c24d5d920a356e5308ac715c1289e5628a269ab314c43c249cb954e272a6abc37b08960e6a6aac74f0c7e22ea6a9cadd151935463328667075a06ec2f080749a9f14243b14d4d8e8a1d826a5c817103201926a4c5250cbe0ec42368d4788d601d26a2c32705a9350e26f85c50b42143c6a0ca351592286269fc7770ee6178c41b80749a7b1ddc3b985e30a4d34ee17587fc9a731d1c40087e69a6f1d1c40487e49a6b2b3454ccadd153134ce2ec86c69a6304340858ce69a5f0f0c3c389ed1a5b2ad45494d2b8196194a694c0cb073d349e21e8d2583ce1b0a691c18b0d8534864a78a869a3f041c1e24d1d8a12194268dc25f0785346668b8a5c9283250406a893f0019345e4aa8a509a2b1de43b887bd049133f6006822d19f9344e37980749a2311a467a4d0f8fee1ff419085d900e934364b58d0b80ca34264a0895e9a0f21343c34d0592760032681c5b90ff5340606e8cff801a33f6032893b1592257267dcac9127533e656e89e699ef2a343c24cf5906220bc03a4cf38b6e33c639486c099df116421e4ced890e23fa675c54919d316cc27b4ce784ca099c672c00d010a24fc565896a99c725ac0424ce191d2337e4a68ad299bb13cc3fa4cdb87f2057266cc0ed0ccd335e11b83ae99ab03cc3334cd3848a1dda668c02f018a06ac0c6808700e9) (ReplayFast.packedGroup 6 0x23aa7dccfbb190e3ee463e88bf19053efe22f8f2589b23c940eb812a9f7b0c4421d4fbb9246320a7dccfb9190224b46414fb998f63e746108fa50ac60a2c6418fa190a22e745888929190a20447348ae115be2b8c7d08ac715a22ad450e8a8515222b3c5598ac51a9a373c475889513ae099c18383589f5313447928fa90255282e13287510f0d1dd65cf8b13088a117c22e845b0736321403a821f0a4223ac3ff87748927214c42a80851416124a7dbc21f05893ed63858fb390b623f27d8c2e3087d3ebe175843a9f5b10f47cf84d89f57031421e4fa983ba10f27d3c2451be13e966418fa3918231da7ccc5311f313e86428874515c22b8c5638ab5150a2a44559875f1bae224c2e484dd0a193e7e0ea81a903f53e764618c829f3706a421e4f998c2a16327cbc8b50f0d3e564968c809db7224c546cedb15193e4e2da84f69f2318f463c4f8f912a3e364758f8b9b2e2aba7c4c5210ee1270e221843b035a343a421c8371385210642080731085288e5648a229f0f1d843b387490a193e161c0848708513e0e6768c1c897301c40378844896f12e404984b69e6f2b4c53c86e51e6e23b27c0c48f0e4224027bfcedf19d93cce7998a908ab31564300860f11653df61a382ee9ef71be437b80749ef31c3c3a085ed0ce93dde038807308f13dd6311884d1006224a7b9c3af075606dc07c4d3d9a7a00cc3bb4abb957622ea697c25f0e9a34ba7b8c2390ee537160208dc49edf00bc01986669a3b18dc68e4f6d8f6a1dea7b5c37b06f2306a7b4c68b0cc93d8e1158f631c293d9e5bc80989ecb22f44638c929d3f1d143a38cb29c8f391c74f8e9892d32b244b44f639ade0e6a7b0c4f30b7938163c28e050ebd3d7e45d8e9f0ce93d7601780330cd13d6e24d89389eaf0214087896f154e26127a3c37b07353d063288f3d950e1d8a788cf1d0ce93a960ae815f018604aa6bac5090ace35d432841339ce604ca549c3791a3d04ce0998e8487fb20244744133917e2ebc7ac8f410d963cf45cd8133151a2b7453a8f46826722fc5d78f411e7a2e6c29e86cb177a3a94099878507fa2b445678f1111a62a4a1feca5f07f93cf63658f41117e2ebc5de8ea502663d545d5874510223cf477a84f919c31d7c6708a849e7b2ef440888bf175e1d143658d619e7a1e121feca771672029c052809b15de1e2c3c288b50e9e1d145d58d611736188c7588f570cf21c3c5c280fd1a620ff40ae4ef581560294298853d1de93c464748811175635847888b9b145e2b1c53c8f479d623cc63888e7e82672ef47528f41117e2ebc365865b0d321a545c28b9b0c4614f409988b50152029447188df1e622b4c5638a2f152215bc3c4804704a63d1a798c8e90ffe20447984133917e2ebc752869517363d0429e86230d322e1432d8bbd0d963d5c5688acf0266237c54987851eb3214473f4a938e8a23a470b8baa82672a345498add156a29d45158a6302653d5e5168a5f14ee04ce2b7867902661d0a7aac6951ac13d464088f509ea737643284a55958e29527a8c5091e9f19447a6cce114a93d2e449894b92962aba7a4ca870ebd3d1e1618b889e8b39b44744f43958e2a121fec3fd1721262e563898a9e5f3cbc5714f419d6e2e8a79fc8111bae3cf677188e89e772b4c79ccac7145d3cde0ce873c9e6b1d3442d8eb293e328444f84f33958e2b8447f4f318ee22eaa797cd2d0f093cb640888e89e57142432c4f2988161362793c48111fd3c96063843c9e4708ac1cf4f218a7a3c7e33a87851e3b34b45314f1b9bae3aa44804f1991d22b4c5638a610ce935863dd8d609e2f3c145d74f15909e3b7c7464d61815602946b04f13956a2aca788c4f90a462e6c787c53d1e1b188c2b34f0b8c7a1c1c784c53d1d623ba433a4d77848a1e9c3bb4a5994b235dc1ce4f07900239da782c8510a7a3c0e70788fc9e031e9c3b84eff878a34c41e1496d92da021277ec7a10ee1391674c8e449df702144b78aa7134207ca77ccdc70e7929f653f8a7c9def200c4744e75803a062c73a4ef58b1a2e6a773cd350fcd252e4a58acf11d137967738b9694bb37941cd495594ba255456688ec9de73ba439e4ee79dce3bc64918bb89ddf1ffc3b94eed889623b2775c44511d93ba66f58a7499f7003467d899a9dcf3adc772c08b010e1cd2771cd5315993b8645b87869dbf224c76ecadb1db72b745564ed991161fd276bc0f302bd3b566cd88ec9da7366c47e4ed192a60a8a767c73d11da3b366cb8a769d9721343a687849d9305843584e918a623a42761c0cb1d853b1e07683b09d8b104c07984189d8713e43334e15845635324f3ce1513cd3b0642888fc929b2a444a68ebf95c223f275ec28d11293aee3d1888a9d731ffc3af4eb791822ee275ac0db073d3ace12f87869d63188c39d4d8f84be22ec3c38d8f15753abe1e18ead95c23aae56389ea9d532b84753cac715213a9603580670e053a8e0cd873c94cb299453f89ee9d43054c0a680c89d3f297c5688aba9d3b18d429e85090cea34643284e099c123a0274dc22b1acd3a6608386769d2f2944083895514ba19da747ce8f07393a5642588b29d2718d43284e9190961e126c9cd9307893a3e6f589da9d1b213c47e4e8b8dde1b02744c48112013a1e2068b969d0b2ed4741c92d172d3a0631a86529cff2f044918b969cfb07bc3a04e7b95b6)) (q (ReplayFast.packedGroup 6 0x260a4becac512f9256e562895a93572b2c4d54a37959628da4e3cacb138d25ee565897a93532b244d44a09959228224e2cac9138926ce56489b294272b1c5094971958e25c2524cad1157513be56884ee92eb2b444ba40c195a20302523cad114d527ee56889fa93a32b744e8497795ba25da4b7cadd12dd284656e8a688677284419d430d94220c324b3ca1112cd28065088a00931f28444c7499994fe26620d3ca7f034d285e53f8a6e842b2ad410a48bb958622ea50acac11175284e55e88ba93a32ae445d49cf957e22ea323ca4d0c8d26ae52486469353291c32349a7949e191a4d2ca4b0c8d13be50a84ee9333285c2774977942613ba19dc9d106750c364e7830c842b26ac10a4975934e08524b8c9a9042925be4d28214834f26640d340c192ea03024b3c977018102164b8808492c725bc042406592ce01924b0c96100c9251e4b18064801b251c0064945928a00324a1c943001935260198d48892721442494f4590223d12702c7451c0934c601b8d3099cf00e467345598086156249dc02912753f0e4268dfa9b7f1d346df4fa788223f0a088c03702210d6e050835a86bb02841ae41f3813e07ca070c02701c10d660508358846700a4119422f805208ba118c0290461043e01b810e84d700e41354269807209a2136c03904d9150e01d85428a8f00ec2a3454580761512287c02b0a1d350e0158d428a1b00ac286451180561442025c0250095012601280488c4b028c312404d804a013206fc02701bd3e861888fa09f4b100c6f84a9181522a427cfc3ff1f4d388e0198e229c4300cc7104631815618c22b0c0430ac11576021855c8abf010c2af455b8086156a295c0330a55015601e80548c6702ac319462d815618b2317c0ab0c5d03de01780f681f300bc07c40fb805e03ea1b9c0a906e50dc6054837086ef02a41bb41ff814e07fa028c03d00a1014e01e80529a8b0be46a241fb814e07ea092c03f0249049e01f8126825300fc094428780820a1a140c041050104ae01f812a8a4f00cc293437581520dd2128c03104a107f605381fc850b0104142428980820a22141c041050514b6019852c8a5300cc294452f806614ba127c031049d092e018824a849b00c41264249806209227b0c0a71f3d3a960178fa49c5b17547b04d55806638b2567c23704820bba49dc7450e9e1d44006823112762b244d64ab3916e0e0c117876095230c3c1ba4a8583761c0c039847e945f013c0ae41398272320a50fc5b70ff527ae313858c827324b46408139092a308424d8c87090222fc63e8851118231dc388890315c62ad45598adf15a22b3c5708ac7157a2a4451789eb150a10345ae8b9f092e126404c85e905162e745888b5b09922354265892911a6321450f8c7b1f4e301c1bc8d551dfe0f845e68ea5009e318c3119002a02316dc3fa500f8aca224a806c3c320173ab447f50098b6e1b02803c5b710f61fd2802c5b70c25400e44987ff0ee21dcc27c82390ae20a2402282c2943f21446e78745102235346eb826711261d7c47583070c46287a54fcab5153d400624688fe9fff013c0af4ffd946a16827f3c7f10d8d277e56389de9537090c3b9496b95a22a6a4afcfeb10c202144b58acb12be3f9c407880d00c93fee28b84f69ff320ac3fa85d50ee13fde0f0843c9feb209441380749fe70b8c21d496992d202127f8c5ab0fe93fbe18a82ee827304e46414fed8ade15c426e85109fd71b947f4c45311d93f9e47588e908a6114437180649fcb0ce419b83c29fc7123c7f0c71712013f7e06b845307393f762468d0c9fb7068c1ce4fd9843210ea4b2c06514e625927ebc7191fab18f433a4fd3916a1d7a7cec80311d5352e3688c7895b7188c76f8e688eeb2acc55a8a7a82733e7461088c118ee10343ba8c6305162e745888b5b124624b44948c871902321431187111fa639a45708ae315b62b1c55a8add13be28bc5598a7511261cec3ff88110dca239c63d8d4b1f4e1ef43b9877112be301c10f84f915960de41d0857112b20e6c09c80489fa7248c643892d1902214445f8c7c9fa30de408383e1078e299433d4fcf9b2e297a7e4cac7145e15ba7c6cf8d11253f1e6cd8ef6943f137450f493f927e003250fc89511260d642e489d90a1a29cc50f47758eea10346414fad8da23bda684c35900ca34244ea4a1d958a28727d5c32b06520f0a50dcacb143529865638a610ced1dd63ba8c829f4b03140d580fa9f4308641274e25809e05523bace251f3a30847d2856305162e745888b5b117e22f4469892d11aa31f46438c8110a239a45708adf158e2b444ef8acf1f4231ec7d38c070eea0d4426b8fc71f861ffc5e68773043e3f223bacfa7180e3e746108379173e3eac5e68fad07c21dd27d5cfa716ba2c4c027815b1f860b140d884d3047203ec00e8faa9f4324b47d08c809f9b14c42c94fcb843610ea7e4c3e1020e1c441bc88511cd22b8456389df13d6298455e839f078e0f1433d8d55019a123c2a08ce69f573eac0104fc79cd23f1676e88949f87013c34d815c9f831b444744fbf820e2f327dcc3c7043e3ea612982bc9e4b356c74c4e259f4a19b47ce8b5d1f723ea47ce8c211f4e301c1bc87bf16ba2e7c5898fbf190a3c94222845d08b601d42908e250ee21ddc3ff821f11d62b4c56389df07360f846418bcd11aa013c2ca4fbb9b36) (ReplayFast.packedGroup 6 0x442631a8676a20f18d4509510586f6112406e839ca207006400a8040a2030e740cb8428a1ff264c4e382d7085a02c40ba50fd904643ca87dc8cd197143e64168778a1ef011c2b850f5908643ce3d08772a1e3204c3108892a1df20a47164a7184561d9a375c06514e21baa6dcc3331b714276058909ca1db182471650eb909e33b2874ca0115cd419e115906686a71b3431b837b06a635f4110822714a235cc50889d114ee1ac4357873b02d605c427685c319fd439e37086dd1a1542f61bd90bca1cb0e7c327c8b50c9e1d8a871c85119d94386271850ea1bf08841138e4a9af714c46eb435381b635ec6be430d89da2b7c5238ae71c5e1d542cd859d0fb624fc49e895d19c6111c11383530619437627687470e9624fc006899d147e07cc39f85c30bd6168a86dc7a30eed436631c863b1279435e36e861c99f733ec0f950d598aa1e8c62b50d38c8a250a78ac8010c463c52868c623109e224a867cbad16d63432866c22b1d85432e2b2873a9d872a0c4ee87631d860e7a864c6431491431e0f98742a18b097412c8ce4a1871a3433150c18d9e187630e873aa17f1ddc3b8831f049142f62238227073542ee5118a18a17332f43118c6ca16f284c35786b121321d3c2e185eb02d6168c85aca3512b9420631a8ae115ca29547069081142542ce53e873aa1632144857cdc91d6142b632a839f215713e410f8776a15318d478250a79ab623f2852c6cd0ca5428e801848707be097c75690529e431d3479050a18f6a1dca84fc7a30f7631aa84ec17501c225f44ca509b890e0f1284cc74d10b6425e524909595be23f2849ce9918594216006893d145225e42a28eb10da61b3c842822712b9424628e84f6a11f122c2448d0ca11b0e04839508b82e233fa844c93f1302043a843c97d12c142161bd86d30d9e257422383a11e8e02bc1f280e0a107028c04f8740974f2e9c00c8015002e293a840ca7d0cea41dc39d507f8a1e41f60068a20a0ef13a42f686530ca203542b285c920ed41ee1bd8a48a0f31d143a5906aa0ef143c50c8a23127a1d442a25075a00641ce5248adea0d31d2c3a4874500761944740850901aa41a2838c1f320df251c4d0506d83e6168c51d89a0a0d700ec2f990698a8a0034514506786f635cc4ee8a49073e3d1c3a4874b01ba0354223893d12ba419636e90638a161942830c9431471417e3a28a48a0bb266c0f9505b946e168a82cc63d0ced415682a90578e161c446445055992e1c1c652505387020f0a828c6d11941413e301860d0b25413617589c2a0972cac5bb8bb7198a2f6c39e873b03e207bc824c6210c363432823cc8f1922323442687e68aff15fc2c188b2a08b03d423683aca087041c33d50418da2329281fc1db03f540f642180750a4a1de281dc3470696087281ccc2f188e400c666503785d63fd43fb50359fea1fd2819c0970c121ff457f82eca063183430484f6a05f2f645ea8f75179540b60f281289cbf1d3472f502ba04e30d2814c4871839409e8018c1ca037406c812ccc3101232c2811d003185a3a3461550219986332465d901f909a1f9280ec1e10319406e66190131961406674f901790121d7a80acab914de404e3a3875e96fb2df465e88091955400e24389009f432f7c5fe8c750c46011c2b74de58c22222c398c0930e691cb639880950e5936de048808d0e69334645088a70fe9049e0f28126970307940954055814a01525bec803102232a25bcc18d0d8d2dd628e85b90cd21fd457f86c7105633425b8c01b06860bb4034801496db2f440838c2496cb1b446444add95ba2d944744b698cce06e43314b3d9bca1bb459e4b6591d6112c3688c0a96c30dcc18d830f0fed2d763688a4e96b313cc28c8b449677006c59d4b55889620445a08b519bb623aa5a6c07103192d2633883c6968b1fd457f884895e708645794b418456355a59ec6b90de22bfc03a4b3b81da2cc61d783ad063a092a592c6231d6214f437186e50cf61d044ae81c312d12b7656e88e896371474589c5b909ed2bfe3fa83150ff92bce188824895d7337429285bb0fe92b763688c3c95a308a46a64acb8e7e1dd444d4ab386f22aca010cb2900412b1e58b8ac6958b2c4c5624ac396162b0a560cb0315812afe5988abe957b2cb455e4abb966a2aea55ccb2515712ad65878ab4954f2bfc5534a7f95ee29fa539cb2314e529be58f8a6e94d72bec5354a69960e29a2527cb1b149d2b2624a8db6949b2bcc5264a4b95e2292a01ec02d0079283e0118a0e952300c47d04099867a2a4202ac02d00a90146016805080a700b4029404b813a012a024c09d0091013604e804c809700d40254049806a0122026c0350099006600c8098802f005c04c4015802a0262010cb7500412b1e5b08020958b2d740104ac396aa0082560cb4d00412afe5be8020957b2de40104abb9702008255ccb7100412ad65ac8020954f2d240104a7f96820082539cb6d004129be5b4802094d72d140104a6996a20082527cb650041293659e802094972cec010408f811e0082046c08d0041010e021802080830104010403d807a0082507caeb004102460488020807f00fc0104065941e0192006ca0f0019268e50789a2810b29cc042494594e6251251eca731479258e5538962928f2a9c4a34a3b954e28ea4d2cac51349250e5628942935f2b144d74983958a))) (q (q (ReplayFast.packedGroup 6 0x46b48d851afa2e2290c4be89cd235d46b659591aca36324045708adf15ca262c4ef89fb14fa358c7a3839d0852109c685895d128e08840589171148627144bf91af80fe02040e481c101c20b5c4018741027e011c31251ad96ee469a8d5d17901c205d41d081c9044219ec33b84e7128544067f58ad3159a277c4fc91009f472e7458886a506f6112c7d1890115c22b7c4ef8eab1b2e27ec1e28eed0852072437191709f471c447d151a99fd6376c7ef4db98e2a1c5c1bd844b234e2b4c56689df13f235b41ce8429084e23fc0668db8a34f1c5438b837b08963bb447586e31aca342c4b28ce31542469c47f8ae115be277c4fd91710851469e1bd844b10c60ccc42c8427103e27f44ef8b409acb0dec6b25087a10e03828d2cad714fa1cf230ec6e30c393de64c0899d19c607cc7bc5165930245946718e0d0bf6468e33d86750176043a8d0c0cb0741467e66f88eaa33b02bc3208676a337342c8c58ce29ef31d047bc85ed0c82043c33d519390b632da8c8cc83232208ac1d080cb0cc92dd61ee83e51906459c7068f3913be121c61791470912122c1bd844b1dda3fac47586cb0dc6464c53b8a7513f635b45ba88fca3270f945ed8bb716ee2cac64191930d2e31c48cb897b1a1645ec8ccc2270741465e4ce8ce303e6465630b8740a3270f945db8b771656233c6499191045620741d08d0b128e2674671897f03e603843208f78a323320c5db8b77165632b48c391810196198c63883a109f2089c14c8d0b0ae2185c6714b75883a112c47587ff1dda1b8c3658feb1906459c70689df090e30bc5ed914718ba2edc5bb8b2b0912122c1bd884b12be32fc4678c93232232b45ba86970fee1fd402a82c715e616dc216877902c2197c361873503ca07dc0aa5191845620741d08d0b128e338c4bf85fb01c202bc33d4b7599062ee45968cad230e2dd407880e70cc61fdc55e852505c201d28b3c487185e2f6c8a38bb716ee2ee4595848909161204352837b089610744fe8ad315c23cdc8b28eed11d623f48b386cb0dc61ffc425895f1a1632fc17f881d085a32b40b0817516ea1b0c36380ad0fee182455e821b05ce0f6c08c8016a31f230c5a545998912122c1bd844b0e2a23ec4b68ce31286342c87f8599101a1d4c3f2518d8d161a645e7518b8e2a44746e091898dc641c43a051838fba0b5a8b9c027004a377409e49b9918630823eccad31dda1b8c365844b11d63fac57089fd0912122c1bd8d631e8e42f41ce918322e208844ae80cb16b610b44e28f6905ae2d7c3ec8e6884db2edc8b98ad313be2b5c53e8acd1ada27e47068f39137e09b2299c5230ef509b6225837b073a121c617826d0dca066c8a3873c84db112c7a3822106f60e7485e86a504da1b2c371853284db121c6178b770912122c1bd844b223a258c0428ce3134226e44ec90ff228e1cf447e8e8d03e604dc42d835b04da0a828b9ceed1fd61b2c3718bb722e6277c79c8e0d0a65461e3328c828a672edc1bd8d63217a251c4bf844b073a032c6858b410912122c6418b77195a338c38a86650cd213e42918c710c2e45ec066804722fe14cc2b4517b990603845ed80b5015e1a3433b8c92a2e70dec8bd9173004e00946ee8d6322ef278c4c6813ca2e72ddc8bd8ae1089623ac3ff8eed0dc63fac244848b0d4a460c4f0894f22ee1c44734884b12be32fc8b98227103a20641828cad198a1fdc57987730f6e0a8c0238c70a30b45ac649517395c223f442589fd0ffe1224243848b0d4a0dec3fb82c722e610b28c1cae113fa3bb43718feb0912122c1bd844b1e8e42f48b882211a1625942168ce3139a1c5416b895f11f945ee8bb8b7716563bb4371844b11d63fac352917aa303148c331517f9e8e42f48bec22119fd45ee38889fd0912122c1bd916722ca342c85e82ff13b610b46f5817522f3190405b8676a2ef45b464951758a3a198a8b9cd0b12ca251c4da89d519c62a844cb8de910ae05d41ad881f000e08ac136829aa2e30dec85e839d128e02c48b7c99702e945b6243916b919e30ba8b4c0070016191a8b2cae114f226748b28ce2a2cf2b8453c89971322258c4cd871522cb37040f98740a2c7071439e516183e63de28afc50518e945761bd8ad3159a277c50989f90852109c10987e305ae017c113817501aa0e826b2d0bd05fe35944ed515b81ba0e828acc7150e2e2fe48abc6a50dbe3bb456989df14aa0dec2258df316ee2edc671899322a205d406e91558742194c8a9c221226d454631d80d50ca5453e69689ce9b631c7c6d8514d8bf619d28a5c71f1c1e37a28a4c81d103633fa8a3c711228b233c64951438dbe3bb456b8a7d159a35b456989df14aa1224245837b08963d1c88290bd1ac60e7411080d516ee2edc89f911d8e2a447289fc969227e338a8a0cc1310a2303a89fc95d09fe24fa89ec74b0e9224fa89dc711221144e68738d7d226f18e431d893ea26b086c17651339b9644c64608c94a25f372c8338adea25b042c49e512b937a0a6a894c04b053d449e31a8c9694b329647404e7993a239e2892c84f197d448e0b086c2a2430cb419b829a89ff18e427f8650a23f194427c8778a23b370439d511b81aa195288cc5090ecd445e4288c56a22b315486a87b510a2316a889c747191d444684190710e79443e44a889306aa4122886c6390ea6284a885c2e10fed) (ReplayFast.packedGroup 6 0x48247518ca0a10b1b4c8f3504b997e1d1c6564ea395be0dec31e8a490efa2edc5958ae11c1a19d42748ea307be3fb64668c2e9d472b84706863d0cea19dc5728a7d13be42f47518f230d9e342c4ce8a251f2e151431191d30e813e5e5728a7d15c2383404091609e471cf439d81c303e61884837425599422fe462e892b04aa32dc1bd8ae113be0f9471d90bd198a21447f6812d176e2cac5728a7d15be291c7538f431e4631c434492110d96412c39d825d1f2e42da7f6ccc5176e2ddc5958ae31e262b847068adf192618f433b8a49020204143a8874f23d624f41aa895d0c42226212acbf9194219243be88cb04a93c8e1f2864915ca29f45708f3913be011c31190c121ee1cec4b084f90d9628743348fed01963c8a12accc515c2277c1f290bd1c762edc5bb8b2b15ca29f470689bf15be0dec649863d0cee292433a8101020a13a48f5808306aa42141108255053547ae66283e5025a2edc5bb8b2b15ca29f457089df20964124367874112ba04bc8f5893ca3bb332c352864920722b84755837b17f22cac5bb8bb723fe31744958cc5241e30bc24383df21460f141e18cb704b64774904c8cb1925477657089df07be42f45728a7d15c63c4c0868ea323ba47c442b9208a41f40e45fc8c5d125633148ff8bdb0dde2b8c7898ae11d4e3d0c4678c93119a32dc428920f242631c4311853d11320a443c552138d2e4846331918109f23a6c656520f97b62edc5bb8b2b0d4a192457089df06f6483c63886230a7a2b844ef90bd15ca29f45718f131c1a3a8c8ee8741038619ea907c6970cca46040658f23195948363118eb1033e1d028eed10f23ba3f6e2e886ea9d472b9453e8ae113be0dec2248fdb1d460e728ffd03917f22b9453e8ae31e262b844ef8f4315be31744959211241a30bc85191fea41b33145fc86ef1eba1a944fd88cd196e214466283e5217a38ec0968bb716ee2ee4595864906f6483c9065211a07219243528bf907ca31744958ae113be42f471d812d0dde3d745728a7d15c63c4c56f89fb1d563d0c1bd8c93241e484465b88cd185e121c68f5211998a42f45db8b7717722cac1bd8851241b483488787ff11ee11146c184290b8245c2907ccc5025a2edc595807f03de412c3a086210dd548366628bb716ee2ee459586490916122482586eb0b8217342e88d83221e29c447b884f195a20a465f52018c3e201444951e782d61ac281cc41d240223f466591e72071482e0f086c6a413258c4d0520789d219d2902c1ab018a03da901c9010912122c1bd84491fb641741ce52018e22332c64991fb11fe31744958cc510a247fe4658cb6a3fb1c2c650871119261c146c98bdb07be1a348fb89db19f20f0c465825f196d47ee2438d92a3f3224c44c830506b147de3778f5d0cc6199436186c1019606ac062818d09e617541ce8095010e11142de8cf511ed3f6e1bd8fdaa3eb30744678c50a3e720a447b4fdb88923f6a8f8c1f320921d028f7d0e719c547b64678ba0a3d708841cf51e990521de271dc37b089238ea0a0c0a3013e02743a18141131629e28f3cc5d1256331442888cd196d47964958c5ca18f412486351e3889a23ac17f8426a3c3219450551df8916122467151dd8e7a1cec0f985cb20dd476e6e085fb0add476640e8ad0a1370e0484d51d79202122424588ed11d21cec88e844d0b9634328eac697230118b62e9862c971b2e3400a8019002e2a9a8e9c1c303e54746097873ca0db13b439e873b03e617ac4cd906d0eaa24f2836c6510e7a1cec2e4906c9a971b7c6a551cf8912122c1bd8c83194241445bb8bb70c6e1c2c7768ad3159a2b5c5098a111ada29f435786b111fa17dc3f084ed02d625244b18a3f1342168c0f985c30e7d4176841911d0e7a25a40cd905ca39b46a406691cb8e16447439d8ce31a1624fc2e186430d5d4726368870b1dda366c48051c78dbe3bb45668d6d1c3a24028a1d143190547160e480b702e946f6225837b073a032c8808bbf16fe2ccc77688eb0d961b8c7b486650cd2325c34c869509f22f7c63a80cd008e45fc31f8535237a42f44b289cd1e8e08841bd8429084e45c403f81cd23063d7a8e1c56f0a7a436c65d51c18c2e14e42b745698c2e14e42b451bf83a61c3c67149998d962efc5bf8b3306f63d1c85e839d0442259406589cd1ed219943348c970d321a5427c8bdf18ea0334023917f0c7e14d44cc91bb085a46f64fe8f391c1a15a439b8674a377072c8b8499986620b5c8c187df133228528dcc01714d546de03f82d6a3571a648c6908315ea25844a3897d132e46aa8d9c6a5185e2cac5bb8bb712c2251c4be8997119e46ac64951af874202c407051a7802e2af26c9d147185d3596880837b08963bb447586e31aca36344808ae115be2b944c589df13f629f46b18f47073a10a421382210162420c685896112ca46ba6c6c37b0e2236346c991b5234d364e5868d631b262c028d3c717089623ac6b28eed0dc644041bd91a7128e000401b8b4b132e0f140ba89e913f610a26c6c7111b1a46cc8dac8c1174146ce3889101234e46c64678b5ea2030dec2259100a35b1a941bd844b235a2b4c56689df13f235b46b18f47217a0e7421484271b9623fc480822101620ccc38b8175132a265c4be89cb01c20b5c3f18a13134a00145db8db8a35b1a941bd844b1dda23ac3718d65176e)) (q (ReplayFast.packedGroup 6 0x42da8acc4e90a89450e8a18c5aa1ab1c44836c8c118a136061bd83e518b6450c5708ae315ca29544ef8f1314fa42f471d8d63189e2e545a980db073e087c110822b1b0244e462a84f921aa1c5c38a8ce310b20d548368c4d228b188c44c506d96a62e543dd906d0ef5435606d83e513be358c5a98b9514aa0e7c6c084f90456315410f839d088a45146be86cb0eee47cc86a909918b1450e7518dcb11fe214445f88c11919394612a8e512286328c3859157917e32e4851830ca2a7284453a514787ca38ec85e8d0aa28709544948c530e16230c60e90a321b944ce3a090c121df07bc6864f978c0218ba728c25506f63e5c728913315c23aac4618c3107be0f0c12f88bf19713f6e4968c5e9ca33e5c12a837b1252249c377914311fe2b845718ae513be3aac7898a7d18b63f6c5e486990cca032c4618c1d07be0f0c1cf839d051a111472888949fb72e5458486a50c920dec20e83e51c7642f4877868b0d2a314462687110c463ac47ed8892a1df0f9409686ef0cca198c8fb80cb240a0e7c1ce86c7045611143048c5521de23da8a1c255124e24a488fcc5b21eb214486ec8bf18ad41b63ff910ea0730dec22391989f2f09547cb848706193e5e4948ea3918640a270ec69523010d4e7b492050d850c364618c3084db482c360425584aa2fe413683e507be30bc1868c8306a632848e791c886a71b7c7768ad714fa2b346b689f915a6277c52a844b06f60d4c48088ff0852109c6dd87170666455a1a9cbb716ee2cac1bd848b0912451c82e911d0742194c8a991de861b2fe412a88e504da0f7c1f2892f0896364c18690511dda2b4c5668ad713be27e46b6835296eb208c3b8430d97f2095413683df07ca364c324844b06f60c345708adf13be38346cb89fb1dda3fac3718b7523c646cc2144b7584aa2fe4136830d15be365c3248b74861b2fe412a88e504da0f7c1f28d93125e112c1868eed15a62b3456b89df13f20d4e53e89010912122c47e8bb716ee2ee4596837b20ba447439e83a123be25a410f8221044e08ac4e3899b195a07cc0c98195085a0b5c42d90f5196d0c3612a8bf904da0f7c61783e507ba1b2c4678c930dca1b8c6c989010912122c47e8649176e2ddc595844b06f6459c8b289df1e7238344bd8d0b044e0e848bd919084db2fe4225837b04da450c64191c70dbe3bb456689f91ada10a421388ff061a2402136cbb716ee2cac5fc844b06f609b465090510e164724776848b09122b4c5668ad713be28446b68a7d1aae0e7485e8221239a4172186c33322b109b6324826d2202192413691ac84ab40e412a8bf919960d4c1ee83df07ca30bc62e892b228e3314641830d18ba2ddc5958ae514fa2b7c5238ae114aa0dec70e8ca10c6e1b3452490850d5e1ac48a8816f20d9387665b8b7717722cb45958ae11c1a2b7c4678c930c6a19d452490990a7a1d1465f8c71195a420441486cb23e6360c29085b112831de457987fa861b320c5db8b7716562fe45728a7d15be291c1bd8941194218dc3668a49210a1abc3588eb10b2e05c40b78c71061a437465f8cad10521fec3d28e0395e61dca4a0c77d0d4a232c6498c8315c229544a086e101ba3a024a0cbdb19062edc5bb8b2b17f22b9453e8adf13f62b8470689df06f6324c31a86752212292427480fd1c063e5c4c991c51c3a111c113842d07420b2c4a04e1da1ce3c8a701c5630c46015434e8e030e810d4e12a903919062edc5bb8b2b19962fe45728a7d15be291c57089df14aa0dec8828ea31c3a328431b86cd06a6292435786b10b2e05c40b7830d21ba32fc65688290ff62bcc88f4ea3a07209545fc8ccb19062b84751871119262edc5bb8b2b22d6419e38a871713be441485e8eab14aa0dec24383c304ae096c67190e722a244fa751cbf919061a9462e892b198a3a8c65b90a3185e233c649837b15c2277c8829161217a2edc5bb8b2b15ca29f456f89fb1c1a18d433a910920ce42642a08f23195a32fc36586dd21ce47cc4ae91df088a26448e28428a2c32edc5bb8b2b15ca29f457089df14aa036c1ce839f088a08ac6c08cad228a35f484c86cb23e632fa8a2d0df0c96188439d4ea397f2320c62e892b198a2b844ef910506f63a8c6418bf915c2277c88290bd176e2cac5728a7d1d560dec8a28c711d62188c8738741133a07cc24581c3078a3fb28a2c77d15c2277c88290bd176e2ddc5958adf06f6158c4658c930c6a419c85bcae11c1a2b7c31a86752102292487384e91f2f26745128f970a893a8e5db8b7716562b8c7898ae113be295406d839f043e08ac6568d8109f21ddc3bc87a50ffe20a463890d1197d360632c86550dba437a12ad03915c23ce44ef837b083a0954382870b0e222fe46658ca1192647ec3778c5d23fa1b0c495812d07ca481466291f70cd21a2427c8c7119f7188c87b4255a0722b8c7898ae113be0dec8ee8bf919962cb45dc8ca104aa2f6c7518cb7214630bc62e892b198a33ec42882f7088e089c1ab8f7b0742226444a80cb0c4620546388cad0d2e360267dcbb716ee2cac6658ae31e262b7c52389fb198a214485b90991492421467d8cbf0e8a1d443a786cb0d9e32b44ae896523e624f45508821088a05c4887848b085142de31e914499f72b9453e8adf148e2b8452490850d6242dc3a8874f02e205bc67d873e9d47479412a8bf9198a) (ReplayFast.packedGroup 6 0x320214cc6d91b32121c8c78d6515ae29f45668d6d11fa2b4c4ef848909160a6481c905d090e1b7c6108c8110a2233463e42999aca2b5c53e87d9159a35b447e837b08962b4c4ef8b571e7229546c68f2f1ef2018406e83a105320884115909d0cae44748ef465794aa286c89b8a1321c2195a84ed1db0ca644dc8ef4f7986f6112c4ef8b570912122c8c58efb0e793cbe24389b89b1b1b946c64d999aca2b5c53e87d9159a35b456989df090e42f48c78d988fb32e7436f87d89b33112c1bd89df073a2d5c90188fd0912122c82e8d8d8dc61b7c847885719013596244848b08963bb47f588eb0dc61b7c5888b9d16b6320440c908f128e215c4d088fd15ca29f48f846d98912122c225837b07ca46a46b28ad3159a2b5c4ef89f9142235b453e8b571aae0e7485e88fd0442036c0668b9d16b63204746885723be423c87f86d9239535961bd83e5235212242258eed11d61b8c36f86d116222e745ad8c8110062064847896510ae273447e8ae115be277c4fd8d572376450a002cd81089609541bd8649000a363438587170e223a8c6cc8f2f220235945698acd13be27e41ce909d08513cbe1ef91f49b331c2c32483e51aca0dec1f291a90e16112c56989df16ae2e545a98db89b1b192475191c912022b7c6cb91611ac9272e432853b1e5e37a24c4c5230ccd166631f8674852f315c7d98c58800b09546c08005052e15ae4609054852f1c4438b870b125a112c1bd85991ef215ac14b83df1b1a44045698acd13be3aac4fc839d078a10a405881111b32471214bc7110e2a1c5c385844b06f626244e582971dda2b4c56689df13f235b4214842711fe2164427808512c627344cb90a302ea017c0cb82d704420e82851c007016240e416b42978e224634225837b0d961cdc33280cb22ae23fc5708ae313be3c4c1ce83a1052e22627bcc4870e222304728c8c3184537de1ab881911292d5e01380290741272e8d88b4a931347b45c745998e2e1c2c496844b06f60f948d4856b0b3236345698acd13be27e41ce8d57217a10a421380cd044205d44cb89cb1ada23fc42c884f05ad16661f2837b2352112c24389891dda2b4c56a8acd13be3c4c54f89f91ac60e746ab90bd019a08848c788fb09121c5c38590490b322c660508898931323ec1bd83e5235204b438887150e0a112c36586e30e721cdc4c48b19167e0d4c5af4b3fa3be423c8a3835710322784789889696330d4c5d04ae9819a08842cc456b8e2200d64608c90800b3604225825506f6107400280350ad62ba45708adf15ca3aac6cb89fb14fa3bb47f58add0dc61b4440c8b19174a25744c88b3f08524714461916518492cfe37186d1174a2c64685899d16c6122c24491f0966f383433e4ae98ad623f44289003226209523ecc0a3013e1cfa2b5c2551b0200144968c9f2392121c8334035925a112c1bd83e5235200d42b58ae115be277c7068d97073a358c77680cb019a1b2c37186d11ed22d8c5d28b6522fe18fc9038a128ad71924480900311fa3a3442b918f0912122c1bd83e5235215ac4c589df22e642f482487d90da227fe7768ecd0e751f665d289fe8ad72b4c3ec828f8da23bb201ac37b07ca46a42258b73164e2ecc64f86d123923bb4245848915a62b3456b89df142235b453e839d1aae42f406682212395001612a892d0c9236042258e5121462b8456f8ae315ca277c79c8e0d1d4e365c4fd8f1314fa3bb47f588eb0d961b8c8bd881910220a3c01d8ae9166e001401a8b3f16ce258434c9181143a2d5c28886230ad50a3e22588eb10323bb437186cb1fd61a94324837b1bee359421483df2356199406583a100520a3c14b8221226221443c5878711321d3c051861b0c462584513894322f2150a6fbc44b11d6206477686cb0dc63fac1bd848b090e12247bc918d1bee199482480cb073a0e8414b91909ef31224243848b08960dec7bc866501960e741d08029052e41248c8d1571131412605190489ef31a648418f7915ea342a8bdc37b17b21a6433280cb073a0f7c83351679bd628aa851d00311fa24b4851915790a244c28a1c42d04420b5a898c8bf118630a2728c6a504aa24b43248d8108960dec1f291a91ca22b8456f8ae513be365c4fd8a7d1aae358c1ce90bd1dda359447582210196033436586e3091612247b4908322e2257421689c523060b5c524880316e6324431f917ea16723045af4e5184aa360449686a51ca1428e8019067918630b2728c8fd2006240432488c3185a2c045c78b4b1d1a215c4ff89df0fb127fe1f28d57044242f4225837b073a122424591a923be41248a390ff0dc642cc4ff47d98912122c1bd83e52352112c53c8ad321063bb447589690fb21b8c40c89e312ba26348b94d8184aa36045fd892917cd360612a8e511b02321462f8b2f17762dec8518ae122ae230c61883df20cd43ee31a8674a1ab188c4288892a147428c3889130a14724b4663900311fa30c442890fa9b0324a44938d812286316c62790d5214545961ef83c4a1473a8c851916187be44be4618c1ca1eb28942a150b7823a1a4c0ae50a396a62e545848ae514fa2b8c7898adf13f62b844ef837b217a441487a90a3189a188c75887411132224c36590e706aa1ffc8cb88f70382111421450a395c2277c88290bd16a62e54584837b0ac6230c60e90a318ae232c6288635225e)))) (q (q (q (ReplayFast.packedGroup 6 0x188c5a3920d1d621d0468588e7232e02040e08b251f0a44c285bd15518250a565e1869317162d1c39d87410d961b9436f81eb1df6301c85b81c317fe198c1c083c5079613e414a8570a1df188c758861d0e821b948775147859630648a38d808a23188c02390f71d6215bc26e86e50dbe144450e8960a2bf0d5c44d515d94f23cdc30e895c89d3113414ec81911d508ce5c58b4715fa451c4808ae115c63d0c4df8eab1d4e3c4c8aa8df711862ffc1c088bf181e3e8c12f8ebd0f161e1c82983cb09d20f8c4608c09021a042c2a08945127e26c44ac8ce30466012c1aa829ca2af383452a9109025e3a0275ecdcf10223af46a6515590a222fc6075147890e230c5ff514391fa2b84572910194aa383453e8e8123a2442287fcecd11d14386150829f06020d6a86fc7b71075431e40788eaa17b0b2c60b8d811252300a81cc25f20a53e8e3a882590f0d380e41487a51c061fda7d0c6631ef313cc6dcc5d50a5136061658c1499f71b0c902866893431e9441d42cb800a2ff46dc8ccd05960f7c39cc8c318650b2e5fe8ccd059632c45aa8cfa8597333422582cb13c2276c4f189e5146227e44c68a7d15b23bb47f588eb0d961b7c64387ff17822cd439c8bdf0d323e8c33180e701e214742928abb00ea08f44ccc8d30ee51ce636f844b17fa0dec4cc8e1f0d961b7c6438e1d18ea2ff4023812d18c226844968739199204fc3398fa093331b2c36f8c87133233ee6648b43925a31824d0c6df190e1ffc37186cb177e2ccc630892d19922064401894712ca26844e68b4317be1a647d186632302039c28e8c751576188c100874103e601fc0e282d7084d2d0e4cc88df16861dc24cccb430cc50b2e6668999190e1b7c7768ad714fa2b4c1bd844b17fa0b2c8828d57043e2efc5bf8b3319f63de46308d811fbf24b46644f7994aa0dec1ce80d5220a2efc5bf8b330ca2284c27c84e30eee45fc3dd915e99f72ff436f8eed15a6295488290bd08960dec56b8a7d1c1a3aac1658bbf166631844968cc919f63c8c8848c96933340e45fe8ccd08960dec1ce80cb1ef201546308ccd1aae087c225837b073a032c7bc8c750c9224b46648623218e1a6470f8bdf0e0e1c4c387804713323bb45698f391686470a4ccc37b1fbe112c1ce80cb1ef231d45df8b7f16661b2c3718669228e2d0c6718a2d14660d546cb8ab71cc626648de50c79f46199c7768ad315ae3ce453e8b430e862f7c0f5840f02bd40e65fe903918c1428e8d28eeca073333449690391991427653e873ea0733334225837b073a032c7bc8c750c4619245df8b7f166627fc36586e30dca3e8c34c8e1f0cd22f7c5a180cd145645fc6f58be29f471b2c3324f798d2a26226dcc005199e36e4797c92918c13a8e29e85669c63256c4b04ddba2ce159a6dcc0051999366639d81c70e85363631085cf1125360611090df21b218844cd8743038e07ca6b2c6370ca134a60b0842c99f72f7c5df8b7f16663ac4791873d0e7631d40f586210d22251c4d081f3038a0f1461983f5023a0564065839f21be194a5f1c5350b312d5e3448662968713e42918cfb18e91f6610f8d2886671bbc33242998dde4602109c213230509560c686c28283205c449400584aa0dec6c088e5089600145c38b4305322fac36f8eed15a62b3452a89f91ada05048e48429084e24046dd88ff039a0ccc3828ce313262fbc0b08beb0d861b242eb8703032645440ba4299800a360412a82990fb22fdc4968be695f3175436347d9a3921f646e588c117d926e66cb89e88fb32fbc57c8b8708960dec5708adf13be365c4fd8eed1fd623ac214842723c61b2c37187ff100620440b082c712c2251c4b28bf5135e265c4e687f70d861b1c30587d902ea001c058823107411f660df807f0e6a0b5c7b4820523410a6612a80050283121c4618be2800b3604225825506f6001414c91c9028224b462786df1dda2b4c5668eab13f235b421489011b7623fc0e68d65172a2d5a0a0d1c908960dec0a087d90e2e1c5438889b90dbe3bb45698acd1d5635b447f8d65236a2d5a6b2c03700720f2c8c74b5786f62b344fc8427066610a456989df16ae02144b18ce3139a265c8ae863b226e05d4110915a9373472463c89b907be44047d147d988960dec4808ae115be2b944ef8d9713f629f45ab8eed1fd623ac214842723c61f6437186df1a961ffc1638961190225f4401881118fe31ec68187fb0b62195c10f91ae8caf1dcc3bc87bb0a4d05068e4844b06f6195c48081410dbe0b2c574cddb1dd905061f2814106f646a48e48b1116b636e232bc3e502820dec8d4844b15c22b7c4ef8d9713f62d5c1658d57217a3bb44758429084e320411086e3100625948b889cd236d0a6614c8ea285970f947184299890e24b414c865715d226e459f918f05952cfe4618b8e8597121c385906706f6112c7768ad313be2d5c56689f914aa1c54244848b23be25b44c98b3f01aa03740ba842d1aca0b2c89b89431426138c3284d6586f63bb4225848b01ba1c54244896313422b4c4ef8b5715ae29f48634b3f96ae4552574c6df1371195e225837b07ca050432b8b5b0dbe036c77686d99bb60e720a0cb9d0dbe036c0a0465786f60f948d4870b0896195c7768ad315aa2b344ef8a9f13f22d5c6ab839d217a2ba232bc37b07ca46a447d87150dc61b7c39b8b11167e) (ReplayFast.packedGroup 6 0x12340198a5114ea41743294033806600c46f58e3321b62c8a017cb2d081e003c017802d02b6057c0fb88c10255192e1e38cf914e901b6008800f002600c45838b2d1f4a2a9c9308b3516060de43258a89151634844a889e515aa2bec53583df04560e7c06d8af700da2c3c28486df1d262ca64608ac695f7004c008800f081a278c01088111ca9192e008800f002600c45838b2d1f4a2a9c9308b351606192c57b840f00da2c3c2848b2915f6278c01088110ebe22d436f8f50965314241bc8af115da008c1ef822b1a9e2ca4538874b0e92037406a914880db004c008800f0d3624b4010806d077e489a325cb030022003c0098031160e2cb47d28aa724c22cd432588bf16452ca61158d788c970efc594864b15f610344f1c7c32465192e3a280db07c20de4115825f1c2a0e7c40e881b13c2276c4f189df1a5a33e44e88a7d0f0e0f0c3258865246d49ce4308968a4e3123c1e281d1120149be40d8a710b9a23a2936c0b102e50a76228829c8207123c08183c4a4d71c2c48086b10902058421e526988ae251c5034b07960e004c008800f15792c1e007801100262c1c933c929157d49763a28f5ea47f1b9c4744b07a4c22cd45838b03090e004c008800f24ba2a9c91f8eed159a35b46e58ac711822cb2260c3af09820ec2932c4df0b41498e4f883c6a4c30044007801312462af28b1c71322c5497e086867688ab251c5038454a4bb00bc01883af099a0ec292dc72b0d8149660c486c2a4af126c92ac45f0875494e22c843aa4a321343a68d8e9fc3122c7f0524f9f562262926c1a503423a02925c84b12053c0e38f8f02a49309dc1b1834ea48f1c1c7585215a42a1b0a922c275093a0f6a921c7f1087d48de5788aed004623ec19c8f37246e1cf2920c2e90fed48fe0098011001e1b2c36f8f5d158948f63778668a477365c3ac88e88c9722d45788aed00461b9c374864b0ebe1d8c40e82231c951d666b98a490eb2194291cc39f0eba196291bc1c51a1948ce0168031246548d60f381e1087d48ce1b782c4a46343644d6822ea45f1d243a5893c9af314246a7839f116a35e2916c6df1dd948ae3a4874b19fd2d465a8839ca4532b4c47552278f5e2c8a747c63501b63a3c74c4f098c6a3c22912cdc71d6101b6019802d00da3e5e2c88f970b29488e529873ca443246c55f50ffa1fe3ac290fc789020a431290ec50b0a0633fa90dc9d11599486631a8e991a3235f290bc74d1e3d485630486c69cef08b473b5213905a20ac03a52118812483e07983aca41719e4904cf1d0f11481e29f854119c9480e23a847700e947fe0c186c6a3fb13c42b051fb8c7a284a8fbc70f208547d60d78440a3e30c5422051ed887a0c4c22151eb86f21d1470a825f1502354c67c8787078e124e1e181cf0925479e197820b05a93fbe21e8441068a3fba8eec2450ee5476e5418aaea2b71d1c8ad8f06a3a73d0c4ef876123a322dc1cd51cf8b8a14328e6d15b0ebd472e122882d10560eac1d781b700e9403e3a5837d142533f61128cfc9e7f114475ec81d11d52cfe3a5837d14910efe408874510a23af447e83bf0f0a3cfc7538ab10e6e224a1dfc8511d7a23fc8e588fd0e8a204401d900f0bf2473c5588aaf1e863a9c6cb8d4d0ebe377c6e788e911d613742e681a5060e473459f8a250a8619bc1df4b3f8b9a080c50d893f0a1a18ec1dfca13176e0efc59f51cd807647328e7c8511d7a23f42fc900f007623fc8e581d30e8a204458c8893129228a48e7875f1a422b5439b88e8a39f17e426e87110a853af6428874510222b8456f8ae31e863a9c6cb8f131a9a1d7c6ef8dcf1d7a23a44758b19112a0c1c2e68329034a3422807c8510e8a20448e788fd15c22b8c7a18f13201e1d7a8e7c53d239e2e844608bb6a39f21444088e65007621443a2881115622abc5568f431b2e35b46a6875f1bbe23a447588ff060e141c0d291cb239b342c8e151cb90a2204419a832b1b9e2a3444a51c7880237c2092c1dd0249470e2fc91bd83a6338a8ddc3c5066a0f1a8dbc63f0a6a19e21fdc27907f60b028dac0cd06fe0e726d2c6650cce06ec6d24d47a08a351a8d9c7bf009e1642683c74d1a0d46c63b5876d0bcd46be28f8b56a35b005c00c803ea35718fc49f4efd8a4a3bf28d4c6370d61468610282fb05ad466617d82309e07215c29c8f02a323082411851779c1a19e257ac027004a2c346b1917715e9463e3a78a12a3172044449518395c238348844ad9959a28443574a0194022b628bfc951142945ee2bb84f10a5145ce7538e0d168d3c1e1158f069af335e432a517191fa3a344288cb2a2cf390c8b2cde71d19458606586548843108447f515b9a42273a8aac22b053d2c660518b18a28f216447f4d9f907a367a85ec03b006e19e285bc96912ae012a151c2a3053e0ca41ad4d818e9a29225f0c06514892e2e1bd844922b50b2e285881314e108ce1658d81046624b46014b478a7a2c963c288b50ce908ce6c082cb183208cc38888c11811239e274851112ba1b8c40b88e88a231b9414ac44f11d908ce85e88e5126a0b2c6098d8118322e2c57e8be10466158c3118055228e24045708adf15c62b947558f391c1a365c4fd8f1314fa13a485b889911260d5440b88110a222f0c20788e718122e2c5a38afd0e760a5437280811a16465a473cafd1716205c408851106aa)) (q (ReplayFast.packedGroup 6 0x292452f535b88be23da9acc86726af23fc19a93469d7b113475e535589f21d7a9a5d34b17714d4e200920e9b17362c1e35351803a03da9a5cb97117e4d2c5d7534f9d52240a7e9cfd30ca14d2e9a5934d92522ef29a5cb97077e399a9a4ced511fd3c6638886350dbe3c628cac71523294d1e3a28786a68b1c2c47e534390121d1c7278761088a087c1d55341902a257299fc8d90cc54cf605480a5058a085c1614a4d858a0b0c10b824e80cf021c0338a4d00360bac0c64a4d811201a4526818b05d94cee27a855aa6730a2415d53378c7a1c647194b598a3a2d6299ac01b03194cce4809331839e19da997c6e911d94cb637385050ca1029e46088c3014d0ade3b88779056e1f3a995c6af11d2165c3ff87f4a653230c25e4f179e2e1eec5cd532790b24002992c1050e4219da8a6c5fd229936c66f58d6d1b614c8e11f83b0a643219c47f4f178f461c4478b531f95c22b7c52a8d9725d6194270bc4f91c2d4c7610f829ea63703e41d845ef8bde17f44495319843e353298bc5b90d814c560f7873ca627062c220531190121d82987c81b11d12f865f08624a61b290c3124ce1902233827a7c6df10063d3a985c6d511d14c267538784a60f1c444a653058dbe3bda981c18b0d8d4c067ba86df155e365c77b52ff8c46142444991db0ebd4bf636f850919c14bee53e8eb0a5f32a0c52f52f795be4bd66cb8fc0a5e718f48398f6e814f029c052808725d94bc6246885912050cee246885906aa096c19d52ef89f21dc2976c15f02ba030c09552eb89f2385c47452e98d822e9a973c0f30cc94b963b188b7073d4b8e2c991fd0b294b86415851b0fea183c27b52df892a4b740d58ceea5bb0fac1d652ab8f4e4aaa96dc47319e94b66232843aa5af20043f24b4991722d226dcccdd1b714b5660d8c4b1e6a310a969c1b91c46007407c52d185d61fea964c3af075606dc96452cf87564b36230846300e94b2e1d783ab0ee61ddc0db85e325930c8403a52c785d210ec1a687f6a28f0cac8a352c591d223b440b844f12b94b0e21e844303760c4c03a521f9aa637ac59286750cf6219445a863f0c82487a592cd531bd62c92960c4070812014295fc45d030606f295eca1715c94aee1a684bf012a222295cc68b0cc54ade2f281bb00e9434e32190d2a56b06a40c752b3948e1abc8d489010bee072c05881970672258c4b68ce3132e250c89e8173070e2922958c6690ede0ec2957c81b1cb928262258451092228244ae52ad8c3a1cec39e8617033a34325c8cb91002e005400c8ac0a5571eb442452a9805600a43b352a780ca2a8c40f52a5970a005c00c801514fd49761bc925ca547188436e927e9a8f160c711459989ba1662007c00f1a8d480e0079202a35b003c8d64d9f801e367a909c00f2425472e00791ca9b4b003c6d25103801e440a81ec00f207940de0079036a09b003c826408f801e023a6dbc00f1b6d40d60079034967b003c59e408d801e023201fc00f007d024600780908083003c0204043801e010a7bdc00f1ef5210e00788429387003c4e14ff5801e3fd27b9c00f1ee520e600788389b07003c6c14d13801e344a69fc00f1a7d34560078d1480eb003c03a4d0f801e343a67ac00f19e934460078d10a5430de44e851eb87be47aa94fc5e30a514a764268f20a5371c6447e52998d2e03da94bc5d50b750dd618c8374a52b06b40c6529385ea0c8a948c1b90dfa198432e858ca51f0c44176528d86220ec2945c1af031d46f62f791bca5130eb41d8840704954a1e9418ac2a50b188c7bf528392522af2940c4c71b5549fe388873aa4fb142c2818cfc80270cd40094ad19a9a2b4493e512184ba44843c3527d844633fa93dc22506fa0e7a93cc3f307b504ee083813a95d32ba46ab527790fa490293ac7191d19499e29e92618c7a1c1c33a456d808e15b291bc8f9046548ce1df8020a44f383489d4af185060d2c57851c189b222bc497505d8c7a41728bec85b11fd452627e87490ec5436e48f8232a0bb1c6433b456d8a6e15b27b7c71912013d7631e87070ced3a5e36f8e9287f71ec41fd4d798d822cb630887f4838f07140e38900801f2cb4461800e966b0fc41d74b2983a63802591c3ed075d2c7e1c2863b14912c5e3a185ef0c492c3e0839108961711941d84b078daa23b2581c6370daa194a007c00f16152bee341858c95ef17e43c24af186861fda576c34d09792a9e17484ad0885278e113917c91bf1c7c29c86748c97213c47f425783ae04aa011c5031285004e49f91c280231c1c74c400f802600440078b2d0046499a017c6371c6a1c6474b40238022003c0098b07165a2c0c9308b35005e2b140118f5c8063297c7068d97148e2b84016c8ed088a49aa011c011001e004c0188fa5154e3dbc34c8a7f07c21a2c58b8711020e1a5458783790d96237c0168a6b004629e45698ae10c3a44744768dcb1cd2114491b4023808e1c440838af115da008c4c58eab1e72383409e8103078e46ec8e08677236e02d412b8ce4805b00b40098011001e00c420689e305820084129864b1d6101b612f80338a7a3f42017c011001e004c0188b07165a3e94553802f14fe2c0c9308b350dbe2ca43889218805f01b458f8011001e004c0188b07165a3e945539261166a2c0c1bc8aed004604b436f802f0d361a4c5878b170c6a1c448408fe31b96) (ReplayFast.packedGroup 6 0x240c9eccea9268d4d3e428934f1b9d4f5e37686c6a7ab1fec3fa834705d94f4e0338017002a006453453d1868a0bb29e7c1b907594f2649689231826306445f8c0f10a2230460493c9180a1f1c4948e69182e0efc60693cd00d6301a9e6c0670a4646043b8877716d2179418f8074a793248c60c892d182614f442893c90f0a248c60c892d18264f2e6968ae310a239a29e4c923183224b460993c7916a4f163888f04a78714f47e193c19e3a19ea4b3c60709ea16ea0b4c01f0b6a0bba069cd0b127e034c0b48966a4fb077493e53bf900630429dec1e727714eee3a38e4f10120ff44318761255e06941838d0b0e2e338a9dcc1df0d854ede0c18440a76b216c60850778f8a41da708c6351c214ece4a289b0a4db1ad435781cd24d94ec61299346a75f078c0644be18dbe1c4474e863515c22b7c5728a551c1a365c53e8e931d0219d447488ed24fe142c0d08541103a2f829d6c4111ffd18b62ff862ca7572b7c67653a9890e0e041e553a7916a3d429d2c11301194e8e76988e8a7430efc609539f817a05ca9ced1570e794e6e16387e6a73309cc1605397890e4e565248adf12094e4e76983fca7230c7421d538f8a7a4e3642d8e04955335b4508890111fa1abc19c85f71551405e3a39016a71713c471053898a7a38129c3cc0107022ffa9c0c5d70b794d36383873aa697315c62d8c55189e31443a2933b8dbe2044977c63525d3486c47452e183c612d296bc6c90d8206bc0c6528f80de1c0a93ec0c703193c362848f0ca35b019c00a91aca48b1d143af5237822e03ec0af52078c72089468051eba3861b2436081af239f177438151c38bfe174c31751bd9aaa1b2436081af0bc21c0a8cbc1fd03fe06c4027815aa26b06dc23f4ddb8c6a14f428486231bb638ca881c067002e006400a8abea19f1584862c5910b26176c2965079809e0b1283bc04f058541ae1a58aeb80ce2baa834cd4b11d140ce45a9076a03318d48344f73902247aa7aac38b1ea93d661459236800b0e2c0024e8f86f23a3a73bc7d320312a4e1f08a92910f202c73b488580ce06ac03a46ff910a025c44346fb8df601c437f4f23a1063c8a504c45314113d5614582329e6300a493e4f178076481a002c8f900093bf601c90c49df7169c9704e8f87c23a3a778c09f1df53b9659090ce9d6f1d1c96b4e71906a3bf2722c4e520d513b627690789b8b18448194bbd8e9a39c25dcc0a323792ed601d91c297630fcc9224baf89be473a109c2ff04252eae1a191349747181c99d4b9f84324a3a092c0c7024918062c886010b292e6e0338017002a00645394b9780ce005c00a8019158509e65fc8279196d2e1607380c8964b019c6e24aeb802e440a055cc85199e44ec64a406780ce2ee2052c70f0ce9022e291866880cf4d2c5d5806717361eec4608ba3172e24a45de808b14a237ac798934b1756019c5cd8f55173e23045d186350f7602ac05286750a62164c34d8e45170904ce1c083c6814f121c829409b888a032c1d6408b814e1ffc0338b9b26962eac3b8808b0a462e7a045d34b1756029c36f87ff01134bbc7494087803608fc7b9406780ce2e5a035c6df0c6a4c7a034c7110a7a159c5928a2a80cf01a40358bb900ce4e0478b8929108d019e5dc892d17722ed40338bb1269a200c053406781362ee4778808700d6158c293808b01123d64445813326962eac04588c10fee2bac7728066810f3adc7788bb902661ffc9c08f17176a2ec431188bf010e2eba75bc09b1de22ee4044808b125a24a45da8bbd014e200c5d88cdd1cff22fc4454e738a22423a5e0c70b0da21cea5c4cd731d250d5671686c08137026c5dc40878e9a2ed44268089010e022c5e08893155e2ab44b58d6d0fca3a342cb87050e164ba204dc06900d64d2c5d5809b0ee24e041aa4b3995e610ea577c623109a3b6c7e1409ba6962eac75b8ba317721ed43de87a3176a2e245d7809b1cfd0d5678b8e73108d026e29e86231672026c577871110a22c9453a8aad145648343a08899112615bc2b3835506ae173c02382931a161e2c8cb8d2d038a2b8c4814f17a6962eac3ff88291e2d4e16388867b1ab6372a9c1c01b01ed4e069a58bab0ffe20cc78b51ef90aa47ba78bc0a71779399e00e818c814f2ee45cb8e671d6e2e8c0538b9f0c6a1b7c9a58bab117e22f45d78bc110a23c5c9bfd31f1cd14406569910115ad3d3636f8f4ca67b1dfc7344e8792121b025a8c44b16a102a606d83e10739029e9a58bab1772029c04487bd1eb202a40528e8705864cf44618288a6fb1c546f4537b81e64ae620283aea4c7112c47550f7848a3f261ff83aa9eb322fc5dc40a7814e2ee2742c30706060a6a741cb491d31029e5c48e85014e22fc5d740a78d162e8c9a58bab1eaa2e6c0538b85008e14f47418bb50c463f247ac4ef5a4c62a5a742cb89117e2ebc742934b17563d545cd80a7170a011c09986231eb23ce487b856f09f23bd495c8ba29eb3188c5588f591125029e34c8b97081e029a97ec74525f94de610c824aa6ef119447b4d599ab216329bac6970cc94dce17587f69fa735cc5418fd2a6e3006c07d536f880a1a5c0798ffea6db15048fb534b972e4d2c7788bc0a6d70de41e35369948e1aba9b3c37915a63aac1e353658a121b7c670536384d626cc9b0c9d306b1019e03386c2a6bf1d2c1018760a6bb))) (q (q (ReplayFast.packedGroup 6 0x40be24094a5298e24045708ae31c1a3c4c33b8675299e1254a508107205e2f5aa67cc57299b14f462654cb996a14f463754c798ea3324661929d19755316363843711860a1c10e54c3998e333c64a8cc1195e20043af94859bce39ba74fce9f19521d346535125843a0f541434f5ba98e325a3c8cf5b012a44943b68791242a148c29284370866060c10e80750f2a5054a42832306d21f3a3c8d1250eda3d6c3c887230c125314a6186c6a98b1b1c3ca843704391e46892876d1eb652a43c887a5298953266658f4f9e9e3312a63ce97190d3d3e65f8f4f1905531636194c391a210dc1ea821c8f2352a43b68f5b003e149c3cb85d525a21b1437f84370f220872a54c76d012e007c46786c10d86232c2d484370a4e08743df8286a24b3d6c90a8437086652a42d4818300ea530c2db88f709f24492a51c711294553066648c910e225302892d125199552b63888c92a24b2df46628481224a52e4a5694a2a987025c04a88cb119e1f2c25e8235297b0da419154a9a952485421988f7030610dc7ad848109f24b4436087050e4652f428f8075295e12043828b7d29822df43828481224b449410f94b90ece32b2892c32306a252e480d890115c63c4c8928894a983332465e8cab0e8e52fe4808de70ebd52f63e487d104e6087410f8ccb198a52e45be901b29461d9c6548c692977213c56d54b9950235b465f864b199952a67ad801f09f214b46aa852b00e652a2a5bc8f708be24daa56c711203552a696886c10d8e1c8c21b8433295223dc38294af0e0a52ac24094ad11a2125462b8c55077e3332a59c3ab0762101407c54ad99922ecc65a8cab164e32445f08900a9531c1424087b3296209449bb8cc5295a52aca5494b3296b18d464954b38dbe1942a58c795043952be66394ad999e33048b38caea95731ec6438c7f22ce3202a54ca5114ae35b469089012035528e6458c911c86323a7adc729294622f47ad54a79aaa1b02a52cc7719223d3c64754a3a94616a4a0654a38d8a10cc47b54a1983e30b46158f751851527e1bc92508f2f1db400f85270baa176c3628613086e15743cb821ca93b27a46178bdb1526324aa4dc8e929331b7c62754978bb6149aa4ac183036e1102a49c49b172d52460c188c10d861c9ca47c015234d48ce9198a6ea91b17943fa548b80ea16c481a54898fee20947fa9487a59a4edaa42c3490979520e0ee80c7025552064008747239951fe65c86d5193511f6038807308f951f649f947b890612146715479848a51de1ff83b290bf097442f8786a897005ca25547586de1eb416152079a9e454432c92070ca13a0e52f89e91d0551ce90a8e2d0d8d51c6289858f0ba613daa37c075285a50caa36c237273151ae2f0942ca8d30e244e854678f4e08e469e54658d1a4b9aa31c241076551862b780450575517e0cd8ef0a11703cc9f9416b82d6422aa2ecd550b1d516e2259263140210a26e6c1611b9951663668d7ca8af112c7ce40f78cce2da407b545586c60aeaa29c5b90fe9155e2ab8042a8a329f43a0544f892a10f2a26c5970d5d512e00a8019157551264d78960a88f16e49ea5445a73610eaa21c019002a005c563544189b6168aa1fc5e500e950f618b8372a87708fc1d751b1875e0eb459891b1285950e612392c90ef150de2a786869b93372439f5269a4323ad474786df0dc21b741169268a86b18d47af527390c649ca790c85b1e4150ce07783aca8631b5435a542f915e229c191542d88da11ac03a4ff38d861b040c185b100e93bfe7558a130e9e3bfa6b7c4671fe52d066b78b40a85710bc21583870712113c2268cfea85308e43bb542790b6253472f542590a2508e4968c90a84308dc1d5541f92523252a0ec7ff1cc9506e7588c64a83301442c6541785ce005aa0ac27f04e21f3aa09c44103be063aa08c6d124d5503e22e845b00e9503647b940b88d2119c03a54098b363432773c7471c9e202477354078a7a1c64633540595be500e4fd8f84a80310dc9e853ff90de21c400a53fd81ce4dd296dc6cd1941019e03392daa56f019c95b52c180ce4b02961c06725854b2603392c8a59f019c96752cb80ce4b2a007c067001d480e03392029b3f019c6cf521380ce484a8e5c067239536960338da4a07b019c81e503780ce40da826c067209940d60339034802f019c00b401580ce005200cc06700313dee0338f7a9087019c42149c380ce270a7fac0671fe920e603388389b07019c6c14d1380ce344a6a4c0671a9134fe0338d3e80a3019c028405380ce014a03ac06700e9343e0338d0e99eb019c67a4d1180ce34429fdc30b08a94a2e220843b03be4a2a9fcc6390c76339a9fbc7ab10e615443cf53f580ce1bc43768074a7e71a3433353f181e64fbe0da8664a7db0fbc23dc0f308f505964b0816512d94c463a39310a7d70c7412753e9863e0ec28d3c0670032469a7b3c0670e521cac7b3484780ce3dec42353e780ce09148ee87770bc64b229f2cd5319f2393445b83c6a59b019c966447b80ce483c1d7800f063a06ec23d53e381de4f8620083aca7bf019c67a87f6a373019c2348467086601d468985b10d893fde03380192371280e0f38ff68bf70f7c12f874504561d8c5408a8b1aa633e44a989e5268e1e241e183c722420a6c1cd839f0bf6073c18181a112d2280a9eec01d003614b4039824ea7b7) (ReplayFast.packedGroup 6 0x55461df8cc4aa9f406c667552d8a5614bc00e8b4c8f2316042ed852e84ab09549de80170f225534a98952caa9b1db4aa2552d91a654b2aa5cb7d18c224045708f430ebe3152a9cc23b064554b63c88255277a005caa284ad28e610cc47b8e2d0d821c14a9c479184aa4ef400b87910eda54b2036ccb517ee31bc6168bd900da32429e1c10727851e46a988790aa93127449a554798c21274a97479181261e4400d95470b061994a759472aa8f024c00f801b0a5201c40c69472aa7f2df4a9f8caeaa73087c2408ccd12022b846568cbf19963d0c988479184aa007c3c895390eda54ecaa280170312079c3628e2d0b620bac29387f70f4a1edc44555458692550e172821caa7712b42578016aa731e4412a801f090213e46aa852b25a21b040f38017092e12b425395392a761f1c3e0953d0e0a550674f952f2a6e24045708f430ebe2df4a9fccc11002331aa9dc1e7002e12b4a9d953d91ee10cc363553ba5a212043cb55398f5e3172a9bcbf1194e32a46139535a2fa3aa479a552f97fa333c65d8cc3199230cc80d825f1502354c683479184aa1e443b6952f1c5a54c400b81e72a624ee400b5533920223fca69885129a954c61a683450fed54be36081e72a5b005c5928345043937be4fd8dee8f23007c2968d5500e21e42a95ca811ada24046305529950235b44808cccaa4f244436247918f222de60f381df0d891e4600d8b7885e312cc258801684ab1e4412a82f10b06025400d921529d61992a92d51f2a4708cc6258c3f18820efc622551baa2a03d411d8074a9d706ac0c642f1812a1e4404b890b097e12ec12a801b2a361db42929515119a548c39186090c221fd4a90921529d6063403782f0aa431ed43de9520aa47402404a8097097e233400d9215031a230c467806f05e253aaa90c233186e312c61d8c411886531c62254ff981e302460c8c13279653faa8fc233189154761198c46aa3702543c8801f003614a4038818d2429398664b8cbb1cc231d2a8cc5830cc9543e1bd8deeaa1b2df49318be514e230fa546cc931f862a347ba54ff981e30246088fc3180909fe10e88c9050d09563c88097012a007c27c94ff0eda09fc2d485b70c12195c29387a50f7e1edc12a84bf09765454467951884ab0954a62c91f18b950ee0ad815d036203ea94ec74d0f0d095623e828704a9128664086351921095600d821d05e201bc12a447d894224e213fd4ff0eda1e4404b8095003e006c27c8cf1097e12ec13f94c50cae0fdc0388073031a1b1438287230c221fd4178821d04a624a43dd87bd0f6a528423e83ab046630dc61d8c411886544494e447da99e1204222847d2876032ca5094a512022b8456f8a551b2e543432a8f9d0c6a323aa86cc7f284e31f2a52d4a5192d53163c894ff012a025c67884bf09761db427c94c52a1e1c8c30887f52a1a1efc29095152a335324a8bcd8311ed5326a6482332a215456a16951387d60eaaa88cc3b0c6a30e2a86c01f0a4e5054a86550f812a006c362818d035a23dc497427f8eda025c00f90070f4a09fc293950d843a01cc17854c5812a1e44a7f801f00361edca628526aa171d3462c55098ebe23a4a83c6df18f553fe3c880951aaa006c00f852d298b01c45bc5125898623da762cd550d8d1e5ea7f8ccc8f23025c3c89215086e1e5c3b687b90f4244923cbc797242a10cc47b8791003e120427c8ec50f821f0c3d4852900e617549688cf10d821c1439194c5043e094490888c327ca541c74f8f431d4e1d8ca8253e598ea2ff46618ccf1962325c65d8c3317be14f473b825f020e0f8c9f28a80a98b1ea43e180972989541e5708900a9db3d0c75395051d3e53b2a82cca91916329c63495038a7a2ef2a76c7631cee30441158bf49d8b1e5c90a843329da18243c88ec5199a1c14240890115c23d0c47b84f925a2405e65f8cad202e332aa77ccbf195a332c64993111bce372aa76c7910f2e48542198ec5086e007c36085a90b6e14a43d587c509f253b4a7755019cee3162a7fccbf195a32dc665917d1bce39daa76ce9f012e12044678287043a333410f94eca9ef52a447f54f19d3e53b6a7b9193a32632faa54cca910b6329a762d2150306025400f8cf10b5214a42c185850f8a231c2558075093607f43328ec525da481411d92ce8f2f1e4400f87970f821ed429547978f22007ca7887b70eda1e8429385d525a253fc3cb87050e4653b449588f70862087412994fb18c11e5e3c894f10f6e52a44508796a9ff1edc394887729521e5aa78c791003e355429587ab29e153f622c8932a9f732fca7cd427196d53de47f94f595c23d0ca79c763195953c636386c108661c8c39494ef91ee53b6499849511a153ae10e83d511a153a612f9426a9cf101ca1054cf98e6533c66354e59d3e2df49c694e122e22b847a18ea70ebe32a46458ca71f8631a2a71c4070755538663a8cc31976406c8ed8f74a71b2df46648cb5197a32ac64894cb27191e4646987908bf732bc5bd8bbb19722fec6188c1706f217eaa6fc25f27b5536ea6994db29bb333c3888c94a9b73dcca6cd4d5077e535e3888c8aa9ab1c446464f73977e2dfc5fe8cb1197630647b98c32a9a733243888c90a9a314f464754cf999e32546608cb9298f4f2c7e15217999232d465e94cb10b6485aa52cc75190e32ec36f8f08a943332465a94271979)) (q (ReplayFast.packedGroup 6 0x3de4363818d00de4f52a0dc25507ee2e049de8911278536e66dc87f4a7871b043618f7929d65462892d53107ed40be6568ccd1996554465b4b819aaa2de42558b811b8a1b025c0cd552ac929ae03993d489570d343fa43f789560fdc47b843328e50fde12a83f7095612045c0851d28e653240c58917157a1ed43d187bd118629aa5c0c25507ee1db425595732aba120427c91250f6a1e8c3de87bb00aa55dc981952d118612f47d28a6b0032532436387050e462e0475295831b5a533c5288a7511b623640ad902f27863a5c36f941b094129ae5608abb157200845358a732b1f405cac6cea922f954b624d952ca24b09541fb876d095655ccaae84f9224a5634a64954b17222af428d86c7086e10cc0c1807506460db47a7558da9921c8cac5c0192aff005455e5125a24a5574abf84bca24b126c8925573812e0d141a08e2d26061b1c04784330306146cab9557fa24a5324aae8481094e562c28b8abd2a9700543049302a993348c5c886c0a24b12b47b384ad2aba348c5c8952c895712ac89284ab2aba0fdc3b682551216532428e85230a4a552cabf84bf011e56243d188c12a4155fe3d1800f119e5482aa5c3f72992149428e890b095655743b68255090255fcac684bf011e5624aa58705199a240456f8d9728af311c65f8ccb198a515c60a554b87ee1db425594c90a4a095428e890b2aba563425f808f012e38b41a083450d8a0604aa58074ab1b148c240958b919a233cab5557f87ee5324292851d121612acaae876d04aa1ee4abf84bf011e5474ac4d42d1d8d55fe48583f70f42532429188cf2af71204ab5400f87d6003c1d5554b89860c8aa64c90b09560fdc3b694c92afe1ed43d187bd0f76552caae84bf012e38b420184c32af5561e6608c3119723cd45fd558591da1b7c63f8f9d1901560e6618ccf190e31d46649301197556061bd945aaaff242caae94c9097e025c71684ab07ee1db436394eb098255f4abf951d0f7e55be6418cbf2ade332aabfc7a72a3955f63dc951c9e4318d4790557b876653ac363414b82960aea96acc4125aa2f92a64c90b09560fdc3b6848109f2230c46688cf2ad61efc29087b72a2a5322abcc6330c2555de2ea84f30a4d529ea1683b08957557425584b70976025caa094a6aaeb311c60a837b085155ce1918074aae3330c63a8cc9192e32ec29e86350e9a213478f556f98e232dc9808cc4aadb03a406454a7aaba12aca5384baaad7333465f8c71192632dc8be853d1d522ef2ab4ccc310063322255c91109554f0e63f8c771842318c63e8bcd27863202ab3cc5918a2313462b8fc318b5557604a8e2d16f1552ea8f953d2a96001461c8c43186e31049808c44aa97304c6078c0518224c04603553d8466312a255c8c90d861b040ef8e2d012e12d220dc15708350fde12a848107ee51cc0c5843311ee2e4436084ab0936234c80ac705202952fe3828723297d12ae1fb825528e6062c5c886c1086623dc9de84ab2a7a12f404b8735118224caa9ec4ad2a5b33c45cb44ab895654b2a5fd44b0032440c55c94bf14dd54b646187052a1b120480ac4f916992e4671684f301210fde1fb93bd172223dca3994eb09860ccc2c18f790d822444aae84ba97230fdc9de9015172254b425f94a7277a54b425f80970e6a24bca868f68a9c3333ca708cc8aa5b120427c88cd11861e5aa95cf431d4e1d7ca825529988630fc61d8c450e22459aa93c3eb2a394ed69da8c0ea71f32b465f8ccb18e2324c65b8809271d24166608c31182e325465c8bdd10b62a4c7568904a97f1d1c40494beaa030fac5984b91aa0240541fb848109f22e44a93892d0f2d549e38287a916995436a759472aa03405449a93bd202a12eca5384810e0a13e449987a918be3154a959500a94f025c1aa54819982216c65c5015922240528d8c405075940561fb8b91a8e6077ca7586c10baa13cca8c852887ef0fdc6aa953d17213fde12683229d8b2b7c4804b9184aa0fdc76288d317221204aaf94a6972335545bc84f9095633c45c88019002a440c2958ab914de202480a8a811aa6469c3e087af0f8e00847fb8b9b202f097c6834ec587ee355424b84ad0d8e10cc47b88d312652d36a94901687ef35545bc825509f254341fb8b4d09763b14a9694eb0d821c1449584c71c3624a4720c4811c821eccaa54e418902390411988b5116e310c61f948118892d366aa8b7919e22d34a9343f79aaa2de43c8848109f2559c25f84bb1d8a54b4a758b4d0d821c8caaf83f70f821ebc3e394c32362548aab3cd5519e255963638b4d803200545a6852caac708cc61c54c3995e33043a394c2aabf1c14666890115be365c6418cad197e395c665550daa1a4494aaf5561a52a23daaafc0931aaa1b04488955d896e556e04b9540aa973a7c720cccd12022b847a18cad197e39046625541919e1cd2a86c0931aaa0954363952d0d821c1424084f92ab62444aa5849d2a1a1ebc3e39540aa1b1c1424084f9098e1e5c049952d0f6613e4a5794eb09022cc4666890115c22b7c7a18d972a1a3052a75c0c529d5552e6aa86c70d822444049952d0e0a120427c89310f5e1f1c74f954712022b847a1954a9e9f320c6658c930c6a3d3aaadc0932a5a120427c89110f561f043cb5559818e0494a75815eaa97552caabccaf19823904663555596fa23aaaa9c2331869) (q (ReplayFast.packedGroup 6 0x130425b5549aa3a178400795018dde24caa77ccbf199631c465b8cc528ae3e2e7c58f74a93b33046398c9519723f0c66353d3a85a51e2487c90f19954026463855c896b0bc43b682550bc2388c6a386570b0a1efc3db84b5201224dc6c184c725c30eaca8e5125a85a0eaa804c5e1201240e60dc8702a01324c4720c4c12a3912d62f08657118e402468986f51192247c81c93b9096a53ac04b8e40a0734ee424081fd096a025c1a283411c5a0c8c36484452406058493e8c0302ae3dac623842913f65272804c5e10cae245e46384aa921f23b481c8ad2920b0fbc1d744b3921e184a255c4f91e9d0fde308801885e30fdc12a82f10d7212ac0f384b327ea24140f384c31222371439a44b39c42007c6e2801885e324141fb82550bc245ec8048581224a1984377851505e212cc48b93f5096253ba50fccad196e1d1448c4917918624ba258c095012612c448b910a89870b8450f801689674fd437787c10f561f1446884b310e221bc499849f27a6005ca8082328967401488584b11266127426393d309860eb411942f184aa0fdc80491250a2a4fd437786610b0217848bd86cb09f2552417884a5094612cc3d7958b10fe005cab944b3896621fc00b957e89674014885957e85e34fd437782f1121e4fd488592e08963078caae447d8896300a178c6cb096612c423e87af2b1621fc1789572ab1740148859573a20600545cd802114de55963a28ce0aa9309541fb90090b0217848bd886d19ba14b433093f5200a442c492954925c354c425a92e12abb077caadc0c9011940e67558c4717f232dc81c8c2eaa9312cc2588b96920b231c1fb8255120a079c35c84ab119e12fa482c3f704aa17848bd89050b06233c34381e329df54c425f49058bc214bc7bc86f10cb6551a1fbc90b120a079c1fb94ef2a1b1cd404b88c3097d53be46083f7920a1c14485825507ee1bbca864a69aa7e52bc4748ad3159a3d0c6b689012a9d2416485825507ee1bbc33085e10d96120427c890529de1f043e387af14d224d42019523a85a0eb2534c233188630fc624880914d1241648282550bc245ec1fb86f10cb6242caab86ef0cc2120427c8ccd29de548c3cb95290f6608ccaad942d2a92549c1d6555ba77212eaa91c3f729de242c12a86ef120a19843e289332a3a548caa4d3b9097d548e2f0942d25b953be12a90098bc23de48048528920b095404b8e2d201209541fb80971c5a17848bd86f10cb6242caab93f50dde1b2c27c85290b0a53bc3e087c70f5e552425b8341068a024c24084c30996131c19192ed120a08ec59d808e920b548c64a8ccf0e222412a77c09309023334aad84b72aba3a7c3d587b32a521b24119818d2b1252e610f94eea94752e4a51555d890224643d58796aab712744995557aa8e233c3438e2d03c6554604b84beaa8f1a1c93e86c8aa5b00742798ebaa9ef231474f4915aa7e2452a7acd97298723b462f53b9812a077c720ce2d0d9124666568ccb19c233121fbc2550bc213e46aa8e210a5e00742c1858507ee246436481e7122239044608735012e24a425d4e419222079c38286f5003a4ee425d84bf1b0624ac72083eb075a132c07c83d702b94ee6689870503ce025c39a88cb1d3e0d041a28481277212dc6c18323043e3334a7a8900a773079caad4d51951225445c0cc831d26324a48cc2550bc214bc7108d550d96120427c89192772079c5c080192abe1c8c3e087af298654fc5344b818e0a1b2c24094f70f821f1c3d795471d3e2e0466395571aa232e2a7bc09703ce1cd424088cb0f2d4ee612a91259aaa3884804c01d1d770fdc3644b81aa7e1204534ce9f11d22b4c5668f431ada553c3af94f6923300741fb89110d9124565418d9711d2555a1fbc1af03be063212ac25507ee29a448c876d2a622e0428e93bd122a552c04888d32afd245648a95311a463fcc361809105c610cc3fb83231146245e3c7888a922b245c7f982e3122a1fda5c0c3f7123254c453482552012079caa58b810f76145c55e4b81a012079c53483f7123254c45c082552aee2e3430880191d7655fa804c3f7123254c43b68a6904aa4c5c69186c1277202442d88657234d2e0648b8b8095f34b341d8491994d2246447b846708d210cc57c8074923354b448c93bd14d24024892954b07ee0954aa8851514de024455d8abf2aba1f043d78021077e2e6aaaec091234d55467bc86c7086e1feaa96c9112011506e7b98cc8a0134ef453483f704aa4c5c6918ff30d820b8c7bc8b810fee023c0489009234d2e0612a83f714d2348c98b849b1585246653483f704aa35545bc93030d822e045c689190c2200642958091157a40263e087af11152e363fc84370d8d2e061a68cdd011d29a65c090090a3a09549de83f72a621db42928a691b8a00549e9941b097612fc55d800f171a55fc3de8004a83740249de83f7170209543b6851d0a4a2444534d53109021b0c3608db902c206342db8a6900de06b49e888f70fee2afc425890f097612fc55d800f171a543c4fd8adf11fd3aee3da8ebaa0130fdc5c0953104aa40240f38dc5003229ac3dd81e72b1540261fb8b812a62095498b8a6b0f764ee455e8db9a0120052535d57714d6149a5c0d12504aa0fdc5c093bd2786506c00a92150c2253aca8c8db8a837449412a83f717024ef4a0d84bf2a5a14544678db6aa5b) (ReplayFast.packedGroup 6 0x32d442d8cbc8683100c1d6400f91a6003a178ce9f15a62b547a18a9f0ebe32a4655901f194d09563da87c10a51003e00782550bc21b2c24082f109e613c41fb93b910ee1db428b84c31a26119c1a08019086618cc259893709920c8c21b86c90e0a54b2259d015096510ce178800f07ee4ee443b876d04aa130c68984670682006428b84f309021e8448e8a690865130e17888770a3a145c00783f7277213cc12a85e1098654021a0c34506820c8aa80c6cb09021c0c0c186c90e0a4054a9644338d9210dc219942e898721dc3d082550bc2003c17884f309e20fdc9dc851d0986145c240870303061b244998497003229a6391956a898712b426180190c06220e36481af0e0521de00782f107ee4ee427884f304aa1784365848109f221dca8086ef0a2a54fc31987c91106232c53443f789e61feca988cdd086e1b240f383f6aa0309543c8887705e213c4279800f0d9613e49dc94f12a021bfc7218937092e00643918612aa0312b400c8729096553c64658e439aa232b465f8e431989220e25680190e52220c30954bf80321e3c30954b9995a32fc3a38918a02b12b4394801890ef0bc4279800f04aa21dc9fa94c105e221dc28a825527ea13c4279801f003a003c27c93b92a0240543e6836b2972125446893f508b6125c24086ef297e1b2421b8323043e53c466654b984aa21dc178800f09e613c437795011265405612a88770dde003c17884f309e24fd4a8084811266116c1b688cb199a4054364843729720c8aa80c8ad0985530617187fa90ef479443b91bca227184c00c4877801e0bc427984f10f22130c0f388772a623374437801890ef1204aaf44c3895a12bc00c872910ee184a178c2550bc20bc4377890b098624bc7fbc7b90f8a14a2261c25505e21bbc48593f5001e3fdca8084970932444c29187cf1196530480384c32afd53066668cbf18e233146498ccb109e200c56d54a38e22323a534ca69199a528ca6055019fee242c12a82f127ea003c2f095012226148c3e788cb2ae65534abdc4bd2773079c9dc554d812e024caa687351cea023a889c255001e0bc49fa890b0d961bbc7fb848109f21f2c46591132ae70b8c3c787f6a227333453489190e22444c6455501aa02148c46687ceaa0323343e54ff784aa0bc448593f5001e12047fb876d0f42540424a845b06da0c8c1718ccd197e2fe465b9535185d3fde12a82f10dde242c9fa866107aa003c2f0848109f245ec29487ab2a02125c24c849508b60db47fb957311a13fde3cb82e309863fdaab9d3f508b62be49a9831108821aecaaec1250d0d540612a890b2a020bc2aa0ccbf18e232dc6628c9319963bdc7718fc2aa1b325460b8c3115262f728dcc72910fe401275dce9f12312a1646287ca85e309541ea800f1c42388c3b685770f4a1efc3db890b05e112dea9882e30fee1fec2db888a85e3178425b82f0879b024444542f1879a54c425882f1150a16dc6a3c7fb086e1b22542d53111a21a1c0f191ac85e312541bb83d705e21c0c54281830372110406482eb15790f3624083cd0983333465f8bf9196e3314ac78c2e897730ac4018c2c896f178496784c7126d0f3624a893685e3344c8dc82e30645003e12a85e105e21db40079531121612ec1ea83cd0f461ef43dd865700aa198446184b7097e078c0ec88c10982055c119803398362f946258c01186e310461d8bc704be1c4401944bb803e24446e281e700310f3612a890b001e54c425d83cd03ce2cf425f86112a8112ee12a890b001e0bc4a988e230f4a1edc75d84b18d721fd4308888a87ab196c6a343cd9216003c17895310eda09542f084f91d76148c33086ef27ea0f3425b84c12a3a1ee449743cdaa620f34a8e87a70f7218cc25884c30976233c1f983690aba0f5415d803d002a40144258ccd18e232dc6628c930c4601a21e6c3cd075d3aee3b685e11c46351c2bb87a50f7e1edc75d84bf03c61a1c4684ebbaa3a545449b4e41988e3bb460a4b3586260ec2488c01d0b723aea007c00f12222cd446081e72a192cd648882f1166a145caae957b05e22cd400781e704aa1db43918019068a0d047208d1311ea0c8aa96cccd18e23314912d22512013906488955d05e22cd428b8e412a3a1ee4a774e4184aa0bc459a851d0bc21c0c0dd81b912221db41d984c712652cd600781e704aa0bc43b6952d0a4619844888e410f46230439a9521166a5542720c9112a5a0bc429184812aba55ac488955d04aa54b4377866105e2148c3b685e11c821f3c467958a9c831ee47208932aabb244400781e711961cd4466955092232444007552d801e079c12a82f10eda178471186570f7e1edc488952d1a26547490189372a2a132425f8345064554b6a8e84b50e05003e12a952d001d555e7768c1198263bdc6084b8194aa2e02aa4c3b107560fbc07c4f8b9906311c65f8c93196e305431a8e930e9a0dec8bf455b959a35b447f8ccc896b06e40dd83b0801f0bc43b682550bc21b2c25a85230de2198432d86ef12165524aae87a3001e12dcaa884c10ab6555ca90400f8a461db400787bd0f4608cc6218c491882311461b8f8b1ded003e0078934aabb1bbc33085230eda1784aae87cf2ae6562e25b93d329dd554604a9550aae72c8ca77555d8cc21db43d388cd1c8212daaa4c90b04aa12d433082f10eda1ee43da951d2a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f600a81812b5a01d215cc47d1869052e06389170a4614943b694ef19e621b446288c70f9e24e415c8015110256b4ad283630fee01d43328b710302052a15cc00f018e245c29194ef10da232446388c50f9e24e4679812b05721b0c48995af15790ae6a75818d0cca06b40d482b90d41052e3508ea10296032257ecd6315f93a8e60f8c230c463a8a436c91729de33cc063876d10da2424361486d90da1fdcad7958f2b6e40f2a77c0c7122e148c3b6947329d6199465488c5118e1f3c35092b929dd0ae6205815505721362209c41302a9573629e8e4cab97307c7198c289d47307c7518c28ab930e047af4a8598fa31dc7198c62922f031c48b890919e62a1429086c3120e56bc3fb958f00ea56dead68a68ab1f01bc0c0808f05d9405636f8c76950b55dc5358347002d245e48b80c70f6e55dc743422fa89208ba451c381185d049e1c08a48818f049c80a80c7114602541368e2d0b6223dc6c18937024e4054451826d1aaa3de42c18333012a38b42d8872b150954a60858f16914754a40939015018e228c3e4958f0a3e4f0ca8b8909126d030e061803eab1f40546aa95b70d8155ae1c08c1c914754a40939015200e228c9e188cb118a1cd2a94c127202a55ac38280c7001e13e4a9487c90f96160cac7852d1aaa01c403986c7031a49f400d82f31212572474f893711a2333493c843311fa094c5708ea70f0e32daae4c6ff02c23a7c3828723119e29a447b8937088a13441a78ccd04a610ccae488fd15c22b7c75389fb0f0e3e146204e8f9d1e2f6aa94c127202a55ac38280c709f2231447b9473088a05844668ccd2b92232ca949405204557266138c2b22ce30b2ae3c3ff075d57160c694170c221b12ae1c3db11a156961a385b12b5e1fdc16e95a4868f1fd41a387faa46730fc6768c26824f031c093892e9bcf24744288c2d2006311248ecc41200630a248cc01522062e6c00b92332895049e0938919123a031c3e485830aee379c2c091b909f256dc3958c47195a3d9c6658cb7198a287c440874510221b2cad7875f0cca2af469080ed15aa57069318c14ab6f38842968d5500e201ccadb55bf992a321460b89c117b9379e0638de7125d56f611a821cab77024c4454de7818e049c48c891d09f2379c3658a1eab7331147768c12ab5b220416e87f6ab3f061c046528d9022498a6f3c1271232247406387c90b0646f428f8665150b241cacf491d8f66401c4518f790a5255343fa93d700e221f40f08a689233049c06387cb1146246433093f5118a1f2ca8e878f0fee0c4c9464919824e031c3e887cb0b06228c465851f12322314a8e866501da03d43c78db7221601d248cc127018e1f443e585831146147c332878f2b3d228e8038e210a5a355403987fb04da505c9ea487799be498a093c0c709f2228c542812709f2246443b8de70e0a160c48e87c8ab3b09041d554ab984e0efc61650e998ae315462f8f77877e316a48cc12709f214ac6aa87b30d821c14a5594af1d3e1b7c48c412789f2049c542c6cb0bc214a43d98eba824f245c0938583118a1f22451c0c709f21f442c188a3150a379c36594b89bcf21dca3995270cc92a163e584f91c4235543608705123b2334ac948a3818e2a12093c87728e6199439594ea818f003c09388a3202a2474ace8ff70f8a01c42ea954d0d8e568c13688f712561c140b0901d018e11147bb93ff1bce1fe41638c61186a40a481390e90855567609395a11146405448e892b11ee2284ad6851f2a03480caa948a39952540445185e11fee5674a8e55b186221fdaacec1271142178471093f50cc21fdc18894a69147540465481272b6209b42d88d551ef23fdc2c1959d11461fcca8e866501ea03b4a1680752a720232acec1272b6209b47bc85830b623fdc6aa8ca90cca547407a80ed2b3956c609395b11fee1f1403880730baa5534adbc6c7203a006c9ea55b5889610b2ad8c1272b6221c49ff886f2b67005c55e55b1824e56842c195ad0a3e1fdcabfc6652b4616dcad795a505ba55faad7d4170fed56b66aa87f4ab570b843fd55a982fa061caced59d00e9569e6308e6918a1569603a82ed01d6023aad1c6c12a4e1b1aad0cf790f9a21ac3fa559f8d864f0c44280c52b3b442c0465387a9d60ec27b5cf6b270d566e7bc8cd0ab33121c6104127a3ca049aac7d4730666549e0f094ea9bcf23343e683ed16460aac1ed4b3b96921e223cbcc47195a32fc6658c2f1012400c6f39012824f563c654800f09f21e5c2c187ab0f8a565ca93851f1676049ca8e93ed25cd2cee6238c5d07d608ca093c8cf2a3a2cec6db812707b6085c1d7866101ea4074a3955279c4214b46aa86c700e2407493e81e10036233c39a8097050624cca9383da8f2f1c1427c8ccd2b321eb49c788cf0f2d5666ac988cd0f99565e3cb8cccab2b121c6175593999a311c61784871699564662484871861563e65495012a9a1eac3e284f9237a563c43b86cb0f2e553a12bc15f1676095c0ad554f9962330c667954f19be0ff2ac7d54d237a147ca8e942d07d621dc33083acab17312465c8cc11862216c676556b8d8221dc6aa554d9ef214a4a96c5e10d81540665489328f2f311c61784870f2d4ee61158c16a02b1bbc7104ca9924a3172534c015031921de36093c3012a38b2261cf43096739dc65f4433886621444278cb28867) (ReplayFast.packedGroup 6 0x582e62a960790123162b02c76d0a4a2be2ad3c06926ee29cc00784f90cca4b9c06580f501da569cb0296072a9a40fcb0587ad2b421eb446288cb119a24cc22c91c107ba263e5fc8ccb18e232b46498cbf185e2f6c02387471012041c3af813d131e2a2ab05c06926ee57e4ad356058f4257e6462892eab4f29cc33280ed157a01a4539800f26ee4b9c33280f501da569cafc85d527ae3d8428f80530f9a09b4b0283a719e253f44b98932ab4f58143b68525207a4b34ad35605ac0a1f24b03c51f2bf1581629295f9a59a01d4ad3d5f708750e9e11b801705ca09bc1b2843b074e0aea539c069001e29cc2f08e211c464b343b687bb087610f41d8818b2bf155be33f86c082a70ec40a983aa94e701a400795a726064ddc27c956f0a5a14ac03896050f821ebcb0395f1118e29cab03d2d12c0e111422c8e9f2a7e31543af8d2115aa555462f5607887608640634f498dbe31fa539cac514e629bc0108abf158e1d144088f491d2d5816ab7852b00d24ddcb0287ab125e2314b02d56f00d214ac00795a72c0e1f14b059604ac1b39dc66f8e4eac0b4ddc27c93030a5a2af4968807300e2581498d93771265582e00780692b4e3a1ab04ccad0ec6354464186df1995581eab7852d00e201a49bb800f2b4e4c0c3e58abd046e4c0c98d8938ac0b3a7c10f824b043210ec222845918aa31843b18a811a4235b456a86c10e0a23f462c885b1c9e32e2ab7c06926ee1db4ab787b51f4a580e45e8934abf73a9c683549d95c22b7c7538d97293a397c7ce8cb4aadf1db4034800f2b4e4c0c9bb956f0f4a149c038931b118a1db48798930aa87550c00b556f8eda01a400795a726064ddcab787b70a4e01c498d8e8712654c6e22c91c7263555be0349377001e569c98195fb0f9e3e7cab78930ac034b4404895ff8fea0d1c445556f80d2003cad3930326ee57ec29385db118e1574ab791b9068e4b4404691a6abfb3e745698ea71a0e315aafdc76d0a424b3457c843b087a57e644295f785be2af2ad3c5d51aaa4b343b6843b087a2be40c5888505c60b7c5c854e58e223142398c0970e614b5696a95a718b240ac42d94d4a9b35384a67938d29b25392afad5a30cc957c60478091011a2462ac5c8db2be20c741d65537877e30fa96ad58b15c23d0c75392d518b239dc61384872a6d01a64698068abb310cc7c18ae118ae534679c8ea729a22ef472f95d929963242aeccea71e723a8caec825f0a7a2fb2ab8d571190d57ce7b58c491972331c5fd8c171862564412f885119da0f7c75755f191b60ebaaf7d5a328e638b4af6c09529d53b661a38d791db157ae66f875e80db01b460955d998da405c5f454058c6a3d029e9c14b18f9405680a8c9487ab1b7c663414b8dbe32e2063c3b10756102407c4069818e1db403483d502961bbc71185770f4a1efc3db93d32a3a33146668cb710a21bbc6418bf9188e344c2f086cb09f211d449b9515185e130412f8487070233b4ae88ae10962295475583cb01fa3a4c3438c92a7a753140a5c0690bc2031c3b6814b0f4a1e9c7118661280a23140a5c14b00d21784063876d27a61edc3dc8e230cc250166238233294e31729e9c92f029701a4063814b0a46231c33085e10d9613e46498ca9196e31c429e8ccb0f9e33143118567145a365c72093d318b94ffe15c88ec94d732e464a8cc71e1e31ca0a5c5e10d961db427c8703118e332c6418c931d26295456984b51c8101a6063814b27fe23dc03487a10f4e24dc237951c80d3052c53580c727fe23dcaec80690a4a360c62e4069999a32fc27c957723ca32dc42d8c71188e1114662862300d2324c36386c102c21c144678e8d280a30baa80c635189d29ae53580c70f42052c9ff89372a2e17543c787f494d7031c0a593ff11ee5764a8087b914d61494af4c8f71b0624daaf3d11711f9540647b95d90f9e24ac66885d52a0157663df85212406360caa9558bab0e3aa4ac555d799da576447e55b7820e426a9ffd5d7018e56dc3dc87a127fe052c66695e5988e32fc5fc8cb7185e216caf1cf351d5233b2aebc8cf0296031cadb87b90eda578c29295d718b9578e0a580c72b6e1e843db93ff2aee333472c95e1996e32fc6388c831e42324aabfc80311293f26a168fc8a047408cabf8c42ab2b111406583b08983311caca84c0abbf31140028c12a77f4efc60955dda9aa2472aedcc490dbe30e2ad9c1e52b6557663888c22abab52b466655b383ba1b12893d127190d563e6f388fcaaff3a3462253ff8296031c3b695b72baa14946bc95d927fe1fdcad7958f0d8635e439a93ff0fee19fcabf53ff90e24ffcad955d9abb2031caea8525029656dc3d088a12b521b0c39388d0ab1f563c81e82dd14d1576606395d50a4a052cadb87b90eda24ccaebd5152a39575606395b70f6e55dc66855d381e219926bcc5b71af1574616e836186c20c8a596c5b71659573e3888c3aa22f445c62d55c587da0eaaadbc14b125d29aeabb852714d61fd43fd834700e2006cae28095111556966f286c0a9df313c62f8e9718a1052ea62814aa9a332cc63690b929a2159a92dc6c30d8e1ca47164ea1884e358e0e5817496e3323474c8bd4922f323c74c8bd6860b22641828892922710b4214833105ad21b60be807486ab30ec80a8eec8297052c395835524b61b0c2ea89072b510d56395809506a9)) (q (ReplayFast.packedGroup 6 0x6a41e78b4192661c148e087970f561f14a8e83eb2b2d1e5e8e083dd22ca1eb46668c47199632fc6568bf90f2e20241f59013168230528b2c7cd06de13641f99592879f0f3c49742af86c61364157834e879f147428b801f003a13cc363901d00de0bcc0d4826d252a1e84b0a8019050b31743dc87a106ce1364450834f079e0a127feccbf195a33144008ffc8fd31fa48b291ab88be31728b2c8f70fd324243f4892e9ffb32fc6568cc522ca404a4c7c45b06c122be62c8e8d18b50d8616d83608fd30944279949d04da1b1ca7d87e929fa13cc3d0826d09f2586428c8ccd119a32fc4658735195a17a48d5955e8fd353ec3d687ab0f4222bc0c1801f003a003c3f4843b131e01cc28c824b263631724c7c4f900ea14bc18882db075600644668af907ba1c8c06580f3131d1fa63f480732992025c7fe515d961e2f227fec8cb0e691fa600f824d0e0a136c27c86a500ea0bdc19182c705b600642f48b2b176e30546658cbf195a31c45fc88090e8e29c45408a891e862a6453e915d0fd218747fe54fb830653ecb0f8933281e144c28c95730f99587e28d9619a81e24caa7dc00f199a10ec16394fb1d3e13e46658cbf196e32b473b880910b62a0454c87e6ac1329e439e5573aae624caafec6351c6555ce09c8ccb197e31c465b8cad2a0b202497e42ab85b60aac19154fb8eda145c28e851b2c2a01d400c82db285d46ae8d58747182a0894b0454c9803e0bbc21d54af95c21d347538df8a93b09b46bc8347003152466098c9119025814616921917b14ee61b182f0a4b7322c6558cb12796541281dccb3198631b46478cbd08663a1e9e58df8969b52846309171293a3162128c8d304a121e64968b9684a32d341288069001e3ebc43c8069001e55cc35f843c969b21e41288069001e242421a85d50d7e55bc21a86bf08862d3417181e5011a01d40db80c8969b10d435f8d7908860b8c17480752a9652446db44358d8e10d43fd487984a201a47f982e30d86062436085b7001e10ec691831d157a413481d801684a321e48f282508987216c62c42f184de0d3a128c06924b643b41368879169a0bc4a648e87001e13e412887c5098610ec17280170e463f2e9c78ccc89873a1c5a6961e84a30bc47438a7300d2496c87686c7030609b45a694c91d3e003c27c87cd04a210ec7e58af305be550c03a87230a3e582465693b909862b4c65f8e571905094627c844504a2505662a8cbf2c1a332a128d0ed0d8e10d4666870508b6094410e825329f5496e03494c9001e57f292bcc550bf6583465f501b8c6a426243cc069001e2d3474394c905e221e487686c703061f2413694b70e0a13e4a57901b2aaa111421d82df05ca01d400b851f0e463d3a80dcad3159a3d0c6b6901b1d1f10cc47e4879ac325872178d4c91d0e01a4007925b03120bc474787c51ef233c400b887905ca09bc1b2834e9d1f53245a6890900d2003cb0e82df27225052178c06924b6060c0c494c900363a1c5a68a73001e1f242c18585118e0bc43828729002e0b9421d84452c42119c92b807503fa147c07d88c9290630540ab8c83185e3a3c6495621a4b606241788729002e0b9421d961f888a13e4a7cccbf1996583465642f189f21b04b0e859705be10ec222846708b654fc62f82f12aa93a1e5a680690eda532474387b90f6e5054b0f88f708ce11a481e961d2aee1b1c21a821d04a61c14a7c561f969a1db4a648e870f7250543db8069001e57f487686c704da587c16f843b08b624cab0fc183207a1c14b0a954304a653e665f94f919995856382961eabfb5854b0e541580d22424360961d1c5a0b7c04b827e9d0f01a4a648b4d001e3a1ca5b876d2bfa1efcad0961d0e0a43b4363826d030601d429294152a86587e39195e1abc23332a0ad41504de23443918aeaac3b1b0436185d5030601d2ad0c2df2c2e10ec12984452b4157f63e785212bfa43b4363818300ea585616f843b2c27116c62e55fd8d86060c03a82df2c2a10ea743c06929922d340078e8724b6060c3b685d500ea0b7cb0b843b04a6111423395a188b632fc66295fd1995532603494c921da55caaadc7ab0f5a5682a58c46711ed401e6918abc969b2d34034800f200e1e3c8265007969a01a493b9007001e52c4ab985d50d7e10f4221831300ea11740db8b9703ca556aab9d303157952c65a680692ae63fca5a6c06914e6584cb0e87ab0f5a3de42949473260601cc1288abd169a23dc21a94b0969b584c034961d0f5655347bc826d14e61eb498188c5157a14a4039825104fa1c8c2f482010e0a13e46668b4d119a32fc8d5cb2b16ee2edc6498c15185e332c6568379091e12344048747239a338c32091aaac3b01a446294b7125d586e746884f1f89586616f843b08ce585622d893084fb550c13e8016ac2701a43b6961528e614940c4818b030601d43ca96132c2f0b7c10e56138122584ab0ac0690f4213e446294b711963d3ab09c7952a862af2b08c4331da5527e6648bfd293e30ca9e2cc6d278a32f2155c2ab069d4ee69dc8bfaac0b0f5464055c792d61f9aad3c2df00e955be175844294e701a40078a732ade178433093f51f7b4b347de8af8aadf234c034937714e6569c2c1865f2c0a3de4aa693032b8e4ddcab788c50d4224ccb07c45926a5571e3e695c7046e2af2ae3c7cd2b8e4ae435087251265) (ReplayFast.packedGroup 6 0x1b240c680952bfe3a7ca67938d19c2135213dca7304aa09442f0855d22f623042fd86ef27ea1984365800f09f210747de925b0dfe3a7ca6c91ed2a9e24542c085150f8e062c35e818915be57c43098e8f05be2464a6d843b04f60c641a7455d94e609442fd86ef27ea1bc412a85e10d96003c3b687bb0a3a18cc0348b810dfe47b40c586bd031223042ae94cf1572184c047901d05b6550c21d8253088a315c5a688ed29a62b4cafd8c5895731bfc2ae86132896005c5cd94430866008455a8ab90e9a3a1a2fdca7304aa09442f087b511821f043e18f790dde4fd433086f10cb6003c27c86c924ae17ec4968c6111864b522fdc055083a230c0c49483125a07f40ab8fbd27ca314438885faa4af29cc3da87c12b353aee3a28df894e7094437793f50bc2003c5398ebb0f92145403491ed03162af416f843b281e24e2889c8ad0c2529ce53982510dde1784365800f0a46147446380691d76550437793f505c6530435e87af12713aee6548a7384a21bbc365800f09f229cc88987c90a2a01a492d8ebaa2e709bcade511394e6094437793f50cb60954365800f0eda148c28e8069170256848f6818b25c255025c0d09f298129ce12893f50de2196c12a85e1001e2e048b9917b14e613cc364954703123174a07843b115a22847fbc2db222529ce5c0825504a2196c2f09173119e1bbc9fa800f09f201a45398ff7083a4b0c0c586bd25c2530416f843b088a503c92b51739702094437793f50cb609542f0800f0eda147403491730d92062c97082df1f9624ca970c043007e1a1a8b9c6bd25852e0612886ef17024fd433086cb09f24b849c785150f9a4c6c2798cdd1a065304425831127822c8caea9172a7835754a7d538fa5c209443778b8127ea003c27c806924b647b40c58abd05be10ec2229414a4b74fd4171925aa5c309443778b810d9613e497084f30a2a334498dd38f2a9d4b8612893f50bc2003c034940f087a10ec0c595f69703094437786cb001e148c28e80691702496c665843b088a23b45698ea7196e33346498c712a0632fa92dd3f50ff6427e35e91ec9f970db4a078322970314749fa85e105be4b0c5a0c18b15790a163da87c10a5d095614288c104a924365fb8cb5185a097ca5047afa81e10fa259ca531d2512ae6fd853d27810bce61b8c391e12310212ac255117a0a1212ac255050a094435d85e10d96003c27c84ab1a261bbc1798731003e12cc29787c70f5e12c48f682f512520ddcaa992030646087c74f8c55189e501462844b384a212ac39886ef04aa0a1438287a30f7612c4ab8843311fa2b8475389292acd12ae12a828504a21c142f084ab0e6212cc296852f0f8e1ebc258909e89670a1445f84b28f53238426c44b384a24fd417985150956095438286cb09f237942598e9f299e538481d84332726135692d8ca685e7094435d800f05e512ce12886b919ba1fe417180688957095414282510d721c142f087a30f7a1eec6f287f50956427c29344ab84a21aec007851d27ea0bce8f6806884ab0a1449088c104a20a143da85e10f8214bc37793f50cc2095400f87c30f521aec382800f09f21cc4a7e91ed05ea562c486824d04660db4191951f088a3f2a142cb81050a1c9412894ed05e61c1436584f909561c14a8444ab8a2e232c6628c71199a3ac46e38e8e850b094425582f317021b2c27c8e4305e6094425594ed0e0a1b2c28b8285118a320c6498cb7198a3c24638428585e624dc5c08251050a1cc400785e129da007c25982f50eda344c6c1832306d2135497044b38d764b0a179d1e5050b12ac5c084f9050a3d3c392892e850b09442f084ab0e0606ec0da8b810d76003c27c84b30e4a0a149618b40850b12cc5c094ed263609442f084ab0e0606ec0da806f003e1aec007843d05e60a12259c2510bc212ac5c094ed0e0a1b2c65484f9199654ac2978cad1aa21eac259552b8a2e1e84af044ab970253b427c851d0a2a12ac3e48705118a5422255d52b04a21bbca76851d170212ac463870509f2233cac944ab97020944377952b29da1bc42f0800f195212aaa7cccdf262140fe60a8ccb188e112ca7c44ab8a2a147438284f9095631743d6951d285a1e5c9a9903eaa57094435d85e1001e4b0aa84cffd19992e06a7682510d7213e466e8b2d068e212c98d80192a121cac38286cb199a23f45c08ae0aa1353b412886b9068e2cb400c872b0dde24bca7ec2510d7233428b9cc6120562b846388cb722e6324aa7dcc5f27fe2b346b688fd199953b612886bb0bc2003c9618068a9a30b7c22154c98d324b9a9c3ce9f2a554c6e391872700314a563088888a13f230c27c88bf213e560c3dd952ea13f13e47478ae115be2b947a18ea71b2e29f4ac3909f2a7e3a7ca84509f89f2145ca688cb5213e31f40a58eb0a2cb1db428d901da81e0d8403a490d98c2243462f4fcb9886583461f425191a609422fdc5fb121b53b45708296879f50b43e883b1075605f420080f884a3094427983cf0d811fa61b783f309b11f4694a9386879f0944279801d0fd20f3c363826d2ac112ae27c8fca879f1fa412884f3001e52741e79165127213cc136872900321c9400f801d0d8e407403782f303524a54486931b095614543e8531b8a2e23143e7490d921a0aba8b2cca9079f24bc27c800f04a21fa4279826d293a1b1c00e9295203a))) (q (q (ReplayFast.packedGroup 6 0x390e9fa86689aa3152c27b4ceb8d861b040c185ad00e90946128892e934b1b2c2cb86c0929b062c69191ed087a1b249fa81bb0bae1c0a48ac2c70875228633492990cc50e9667580908557003c3bc425185561e5c34e87b9001e2284a47818903ce0794393956f0506094421e83a50ef109460f3877915e6094412443a5874a570a456c40128dd228615587970d3a1ee4007948f031222b43bc8247047e1b0c36493f50b6216e49618703157a078c45048ad8d3a1e5ca47877903122bcc3fd88ad0b623fcc57988ad00ea06ec22048ad863a1102450c1b901911e5e43892408d3b16dc43787f48557333434e82ab0e0a1edc65b8c71197e324c42d894d1bf51e3e22890c68d3b1ee41558705196e2fe465f942704be45aa2b6c45111d90aae66687b7055615b22c0c6630cd203cc350456d996e31c465f8c9310b60f3ea578e6886c3219c4b442ab8556003c1e782850ada1b0c36083610cd10a1600d818b1a4603b414286ed048e2be22b6d3f50a5b091c3bc43cf8f6e0aac467866d0c921ee43528b77176e32dc5fc8c71197e3054617874d07be0de412f8f35284e2a3c54a8a970e2a1c5c5248a3313e24dac1e180bb091a25b44c189a5022213842b6435b92d2274c1ad4377863a4fd21b0c779048e08fc44285ad15790aae3db8361199a0aac65b436192661ee41b088cf199a11641c5841d0d4a2cac5bb8bb7196e320c5fc8ccb197e30bc36f874d10b6097c79a9427151e34b438a87171ae6365c4b58ae31caa23b48be880d090212349fd843b19c606841638a370cb249943f54361999a1ee45958b77176e32dc6418bf9199632fc60a916b07be0de412f8f35284e2a3c54b87150e2e365c4f88feb1caa0f0c406880f1fb90bd6039928e8557320c6388cbf1926575479042858d92175c966827b887a11041a282ee84ab062c6774251863a10fa126ccb7177a32fa0abc4031661003e01988bf00662314007406980320624364400f8066094400786ef0bc2093429787ab02ae01a446586cb09f2390c3c78cdc849b094400786ef0066055c034825509e61b2400e85e10eda1e843d3951d079e24da0abc251001e1bbc68980330bc21b2c27c81571aaa14bca6087ab29e1055e128800f0dde1bd401982550bc21e843d286332aee149c49b86c909e245940c494be801f00cc12a8251001e09ec0ab8069049a556c497424d8bc213cc36481af003a063446581d50d9613e4126851529721eb4a8e8c5d285a57543cb424d89f214bc3d58e4282af0944007815727ea427c0ab825104f64fd436584f9049a5304a5c424d82ae09543648189006609442f0827b22f6003c9fa86611f7a1eac3d6954d003e093462e940f06c20064439911282af055c13dc251001e09ec9fa851d00d2427c128827b0066147403493f50eda0954364818b0f2a585c55e427b80661e9480e403391a60a14a62827b0066355412885e10a5a095414286c90dea0074297858322f61b2c27c82ab2a8e063404a82f52bfe390a17ac27b0066355412885e10a5a095414286c9003a1bd4155818d012645ec29785832a8e344c3658cd10a5a007c27c8e9f05ea35447c59203285e087ca7942ab84f600cc6aa82510bc214b412a82850d92344c3c8917b001e119ca60818906ee1f2c37f861300320d7c155437784f600cc6aa82510bc214b412a82850d92062468984670f2245ec0078376882732dc5fc8cad1d3630521bbc8a11fed0a1613d803302af09548de4033882622b448d8251115a09ec2c080690a2e095420986f509e61b2493e88c10bc20a1449487bd003a06340498377003e075404a8d130eda13e4aff82f50646480c07d953d00aa236446181572bb200ca20dcee32539104e20994c51159104e2c08069003a094445686f509e60954364818d012602546898517003e1db42f091a7126e09ec12888ad0b0201a428b84130d3a17843b6801f09e6344c00e86f504aa1b240c680950126469c0ea927d001e1ee402a828311a20f6c48a80fb083524569019548882709442f0876d0b0201a400f84f30a2e22b4689801d0dea0954364818d012a024c8d381d524fa13c413d9547119e1a8c48a80fb0825469e4958d830f9e57fc1b492928827104c3dc893694e740a4630441380aa104a48ad20302a522b62c0806909e609ec12a82510bc2220a2fdcbed191a323c611825f2539160613d825504a2178453985810f7655dc48d88828b03094400788ad1a2635bc0078251115a344c8f686bd14e617ec45685810aee0944689846704aa178400789070876184c16d89148bf722b41288d1314e617ec13d82550bc2003cabb85270c6613c4364818908ce241c7fbcff70875407612a82510bc255dc4414a7391a629ca73ad4d300d92d366618c19224e527a55cd2cd018d29ce2fd876d04f6095412885e1001e22b468986f5126e407455c85770b022e0437f8a73122b145c73a8914957355dc2938633298213c437f86c90c26062400c48ad84a2178400788ad00ea060c9614a73a13e184a48ad1a70312534404648ad84f609442f0928e8bf71db413d825504a217843db95770a4e13c436481af031201d42fd8467115a22847fb942e8bf709ec12885e10f6e55dc12a88828abb3cd461744d597d6097c610427b94e622f4539825504a2157446085fb0dde1bc436584f904f601a400e84f30a2a) (ReplayFast.packedGroup 6 0x2fe45db8b7716561f342b1888f1906334462e82330dbe565ca768c472802291452a8e0d1d4e54245c69539192618d45f0913b0cea45448078901039e3c5aa9cd57d157a47060c5894d1b46110c39382e90029291653c8ad315c23fac6f488fd00ca342c4338a4519c6189473ec1c70e7d3346007870504665754623957d200a3174803894d157a2e369688faf0b62503a215cccb02da003c6568cb70e8a2fe45db8b7716561f342b1888f0856559c9f28bdb171a311c6688c5d2a72324c8e08ae115be2b947a18ea71b2e29f48ec95090a22546c98780651a16291473e551b90ca15043c24e7d99c6189473e51c198ba50b44809003090230bc1f5904523820eb40fd81d72a36024c14183daaa73559ca1686892afa2d5c33393f501da0db4a9c8abc99a31c14aea86892afa2d5c33393f501da4b84170823b2216087443888cf050d2e36ab392cd2a56317480385b710de553c5c6442b999605b40078cad196e2fe43e68c8318ba566c623842b19a13cce801916a99a353b45db8b2b0ac6223c6688c9317c237a4ac94cd18e8a158c4478cd110ca37a45708ea71e653346a7687452b2e1b7c5db8b2b2b262b7c5728d9714fa14440328a4519a1564e3a295970dbe2edc5bb8b2b11fa24044338e7315a62b5c7a18a7d2a953cce759916a99a3189439d442b996e05b46568bf91996320c3e6874518ba53b4007959b188e565c5db8b771656158c38295d50e221c5438b916d085616c4668442b8e8a10ac4338f332a1110ae671896d144e10aaa76d1d9103a564a215c9c70fa6342c0c98511089e1c0c5698acd0d863a9c4fc816129da0b5c215559b88b2566ca00952b19de10ec2d88b4103120ba434e8018a803320c6658bb71656223c2409007120216dc4378be125a22e343fc8c9305ea50046d1559b8e0a5754abe9005200e54ac67785b11681401e24b8499291d401643786290a9e40125a0d2d116813c9ea958f27176e2ddc595884b10ce338c685819300ea1c0c8859006ab2f206ca72959399be3952ac5d3f51fe554e61709538aafb16e46a85519a7ea390c07a9518aae724042409572aaeb390c03a5573aace55c6a0794fcaacf20942d8862b0a3e1bb42f3556187123c5aaafc48129f9553e9fa82e32a9e1fe2aadc5ed0f09553e35e8440aa971cf439d81c712d22904312850b0b961d7aaa3d20311ed55063bf8674aa5f290431242958dd20a52a95d2cd29fb10f421d818329f9542612e8867268d540e2e8875ea9fb0b8c03a54fb807600e43c454f39a263fcaa78c5b10bcd4cbe229932ea61f1b8c9874eb989f23ae4019537986224de2926c6e9249a23b2a76c00b04b2150c3c454e58a16206c3af54e18bea499285ac8fd15be25ac6cb8ae11e864e4c9888e771c9e34dc2e68307034a17cc85a9264a9b717e401d81d3010a25b45068a27092253442a189cf09ca108c3f554d99506365c9a154d18bf219bc2738542a97f479c3f554399442143248ac495122926964b58d9707fa269469b542f8a96010a942c073287148062d8951682db05b466643d181da19a2128d201250905b61e8929304a205b44148779285e08e412193d51a2616c4a8b8c5ca85f311c62e942f046538de71b88fca85f11bc942c2471a2647ca900c31d105208fc90185b127a905b6128942f0d4a10cc0b683b5196e33146238cbf0e9a4a1414587bf18e2188ca5f8ae115be2b8c753896b1e26093472f920111320c1429b853b06520d644e989b3146a09a42d082d30fd552fe74788cf2ba94a161e8816d18ba4a14128951ca50b0fac23783ab0ed6091c85ccd1311ed130665e90b9112505b6a17843304a24a4c65b8cc5188e130465f8c2f090e0a2c3df874d19da31c45708adf15c63a9c4fd8f13049a1e1c50592010a6e14ec0b694bf0ffe4a120b6c267188e2edc5bb8b2b182a188c44c830506b2274c4ea8969127a342c0b684492ae952fe1228778a95f31146768c2ca947165c3f2425187a209446cf8469030650bc41484330ffe32dc65f874d088210f416384810fce45f4a50ca9f15c5527ea728296a85f47941e854158dd21b9c4ae54058d9206bc90953e58d2e33528e5c24523961de29e0c115007d4c6e3b5882b25914a3e3a787848bdf17bc2fc8ab11d4e2ef28bdcb692425362e442866887a324bc98d88230f6e1ee48bd9293251e1de410f8247047e4f542d885b900ea2fe46388c47157a060407480c91b160f441d6846d18b9362e07e8cb7185e23441c0825f022e2f6c02383e31b1529fe561946f14fd390e07a8e42a71f033477e538d88960dec213531b999a45ec3db87b92bca32dc65f8c7110b6233c6498dfb1a5a2b8ca5688fca5ab170403a5299946e477a949c76900654a3e8bd957c9eab2fcc6078f551881496e2258e28a4af503ca275241886623fa8d3c45b062a10ea8bdc92f114e09428b2d3f50d850f2612f83c8a2271b7c63150c7aa96348a84fcc730a7a32525c0c31d096e2e048f94251a13e09440078779222609440078779203a427c3e78af3296e344c18e823d262624dc8638abca227090c68994b6a18f2bcc124831d26260e9459c8499092e006284fd1e504a136b66b68dad29aa45f4a51501da6ee091c6894b3984920c7459c4ff78b7213dc3fa860f2bfd3f7696882eb043a16dc3fb834b11153e2e6e188fe9e4314c474dcea70499)) (q (ReplayFast.packedGroup 6 0x3fd2277c4952ae109563e982e702da104c3e286a516562ddc5db8cb7195a31c46658c830e8a14244e58255182a13bc52f8adf11fa2404425855b188e122cacb86df25fa3bb440e8ad31682295406e86588ab712046418c712bfa324c8e088a719a113be28487451506365c6a794e51e7e4cbc112895d12c228d486c85a514920dfc4a1853709dd09566658c830f8a31c412a8c470ab6297c56f95fd200646122adcc830e8a1f146388509150635cc6cb8d4f043e1b7c476865918ba1114065947684ab332c3e28c7104aa297c56f88fd1202212c240952b104a3344afe91c11925095620e838b0f8a31c43a28509176e2cac5418d9729ca1d7c3ff825515ca29f436f88ed0e7a06749fd425591fa2404425848119a2095462e43a7844a244a1b0cebd1ce50b9e0b684130f8a1a945bb8bb7196e32b46388ccb0e8a0b9c65f880910b60d8464183a7182a156c623903f24c6141c27e8ad315aa2b347538a9f1ada09343f288ff0bf24a642d0455b997e25dc65b885b0e8a31c45db8b77165610749dd8a8f15be093472f88ff0bf20cd40e9808512d227342ad4977910e337c79f455b9012479c77387e708a62a744ae8f43255d0e9e65b885b199631c438283a7188e26945478adf1bf633b48c243a7996e216c6658c710e0a4eec5478adf1bf623fc6498481129a156c9fa916519d65874360866903122af4845888500a616a41d3455b80e609041f6cfc918b90d8665b8cbf195a541466542e799961c14209897707da30542ad8c4706f60d849fa9165262e1b040b085b10b6e01d40be8181291e2af4438836505ce0bc481a84810ffe516a1b0cc47182a05b46568cb70e8a104c3e28c71176e2ddc59582f70e2a1c5c1b08ad31e864abc4fe86e5168127f656689f915a6277c38b871505ee1f4c65b8bb716ee2cac5a08d9306f6112c2438e291f0a4e344338197010a0e844e691a086c31c5460a8c4706f62edc5bb8b2b0e0a390436586e30d8639cc1b081611bde2b7a2adc7052b16209c1b58b8d2a9d0fb64bb870508261f140b683ed27ea4c5c360954d0b6255d21f6c4130e0a25dc4fe8c47199605b46568cb70e8a1f1417b806f104e0dac120800f2baa422c02983ed15a63a9c748855b10963caa2add16d0ab53cae039910b1266562455e4b4192ba423c4b488670ab50fb698785110e2e1c545db8b7716560d844ae8ae112d23a9c433934704a6099c15d83ed185d27f62ae958a92ef332c0b68cad196e1d1420987c518e2320c2848b4122de30544bb8f3f103a57aa4bbcb2b16ee2edc623837b0e8a25dc5698f4314aa284c9578d4f0c7618e4112894312c21ba406e8f2a92ef311c1bd844b0a121d1447686e712ee1d8c5408a8b13a2279432683a092ef2edc9978b2b12ba27144c8837b089614243e9874516ee1a944bb822514a2436450989fd1226073488d8174a2df1a94209828b02da2cac5bb8bb7196e32b43e28c711996320c5a08c47071614243a295970dbe4bf440e920706c22b4c5668f4314aa3a9c4fc916ea40f14243a28ae115be3d0c52a8ea713f645be6a78651246218e41018205268e23ec2fe942b039a45ba5a0cc831996104c3e28c7102da32b465b8bb716ee2cac5a08c150a121d1438a87172b2e1b7c97e9357103a2b4c7a18a55240d4d5e3a28f3f265e25744b488672ace2a3c56f9356aacf14245418d73240d553eb098f269c97196432880dd1c952d0645384130f8a31c40b68cad190614246658cb70e8a565c36f92fd103a2d045708adf1e8629546cb8d4f0cb223b410f95948abb209c2ae43618e2a1c5c2888e7312ba0d8447f4f2785c64c4ca008abc92ef14243a2932f044a257486c8a3513a20dfc49e853712ee17d42d24b418e0a2e3438a87171e4e16c45a086c8aa731184ace53bb9b2e2a0c3828809134a4aa442d8861175a2dac9dd8c6aa90f23a493195daa2df22e431d9231040608149a388fb10ce10bc2138963033245ba6c5d3f522ca1b042d88d8aa8a73cfc4ae50358d3a40d400b5447803e511a81ac8712b5d3a462dc84f71d2240d285ac2411dd6500404790b4a80308d41708322a76301242b853af8b722bfa95cc0e5257142d60468091007a010415d83ff172d403e2d892d0a00b25349d78014976b29142d887fa971b16e434e879700d12ca69e78074948b521c03a47cda21656f442593b08abb11841b582e304820c8a209c8a7082510ae0e2873e882747940078bf902da32b465b87cd0d4a332c209885f085632fcaea8b570d960ff45698ea7119e157242fccb7197e216c5db8b2b216a23f4754824c8857320c0b68cad19962fe45228c470e0a2cac5bb8bb7196e32fc2158c2f1012216c3a286a5134a2a3c56f824d10be3e8c8be8bb5226e074c51b88cf19263c5c1c491cd1426142ca708a9d1a6d29163828b2b16ee2edc65b8bf9197e320c215885b0e8a10744d28cbf196e2edc5bb8a8f15be093442f917d0bf22ca2215c8090e8a3cd45478a831b2e2c7c73b94e507fa140c3748ad0882710aca8e8c5d02da1f342158bf9195a30545228b8d2ace19246658cb70e8a2edc5958563281e55cc5708adf1e86365c20991d91fd649bc0328a210a1a1384509837929fa12546174cd1a09a514c55e4b8daace003c38282332baa311c8028c5d281e401c7d79538948b10ac60a8ccb02da003c6568cb70e8a) (ReplayFast.packedGroup 6 0x1f243e586f31a2648e47938d8306d2311ca00931906f61b2c5db8b772afa233c55e8c2f015a0f846768ae115be277c44e8fd31c763cc291cc17717b6320c0078cb70066331442887451bc2305488d816d0f961b2c8e08f27188e48e461788cf263352b464992bf8c6a425291cc37b01b60f846768ae114aa277c91c527da23600cc8e095170b623b62790d1c30c5e18143fa4d5985c64c4a0bbd11b02da00cc3e487cb009e47042058cb7198a21440bb8cbf1f321c14aea86911e4223cc360859723863adc54e8f431d4e35627ccc8011d1e509cb0d8ae104a60d4493e4f219f32003c0198cc502ee32fc4008cb710a205b43e587c9009e1a449038fb30e0a1b042cb91c31d6e16347908a9c9f3300cc6628177197e200465b816d0f961f2488d91c10816013c3798d131b060da47cc94ad1d1e509c570825324fb3d0c98c82ba9f33003c400804f0d223e6410f83230576233c57dc34304360a220bbccb70066331442887451bc230545db8b77165605b43e4911b23821a9457d94ad192649f43ff882f19ea064c37a81f9264a1a5c64186351e3e425429f8541188e060c95f9257019630bc68280c114be2a3c8848d311b9d030628583790e8a18d484a8a831a9a08b47988947021603044cb913b02ee38340e58ae112054c968e08de1182a32dc3a28afb24fa1ffc0b680330f961f24a568cc510a2013c90388fca4fb324c0b680330f961f2488d94ad196e3314428804f001e49f434b8c830c6a425462394b71e4f117c68983691fee3c9a93ecc93295a32dc662885124fa198c6418635296e311c84ad07b212949f664994ad198a214436586ef0de6344c64186351e3e14c42c68615238618bc93f860514ee1fe483d82e3188d2bee0b680330f961f2488d91c10816013c3488afb02da00cc3e48691196e1f2c88d91c10816013c6f0800f24fa55f43488cc510a2102c02786ef0de6344c6c1836928023c9c55e8c47022e056c0ae8ea503ee368c00a862f17621634617853119da3aa46eb4afb905e33d437a81f902be057407881ab1b462bea93ec8f708be360c23985b10d8e568c93e815a95f718bc36386c31aaa2bea94ccea71cbd496634b8662a40f2b845718f431d4e3c4c44986151ab31d144288eb91ab13e663a288511a9a2a045418d53155e1e147cc88929cb333d447b435f906202641af93df0ff6182c4454de1a23605b401987cb18ba11bc1ff920711ee378425c83ab0ffe32dc3a2821f04821d8403a8a810bb235b472c8e8e9bc30ffc6f082371c3611bc47b882f19ea20c47f380e92b4616e49414fe783063f9c522520787fe11bcace8d12a3ff23dc8d880ef19e947060198936a34718bc2c65185848201d28b7caff2b1545b674c8c32a23700cc497439387261d8a872d08b1dce51ac9a950b584de515281fca91057540de175821c836706c40d983ac9e6732041df8c849e5732441df8c949dfb02d4070403380663332773c69725cd3a464ae8e73a1b251a449e4dfb904a403a6f7c24b04322ed2675c1830d8e1824803843c99a322745474b8d868a10f25c2c6350e8a3d0c7068ea71426404c6af93251cbe0e242818efc96830b6c21d49fd95322a024c2ca992945227654189dd21ca292242fc3ff04820aea019d1e500651f364e291e6882752b474e8c9285cf1c44632425594525342019c16d0d4a0b9c0198cad10be332a019c2e702da104c3e2825516562ddc5db8cb7195a31c46658745139600cc62387cd192614f444e898515c22b7c7a18e0d1d4e365c4fd89fd1d724abc5a3867b1d7a14442c088671a16305467181c92a1d261629e874513962edc5bb8b2b1202400c24089fd18ba30bc52f8a8f171a19ea44ec53d0d964fd417b889d15c22b7c5728e0d1d4e365c53e8b470cf623b439e886703864ab244ec53d0e8a272c47e890120063f8443389fd12c6297c53b89850c3a1cf48d181f1211d1f360198c4708261f1463882e7199632dc0b68cad0e8a272c5db8b771656095432487d30d4a19b444e8f3315c22b7c7a18ea71b2e27ec4fe8eb9255e3af42888965128e27345a08c150cd20f4407a95a31d2216c403a8ff5157a0b843e64b41932e0deca87938d142602fc0ba864700fe002c16b49fd9506365c9578360913b311c36593f50dda1bc4413836b18ba003c7998ae115be3a9c6cb8e911c820904ac490b48067104c3e28c7105ce332c65b816d195a1d144e58bb716ee2cac12a803315c22b7c7a18e0d1d4e365c75c92af13fa2e1444e8c930b022d1c7198be3182a219c3208feb1e7e25844ae894312d208040df8abd218e1cc4691489d84aa32dc0b68cad0e8a00cc5708ea71e863ae44fe8b4123822af444e8cd09683104c0b68255199600cc56f8d97196e32b43a28ae11d4e3d0c75c89fd170a2d044378871291e079c92c4b4182da09540198cb7195a1d145708ea71e863ae44fe8b41157a062c6d1900712652e1636593f511da209c1b584451e4d00ce12a82e708261f140b688fd1202212c2408cd1031625348e091ed0e624fd4863803303ca2e14350866299a341346688abd104e3fd42dc93f523fd2e366e980fd04a649e244ed56f113a062481a4b4185d634ec81b87f70b6e01bc3ff958b1a9a1c9c10f8b252a8527f62dc8e9103061bc4363409d814602745d085a58a7a15ba2adc53d208500ce0198f7923fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1d41008c93185e0da41c09401088a23ac5698ad51d4e4eec5094fc9995a4c646628ccb1022311c270873710fe2204a4781bf18ba212c65b87450f962edc59586cb11d22b4c56a8ea7285630547e48c83118e324c883824d0f0a0e1cab04fc9996e4c6466288110d9623a45698f431b6a087c3768fc8a8574c64662881111d232dc5698f431b6a1cdc0df837b044a231c40888e915a63a9c56a8cb70e8a2edc5958c9325d24eee12687850c823c5a977d3172b3e1b0a270d3190f961cdc2708c5d123e32dc2c4cccb195a331465f8801109a311c14586a5134a2abc44a83510b121b2c36186c10b2e34dc54e8a9f1e862b546da94571f3a087c1ff8445076653ac25281d509b116266628cbf109a32b440088951126332ca5c8ef70b922b4c56a8f43153e36d480f8d3906021622060c0dd0181138639b94c509c133f6ad482b7291d287e6178381224913866569319198a332c4088c47196e1d143e487cb0e6e138436186c10b622324617838118ba231c6498a1f182a33f48928c8299fb50b41ff93bb19fa12940ea93c2a24b1b7c9774a1f995a4c646628ccb1022311c65b87450f921f2c9318ad31e86441c75c942b190513866569319198a332c4088c470f9632dc36588e9143e2b4c7a18db5043e138462e83ff28aa4492883d107192513866658cad196e4c6466288110d9623a45698f431b6a3054112822d06f62b5478987450f92158c3e5828b16ee2cac39b824d142613844638c93296a19044a1800d13ae28841ac850d0c42226a296cd1311e614b2acac60b0b79564e3348d991b3e36a66d488f696470914591558997ce307480b8c58aafb1bbc72145898bd60b442c48358aaeb025400e85b3031a1b22ab9d1f30d860c740d6c1ad00e9559e62a874518ad540e2e69502aa9f30343a28c0eaa87344c47a952384825712a8cc81719fd404643f9010a8331a7ca0c5505a62e0bd4a0254f186aa3022a02c5b9262e5014a234d8b9b16528e12190f8a397165c80f51bf8e9e1d4449f8f17237e19d28c0d4db2302390a15bd5af08fa023a157c7cf06c64a4ca2a8703036a06bc0dd82af09b21b243f882b6a3730ffc8e55009812e16dca4e87fd0fea0bb4415801f0c6640248dc501f8e9a407a8c0d4db23021b0c2c3857d2945536e37893f5242656c487c54a382fa484c58d94f12b5152762db8afea93316dc5a2548d8a8251de29f8d30a8d307640f1815ca8b70ffca914f2d996a329c9e98f2c824f12840938c2ca8ab16c4a46542b8d8216c43619317277619a433195a9110a1a5c18f8fc924094f0e1b484d8a7774f0c7215357918e1cda992cc85192a38d460b531999521cda984c4af129a0232534c1d5035229a293ec6c30cd2077ca754e439c861b0a921c7f7173e1de291cd30915a545be2db916ea40f19043898ce69d233fd434e4bad8e8a1b7c4768ad31e86539456689f914aa14246a792fd0ca2196440e88b90c7210a42138197040a3a4204ecbad013a2e628e0c017003229ba7fecffd18d144e667387889e933d24660511b8c82339a7fecca718f657f46454f2798fa31dc75d8c629d3712b4826808e9c8753ac3344e37a9324ffa6f0c5b92939368e9ff8c5e9b3301bc7214cfdaa3201d25dcc0ef2361224608b803e8e6f004c666458581e24dd2126cd2d1e2621549a38329112905de791910882db21544488d9919c5030606a8f308067568c334401382da32b488d816d00661f243e5828b1bc205dc65b8cc5182a2f6c42880c1197e200400988f3049a320c2c294ad1ffa3ecc27c8adf0cd225ac9028eb70b2e1b1a2c4d265147a2762009c033198a030465f880102ee2f6c6f08c15196e446c0b687c90ac61f2c145800f2382004c1268c8311ee161433184cd295a16247cc424d90022edc5bb8b2b049a509c7d9961b15c20ca47a18a55110e4d7c1ac913913a909364008851176e2ddc59587050d82165c75b8a9d153e25ac7a18a551d4e2b8c5578d4d110e373c47f8893044a0cd489c8bb8802732fc65b8b7716560a2c36586ef0de6344c6418d8305ee0da406d824d0e22004a126c801284e3eccb0d8ae106520d647a18a5513a64d7c86c8d7c802732fc4008cb710a21d145db8b2b0e2a1c5c00987370ec22a046908d6d1aa62a6447f824d1b9e4fe419a94da8e6f18e465f8cb710a22ddc595821f044a0c8c89b82c7144a34e42a18e9b1539004e65f8801196e21443a28bb716ee2cac68286530a0629446b68d5313a223fc1268dcf06fa0dfc00940c1996e00cc66288510e8a05dc5ed8de1182a2edc5bb8b2b223605b43e48f270ffe33d441881930dea24dc03380c119061cdc6238585295a324c84a88fd0c8218fc5708ae31e863c4c6a690f119f91616428868916ae19942c29205240e38da39bc6f519d63fca060c1930ffe21443a28bb716ee030462387370c7218ec8038a811ada23f438293171b45401e3a292389b472edc5bb8b2b0e0a1c5438b86c10d8616dc0be8181291e2af4192820119c91cde1bd909520f627445578a5111261cdc6be40c181b6064c3ff8745176e2ddc59586a503063fcca278705185e368c64986351a0a3a640608a5e9b47368c363900724853c9e88d8033001e470479386ef0cd252dca8b85b12b4548e66a68f310ebd3c9e93e817717b6320c8e0800f196e00cc66288510e8a378460a911b02da) (ReplayFast.packedGroup 6 0x338aaeec8551de1501612291dd1a7a20b4a0255d9aaee573e1a38b9f0ff5570e61a814907aa22f462788c32b3f1b7c6288c1d18c218d498f8d70aa17313c36f950b2b3e208c45a877109f23d4aa85c6df2a16567a7a9cf5327fd56f6a858a128c0f35542c584f50c0e1582accc5310c2a162a9d3c75d07413cb61f08bc887ab22f41ea959919723cb45668d6d274d56e665d8b21191a535431a91250cea447480c53a7918256e29b2d3a726c956e665d88c32bb90f56acc95bd07aa31246428caf27c2305c3a288c12287333c64a94dd257d0f56acc95bd2a4a052446091bf07aa321c6648cb1192e3064408874506f644921eac3d522861a6c02795c2a2873ccc36f91bf22863cac1df871118262f64adc90a322ae2b4aae1d1bd23d61652aded599118256f46248c85195e333c64a94dd27c21d1431a88fd15c2284c1c0830ca2871b7c99c8c8b17a6535c8a155bdab3246fc8c0d1811c913cce7998c7aab770c7403a55b1818a06ac07c5599925a315c4609598ab4322e469583acab33223c49688c3186a5664627559f98060dec62f93ff15a6284cacdc63518a156666308c5f18aa30746288b09172a2f846b855838e8a1424a5c53cf88da4f3a81dcc851872321c7148c209aeb14f43118d748b1310cc81d874d0b122b844578f832b9d558649494eb18c14f2e65a8c8119561d14ab04f2798ee4f2c7935485a90a3c1aab0cc9129a6532ca1a54b9a2fe1942a46c92918b548c6145809c85cf24a462b409daac20e2c494809d18d232c4a6b8c7b2152322a04ecc6110a2027461d94b9186d027642887451f062b847a18f391c1a3a9c04e94fb1e4e1e143c38ddf24620b9c6328c1f291a4422918cf391e8614246a78ea30ebe0c2410183812462284aab0c927188a32ac6378745124e32040938c9114be534cafe55378e22376aa75c851189a3144a5cd3cb1d752e1661a8c6118aa31446278be716122e5462c8bc9293e20045c28ae0a053318462a8c51183a2f9c88b90290e22537aa5ac92318ad48ae06a922aa29f453c6fc54a98a7a4f2c6eb540382c2500a5aac3df16a950aeaef8cc8a8330d2414453e1998e2144667533999562144658409995220b7404c9338a7770254add5325a64a2f729dcc5e51091162675385890bf5468e02180912345485e219884d1985362e4918c5a8843560c90b843320761d3440191131b1610849808c7688431d347e18a8f1a5a365c4b58ae31f3a10843f3503ba076323c45a93c4a42f324425094d3242d4ed678e878aa2270b9c88993a2a6af3a9c7068c770e222d1a98ccc45192212846378c2d090e384a8f7c50918e946fe8df8c4a94d7325431a8745198e2eec5bd8b2f18e6142429e86231bb629ac6ba870f0e2628b45158a831aa6353c3af8ebb061247ba8e0c015238139267248cb0a60f248c61a4e498e8a33246439127192e204436f912511d20e045698c331e8629541f88db50ca6087c72451bfaa6e31121eac3d518d232ac63d950729ae3c2464543d591f23cac79983bf07aa31bca698e9c9f8f3f1c73751819186402458e8cab18f6541ca6b8c8b184e214431a9003274638a45708ae51032113c7068a7d1d3205da804c8f91e563ccc1df8b271766534c8048c2c84af03cc204869904ad378e28483ad0756032c10f8de2a2ef085c020414991a60522804cbe120053f2629e87112085362e61d8d01a60e37e267ece5719be404a546d5991871287e64b885b191d243e9da8c18920f52a4658488398fe216c64345899d4e37e462644e187021d1431a89cf11764734696850b0a061e143c38a0b0a82099c69880d319c505361ef8c1482934c642708149198a32fc7e4814d0f7e31c49ab8ccb151a32da242c8c9185d05365fc93190f9e05247e484e125261cdc4638cbf196e311c6628c93029a2324617825f202e0e045478a971b2e27c4a2b93e517b60abe08381b587c60f1a0a6ccc51996200c3a68c831996232450f41498e6e531427092930e6e052498b8cf30d861b042d8814d1102523c0c3817d157a01d411e90f8829b4c640a687cf0e6e052436085b10d8633cc98b8ccb09c24a4c46488c719fa324c3b59213230205f40c08c83291e0c943e886df0909053639b81490d821b0c679931718ba332c27092932632331465b87bf1b1631c464181b5109646e49ab8c930dbe05320dac5b119fa484c3f8817d0302523c55e84a32771052639b8907029105363118635188e2edc5bb8b2b182a39041bd8ad315aa29545098f131d024cb48a887510e9e0c14680414998ba138494993190e6e5154a6d82af0f9e4d5c2c48883291e2d8425291eb0e0654140dd81b5035e158426c81e9283205240a6858c9107232464994db19065154365832523d61c0ca8281bb03721584a0c93e1090b311c61783810c6a2fe46658cb7176e2ddc5958c151c82112c1ef8ad314b2243c7068a1301aa12148df45898b6e220a157c4e12526536c64194550d9631746658cb726321cdc3df8c71118e324c31a853d20120abca4784a50e0646e40da81af1c8207a456980fd22ed0abe94994db0e6e128c15744e1996e4c6439b87cb18ba13842c48fc998ba247c39b44e198ba1cdc48f8c5d0e6e138443f8881291e06fc4258cb7195a1d1498c87cb188e33145db8b2b199620447e493170d861b040c3817d0b621fb455e88c71192)) (q (ReplayFast.packedGroup 6 0x16266288711257d0d7e41482510ee5026604c88290ee21dcc29082431a2655ca04cc4110d36230c02789290c0e1bcc37a8d1311ea23cc1af94011e4202642ca8d550ff5138646088c3036a24a462b9447029206d49bf8929178e51dc630843308121384acd946f0b124f9cae18c3b1836310c5f2871129d1570e7c18adf12d6570a2c4d46f029206d49bf9447125251dc63084e12bc209142c455e18d8255dc3bb55c38d82165c62c901f0ffe3e24aa3546f829206d4a23937f12522f1ca3b8c6109c251bc303c69b0d82470c303559b988a32f4a57874d2ac3049c56f5477836a24a49bf8f6b18c251dc0da892918ae06d44948c51036a24a49bf944718c210cc7c18ae11ed6313c31a95bc978f23044618bc697af4dfc79781b4978f511c9bf8bd7178e312a5ebc1b5125231449bf9447036a24a45398c612a662b847068c4f0c6a2ffc1c0951117ae2f525ffc92918392f0e5e18bff2a23041c89d5093894232445ec94d321252f1e61d9511188a2f1c60d8c430e223c94737554396e230a2a3bcc4118765444afb48838bb22112270c1b51252511c9bf86cb11ea220c27088c3118230d42048c6108663e0c5708c4f14aa0eb40658e8118a151be9188588978b2b8452a95a089c3220c0da88f31a2605242708b85848e1dca270c883036a511c9bf88c10d9624a427088c3186a10cc62d8c4f18a23e0c5728a7d15c23a9c70686350e2244ec93f90830cea2c3430d8b851d3230725c2cbd5178a2f4ca3b934689c33a7c68982f7125232c464b8c871976312c5998b7f177e2f7c66191271992485c40084e11866550c5c244e189c21c4c72348839186220a9e5cc8d29d6322a793cc4506f64f2a6bacc871aea3322441c1b51a2623cc494944726fe0524a3795611182318461a84332aa6104474f8f6b1f062b8456f8a13024e566c0278f271105566e2198f831d3e2b7c093959b18fa31dc63f8c7b0e223e62a37d37f036a23cc6898929029251bcab0cc35153608caa37c1b50d9624a49bf94471d3e2304a374f278c6a3234ab08c8a9aeb32c464b8cbb224e35d463a488398fa321c4418f2718f5555e40092fea8df3dac61a8c4f14e6314431a8a4913a22b7c52895330ca62f7c06d8c18a88f249c0da537f923606d27dfcfbf18ed06d646081b4a6af3ab484d52cb848a5714728c4d10589287e9428245058a0b041b1828887ab0b4c71e41b582920f5450f95c30806248caf081b51972321464a8cc7199e53749f0863511fa3c145708c7314aa383475380ab061a321431a86750a7e14c45bd8b2f07163a640858bdd0d364f9c8f58bfb0b163e8c27c893d1d2619544bc86e101bd06d60a483d52b86287c20189232bc24a140da8c8d202a324464b8e51158f21445af8ba1162a30ec7148ced089a113c5708adf1d4e365c77b88e9191e1ffc40b91dd0ee625845f682471d663e8ca23874f158e02b44a141b5918606d2775ceeb2b4106d60a483d52b86287caf08b5b1bce230c0da4b5b8806248c6438c7711862d6a72dc6411cb54a1611f92caa25b13a436f87111be614440bb506f8f060f2a5adcc3918fa2c445ce8b5b184232046b8885115c22b7c7558ea71b2e239c9f38beb09aa3acc7d193a90e9e44b253fc85126ad06d60a483d52b86287c20189232bc232ec6259127190e332461986df070258540da8bdf20de541453f8ad314aa3a5c27c92850ee220aca374a7f91da23a422287ff075a0eac3b880e5048e08fc2908a7ea0df0e0464386df177e2dfc5998cbb294a31d438787130c4614f483741b587022efc5bf8b33020e033c4f493e717fa097c0da40cf8dbe35cc6cb8a491d02239c3a78751019e24f292dc5e10ee1287e4618a1ea24718d49bf50ab88960dec5938b732c0a31bc77690ab15a540ee26482c2a0174f4c5ea8f5b9dda376471a4bd7abca2f5a2d2ccbb0b4a58525e6cc7d190e301c6108c81151a2f34428900b1525287e7b595c307aa1d5c50f8c4919722cbc5bd8bbb190a325460b8c310c6a57846638923199e53749f0951f228635c484c95911e0a10343a88ae1210233046398eab1c1a1b2c54980ab0cea2f7407e810d02163c5c34d804f1f4e0c94a1d81f71b71287e1ea81492bc2584c50f8c391876379c6254a1fabc2584c50f8c8d202a32446118c09192e214492d4a1f87aa5784b098149143e31f46f38cba943f0f543ab95e12c26287c7b595c3029216947ad8de78c6a1b7c388931f1bce39a27adcc07184232042258d7110a240ec56f86cb13f6448c7c245a584660a2c8938b3316fe321c60c8cc90dbe3bb45698a551e72284c7ad8e351d0245443a7875109f22f7c065893d0ee2255c909804903f24eb463a86230b494eb634d93ac943f3dac50f95fb1881287eaab8a1f1919555eaab8b2116d631f49e9960caaaf555c6438c07190231fc4418e690896366c7ce55578c6a58542198e6915be365c6c08f492aad5856ab48cc30e9a4492b09c9232b8558366078cbb18521c448408d70abf730eca888c4b2bef310caf2c7112131287e80a8c231812325c50f925aabc324b4ae1d5c318bd42ae52a81d121563a4a844c0e50759074629e863513be383450983a12bfa19e43a7875101aa0744844506f815e29e4569874311d2144427481f3102e41ba057c63514aa38347538a131d0219e43a78751015e34c449f878b10aa) (ReplayFast.packedGroup 6 0x22f460189ff080e026439888d3048a4a1414482bd06ea0eaa4ffc1d10132313c2c488bd1806255438289ff2462570c5e38c6093ff3324ab095e692ab1624b0146179ae6365c7758a488b4b3b34758458981322484461870518a218d4630902715c255ac50942e795c203f453041d185ce311c65b8c931906185c35285a50e8a1d346568cbf0b122554666873100260744414892b165a57fc258920083a31d3465f8745195a2ddc5db8b2b19963c9c41181d092ab18d46238b2b0e0a0e2c48f8ccb0dbe39044ff914315a516961738c471906324c31a8cb729c216261738c5c879b32c44148cc286ab06040de42e78c2e16241aa82e706aa323463e8c41116a1c141c5814b1972315c4918f55201627fc77695c315a631ac52a8e0d1d2e159433a4355916e1c143a28f53079a24a41aa8b4f18762c1461c8c4b2bb6420447e8851125a31121aacf53079a24b438285a5192e324464a88511da60d522d2c8b51ea60f343a2892d071608cc5e687510e9e22dc3828c1b025a570c4aa87bd0b4a3ff645a8ccf198e3c1463945a58716169436f8de722460ed442890aa98370e2c1198c1b0f7a3ff45978b7b199e331c9f08bdd1e0a23f4570908114aa383436e95bf2276143c080907c9ffb0e2c2d286df1eb6448c4288bd8979b1c1463b8c871902214447e8ae11c1a2f345424955995e541c7fe844b12a9306e65795071eb62f4a1e6cc35079a31425e1cb9f0fed0f367a9838b27fe08cc45a874d0e8a24d45e195c318361ef41e693c51985306e6588c1b19552f0e1c5823318c231543de8bc318b14ffe7a98745124e0e2c11987c307163154a858c5e9ea7248c48d8c4f0e0a30d46288c5f0e8a22d41c586df27fe3d4c4ff8ad30056450e52a8e0d206619d22c4c6170e0a16245b58c7d16423234620863506f6315ca5a8cbb20f6284c50a8a7715be2b4c4a895331252052c8eb8cb88b13185c382838b0b1224b44919143192e324442888fd15be365ca78941ea287248c49687052bb2450c49482f3988a312c42886351892576c8df8e6905e61eec98f5143abb2248c49689292aa64f848a155d9924624b4382838b1902321c42888fd15c229fc6319563179b570c1c588c3179956d671a8bdea2db45b45ef559b802a0064ada45898b1230d2aacc26704ca54a22c4d59b189e55642c455c38d36013c3e3904f0e6a07940ed8fa68b13318462d88510b112ad600a8019002e2ad2aacd5591236317aadac0171589566eaac892718bd564e2ef862eaab330d46278c512aa718d483c55378c7e14fc7af552186d2090c7c1538b8a4201d25ebc5932716165230bc0991906311c65b8c9302920e2c35295210e8a1d346568cbf17ae185c79388e5123e20a462194d704661dc429082431a26545a793ccc50e9a32fc3a28cad0ea21d3c5bb8bb71656332c22586df11da07445698ad72426295453e81931d2e454449e899b14323c9c2e486230a1d185e4958745195a1d3465f882316ee2edc59586a51996074636f844b0ea21d3c3a2837b0c6a23b47ad8ad3159a2b5c52a8e0d13f229f474b953322a213e449e8943127e1dec4cd8a19132a087c79385c92066143c33c81d10c2e4714a3d950eaa4302646418c472a422f5aa99c0dd0dc2194aa90cc930c6a32dca70d0791996538448f8ccd2baa214484a5511a0ca53ac68590e701ba194aa75c815045a3532a70cc930c6a41e4665892b1989535e66583cd19594ace31b92b292bf218c4af52cb8f464b2a962c4e9258951de47c953288fb061c23e452d8a5a564a9f1c46d27c550c631b9430a42f223c90b52df88c64b7a8ebd08323ad4ace01392b2a4d30f8493452ada1064ab2069d13701a52b469548ad0a21f2c648874ceb88ba33aa965c7bb2a413f9e7f38074a00b062c8025033807640ca7c3d2a91f0d468e1f592caa02300f48d1447da02211f28a5c54122952ace9548ab286b702841ad546f83ba556248cc01912313d661c58f5884c71d441314fcb80e63f2a7dec0731f79519e33095eea8b3007ca33534d8d9a4d325a8c37b16a1161637885849d37220474d485f86d2217a90bc77d242d511e1bd95b49223244498b53cb8c6e5162423c5e5108d4dfe3778662a5a71714a7052bf87d6386a0b4c09702d149962e29264a56f198496952b583aa4ad294bc4f3252d42a619092b6a0f30dec36f921b1dd93e0e20590789e4f18d46be873b0e861c4c0f94ea39b1a143a621c8290ee52f5e04c8c5c84c72154131878696e3214c67144e18e223eca0dac8230d3902760588912813323040da892918ae511c0da84e112524dfc5eb809902920f345b888c31252316c62188511f062b8479c8ea7189a29fc04e8c550e8a14247598ea2988730e461d8c372a6e30fa5b8cb7118ae306e9e594eb18f6535c8548c6896e33c9c60943cd90521dc4aec877281331384a23937f036a052404c835f16e210243038d1311ea23cc1d683ab01ca0c4411d8d030fee023c1e64b71836a2f5c9bf8929288e316c4618c3514e62f1ca998c7d191a53546148ae10c6a38345b84bc7989e31444288f8315c238345e49511183902665eb937f036a1384494944702922f1c04c8bc3925230d488b88290ee213e449488c3189e3e0c5708c5114aa38345e189c11791026604c9552978f2f5c0da8929288e315c62d8c55186a21443a28c4f1806))) (q (q (ReplayFast.packedGroup 6 0x2dd2210c37914250b2e2108c5482133afc38887450c6a3c7c29f85411e8629547068ea729d60b2ca889533227654247d1896119c604244a1442198a2315c2108c5b189e120c63091170e221d1431a8f1f0a7e15045ad8ebe978f1b845b0c1f10e792d6e5ca8b091c1a3a9c89d8dcf1a6244ba303c7c7009e1a6c5eb860695e332446468ec1192d2b1e5418d732a21120e48d848318052a9e2578a7e923b24740c58aa694ff0624ab780930e564c244ffc5b900d1247644082e91d3616e43fe44838906317a339cd43203d120e62a8c5118ae313c31a842116a62e549a58c5b06fe2044a4d8ad31e862954a9990068843249c6018c5f18a224846308c4f18aa223c009841d18ae1b7c2108b09172a2f846e59163039e489c53c44218c6a1b7c8a58b0916a62e545f08dcb1cd20ce419f8e008827240447e84811096413219fcdcb0e223a7431a914b0e8a0de450989d1091a29e4540954a85e7321c8938ccf1866409436f837925d107462dc82eb011905b67958c8a824f52ac61840d39e66321a057c7bd23b902667bb8c548027074404c8c83192632dc60a8635015e333400995d501a61d143a68cad197e049c66586df0cae4c7c52f954111f9034e04c80af199a324c65b8c830c6a311c0e88c1505e6452caea801301a605b4495846f06be331465f8e8f1e0a2b8456f8c711d563834753896b22760cfc1f592bf0756091c68988f72b461ffc8e5433f996e19d429f8bb7165630bc1c084871d32405c69883c317b62fe41ee804f143d05b66418635196e332c06786df185e0fac942861714be2b7c89d95fd11fa240427080fd18e221442408cbf07b63314411837515e1034e6498c830c6a32dc65680cf185e0fac0698ccb125611bc95f8cc50756032c428821f11fa2b847a18a551a9a394c32940d3992618d48a58b77176e2cac36f83bf08262f8447e8fe11202219c4b48a4101a629dc93f95970c49034e6b98d9720ca0d82067c38120e902be179809903a230546498485188e0cfc48f8cb702da1d3465f8925198a1d443a788b71996320c31a8b77176e2cac06987050e2605242108bf904be033c5ed80af0cae27a452f83cb0cf2120c200928489072cac5db8c4709063c5c05695051579195e36f8d731b2e4bac74b40af8e261c3c36f8673021602bc49e8ad311cd033e12f863507c6041c06789e9078d10861ff83752809034e45b86df0eae2ddc5db8b2b1e1231c42108bdb01a610041ba8bf881a722dc21087510e9e1b7c12f865714be299c7068d9713e229e479b84e911d21cec79188170c360f2c069947a8caf1b7c78487510e9e18d433b867502161dfc49e8a1911ce2b4c56a8a551e263a8c74b44218c6a2f1a1bac7bf27cd05b62428c83188e0cfc48f8ccb0dbe18d465b8b77176e2cac1c08a4913a2297c53b8a8f14a22b3432980cb124a331489288ed09d2144440b84451a1651e45fc8d5f02da3aca19fc485196e247c1c08cad0e8a320c4928ccb26763312179c09918b9052e12292850135049e414825106be4a4c3bc409b858a0b0419f82888133074404c870506ea24a41798403024e31f4646814b1972248c65d81db1ae6365c740809b11d9076e56f88c31239049e1ba81d105e6100c0938929116a026438287450e9a248c3988421192a333c6578cc1125a37949f08ffd11fa1eec57092851ff238346e2942d0e6a079c0ed88c309b230c45b08e992b862f72210c1d106ea049c17984211186248c3a68745116a195c61d8c3914fe30fa32bc9230132379449487310e9a22d4382918113fe325c6489015191e21449d187ff165a57fc9218cdd0fee16c45cf865693ff27fc53fc0991bca1cc43828a7f1c2e4c644288f05278a379c88992930ffe490a53fcde50e62100c3dd92851bce330c9f38b611b8a3fe439a942d03ce076c26c49ff94fe31da210c92d06e90bce0938929116a02643828c0f1812301caa7892d182e304c36f8f09180a1eec98f892318324504734412781321c140938c7d191a18d44918cbb11863104614908d1239049e04c870513fe24a4491892d024e30ec1798c38824f230c4948923125a02643828127192a32145978bbb199e4f84618863511fa452c5708e0d1d4e02ac33a810d021614fc6738786824f248c04c892d1bca24a43988705024e2e8464b8b1516be31dc648901518463cac4288e2927460e048018c8b089a113c3ff881710062b844ae8c8f142643649218201001e2b1a093c923013224b46f289290e621c1460d8a7f0c6a2d6c3dd87bd2526385c09384212486214478287ff2225385ea528cc896b7379c31a8c330dbe0e049748e17297129fe6438c8118422d6c6b887bb15c229fc6314c1b9c9240247998c270c6a0e048398d70980329543294bcd9d4e17ea093c127185a2fdca658a8f1c9927fe04c8705180230244968c131246306442888fd15c22b7c5728d9714fa24a47068a55180e305c89686df27390dd662b8c3506ea1d343a288b7116a026438281d113fe22f4601893518aa234c1af8cc3052e56f45704bc79d32033c52f49ff9242249c62788c30e8a31543da959f18bd0dd662b8c3511860dd24aad5e718c116269138ae086eb0dd40e88099189e162445e8c0312aa1c144ff88d306be316c63095e715c23a9cac44a6197ce405c60e49ff86ea313c2c488bd20510dd60e88c4f0b12) (ReplayFast.packedGroup 6 0x2dfc5df8cc918662ff4a2586df06f20f7c12f85e907863bfc4f48ad31ae62924474932f053a45443a787512a31280e75794768d3b06d4055869d0902004c68a95708d3b1c4436f863528ee384c5708adf15ca4c7c52a8e0d1b2e29f43dd8da71d0244ec72a8c0518de037406d88191e4512c60558013036a230c4948a031a2a503ca7e8499092e0a2455c8c19186612c4a2587050d392ae60da80ab118624a45614a0385d608e455c8a031fb91a762db869c95871ef431a86df0cae1c4498f8a5f14ee19dc73486750e7a03f442894cb03d63e9ca484ab99056403a501d213281e4eda34ec6c10d92060c38144b1881a1ef436f8e1724322f7c027903a815718d40da89290026230c3ab8c17165e333ca6e8bbb16f6331c9f08c3106f23c1447e8c7315c242047558e0d14261b2c36e86e101563a6433a874f0ea21e0c085810d17ba3c5c4a1848d12c20f0c17b8ff307be570c5fd41b5836a3142218c24529c5008e52a8a130ca20e141c1802283a3323412f8c9128ee21445708eab1d4e3b841e141b5989e12c44908a03036a074425889270862315c62f86351d3e1a742048c550dbe581c89288e915a62b347a18a551c1a35b474b90651d0242f428180b315722efc5fe8bdf01b22b4255cc4e118b1280e2588921189e074425889270862101c0da869d9d3e1a745018c5f0dbe23a45698f4314aa3a0406583af043e1d82501c69d0f2f581c62f469d8c6a3a7c6588caf120e1b7c3cb8e68896322f4258455d870a250a258c9350962004c0e884650d3a1574630469d80361bd4689823b018d15760da84b103a2004c232843118aa006c74f93770ffe12e4063821f04324b642408e7b0ab912c625889348abb1c4434e44b18026074423284310962062c989827b0622350a258c01303a2119421881b50962230c627855d0312060c063821f26f2092c96c831f090212f49bb808f0d961af446b8b310196280c740871129a6294465d8cc318662ff46a9901694073a0421a8a5114ae14c46b68d2109ee13e434e8cbb1ace32c234ec4331205157613d844100e601bc9bc8ab88963004c23294e30482344c5c0827b26ee178c2ec81890d82379c6db443180260744258855d124210c22aec2eb176a52244378017031211046fd92cc886307442588927036a004c461843115862ca446b8bb50d3a02540c58b791ab2032c96783ab0b6211145019302886b18d47044431802607442588bb51186249c203855d1586062c34e809516f210c46ac94e3259e032c22288250b6210d4501c6cb189e3a0452a8ad329851a760c584bd002a431c21e90a90d3910c60c5809516f235641d49313140610c26acc18b019240b48024b7981ca044c0644ac3802607442588bb511862b0ca808b78976b21c4174948896f316e40e884b1124e004c5bc809504da01a436587051406111496685e1162614c433a94f514bd2de600c84bd1d2201c4a9544b1917a12c253fc91d002e54ec53f4b29a6f2092c18e9312948b11945228d591ade023c0469328896306d400981d109622ca449a40d381a631f2594c2eb0036119496c94e70882060c67a80c7096e37ba258c01303a2230c5bc8bb516520eac1d884092b62110421e82e305d212f42588095011a4ef444580e91a67515403a4b29a59a11842d884b12be2062c59486c9165a57fa5dac013176a092c9bc831f063a12dc21d4bb58026101c12084b12be2062c5948bb508622cb439a95ff140616c49664b2990924ee4699443183163fcc4a686c9086216c459444b18b7212c442493b90bc64c5c1368de7a0621cd2258c5b91db23fdc1a384b123792de62328b791a87235c1d54b7996f2092c18f84b71add2de61208a459a264ddc4178fe688c720d47c441b5917a06d21fbcaef189906d600981d1036a350c3da88c31abe0fdc00f823f1a7e01c425a84630306291421e82e5097a02542de8b7887ef357c1fb8b809abf01bc1238d3e97034b3403a818304f50fde41a83f68f2f185c56f43f78ee217546af41b5802607445c088c31a861ed40da848310461e5c3b9823f048e379ca9592cd00ea0fdc25e8a03011a03a48024de78b62357e28d85e126062b0a6a1c1d100262e0449a4d2588122f5a68ac82b0b620d1caff8ed909623bec364818b2c0133763de8c1b880e4f9a5ebd2cd259e0eb412380ef00e92e06232891b0efe230c5c088f30de61bd4689901d018e4b3c0c5931311c236ac16d957b0ef52e0623293771b3e20f441f8183148a36ac7f782e51a4a12f23bfc829203a0f363bc800f0ee5074662881d118ad0b2e1be907e83a3004c1658bd7079a313c62f8c03117a2e54584884b0c6a1d5c630871110ce216c88b911518b2208c0da84830f2e1fd43fb8657172e13e452f81bf03a23a5c33a80ad14a21dfc78b837d13a10f36425892712360f34664843310522e021e6c91b124e212c3ab884d10a2485c1e68b8197021fd43fb957705c60bac68a4bd797ae2b8473488bd18c12e06414891b0f76310c3b885211702502c85c4bd7989e0b2c52a8eab1c1a3a9c5ca8b09180618d445e8c610e2244ec71986750a622f5c5f38fa3118630741bc83df021a097c08583c3091a3c5a5ebcc4d0f7603f460d8bc917ae1a6c49391b309f253ba60dc107225d2f5e208804f0d363e9c8d98593232e148404a862e96b714fc94744838f6a)) (q (ReplayFast.packedGroup 6 0x10b2846cf790a521fe42ed833d116541f648488c5117a31c465f8cb7208e332c83a8925198a188c42688031eea2abc4b5901f0b2e1b043658f4aa0eb22f462e5047917a531281dc36b04820b1274ac6151d2940c611e8772a05303cc1d94cb386d60b1418f88b298db32cc6478c6d2b9a2fd2172c01705ca54ec21d5027880a4f9a812cc0f089632e255cc18715713d166628cad1e8a332a80ec36909b20a9c19147698ed2003a80ac8e912d22b544e98f1306b2398a5aaccad19962fe46238c2f16aa30522aac55500313ca60fb8f288f2f1e5c62a500f997e32b44048ccaa017197406441fd83fa4bb2804d1fd159d401e78b810723ee339c9b54fe79e8636d27eec72910fe45ba0fec1fd03624fba7c6c84d1f193f1e07386669f772b4c6cb8e0d1d06410a7bbcc59109a315a7a9cf790ff93d36203953887ef316c62c8c5707ee31427a4c0cb02793b6e76d8df89e673bd429e88b51c7d3cae3118f0723b6224a77ac53d04be0f8c0838ef51c9934f669e90bf049201cc2934f278b724b5a791c87d0ff93bfe36486c1035e55d2775cc8f1e9210d2770c7472aad3b562ee862e9da752843f54eb59daa23f2757cc97183230cc5498bde9d47321cada8c969d370b8c41387f69c9322fc0554e178f3622ca179cc19198632c43a382f29c132cb48024889869a22226fdc84f10021d1c6f7c7e5294223fa2aac55519d1379e6be8c089bbf30a45ee4db78e9a1f9a6bac25f201935765708e0d1ab3313c628915d1839351e7dd89009a870ba44e1437186e20c3c18c843a911b02544a6888c9a2b0c7c1274d13987e31046258c45077e3122686c2e324261fea682cc110ee2176403a416d82da3232054c379015130a65ea8bd9077e2f4a04cc09918ad30463bb831f0ee127fe6198127185125364ff8189129a55bc04649ff812602544ff4c0d9972333c5fd8c31195e4f84ac894de97d7303c60c8c17274230325e6d61111d12ed60278f8305862a4410b93eb08752e361f08eb497030a241614b5f86ca2cc613a82c2965b2e342204b29924e333a568cb191bbe43c43a28623228a3ac46a7830506521b841468d08959f164c2c885db0c5d2b0e3de840702952ae636493810d8529aeac68bbc94b31d046e38fb2941b0de4601452f98ae2f9ca748c5883a33b54af341b58bc614ba055c8c1036a248c0da892d015607446458c97191a06d44948f2a83a306d449681d0867f146c3b841d1815606d4009833f1f3e325c4948c95202a3234648885103a2323c77b8ad311862f320e8cf9f17da325c4618d15184654ac6928481179e0f8c0e8433f815606d44948c77202a004c604892d067d1b6636c88ec892345fc6be433f992e24a464a8c8d16be2e8458a841d19220cfc647874d10064c0477b8ad315aa2b347538a9f1ada411c746947706621c5c38a896d010a289c506849106f227449fc94d11b7d0cfe4948c951a2a325cab884810932125ca3b944315be16dc6cb8e550ffe2cb46a34109959e4de2055c1b5125a06d44918109036a100c0098459075a032c05589290962230c19f44b181a6329c65a8cb927a620447a68e80867f02ac0da81091252034c201801308b20eb40658fa5043e0e2c20e833f0dbe3a045288a571ae629546b68deb1a4229dc56984b11b6a23a440d94d315a61b7c47688e92212420c5868f3727f512c665893391cd10cfe0da8109125202ac0698403002611641d68fa5195e333ca6e8c3127c229ac19f84b126f22fec21d825f09024f6a19fc6352b622f746778e9909023572084c1b5124602ac0da892901a6042436f863500261074461833f183232ec658941b16662dfc5df8cc91aea30cc1bc8745102212c45ef80db07c2486471a8d0514b21c3c3898a570a16114c228824d1a190cfe36f8635067e303c6538cb518520de4408923b1caa297c53b8adf15a62954adc433f8dbe52ac55c8cab18262ecc5b98b2717c20cfa55cc7110dbe21441df8e69163a2d9c606860786f24202084c0ab01a6004c20e8cb9182e32bc5978ccf29ba2eec5bd8cc727c2376c63988c3024e13545ee810909622fea26ac3790c6a3a6452f89dd24d112c6ae191eb0c0d02ae0da892d036a248c0da80ab0806004c22c83ad1f4a091c7cf892909622ae426a8c7c957306d4494801301563e9411f8247080611641d684b104f6062c55c80cb0dbe3a045288a551ada2b4c4749569157f1c447474ab9997232145978ccf29ba2eec6608abf0c6a452c34e84db061a34c4a1344b18196116468a94fd00ea22142408499092e06e425891032896566c501c6df0e22240468b8e80896316dc36340ab836a24b40da8923015606d44948013140612c409c84d598fe321c388942711861352501ccb5197632cc65c93d31f8d12c60da8929015612c234ed1831f6512c62588c19199e58541bc8738896318d43ab84330e2223f45708adf14aa38346cb8da7217a12c436f958518223a041c8908089631c4431a8c17198242641bc830c815706d44918013036a230c0558c7d16222e7409c8c0719022fac6438c2109aa21441ef83791cd2280c570848f091a3aac753936b1f4654a43c540ab836a004c68a940f1252230c3ab80ab16422dac6078cbb18524f4ca6a83792102557ca3b40ab836a004c68a940f29fa12c40558635036a004c46184810932125c34e8c191666) (q (ReplayFast.packedGroup 6 0xb7423080ad0d96212c43f8911002a06fc4648b2b176e30546658cb719262f6c7208c2f0a7e150456983e1020e339c20a45c9917a0a14484818d118a05f40a883ed0dde0b7423080ad27ea1b2c4648f6b0b9206fc5958bb7198a30546238cad199632dc6498bdb1c8230bc225874510222b4c56a8acd07c227441268eab1c1a474c31f8225200d1726142949d002911867ee8aa700290fb634b8fc682a324240c688c527ea0fb40a48c11031a1bb4142890902a203dc0be868907da0c6c31788bd118a1bbc9fa82f70d96118442589110a621f2c14588c916562edc6628c15188e32b46658cb717b63904617844b0e8a20445698ad507c233847a58f8f049a277c71d85c91a1124466568ccb196e39043a2923888c322f40c686cb0dde242416e83ed050a0c6ca4788c50dda18bc9fa817d11924ebc2b0808d0f960b8411a821d04a630546658c2f19262f6c72083e1020e4d9a20aceab26d50fb645e82851212063416e86ef05e33f7489141519212063416e8285118a1bbc376817d117a1a5c33382f102924f3418d88c702a10c6e04a85b725ad05460a4862f25c6162c0a2804f02a2158400f891105060f6c5aa8cc485e30a140be8fdd14fe2a9c82442dd850a231437693f502fa025c049891d110218bc0a488c929b60fb416e801d118e2bfc09485610d7a402c2c542dd850a025c049891d07da052416e888102fa22f479380f7011e1a24ad78561063e0c6c3e582f104de128c20a82bc87db05240be86970cce162c0738f27118e15820c6c909050a22f467993170d821b0c2d884611b320f4403a818d134a390c04688c504ff08ec17083ed04fd26961428189292654aa0c6c093123a06324c2c08f05ba45ca256c7bf28510a160be88bd12120a142568cbf198a269427c85230a3e23146568e9f14d232dc4008ccb109a338473b86cb1502261436049a5919222f46628cbf118a32dc4268285121205240be84ad27ca158c32486a5185e411c6658b412a7e32b44d28a8f155e3b2c68390171126225462e85ed04a62fe41a88ff907fe1b2c15e86c324fa19a41d48f6109b129a6a3386ef14d12d066cc88c50292341460893f50d8128be6608cc7203e32e2256c28502fa22f425684f90a4632fc6628cad0e8e200482395eb28ad12b6142890902fa12b417293f5095e052460848a185120af22f5c243057912be3d28c10895b0a140be8563117a192435284610d961bbca9f8cbf198a32b460a8ccb188e515c2258ad5153e231465b884d203e3e342f58ff888c32424172817c874b102c51742e5a4b233ea142c90902fa22f44508b410a460a144628d991a6a232417286c10b2e32fc6628cb7199630bc4018f3b1a090b960be852327ea1bb41238461095e12b41d28af905ca006432e90109e8b08fc3bc4d358dde367c9bb4b41917a32fc6568cc510022edc59588a129ee0e2c20e890902fa158c32486a5208e332c4628cb7109a26945578895112643c430d8ff90d961b9436085971a6a0c0c22a44ad895a2d02450c90902fa22f445085231e8a1b2c9fa86ef118a232465f8cc5199632dc6178ef715a63a9c80b902517f1412600c9010874b025c0be8523074a304411e82df0f7e09fa812c7bf18212286484817d0ac622f432486a5197e331465687471002411c66588c5196e21344d28aaf1126186c7fc86cb0d821b0c6918597030634dc54e8f4326aa22827fcc7471dee338456a8a9f152a34da7a2c6c31a46060c45044af895e06248f64d358fca34d4aaa4f3b8f7e407c5fc8a9d1d4e405a77fccc71826112c6224d41a04a3102534d54714d2211258dc1ef20912a565d78d4124c929a6aa3920327d117362e685c90e751fb62a684f68f971f2c028858e856f133426992ec82fb22f465488bd225a311c4628909029241f415b87ed02fa1b2c37893f50dde484c6658773043e091c1218c1517f2232457483df185d05f698b86c10d8616c40be818700ea484c8188abc8fdb0adc0df88bd18e2331431188c5196e44b46238bb716ee2cac83e87d3195a1d143f686cb27ea1bbc17b8ccb102233847a288e91e96141c5668ad710a621544fc8a7d1192338c61789c71a161d0c1c091a1089e065421647ed918a22f465b8cad0e8a0adc6388cc50c4644b4623890920fa4c5c36088c72a9a324c2c0853d182a0dec534884b0fda33dc75d8811151e2a5466589dd146648f447b8567019611149d34a69a0fa242498b88bd0d86061c55e86c10b6205f403a82e1118a02544638581012644b453481df2b52343c9ef831b063e24e426c8cfb081609fa15bd07d056e33cc43f949d27e90ade83e9115117a31c46628623118a32dca4788c71926157c29e8b1b056e1bc49fa92132b590ade4628909225a052483e88bd291e22047fc90bd1996311c63886c31c860adc27c8eff0ffe159c60a8f3b24c5445646288bd196e32b43a28c71198a188c8968c47121205245db8b2b20fa231c649853d217a445466588c90d9620446178ce11db643fc474838109fa214c3898ad325d23a9c3209138a25b242483e88bd2b1624747ee90c722472a9ca474eff856e484c3b781810fa12cd688580970b6e3bfc04887f901da2e7c59a5115a62e553472151139d36562a881c24721f1431e3778831296142f6377957d262e55342929573188542e63a79536a15703d4a534d639ac6) (ReplayFast.packedGroup 6 0x20c6668cc50e0a32fc7468ae514fa2b8c7898adf13f62b847538e0d13be213c617819f18e204ec60a846f031a32dc80b90f717f10636617870501061e94465873119264a5431a90fb1d3214c45ed879f0802247494282808277020c3828ccd198a32fc4278e8d15c2277c56f89fb15c63c4c5728a7d033e31c47538a55176e2ddc595875706f2443409d8cb70e9a42645de8a0b163e18d40c6805f00c21b8483f8e4a8277020c6668cc50e0a32fc7468ae106f244345728a7d15be27ec7068eab14aa2edc5bb8b2b0eae1a943d288cb0e62324c94a863525464204884813b149254cc365810b0eaa111c6238ceb1b3e52da0cfccc5199a2edc59586231d621d0444983050d961b843ff90e711ee52dc4ce844508de311c60a8f85015207040f940a5998a1c1465f8ccb0a5a029460a413b837e123c086873507961834129879e814b0de43248083199a3a345728a7d15c63c4c5708ea71c1a3aac4ef898b109e332c5db8b7716561a940cf862318e20a642918697247a2f6c34480cb07c2040c649839d0fb23a6409d819d196e22d40528b3a833f067c39d46eb838a070c1e2419f91261d040cf86ea934b232c350452d8dde11bc29688f721da51cc6cf876f0762060cad147d98f4a148c3bb87d924791bae40288070dd5266e65f8083199a331465687051d1a2b7c3a38c2f16ee2cac352899b19062c7c4278e8d15be25ac69c8eb715c63c4c5708f4310021d1c44991670ec2186c2819265040a41824cdccad197e020c6668cc50e0a1a94324884f1d1a2b7c4b58eb715c63c4c40088930c36188c54a9166930b1d9c44d8a710602342248ec40506e924463d3902692174ecc5594909990e47bc65843ed87da320a440d16718a921fe041893690ef2954740486d870a24f23e8c17512251f2e3d391dc8e570b1c6db465d848634fa2f8c817247d020e45e808289d3094c1e540c7896a031a041c8c701050a1641b88b2824313e432c40838242020c142447d819638920ffc4e9282a4b120c3c85508f90296320863f04ce09946738e5b1e2e1c3c8fb899b0f0a07cc2f887408107020c05281ff0242061c891887f0b6e33c436482f5030634ca0c3d4f3121635ba041cc5d298a048435288c5196e24946658cbf1926320c6628f4f030e200c982808315aa2a7c126865c8e533e0c392c2170511111e49e894312ba265416684470ce705d4216465da602200c339462f86220bba242c1831b3d11f6133934688c3201c1ab889487db31c42848cac814b22f47b2832502421a9433694c5118a32dc009891d1952061a011cccb197e1d3431a86df176e2ddc5958cad201e395c8928ad3070a0e0c7068023063625b478b80a4830f332c65f8c83176e2ddc3368cc5030e3d3c98288030e1e1c4c56a8949153e28fc932901e86ab34fc121807486371c4c92f42dda38651720ffc8bd03fd0ab64918b9683ff07fc7b342ab806e3d5a0ffc1ff123a1c940908285918a004a13fc8290556310a0ffd075124641d439287050242231465b891f124a061e65f8ccb1906324c66293051b2e061a0c6c63b0c72436489b8943144a06342a1861b0e760c1436e8960831b188c86b830512b9061e42686350e9a3c7c29f8541176e2cac52f8a8f2212341c698848482fb288c2a1412182420546492907482430a140be88bd02a2148c28f818d1212231413f80ed03fe11840a482ad05ba0c6c04a81870d862de4064865b024240241f68050863700546dc887f166a4fd216ec17d02a2148c28f818d04fe0a1448481ff08fa0ab6156884883ff006c37792ef03fd09fe45e817d02a22424462818d0a3e145414282dd0636023413f82f0863705440c6890905ba22f4142831b291d0b76142817d0a2a147c16e831b0a46024c48e8881011e56bc4248321063e1f441d886610d850b760be88bd0dde247caa392031dce33d494380f511920ec41d6823708310ab6190831f1d8d07fe076817d0dde247caa3920327fa07fc1aa8cf4831b22f40a884f902fa148c16e88c5050a063423082ac88fb11f4ad6916488c3247423042dd85ba06340be81510a3e0a1437786c3030233d423e42dd82a213e40be8523050a1ca40c6872b002a247482388bd118a0ab20c6c285031a0b7418dcfdd06350b7645e817d02a2148c46284f9050a411c16e8aa7055b33146568ccb10220ab2178c86d22c90b7682388bd02fa054429188c50a2a13e414282f1157a005ca0b888105ba1fda178c91d291d063645e828502a213e40be85230a2a2314823818d0e561ca47b38881011e56bc16ec7ff055b30546238cad199632dc43b9244831b24747b34151850a05f445e8909031a4fd437686ef118a05449f282ad003a03b4333868905ba052460882f107da18bc43f8b348c5f18bc2b087ca87db03b4a2d8c5c85e342a49f442dd923a3f7480242ad918e05f40a893e5050a24240c688c50dde1bb49fa86cb117a0b740a4831b182218bc178948f07da212c488858b0cba0ab2488c531198a32b46658cb70b9320443a28d60855b3044589858f0f96023412082e1075e0ab410e4415995e375465c43eda7ea1bc49d7808d0ac208ec170858b1a1e38e2178c0931e4e15844c287ca85bb1bbc14288bd123a0bc20a8c909031a0b7414288c50dde4fd40a884610292304446385c9117a0a14484818d118a05f40a883ed0dde))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4027840b02b6039408e83a503ee0adc1a483d7022a07ac07980cb0af6010c2a684f509ae0d0c21cc7c7028d0d0e03483a5009e102c0ad80e50af603cc08a811d056e07dc1a483d70086153427a84d7256a00645d883630a6207ac06592e301360b0c50f861504820ea4592906b068601d421c85df0c561fe40a38e9f124641540b689ff01a618d42588eeb14b2572462544d78156044c36091cf25c50f5e343854b25c10ade08e8069286e0f5c08e804f081601a40ad80f30af60adc055811309ae0da403a86270b5254b42ca44d787ae01a4027840b02b603cc055811301ca15ec1618f83042e0104120854928e201d21ebc57b009e1ecc2a885930c4e01d41e9c24106d23e0a15bc09700d20e940fb840b009e0f4c3e388c3056e135ca738b8087a7045403483a503d6013c205815b01e6032c0a3cc831942324c96d87990e0e488a08ec11500d2013c205815b01e60474827860d0c061efc3e287b30f8e044c2c684f9196e33146418ccb195a4b6cab2411d80d20e940fb804f0816056c0728117069250bc027840b00d20e940fb8349022e15ec08e8146869308dc85a8016828f013c205806902b6039407988cb119e051c3e38abc828f287c862411d822e007c00c8bb11196231c46087330e6e026ca389184822f1cbc0418734822b045403483a5009e102c0ad80e501e615ec1ec928303ee152400c8bb10a96153448f892911a10456027840b00d2056c07280f30af60f64941846f022a01d412094b2822b144c2c8858d0f8a189cac985dd11ed01a6205804f028e15fc1e987bf0f8e044c03490e5022e15ec08a846f07b200fc2a58e1b0756050c12082b300ea1364289811d07ae163208ec0690236045c2bf83d30f8e044c0a3857b031e0474205804f118e1e441b183490576217c11b8075007e144c2d78d508f2346b425f854f08b2110417182eb00ea00fc28989ea8af7102c077841583f23ffa1ebc79109ee174c2ff85be8293331465b8d07197d045603483d30f8e1f14463892e80d30f4c2058069022a10540a480ef028615ec237954905660f5c26c457b80d215fc1e987c70f8a1efc464902e829310542bf83d30f8e044c0a380fd081605247ff4415828e1052034c14700d2105607986671dce1784a2d40698afe0f4c3e38113028e03f4205804f00d24bb40a4c1eb1906328464992db0e0e3bcc7ae411381061cda034c3d30f8e1efca4187c50afe051c205804f012a024c08981e303ee07947ff80cb01de33c40398b510a6215dc2bd856109ea007c20a85e5003e320c0a480691b561bea0a4c6cb02921bec598865314a2247c6b6905527aa408c666441583c633c40398093290656cc2f387ff16f2210467782ed0ffa212c20a8799190510565288a551aa62b4c834841496f311bc26c82b329652d460f18cf10f8e03f45a880c30a26163430a85dd0ba62de25a8c1e319e21f1c3df87c501fa2d442c68615238617745bcd5b316f11e6659887990ca52de66418ca119263d74774934c96a30f6400f80fd1aaa3884ad98b79088a2d425bcc23729652cc631b863519110f6611b846f29650f4e2bf81470816013c1ec8095023604640fb8a1f26de0f4c00f90ce87a7051c20583d903ee3ffc07780cb26de046c2bf8119009e287c04a92e303ba078c07e80c307a6026c2c8821f04820ea429884f500ea25cc2ee85df2b6610f4ae788f71d3e2cc4491905513fe034c0b68635086a5724aed4b3196f2332a1ecc0230afe051c205804f01e60394077814307b2030c1e985910a92152c8d6812b06c62cc21ecc01f046e4a1470c801707b2153c86243d38186144ca16807506d20f4a2bfc1470816013c3d98ca919e646b42a8857f01ca2334465812a99e71ecc205804f28da051c08981e303ee02347ff854d01de164c2c885db19e350b4675d3c300e932a613b83630585306e2a88b978c4e163a5a8cb971995051e5a887b3028e008a5cbcb5515a638346508f5d19252d460a3840b16a20eb25bcccc5194232dc6568c931b6a4be47ae4b5196a2020c027840b028e2c8c34b869b088a11bc5bc821f124a32dc6628c831942332c6568db519be2c1a5bcc40b028e0eba5aacd4b11d92d46027840b028e2c8c34d8b5516a20ecc237902e96472c8c3df8a1e96ab0dbc3e28f8316a309140a3869b0816386c81787c500451e666a586cd19450f4e34082c309b20f4c1444681812e024c1b182c3164a13622bfc40b009e3ffc2c9859103f2176c267d42d28c601d20b6c16d192d0f6601f812b046e09c416040238816013c1d6802309a20b0a011c40b075e08dc1d6945b1c364f9c02782a507b24eb47ff8023118a09dc3cc879d28e2133c5a08aeb0c4e24bc2c785e30afd008e20583af046e008a1ecc40b09a60eb2011c40b075a11ac22c8bab08da386c02793ad26de05547ff868107b20a24192834b1a1e320c6178cb70046324a267c40b009e00fc8bb8e25099e0b0a5a0c11303ee389259dc7a50ee12cd605981a119fd2ace07a80712406238c1d64aa79dd219da53fc403208929a63dd899d8d2a4f324cdc0f508121a649f8815e90ff325c82a8f088fb318dc652452d8f8e306a14cc8b9070a0e0c33c831b1e2d080e1d692cf01ea0c7c03a419f84060ca41809362802318f4008418d988e2d4460a413b828a1a1a052c87f133630bc66580a51906) (ReplayFast.packedGroup 6 0x30922bdd02b15c23a9c2bd8c45187e375c620457b94e6315c62a8f1b18b51546ace807482c731847ef8ccf0aa21a646588f431022058c33184f9248a22fc65d41ed8da216947e04163999e32c440883790aa21a6475389df1e862efc59986cb02c622fc65d87451c2a53ac9228187255e13e4311866701960e742298d091296226a0d3c6991f8d058e3658ccf196220447538f4307be22fc65d87451b6a53ac9228187255e08941cc839509fa2efc5bf8b3311e22b5456b86231e26224c44d885306b234244e9893d12d2058c0f681a68af347ec65245518aa233322bac813268115462b18909190e29542a88575190e18dc7248ca48aeb194436f8b288aa3158c4848cb119923d0c6438f3914aa2efc5bf8b330c4615442b88cbb0aea44646a78813102a22d4a99922b0ca915d60228a551e862efc5bf8b33043e08ac112822d17fa0fec61985750ebe22d4a99865520ca48aa2bac9df14aa2efc5bf8b330ffe20444098ccf1c961b2c87388f712b2111405480488aa3321c52a8f43177e2dfc599877d0e8a4914a7580ab1a9e204c65282250d9a392a29bc7f715e62662249ccbb1866097c1ef8379177e2dfc4748f4b15a63aac24985368a7740c403a4537986632ec12f936a8a27091c03a44d78a6e14ec67244bf9252333a252c6d316c1128e26e85428873353444a935f06020a3411743d7a5b6320a1e9cc7b0d9a32621b1cd4b19461b346424343a45e1d4c40f42f3967e0df440f82dd8eaa29220f2c1e5022d093ea90938a82a70b0c1608369049d0476034804f081632a402084c909960b0c7c18aeb28d2078c252869b0d2e05544978153049e0acc08e9177056f153428b858e856701d46cf8f8882a701bc12180fb27ba1e742c7414799064b6c598865280d3013c2058ca900820dbca3a8e271f0609cc57581f700d2051c037831f06220c74121901d28d2078c252892b0d2e1a440aa80cb01f64f740a9879b0af232ca0a9c7030b1e185445284810fee4ef4179905512022b845728a5514fa054c3cc8c8482a7352c39d4147809e01041b7840b28ea3e0c139806900ea093c08e91770a9a145c2c788a91675047620580e3168101a603880730c56093c29088431c2e163a020c40b009e01a42bd811d0f6632a4a36814700ea054c1b794751f060acc57581f702aa0394020854d22ed0ace3158c1b10e6178c459415380d2102c0a980e51c4a134c205908902a715ec0a38075023a102c02787b328da045434d82b302a6153455e42b38a262af20a9c11d0816013c3d9946d022a1a6c55e8115009e04743d986971aee0b743f64147823a1ecc1e9411d8af6045434886970d36102c027802308de24ac08e87bf0b06161c2be8147099e01d4072814f0482217c1ec8cf12b8a50620a3c40b1c36044c237840b029e051c1b184d9069a0d14251905527be0aca0a3c0e507b24a0c0a7811308de102c0a381530226247c82a809511160acc67a85af0fe90ace65f8cc5196e32b47cc8ccc82a703941ec9283029e01cc237840b0032063c2d381530566136424080e525060064065846f123e1cb482a84bf0c2604e413d884b166247fc365865314a235b44818ccc828f552415984d9093e36cc00c411d804611bc2bd81150d221a5c34d80690816013c08e836906c601d415b80e507b24a0c0a38153054a247c468849f07b50ade2058e1a823b008c2058e1b0af63e0c1208075046e102c02782c3004611bc08a80e5029e45dc34083d7028d008e2058023019604741d641478a2600642a48b96823b008c06580690816134c712402388160dd4034804f0816008c0f5815501ca045434d811d0a62051c817857b08160dbc3e2907700823e0c00f9176828f008c0f581150d221a5c34d808311920adc1b787c5028d0ade6658cc51906328465688110f3237647e0411d822a1a5c34d8691023a020c6418ca119264b6c3838434828f0d0c1a4411d8d221a5c34d81468047045434886970d36102c02780230a62047459182b7124a051e6498c831996575436f8434823b045401185750afa1a4434b869b0816013c072814f0686334c08e82370752010c2a4801907ae0b0c1b78147010624ba1ebc2a509ae0a2208ec69b0d221a5c21c8f828047247408a802301ca15ec2a8811d012e1a4434b869b0816013c1eb843905860d247c18217119201044974023822a1a4434b869b07ae008a2bdc069081603bc0fc8e248aa3102c1ba8069009e102c0fb81550126045434886970d360f5c21c8f8306920ea426bc49f1e5110e61b782b68693102c02787290585047608a86910d2e1a6c205804f023a039400a8b23099e0d8c1a483d78226051a1a4c2c320d60adc31588b30bc6163a15bc147010640ba08ec04f08160d2408a869b023a0adc041811300820d0c5758e0b12310d0e034804f081605541b1868107523e0a15bc1150d221a5c34d81468083102c027903b008201d208ec04f08160d2408a86910d2e1a6c0a78b23099e051c34881170d2e1a6c02780830226010416e95f10a261b042ee858e8083102c027836f0c5641dc2c7851300810456034840b009e056c2bd83a5019603cc07281eb03ee045408e82b706920f5c1a18551087202ac08984d68aa30d0c15b8069074a07dc027840b02b603cc3d989111952006486244398872135e9718591159e176c81d80748687)) (q (ReplayFast.packedGroup 6 0x11bc04783ff0f2a0eb43c983ab10be032cad88237028e1b1c36185d91aaa220c3988609205a01d45898b5c9a3323cc495891f125211bc04783ff119a232c1d68aeb0756032cad8831f046e051c36386c30bb2220c3988609205a01d42dc8b5d90f2169c943414797b630bc6498147194234640084551909e33121e8c63d16b9023e04885e30bca0f442ec83ff011e11642a88237075e4dec45f88c52b4623344658d608aaf1eb41b782bc8aa3023c22c80910bc617942ec808d0fda13dc6a8855701e60ea402988cd0aa22314ad18d608aa30ffc3d88e50811f0ffc1d683ab01da08dc2a8808d811a023a2a8c8bf0aa136165708d708aa302442f183ff241e17643f685e50cc60eb407683ab046e13dc2ab86a081230ffc822942d0aa1023e048808f10f135866668bdb194230bc6238c930e3218f479290029aa30ffc1d6945b2152178c3344bb980e2480c5dc4d3590d6209445985d30fe934ce07a86689a631cd464b8ea31a3245b2687cc830daa328267dc87510e621e2679cccb1d6a3332678c30f06e530fe00f80730bc64f52600c70b1fc60ce49564281842e0a025d3c63725d12e6e7b78d5b20b92d7638c8e0f1edd2d2e9fa8ee695830894003927b073606848434ab598c2020c6294a5394222b323edc6d1116a365c52388e90fb61aba019d3f50065291601b803926d62d2a19cc8fd06722402471c7bf1075238631186d11e9510c62f1866287e3025c25e40c787e229143be88e1018e007400d8927123624a452984650862238c02888c1156a2cb421e8ac123e620a446188d311aa12f43b880952012388a55ac465018e031455a4ac188ca110413d806f00e60c5437e9376948b24a486e48e3818e11940768ec7075a091c4718f7b0cc92386063801d0036246c4948e491566348c98183d1148a43b2063c0c707e1080e63c8c8118423efc4288018818f23840639377107e20a4232820314a656c413d88d7010d23862328ab48407031c9bb846507e2367c41e80f504062c2c471876f0cd503e633186650bc62212063ca5308ca23cc559928b018e3dec18883ab154623843bd83f0818f031c10c831101f206e455ac8d7075903e607c8075075a4a242f088e10ee12ace3778e4894a7119420483ad01de483c72480e507ee0eac10c83111252246c4618ab301260bbc67a8a5300ea025449385af1cfe1fd2559c18f165a12f421e4a538122023c046801487ef11941fb43f1924e246c494846518c20fc4204920f075a392462780cb18a61b343858637117e445c47e8c0115c10fc649483f1156a314a1fbd41325b10fc62328929123631844938c5b14a61bbc9bb87ff07e2101c4608203105e178c45f86630d2a0fda1f8c4651252246c630892718b6294c37793770ffe2304628871107e22acc34a8cf5117e0fda1f8c6ef26ee24a448d8c6108ca0ccc9bf80f50bc622fc67a82030a5e0fc255ac929123631845e4870b15822ad48364ac19252246c6308927223e23f255acae11c1a00448974a5398aa39246278c530d9a1c2c31b8a53189a2ad439d861515822944562cd6d142249aa560c6510ca613e406583ad258223844718594956b18dc3668a7714ea291c6b6926a87e30fc460e4a538d9a3ac45298d1c94df20447e04a4f901a23a2525c4c71be1283e2e68650928337a443285f90f152466414894090f30054a4742ada23a010e778873c807b3c443c54019a0ba1c6485340178c7a1c647824015855a005c00a801910f20084a2588bf1736214445f8b9b1182510ca25871116ba2ad43be88fd15c23d0c01e8ea7141d00f6460944310f2005c00c8015008600f445a86350c7a2b145278695159e1eec53789191d724dfa507c8c128862d6c3888b5d002e005400c8a4b141e23f48a58ae11c1a19dc5d387871a622b025d3cab51182510c43c801700320054021803d0e8a47043dd8acf0d364a9474c8ac191862b025aec8c12886005c00a801910f2008445f8b9b16ba287ca254b5d802e005400c8879004222fc5cd86231182510c0418ba70e0e499c7068a790e762d749104b9794aa4f2a5c4c7c1117e1c925c0c7c31b092de612f83df06f2041c7998a6526d52d96425879e916301bc17193de8e4b1a64027841103fa025404992e3116241dc39282c496c3321c36f8cce96a303643294b41a56623f2598c92318a52ca6a358666964750f426c4aed925a314a575c3ff27cd2af607a92b0954717841d884b50cc21bf242ec60f0b25207e2ce885d0fc914261ff953886872e940418bbe8013365c6b98637160e23a4328830b0342173c4ae894700ca25fc5108aa30a12002406f8391157a0d0c5244009801202cc91d850e8a1335cc31b86510b9e291c28484fb103e2af406f80b3016229243ed9430957b35cc32885cf22a20bcc49e4a73801202c4a1891a90bea168a52cc7110e0e30cc0418c24943f21449e38d0093d717843804999a3a648a24a5c92d18a12476667870b194524465c48a5e9213314c481c6d118bd22968208cce8f372d9464a47918e22384239bc71921f51cd689380830b511cbe220843b03be2bb2396c48108761ca22d4c5a9166231da394ca731869177e6398509195d16a65988f908b4f05e4ab645a5999e4f8447e4591a3da44d421e458795a629b48018b09172a1b4431e86b10d5e15fe47488ed0b8e06649fd457d8e16) (ReplayFast.packedGroup 6 0x20c4408abf118205b255fd53f1d3e2bbc2198e271a022b6c65a4a459102020c7ee8e49117e22047d38a2f01062fac460816d2a7e3a7c32486a5118629142b18695126a3f1c36588e915a62b545668f431d4e3c4c54f8d6d157e332465d8cb11f7e4082517c8812a7e3a7c5174fc78cc6199428f94730a2a22140629205011a0da40278235846a0b12522c083110205b4a9f94cf15de1c4455f8e27179a2b8456f8ae50d963aac7068d9714fa55542288a450d32198c27c9386948b27fc1bc8ddf07c2041c57a8a452376410c84194cb0a7243ba577ccc315de33227d3cfa701062204724893529ce23541d6809101da1bb46d0808c9f4f111404188bf110254fc72486490d4a3e9c4758acd1ada23047e34fdd881a24d27e3d53f1d3e05b47e38abf19613f1e4758ad315aa2b347a18ea71e262a7c6b68abf1986332465d90211f863efe922898515293e9e44088bf2a7e3a7c7248a2f995e22040418ccf0c921a9451788c129b928be6638cb9290233048b8916715c22b7c5718ea712d63c4c4c28a2f1126188c54a4f2da33e1d9a5c8ccfb0f3d2ae67968c1c94b3296461140f795721b245c880f69573007404a8ab898b3192c62c4cd7880e335a440c8811c912bbe63a8aef19753e660db831d075211e2440c8811f32519c46a8332910322047ccc8d526fd2206377892918b2249c62d808318c22304628871109f251cc0c188810a4a367ca064f918e823ba474c4f519992333c63a8f5119613e36119953d285630dc7638c3c9f13121c8e44a5394a61ac26efcddf17bd3dd640188e096332c646434f67a79618dc8bf4f2d9e5a300a71bce3718bd3d5e2ce940897cb08cc5f24f4f8a7a48247194f3b917222d431e8c6717de2f446128ef519353cce64b863d19492a365468c86947b297c008411fa1a62582064c0c9011900fe08f803e8fb31f64643471d991a1c6464d446588ca2c2c22080c503560fda2fac5f505aa273451e80850e3a4b4a735ce6b1561118e3db84629e4f365c52388ed0d6211140b0843e9e4b14743bc4db98bca42a46dc4f1b86e60cf421d4f118732195213fc82923d209fc5514f09909e3dfa58dc73d16361cea782c10707c63a64532909a8b1316247374eeb9d523aca76ac7071e113b3695e86b09d8f1c2c85845358f7620fc29a84771a613ae60f381169cff03bc1f783ac95472a8c47b4e5781d2023241fc83f170915ce2b994969ca356c41d6413f87ca04fc09e81ef271d390e30881169c773b747464e398a260eaa698c4092865335641190a08cdf3b7447e45358f760aca1fdcad714fa2f7c6668c751992188c02983fb07c21ce21fdcbdf199a3ce475589df1896112c1bd838b177e2dfc5998d57073a46d410f80cb0cd213e42b88567026e14d429c853d0e8232ec33783fb142630cc757820928f92db66678ca5114a3f047669246959f4a5c30587f68927188c2494abb90de21c443c49e79a6230624c2c8532ab6224a446cbd9185a32440838b9a87e302541f8470f87be1c3a3b4c93f0a02342a387c3791c2a279c68d453b8fee182c3fd45378cea19e43838b6c89df178433344b781e206ec332445b8d321024079815a82c7321c4968cc9117e23045348c97190e1a6463a8cbb0a7a23943118bbf1666230c61981631562116c7ba86cb0dca1b8c25b8cc30cc64b9c33284f91832039c0788567145a28ac5418d5309de32c44088187130913be33191750a4a484c29d8aba82c7230c6198699197614f4311888f1e723834753856724c23f0c27c8ca5198633540d3866318324fd40b1882d21f23fdc11e8aba896f1b2c82086630ed22b3c658445b990e103c0968c7519762b4c5588a790c46223c5bf8f75198613bc4608c97248e3ac43a18ca50e0a1c4c38781eb0a6e32c43de8aeb18323bb4625958b08b64f0c41684b68a6f1d1440888f119ee0674aee44ef990e230402a8cbb18ea2ac47ba8cc311ca1a642078ad314f2188c4478c97248e3ac43a18ca50e0a07ac0af8ed701e23064a9e8eed2b1601cc277941b25da484c29b80930932223243fc0ab10fe2c663668ca4959f32ec3a2853d09f2159c5168a2b150637ac75c92611949158634d804f0f8e50ec7d3801d232e02542b08ace841b1d14281850b00563a9c31b8dcf10a2375c50994fb11fa083456f8ae3148e25ac78991a90d5e2c6405e85f31286272451c85a31002586c69c8e2f1a8910e6a7588150871389e6378c7318d20efc6354e2194a2194a0efc4410876077c25e4e199daa4b8a70bc4e11ab64cda708c85125351dd63ba873a9c1f1c2c9d14e0b8de202aa6dcc43d234e36ce0d780749aa303ac0464d238cc6199428f92051a33503c21e4b8d86f22e3266cd3171a4602322d2c5a5197107ee7068a550b521e6454241b3836607ea5dcc2eb08812d763688ad995b23f0243ec74f219112b629184ac90bf14a466c808c8f2b1dcc3b882470a4a01d23c9c31f04950f66a578cc887af4aa458e4345893210ea0dac87b10fa21e20a3d3d1068a042624c8878814b051c49580a5177233d2052c3ff08de0eb4479891f07fe051c020892908de023c07780e507b223346cf81b5011a239446583ab063e220c27b853107ae3fbc08480a50d8104261fb818f012604221ebc0cb2b4641541eb8c93086a320a0a3c8cb119a247c4948d190f66014c3d388f31256))) (q (q (ReplayFast.packedGroup 6 0x30ee45f801286a7004c4148353187622fc6654c3b810630ec45f8ccc98771ffc414890d290e2b346b688bf188e30ec8018fec9877020c46595d487f73c6493f903322490d4e45f8c148027020c4148823121a1ffc0098cc7199233146228c1324c62b344608d6d29a6230cac74013810620a4486882d24260d4c009808327ea03c42c293750d321a346388ccd196e287c649435386a60fea5dad5912a190fee0418829121a004e05580131906332c6668c47196e305442886df089638a48b54353810620a4411890d105a1ffc9fa892f1182020c1a98c41197232ec6a094d51a8e121c89843539c3a020c1a9953d1896333c64b8c1924c60fec56943539c3a020c5da835314b12ed642894dd176930de66794dd19724f845dacc9518e63ff47434b59890e560252ccc4b186e287c61d435390a238741a98adf15c6365c78992631cca30121a9c8fd19da1c141a988c314b12cde07e83a4830306040464ac18b721474019499b999630546668c47133630ba4a0cc39180e321c54689409337121c4a0c44b1a8d2436498890d1c9124c60418829104624ba486c90d2426060c41693f50d8e48543f88443088252540f38da50cfe045a486d213030624345dc80831052208c41691651c9220aca078930921b484c0c18d87105a20a466c890d011a42a40dc8e08921b33642db86c9035e062c03a8efb0119217e0418b2d177255ea1fbc1b91ef61bbc076831107ed069e28b808c82a71e9c05291dc8137331401ad48d1b1622fc0a980ab193e3204663809b18de32d4096803519921b545d98b73164e14f438c8737086a002452f415398b600864948cc71246332422d81a7182622fc65a88c3185a026c63788c1192200842928153193e18f436892671f12297c706885f1889054e22d869902a6008428e85251246230404d8c6f117e32d464881a71992161403a890d242632f421983ce921b0f34818831d04860c4404693132bbd161607886f10cc9054e4608c911252116c27c809b18de22fc65a8585193e003c94987ff195621040a9884b271116164608c91034e304c4948cc71246332422d88c3185a0de445f8cb5013631bc31e85850e8a32ac3de85250da2499caef8a5f1c1a217ea078a4715c249aa2c2cc6f196a2304648853d229e29244258433151e045472687bd17ed116e4698d8b08b6161445f88c30d322304a69890d22f61dc222dc6990cc62da42c287bd182250fc3b841a78d3203cc333809b118604ac0d380f308121a649bd920f19ae09040468519096e01d20d3c699003600740d392b925ce09142f0885e825703cc2048055133604ac46082570a4a483cadd83ae8257116c20486991dae075c0d3908b0255241607989048b0b008462d42a5966e2b82010c929198e248c66488bf196a32ac3a2809b18de1a6446094d31186324468089cb185a14f455f884b10ce04540d386630cce0084079925d182500863658bb316e62c9c31e863f0c82327c9fa93af0042080488589430ffe25b44748d9b1f0104567bc811482a7003c5ac929e823f1b44707411596b24a7c3fa409ba0ce316c08a8c9f117e02ac2c2840f14d232ac2358c13196a1d14324869b17662dcc59383b506f2047c6cb89dd149212845fb87c7118224a46488cc71fd618fc3208f3f1282026c98789608137013c609812d16e62c9c4be894301c208041d081530136506477f82a51769250610f82251f06250c1b492d512c112861bc874507be433208fcc5b022a327c45f80ab08d6304c1bc811e88d7103c5a580f308d60eb208fcadf076a316c20788bf022a327c0558a691956020c6648563196a04b45d98b730716047c5fb804f0f8e230452294d328ee3244734958f0902212c2098d430512054a08fcadf151e27a44de825f07be3f7ca84894124e242da08acc5b025a22fc65a88c3185a04544918cc906f21a945b98b271252331c38586d1023e32ac3dd8a69118232047e38c910942195c086908114ee452c39e80431fba1e6208fcc5b1252331c3688115025a22fc65a88c3185a248c664837917662dcc59387451ff22fdc1ef822b14ba114422990051506365c4ee8a49113a49bc560811ea00b097c4de89e9151e2b7c14d92712a1225041ad4ff9917e32d43a2875718b624a466386d1081e230c616811512463324385837907161f1c4608c910c7a4bcc5248a13019e120456f8a6d237e2ed4268926a9fbf097c1ef9154822b316c4918cc91182324438c863d1826230c61686a5117e32d40968b73022a1eec29a8a69198e32046a58fc70cae010c0868a7715be452c3cc873d1fbb0ce4a2f411598b6103c34d8923199223046488719118630b445f8cb51826045465587451252331c7fc91bf08b24f8c3528fdd26f242247ef4ff98702121c06792f30c6e32448728c809fbf11642208345031d3f768e383af188a03cc067863719013f1e6488c8122763f1c52f4cff8d621abc0cb84df19fd282634c88810dde0ccc0788e588c3b1c4436f8e9714a235cc52a8d6d14ee2b4c48083390c3a23b48b18a0880871c445288d7314aa35b46d88a771e6e3e0419c80429cf30de41158e789f8f320464f8cc70da22ecc5b98b271ae600243cc4fbf943228844e28969127a01946a2870d0c8a42127d3d3f50cc61994a39851f11090dde203869901e64b9c8d88377075d291645f8a450f8e) (ReplayFast.packedGroup 6 0x29624cec37701551e0e45b8783078d25061128941167d1fbe37795e88bfb35b47c042f38bfa0cb44b441c1960a18dc366865311da068432888e90b9e2e4c18589651542257451a8991169e1ac435780b109be1fbc0b9899d03823bdc39e8a7705e64fea4cec6370d621abc53981730102168a4cdc1c70e79261638b9314801335cc0048b02928322d445c889c8ed344f43b0875f044a1da2498d263123b28049c649038d124f320bcc03f02f20322353d01f0d4e23a240fc5650ca11fbe0138cfe8af723e42bd443980c610e20edc71103b5161e38885868e4b24b439247998c921e623d4c3bf17c11dae6d3901883f719b40fd466f8e8a2612319c0271669184e438908c8c0f020c7fb45a781063b620c5c92723c903b63a6881e811b03b4046417f82fe02320bcc179011906160c2808c8247048c04640e381c60232073c0e701190396072808c81f7062c04640c5818a0232056c0ad0119007600e80fa831f00740c7401b8036063a2d2cedd1cc914de0278cda8407321c63e820318ed03a63ff88231052484c0c9801301d2005425e88c10a6e580a2b5cca30e0e325229bc3630eae248c82a88c30ad623a45668d6d15e214dc09c89408a6f415456b8a7d15a6383452a83630b523a4c33a86770a6e46942cc85cd2196070c28781f3134628822b5d05506c62cbc5bd8c17190a32542d28607186114de82a83630b5204b42b588e9159a35b429b8c81190e3b0463e456ba64a345c2d24537a0aa2b4c8d28a5522ae379a27bc91d0b4912f6460801503ea192400992131052208c25e80350d3203c445e88c30cca415449a8c370d961ffc0b188e9159a35b4ac79477090236e225ec8c3002a07d40098829104612f462d8c5118a618f438381fb1c1a29e46268903248d12f64118829002600540fa8923121a41543ff84931f822b4c5668e0d1ada12f464b8f3322d912f600a81f50026208c3ff94770a6e32d463793371921124e64f8ca51936319c50f8c8887b31c6462941f58f7a26720d4cd6d2689069e01a8bd8802b230c4148013117a03a441187ff002a069c0d48a6903ea1ffc411801301d220a445e80150352230449841f5997630646528bfd1866321c36a837907be23a44dc8d1a834f005445e882901d2208c0d381a9999e305c65c8c3117f64f8427b41a7917a20a44118015002603a43ff82330926069c4808adf15c6365c7898fc1193e326c86a8c66834f004c2b54015897a22f4414801301d220b4909882b10461ffc24083d9034e19bc11985a7281e3ebc78d90bf1a7a55dc2788493002a235c26c40158c660d8c3ff81eb035207d43d782e90fde00543098705234a23a46638cb9216231ca249c493199d19be0d383d9090212f445e80e9002620b4909882b1052208c2d3940f1e363e6c3d445a786c63e347aa41a787b2120425e88bd01d2004c41488230ffe1eec0d388c12a7a266ca8f457d8daa00ba0d3d2131056503c7d7843d217e05fc0d343d994d222f4414801301d2484c0c988230ffe169ca9e95f315ba2b545668f131ada563c2be81d311f6269424383d91bee2c145a7910e8b4f208c45e80e9002620a43ff85a7198e333c65c8ca327c219bc63945a7883a169c249466f8e1619bc73245a78a6e00d44608e748a6f14dc6358c6710a2047a29bc5370da2326c50f88c1191114de31188e91e962b5c47d92fa8927332460c8bfd18ea229424944f786f20f7c6ba44bd904620a4b01434f85d20d3a1a9ce3318cd07eeaa195cb0cee38cc0838bca83b32f245f383e3183903a645e80e8828f194462740e9918603a441583531a4a20a496681471182317c009882d24261ffc0ec843d087606bc442817f0fe22af457c808d06c616a43b788e918a213dc56985311c1a14da0ecc35301d220ac41492cd028e230462f88230026484c3ff848107e229fc17487f1086e12f40f181d90b4e02343b58af901ea07ea3b5c82918be004c82a882324261ffc3b7876b09ee14c42af899d0df60d8c49881bd18a2321c065843494ff03a4240882b06a620a496688c118be208c00992130ffe11040d78abd03f724c4630414785d608fc7d7954503bd03a61a9882b1a4a4b344148013105a484c41187ff14fe100c7d28087075a1dbc06580e9110a0234220843d06c61fc40a388c109ee41542a481fb15a62b8447485a4934b1c2c5f7413184be3aac4df83e3053e04c41e3490d998e333c64a8cb91946005c63948dda8fe31f21a9c8290026484c41187ff1182230c48686cb215206e425a83ad0ede100c46e872918c22da44468c5f06a63e2c428871c921b004c4169213105620a441187ff11ae4c6c964876f1a66337446188c10b522434456905506c62694474899b15a6325c706916c934b333c6248c31192a2fec7828bdc93370d8c82a85a91262563c98f8a8c926351dc1b18dc2921b230c460872918c2317c82a8352911b230c460803501d50d4e46188c12b1e351c57084451c1a34c46ac40eb911a327a009d213002624c407580ab1c16366407a876f0cca23741d740eb917e24c2009cc3b1052004c1a9890d119a020c90987ff01d616143468ccd295a266a075c083121a5474416835327ea004c486882b10524aac075823904e6232c3bb821d0a461fc435095f481d720b4486835315824fd40099213011a03ac33486650a46269265ec6df1af9)) (q (ReplayFast.packedGroup 6 0x33e46f58187137137de64b8ca520aa3eec5374de7992e041c2018cbb190e1cd40558b19241641547418d731492391cad08459038136a66d48c60969b2d0c38e416398ea2ff40b18bdf118222fc65d88c31699370e4618f7282c72d0c63088c31b7219240958cc91252333ca9e841d117e058c7b94db998c223046d4c92d0e6a321c64b8c75199224a46678b611ea221fc3d1865714ee3ac4724905490ff321c43f8cba9b0f03cc2614d4b84be0f7c11584a12255351672b83409a4b112c36c4cc39dda306263fc4a1151d222e963888a969b30cc64b8b4d116a22e477a4b4d992e30cc083853d04be38fc9058a67116e27c46c34aef8c2e2a3a530c7f70ff6182c2dd44a99a4a2262253c43b0952129c43c430d94c219241868b4d14c21c7432488bf015623046a5905715dd2d367248ca294c31c7401a8d2714d239246428c7918fe200c08f430d8e3a18dc38586cd14c222fc577830d198232e41bc909895df00d43dd8e8f179a2b7c46088030cae323a530c6371a4e1eec38586cd15de22fc5308e8f263e3302577cc17277e047a530c035118622fc66e8e8f15c22b7c7538d97260a561a485c8811252314c46189290e3a22fc385828b052e2b847538a6118ad1c76797857999863324667880315de2b547898d270af2242c63a45798af230645778acd19862d345fe871d1182230c5348c33196229141bc87471e66274238ecc871986332466788030af2306446188c10e3a30cc64b874d06f244925a6c5791832333c6618cc910062bbc5698f4305163c1c6588a69118623045a6871c92173994664457995de2b5454f8ad31d4e3d0c5998b7f1986332469388bf1186230465d8c33192e1d347e1901718ea2ff4797852d199e54fc6588a451a6e36dc6da8ca50af2167c17d8205070a242a577cda9190e3cbc6a28a6919863324667880315dd35166618cc91b523cbc6678803190e2efc5998d27196229bc1fe8ca50d961b943718a4517fa36e463a86950cc613e48098a8115062a645578d371a7237dcabf88930b2e2594032861b139a28fc2d0800b1a8a1074afa4db9900631847328ab1155e3d0c7838c1908065362577c8bf15de36be4608c96820304140808ce49b53330c7978cc9260a333a488c91121f53696628863d18a5362e64b8f3320aa3e426c3cc97055e30ca6bac74d25d135a631b8d809a8729446f5905c9a8322fc21941578196055a693c8bf1a4d34f6383920d2265349e69384331eee34f449192169a7b248c65d4d278866362c6644ab5a7c232e24cec86b0fed25564aa8b2d0d861b1c304887892ab0624693485f909e3ada261c3af048e36941d6432d9126226c180832d1a110f26383871115690276070800701390c667088ea91b9d076689783b506322b840ec906c8633020c63080ab1a8225520ecc08318c202ac62b8eab1c1a0f2438884c31a864f949fa8bc9020e410c74c81d9080e1f1c1208f4d075630d418c8fa9275107661da8be703b2097c5a443c99c1a3d0c1da8c570106318405584f907921b2c33086ef18be1c44261852318aa43a46a08adf1b2e23b422283b1043e359a261c3b50156315c626855b1792267409543c998ae020c63080ab29921c4470684c31d4e3aac1da808318c22f24083855b189a147c34a851500ea199404683c9047630d469e95b727520eac96481d904a60c6400782bc8987020c63080f50de2199434c869517923f2462643c9876a020c63084c3259a0f240c1885f0879130e2f185d51ad24b4426143c9876a4b3403a921129ce0b7c5e48be703b21cb408383c89ad3147c2928c4d1d7631526a1c6690cc603cc34a8bc9299a410a6a0c2972056240420984812a5616c441286ed0d8e378407d4d3d87ba1024adb8bc8954734f423acf7b08ea2a8a69ecd3d1b3e03d423b92b09a7b350469e8da89a8319a469ec5252a8d2a8e7bd86ef11e6091c55187788adb1b442b64d338db625825b8c85516e134c6222844b0876070248ec91d1dd9349676e929a98d32b4c5708fe312bd2f2e368863d16ba1f8497449079d3e329c4838c69179632c267fc9c713a9336e56f84e0983b24b460e4cd9a97e36fa66bc789066e1e125c9c3ef241d2df6b058b7d11ca2e4a645c0e702b5316e36d8fe8989312640c4843c964b33ec592879e988b014ca3a4c41812240e4a2d4c3dab6e30ee7568d7080131b5400447d78fae1aba61cc23303810b761c182dc8aaf08dc2ab4c37925a31525f0ccfb11652f661678e3c8f2f1c84999449f8f2e2e4ca9f449d893a127c43c4bcb9a02322a5c9c92d201d1c7645f80ab118222f465d8cb911ba10cc38e93a2969f17842944af79bd2219457b4b358f4e044a597c1c1188d2c166cb932e95e308943b14abd90ca35a2546c7ad06de29fe31688b2842b0b6410a4a73839e24020e0c8bf0381268e7688a8a8e3f1c7c6d741c19346070461a4a598d9a3b52504c7bb1075280636887071de6499a4dcc299078d083638586cd0c6e38445708a55041a19424d1d3071882268c61a49a58e0e1b548808a6e934724b44d241c1925a310462289a3187202ac0e089231895070661e88510e1623f45708adf14aa365c5238929038231224d1cc451882248c4d149a5a37e24a462444798d321614208888114121bbc9bf83332bea33d47cc8479001e0c6462182c5009e3de24d1ca691182) (ReplayFast.packedGroup 6 0x23b42e884bb251a3cfc72781a7164e35ac3728965128e230c4e68997185a3e1424383e1271a355c8da8b11a342239e03f8174897722fc6cb844b11f223b436592630ffe1e8c4ee837b083a35ac4738a69000a1ef4460849317fa19a4292851d09760f643b98de50e622f0a25dc7a31b2e112c47c88ed0d9635ac53488c31182124c1bd89dd24c61ffc5fe866913f612ec7c2816128e5239e6cb844b11f223b43728d6b11e227ec6538b1d19564ce47ce829d11ce26444e288c30896107461392331f0a121c57091c5271a3aac9d4826504ce0b5a3d1cd97245a2e0c5aa88f91b2e1e8c9468f948f47365c22588ed0d96498c3ff8feb0dc62c4405588f113ba0dec1c5841d18f61e8c3b9821f1e8e0e844968c812b0a0a746f09563128e08e44bf88cd015a03841f08c209707365c472838b083a38da5aacd9708962d52491c92d193d23c65ca8bb7125a248c0658bb711862e3c5d988f1173a2edc4ee8d970896498c47687ff10221b2c5d48b831aae087c1e68c4097070f845c186990cc9248e5db807b00f201dc02d805700b227746cb844b06f60e741d0821f125a2ecc4618b8f07be2e1c45f89231dca2efc1df8ba924c61ef47774c419ad62e925fec0cb0742087c1e649179b2e0a3a478cd9724591c4e3ad91908a8b138c35790fb0b8a13b42f9850f21761512179c083169a32c40b188c31a8a332472486ef27ea333c3898699082222fc65d874505e63d0c79c8ea71b6a087c63083691182325c4298e6118ea094c311853d28c10bce0418b4d1962351466481631c921c4c45f86990dde333c40893f505ee230c352834314f22ac463083691b5e318465d8cc902c60a2c3658b7f0cda214c63a862305e5214e3e3804f0692025c70c4713810635146648b4d196239243778ccf10224fd417b86ed02c629144618c3305161b2c5998b7f0d4a0d0c5ef88bf19761d1449a840d06d2230464b810710a631d43e38c4118320de41f08d5d14f22ac456988f1122e2ff422282e32ae20bcc22084810c421af47578d0b168a27b44ea884b049a0d6444a42f38e76224c44d871310aa0bcc9b04d5d9e863aac7dc8db490a7188c76d885510a643fc38990149ab31f0c1bb8053207535160418b428cbb4fd4378865c9a8324a46664d1781f611025a6c0831a2e004c5a68ccc9a2f020c68b83cd04864fd47248ccc9a2f058c6664cc38f5a044a62cc61b0e121cea615c4491225181e2dc87ed0c0d2ff622986e511e12d2e96882489693224406443d987b20f32567c26d022e1b024ffd0bb0a1917e62a185f30bf21aba4dcc94712c2265c4a184df24d9269645288ed199d245e6618c4a9217007c53048af8dde23da3ccc31d036e01d21ecc239048601d40c0916482af055c49a430d95c23834173cc5107b235620abc40301d6058c49488c1061a22fc46180ab01a605b42d4905502ae377c0d3869b0f32032c1a0845909a6563c17381588f3305b482a84b1115e3b020abd05502da058c4ff8e9914be38346b98ae10f32563c2098156915f0d8c2d48adf1b2e2b8452a8653190a31e45378c7a861b058c0758929117e02ac82a953f01a605b41b18bcd195e331c651820d197103ae0b180eb002a0c344608e49117e230c82a83630b5222bc7478ae115be38346cb90931dee245c61548af97f6331c6428cc117ba328c64a8cb918621c645878f1d202d15f60838588828f069c6408c9f185a15f464840159c9217ec0a387bb08064a1445f80150ee61dc412385210a2e50b46a28074828f22fc3dd8015028d1f666cd930a8bf703ac49a44bf8a4216520a3c7730ee22bcc290851714c103ae46081630f7603ac72485fb1a8224a425f8147189e1b3462944bf9c921eec07585fb125212fc62780350d9a2fbc4858c9c897f1eec0758e490bf6058c6a084be8bf7310c4148af30ee22b3c3fd44bf91861a6c724905512521eec0b188af15c22b9452a8e0d1d4e29f4627835f117e17ea1afce9309f21cecacc90fa85972b9453e8ae11c1a29547498da7254616648a882cb2101051e82a85a900a223f468b88fd15c22b947068a7d18a21cec33a86150a62163c27c814681d71eec06380eb06be2202075c92911861eec06382990a6a23040b1872901d641546ae8c588533310c41495cf0ee24a5c2908517012e2e7c53041639e5e0a640b187bb16861c7425f87730ee2145c2908a690fb22bcc7248a608fb3058c14c8a691c92058c14c8b4314d2321c3dd84bf0ee2145c2908773048e01d411f8e57199e2d8427c87d90ca2295456988ed088a0d0449a44bf85322d0c38e88bf00290a6663084bf053230644968cc9117e32ec5fe8cb1045620446da8d2115aa498c6e143b7876e29ba39cc9a519490a6645f829918c111ae20480ab169603cc703920e8533230414c43b79fce2b4a14cccbb17fa0a6412f87388533058c6588cbb0e8a379c4968929199e33246fb8d530f124d1c42a87390e8a333c4968cc9102211ac6f58c97177e2ccc4dc83b7053111ae64b912513a2321c2358f329373325c5df8b3319f22d246f5874513720c6c0858f17070627426fbc81119762a0456692451f8213e465293e50155379e64b8403196232ec3a28bfd02c62efc5998bdf118630cc1f1810704be379c34a892d199224a46678df7102226e45408db5248a087c27c83ab0cc61bb4a1649b99aa6)))) (q (q (q (ReplayFast.packedGroup 6 0x387c63a807d14ea276c5158c3318c214f45ef83e106f20e2c4968cc9013a188c4948567199e13e41ce84450896312c05a82f30cd207fe9028954816b32944529246813b032c66486230ace15bc27c81371b160bcc334407d8a7a041c1f08cf91bd64dac71f91b70ab64db4903403f9b72239434a868f0d36321c5b08735192e2f7c7ad8c611d46312c5288a551c9237ac5088ad3194a415435889a522da0584222944e80070e2c1478233013a0a2c01f802911e227ec6cb844b06f635ac93188ed061217444a38579132e292403e8003000e08146b1409d9b2e144203ecd97089623b401f89fb271a543c10286ab000500066cb844b11da1b946cb9263089623b42e8803f061200a447889fb06f6251c4b08965132e26bc4e68005051615e45248001013a000c0038205084e10b42458174800700fc6cb92630612112c47685d111e200a44b289cd12c226bc4a3899713f60dec1188e4f122602fc0ba807f03962c42000c00100fa000c1188d6b1c9e1f4204ec03f1b2e498c184844b11da174401488f10c2634ca01fc8f103fe365c22588ed24c617444ee837b0742009c04e8757034600fc95380b5051e003c4fd8ccd042630bc524848705fd084e1bd800f016a23c40ff8d97089623b493185d113ba0e84013809d0eae068c01f92a70f461df43ff86db1e8e0f7462e821317b6036c1f28c8317f209e44d08c44842704b41da828f001e33346cb844b11da498c2e889dd06f60e8401381a311e200fc68589f504263d1a17fc7dd271900fe2258d9711da1b7c4ee837b08960e844fd8d9724c60bfc21680b123c623b40d18f47051e003c6668c83090e00fc070897b13ea084e7ac83e6807f1b6c6cb92630ffe027400790df06f627ec8f1828f199a31742438c2f0912277422583a105fe10b40588161039602d40658f4707ba23c409683e500a62fe43ad87b9119a08e43b88b5f196e147452487510e9e245c06485e9007e21e205ac09d13ba0dec22583a11b2e23b40d186cb24c61ffc36d80cb1e8e003c47889fb083a193405a821305ee203c17f91e3085a072c0b086ab02ea26544be80e1025a0f9465f8c8319422fe45608cc3230e0f3441d86c304721a8434280c8842702d432681a30d961744065802707ba251c4bf80e1025a0f841f28c83185e31745fc836f0f7219a4332851d0a4a148c02982c5048608e403a90510d42060409180c8813b27741bd844b0742365c47681a324c617443ff86db004e3d1c147800f11e227ec5be87d3013a193405a867301c20f841f28b77199a32b46178c5d17f23cfc4668965196e27344738429288e244c847800b0416084c432895d116a26a49be854115c23a9c3c648e7928e265c36581610d5605d465081bf1bc21b0c90a9035022e21e40918bb08ce7365c22588ed24c6174414788f113f60dec4bc897f1322251c79f82ff23c632c4216848b0d5605d204ec9dd06f6112c1d08d9711da068c93185d1004e003c4788a49013a03345bb8cad245e514a04ec37b1b2e498c5be87d313ba112c1d0800f195a365c22588ed0346498c2e8802711e227ec1bd8f3f167e251c4b2899712fe273404e89130daa19ca36dc1ff001e33120ffc00f1b2e112c47681ff04271a9482841ff883a0e2c4728d97001e0a3c44792630ffe204422588ed0d9607fc32485d1053a3e7447889fb13ba0dec5958ca128ae32b4a8e8de111c62cd43b9877117fa087c292918707420f640d1894712ca25fc4e6809d025a19fc35041ff9b2e23c40078b2b051e320c0ff89c513224cbc66686db089623b493189fb13ba0dec7ac88e70742193406a86731492084c21448e78052365c9318811089623b42e8829d1f3a23c44fd837b128e25942bc899713622734524823115da02fc1028ea08ce7365c997844b11da498c4fd837b0c9a035452481750396239a109c4890916084c33948e7a71a543c47382128db7365c225800f11da1a9468746139b2e112c47686db24c6174447889fb06f6184c4904b11a3424e32576c44b06f610a4a238331234124862bc8a48922f2ddc5958ce48f47360465b475b8f720dbc1f982c48c271aac8698205288d0a3e0418d97089623b4828800f8eb6003c25d8d9724c624843098811051e32622bcc30928921c4a007c4bb001e020c2bc475b8976003c2bcccb11b2e2d0c9468cc88977003c4ee88e509761d6c04188bf0f462d0c2bc47a3810602ac34c8bdf089603a41e688c3043e30cc1f08f468eb7245c225800f1662365c47289a48c270a3c64f44bb801e27746cb844b11ca0dec45e81630f7a498c47687ff0d961dcc10f83a1019619945b0400f897623c44fd8d97089623941bd8feb24c623b43ff85d10d96003c3ab8613043e00a41848f6d19aa25944d88005051624b41188909040a34a4a3946138976365c22588ed0d961e8c4ee837b1e8e0e84065838b0cca1a6449688c31571003e25d8c371b2e112c6b584bb15da365c9318b7d089623b436587ff09761e8c4ee837b083a37843ad83a1019619a47b48665001e1a542948f790c2655340388073159e4f5c1368611266a0bb47a9475b9b2e498c22588ed0d963cfc3e985d11fd635ac47889fb06f600a4112875b12ca251c4e6899712260584361870516222e0e4618c1c9623121c067938d017e2c425aac3e126ae400a25dc8f113f627746cb844b24c6) (ReplayFast.packedGroup 6 0x1ac2978057006e2df445e803f0e2222fc74f806b11821a2c48088fd09021a3c56988eb088a10ec9bc8fa5121e0f5c5408d5318da13845908c6887af015c01b8b7d0ec20f5c1158c6917e91a3e01f8f431d4e1d84636821f09c23e945f9822b121d1a2e5be88bf1d3e230405588bd007e2b8456f8f43270e365c3b084f911d6087c3348663088a3e9434c81fe866f22f446088bf120e00fc3888e9f00d635c41198ae115be14bc7a18ea71b2e100c9a18c6c822b1a1445e88c1117e05b455f8057006e1a1445f88bd118205b401f8e270e2202ac035868b022a1a646ef810721d218346898d71090e4e145708adf15c62b94a65853d0a723aac6cb8f1314fa188c5908cb9194e4ea475e90ef066e462a306c8c1117e02ac45e868f00e616c49eb8ff30b4e2b3c6f2860d0bc634ec3348ce901891a3e45e88c1117e55c424b849910f252642db95a48d1722f401f8711117e02ac03586cb0dda1a2c6b881c12bce3a24ab8468b95c22b947068a7d1d6232d42ad81a6822b1a1446088bf015622f433181151ef25692342c8bf0156249c44086ef11aa4dfc7bc85a70d8e20c407c446988d22acc05a406b918601ac5ff8c308ce7431c03a464d8ff6227c3fe46138cd2199434a8f788bbf007c94f406b918601ac60e8c2c87b32354332412787b2090c11c81e50d7e01d46a880c880d701ac47288c31182308c89888bd007e223c0938a69143e307a152c08d28ce077e45e88c303be551421d406b917a00fc47288c31182308c89888bf0156308461282a5183e2e0c0938c2d0f7601ac70845af8f2e3ba48b142a59186230461188bd007e22fc0558c250e32308436a85a9160244c429e8e9d2bfa10d44888a5f1c1a14146cb8a4715c21ac40cb80570e32005c47688e91f660a9221ac53d086915e622c83448adf18f438c8f048ad7078472145679146311a2aecccd188e32dc6568c2f0e8a033a299ccc5196e32b45fc8ccd185e214412f848727b514b60fb811b02b112f6a198074896f025caa88b22894f03941d6433d867a33c2214c46f27c63962156c03706723cdc1564377884e10bc0cc91c4868741741dd8f6e806f2ddc01b88bf16d50a9618592a680770ffc6c487b9048a11b469f403796ee00dc85940398a66090c7bd403786862d8c31e877d007200dc01d8b77054a2dec383867d14be298c5238d2d1ba61e243c58b670e9a212c5b780e906ed103602b86d11f8223b435786b10616171c0cc92a686ef1fd4368944c854b2ddc4938b7306862d8c31e866d006e00ec48d8b7f20aa0a94708434396ee020c5bf8711068638345708ec116e624b45a9434381062dfc3888037007619ea196c3830ab90bfe0c080c882f70bac171818502f616bc03a42f38126025425381de851f45440858d4284a30704aeb8ae115be3aac0078bb4842728fc2d140a3952234543fb40a186c632542b58c850bbe244204fc7071fa101363739062804b015c0128e31009901ee1b7840b20ed01e63df93cc80ef05fc03a405b848a016202bc057176d0166237951280af084c128828f11822e841798bb300ee01e402c807b00ae016c772809f174a0d0c05583bf14d22ea204fc0a1013e028c368870715961cfc3ff881114ee2ea43dd8a090cae2e72179c8c117420a3c5d9807700f2016403d805700b60944772809f1732287c500834285331454331428f925a2e5213cc8231339094645f8bb6846b310c11a883f10521dc4ae782990baa55dc7bd9546846b1dfc1284213977624a45ca41f5a28e0d620b3d4012ba222820b1cb170e79052e1ff8df0816b060c4aa409d95022b343b088eb043e1114a71403f917e02745a1871d199200fc0b18cbb1182325c0a58cb10f7a12f40fa87730ee231d411c824309f2147429280751e1e3544518866514f62d347bd80b482973cbc5a18cc919761d144608c97013a19245998b7f199e20440a58ca5114a3ccc5b69055076e2b649748ce109be2ebc10388c3143221b4619414b96863324667881119761d144608c97013a00fc0b182f30cc6199427c875f15022a246908cf914662b547878c750a2a147c0b38585029601d41b4893482cf058c04e88c3007e198c28f8c610122306475792630902348c625414b8f8e10442c2804f01ce08d403a40af86020cb41ac89d3146a25a42d181670e1a1aca04ec8c1117e32ec0b180af007e392458c8ca5190e2d0c38e8cc916fe2efc64b9055013a21fc63a804f1e5e333c49a80411832052c658874514de0edc6708ad3018221da0a5c0e90cae1dc452f852124c23c847e640af917e2f7c46081631c92415458c8b430e3a33247978ccf029632c407480af1186279a04ecb431992058c3de87c70f6232c463a8ddb197501f620880f3241e4b9c1bb8667096e27aa01fc8bf18c224b4630803f0c92387c34a8c7519761a640298bdf02c60a2c5998bbf19921c743118929199e230c619807d18322b0c658881116da0bcc04e87050ab643fc52f8a630dc61b945418f13065a36d204ec6c10b62024201fcc61013a1a6c347803f196224b47978ccf17be332445f814b992e321c0558738807f058c04e8f2f199e00fc2968c18813b02743498da8813b3184494805302c631842068c87199e2d8404e87bd007e30648d188bf029502766678c75196224b49b28cc880fb32ec5ef8c3316662efc324868b0d2a)) (q (ReplayFast.packedGroup 6 0x2534240934918bd026600788c1117e02ac0098695013a00cc53488bd007e230c04c90e901f21ca4a3b8c0300d622f445f8adf18ae31542508be481f322fc05584690ce5026645f80ab00261a54332800f006629a445e8927046607041e08abb03124ef42c8400f917e02ac009803314d222f44948099001e08cc0e080f9125a183207cc033117e02ac0098695013a02644948a69117a003c11981c1281e3124a7e849710f216dc240806b007e1b2c70593f51d225274a608beb10961ffc7c58cb9195e1c3c5fd400f813224a446088bf0156004c34a809d006629a403588bd007e230c49693c902da1c4400793f506d2214c6ef810716aa0704a078c4929fa120424b8a9310f23aaca4e8ae12495003e45e803f125222fc46080ab002629a4019892d02da1c4434a809927921f1c03588c30cc6199430695a30382563c2db848715c22b7c8048eab001e013ca864099917e02ac0098695013a024404c409d8dda36f204cc8bd007e24a445f88c10156004c534892d02da1c442358ddf0066230c04e81c1181a01ac45e803f117e02645708eab2b6e0f8c5f98bf1077e2fda04ec8bf015624b44948a6908b23e94306834126f24fd43308441063e08ec30380fa813322f401f87111182230c45f94772b1e39a42408fa510964de44e14033806624b400988bf013a23040558a69013222f401f81150d9603e208ac8bf01561a547d380730cc61994a39851528ce031496682df0476077a04ec8c1117e02ac0098a69013200cc3e086951f4e22f401f88c3013a1c944968233186a045407c86cb024e198a07ccb7d01f223a208ac7c1117e02ac34a88bd1186025c31483f1050e0dc48f681150b16145407d82df2722585a08ac6290a92183c07d88b3063e585a04ec033125a230445f80ab002629a404c8b7d0d2a22f401f809d01f32b346b6949e81ef0f24628409d91d223ac3658445057207fc3324099806622047ed4033917e02ac0098a69145e22f401f88bf11822204055801314d205b43888e8f15be365c57089df1e862104a9f8a451a4e1a547d380731d3e01ac0198beb2a4a02649d188eb06f2503c36586630cca255427c85150196031416f8d3109920c8c10f839f0eca0f7c5f84033917a00fc45f88c1110202ac534816d0e2254fc34a8fa700e643a4201942d27460eb41d586cb0476198c28a808c8027230445f80ab117a00cc009888101f202743ff883706420c5418f94cf01ee0eac1d888db0806304428e82a481ef349c03588bd007e230445f94ff01ee11040e08ced09762b7a07bc8c1117a22fca7f806b007e058407b8b59038103de46088bd117e53fc693803f087612047c586cb01ee48141ec40f780ae22f401f88bf118236b456688eb08a649045708ea71d56349c7c586cb155a29d4035837905ee04b434c80350cca45d4062961704a60f2c58684c11a0e31ac64694d50c4604348c4409d81f2004c4408033118222fc055806b117a00fc1e6821f0486091c188831d013a1b2c07b87710f6a236469392cb29fe533c333844108760de406592050902116c6d68f8b13b6200c1cf83df17e903de04e80f900660f341218055063a08f418882470026230445f80ab117a00fc461851d0cb6198408a8441019207040f288d703fa40b407b812883fb230446193a5125a07f20f2c00529fd045645f80ab0066147407c83cd048608f412388bd01f630e204ec0f900660f3411e8013117e02ac04e94730a3a03141ec40f9802600cc45f80ab27ea03e404e94730a4a22141ec40f9802622fc05593f5022a51cc46a80f8824f38b45674115917e02ac9fa88d50cc5027699f8770802700cc46088bf0156004c1e6809d27ea37846bc8acf0b6201d408a80f5047e0bfc0c081e522c9045646088bf015600cc009809d27ea35e456785b11bc20f340938075117a092461c958b03063ae4ab7409d8066004c1e688bd0486091c188823d063a340c68b8c388067230445f80ab117a230c08a809d006621bc2af8251104e087456794c10ff656ac0e095cf15f60c4c18783d700aa08cc12b83b1256e2c4c04643d78f86235c15e421d822a02740198abb10961a1445e803f118222fc3f9821d0312110c220848103ce111436186cb269232e464a94dd195e31cc47e82f19d523aea10ec09d00661fcc7bc85b9022a0944438884b0d0a22fc055806b117a00fc0e08ced15be365c46a86630cce1b2c10e892d1b45087645f80ab1186023411d821d050e101c6ac4251822a02740198abb10961a1446088bf015601ac45e803f11864fd413685b11ef21fcc309807505e2366407894950e0a0704128900318123014607829715c100ce04e8115118222fc05583c107ae4fd42558acf0d821fd401985df1b8912ae04e811507ae522c45f80ab1ef223545b443d7904e2bfc3fb862d061e234c45943c1917e02ac8898e9b167a522c0c186c712aa06dc309409d813a045419bc8c112950276342806b117a00fc46088bf0e22027465c8c732902330484f84ab284e0f0453542979d4e38342ad8ebb17a502765be88bd007e1c4445f8e9f022a23040558907066e24b414b8ae115be35b49c38d97013a13e447488eb0d96111433486630d3207fc15c4337917a230445f890716fa00fc3888e9f00d60cdc0e083d70d9623a49d18ad3159a14bc6b6868e87af22f401f8711117e) (ReplayFast.packedGroup 6 0x2c8463e8ca7015600bc3dd8e8f008603a404440c78046230c45e803f001e23040a380350ac60d8c036863d00d60de482a88511c223ad45708adf15ca112c52a8e0d142621f453e81c10ea20f4c07582cb027101b6035802306f222f400780351182415401f88bf1936328c03685a906c631e484c9219193a010c74984f9018e158c4968c9f10a20efc16588fc818f326c63384931d3a120c64c406d801e22fc03688bd118224b4249406d806a003c65188bd007e22fc64d8a6919320efc4914023801e008c605892d006a003c65188bf193622f401f88c1193e124c1df83531931008e01a806b117a00fc45f863d018e24b40118ab502ae076c00881a700da214434c8bd483b722f400788c120aa00fc46188bf14be38345238ae12b1e1164a084157818e24b401a88bd117e008c55a863d001e230482a806b007e0d8c0ab8e9914be38346b98dd10abd055e45f88c1117a00d4063892d001e0d8c0118ab50c7a4154035803f034e214459086db18fa010c70686530e6e032c109834108b2076a011c035117a24b4201863d001e230482a806b007e22fc47e8ae11c1a07ec65c8e33002231cc5ee80230d3610440ab406d806a22f4201803f117e10446148bd519ba01b2208d2e72c1e03cc277847a83f722f40078035007e24b4460905511fa2b847068adf0c7a01ac00c8e991fae2c340d381fb04264844079869916525322109ca471b2e0d8c77b88e911da1ac43578819102e066427285f300ca084a0fdc06b117a230400790551d3200fc46188bf185207ec1a9ccdd061b29a407542e7a6f21fda063c92d117a00d460b88bf181e00fc5f59141182639a450f8adf180a29a43dd8657180d00d6494806b006a0e040e080c7141900d649388bd1182003c82a803f118622fc49495e715c2383438e85a914260c34173803f20aa579c5708e0d0b52314433b8b0d01fa284c5728a7d006a1044542867506a61b349238c59180a2b8452a876b01550d4e1a98c9a882310442fd9566882310442b0430d9182314445f8c57124e031c18688bd007e003c4618729111a23042d49055117e579c5728a7d15c2383452a806b0ea21d3c3a283d30a6a384c62643d387a631ec58e8c9914b244ec9518e9302161302186c8c1001e230c45e9055007e22fc18695e68e3b249c49488c118a21c3e45e88c1001e415401f88bf2bce2b846d28a131c1a315c3a28e3318aa29a462646e7a0de19f236dcc9b197223742afca6d15a62b8435886af2006157a35fc1fd01ed10860ec80f6865b1afc5fd40af997232bc6518c170e8a18f4210406d94d222fc45e800f00d600fc46088c3065a01b412f80ae8d7f32546398bdd16f2305a196cbed17de2fcc5fb801717d102be79d8719280e327c5e88e3f10a24ed2036ca69051601ac45e803f1182230c45f80af10a22c9c64881a718de01b4a65810707c6011c1e284c3130e3d22057c25f11fa2b847558e0d1d4e1e1c505878b116a22dc0fd8b1518ca2f3c1f1900d02061e0c24680ff09ad00de01b832c80af00dc02b80ae8d73015c48b469380ae4a9a347c05720e11a2e01b805713710b2e01b82ca801300dc02b8008820300dc02b81008d0b00dc02b8d3c8ce700dc02b8b708cb700dc02b8c688c9b00dc02b8fbe8c67015c01b8f568c3b015c01b87688c2700dc802460f806e015c7004043806e010a306c0570c3917d601b80570be910e602b8438827f015c09f457580ae15d2303c0371801177e01b8b1a8b23015c01b89e289af00dc02b84d68b1700dc02b86328aff00dc02b8b408af700dc02b921c8abf015c2bf444780ae00dc223422f80ae08ba2adc057158d135602b84d48557015c155452f806e396a260c03720fd12ee02b8d08895700dc739436180ae00dc1b040c180ae00dc060445580ae115223cc057006e2eb21adc03706b511ae02b80371c9511a602b803728f505ae01b805702d5116e01b922e880f00dc02b927282cb015c01b816487e3015c3d443d980ae4fea1ebc05727f10f3601b805715510f2601b90d2878b015c01b921e878300dc9564371806e015c798433380ae3c5a18ec037226d0c5601b90d8862700dc89e430f806e443a17fc03700ae477a15cc057006e423a152c03700ae466a143c0371de1095e01b8057227d094601b91d6847b00dc4a2400d806e003210ec037127d07fe01b894283fb00dc49e41e5806e015c67141df806e015c4b641d980ae00dc4b441bf806e015c4a44129806e015c4b14085806e015c042412780ae251a08bc05712c9019602b8064822b015c4b040f980ae342a07bc05712b902ae01b9080813b00dc49d409980ae00dc4af4033806e015c717401380ae339a007c8bf1182003c00980f703b1004e02b800f118222fc05580130d2a02740198a6900d622f401f88c30132045449386ef066603e47b587292b4611e4a3b85b71572481457086c313be3aac3828117078a0f0c62b8c510af606fc57e9558822b003c45e893500ae01ac45f88c3118222f4055801314d2003c04c8c0306f21f1c019803f0e4a2ae462a8b0918ae31445e480f70e8a041c5aa90b903820f044258abb1cd206fc5708eab1c1a284c1e3936d2235026600788bf0156004c53488bd007e026437790e9117e02ac04c93f5006622f4377823303820b8c365800f007e230c74d864d10962aec39786b9088a))) (q (q (ReplayFast.packedGroup 6 0x5760ea81dd02b908de11b854287f300345104317909a407c6db90f1112a19345d74275809e0fe418b887904ea0b0403a851f0b2a17743314119823214da18bc04f07f2104403a86010a2a0b0413893c119150b0616083170585104628f86270b29103e42b81e488134f6447f440389ea100a202c1fd0069100e2a995fe87bf200479543d3837211dc1d6426983be26dc1344363a3721494048435f87c6346a1a9c6b10683291c52f433787c656dc75690ea865b42148a984a4861b360ca5e42ad85a20b34319426d8e0a1b1482a4237944e077a109c6e50e79082608b8aa11041080e91a873283f7072c35841db8b4a3ed201cc7bf007107460798f7b11ea1014a3141c1811a19920ddc8f32ba633d20d3c6230eea39920b6c6690a4a50b201cc8f30071055e382870b1d163282050c5250141053607983ef0d1a130a0a3c5132a2904aeae7877881d703c40de40d38ede19a2057c74d10a217bc47e8ae115be3a9c4b587850be6407a03fcd2700fd028641a877a813f08dc0a5408996fa23a203fc551197d01f66658e4f195901b600f809327ea0bbc1368669246a16b4a0581b7281e11fa035c0ab120100d6407880d01ed00c664995d50e0e020c650402f8d6e1acc1e486d3022900b65fc814d185d00866ca83a2802b08fc8e3400f806a005462f802d025a008445e8035002a003c460905500d600fc45f8b0918a6315c484863d005e313c02180eb1606300c2af80cb081238341d69267088a31340e888ed0d361f0456b8a7d06bd00be0078015006a242445f8c5718a62c24016812d004222f4460905500d600fc46186490d3200bc601837901121c3c626888f14d22e2462a8be704560f7c6a584a10c260c0c52e402f805a1a6401a800f11864b9c90880f300fa06ec333812b0a3e1c02016c8bd002a230401a8c5f0042003c82a806b007e22fc0188c53005a1b4462b802f180500c600a8bc8805b0e2c01088bd002a003c035803f020e314c7ae8e0d15c2161a010d06d002b22f400780351182415401f88bf00423224646879b192a00b409680311b2e291c49681a702da01b42d490691dee1abc85887ff191e165c63280150fea57fc34d87bb009e181442e406d917a003c01a803f1182008464a9055117e3234016812d125a069c42888fd15ca29f45718f1315c23aac0b680311b2e103c3cd8c89162a01ac8c68a69082231946048623228a0de47f5829d11c21cfc40b868f00fe1bac1ef84ba805b2304010802d181224b44608035117a00fc007879b117e323482a8c9102da42c466e830d18c900b601088c1179e00d445e800f117e322401680311ae64f2c63b8a69066e05b2018c8bd007e23040078021117e323482a8adf284a23f2016c8bd007e23040078021006a1e6c45f8c8d20aa3194858942280470f841bc8ae115be2b947558d9714fa040c2b688ed078212347f282672019008645e800f006a230482a806b007e22fc011838b06f201b40108cb9005a02845ee8031213e014c196809f04a62e0448640a18d321a6c1b18c8518e6427c8588911286a028466384f90e9a120c660402d806a00840368023071622f400788c120aa01ac45f802d18e624b427b8ae115ca295470680af14fa29a43dd836306be3212018c035117e32e431e806b06f2004452f8d7327963214534905f195d00b665c92671c1a2b8449684f6804322f4007802100da18f401f806b00460de446090550062034c0168b0d0216051c708892d034d051e5708adf1426365c523887d0ea223a447686af03fe114c22885c7022900b6011802100da034c31e806b06f222f401f8f890382051c5248a1514262b7c50b8ad30059051e31e88bd1182003c82a803f028e297c56f933d0cf9051e31e88bd001e230482a806b007e365c52388ed0d6211140b0926b087a2b842408eab1c1a1b9a069c6d100d9031e170807480630084011806d00d60de445e800f1182415401f810707c218f433b801914be299c52489f10f020f1a017c3790c7a42641f08107025a00440638af50032297c3a288511b2e291c2064021804601b431e88bd001e230482a806b007e1b447c481c1004200c474c4021917a00fc45f806d0da22c840178649004618f40078035118241540358bd50d3202246358a69125a329c010881127462b645e6884b0b2e1fd457f8b45277210c2044c6d10112297c7068d9714f22b84476856d0c0d02261bc86d1018e18f45f188df1eba0c6c0448adf15ca365c53e8feb0ada4304888408982160de46e5833902720eec0ef89df12fa07fc10491d1073e114c070402f804601b431e806b06f222f400780351182415401f88c3117e0d8c04480d3164231f463580c7005e0a3c02195331a3a3a4c99680ab09c6372c7c083390272277c70688df1eba077c77283bb03fe1144104839a827329e415640d3a0aa00fc069863d229603ac5428c631c1a28047098ae11e6e071c246828681d70a3c31e914b06f242e406380431be61d443a280ab03fe3e04074c33903bd034e01f812d005e24b41014089925a0222063c63d25e62924509848f14be29dc56f8011055902262b1800f006a0d8c011806d0c7a01ac1bc88bd1182415401f88c3117e051c0448757077e204406984b116422b648928f1901aa13b2044c035117a003c1b1802300da18f403583791182415401f88bf018e) (ReplayFast.packedGroup 6 0x11520d8c8951b1a12ea0aac40b01c605520d5c2730472180426282be80db1e9441d806d104620a4302406d8f4a4f3434a81ab118a01b429184af082e20ec423808b095a3544159892e835706ac3d293cd0d2e148c20b8d77107612bc03688470116481425687ed26a206c420c8f7d0c1610fc4628888835706ac24084170a4635dc25687a5107612bc036884701164f3434b92050d2a240c3ff88c5119a4aec0d88d5100ea341415993d704da311c3038add096d06c620b87a50a461ddc2a682b705521e7a0d5c7a5279a1a5c29184171aee20ec257806d108e022c90286951206231446681ab00ea34149eb8d608357105c3d2883b0a4612bc0368847011612b49e686950eee10646a881b1056e24dc15a82b109b101b63d293cd0d2e1a54481883b1086106446288cd03ce01b40d5843d1ac106ae0d781ab011501b60f387a5107620cc46293cd0d2a233420b88430832148c6bb84ad0d2e240c3bb84af0ffe1974172808b0e0a1cc46a881b105de15342aa806d188e12dc2df872d0ac20a9c44f879e8b7f181cae044b79862305c64a8bdd199e041c5aa41e78f4a20ec41988c5119a210c7388417095a148c6bb93cd0d2e1a5448184af0eee1ffc2408613011635442a687ed096e2c942df81e705c912deaa88169096d184e36586f120aa332c474860795a62b347558d6d12023aba20cc1b72152022a20bc7a5279a1a5c34a85230eee20ec20b8e711086106411f8219118a547425bc4b70cd242a48fa44b7a40a1e642204419919a1e9441d84171046210c9e686970d2a240c29190bf01ea366433490a9035e0eb420c89251fde358220bc8c5119a1e9448193cd0d2a20ec3038d9f0a4612bc7bd8669105220f434b8051056e1ddc49b80f5082e2bcc0d88799240a3dec22084b70b7a2b3c6b046078f4a18169e686952bf10ade29187a510760adc3f685ff2b25180611c87a7273117ee33186650a3e354403a45ef86de34d404845c78e8a374c66b82688b6b003c61745a9a03e03b42cf831684a329e45698ae11e6e1cec47488ed04a2172c1ec45a79b2e291c99545879ad2320a2c2c08513b115fe49584328ac322ac26c45538dc6293a2a8c3390c1d152e0ff8a388a6f1f647b7401d803a22421dbc745076d14d650891a8876f18dc36f8a6f26ca20441db8ad315aa365c9748ce1040e3a9c789824d070a140c285800d043a19bc1418a3f03ca213438685a316b914ce87d915109da14b214ecad31e6e0a740bb452da1f6369c819934c8a531c2c6b68a1112020ce49be86b10396183a289c2871d9d05ce5728a7d1d6231941658c04816302c40cb817289ef48ec56f44f5889e0ae2279c70b1df2400a277ca5113b642b226acf0509a9138e3a28d8e899b297c7068d7315c23a4c32985030afd06160c2843c89872b7c5238ae114aa1b5c32981970d61096e42c825b201912c66e081d92a5d128661d909a8927298c7068f1314f21a1440a915e88ff1d1463f8eb288f70a1c3a04283951e2abc6ea8a0b0cde087487a4217842e0a0a232c4f30ee1100e41a925a87ef271c0f242e190062a7456986a68437035406e86be840718b43fc4113877a374a04dc09b022623cc4148cf5105e03d485586690a52007c04887928377100481441438a66311a089c09b1256247c23788f7115e24a466686cb0286331205ac46f123e24a449580b5022652dc7bd82e31ade119426383f71c35044e4148cf5105e411407a8091098e2c2c9bc92d88137247c494892b02b2026c22f80b5198a31c465b8ca110a21c2c47e90b115c61b2c789941d296d02d637780b51cb1026e0ac809b123e24a449587d30226014c4728b2b198a31c465b8ca10e16188c42890b111fa1b2c36986cf15c63c4c732830511321ffc08b835111ee2a8423884cd10421d5c3e48a4d2a39044e0ac892912561bbc08991f31cb223dc0c987ff165633146388c15196e32b462388510e8a39945588aad1e863a9c6b694eb248a2af447f85070571044e47a80671b0624ac0dd409b923e24a4495809b199a24ac09d89290406086c63889291256324c656801708f6044c650421b925232da101c929196e24a463889292952324a0ddc5b10b4d056648f8d40828731c46508ec7196d04ee48f89290d1a06ec09d821b1ef61bdc37788f502b2050ca8e415985c653044588a610b6a232c445413b8d1a06ec48f8929080652dc22f8f7b0dee1bbc17082e30276039c448843b0996131c0ac413b8d1a14542a584a127e63c84101813b0b19100e34684931252311a10dc1bb123e24a4a5b8143032308cc5974143881624a40a188f70cc619942688d830a3214942ea80e70ff6573c10d82bd11961f220a1c40b08fe247c49486f91ef61bdc17088f506d2064433080e70942100c43c87332a620d1c9e1896702861a1a201c11b1e52079c34388cb080512862a98f9283230da420593f30a5a06445a4851d09e6233c3fd95cf11961f2457d82bc8927107423f90db0816013c2418cf5092639648d78d8289271bdc1708f2109264fcc0ad85151121124e073854b2521120e078841088ff1bbc2c295f51cb216c46c140a588de029447b447b923e24a44148c430ee2149428e8d830fde29848f983111ef511de45b837d06fe1d8c0069438882b1be441c42e18dee3dec37782e112151046205841483bb0a2457d88710fed)) (q (ReplayFast.packedGroup 6 0x503c92b807508760c4416f8f2501f514d601f837f06fa0dec398880f11721d8c38582e50b361abc5238a7715be261488e85511201101627d840485cb1cc445c8c5b08a62b343cc8a110fad06a635586db0ffe0b94597837b0e4a247c01f83eb08de24ac47b807f0d9611d41e98729028e568434581a914a10b9638e845f092a2b2447b843b02c206bc7b086cb123e24ac01f807f105a14d43458ceb05c914d622f891f007e24ac47b8ac9035e058424a843b07d60fcc3928af30a6a0b7c07d88cd0ef21dcc28b86f8905b22e43858ecd11f914d636588b91ef601d4394868b1afa1c2c29a8a5090431a2c03a401b831e006c07241b388822cb40d942f39e6a1baa049c09303660bca40ac18f0d150b3e3858637213109863a382cf044a09844b848018c9a187443c47fd889203da3fcc3e50e391f063b1831d062a27d407b8bc707ce4412356c6e116a11aae3ab849f8f82062c24f442d948e25ac21686ad0d561f1a216ca4713f610b43ef82d3005d1fce360952705511fbe8768e2d2bda1b0a178c7390dd6003c17884e08fbb1a5c6de47db8e721cb43ecc4e10fa3233437547cf879204523e4c8b90d5a10ba3e3c7eb0d5e0b4c32182ac8f87291c3e1859f0d5d1f0e5238a4923520e1c0b547c18e721cdc40086da8e4f1ce4401873684c72894514821d04c606fa2d3c6d50c6e169a266c7710ef21efc57940ed9d9638145478ea71506291c4b58ab10ec21f9469c80ed21e222542cf8baf040a1332391c1e110f11c0631b921b160d1bf639c86eb0afe1d349ca45c39bae3aa470840298052226a296c7070a59133619385c288731c64266435d8c6a10e20fac1f506b9017602f805c8d6b22e435a469ba6e61a6a37dc06f1a191a9635287008deb1a9437e401b8d4a006a0c7c6a5031d1b1e35286fa8b771a942dd42a98d8e0aa2361c6c3055103ee07d82a88303060415445b38b660aa2376c6ed05511bc637882a88de71bd415446bd8d7a0aa235dc6bb0551060e0c182a88313062415446ef8dde0aa22d6c5ad05511a2e37982a88c9b1c9c15445b78b6e0aa230ec723055116e62dc82a88b6316c41544057911e23944268f750c661cd2014c02900ad14b6366852c804f009c34545c385f21932223c37b088d135637185c2899b18f426644398e22135202ec05d0871076e42681da84b7123412d45efa552187208ec7b302390d869878360898718dc26144f58f8a17ba226c44d09e90d564048cfc868b1ee41aa430d80e60c3210dc02704350bce1a282f28203377408045918e161f6a2bdc0290b21093e3df824e80d31ecc034402b805615ea117c029045d130601584c089071a5c24147bd8baa30fa3ddc7bf2a41133e1ff84ce8f6b1b3468e407785d601da389c6f7235d0c2618487128f6320b45c2457389e215ca3d4c1c50c1d1b0636082a88d8b1b1415441c383860a1a364c6c905511e8e86f85230d2e2da4421443388661cdc37587390db63ecca508d388bdb1b6c01f86eb10a21d8c394855d15a218e418e89d5144a150c2f691f88d33224434c4001a006000456f400f801e464a2c3c00f0b0d00b6007802c8063003c0184157801e055a03ec00f00f9050e00781428acf003c2b346b9801e1ae22aec00f0ab91e6e007904a8f33003c6794149801e05220c6c00f03190fb600783ec8f27003ca6b4783801e441a2c0c00f0b011e06007902e8eff003c7204775801e52da3b7c00f1b251dae0078e2a8ed3003c5fc4763801e2caa3adc00f126d1a7e007869e8e73003c65f4737801e331239ac00f125d1cce00789328e63003c665472f801e31c2350c00f0d411cb60078c928d47003c3514729801e320a392c00f18291c760078bda8e1f003c46846f9801e1f3a375c00f196d1b9e00787c88db7003c65646d786720aaa35ac6af0d6a07349cf45c390364bd45ae8a770b861cea333d0590c7a02e48bc8a15142e1ac20e0c08d03822d3c33346d38c7a4ba2367c6650cd21a2494f4083801e020c1548c930c7a00c466590510d5d1a9e0078ea702911a6e3fb80770fe91a6607180c88d2b003c49c4685837e2aaa330c697279919760078c5c833f0a340cf46059cd63992156c16b005d041631e86051426041454e82ac8c67020c154462f9c1a0942017c02f0d9e1aca156c7e7055a1f92313c71513950f064c283c08c27011c870421995c2196c73441b3843218ba0a7c14f03650fde1fb82d48c17282c2d446079f5a3b8c80b45e591ea3ec47bd44318bca10c2302c63d26ba19da300ca950ec917ee7f8807481c303841d04485a08e00fc38582a9001e1c148d588f7090a1b0a01fc03f1999166e2cf859b0d7d05ee7bd817a86470dac19145bfa1e203da2d5c0f926190fbe1f792031cfe38e22aac6891311131600689a6896f173428644af8a96168224ec8f7087f10ec1718f7a883308940ff441786fe07fa1edc48108790bbe347874085cb1364495833c857f1e1c3c5874f0a850ade19a860e856b29fc3fa42b18d2e05ea0a0c62102810aa60078ca0854f1234990429988b20ec41d683ff049509d60658fbc84db012410e895882f70a642fd416992d61faa03bc2e905c605ec43c85ab02d201da084c4970211085e40d80f883af0fac24e84d90366075c04983db119a085a11ccda10381046634b848304ea07dc08c41e78ec20e5447541a18342) (q (ReplayFast.packedGroup 6 0x1164200801517ae129c0388275123e23dc0498815036509d60b685b506f21c9435586db0166100422c8f9f0ffe00542538bd70a361dc43b480d90e5222e445b87390e621c9c36f8925007e2bbc13a416d81b21ca405986ab0e721ffc467803102da18cc01f827b0e621b7c467872d07ea1f6414dc8b9116e2b8456f8a551b2e185c32988ed07221c9213dc633007e233c39686db08be23dc49586cb0d161cdc1f78e8d0e4a06a60b98563059505b606c87290d9a05b4564891f02c224ac01f807f105905b606c87290d9a02cc46780310e5a0ed409688b9116e1ce43b187311192200c01f800914be29dc56f86672212053619c911d0f2e0aaa06cc0b311721aac36d87390ec61ffc06c814d02da583c392837906fa0dfc2da88cf0e5a00c40d488f70e622324393880f0da209ea0d4c6ab0db602cc06c816d2c1e1c941bc85b5119e00c40a6844508be503c39888c90e4e1b4401f8e71001e1e620a6c0d90d561b6c059814d02db2cbc2b3837b07ea1c9490780f302d90536319803f01b202cc3ff960f0e4a0de41be837f0b6a1dbc46787db15c22b7c7068d97029a4d6c398414d8e5a1aac36d87390ec61ffc3938feb21be00d43978be303f9036605986ab0db61ffc06c86ef0dda0534b0787250aa20de42da414d965e159c9f6837b0e49036605986ab0db61ce43ff81a9165e159c1bd83f50e4a483c23a814d285a1cc439680d90e4d06a636580b311721aac36d87390ec61ffcb07872506f20df41bf85b5119e1cb401881a915921cc44648727101e09ee86f82e50e5e00d42cd81fd0d5e0d045f141a98166583c39283790b6a233c018872d0d9622e439c81610d62291c56f81a9123e00fc93a892b0e6d06a60d781610d961aac36d873111921a94393803f1ce20a6a059c8b90d561b6c3ff871d016616d42b383790e4a11640d482f30d9611d43988727065609ec1a981b284f71ffc35586db0166159c2da83790e4a06a417984750e621c9c19584b50d4a1ffc35586db0166159c2da83790e4a06a417984750e621c9c19586cb08b21c7445c80730bc23d1413d835382c21014396803106a50cae37686f100ea091c7e582df15f23c9404642f383521aac36d80b30ace16d41bc87251f3e1da422c838507061c7439c87630ffe4ddc39887271006203c1798633007e0cac25586e5006a07f426d857d087a0aa43618609021115f60c180fb047e40f416f8fca865718cc01f83e30e0a00c438b87150d86232c375825f0afa1edc13a872f152e34b4023895315c60a848be832b06b515f60c1879489571ce44068379070222e43b182511c1a3a6439688cb0dd6003c7d98eb515ca0f6453e81f104250bce05985b506f21c942b387ff26ee1cc4393892505e50d4e1a9801085e71ce405985b50ace0de439287ff26ee1cc439386d1101a0e0438e88b90ec600fc38582511c1a3a6439688cb080a003c75a819907b109d63d082f283531ca405985b506f21c942b387ff04ea4ddc39886df0e4e1aac36d8f9f0ed2116438e88b9035215f41d881b302c21014396803106a62c3a202c925119600fc14dc00f105906a639483790e4a1ffc9bb87310dbe1ce4406880f0d560e141c183810e3a1b6c3b18633007e06a446586eb001e097c14d84050e0a1c5c38a917d0d861234255457d8e521cc436f872511721d8c06595b10ca6364452a803f097f1c2c12842758e521c7405985b50d561b6c2b383790e4a3e7c3b484590e7212fc398891f125600fc39b8275119615f439642758e6e1b2c1bc872511721ce4375825f202e1a9ca138a8f15c21c2c6b992410d161bcc329848104ea01d225fc6cb0e521aac1bc8725070a0e0c1c0871d0db61ce43b188e5101e20343638633007e06a446586eb001e097c14d87170e2a10148be8481091a10f4255c6b92b62136c99180fa880b22e45708adf14aa3a9c6cb86530ca236fc47684dd0b150a6e4068fb31d6a2b941ec8a7d178d06a61bc87630e5a00c43178b0e816722e445b86ab0db61ce43ff81a90e621c9c14d83eb01661b2c20286c70e5218cc466803f0dd6185c4678adf00623eca202c3eb208a051c467872d01b339c437586ed1192437c01f8e170e5d02ce39887ff0fae0fac45b8763119a1bac01d876900a214d43948087119e02cc0a3942d03264b7c96e95a1006a2cbc72b8a51070e136c25540b38e521c743b1872d00621a7c059872f0f6e18ac25f40b3917222dc7a784350a7a096406c80b3080a244229ac3eb0a691f5e1f586df0e5214d682281470a4a198c86f882e853706a43988727116e1aac36d87390e4a0dec59788c9092a00fc14d85350da21b7c394883724ae0aa422186c31ce2165c16387050dd6003c7698fb28a6b0a6c0d4872506f62cbc464803f092a1cc439383b50e3a22e435586db0e7214d43eb8d7d0e5220dca2792570d8611147388705001e3ad241bd2050cd21994291882f919e1a823ebc37b165e22dc3b18a511ae629546b68a9914ee2b4c4c288ed0132111447e843b0e0a0b1c3f586f98b2e1b0214dc1a90e4a0dec59788c9007e125439887270e3a22e435586db0e721d8c36586f90e5232f45288a571ae629546b6894f14ee2b4c88e898511da4cbc04c8445071a0e3c01a88ff289e07647b0833506561fa414d87688df31b2c392837b165e0ed438e87ff0a6a154624a86ed0de2) (ReplayFast.packedGroup 6 0x1a2c03a8243131e0c3440082c705be0594240843722fa1b2456f859702d1059696187730ef2062407d86bd0f7e13c4abc8878806b1aac36d80b3000e008416787390e521bac262810f1f3e1c940078731070a1d343b1816515be45f49be8fe3091a06fc0ec81e5147e00d4997845301ba2b4c56a89df221a284c54f83a1063a081471e4165901a203c3b18d971b024cbc01a80f9062a05948be937d1fc612340f2416595c23a9c505410f8d561b6c059800700420b3c00786eb0e521ce459784a70b6a19746768adf1b2e043c39887270dbe00ec3bf410f8e9a33b456f8b1f13f62b84509910d1d56121c3b1892b0e6e201c40284db1f0a109c16882d3062a07fc08781650dc2065425544db890e1ffc22288f70de61a2c03a8243061a0b1c2178199021e264418a837704ca4ea2255c7150c3637221eac489037e1ae451f83d4859f1ce437582cf0e51008632e87390dd6001c39480b3004212aa264c92b0e6113163968031203512ae2558b2f0ed21ce4375874d001e001c39480b30b6a097c2598481091e12346c794271cbe18dc31d86390c6a1c545478a9703ca077c35c89dd12d627c451b89831c7a0b1c10292530e4a00b49b58b8d022112ce3b486eb0b6a54d439c44ab8ed21ce4375800f0956129e39c80b3000e1ca437580218e9a00845708fb3119e00c2010c8cf0f05001e05986ab0db61ce43ff865d00421cc4393880f101a001c597832b0dd6003c86f84a70e5e1ee423a87690e5a578c1c244ababc616d2253c8f90dd61cc43b88525094e1da41198795208a0f7425583eb0b6912ae2438d2e894f1bac3b1803b068a1c940c9800301f22b7c8be937d05fd11d61e786ea86572cbc3988e7106560244392800315be232c3968d71089323342da432ba1e62cbc47c832b047e08ca195c7a1085a39c459788f911961cb411987951abe0234a169045115a4b741ee871d187a16d2003c0210e621c9c32e86ab0db602cc3ff800711960a063d0842d1ce2503c03687390ec61cb446685b501863e7c1b783451ee21c942ac817f1aa2086421e80c91d56120424c80fd09d22e42061c06d1ce21e8421688cd281e43cc0618499092e0a045c884c90ab1030e3d090f31fb210b459c843d02fe1e52003c0210e621c9c32e86ab0db602cc39c86eb001e030c003832b0e590abe12f82ae86571b6c3ff84e115c23a9c3a68df90403437c39740078dd61cc4406880f0ffe19b400382010ed1001e375874d083a19243b187ff00761ee4392842d000e3dc405680fb07022b8456f832b14250e0647e917d0e0a1204361843d0dda503a195c74d101a203c6cb896b1fd600d409389c50c8e13ac2738cd8800f1c94406880f0c921d8c3ff8a8f1b2e36047f5832b006a001c00589a8840319b43a68731040234b41c089ce880b0b1c92943818c921d8c195800700160e02195cd2d15c623f438b937d22fa2a3c4b5874d083a0cac1fb84eb0fd508063a6820086571d3420e8763151e34b46cb896b15c623f48be937d0e0a1c5c1fb87eb1c7a165c51f86c100ca0cac7f5872487ef0cc41fb43818e9a191c26289ab147609647d19427151e1c5c38a896b17b20792061c6eb0e9a1cc47da8ae115be3a9c6c0887d0c7a191439680c30ed20806759838481871b443758fb515be365c47684450db61d8c3ff803b0f721c947f5803503fa08041c0842d01861124202871d0ee21a3407385250cca36cc06444498db61cbc091c68900f1030e368870b0dd61d8c09180c3112216d42aa871d00461cba216c51d0ee110165728a7d0da21c2c375876300461cf42da81eb092a1fa21c0c07300de0d12010c65d0d561b6c39c80b30ffe008422f88f712561b2c377873700fe1c2c1c086eb1d1e2b845728ea714fa426431e872d07de00e41faceb10e5d0fbe37587370e721da480b8385919e16d21c0c70b00da42bc39740218cba1ce435586db0ffe0e041c286eb12561cdc59788f7088a11bc6c187250a4a19a43b8877901961e9c10f88cd0b6a00b401090ea870b0e04597865d0d561b6c47c87390ffe0fbc49588f70e6e11bc6c182330a4a19a433183850e3a1f74861872f298e1cb21c2c12d240a0e1436143ef8e161ce442d874d0efa0e04597865d01661d8c3ff892b11ee1cdc7478445100e201484c842d15bd0e16471867f0d410e06597865d0d561b6c39c80b31ef611d439287ff07021bac00283838f4e2a6a1c0c6ef0e163dec17b84750e4a1b2c3b1874d10b624ac39b88051d1a2b7c4fd8a4712d61f1c52487df0b3a10b43e4844905710d4e39782f380da1baa172c8cb00610a6e379882084f756c40d940b3816619720d4c37902db23242da414d8b9617442e784b324fd043e403880501ed0366447838b00621cb401f87751d1a1b2c0d440b3917222dc35586db0e721d8c059812d01b21ca40b68b2f0ace0e241c0810f0e62203c40686df04f6233c39680310f86297c53b8adf1eba23240a6803e84f71cc43948633007e1b7c1bd872507ea0e041c4812d117222dc30b829b14be29dc7f0911d119e09d645c872d00621b5c33b410f8ace2cbc1bd872507ea0e1c1c083890e5204b43b1846f257e01641f780cb047e129c26d821d119e26043968031021e16b434587f2821f22e43668e8114a237ac50891090d620724087416d81661aac36d87ff02da16d41bc8725238e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cbc5668705006224c46b681ad058e23fc43c9249001d06ae190873510520c8422184e9090200fc32e85b50e4a0f8438e8d9f03f201fc23987370ffe564c47f8ae31e2606ac28dce650e5d06ae24085b50e4a0f8438e8379005a19741ee804f0f7e00e4340872910f2139c39680310c6a1bf40d5811c89d30c8401f88290e7219742da872507c21c746cf81f900fe11cc39b87ff07ba136447983511f8a1212273c11b0955121687588fd090a2cba255c69107490c8632e891f0cba24943ff8737118e12aa0d6c1f71e52046c19081ad03d112ae39886331f822b5c53e8ad31c1a295436885b50e4a0f8438e83790eae00b439692470c7a1cbc974834d0a5a1ca2221c7ff0cba110c255891f0e621cdc3198fc115ae29f427386d10e5e491c7b244e78b6a1c941f0871d06f219743198757005a1efc3308729118a1b3431b804f1f822b5c53e8ad51e262b4c7068a55012e0d2497483510a5a226c39686150a9e1a442c944ab88861d5c3ff85b5005a19741ee803f0e6e1c941bc83e10e3a12ac39787bf0cc21ca439a88291b3e1ce403f81f911e6136c39680311cde18d42c482cb15c22b7c16e80fd02161b7452a910d1c4a13048b044db809e025c465854f0d221bac1a48fff0b26413c1a88ea50c2a17fc44b86c50b0e2aba255c443095620a439a44ad850e1cfa255c4430b6a1c941f0803f0cba0f7439c807f0e6a1cdc311871d0ffe367c0fc84ab0b4a23fa23dc72d063611ea255c83d0ffe121c2328b2f06a223cc44b84851c75129e2db86c088871ffc32e8833108620d44118925007e1ce4016865d06de16d41ee87250e620de41f0871d03f2110c23280eb0c3a232c375800f22fa1d347c58adf1bde1b2c00185970d8a060c59744658902121c26c940f165d03ae018872d1202351c56f8445072e112c6cb8a03165e23a439481830d9603aa221c70b023e003c5e58284886f1c5c38a88fb11320c148a3858503e90fd62d886c086d711cc159415d823607dca34815d0c9a07a200ed37100390d9634b8b3686971a440af8ea5055235548e1858c865b16dc3fa42e180f61f141b7834b069221cc03442938f8a0dbc04b862917c20d2212ec6530cb218dc27c86330b1a35ec01f425983060aa2127c7bf0ee105568398e8c827f013c28b8155049d041603680390ec61ce400286eb0e6e1c743968769007e213401880af09c2509cb0d8ae104b20974149898b1d4e2d6c080813e81171cdc426803f0e5a1c7401880af09c2509cb0d8ae104b20974149898b1d4e04f45ad8100807301b429184ad0f7e048c17080390116032c4718cd30eee1ffc6cf821f1aa2041439c86eb0e6e1c9439680310e9a213432e891f007e3a3c5708adf13be38344b587e50b2e42441cf8531117219d2082c06d02460d34170803901161efc2918cd3240a238c3ff87390dd61cdc392871d0e5a1d3442683e10cba16d448f8ac9007e2cbc2708adf12d61f942cb810505510b8619682e10e690cb63df852319a50b8603681230e4a0d3439886330e721bac39b871d0e5a1d3431e88c90b6a0de40838d811426297c1709058820b0dec37587630e72001439b871d0e5a00c4426863d065a1d34082434d8f7e198219fc10908790c8e6fc872e85ab03ec36142cf8c6e1d8c52387c323522cbc150c161088109de02383e30541053619282d4821f12340ec400787c21c72002c005000d02ce823803e800b19740028925007d008635791530e79001e002803f0e4e411c39840058d5602cc39c80070e5200840028725029a1b6c167873705ca232c3ff872d04ee18d408784f914ea2cec1fa42cf8d5602cc39c80070e52008400287250db61ffc3d0877109f2053417288cb04ef1cb431a8e93021e29420a6c7ff0d961b7c39888f708de1972002c021000e1ca439c88f90d561ffc0028b2f029a1c9c39b8731119603620a6c0210d561ce405980071196223c39487630e5a00c431a814d021e294453a82771d2601ac055873b22c623f419c84b10aca1f547af42778dbe05a60c58730821f35b44e887d511f9001600286ab0db600843d387ff021e1c9c3b884f907061cc447c8737000e1ca439c81690c962b8452a8277165e1dd436585e100ea359437942778e72043c39b87ff0d56001c01087270e6205a436d87a70ee620143e58725016609da142c8cb0e5909de39c87370c962b844ef821f0e522e2c56f89fb221a1d8c46685b511961cb403586350b12043408586cd05ba111a102c517056605560fc815482d305a43944195890e2cba0b4c8f90e6e1b6c3e587250e7223342da88cb090e0364597410f8d56008432e80070e5202cc39c88cb0e5a00c431a86db0ffe1f2c39287a70ec61dc427c892b0e621b7c05594b90faa39a2035c7630e5a00c403540358f4e21d413b83650f3e22cc2b987708043001c39488f901661aac36d87390ffe1bac0078021059e043c01a84c50e661d3447c875b0f723dc40b4870510023ecc1b28adf12d6065410286f30d1623d403a824305b60c8a102c8f70552502c2cb85d30fd622cc163834d0885065635d80fb11ee0cfca0541698f723dc40b4818301f611943b883450bc21b020b4c7b90d861b24379868b08ca16f4aca80750bfe0dac14240358ffe1aac36d80b3000e0084167810f0e721bac3a6800f11f21ca4262803508be24ac47b86ff0de6) (ReplayFast.packedGroup 6 0x13e449587310ec61ffc53b8a751b2e25ac6b68f3f11d23fac7e08fe300ca1b2c51f866b01e23fd439c879b013223f496987e4842700fc1ee865d005a001c05f80490b6a1c941b783210e5e1b6c283892b0e621d8c3968031042629e453b8a751c1a365c6b685fd1e7e3fac6e5833901f20eec0f285390cf5084e018872d007e0f7432e802d000e02fc02485b50e4a0de41b783210e5e1b6c27e850712561cc43b187ff04c207ac0fc82131fea1ce43cd821912ee284c7a181150c8210643b042618cba001c05f86db009200b4495872507ba0dbc190872f0e6216d41bc803f00620f8420a872d09fa141c3b187ff025a15842408d471b960f449c2845108a62b84075810d0216045407b8ff50d1e07fc39c919504c2076220ac72d0ffe0f742b28bc10e8207ac2b084811b9603ac56f8ff50f36057a1f0c0310e5a00fc1ee865d005a001c05f80490b6a1c941b783210e5e1b6c283892b0e621d8c3ff812d088a134c4758d4708ca2b4c5668ad70776123424788251e8638346b68a7d0cf61ce486588870dca0a92190c04f0f8a293418f82c480cf001c02480670e6202fc3cd87390e4a1b6c3ff803f02be2a3c5de819f91961baa033c4152185001e2da80070e4901260cf866d064200fc05f80670e5e1cdc09686db0ffe00b4145865d07c222d428e86230a5a04ec39483ed0c724bfc3af885110ae2a245198f0d0ae2151c0248a2312ad14b6033872f0e6e02fc31185b50db60c8401f834b07c222d439287ff0e7201fc7848e650c0a2ac45578aad044a08b47a1896b1ada1d7c3f3885f0bea3a3228ec3210e690f86190873500ce1cbc39b865d005a16d405f8321007e067c311812d0ffe0a2c1a583e1145a2abc56f8e651fc6215c03f81d90276255c1f693b087c319740cf80bf00ce1cbc2da872506f21b6c3ff8a490f3604ec39483ed07c113a643c94171e450f865418d731e2244620fac10d02161ae20cfc321007e00b414585b5017e1b6c39280670e5a1cbc1bc87370ec61ffc1a584b903ea123c3908f81021a2b845718f4313be3aac7068f1307964d7c274885104d626d44d983e113a6226c1ac819f06061d841d0919d062513a639b87ff07c2224a25cc61910ae3b7c38f434b8ffe21642d2932683eb0c8401f802d051616d405f86db0e4a019c396834b06f21cdc3b1812d0ffe07640f2897913a60f8423e84b90c6a18fc320821d044a1d845408a8b150635b44f28aaf113607d4181805f1dfa0e8225cc9cf142634847898ae10ec2226c11681f488fb04b40f2872d0ec622d43cd831319ea042c0c9828708871cb40188aa70e810f86033872f0c461cda1a5c72f06f21cdc3b187ff0e620efc1a58d6d19f237ac7c0871f264e07640ef81e513a626dc1f08395044a08b4475826b03ea2b4c7c78443142618fc32086b8888722d4189810b079623ec33b43e18e6e1c7c0ec89d303ca1cc439787630ffe0f84796876708a2114c54181f501f22abc30f889a87c31cc43978737025a1ffc28384fd07c2017c79f828715ae188c388945087c307643b180f708a623ac5698f4313be1d841d0874b0ec6076435c80d101ed0d2e5408acd155a3cfc475839508a61d9c28380f915b6398c4ea885906b10c8603387ff0c66231c82381ed8e621cbc39b803103d90b4631e86cd2212194c07e847c80cf1974033891f017e019c31980a38b6a1c941bc87370db61cc45378acd0c66231c396863d13a223143a286ea80cf00fc2b187370e4a1d8c05f86db0ffe16d4016865d07ba028c033873900fe12e43cd81cd050618dc31e870b0e5a459c746961b11962b8456f8ae30dd610cc7538a4712d63c4c12682f90c150a0e02787ff04621ca434b86ef0fba198c03a84f906d20c7c80982c505762a043d982531aa6373c37542318ac61d8c31a863b0c721cb446586eb015e0a0c541896b248a1d8442f82250a9649920e6c379149227444e791cd155e2b7c5408a9f112a3a346768761110e1f9c42f9147035708942fa40678cba00b42da80bf0db600fc05187370e4a1ffc1ee8cf500ce20c4241872903561bcc0e641ab8ac60de43b187ff0c6e1c2c36681e70dd6232c39681ab051e3f4c21c8a470a8a29220f3c74510a2425a0e6c48303f2013c39b80e3039a1a44255834b28de1a0c36141cd965e1d8c39680310c6a35c42ae80cf15c22b8c3d98e0d1e26293489d831b06a2042c44d88950626186c42c81e4835b07e437980e28357297c56f8e8d1b961ce41dd8cf52276120c39440a38f021ecc465872d00621cdc39883bf0ac61c943b187ff014606ac5418d971e7e23ac72a930f1fd601941ca8a211f0d06ae45a8a5f15be1c7c7f18dcb25e2077c1dd8a2722b219f2051c8410e62013c39283790e6e1ffc1ee91250e521a5c0af8aaf15be23f46b88dcb10962cbc240904d01460b141a883691136212430a85e30b29057e5418d9703cd038e0c18bb9037a038c2dc82a881c3210c0fc845d0ac10076348804f0956139c0af8879003a06dc34040bf88861d5c2da802d0cba0f74392837907c21c74190803f03560dbc4198843106a208c39881f908ca1ce40c9871d0ec61ffc14581ad02122cbc001844b24c656044988adf1a8e2b4c0e682cd05a60b4447f8dbb13be07640f287e312f226b45098231063a02fc07041ad83f20dbc3ff84d9088a117444f88eb1a8e)) (q (ReplayFast.packedGroup 6 0x232c07e872d08723d72127c65d03c2360c0168007009206642b187370e4a04b42da83dd0eae1eec3df8661123e01d4394803f032607e447b86cb0de606e43858fff1c4a1a4407e872d1eba0b2c70682d52c1107860398071033200b40f087b3049d05562da872506f21ce43cd815483c3078432e8071005a001c024819907ba0f8421b803087c3078432e8007005a066402483dd07c21efc48f84ab0e5a12ec3ba855c897718d43ee8728895701c421bc7130832134c47b442795f640fa20cc691009e48dc25543e180e601c40cc824f856619740f08073005a001c0248199009e0f7452684d111ed078632e891f007e00b402481990e6e16d439283790d961bdc34585dd0bc21ca431b870b03c21bac0f3824f0db507863858729000e00b402780490f66232c59d858f0e5a1b6c298843921f5069e10985b127aa0aa436081e109d1066626b803f07c21cbc39b8049000e16d432e8623034e1ca40cc8775084e23dc6c184190e7204ec2d887f5055215ac3604419965e1f4c20c442789ae00fc1f08049034e1ca40cc8775165e1cdc39786230b6a001c32e82d70e7210660028f0885af1cdc385900315ca29f456f89fb15c23834243872f0c461c941bc8763025a04ec47b872d088a483431e831b11be1d04860842708f60b24347419987c2069c39487370e5e188c26b803f0332012400385b5005a19743658f7b0dde0e0c38586db1e2a1ce409d872d24fe29e453a8e0d1ada0d0a0d3c4d7007e1cdc0cc83e10e5e01242da802d04da069c379868b00ea0b5c39c807f1dc20e0c36d42d78cba00b42da872f0e4a09b4379868b00ea1b2c32483790092084c1728b2f090e106416382d707060fb421b42d78cba01242da872f04da1a2c379807504260b9459782d719d910de5708adf14aa27ec32c8397084d106639786490c4616d43928379009200b432e830d27be087c121884b0db60fb46768f7f15c22b7c7a18a550eb2193c32c42e585c6530408486bd0f5d0b5e2da872f04da1a2c3798075109622c459782e5200509b638586370d9a3ac453c8a7714ea29545238d6d0ca21abc74688fd065a141427d85f720b5069e0cc84d707c20124016865d034e0f8432484d7007e1cdc0cc872f009216d4016873900fe3b8436d8f01090a1dd447b957715be2cbc22294030551069e3248775042618c447b8d8308e216c42f393d50f7a5164295419989ae00fc1f0872f0e6e012432e86eb03322cbc22f84bb0e52069c3ba41f38b6e04220d3c62310a223943928763000e04b42da802d05161b2c20a81f3030e29e45708eb1086e23fa0c3c8510c4607cc1829145034e295479c8ea705ae454450580dd030e363427f826d0ae107ce311885115622adc52a8ea705ae29f48a880dd1d621d0c38b81f2834f188c4288e65034e2ac455b871714aa3a9c16b8a7d22a203743a181f38832267c0f9441590a21d8c3e9874d000a42c4732871715622abc7538b1f082912ee39786eb0092197404d88f70e7200140ed86ee864f1b8436e8457024e281a16bcea714aa21448a88653116a42c438b841483331cbc31186eb10a223942da872506f21d8c016828b0cba121c8718f7f15c22b7c571800514aa3a9c4fd8f130fa6026c5059145060a0b5c394842f084e06641cb81870dba363432c41878976061c10442d79efe22641828005064e0d643e98cff05ad135e82383e18e6a0f8437586330e621cbc39b86d11e163d92218c6d11e15106650584150e9e07fa20aca0b0f0e1e1413384d6881f0f248c781fe87c3231439a4399a4ee4dcc3fa85b70b7216c40848879281e06121cac859081d0cb69938fe3081e23f216ad3271fc623f442b8286842721ec196409584261fd2034c069012a0a4a162d29d077223fa152c7f51d36084e2d8807481d710b47b882d481c7062455d869a817f1a2c3ba406791fa3a5439d4049800e01240a880670cba001c024892b0e6202fc39286db0ffe038c109872881c719740168007009224ac01f80eb0e621c941ee80bf06de0c843ff85b5054a20947fa81f901e211941628d47120211142258adf165e4bd437880e2858b1c1438586f10d823de433542a58cba001c024892b007e019c39880bf0e4a1d8c36d87ff025a16d439c901315022a246908f431ada29f456a865b1e7e4c3c7f588ff04c3123424782a4808b1cbc1bc876307ba1cb401882f104321eb402240eb80ce19740168007009224ac39883dd017e0dbc190872f0b6a1c941bc87630db61ffc49288a7007e084c394868d0e5a00c407587390f360864022ca131e863ce431f86410eca087c1ca8225058a351c10e8045091a123c2b481e481d71cb43ff83dd104a3fd40fc846501d64bdc6e542138dbe39545698f4314aa194432c88b507321d92033c007009219744928066828b1b4c396406787ba19740168007017e01242da872506de0c841f6872f0db6141c27c892b0e621d8c3ff812d007e084c3468261028a0f847fa87390f3625dc0af806715be15948658fe30e821b9434743e180e207e407884650cd6240497b86f0828b02fc1ee802d000e012432e836f06420fb410988a71152227c01f84f90e0a1c2c46581450a622e8c0338ff50de21b020a2c68d0d0e2da421893f300ea05146594261817e0f740168007009219741b7832107da084c346803f0b6a1c9439786db0a0e) (ReplayFast.packedGroup 6 0x1e42da872f008a212c075886b01d21baa075c04510960074018805f0c6600fc016865d00f20dbc39280070b6a001407586eb19f623f456f8d9712561cc40aa88eb165e11140a640eb80be18cc01f804510961cbc09c801d00621cb407485b4808b1cbc09c801d0062017c319803f0e5a01e40248007025a16d4016865d02261ce402286eb001e03a629e8ebf1c1a3a9c075867a808b0014396836f0e4a0de43d6892b11661cc430a91250e52011436d82810655011639683790ec60864509864100621cbc7068be31e86011428381990cf614e43b0815f044a2b7c0ff8fe301d106661dd810d1b96351c572845108a629f4177411380f20124016865d04ce017c319865d00f224ac398872f02720074018803f0e5a1c943b18049000e04b42da802d0a7a06643dc86db03d2044c53c8ad315c23cdc79f82611b95044e7068ea7022619ea09cc01d0062017c319803f00f216d439283790092001c016865d027222d403482e100f61bac57d90990fee1ce209cc079005a0a4c14e87b902710a7602f86330cba1cbc45a801d006200fc39680790e4a1d8c2da884b11fa2b8456f8e0d1b2e38cc33b8be30dd6042c435873909921d543c785531fd61afa09cc0790cba0124016892b0e620dbc459862d052604e439788b5003a00c402f8633007e1cb439287630b6a1fd439c87550ea60864706867711be07d436082a9064a180c391429380f20124016865d0db61e6c3a2876b04cf1bac12eca8d0fe904e636588b500be18cc01f801d0e5a00b432e80790092001c09685b50ee21dcc20184f9048601d449586f10e621ca408dc0431d2d03ae1de878c80bf197403c84c9003a197403c888f0b6a1c94003812d124a00fc07586d10e5a1c6431e876300be383418d834315be2b946cb8a470b224bd453e8feb0ada103440d911081d7197400385b50e4a0de403c801d124a00fc396863d025a284c02fcae10e5a1c643688fe30271007632e8079124a0f7432e802d000e012403c801d01d6232c375892b0e621f4c01f872f06de1c943b185b5023606643dc86db0e8a189c0f4801300be034412e8fe303ca03e479f881d045a39b212ec04902d2197403c892b0e620074392800715c22b7c52a8003165e4dcc44880fb0192032c073872907da36720b4c5b90fe90346246886704ce102202fcfeb159a35b41538feb159a35b47f183790e8a2b4c50989df1e861b9422981930c4e19b40f2812900be45241d08d4f01a2191a02fc9c70fa646841528b2f090e2472009c7450c4e1cc41bc87630da21c2c7c4816900be114c62d879915a62b344338a131ada19143218fe30d720794009822512de271c16c41698e161d140f4862702d22b4c570856d1fc60ce421041698e8a07a47a18169103a093e116876082d30de43a28a131f12045c08a8169139a0f2443382d9044a09944b841e9a61e337c95741e384ca25d20b4c70b023e23f40b48ae083330dbc15a41699d4e1d1440d8a1314161f3a0a6c4991e51046e495873110962aec437815503ee046c597810909b211140a681e903121b443858798829b1cc4382864d0da21e62075c8cb007e16d4392800f01d62cbc0aa816900f103ae03c865d099200fc00786eb00f2001439c8725009216d401681990db61ee40cc86db083a1d3433683790ec6047c0f18ae115be284c6cb896b0f1e3fac2a988e91caa1f9c093811701d645a44e6814d1001078e08f88ff1f660ee438280eb083623a2075c6cb0dbe03ac39441998e9a057c5478adf05890076016865d00f20dbc3928049000e16d41ee80690f8a0b8403d819906923e0c4598afb04de5064492892b052618ac01f8731003a4fac3fb800f02aa078621d8b2e82ab000c9d5401d8f8a1eec3d1807503f2007203cc155007e231c03c419983ee139a03cc09707ba00b4003819902aa00fc03c86330e621ca436a87370e4a1d8c096872d0062028c581839711da3b3c6cb81eb14be0b42051ca511ae629546f58a77053901e60cc8007005a1a5c03c8155007e18cc04b80a2836b136c00e4155812e23e439a411d8c6e079a04bc65d009207846c188f7049e001c0168199009e19741ee80971ef60da408e8311084e1ecc7c1411d8cba00b400380490332025c48f803f1ef6120c12786db03c216d41ee830d043e04740fb81550e8a1e6c9ef81b50dd5055632e8007012e247c01f86ef0e161b2c12786db0e6e16d4392837903c61cb431e92f314260554067848114da2cbc76485e483c71cdc465813b000a39ec8b8411d8dde1c2c7bd83690d2e360c02793c308ca0e940f1890125da2b8409d8f43000a1e6c3b040978cba247c01f8729049e1b6c32e81e1005a001c0cc804f0e6e16d439283790ec60f7416a86f300ea0da408e88cb08321bac21381eb10a21d1404b87170e2a132c92a8b2f19da2b847538a1307ae373a04bc02d03c21bcc03a80490cba0f740038199009e0da4127811d1196109c186821f0db61bac39b88510d220574365809711fa372457086151e862954753864f04b9025e024865d11f205542ae80970a7621e208ec65d005a0784379807506d223e41278d83000e01240cc804f0e6e0f7439680310c6a0554a00811d0aba109c1f0c53b05c9025e3798075012e0b9208ec04f0f6632a41098f2110f2047479442d58d961c2c31b86f503ce07e40dc86eb1c4a))) (q (q (ReplayFast.packedGroup 6 0x4f541e985d70de90b6e32e8ac90a8e060c0c48d9f0eea0a6c35e82db05be21e407d85491ff501e603b865d07e6233403c87bf1886090c14d836a80f320a4029807923e60aee14d86f30d16528cabb85270fea57fc9dd86111cce1b2203cc65d1b0611c426880790b622eacae782ba8243036c0548b8d088a0482278c65d08de09ec263843d2b62060c7de8d9f05361dd21d2c29b048e09fa172c2e50b6e1bea090d1f3043e1b2c09091e886d70dac8f942899052197447182e1013504961d2812504860a6a092c65d024a1efc1d288f305361a2c7b88369131e0a240b284c70bd50e9632e845f0d860e9447b41258d461414479868b0ef2149cabb84f1024a1a1a298c53116c9092e7bd8e5881cb4de4072824b00e61fec37a85b88a97197423780f50dde39622a3c65d092a495218dc31b1b06396203bc65d092a2b246b7925505d201dc0c4818310f233d403a87f50c220fd228acac9240a1974564849508be3ebc6b78f7b119a3964334809b0a2a05fa162c2c50cb9074632e809b03a20292109ccf50cba1dd4109868b05ca01d20d6c65d08be06b2283c8010a0d02c63668fe3065a264c05845458c6e1b3456245398c96213c24084051a7114ae32e845f1f5e14aa296c65d08be0964379868b00ea0b8c6b78441098e3942295c65d19de35bcad882988a3b1bbc12c451b845629c42e68f868a33232c04d4327864e177a283c4a70d86062443c427b8cba11bc6f8827b1c35049609286c88a0b1b043618ba32ab90f8612c865d0de61a2c67a807505c60f8212cc65d08be23dc72c82590b6e1fc4084925489ff197427d80a50e1d13ee32e8713012113a6320821c89cf197422f904d087e396492a843d00ee08dc0bf44e586261d7a26dc66309af19947bc87f28997197423790f682a7054c32e420f9eb2083c05344c98216417225dce8d0c961c1424086c1234e220a16bc70905ad12ae4d1876088cf57f42cc84c088cb165c9b4403584f200d45cf44378e0a0fd2108c6dd141d02c631b8d73016102e63b1872d0062131434e84e1229602e45708adf14aa38344b5906521f636dc3f2853f042212ba114c747101608a2058ca470ca602c48d4422984521d821fac68b07e90ade6d38b1484d71c6c2f986ae83a7074c15b420f841e09aa212c18300e9106e3e98cf51a2210f40b0817f28821ada0c0c1810d85025667a809485d70bac0c244178d0a21a2204c37d082d100e1bd83c902d627246158114877b204c72e43839202120424e42a18d963dec47a86b105c60a8210cc3830d861b043468218877716c407182a88773060c1b286690cc603c435041b7a40a11020bdc6630a3e05ec90281b6874b060c6cf43839f421b020dbd40b05a247c447b417ba40a0e0c0db8467270605ea1c1ce59177201bc0bd4219a40a086218dc6f706860c6c3324343868619921b2c2a921da1b0a195c32b0e750d0e3f987ef0cc50cae383870b192d0c6e2d887f2862316b4046405f876a001c237805f11ed0bbe0e9933085c33c041c185251ef6545a16bc70d03c90b4642282d085ab3a7c3b186db0e720014375884d01d90b4603a8f7b0cca06dc47b42cd9f461ae2153c8b9084a1ac2140c5b5165e159c9cb403380661c2c15340338dd61f4c2bf82810e5200143b188fd15be291c4b58db7058e0a9c31b86cd00661ac4597816108be1102153c7370dd61f4c0028633007e0a9c56f896b203e165c5708ea71e861a2c140874d0d821c14166872508de23dc41e86db248a1d846e7961b07da0a340208768859b1a2c39b86eb0fa60014319803f054e2b7c4b5901f0b2e0aa40b086c10e0a15fc6db8ae514fa2b8475389df1e860a04394874d0b820b345978775107a1b6c9228e150ec2373cb0d83ed0ed2087c1298351009e102c15d42cd93f61d8c16682d320f63d643e083150ffa3e12153c6330e6e00fc34586eb09c23a3439687050d8217643ba8b2f21d60e12140c7d3000a1bac37b892b0e6e21341538633050200fc5578aad12d635b480f8e8d0b2e055a153c6eb12561cdc37b87d3000a247c01f81db054d0a4e7da803e85031cdc3ee851a812f24ac162828112561cdc37b86db012e18cc01f87dd0e5e0a4c39c8f150062055c2ea90c2852701cc0388e5919ea117c0d34097858a24ac37b807105261ce472c8cf5123e04ec269845f007e1cb40c88b2f119a025c2da84a106ca0b5a162c46f26a50a4e37b8293054f1f74397429d8e6e00fc7378ae114260de4224429392561cdc37b82932186247c27c85d50a4a00fc0ab91670db50a4e49580310502099c36d42818dee247c41e85251e021dd40c842678e6e3c540ac42378a2a1fb210ccf790cd107ae36586ef0e1648920ccc45907620eb41ff9379088105360028739007e1bac0078fb30e9a4a745de8af70fca36dc38b832f09ca08da09ccb7d0db61ce4a7c8e5482270aec15e87c500a503aea10808c81d3573c3f983b280f316c43fd405f87ba023c907876907c61c72024c6d5174d011634d8cee805b14641b787ad1166232c31585dd0b010076425873700fe21441cc86ea800f0074018805f0c6600fc016865d00f20dbc3928049000e16d41ee8045009e01a43e282e100f60d24459826f12561854315873101d2077400740e991fa05545728b2f14fa503c3a081eb0d01011609c801d0062017c319803f0e5a) (ReplayFast.packedGroup 6 0x16d436d800d0e5a1d8c39b865d208e00fc031812d0066025c0e88d83000e02a4377851d11ee396459787ff069603c46b884a1097219a4570810d021613e47a184e503c902a6096803303a21c941bc87370e5e188c00680310e5a18f478180ff0152292452f8a77241a11ea054c737001a1cb43978623025a00cc0e8872506f203fc31e8f030db61d2c3a480a9165e07d45cd84430902071423e849c81ff123442c84a906524032054cd7109422b8457181f51d563c4c42c924e80671cdc3978623001a00c436d872d0ec60a2c39483ed006618d4136810b07c22cbc6b880cf15c2116c79c89572761018e823803f0e5e16d4006872d0e3a041c01980630e6e197405280b5032a07aa031c65d0b6a1cbc01f800d0e5a1c74083803300621b6c392800705be2d547ae8b9b165e297c240845f087e018a019c00d0e5a1cdc394826d22760f847068d85165d003632e892b0019009606d8379142a22ec2488951131a279436e86e10caa2e341168371004a03fc09e400d8066132c32e8033123e00fc05480050e7201fc00684fb02071b6c39b872f020639940ab8aaf0b2e04764b5885e82071b6c39b8f150e5d0036054879b0cba00cc48f803f00fe001436d83ff0e6e19b4145872925fe1cbc020827b11960032054c0330cba02a446584fb013502a636d865d006611bc48f803f07fe1cdc336828b0e52232c37580a90ac6040c1f0800d919e00fc59786db0dd61d1442887290ec616d42b38ced01a22b8456f8ae315ca3d0c7538a13163e3c4c53e8dd71b9e282c31c800d04aa17b2081c8510e1604743668bc511f902a636d86eb0e8a1cdc32e846f123e00fc42883ff0e5e1b9c97f87ff11ee02a4a918de30c6e0a6a054c65d08de23dc1ff85b504da0a6c1b4824102cd00ce32e891f119e040c01f812100fe1ce400287250e6e197400385b506f204ec39488cb0dd61bfc097872f0f7e02a420580330d221eec03a81f9082206e40da40a98dd61d3439485b506f21d5c145803f0e6e1d8c38e80a9165e121c875900d15c22b7c13289df142625ac18a8b8d1b6e26b48cc40a9807e1bac3a687290b6a0de438e8f670e6e1d8c472841d024a1c144008e8d064a2b8456f8ae513be25ac53e8b8d015236dc5e382fb064d04be03f8739000a1cdc20a86cb025e399209dc5b5020600fc090807f0e72001439b84730e5e232c37581db1cca1bbc097caad1ada1212081c8cf0e6e1b6c01f812100fe1ce408187291dc21cbc3cd80050e4a16d41bc88cb0dd6047411881cc8207233c32486db02421e6c01f873900fe001433687250e6e19742da88cb0dd6073409785630d121c4c6c1813b0dde0b4408188f700de102c141413b800a1ce437580af0ec60b5438586450c86150ca138a2504ca0872097c7370e5e076c37786db0e6e1cbc10c87051e290486467812f02421da4336803f0e4a1cdc3b180070b6a0de409d872903220b94385826d0c6e1b3439783d30dd6214412f88fd1b1e40345708adf0e9e123c7558ea7148e4dac3c591a90bf209ac05b8262827704840c8803f025e1344385865d027620a439b845f0eea0e0c3658f7b15ca0b8c53e81b71d621554397412f919e1c9409087690db608ac01f8737000e16d41bc812f0e52232c375825f0e8a33446e7412f8b6a1b6c3b487250e6e081434488cb0dd6214423f4121919e04bc394828b0fa600fc39287370cba001c2da88cb0dd621440bd87571052093c1728b2f21c62b845718a5513be3c4c8828121025a08240c3872e8413197420c87bb0535061e39b88510ec6239431181871cca0c1436e820882431ca4090871c849f1c2c13688fd0e5e2b843df8a550ee23dc49e585170e3a224409f417b8e6e00fc375885106f21d8c36d8745023a0f84597848721c640345708ae304ca3d0c4ef8a131e2653ac88283150b7d0476385811c825f1f4c01f87250e6e1d8c32e828902761b6c46780070b6a0de446586eb013621443a2868902061bbc4798f7b0e160bdc47e81e715c22b7c57186431d4e27ec7618f131416087c878830d08060b8c59741038cba1c4c6c186890db61cdc5ab866511ee13e40bd87ff248a2cbc5408d6d21c5018e52389dd150600fc38587370c460de43b18063116a191432183bd02062cbc8018b5515ca29f43a0873b025e1aa41ce839f24f60c1c156410386f200fc39b865d08be1dd472c87ff0326040c12785ee80c700fc38583790e6e1d8c4ee8a471492018c5978b55210a03fc22d83130aea040a031c379007e1cdc3b1865d11ca107422f87751cb21ffc0c98103140a0c4c25391b500c6115a081c32d15c22b8c7558f1302060e5473244a7862603e4066822d073d11ce1448038837b197422f8d9f11e607e40c181bc88e3145432e44198cba102c47b847309a6106216fc6ef07c2197404d84db0577232c35042058a32197205fc65d08022f5c41e80be812b081404a41658cba125456488cd0306151c37f8d9f0eea0a6c34586bb0486263c16f8164812b20a417288cd0576197441488cd23e6233c6c1847108e616c404a95ff2776390c2534527a23a1cec39e84b100c20a1a172c8290cba096414d868b05c91346377865d051247cc6c185250b6224621e9c8290f4a380c59d8c4310f6148428b8af30b761fea102c65d0f761efc0278f710ee2081428b93c086d71974237882923e6)) (q (ReplayFast.packedGroup 6 0x5c32e92bf01962a8c02fc72d0c7a4294394405980b61ce40028037208e00fc00b865d00b2091c95f80cb07d611bc00687690e6e0a6c46688cf11ee1bac018883d284e12f4b0d82910115016e01b9047007e005c32e8059048e08fc95f80cb07d611bc8f98aa30d960a6c394836b0c6e151471040378cba247c019803f006e1ce4002807f002e003439b865d297639bc3978adf148e25ac0c88ac905b605842a38ded058e1b346db82f30e5100de3928017001a048400c8191007e00c4396801710521d5c3b1865d08be12545648d6f11ee1a6c0b086cb1ef6212c416872901564d1200cc00d05ca064200bc65d123e1b6c39b865d007e005c02c821f0032001439c879b1cf639bc0194019807e005c32e8059043e4afc36d8737119a1bac42880190067233c39640198e8a032c32e846f001a1da438888fd15c23d0c52a8e0d1d4e54247d18b5b2a3600649a9854b0e3a040482e40198e5235347298e80802f00fc36d800d0ed21cdc39281910a8e0b1c00b872d024201fc39c8f0713fa34e200bc725007e1b6c00687690e6e005ca428738802f19b436d8017119a017a00bc00d032200fc39b87d100ee18f432e845f092a3ebc6b787111592058442881e7041a20b439486cb056211c2006c65d125619740ac8033001a1cb400c87290c6a005c39c807f006e16d402d86eb02a61e9c392800700bb0de439687290c6a23e43ab87630e6e00c4737858915c22b7c6b680ab021a042c083910d13f60b7427786cd0dba1b8438e80cb088e2cbc0de80d880b7003432e874d0b6a00c414090991f3e0de439240378fa21974019805b0e4a005c03f8739000a00643948757001a1cb43a680370e321d3447c8737052633dc36682ca806f1974019805b0e4a005c03f800d0e5a0064394863511f200c40b29095165d005e00c872900661d5c006872d0e6e197447288290062005c37587a7119a3c047b885b500c644ec58780fd0e3a04fc397879304da0f8200bc0330cba0034018882900321ca439680170b6a018c89d8b0f2bfa03f438e872f0f7e3dc409f8770802f23e4019865d001a006401887290eae1cb439b805b0e4a00dc3668e11002e0b2a01bc829012a01e200cc033001a1cb41448473000a1ce403f872f006e1bac3e881530b6a1c94003837900ba1cb438c863d0e5e1cdc737862300323c0c5708ae315ca041c7558e0d1e2629f444b920d1f5611ea02ec033001a1cb4144873908e61cbc01b87d10dd6054c00385b50f4e01fc00287370cba1bbc17084851b3e188c5708ae307723aac7898b2f0686029c44b86a104a60d4420580f101a60af201bd4c70e6d00ce32e8159006e1ce400280970c921b6c01986eb001a1cb402e87190e72001439b86eb10a223e436d87450ec60a4ca549427086603b48b380af2c362b7c571820b065e0be429f8a4712d63c4c18b405d8c921cb439b8031295239bc8b380af15be2a5408e4037812e1cdc01986eb10a223e436d8763001a0a2c02f8031006e23f45708ae31e863a9c789934701361ffc67a824d03261d1402e81b10ebd026e377865d11ee360c2d883f50a3e179c30195fe806f003404b86db0066017c2b187370dd6214401b87450e5a18f470883190b862b8456f8ae304a6150429f8f43148e3c4c8788a49001a1cb431e865d00620fcc04d872508de548c822824a813719243b1865d06f611dc2048b2f043e28e422f8495206e0a8420d88f6812f1cdc01986eb10a21b6c3a2800d0e5a1ca431a8097000a026c39c4097801a1cb439486350e6e00cc37588510db61d143b1865d00be00c41068f1f07c214fc597909511fa079c3928ae115c62b941c4838700823d0c52a8ea71e2629f40ff871d20ca4d1c02e8bc7022900de059873700661bac04b8739109a00142da86db001a1cb43b1828b006239bca1380d12c3610cc570826505f23a9c1ac8b5b13a6275c29780372131026e10680b8812f19740ac800d0db600cc02f85b50dd61cb439b865d10a2025c018809b00821a5c241872506f20294377851d0635029631e81e68137003401888f90b6a1cb438e810700321bbc28e84ff165e2d54392409791f200cc37586db001a1cb439b87290c6a00c410683e10ab9017e375872d0e6e1974397809b0e5200c46ed4033919a19740ac86db006602c400287390f3603fc3d985630b6a003439687370cba01fc7378ae115be3d0c7558e0d12d6217c3f3805f0816013c04b869709063e5c03a84f906d23edc3b2405f801a00c43be872d0ec6197438e81071d32004482186410dde3914052805f04164dac39240ff8b6a0034396865d02b21ca431a873711f2162414e81070e4a010438e40b180661ecc2da865d208e00fc05880ff0816013c04b8697090633d403a8f2105821e742c940ff801a1cb432e871d020e03fc377851d00be128459740ff801a1cb400c8b9b1096120424384e7165d02c6823803f0066158c2da800d00621df436d872d0ec61974394863500c644ec587867502161c740208725000e0de405483e1165e35c424380cf15c22b7c3a5874906263aac4fd81ff136a029c4ca820f065e0dda054c7630e6e197436680a91426033c5368ae1165e117c93540a989da0c4c35792bd0659018e006872900621cb439b8a5f1c1a2b846b88b2f01620f82019c00d00621b6c32e872f0066099c39c40338e5e) (ReplayFast.packedGroup 6 0x1439c879b02720d54974863b06e1018e00687310dbe1b6c11588cd0b6a0de402c8a5d08a2232c0068379007e1cc436f876300621cb431a835d008648ec8328a7715be0984480406190d60e6202ec0db01ba207440d80f9043626044a0826513d24dac1e181cf022100f61b7840b064100761be88b900c24cbc37480dd003a00f202dc63b062a00ac07b8659150e539202cc4530dd2037436c401d88a61ba400e8652807b3764235401d94b629544f28ad307461d744774019801a1cb431a803f0dd61d1439887632296006452f8a8f15be1e5c9ac81d9003a1e0c4e88ad315023cfc99794e501ed007631a87450ec60de41be837f06661ae433c85c70a060aac1158f3d138100665418d731b2e25045248f3f265e0dfc01583930ca9005e0c18ff501c5003600c801d208e00f4551803f058a1c7400680310e1610dc0ab854b0dde551c2dc86ce801b006400e90470cba00f4495803f016a2cbc00b85b520062b847558aa3001a050c24387690ace0f8c68f8284807b006400e8aa300320074823865d08de005c02c818b0dde1cdc47b85b5000a1ce436d879b007e213c9a981030e3a00f439c800d0ed21bbc5978343066e1a24396403d909e00f425d821f15be37c44b584c7080a1f9a02cc7390f361b6c002800d0ed2005c2da801d0cba0064237803f0e16062c39b8e8d2c364d4c5708e7b0e3a3834753828d00220a140a4401d8cba0064237801d00b247cc1d2865d003211bc00e805923e61b2c823892b0e6e00fc394800d0ed2005c2da87630c6e1c2c136872f00b6159c11a8b2f0f4a121c06790030dd61d443a78ae115be2b94573825f10a23aac7068ea7148e29f41af93a90f16421435880b7039209ac35c8263057e0cec164817680b71ca400b85b500320074823803f0cba0164495873704da1cbc385863708de47cc3658829158a09fc5288a751376087c00687690cba1944329873d09f2032c59d8e1b0dd60f74200825f0e3a04dc14f405980320074823803f0e5200343b480170b6a1974002873900b22cbc0c5873721d62b845718ea71e26405c86886eb0e5e1e9441f82b3119601c43968031115a18d4782871c80b31ce400e87290032062c8238737007e01640b0805b017e13c202dc6cd0e1646a495e8e8c80b319742378dab0366292a00ec729001a1da400b85b50cba1b6c4958737123e00fc02c8567165e017402d86eb119600c400e405b90a2138a00ec01700321ca400e865d1256247c02c8b2f0ec616d400687690db61cdc01f805b00ba050c8018ae115ca29547068a7d00c604b421486cb0536194c39e82f7033605dc14240638ed216d438e88cb1e0a1cb202ec65d1256247c01f800d0e6e1da42da88b50c6a1cb446586eb10a23bac871405b8d9a18dc38580cf20062b7c5718a471e264214358817102de0c4c22d83950aea22541ab830e80b3007400c800d0cba016412c852d11e60a6c3798401238e08ec0728e1a80b3006432e801d08de247c01f87290d9a18dc2a28a511a56197448f803f0e161ca436681991c36058420091a90a56291c2408ec4803b411c3cd8739000a1b6c394800d0ed2005c2da8763003200fc0c5873700fe007402c8567165e121c78490eb1bf6186c3108ae115be39ec8868b1f044612ba02cc65d08de00f410f91c707560ec4ad89280807b39ec3b089fd0a7100760c587370e5200343b4865d003211bc366870b1d1a586c8b38adf06ae142c4b5939b059d006632e891f0032003432e803f003a00f4495882909a20484385872d0c7a01740c8403d803a00fc00c800d0ed2005c2da80050e72062c39b807f007a3a34242870b0ddd00f65708ae31d4e3c4c80b90d106a5007601f80190c921c9400b85b506f200343b480070cba1b6c00e892b0e6e04840c8872d0062147431e825b007a01743ff87490e9600c4396876300b2158c02d405d8a3a197422f88f707061b2c7bd8adf08ca530202dc7490e96016c1968a1b0626132452f8e0d150629e428d405b95c22b947a18e0d14fa13241fc851a80b31cb431e80310ec61cbc3118f0303ea41745cd84431c1a124c247828714f2483201ec65d08be0de473c8a130ffe2b841c1401d8e4a00343b486db045600fc00287390f36062c39b807f1e0e0f7c73d8a811cde354c54c872d1196053200cc65d123e00743ab87290e4a005c2da83790ec6003432e803f007a24ac09087370e5a00c400c86cd04da02ac3978e1107a61baa01ec739000a00fc00e87290e4a005c2da8379000e062c39b803d0e5a1314a5d86eb0e5e1e9402e403d802e16d4392801d007e1ce40c5873706f200343b4800711961bac92887290c7218ec2da8379001a1da439c818b0e6e096c00286eb07de12cc12f80af025e2a3c54b848f0d72077c4ee89530442256c5c69128803b197448f86db0e521c940068769002e16d43b1865d007e016449581210e6e1cb401881910c6a0d7438e805b035a33d4109801d0dd6097c9a78dcf007a12342478a8f0a82156c0f2405b8c6a0de4366826d08720a3c0548fd480b31ca439280170b6a0034003818b007e1ce43cd80050ed21b6c11583790ec61cdc03f825b22b63c1c73d889d1fc623f431d863915162abc38a86b913ca118493d80dd061d005e32e892b002d00de5cb8a6c802f233c01b9047007e016c39c873700b21c2c7468ae114aa)))) (q (q (q (ReplayFast.packedGroup 6 0x302017cf3f261e3fac07c4013804a004c3968031007e1c9436d80bf0ec60064017877d012a2cbc05a808b0e721e6c0278ad3159a3d0c6b69311067223f41128861119a16d41bc8f8113a2079431f84e8809f1b6c39280bf00321cb43be80b501161ce44bb879b0ec601f49878feb01ee02645708adf1e86013c9884099817e1b6c987872500321cb43be80b501161ce44bb87631fd603dc04c84488117223c3e980a5159a35b4480848101161b4431e80e2816b1df444786db017e1d8c3ff80051012016c43586d10c7a1fd42cb86af14da291c50b8e0d15be2b5c19c88fd1fd602a4552914d10d1025601f8725017e0004224402f8e4a02fc3b186490dd61d14017841d012a02bc39c800f09c22b7c6cb80b4815f10740528acd1ada2404240808b0da218f497483790a5102964748fc10d96026a04ac41d0e8a02fc3b18005014a2b346b689010902025404586e50c7a4a8429440a5817e206c40e8809000a10743a287631fd603dc4e280a50b6a0de406882d9015e2b8456f8a130a5e08940f140afa6fa3e040ec40a59fd602a440d881d083a223c3248495012a2b8470680970da2499c05788ec812b206c40e80f710121074447937d067207640e3808b14020252017c725017e2cbc052880910b600ba009c013004903b6203900103b102667f1809911fa23fc38a810e81cb02fc0008384810302040f785ab0e7d0256054870b0da2206c40e937d067216ac04a81e514ea39f2058ca7915c24df419c80b081c728440fd83cc8027006436d8013033d003600681ec81b300343524083801a020a03ec00d00f9034e0068798819f003417a40cd801a1e02060c00d0e6502fe00687308173003434a40b7801a1c0a009c00d007e1c9439887630efa1d1400980050e72003c4bb802f016a2b4c56a8acd1e863a9c54f8d6d1cee1d8469b8db726b206ac47e40b5823e25dc3a2930f07fa3fac365811701f2273405987050e2a1c5c36081e50b2e37bc69b833525322a72059cfb3284e2b7c8f395c6805f1d141bd8003089605547b18a8f15be266457b8e5f26b23f8411282688027003401f8745111e1c9439886490fa6029420e80630e1602cc97a8fc1023e29dc56f8ad310ca219c4808f43007a1d843af8225002600343988fc1159a28443b185c50a022d74017864503961ae2059c00d007e1c2c20e87d30e8a223c398881b01662b4c5668ad71d4e35b453e8af726b22404009c0b50c1e004c006873109622f0205acfe3070902563858d6d1202284440d881d0da201940548a3f03ca3f8c0e580950a5102ce006873110362074368841d0fa600fc44787631fd623b405480af00260e12057c127132e04543858745015e29dc5478adf15ee4d64058c9010b5610ac0f240af943a1d1454180af10fa29242868af1079102be52389dd15061ad41c8838f175e4b92031c08b002e042430e8062814b00343a287250e621d8c597837b0006112c5478adf15ee4d647f081df010a07944be89cd014a02bc475818d13322b4c56691a1142627e4a2381971df902be225837b103a02a47f586e5159a1b6452e89f9032e0e9a052c00d0e621c94597844b0ec6029405488eb031a266456980cd045a3d0c2f740a9903a085a052c44b06f61b9406b86d88137005c04581f30551025e03f801724ad013e112804e812b190c36885a30d65022e00b8d1900ff1bb441283ba80f31b4429440778e0a1b22034c017087a2cb4084880100c716dc364406190021b2202ec81d11d60c1c3b0405b8ffe01845be404f871e14bc524404d9bd635b431e8719253636c43cb8339082d012e0c28878805733b43f382fd08a9006600680190db600ac3c08737001a1cc439486330daa1bac3a288110e4a33844748ad31e8629546da80c1001a1cc43198b030e5100ae00e800d0e521b6c39880190e6e204436f88e915a62954392802b0c664f2c466800d0e6216d41bc805910221b7c4748ad714fa2b4c7068763007a232c01881770e5900ae006803f0db61cc400c873710221ca436f88e9159a35b456a8f1315a629547a187250ec600f446685b506f23f8c9938059005603e42f7863b009900f6228822d23a500ae0f283951b82462a012c00d0e69006632e8925004a1bac01f8019000e0ed439487250db600ac019c8cf000d00ae00687450e621b7c3b180310e5a18d41f8914b20f2240419c85af0c1d009600c801d919a001a00cc65d124a0034394801d0e5e1cc436f87250db61d8c01286eb25fa006433688cf0b6a0de4ac1863b0c7201740254025807e1ca400e83ed0e4a00942da88cb001a1cc436f872d00d218d408d4025801a00fc39787310e4a1d8c1da860d006500763948925001a00f437585630e621b7c39286db0ec6223c01f801d0ed21f141b7802b0b6a009438e804f00f6102c1a48f83084e09bca0c821f27d62ba40f040258db61d1406d80250097003439886df06f21b64228844b00b200fc36d87450ec6565c068807700b603dc3e9822524f609944e2821513c100ae392803d0db6233c00c401d8e8a1b7ca76822b2b2e007402c889d022a03e44de8a77151e2b7c4ad89d51486448488e82a302c607940f7804a803b22e41be837f003a00ac7a0403d924a1c940318769119a16d401e871d119601a600687310dbe00c490c872c807b233401e806880ef003439886df0db6) (ReplayFast.packedGroup 6 0x35cc15b8008806f00dc5ba40218f4602643dc836f10462dd42168773004214949e080e704860d145d882ed02f22aec101804e80a71f1408c404f90462aec459404b80062b7c53b90a3038e149a019c033000319744928000801335cc00440378a42145ca0792570052060cad380fa806b0de415740238e9a008c5478adf1e6a2af402740239b2e25ac47487e50d961be2010c7b91ee10006060800100461ca431b803f0e1602fc36887250042004c02580370e72001401a8e55023e4bd45ae837d06fe2b34430886315be167c35c8a111202072c8d4404b80461ca4000803f0e4a1d8c05f801300421e841b788cd0b6a0de401a882300cd00d631b870b017e1ce4002811f00921f845ae40238002004c01080c1007e1c2c05f86d10e4a008c11980370e72001408f92f510c2218c53b8adf1202232c3968bcb22c60de4307402380da1c2c39280bf06de23342da837911961cb40118739000a2f2c08f40018cba02fc00087290dbe00fc39280130042223c01a80371196001439680311caa18d478c8ad3159a2b5c52a8e0d1ada29f474b8e350f2e0ce48658526806b02fc39486df0e4a1d8c0098757006a001472a8ad315ae295453e88cd119616d4396837907f5000632e8013007e00840008233006e012c5974001802601b47388725017e0dbc1a288cd00461bc42da88cb006200041dc8b2e809701b446580c310861bc41dc403784f22bcc87e403590d6208c1cc803521f9008e3d0886b01c500860098023015608cc392803f0cba1ca405f86df0ed21bac0108739000a003c72a8f8b15a62b545668a551d4e2a7c6b691511b6e4df47d983310e2e183c16683792219008605f86df165e1d8c3ab802115c22b7c5728a551b2e2c1453e8e5511da111422880a480432cbc41180bf0dbe1bac3ab937d013616d41bc8fe300b20084029872d00d6012c73440218c6e1c2c47e833910961fd42cb80210d5e00dc1434053802e014c22e940f054a16c4438806080a7014c05a409ba6fa0ed404d86370e1614a4480833914ea266c307405380a60d9c40040ab804600fc32e8729017e1b7c3758725002602cc20e80ab0e720014007874d1caa3e2c08f8ad315aa2b3454f8d6d0fce1f949be8fb30662165c38287170c1e079436486c106f228dc0c180cf221a01d42e085a081570dbc05f86df0dd61d8c3dc8757104601dc2da837900ce02ec396803100d602ac47e804b8902212c0254067911e019c5708adf14aa00269e5800880cf1c2c36f88fd00ce212c2d38a768177208c05a8445281e29741dd821f0bc21dea05ac01700a62ee430e880103ba0424438834e80ef208c1b780bf0dbe1d8c3dc8757119e1cb4018863500ee2b8457280ab14aa383453e837d06fe3a5c108846680ef0ed420e807700ce01e453a40b3817e1b7c375872500261ee4597877f06f6112c0018ae915a62b5436c8adf043e2a7c06a8fe126fa37d439c800f0e9a3ed48be910d07a9029644787d30d26172c2e7873b0ca21c1431b80528137208c03bc4950096005c425925711fa16c403b404b802e55bc3fb87f5054a05a417485b708ba012a029c0170d9216dc19f40238182004c392805304662cbc375803f017e008c396803100c61ce4002800f09c21d3408f8ae1014a3a9c1914063904602cc86f8ae10e5e38347539267168e026c42586f10549008e59786eb0e4a1d8c05f80230e720014007874d00c62b8456f8ea71b2e25ac94e878f016a1f343f34063817e19b439287630c9203b41c240238ed2004c07f872f0e4a1d8c05f8757111e1f4c03188cf0e161b442da837901662b8456f8ae500463aac7538d97148e4bd453e8d1b1fd615b4206848f091a1a4c45a85cb157a12b2059c82311fa0404480405381821bac01f8763017e039420e80530e5a00c404a8739000a003c270874d15be365c3c780b5138a02ca04ac0950e1d014e072841d0dd61d8c05f86490cda048c46785b500a60de439c8005001e1d3408f80ed15c22b7c7558a131b2e25ac7f585530f1e02d43f387e500ca271427591e7134e02ec1e340ed823e1d341bc937d1fc645f4076848d025202d45698ad513be284c54f91690fce0fdc17d8451073502d67f58553016903961b787b90dd602fc597800315be039439684e11cd21ce442588231166238c31687f481cb2cbc05f800315be1bac0728739001e3ecc0aa876e81cb1ee44118b751ee210b429280e5068a1c1438586f10301029638787b70149040e37880748203104c240884b1d361a6c124903d08ba10f207fc7b7120503c641190df0569038e41182b48193060c3788364817b1bc4376807480a70dbc3dc882316ea3dc4216852503ba503c1a2817f0d3210f402984c7058502d63c780f6814b20ec23188430306495a04cc49507e61ee40708f71085a4f0407380c90ee205fc2928344812b1ee44118b751ee210b4292834502fe495a027d17d1f66074c72f403d9d3617ea014c4950875004e00c86db0e4a004c0278737005223143754029817e20443198a6f15a600f45668a1115aa2a7c7898f430ec619241268db5248a0894014873900ae16a2014c0bf0c6629bc5698f431b6a08947538ad51e2620443378e15248a09343a28acd14221b443b186490fa600a4463872d010618f46f68baf09be284c05e83f88053188c1de84fd0051013e0a880138026)) (q (ReplayFast.packedGroup 6 0x23c27a8b7d01220004315851f1166212c08f86ed00a501e600082730aad017e00080f3075e091c05e800100f20eb42368058806b0004411803508da4f3c1d6805f1cad02360009045285a545403a83ad26f20db418f823b03ae023429d85b301121b2c3f940998002024437680970d42135c2c0409780020244376836f0a3e19a404c83a9022609c404b808c8133000404886ed0a3e19a407580978b5a1fca017c02f00010256000805500321a34973908b27c6057436586ed1ef201d40448abb15fd020e00090450122004e7fa801280f70004346809125ce17848454079800219a4332876d1a9101de00087a115d501be0008e71285a1e84030807501ea1bc41d6866508020aea035d3530001018e00080630fee05a49bc94a701ea031c0464067800221ac047825c80cb4f8c000406380e61bb40d340619abe0002027c00101e61a5c4c4401d803a013a02fc0010b7203a202cc00110861e52029c5e7062219a201ac001006a051a027c00107d6411442181470a4a1bb486f85808097000411f9323096a56c4361401fa426012c00f86a3016e1412025c0012426012c2908f450069012e0008075016e1ec488186c30aee160caae403580e6484c2d893d4805f00bc019c06f1159007e00080730b620d1c9ea8801003e3d1471186c0805f0004a168e38800f000c003402786c6000200ec00100320fac8228843028e1bb429a4019800210043468d868027000437685b10fe6573c1d7400b80062c1c0d08b028013000407994650de21bb426740078da212fa001c38b0003000405c800b000e2334005800711921bac0008737017e00fc0668851077e000c394802f0e5a00c40258e688007000439b803f10a2002c0038725017e00bc3968031143e39a43978adf0a46000c597849500121b4408f863d0ffe13347934009817e1c9401f872d1cd22b7c0018b2f1b2e002c0038001002600240828769003a20ac47140138a46002c003804f00a5002e00c88c500261d5c37580190c66000439b87250ec602fc36880350e5200cc20e802f0e5a00c4785800b14a2028c508921900c237b42da84451b99002e018872d0e5218dc05f86d10ec63a5c02f953322a2002c97a8ad914be29dc2e2853309be44941be84c08017205c40c80651442143c00585990682009a019c0190c6600d43948637017e1b4400086eb0e6e1c943b18b2f0efe0dec001844b15d200cc83c8ad3159a016455780d50e9e1d343a889f9081e08744e480630ed2089c2bd8913028205bc33940638ec61bac3a8874f047a26c410e80bf0e4a000c55780010e6e0a2c4648309013a16d418082fb11364e3430d8468806b006431980bf0da200043758725005e1cb431e80350e4e1ce40d48d74806b004c0008737003218cc05f86d10dd6018c017872d1e161cbc39280670ed201ac38e816d0022299401a406b8032000401787370c6602fc36886eb0e5a3c2c39780670d2e148c8ea8b6901b2484c03985d716961de2033c72d0c6602fc1a688e30e3a23243ff85b525ea28f2031c013003218cc05f86d100021bac39b87250ec62cbc3bf837b00062ba45698acd14be2abc10f8a11005e1cb401880830c7a499c6f690850b2e284c397816f02e21d3c3a687510a46103c10e873902561ddc33987ff0f7e22540a0876906ae045200ed40f003a0b8c014404b8e5a02fc36f8001007e1cdc392804b0ac605ca030c0db0dbe23b436c8ad31172295465e4053817e034c47484450ffe1334014404f8d964752025c6df059500ce1bd8d24805f231c00c40218daa294c474401d884a495a00cc001004900263fc87248003000400e865d124a00cc0008007017e1c9401f86eb0e5a00c4004871d07ca1da432e801900421ca406d86df1d023d6c5288b2f1ada01dc270873880431ee41b786eb007e02fc0108d9712d6000c59780950e72001400788eb1b6e111448a40218e5a00fc56f84e11cd21ce442580f080331c94000865d07ca1da43758763017e001c00c86db0e8a008429e82f11a02272c43380371b2e000c0178b2f03ca025c0f78a00806f297c5478adf0cf6374c48080fd04a6120493c40218db61d14324865d0ec602fc027874506f6000c22590b914ee2b7c4808de905fe0d8450d8ad3096e3d0c4ef8a130c82087411287650742035c05440098182014c01980310e5a1bac01f87250002001c004872f004208cc01b8739001e0f3a01bcb2f017e000400380630e521b7cafe8d5b0135008637580210e72003c23a40218a7a04b405f80210e5218d436f843500ee1e448a5839701ba2cbc24584890a250026029803300621bac01f8725017e000400383dd009608cc597849501c2437c39486df00121ce400784c5071a3ad2004c6df0f6e223c00480368097158c0968031007e02fc447834d00f61ca412986df284e1ce403b8b2f0896012c43380d280a704b401980310e5a1bac01f87250ec602fc00c86db0e8a014c397853d05e2189c680886700c2197429e803f017e000400383b507ce0a2c1198b2f012e28043d483d080c327cc4fa81d9005e2b4c5668e0d1ada29cc33d405380621cb432e85630db61d1400c803f0e4a1d8c05f8001000e014c119804f965e013c24f873902be336a027c745076a223c04b80af0da218f403c881b103a2b347f5802f11da02c41c68a128013002456f809a8013) (ReplayFast.packedGroup 6 0x2cbc38586d10db621944338055103a206c01b806b12022b7c5728d9714fa0f046b5406b8ec602fc15c844d03e23b3a02ac0bf0ec6219c43286db0e161b443a28fc125ea2b4c5668adf1e8628447f089011a9a0a9c0a381de806f02fc3b186db103a206c01b8adf15ca365c53e85110102040a01bc0bf0ec6206c40e8fe1120212c41b082b915ae07c484e402b817e1d8c59786db00061b4401f870b0dd60a2c01585b50ace157424390030c8a190c5708adf1d56365c97a930f0a223af405480f713ea07f41329053079602e409a84f280572cbc44788cf012217040094017817e00fc39c800f2725004e05f8763007e1c2c36886db0e8a1cb431e8007229638345098fd50cce38cc1c3853f03fa087452082ff0c4a372c6e3832a80071d8c05f86db007e1bac00980030e521b7c00b8adf07e2365c39680690111005e059802b002e01a405d8dfd0e5900ae05f86eb0e720014007808922fa2b542408a9f0e5610ea001c013007e1bac01485b500561da401b87391e6a3a9c5708002806f037409340038ec602fc36d8ad3261e2a7437587450e720014007808900fa1b94001402b802600a42da80ed0c9202cc37586db0e8a00fc055809f0236024405b821f0dda01fc09f80eb0e7200140078093028202840668705090204244808def0bd21874570872d1e860a5c300402981da02cc24a944f005600a2009c0bf0ec61bac36d8745007e2cbc00985b50ace00dc39480830ac601ec3b4825f00d62b8456f83f11d4e284c6cb8eb30f1218e402a886502f9020e05f87630e521b7c24386db0e8a1cbc1f692fd0c4e07a4ac1847901a2207431d844f01f204540f2897d1fc62b845728a5514fa19644c280b480f71ca42b1804100f61c7202ac0bf0db64c3c02a407b817e1d8c36f86db0e8a0344acb806b15c22b7c5728ea71426365c53e8055130a0c548f081d880d702fc3b186db0e8a565c06884871fc24df448081d9037e28a402a8ad31d4e284c1eb94d11ba5015605f87630db60a5475e80f6806f004c2b385b5165e1b6c01f86eb006e1da412f805d0e3a015439680311ae215745708eab1d4e4ea43388dd280ab02fc05e80a5165e03d4346809500aa056c56980fd1d564ea202ec0bf0ec61b6c068825f090e0f8c1af900d13d23aac4328a831b2e2b848ec930f0a223f842104037817e1d8c00985670b6a2cbc36d803f0dd60a2c01b872d006235c485c855d15c22b7c3208eab1b2e4c3c75e851101ee045c0fe89f704ca029c9d48107017100de05f87630516192401f8b2f0b6a121c37586db0e8a19b401b8739000a003c8be8f8b00ba2b7a01bc0ab0105004e05f8763165e1bac36d8745007e0ed400987290dbe00dc3b494ed119e1cb4018863507e204dc509914b1fc20ce452a8e0d07120e1c12b86ad04e900de05f80130e521b7c59786db0dd600dc39788cf0e5a00c474e40378ec602fc39486df0dd61b6c3a2803f00821c74467872d006218d41f88137142624048ab841f1d9d004e3b180bf018e1b6c01f86eb01aa00dc3b4807b0e5e01ac38e88cf0e5a00c4178853d00260f14566808c80d7031c06a86db00d6233c072872d00260bc203dc6db018e035403d88cf0e5a025c39c8ff500260394073807526f20db429d812e812f02fc0788cda80f701ac07f86ed01c900de06380910dda025c01b88cf013100de36d872f076a1d1403d810d0ede1cb4077821f0a7a13e46bf8036812f031c020809680b3030c02c40a18dda16b4360407380e602c406b4001815e1ee400080a11086030c074414b802e01a4a27870e82930074387414784460f244e8410b9d3604ec09c80c31fe9026e05980ab013e024408586ed027e03ac32f85ad0bce08dc04d40fb83121eac9fb8b9104fa153407d413b9d3601149b981090272030c01e40678276019a093c0290e1d040e05481e481bb01fc00b80dd165a110428382e30205044e059811309320baa014c0b300524de408c4105892e0ba4092405d9b2e23ac0d28a830ec20174a818105024e45a41038a488217042c09c402b9ec20332001c003005500066ff8000808b011400040eb81d600020a1d465000105060a78000827f08e4000413b89ea000209cc299000104de0018250825f075c000412b8006157a04fc09f0001005600a8000824b494c0004123a5ba0002090c1bb000104765eb8000807700ec000411b8296000208cd5130001044e2bc800082232e4c000410f9b220002086c9050001023e047800082171424000404180820002082c003045d04061ba800081ff3b9c00040f5a1ca0002079c00308a903c6a6c800081df160400040edac1e0002074caf90001039ea8a800081cb50b400040e3a1160002070c8ad0001021e043800081bf000c1ec40dda59a000206dd2df0001035e967800081ab411400040cf9f3e0002066c9730001031e1f58000818703d400040bd81e6000205dccef000102e600183e8816f0eb400040b58006037a059c459000102c61238000815f091400040ab87fe0002052c4010001028e034870e8037000420084590c66364424d925326f20cf41d984d901de07dc00d4069800211640344033800200cc0a3409d888a01aa016c00100ee019c0e08b7d005a212c08f80910dda08e2048c091000100b6000808f005a024204dc0010bba176c2c04053800201e41b780770f5a))) (q (q (ReplayFast.packedGroup 6 0x18d40218e810196001c05980b6800f02fc31a86df0b6a2cbc2b384f71ae1001632e8001000a01b43d080591ce20394492803f024616d4030807500ee1da403780e10e3a002439686a1020e15bc3328b9b165e06bc1ed400582a2030405f8763001e16d401f80050e3a0024396807b017e1d8c00785b5000a1c74004872d020e00c4003841d007e1b6c000877d00b6022c39c879b00261da41f180170e5e011c0f4801915a62b3456b8f43131638346b685fd14fa404c114813d0cf639a420390cb034603da00cc0bf0ec61b6c474807d0dca03cc18383030955005e002871d001e16d400080070012004c3b483e30e5a041c018803f0f56005c5698acd1f7638346b682530cf614c47344017817e1d8c00080070012004c3be872d006200fc02d808b0e72107436d930f11d201f436586e501e60bdc00b807501860324334401780021eac00280510166147c3158c1b0b1e04243ce843d08764de407d4013811e026a007c00700520302003c0070ed22cbc01f80050e3a000c2da83e3001230f43964007800a197405f8001007e02ac03c805311961a8401640058cba249405f80030b6a03b45978001007e001400386d10e16400c56f8d9725ea23b404487ff088a21ac1738120800f02fc00280030b6a03b4597803f090e001c0048031013a351a004c8cb0001001e00087ff093e21ac0314005817e000407680030ace019c002879b000e1b444658144800f02fc0008067000a00fc05280ed0b6a2cbc24380bd001200c46a38445016d000e46680018cba249432e80070002004c05f876301661ca436a8637083a00fc385854514a22b3453a82111caa2c1c39e819d01bd000606080bf002600fc0078013000600fc375882321be0064003800300021da4076871d1046437c39780470dd6004c01f88cf0b6a1c2c12f83e3002e212c55d88fd02262b8479289bf2639005e0228109098e035401e40078cba02fc009803f001e004c0038003002e1bac01f801d0031001e05f8013007e001c007c005001e047a003c0030026005c5978007017e1d8c3e987290daa1d5c01f888f0e16047c00e88fd01a60c2c3978ae5089e1a4c53e90c0800f1d8c05f86eb007e219c4328003104600ec3b48013002e1ca436a8637165e1c2c0038a551d562c0c32884f90ef2087c46785b50ace097c80193a909e604c426181c2803b02fc3b187290daa1edc5ba84f9006e359200bc65d017e0074009803f002e001408f401d807e003c32e80178006208c86f8013007e1bac00b8019817e1d8c39687190c7a1cbc0358e32802f2cbc00188cf003216d42b380170e39004e32e8013003a00fc375801f00461ce4002874d016600aa011c01d0166052a00fc01d000600fc425800f0146208c06d82a48027000c00981490181007632e801d0dd6007c39c803f001e00140118b2e803b00fc00f800f000600ec3b48b2f0dd600742da8567090e097c80683dd07c6017c38e401f805e212c00f8003002600fc3758763017e1cb4394863500621b7c7348137263e38343db95fd0e5d00be00f80031046004c3fa870f0b62031c01a8033010d007e001814900271974009803f0dd6007c05980690e720014007874d005702fc39486df1caa3e2c56a8481153e511200fc013007e1bac597801f0e72001400780238ec602fc3a687290dbe39547c58ad5159a2a7c6b687e726fa0b4c21182ff063a4ba200fc0bf0ec62cbc0098729000600ec3b48757007e1bac44787d3119e16d42b3825f090e007c676900d15be0f8c6cb89fb0e3a0a548f18e550d261704011401f8006208c009803b0ed200fc375884b10ca219c3fb87f502d20b1c2d88763017e039459788cf0b6a121c2b387290dd61b7c011871d06be27a44f78eab1b2e27ec53e81370a2210bc4c287050252007c4cb804b015a05d2011c0a5005d004e001801900261c7200bc00300761da41f186eb04be00fc447848720a640344f68eab001e2194433894f15c2208c7f090df010a1cbc4ec8612802702fc001801d00761da401f86eb0026028c39c8005001e1d3400b8f8b11d2120456a8125153e4e6a00bc0bf0ec61d3420e86e50dc6005c56f8d9712d623ac3f382fd01e5005e05f841d1f660e0438281830046210c1004013817e000c01d87690b6a0f8c375825f007e223c5978567090e414c80689e913da3aac007886510ce365c4fd894f15c2208c8f18fe121be0d6c13b872e8007197405f876300061b6c01f86eb0da21c2c00b8013083a02cc01587290a8a29445668e55261e2074005402b8e161b6c3a280290b6a00ac3b480651096017203dc01100d73834003405d80ba04ea032ceeb11f9017605f870b0ffe3fd441392f501862b7c2098138805702cc04f810b1576126405d81d50199004e001803f0e161bac597802b0e5218dc2ae80bf007e1ca431b870b0db6223c26a88cf0025015605f87630db61ed401bca55000d00ae597803f00061c2c375888f00561da401b85b50ace157402e863d0e3a1cb4071814300ca178406c4037817e1da4597803f0e161b4437586db0e8a00dc38e88cf02221cb4222863d1ad62b4c5668a131ada28441538dca806f02fc3b186db165e1c2c368874500aa047c47e8eb5103a206c5708adf15ca11142278f431d4e291c53e8119022a54247d18785043e0f241358d67219600da02ac763017e) (ReplayFast.packedGroup 4 0x383453b8ad7249a05da00ec003017e1d8c396863d009e00c438e86d11d320f8c0838a5f14ce38347dd92f513e229e440c88170266129407988ec8037231c0024019800602fc3b1881710321ffc31b86d11b1e1c04509884b10aa113c53687f501f2165c16b86ae802f0014375800b000e1b6c3a288c7001f000c05f80010e5a1b6c40885b50c661b4400781450e3a006c2b34007800a1bac00b88c70e5a000c05f80070e5e009c39486330daa3c2a00bc001000602fc36d88110016001431988c7001a1cb42da86330027010438e800f800602fc5378fcf0021002e46480048013000405f8727019e00e42b380490e51001e0558100800b000401240038e6e000632e89250ec602fc00287290dbe000400187a1111e00fc004872d006218d432b8137263e297c53b8a5506721e5c87d927f0422207c25840038cba249405f8009000a00c4001872d000e16d4394800f0daa18dc36d888f007e14dc02a843925ea0bbc2468b0f14ee2b7c2934007817e1d8c0018151007e1b6c40d881d101216d40028729001e1b5431b80010efa223c385812b14aa232c3968007009a1074566800a801f197405f8763000a1ca436f8633000616d401f86db001e1c74004872d00622c3c7068136801f02fc00080050e521b7c31985b5007e04b405288cb0e5a)) (q (ReplayFast.packedGroup 3 0x1ce4426874d0e4e00143198563119216d43b180bf00061b441db8f4b0b92338430d8621094613744ff4007800a18cc375800b000e005c00d872d00221cbc05f84310005004600180bf0ec618cc2da876904be007439485630e5a00c400a871d07c6041c0088fbb14c6299c7068b070be2253c4f88f371d0a04cc079401580021d5c3b48633025a029400c80b3021e126c0828015023a01cc05b80c506e601c426c81f7031d006605f87290daa18f42da8b2f0ace42e400c8fc100924bd40108ad30ea2297c53b917914aa08442608e9280331d8c00180bf21721ca436a8819102e00643a8816b1bda29b45238a1714aa) (q (ReplayFast.packedGroup 2 0x1bac00280070e72000400580090006003405f40098c66000c05f85b50e721d3400486070ed1003602b872e800302fc00086eb000e1ce43a68727000a004400580010b6a1cb436d8633001a004c0074011817e000c00080050dd6001c39c884d0e4e18cc00888e10e5d00460018001017e19b436d86eb000e) (ReplayFast.packedGroup 0 0x288c50cba))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469306 : (runProg 6 (evenMask 217) (s2469306,get4 s2469306 0) p2469306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h105 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2469306 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z792,Z3596,Z792,Z792⟩,⟨Z1413,Z4049,Z1413,Z1413⟩,(R u71 Z1991 71)⟩,⟨⟨(R u7 Z296 7),Z2847,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z945,Z3775,Z945,Z945⟩,⟨Z1534,Z4119,Z1534,Z1534⟩,(R u123 Z2206 123)⟩,⟨⟨Z478,(R (R (R Z3234 u59 59) u61 61) u64 64),Z478,Z478⟩,⟨(R u6 Z1069 6),Z3909,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1699,(R Z2379 u112 112)⟩,⟨⟨Z613,Z3424,Z613,Z613⟩,⟨(R u57 Z1229 57),Z3978,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1837,Z2607⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3641,Z847,Z847⟩,⟨Z1430,Z4066,Z1430,Z1430⟩,(R u48 Z2025 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z2890 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z976 u52 52),Z3816,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨Z1567,(R Z4137 u60 60),Z1567,Z1567⟩,(R Z2274 u112 112)⟩,⟨⟨Z513,(R u128 Z3295 128),Z513,Z513⟩,⟨(R u70 Z1103 70),Z3927,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,Z2401⟩,⟨⟨(R u6 Z650 6),Z3472,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1294 u58 58),Z3995,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1874 u5 5),Z2674⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2800,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z3689,Z882,Z882⟩,⟨(R (R Z1479 u89 89) u125 125),Z4084,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2080 57)⟩,⟨⟨Z391,(R u123 (R u121 Z3028 121) 123),Z391,Z391⟩,⟨Z1001,Z3840,Z1001,Z1001⟩,⟨Z1614,Z4160,Z1614,Z1614⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z553 u44 44),Z3320,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1144 71),Z3944,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3512,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1339,Z4014,Z1339,Z1339⟩,Z1905,Z2690⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2820,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z909,Z3719,Z909,Z909⟩,⟨Z1512,(R Z4101 u32 32),Z1512,Z1512⟩,Z2161⟩,⟨⟨Z443,(R u128 Z3096 128),Z443,Z443⟩,⟨Z1037,Z3883,Z1037,Z1037⟩,(R u1 Z1649 1),(R u48 Z2342 48)⟩,⟨⟨Z580,Z3375,Z580,Z580⟩,⟨Z1191,Z3960,Z1191,Z1191⟩,Z1798,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3568,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1378,Z4032,Z1378,Z1378⟩,(R u70 Z1949 70),Z2712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z802 1),Z3606,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1417,Z4053,Z1417,Z1417⟩,(R u71 Z1999 71)⟩,⟨⟨(R u71 Z302 71),Z2856,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z950,Z3782,Z950,Z950⟩,⟨Z1549,Z4123,Z1549,Z1549⟩,Z2251⟩,⟨⟨Z487,(R u128 (R u123 Z3243 123) 128),Z487,Z487⟩,⟨(R u6 Z1076 6),(R Z3913 u32 32),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1707,(R u48 Z2384 48)⟩,⟨⟨Z622,Z3433,Z622,Z622⟩,⟨(R u57 Z1235 57),Z3982,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1845,(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2784,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z858,Z3651,Z858,Z858⟩,⟨(R Z1451 u61 61),Z4071,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2043⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z2899 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z980,Z3824,Z980,Z980⟩,⟨Z1572,Z4148,Z1572,Z1572⟩,Z2281⟩,⟨⟨Z525,(R u128 Z3303 128),Z525,Z525⟩,⟨(R u7 Z1116 7),Z3932,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1742,Z2422⟩,⟨⟨(R u70 Z661 70),Z3481,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,Z4001,Z1312,Z1312⟩,Z1880,Z2678⟩⟩,⟨⟨⟨Z162,Z2805,Z162,Z162⟩,⟨Z892,Z3699,Z892,Z892⟩,⟨Z1487,Z4088,Z1487,Z1487⟩,Z2117⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 (R u121 Z3038 121) 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1006,Z3866,Z1006,Z1006⟩,⟨(R u128 Z1622 128),Z4164,(R u128 Z1622 128),(R u128 Z1622 128)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z561,Z3328,Z561,Z561⟩,⟨(R u71 Z1153 71),Z3948,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1773,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z697 7),Z3521,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1347 u59 59),(R Z4019 u32 32),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1918 6),Z2694⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2829,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z919,Z3733,Z919,Z919⟩,⟨Z1517,Z4106,Z1517,Z1517⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z453,(R (R (R Z3179 u58 58) u61 61) u64 64),Z453,Z453⟩,⟨Z1045,Z3895,Z1045,Z1045⟩,(R u1 Z1656 1),Z2348⟩,⟨⟨Z586,Z3382,Z586,Z586⟩,⟨Z1200,Z3966,Z1200,Z1200⟩,(R Z1821 u44 44),Z2579⟩,⟨⟨Z735,Z3574,Z735,Z735⟩,⟨(R (R Z1401 u32 32) u60 60),Z4036,(R (R Z1401 u32 32) u60 60),(R (R Z1401 u32 32) u60 60)⟩,Z1958,(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z809 1),Z3620,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1421,Z4058,Z1421,Z1421⟩,(R u71 Z2004 71)⟩,⟨⟨(R u71 Z310 71),Z2862,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z956,Z3787,Z956,Z956⟩,⟨(R Z1555 u32 32),Z4128,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2258⟩,⟨⟨Z496,(R u128 Z3247 128),Z496,Z496⟩,⟨(R u70 Z1089 70),Z3917,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1718,(R u48 Z2388 48)⟩,⟨⟨(R Z630 u69 69),Z3441,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1275,Z3986,Z1275,Z1275⟩,Z1849,Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2788,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z868,Z3656,Z868,Z868⟩,⟨Z1456,Z4075,Z1456,Z1456⟩,(R Z2062 u112 112)⟩,⟨⟨(R u1 Z373 1),(R u128 Z2905 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z989,Z3828,Z989,Z989⟩,⟨Z1578,Z4152,Z1578,Z1578⟩,(R Z2299 u61 61)⟩,⟨⟨Z529,(R u128 Z3312 128),Z529,Z529⟩,⟨(R u7 Z1124 7),Z3936,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,(R Z2431 u112 112)⟩,⟨⟨(R u70 Z670 70),Z3495,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4006,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1886,Z2682⟩⟩,⟨⟨⟨Z188,Z2811,Z188,Z188⟩,⟨Z897,Z3707,Z897,Z897⟩,⟨Z1499,(R Z4092 u32 32),Z1499,Z1499⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z427,(R u123 Z3050 123),Z427,Z427⟩,⟨Z1019,Z3875,Z1019,Z1019⟩,(R u128 Z1628 128),(R u48 Z2332 48)⟩,⟨⟨Z567,Z3337,Z567,Z567⟩,⟨Z1163,Z3952,Z1163,Z1163⟩,Z1778,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z704 7),Z3543,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u123 Z1358 123),Z4023,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u6 Z1925 6),Z2699⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2836,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z926,Z3749,Z926,Z926⟩,⟨Z1522,(R Z4110 u60 60),Z1522,Z1522⟩,Z2185⟩,⟨⟨Z460,(R (R Z3184 u58 58) u64 64),Z460,Z460⟩,⟨(R Z1054 u69 69),Z3901,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨Z599,Z3388,Z599,Z599⟩,⟨Z1210,Z3970,Z1210,Z1210⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u48 Z752 48),Z3579,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1405,Z4041,Z1405,Z1405⟩,(R u7 Z1968 7),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2768,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z824 65),Z3632,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1426,Z4062,Z1426,Z1426⟩,Z2017⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z2884 u52 52) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z965,Z3801,Z965,Z965⟩,⟨Z1563,Z4133,Z1563,Z1563⟩,Z2265⟩,⟨⟨Z506,Z3257,Z506,Z506⟩,⟨(R u70 Z1097 70),Z3921,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,Z2394⟩,⟨⟨(R u6 Z641 6),Z3456,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1283,Z3991,Z1283,Z1283⟩,Z1858,(R u123 Z2638 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z3665,Z875,Z875⟩,⟨(R Z1475 u89 89),Z4079,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2072 57)⟩,⟨⟨(R u1 Z382 1),(R u57 Z2928 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z996,Z3833,Z996,Z996⟩,⟨Z1583,Z4156,Z1583,Z1583⟩,Z2304⟩,⟨⟨Z541,(R u128 (R Z3316 u112 112) 128),Z541,Z541⟩,⟨(R u7 Z1130 7),Z3940,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1751,(R u48 Z2439 48)⟩,⟨⟨(R u70 Z677 70),Z3505,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1327,(R Z4010 u60 60),Z1327,Z1327⟩,Z1895,Z2686⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2815,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z902,Z3713,Z902,Z902⟩,⟨Z1508,(R Z4097 u32 32),Z1508,Z1508⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z434,(R u123 Z3086 123),Z434,Z434⟩,⟨(R Z1028 u5 5),Z3879,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1634,Z2337⟩,⟨⟨Z576,Z3352,Z576,Z576⟩,⟨(R Z1184 u32 32),Z3956,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1794,Z2547⟩,⟨⟨(R u71 Z720 71),Z3550,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u123 Z1368 123),Z4028,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u70 Z1941 70),Z2704⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2841,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z933,Z3760,Z933,Z933⟩,⟨Z1528,Z4114,Z1528,Z1528⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z469,Z3211,Z469,Z469⟩,⟨(R u6 Z1060 6),Z3905,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2374⟩,⟨⟨Z607,Z3412,Z607,Z607⟩,⟨(R u57 Z1220 57),(R Z3974 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1830,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z777,Z3589,Z777,Z777⟩,⟨Z1409,(R Z4045 u60 60),Z1409,Z1409⟩,(R u7 Z1976 7),(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2755,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z795 1),Z3598,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1414,(R Z4050 u32 32),Z1414,Z1414⟩,(R u71 Z1993 71)⟩,⟨⟨(R u7 Z297 7),Z2849,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z947,Z3776,Z947,Z947⟩,⟨Z1545,(R Z4120 u60 60),Z1545,Z1545⟩,Z2214⟩,⟨⟨Z480,(R (R Z3236 u59 59) u64 64),Z480,Z480⟩,⟨(R u6 Z1071 6),Z3910,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1701,(R Z2381 u112 112)⟩,⟨⟨Z616,Z3425,Z616,Z616⟩,⟨(R u57 Z1231 57),Z3979,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1839,Z2610⟩⟩,⟨⟨⟨Z35,Z2780,Z35,Z35⟩,⟨Z849,Z3642,Z849,Z849⟩,⟨Z1439,Z4067,Z1439,Z1439⟩,(R u48 Z2028 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2892,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z977 u52 52),Z3817,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨Z1569,Z4138,Z1569,Z1569⟩,(R Z2275 u112 112)⟩,⟨⟨Z516,(R u128 Z3297 128),Z516,Z516⟩,⟨Z1105,Z3928,Z1105,Z1105⟩,Z1733,Z2419⟩,⟨⟨(R u6 Z651 6),Z3475,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1295 u58 58),Z3996,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1875 u5 5),Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z3690,Z884,Z884⟩,⟨(R (R Z1480 u89 89) u125 125),Z4085,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2081 57)⟩,⟨⟨(R u65 Z396 65),(R u123 (R u121 Z3029 121) 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1002,Z3841,Z1002,Z1002⟩,⟨(R u128 Z1617 128),Z4161,(R u128 Z1617 128),(R u128 Z1617 128)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z554,Z3321,Z554,Z554⟩,⟨(R u71 Z1148 71),Z3945,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3515,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1344 u59 59),Z4016,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1909 6),Z2691⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2821,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z911,Z3721,Z911,Z911⟩,⟨Z1513,Z4102,Z1513,Z1513⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z448,(R u128 Z3097 128),Z448,Z448⟩,⟨Z1039,Z3884,Z1039,Z1039⟩,(R u1 Z1650 1),(R u48 Z2343 48)⟩,⟨⟨Z581,Z3376,Z581,Z581⟩,⟨Z1194,Z3961,Z1194,Z1194⟩,Z1799,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z729 71),Z3569,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1383,Z4033,Z1383,Z1383⟩,(R u70 Z1950 70),Z2713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z804 1),Z3610,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1418,Z4054,Z1418,Z1418⟩,(R u71 Z2000 71)⟩,⟨⟨(R u71 Z303 71),Z2857,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z951,Z3783,Z951,Z951⟩,⟨Z1550,Z4125,Z1550,Z1550⟩,Z2252⟩,⟨⟨Z490,(R u128 (R u123 Z3244 123) 128),Z490,Z490⟩,⟨(R u6 Z1077 6),(R Z3914 u32 32),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,(R u48 Z2385 48)⟩,⟨⟨Z625,Z3434,Z625,Z625⟩,⟨Z1269,Z3983,Z1269,Z1269⟩,Z1846,(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2785,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z860,Z3652,Z860,Z860⟩,⟨(R Z1452 u61 61),Z4072,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2049⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z2900 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z981,Z3825,Z981,Z981⟩,⟨Z1573,Z4149,Z1573,Z1573⟩,Z2283⟩,⟨⟨Z526,(R u128 Z3305 128),Z526,Z526⟩,⟨(R u7 Z1118 7),(R Z3933 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1743,Z2424⟩,⟨⟨(R u70 Z664 70),Z3483,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4002,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1881,Z2679⟩⟩,⟨⟨⟨Z163,Z2806,Z163,Z163⟩,⟨Z894,Z3701,Z894,Z894⟩,⟨Z1488,Z4089,Z1488,Z1488⟩,Z2122⟩,⟨⟨Z421,(R u123 (R u121 Z3039 121) 123),Z421,Z421⟩,⟨Z1009,Z3868,Z1009,Z1009⟩,⟨(R u128 Z1623 128),(R Z4165 u60 60),(R u128 Z1623 128),(R u128 Z1623 128)⟩,Z2329⟩,⟨⟨Z562,Z3331,Z562,Z562⟩,⟨(R u71 Z1155 71),Z3949,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1774,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z700 7),Z3522,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1348 u59 59),Z4020,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1921 6),Z2695⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2833,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z921,Z3735,Z921,Z921⟩,⟨Z1518,Z4107,Z1518,Z1518⟩,(R Z2169 u122 122)⟩,⟨⟨Z454,(R (R (R Z3180 u58 58) u61 61) u64 64),Z454,Z454⟩,⟨Z1048,Z3896,Z1048,Z1048⟩,(R u1 Z1658 1),Z2354⟩,⟨⟨Z590,Z3384,Z590,Z590⟩,⟨Z1202,Z3967,Z1202,Z1202⟩,(R Z1822 u52 52),Z2580⟩,⟨⟨Z739,Z3575,Z739,Z739⟩,⟨Z1402,Z4037,Z1402,Z1402⟩,(R u7 Z1962 7),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z811 1),Z3621,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1423,Z4059,Z1423,Z1423⟩,Z2005⟩,⟨⟨(R u71 Z311 71),(R (R Z2880 u52 52) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z957,Z3789,Z957,Z957⟩,⟨(R Z1558 u32 32),(R Z4129 u60 60),(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2259⟩,⟨⟨Z501,(R u123 Z3254 123),Z501,Z501⟩,⟨(R u70 Z1091 70),Z3918,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,(R u48 Z2389 48)⟩,⟨⟨Z633,Z3443,Z633,Z633⟩,⟨Z1277,Z3987,Z1277,Z1277⟩,Z1850,(R u123 Z2628 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2790,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z870,Z3658,Z870,Z870⟩,⟨Z1457,Z4076,Z1457,Z1457⟩,(R Z2063 u112 112)⟩,⟨⟨(R u1 Z376 1),Z2908,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z990,Z3829,Z990,Z990⟩,⟨Z1579,Z4153,Z1579,Z1579⟩,(R Z2300 u61 61)⟩,⟨⟨Z532,(R u128 (R Z3313 u112 112) 128),Z532,Z532⟩,⟨(R u7 Z1126 7),Z3937,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1747,(R Z2432 u112 112)⟩,⟨⟨(R u70 Z673 70),Z3498,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1321 u122 122),Z4007,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1889,Z2683⟩⟩,⟨⟨⟨Z189,Z2812,Z189,Z189⟩,⟨Z898,Z3708,Z898,Z898⟩,⟨Z1500,(R Z4093 u32 32),Z1500,Z1500⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z428,(R u128 (R u123 Z3083 123) 128),Z428,Z428⟩,⟨Z1022,Z3876,Z1022,Z1022⟩,(R u128 Z1629 128),(R u48 Z2333 48)⟩,⟨⟨Z569,Z3339,Z569,Z569⟩,⟨Z1164,(R Z3953 u32 32),Z1164,Z1164⟩,Z1783,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z706 7),Z3545,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1365,Z4025,Z1365,Z1365⟩,(R u70 Z1935 70),Z2700⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2838,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z928,Z3756,Z928,Z928⟩,⟨Z1523,Z4111,Z1523,Z1523⟩,Z2188⟩,⟨⟨Z463,(R u128 Z3198 128),Z463,Z463⟩,⟨(R Z1055 u69 69),Z3902,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),Z2363⟩,⟨⟨(R Z601 u5 5),Z3390,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1212,Z3971,Z1212,Z1212⟩,Z1826,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z760 u32 32),Z3581,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1406,Z4042,Z1406,Z1406⟩,(R u7 Z1971 7),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2770,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z830 65),Z3633,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1427,Z4063,Z1427,Z1427⟩,(R u48 Z2019 48)⟩,⟨⟨Z315,(R (R Z2885 u52 52) u64 64),Z315,Z315⟩,⟨(R Z973 u52 52),Z3803,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1564,Z4134,Z1564,Z1564⟩,Z2269⟩,⟨⟨Z507,(R u128 Z3291 128),Z507,Z507⟩,⟨(R u70 Z1099 70),Z3922,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,Z2396⟩,⟨⟨(R u6 Z644 6),Z3469,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1291 u58 58),Z3992,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1860,Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2794,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3666,Z876,Z876⟩,⟨(R (R Z1476 u89 89) u125 125),Z4080,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z383 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z998,Z3835,Z998,Z998⟩,⟨Z1584,Z4157,Z1584,Z1584⟩,Z2306⟩,⟨⟨(R Z550 u44 44),Z3317,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1132,Z3941,Z1132,Z1132⟩,Z1752,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3508,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1328,Z4011,Z1328,Z1328⟩,(R Z1900 u69 69),Z2687⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2817,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z903,Z3715,Z903,Z903⟩,⟨Z1509,(R Z4098 u32 32),Z1509,Z1509⟩,Z2154⟩,⟨⟨Z437,(R u123 Z3087 123),Z437,Z437⟩,⟨Z1032,Z3880,Z1032,Z1032⟩,Z1640,Z2339⟩,⟨⟨Z577,Z3353,Z577,Z577⟩,⟨(R Z1187 u32 32),Z3957,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1795,Z2548⟩,⟨⟨(R u71 Z721 71),Z3563,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1369 u89 89),(R Z4029 u60 60),(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1944 70),Z2706⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2844,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z935,Z3761,Z935,Z935⟩,⟨Z1531,Z4116,Z1531,Z1531⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z472,Z3231,Z472,Z472⟩,⟨(R u6 Z1063 6),Z3906,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1695,(R Z2376 u112 112)⟩,⟨⟨Z609,Z3413,Z609,Z609⟩,⟨(R u57 Z1223 57),Z3975,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1831,(R Z2593 u122 122)⟩,⟨⟨(R Z787 u112 112),Z3591,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1410,Z4046,Z1410,Z1410⟩,(R u7 Z1977 7),(R (R Z2751 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z798 1),Z3599,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1415,Z4051,Z1415,Z1415⟩,(R u71 Z1994 71)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2853,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z948,Z3778,Z948,Z948⟩,⟨Z1546,Z4121,Z1546,Z1546⟩,(R u123 Z2215 123)⟩,⟨⟨Z481,(R (R Z3237 u59 59) u61 61),Z481,Z481⟩,⟨(R u6 Z1073 6),Z3911,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1704,Z2382⟩,⟨⟨Z618,Z3427,Z618,Z618⟩,⟨(R u57 Z1232 57),Z3980,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1841,(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2782,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z854,Z3644,Z854,Z854⟩,⟨Z1440,Z4068,Z1440,Z1440⟩,Z2034⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z2893 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z978,Z3820,Z978,Z978⟩,⟨Z1570,Z4139,Z1570,Z1570⟩,Z2276⟩,⟨⟨Z521,(R u128 Z3299 128),Z521,Z521⟩,⟨Z1110,Z3930,Z1110,Z1110⟩,Z1736,Z2420⟩,⟨⟨(R u6 Z653 6),Z3477,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1306,Z3997,Z1306,Z1306⟩,(R Z1876 u5 5),Z2676⟩⟩,⟨⟨⟨Z141,Z2802,Z141,Z141⟩,⟨Z886,Z3696,Z886,Z886⟩,⟨Z1481,Z4086,Z1481,Z1481⟩,(R u57 Z2083 57)⟩,⟨⟨(R u65 Z399 65),(R u123 (R u121 Z3036 121) 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1003,Z3854,Z1003,Z1003⟩,⟨Z1618,(R Z4162 u60 60),Z1618,Z1618⟩,(R Z2326 u125 125)⟩,⟨⟨Z555,Z3325,Z555,Z555⟩,⟨(R u71 Z1150 71),Z3946,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1345 u59 59),Z4017,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1912 6),Z2692⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2823,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z913,Z3722,Z913,Z913⟩,⟨Z1514,Z4103,Z1514,Z1514⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z450,Z3158,Z450,Z450⟩,⟨Z1041,Z3885,Z1041,Z1041⟩,(R u1 Z1653 1),(R u48 Z2345 48)⟩,⟨⟨Z583,Z3378,Z583,Z583⟩,⟨Z1196,Z3962,Z1196,Z1196⟩,Z1800,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3570,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1389,Z4034,Z1389,Z1389⟩,(R u70 Z1951 70),(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z806 1),Z3611,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1419,Z4056,Z1419,Z1419⟩,(R u71 Z2002 71)⟩,⟨⟨(R u71 Z308 71),Z2858,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z952,Z3784,Z952,Z952⟩,⟨Z1552,Z4126,Z1552,Z1552⟩,Z2253⟩,⟨⟨Z493,(R u128 Z3245 128),Z493,Z493⟩,⟨Z1079,Z3915,Z1079,Z1079⟩,Z1715,(R u48 Z2386 48)⟩,⟨⟨(R Z627 u69 69),Z3437,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1270,Z3984,Z1270,Z1270⟩,Z1847,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2786,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z863,Z3653,Z863,Z863⟩,⟨(R Z1453 u61 61),Z4073,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2059 u112 112)⟩,⟨⟨Z368,(R u128 Z2902 128),Z368,Z368⟩,⟨Z985,Z3826,Z985,Z985⟩,⟨Z1575,(R Z4150 u60 60),Z1575,Z1575⟩,Z2294⟩,⟨⟨Z527,(R u128 Z3308 128),Z527,Z527⟩,⟨(R u7 Z1120 7),(R Z3934 u60 60),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1744,(R Z2429 u112 112)⟩,⟨⟨(R u70 Z667 70),Z3488,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4003,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1883,Z2680⟩⟩,⟨⟨⟨Z164,Z2807,Z164,Z164⟩,⟨Z895,Z3703,Z895,Z895⟩,⟨Z1490,(R Z4090 u32 32),Z1490,Z1490⟩,Z2124⟩,⟨⟨Z424,(R u123 (R u121 Z3040 121) 123),Z424,Z424⟩,⟨Z1013,Z3873,Z1013,Z1013⟩,⟨(R u128 Z1626 128),(R Z4166 u60 60),(R u128 Z1626 128),(R u128 Z1626 128)⟩,(R u48 Z2330 48)⟩,⟨⟨Z563,Z3333,Z563,Z563⟩,⟨(R u71 Z1156 71),Z3950,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1775,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u123 Z1355 123),Z4021,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u6 Z1923 6),Z2697⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2834,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z924,Z3737,Z924,Z924⟩,⟨Z1519,Z4108,Z1519,Z1519⟩,Z2170⟩,⟨⟨Z457,(R (R (R Z3181 u58 58) u61 61) u64 64),Z457,Z457⟩,⟨(R Z1051 u69 69),Z3897,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),Z2360⟩,⟨⟨Z592,Z3385,Z592,Z592⟩,⟨Z1204,Z3968,Z1204,Z1204⟩,(R (R Z1823 u44 44) u52 52),Z2583⟩,⟨⟨(R u48 Z743 48),Z3577,(R u48 Z743 48),(R u48 Z743 48)⟩,⟨Z1403,Z4038,Z1403,Z1403⟩,(R u7 Z1965 7),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2766,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z814,Z3623,Z814,Z814⟩,⟨Z1424,(R Z4060 u60 60),Z1424,Z1424⟩,Z2011⟩,⟨⟨(R u71 Z312 71),(R (R Z2881 u52 52) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z959,Z3791,Z959,Z959⟩,⟨Z1561,Z4130,Z1561,Z1561⟩,Z2263⟩,⟨⟨Z503,(R u123 Z3255 123),Z503,Z503⟩,⟨(R u70 Z1093 70),Z3919,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,(R u48 Z2390 48)⟩,⟨⟨(R u6 Z635 6),Z3445,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1280,(R Z3989 u32 32),Z1280,Z1280⟩,Z1851,(R u123 Z2629 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z3661,Z872,Z872⟩,⟨Z1462,(R Z4077 u32 32),Z1462,Z1462⟩,(R u57 Z2067 57)⟩,⟨⟨(R u1 Z377 1),(R u57 Z2926 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z991,Z3830,Z991,Z991⟩,⟨Z1581,Z4154,Z1581,Z1581⟩,(R Z2301 u61 61)⟩,⟨⟨Z533,(R u128 (R Z3314 u112 112) 128),Z533,Z533⟩,⟨(R u7 Z1127 7),Z3938,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1748,(R Z2433 u112 112)⟩,⟨⟨(R u70 Z674 70),Z3500,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1322,Z4008,Z1322,Z1322⟩,Z1890,Z2684⟩⟩,⟨⟨⟨Z190,Z2813,Z190,Z190⟩,⟨Z899,Z3710,Z899,Z899⟩,⟨(R Z1502 u32 32),(R Z4095 u32 32),(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z431,(R u128 (R u123 Z3084 123) 128),Z431,Z431⟩,⟨(R Z1025 u5 5),Z3877,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 Z1631 128),Z2335⟩,⟨⟨Z574,Z3341,Z574,Z574⟩,⟨Z1170,(R Z3954 u32 32),Z1170,Z1170⟩,Z1784,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z714 71),Z3546,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u123 Z1366 123),Z4026,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u70 Z1938 70),Z2701⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2839,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z929,Z3758,Z929,Z929⟩,⟨Z1525,Z4112,Z1525,Z1525⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z466,(R u128 Z3200 128),Z466,Z466⟩,⟨(R Z1056 u69 69),Z3903,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2365⟩,⟨⟨(R Z602 u5 5),Z3403,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1213,Z3972,Z1213,Z1213⟩,Z1827,(R Z2590 u113 113)⟩,⟨⟨Z768,Z3582,Z768,Z768⟩,⟨Z1407,Z4043,Z1407,Z1407⟩,(R u7 Z1973 7),(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3635,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1428,(R Z4064 u32 32),Z1428,Z1428⟩,(R u48 Z2022 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2886,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z974 u52 52),Z3805,(R Z974 u52 52),(R Z974 u52 52)⟩,⟨Z1565,Z4135,Z1565,Z1565⟩,(R Z2270 u112 112)⟩,⟨⟨Z510,(R u128 Z3292 128),Z510,Z510⟩,⟨(R u70 Z1100 70),Z3925,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,Z2398⟩,⟨⟨(R u6 Z647 6),Z3470,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1292 u58 58),Z3993,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1866,(R u123 Z2640 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2796,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z878,Z3668,Z878,Z878⟩,⟨(R (R Z1477 u89 89) u125 125),Z4081,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z385 1),(R u123 (R u121 Z3026 121) 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z999,Z3837,Z999,Z999⟩,⟨Z1585,Z4158,Z1585,Z1585⟩,Z2311⟩,⟨⟨(R Z551 u44 44),Z3318,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1139 71),Z3942,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z682,Z3509,Z682,Z682⟩,⟨Z1330,Z4012,Z1330,Z1330⟩,(R Z1901 u69 69),Z2688⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2818,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z905,Z3716,Z905,Z905⟩,⟨Z1510,(R (R Z4099 u32 32) u60 60),Z1510,Z1510⟩,Z2156⟩,⟨⟨Z440,(R u123 Z3088 123),Z440,Z440⟩,⟨Z1034,Z3881,Z1034,Z1034⟩,(R u1 Z1644 1),(R u48 Z2340 48)⟩,⟨⟨Z578,Z3372,Z578,Z578⟩,⟨(R Z1189 u32 32),Z3958,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1796,Z2560⟩,⟨⟨(R u71 Z723 71),Z3564,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1375,Z4030,Z1375,Z1375⟩,(R u70 Z1946 70),Z2707⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2845,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z937,Z3762,Z937,Z937⟩,⟨Z1532,Z4117,Z1532,Z1532⟩,(R Z2196 u59 59)⟩,⟨⟨Z474,(R (R (R Z3232 u59 59) u61 61) u64 64),Z474,Z474⟩,⟨(R u6 Z1065 6),Z3907,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1696,(R Z2377 u112 112)⟩,⟨⟨Z610,Z3415,Z610,Z610⟩,⟨(R u57 Z1225 57),Z3976,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1833,Z2594⟩,⟨⟨(R Z789 u112 112),Z3593,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1411,Z4047,Z1411,Z1411⟩,(R u7 Z1978 7),(R (R Z2752 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z800 1),Z3602,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1416,Z4052,Z1416,Z1416⟩,(R u71 Z1997 71)⟩,⟨⟨(R u71 Z301 71),Z2854,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z949,Z3780,Z949,Z949⟩,⟨Z1547,Z4122,Z1547,Z1547⟩,(R Z2218 u105 105)⟩,⟨⟨Z484,(R u128 (R u123 Z3242 123) 128),Z484,Z484⟩,⟨(R u6 Z1074 6),Z3912,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1705,(R u48 Z2383 48)⟩,⟨⟨Z619,Z3432,Z619,Z619⟩,⟨(R u57 Z1234 57),Z3981,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1842,(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2783,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z856,Z3645,Z856,Z856⟩,⟨(R Z1450 u61 61),Z4070,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2038⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z2896 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z979,Z3823,Z979,Z979⟩,⟨Z1571,Z4147,Z1571,Z1571⟩,Z2278⟩,⟨⟨Z522,(R u128 Z3301 128),Z522,Z522⟩,⟨(R u7 Z1113 7),Z3931,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1741,Z2421⟩,⟨⟨Z656,Z3479,Z656,Z656⟩,⟨Z1307,Z3998,Z1307,Z1307⟩,Z1879,Z2677⟩⟩,⟨⟨⟨Z161,Z2803,Z161,Z161⟩,⟨Z889,Z3697,Z889,Z889⟩,⟨Z1486,(R Z4087 u60 60),Z1486,Z1486⟩,Z2086⟩,⟨⟨(R u65 Z405 65),(R u123 (R u121 Z3037 121) 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1004,Z3861,Z1004,Z1004⟩,⟨(R u128 Z1620 128),Z4163,(R u128 Z1620 128),(R u128 Z1620 128)⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z557,Z3327,Z557,Z557⟩,⟨(R u71 Z1152 71),Z3947,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1772,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1346 u59 59),Z4018,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1915 6),Z2693⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2824,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z916,Z3724,Z916,Z916⟩,⟨Z1516,Z4104,Z1516,Z1516⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z451,Z3178,Z451,Z451⟩,⟨Z1043,Z3886,Z1043,Z1043⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨Z584,Z3380,Z584,Z584⟩,⟨Z1198,Z3965,Z1198,Z1198⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z732 71),Z3572,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1400 u32 32) u60 60),(R Z4035 u32 32),(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,Z1952,(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z808 1),Z3613,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1420,Z4057,Z1420,Z1420⟩,(R u71 Z2003 71)⟩,⟨⟨(R u71 Z309 71),Z2859,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z953,Z3786,Z953,Z953⟩,⟨Z1553,Z4127,Z1553,Z1553⟩,Z2257⟩,⟨⟨Z495,(R u128 Z3246 128),Z495,Z495⟩,⟨(R u70 Z1086 70),Z3916,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,(R u48 Z2387 48)⟩,⟨⟨(R Z628 u69 69),Z3439,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1274,Z3985,Z1274,Z1274⟩,Z1848,(R u123 Z2625 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2787,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z866,Z3654,Z866,Z866⟩,⟨(R Z1454 u61 61),(R Z4074 u60 60),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2061 u112 112)⟩,⟨⟨(R u1 Z370 1),(R u128 Z2903 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z986,Z3827,Z986,Z986⟩,⟨Z1576,Z4151,Z1576,Z1576⟩,(R Z2297 u61 61)⟩,⟨⟨Z528,(R u128 (R Z3311 u112 112) 128),Z528,Z528⟩,⟨(R u7 Z1122 7),Z3935,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1745,(R Z2430 u112 112)⟩,⟨⟨(R u70 Z668 70),Z3491,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4004,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1884,Z2681⟩⟩,⟨⟨⟨Z187,Z2808,Z187,Z187⟩,⟨Z896,Z3706,Z896,Z896⟩,⟨Z1491,(R Z4091 u32 32),Z1491,Z1491⟩,Z2126⟩,⟨⟨Z425,(R u123 (R u121 Z3041 121) 123),Z425,Z425⟩,⟨Z1017,Z3874,Z1017,Z1017⟩,⟨Z1627,Z4167,Z1627,Z1627⟩,(R u48 Z2331 48)⟩,⟨⟨Z566,Z3335,Z566,Z566⟩,⟨Z1158,Z3951,Z1158,Z1158⟩,Z1777,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z703 7),Z3534,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u123 Z1357 123),Z4022,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u6 Z1924 6),Z2698⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2835,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z925,Z3739,Z925,Z925⟩,⟨Z1520,Z4109,Z1520,Z1520⟩,Z2181⟩,⟨⟨Z459,(R (R Z3183 u58 58) u61 61),Z459,Z459⟩,⟨(R Z1053 u69 69),Z3900,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,Z2361⟩,⟨⟨Z596,Z3386,Z596,Z596⟩,⟨Z1207,Z3969,Z1207,Z1207⟩,(R (R Z1824 u44 44) u52 52),Z2586⟩,⟨⟨(R u48 Z746 48),Z3578,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1404,Z4039,Z1404,Z1404⟩,(R u7 Z1967 7),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z821 65),Z3629,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1425,Z4061,Z1425,Z1425⟩,(R u48 Z2016 48)⟩,⟨⟨(R u71 Z313 71),(R Z2883 u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z962,Z3792,Z962,Z962⟩,⟨Z1562,Z4131,Z1562,Z1562⟩,Z2264⟩,⟨⟨Z504,(R u123 Z3256 123),Z504,Z504⟩,⟨(R u70 Z1095 70),Z3920,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,(R u48 Z2392 48)⟩,⟨⟨(R u6 Z638 6),Z3446,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1281,(R Z3990 u32 32),Z1281,Z1281⟩,Z1852,Z2630⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3663,Z873,Z873⟩,⟨Z1468,Z4078,Z1468,Z1468⟩,(R u57 Z2070 57)⟩,⟨⟨(R u1 Z379 1),(R u57 Z2927 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z992,Z3831,Z992,Z992⟩,⟨Z1582,(R Z4155 u60 60),Z1582,Z1582⟩,(R Z2302 u61 61)⟩,⟨⟨Z538,(R u128 (R Z3315 u112 112) 128),Z538,Z538⟩,⟨(R u7 Z1129 7),Z3939,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,(R u48 Z2437 48)⟩,⟨⟨(R u70 Z676 70),Z3501,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1325,(R Z4009 u60 60),Z1325,Z1325⟩,Z1892,Z2685⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2814,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z900,Z3712,Z900,Z900⟩,⟨(R Z1505 u32 32),(R Z4096 u32 32),(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2142 u58 58)⟩,⟨⟨Z433,(R u128 (R u123 Z3085 123) 128),Z433,Z433⟩,⟨(R Z1027 u5 5),Z3878,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 Z1633 128),Z2336⟩,⟨⟨Z575,Z3351,Z575,Z575⟩,⟨Z1176,Z3955,Z1176,Z1176⟩,Z1786,Z2541⟩,⟨⟨(R u71 Z717 71),Z3547,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u123 Z1367 123),Z4027,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u70 Z1940 70),Z2703⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2840,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z931,Z3759,Z931,Z931⟩,⟨Z1526,Z4113,Z1526,Z1526⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z468,(R (R Z3209 u122 122) u125 125),Z468,Z468⟩,⟨Z1057,Z3904,Z1057,Z1057⟩,(R (R Z1687 u105 105) u113 113),Z2372⟩,⟨⟨(R Z604 u5 5),Z3410,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1214,(R Z3973 u60 60),Z1214,Z1214⟩,Z1828,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z771,Z3586,Z771,Z771⟩,⟨Z1408,Z4044,Z1408,Z1408⟩,(R u7 Z1974 7),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3639,Z845,Z845⟩,⟨Z1429,Z4065,Z1429,Z1429⟩,Z2023⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z2887 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z975 u52 52),Z3806,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1566,Z4136,Z1566,Z1566⟩,(R Z2272 u112 112)⟩,⟨⟨Z512,(R u128 Z3294 128),Z512,Z512⟩,⟨(R u70 Z1102 70),Z3926,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,Z2399⟩,⟨⟨(R u6 Z648 6),Z3471,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1293 u58 58),Z3994,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1869,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2797,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,Z3670,Z880,Z880⟩,⟨(R Z1478 u125 125),Z4083,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2078 57)⟩,⟨⟨(R u1 Z386 1),(R u123 (R u121 Z3027 121) 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1000,Z3839,Z1000,Z1000⟩,⟨Z1586,(R Z4159 u60 60),Z1586,Z1586⟩,Z2317⟩,⟨⟨(R Z552 u44 44),Z3319,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1142 71),Z3943,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z686,Z3510,Z686,Z686⟩,⟨Z1333,Z4013,Z1333,Z1333⟩,(R Z1902 u69 69),Z2689⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2819,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z907,Z3718,Z907,Z907⟩,⟨Z1511,(R Z4100 u32 32),Z1511,Z1511⟩,Z2158⟩,⟨⟨Z442,(R u128 Z3095 128),Z442,Z442⟩,⟨Z1035,Z3882,Z1035,Z1035⟩,(R u1 Z1647 1),(R u48 Z2341 48)⟩,⟨⟨Z579,Z3373,Z579,Z579⟩,⟨Z1190,Z3959,Z1190,Z1190⟩,Z1797,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3566,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1377,Z4031,Z1377,Z1377⟩,(R u70 Z1947 70),Z2710⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2846,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z939,Z3763,Z939,Z939⟩,⟨Z1533,Z4118,Z1533,Z1533⟩,(R u123 Z2202 123)⟩,⟨⟨Z477,(R (R (R Z3233 u59 59) u61 61) u64 64),Z477,Z477⟩,⟨(R u6 Z1067 6),Z3908,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1698,(R Z2378 u112 112)⟩,⟨⟨Z612,Z3417,Z612,Z612⟩,⟨(R u57 Z1226 57),Z3977,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1836,Z2606⟩,⟨⟨(R Z790 u112 112),Z3595,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1412,Z4048,Z1412,Z1412⟩,(R u71 Z1988 71),Z2753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469306 ok2469306)
