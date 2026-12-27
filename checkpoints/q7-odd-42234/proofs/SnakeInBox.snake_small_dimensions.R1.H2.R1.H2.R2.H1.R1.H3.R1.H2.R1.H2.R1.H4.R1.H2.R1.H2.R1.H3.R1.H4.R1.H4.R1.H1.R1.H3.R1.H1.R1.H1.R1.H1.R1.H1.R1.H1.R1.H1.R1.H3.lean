import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131407411994799) (lf 286739) (lf 286739)) (node (lf 126455112851618) (lf 3506533) (lf 126455112851618) (lf 126455112851618)) (lf 1144019871287591070) (lf 119311307448473)) (node (node (lf 117108525670547) (lf 210015244632158) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 11953940561512800755778) (lf 105784551419033653416149022)) (node (node (lf 120407194837147) (lf 3260687) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 128655746220096) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 972888033719779464) (lf 15772442787)) (node (node (lf 123705863954585) (lf 3277119) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 53331750412361) (lf 13355938164705535475754))) (node (node (node (lf 368669) (lf 140753462198448) (lf 368669) (lf 368669)) (node (lf 101716168335497) (lf 3342701) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744829) (lf 1558297154224275482)) (node (node (lf 118207768879251) (lf 1153061708313116862) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 138549740404776) (lf 11879702695) (lf 11879702695)) (lf 1026937276964864197) (lf 140202699579599)) (node (node (lf 2214830101) (lf 3490073) (lf 2214830101) (lf 2214830101)) (node (lf 35737953542185) (lf 123159530176596) (lf 35737953542185) (lf 35737953542185)) (lf 120410416439491) (lf 130307497681061)) (node (node (lf 3422904355) (lf 3342663) (lf 3422904355) (lf 3422904355)) (lf 68723839311917) (lf 5704933395) (lf 68726792478821))) (node (node (node (lf 1204243) (lf 17114783975) (lf 1204243) (lf 1204243)) (node (lf 10994736881380318609451) (lf 3473785) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545760) (lf 16980336845)) (node (node (lf 10330428896601853558792) (lf 141304224555201) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11879702701) (lf 1523770) (lf 11879702701) (lf 11879702701)) (lf 127007486189767) (lf 17248821471)) (node (node (lf 2214846487) (lf 3227943) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280857) (lf 125358956118106) (lf 136901614280857) (lf 136901614280857)) (lf 13758980293) (lf 13208364209366475784230)) (node (node (lf 29140078338083) (lf 3260753) (lf 29140078338083) (lf 29140078338083)) (lf 106115557138589) (lf 118761551593620) (lf 139104127639757))) (node (node (node (lf 801725406134829203) (lf 136905708208312) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288703019) (lf 3473791) (lf 3288703019) (lf 3288703019)) (lf 15235326147) (lf 53332690034775)) (node (node (lf 101715631349897) (lf 3482023) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (lf 57729796874249) (lf 6778806339)) (node (node (lf 12819095703) (lf 3309873) (lf 12819095703) (lf 12819095703)) (node (lf 34638576115739) (lf 139653278580836) (lf 34638576115739) (lf 34638576115739)) (lf 7449731147) (lf 66527500754985)) (node (node (lf 125906229469349) (lf 3359067) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956079) (lf 9076798002144061472918) (lf 69826438291535)))) (node (node (node (node (lf 1335443) (lf 140203773452463) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 3424615) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260897) (lf 136904298930329)) (node (node (lf 117110136316053) (lf 1720444884026638398) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 1376296) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 140202833862875)) (node (node (lf 102815008776339) (lf 3195157) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996995749) (lf 116561655005256) (lf 103915996995749) (lf 103915996995749)) (lf 58829040083011) (lf 57731139264549)) (node (node (lf 123708011454621) (lf 3440961) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 114912858317001) (lf 131407546245323))) (node (node (node (lf 1417373) (lf 140753327751344) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 3482023) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 14967070923)) (node (node (lf 117657945956498) (lf 141304359002337) (lf 117657945956498) (lf 117657945956498)) (node (lf 12819226795) (lf 105565196386356) (lf 12819226795) (lf 12819226795)) (lf 47834058006599) (lf 9371954918371161194654)) (node (node (lf 10805813403) (lf 3244315) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119913) (lf 136353669906516) (lf 66524279119913) (lf 66524279119913)) (lf 981897982156300482) (lf 129757741858980)) (node (node (lf 11476967587) (lf 3457353) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 6107586627) (lf 68726792478765))) (node (node (node (lf 5570207763) (lf 2039929) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 3219847) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 15101239453)) (node (node (lf 101715094462613) (lf 17248821441) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751766697) (lf 1753174) (lf 106114751766697) (lf 106114751766697)) (lf 127008023044291) (lf 123710025113761)) (node (node (lf 4228112411) (lf 3457321) (lf 4228112411) (lf 4228112411)) (node (lf 136901614182553) (lf 138553095848026) (lf 136901614182553) (lf 136901614182553)) (lf 1712333) (lf 131407143297191)) (node (node (lf 55528894308389) (lf 3375445) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 1540282755446358038) (lf 15906676909))) (node (node (node (lf 46732801122323) (lf 208915598770236) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094042157) (lf 98966247473176) (lf 4094042157) (lf 4094042157)) (lf 1017924579749298371) (lf 53332690001999)) (node (node (lf 7969822190145161576596) (lf 3178761) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (lf 12101532530700077006856) (lf 6913024035)) (node (node (lf 1318945) (lf 3424565) (lf 1318945) (lf 1318945)) (node (lf 11584834534455803985946) (lf 139653412798566) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14027448523) (lf 57731139051561)) (node (node (lf 1026919682362613922) (lf 3318163) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 11732417495893935505438) (lf 136903762043093) (lf 13503584176538181550126)))) (node (node (node (node (lf 1122313) (lf 16040960177) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 3309929) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779568176) (lf 9150593986187843240088)) (node (node (lf 954862087519248530) (lf 141304358887615) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449485359) (lf 116559507521576) (lf 7449485359) (lf 7449485359)) (lf 117111747322053) (lf 123710025162911)) (node (node (lf 837756402579759250) (lf 3326229) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973625493) (lf 125357748158536) (lf 101716973625493) (lf 101716973625493)) (lf 12175256455500821782594) (lf 57731139018789)) (node (node (lf 1008911880453079196) (lf 3490115) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 33539064504365) (lf 123709085556937) (lf 131407411765419))) (node (node (node (lf 385055) (lf 203416228479026) (lf 385055) (lf 385055)) (node (lf 828759099802173576) (lf 3473779) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115557171361) (lf 122060489179290)) (node (node (lf 18143619768341) (lf 141304358969537) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 1843297)) (node (node (lf 10805813397) (lf 3211553) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023577) (lf 123159664394326) (lf 66524816023577) (lf 66524816023577)) (lf 1679437) (lf 1892455)) (node (node (lf 12013854883) (lf 3195211) (lf 12013854883) (lf 12013854883)) (lf 106115557187741) (lf 46734814781461) (lf 13429788191944442740780))) (node (node (node (lf 3422773267) (lf 206716307046456) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 3441021) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 16980287645)) (node (node (lf 101715094462601) (lf 3195139) (lf 101715094462601) (lf 101715094462601)) (node (lf 864788446912544936) (lf 1884262) (lf 864788446912544936) (lf 864788446912544936)) (lf 1035945575462789314) (lf 15101272225)) (node (node (lf 6375858207) (lf 3244331) (lf 6375858207) (lf 6375858207)) (node (lf 1116994424494424216) (lf 128657893703776) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1941709) (lf 1071983720075411622)) (node (node (lf 95119098552483) (lf 3490133) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697948) (lf 122610110881991) (lf 139104127590573))) (node (node (node (lf 46732801187861) (lf 208915598770236) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421238059478307651620) (lf 109961363914776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 46734412128323) (lf 69825498701855)) (node (node (lf 1269787) (lf 3195149) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 139650460008506) (lf 33538661834773) (lf 33538661834773)) (lf 119311039013063) (lf 15504023779)) (node (node (lf 53328528777241) (lf 3178809) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 138555109113976) (lf 105016045559963) (lf 105016045559963)) (lf 13893198023) (lf 1925227)) (node (node (lf 56628003282983) (lf 3440993) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 123709622509721) (lf 16040943791)))) (node (node (node (node (lf 110512261243017) (lf 17248919729) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 3457387) (lf 97318121824421) (lf 97318121824421)) (lf 11806208974138999439392) (lf 1794139)) (node (node (lf 47830836387863) (lf 140203773386943) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 125355600674856) (lf 4228243495) (lf 4228243495)) (lf 954875284611965122) (lf 140202699612375)) (node (node (lf 1286173) (lf 3277079) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 138551887888456) (lf 828761849185206420) (lf 828761849185206420)) (lf 129206509478091) (lf 13134550210374361710628)) (node (node (lf 2885984291) (lf 3342661) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 1008921229322191048) (lf 1071986469458493610))) (node (node (node (lf 1433759) (lf 16510632114) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 3375481) (lf 58827831894059) (lf 58827831894059)) (lf 106115288670369) (lf 15101288605)) (node (node (lf 31337759301641) (lf 17249050873) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737416622121) (lf 128654940913716) (lf 35737416622121) (lf 35737416622121)) (lf 113812943986883) (lf 1585320401457250336)) (node (node (lf 1286293) (lf 3457315) (lf 1286293) (lf 1286293)) (node (lf 106115288703129) (lf 136353804124246) (lf 106115288703129) (lf 106115288703129)) (lf 5436448837) (lf 13208364209916567371846)) (node (node (lf 8338730055520019054755) (lf 3342667) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021045) (lf 186922681532436) (lf 15906726061))) (node (node (node (lf 12013707411) (lf 141303956054201) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 3359103) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 1135030266031079580)) (node (node (lf 119307817394325) (lf 3326211) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187603) (lf 2080894) (lf 3557187603) (lf 3557187603)) (lf 44535120453701) (lf 9445746397715736690848)) (node (node (lf 14966595743) (lf 3178801) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399019) (lf 126459138850916) (lf 34638710399019) (lf 34638710399019)) (lf 6376005711) (lf 66527500755045)) (node (node (lf 125905692565667) (lf 3424599) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 1108007568621101254) (lf 61030076833871))) (node (node (node (lf 86321931657363) (lf 16980484285) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 123155503644696) (lf 15906218155) (lf 15906218155)) (lf 55530505183301) (lf 69825364451407)) (node (node (lf 10404224882845128286226) (lf 3326221) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 119859653066816) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 119311039013001) (lf 15772475619)) (node (node (lf 10625756950164884652056) (lf 3522875) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105015911211163) (lf 16040714439) (lf 59930565173323)) (node (node (lf 127004935774371) (lf 3375461) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 123709622493385) (lf 17114718415))))) (node (node (node (node (node (lf 548883) (lf 140203773485263) (lf 548883) (lf 548883)) (node (lf 126455515512999) (lf 3539301) (lf 126455515512999) (lf 126455515512999)) (lf 1144019321196232862) (lf 136903762026649)) (node (node (lf 117110136283283) (lf 210015244632126) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 138548666662936) (lf 15906218149) (lf 15906218149)) (lf 11953940565911115702338) (lf 105785658223678075989245982)) (node (node (lf 102814874558611) (lf 3293455) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447603) (lf 136352327729216) (lf 103916265447603) (lf 103916265447603)) (lf 972891882211819656) (lf 8634112179769926238370)) (node (node (lf 123708011454623) (lf 3309887) (lf 123708011454623) (lf 123708011454623)) (lf 846779546229620890) (lf 53331750395977) (lf 13355938164705535279146))) (node (node (node (lf 630813) (lf 130857723101360) (lf 630813) (lf 630813)) (node (lf 101716705222821) (lf 3162479) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 1558297154224209946)) (node (node (lf 118208171548823) (lf 1148553160883421374) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 139649252048936) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 140202699579551)) (node (node (lf 4093911069) (lf 3522841) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542169) (lf 125358553464916) (lf 35737953542169) (lf 35737953542169)) (lf 129206509461699) (lf 125909316706469)) (node (node (lf 6644129827) (lf 3375433) (lf 6644129827) (lf 6644129827)) (lf 68723839311901) (lf 6107619411) (lf 59930565189709))) (node (node (node (lf 1543675923) (lf 17114783959) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 3506553) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595480224) (lf 16980336797)) (node (node (lf 10330428900450345598984) (lf 17249018081) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783081) (lf 1572928) (lf 106114751783081) (lf 106114751783081)) (lf 127008023060679) (lf 123710025179345)) (node (node (lf 4228128799) (lf 3309863) (lf 4228128799) (lf 4228128799)) (node (lf 106115288604825) (lf 126458467762266) (lf 106115288604825) (lf 106115288604825)) (lf 1679563) (lf 131407143526567)) (node (node (lf 55528894275619) (lf 3342673) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 1761367) (lf 139104127639725))) (node (node (node (lf 1220629) (lf 140754200232120) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 3506559) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 53332690034767)) (node (node (lf 119309428072601) (lf 3514795) (lf 119309428072601) (lf 119309428072601)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (lf 12101532530700077023300) (lf 6778806307)) (node (node (lf 14966579351) (lf 3227955) (lf 14966579351) (lf 14966579351)) (node (lf 32439015923739) (lf 128658296356966) (lf 32439015923739) (lf 32439015923739)) (lf 6375989319) (lf 57731273269289)) (node (node (lf 125906229502117) (lf 3391835) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956063) (lf 1108007568553853078) (lf 69826438291503)))) (node (node (node (node (lf 1597587) (lf 9372022478413690945710) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 3457383) (lf 26940786647049) (lf 26940786647049)) (lf 35738356228129) (lf 136903761928345)) (node (node (lf 117110136348821) (lf 1720444884026638398) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 102265856147496) (lf 3288719403) (lf 3288719403)) (lf 117111747289283) (lf 123710025195679)) (node (node (lf 120407194820755) (lf 3227925) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517816152213) (lf 117661166649416) (lf 99517816152213) (lf 99517816152213)) (lf 58829979623499) (lf 59930162520133)) (node (node (lf 123708011454617) (lf 3522881) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026797) (lf 14027448525) (lf 130307900137643))) (node (node (node (lf 1679517) (lf 811091) (lf 1679517) (lf 1679517)) (node (lf 828759099802173604) (lf 3359091) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197744817) (lf 14967070875)) (node (node (lf 117658348617879) (lf 141304359002305) (lf 117658348617879) (lf 117658348617879)) (node (lf 16040452267) (lf 109963242962996) (lf 16040452267) (lf 16040452267)) (lf 56630151028807) (lf 9371954918371161129118)) (node (node (lf 10537361557) (lf 3277083) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119897) (lf 138552693194836) (lf 66524279119897) (lf 66524279119897)) (lf 1053955576194228418) (lf 125909249589412)) (node (node (lf 12013838499) (lf 3490121) (lf 12013838499) (lf 12013838499)) (lf 95509714830349899919622172) (lf 6107586579) (lf 68726792429645))) (node (node (node (lf 1812127763) (lf 25233924200) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 3375485) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 16980385997)) (node (node (lf 119307280507029) (lf 9482770506747171569856) (lf 119307280507029) (lf 119307280507029)) (node (lf 11879686313) (lf 1785946) (lf 11879686313) (lf 11879686313)) (lf 127008023109831) (lf 141302345490593)) (node (node (lf 6375596059) (lf 3522857) (lf 6375596059) (lf 6375596059)) (node (lf 864792845361676440) (lf 139652607492186) (lf 864792845361676440) (lf 864792845361676440)) (lf 15906513101) (lf 135805189808295)) (node (node (lf 55528894341157) (lf 3391829) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 1540278906820018198) (lf 16980484301))) (node (node (node (lf 29139004497941) (lf 25502392380) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 1245208) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 69825498701911)) (node (node (lf 7969822186296669536392) (lf 3211529) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 837768498751226002) (lf 128655343566906) (lf 837768498751226002) (lf 837768498751226002)) (lf 114912455614661) (lf 7181459523)) (node (node (lf 53328528793625) (lf 3473717) (lf 53328528793625) (lf 53328528793625)) (node (lf 11584825526706189451290) (lf 136355146301546) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14027448519) (lf 66527500509225)) (node (node (lf 1026919682631049378) (lf 3342687) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11732696719620923834398) (lf 119311441764505) (lf 16040943847)))) (node (node (node (node (lf 40134926082057) (lf 17248936145) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 3359083) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238779568160) (lf 9150562459341049888920)) (node (node (lf 954862087519273109) (lf 141304358756543) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3154468903) (lf 117659019165736) (lf 3154468903) (lf 3154468903)) (lf 125907840344261) (lf 140202833862863)) (node (node (lf 981871590655615122) (lf 3162391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 126457259802696) (lf 103915996881045) (lf 103915996881045)) (lf 12175328513094859710530) (lf 59930162274341)) (node (node (lf 1008911880453062808) (lf 3178821) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 33539064504349) (lf 14027432137) (lf 129207851638955))) (node (node (node (lf 647199) (lf 2023651) (lf 647199) (lf 647199)) (node (lf 828759099802157192) (lf 3506547) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115557105825) (lf 15101288661)) (node (node (lf 31337759301653) (lf 17249067233) (lf 31337759301653) (lf 31337759301653)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12027664488512367419458) (lf 53332689952801)) (node (node (lf 12684894365) (lf 3277089) (lf 12684894365) (lf 12684894365)) (node (lf 66524279021593) (lf 125358687682646) (lf 66524279021593) (lf 66524279021593)) (lf 5436448843) (lf 57731273482311)) (node (node (lf 15235080355) (lf 3244363) (lf 15235080355) (lf 15235080355)) (lf 139101174472891) (lf 186922681647172) (lf 15906726117))) (node (node (node (lf 5570256915) (lf 206716307046456) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 3473789) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 1135030266031145164)) (node (node (lf 119309428007063) (lf 3219847) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466419) (lf 1917034) (lf 1466419) (lf 1466419)) (lf 1035945575865450695) (lf 17248821457)) (node (node (lf 10805829787) (lf 3260715) (lf 10805829787) (lf 10805829787)) (node (lf 1116998273120665752) (lf 136354475212896) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1695823) (lf 1108012517094375590)) (node (node (lf 99517145063587) (lf 3539285) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 122610110881943) (lf 9298226494919463764140))) (node (node (node (lf 10182836931263069331474) (lf 17249050861) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686315) (lf 116558433779736) (lf 11879686315) (lf 11879686315)) (lf 55530505150531) (lf 52232909938767)) (node (node (lf 50031738724379) (lf 3244301) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 109964048269376) (lf 29140480991253) (lf 29140480991253)) (lf 114912455614601) (lf 15772459235)) (node (node (lf 53330676293661) (lf 3359035) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399648923) (lf 139654620758136) (lf 103916399648923) (lf 103916399648923)) (lf 14966972619) (lf 61030211084387)) (node (node (lf 1324083581899038754) (lf 3490145) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 140200686117039) (lf 136903762043081) (lf 17114718439)))) (node (node (node (node (lf 11275534473) (lf 15906513073) (lf 11275534473) (lf 11275534473)) (node (lf 101716168335525) (lf 3539307) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 52232909905947)) (node (node (lf 1252017190694215698) (lf 1153061708850118878) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 7449468967) (lf 126455112319016) (lf 7449468967) (lf 7449468967)) (lf 1026932878649893058) (lf 122610245099679)) (node (node (lf 2214830107) (lf 3326231) (lf 2214830107) (lf 2214830107)) (node (lf 846776247694688404) (lf 139651399532616) (lf 846776247694688404) (lf 846776247694688404)) (lf 120410282221763) (lf 13134568224772871192612)) (node (node (lf 6644080675) (lf 3162439) (lf 6644080675) (lf 6644080675)) (lf 35738221977645) (lf 5839167571) (lf 1062978719843958954))) (node (node (node (lf 1695903) (lf 17114800375) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 3408249) (lf 58827831861283) (lf 58827831861283)) (lf 141300197695649) (lf 14698586317)) (node (node (lf 18143619751945) (lf 141304224751809) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416605737) (lf 136351522422836) (lf 35737416605737) (lf 35737416605737)) (lf 118210990497987) (lf 1585320401457250336)) (node (node (lf 1548445) (lf 3178789) (lf 1548445) (lf 1548445)) (node (lf 136902151184565) (lf 138552827412566) (lf 136902151184565) (lf 136902151184565)) (lf 7315529805) (lf 13208364209916567371814)) (node (node (lf 1351717) (lf 3178833) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 14564368581) (lf 139104127639781))) (node (node (node (lf 10403111059) (lf 140754200477912) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 3383707) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97322144410151951708749891) (lf 1135026967093543068)) (node (node (lf 101715094446217) (lf 3350935) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840803) (lf 105565599039546) (lf 3959840803) (lf 3959840803)) (lf 57729796874311) (lf 1859683)) (node (node (lf 10671579287) (lf 3211569) (lf 10671579287) (lf 10671579287)) (node (lf 34638710399003) (lf 128658162139236) (lf 34638710399003) (lf 34638710399003)) (lf 7449747535) (lf 57731273498697)) (node (node (lf 125906229436579) (lf 3473751) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244527) (lf 999917878962077846) (lf 61030076833839))) (node (node (node (lf 99516071190675) (lf 140754468831420) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 125354526933016) (lf 11879686309) (lf 11879686309)) (lf 55531042054213) (lf 69825364451359)) (node (node (lf 10404368998033204142098) (lf 3162383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 123158187999296) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 972891882211819716) (lf 15504007363)) (node (node (lf 106113677910173) (lf 3178813) (lf 106113677910173) (lf 106113677910173)) (lf 102816351084699) (lf 16040845519) (lf 61030076801099)) (node (node (lf 127005338443943) (lf 3391845) (lf 127005338443943) (lf 127005338443943)) (lf 864796144299262110) (lf 136904298930389) (lf 17114718383))))) (node (node (node (node (node (lf 548899) (lf 140203773485231) (lf 548899) (lf 548899)) (node (lf 126455515504802) (lf 3359079) (lf 126455515504802) (lf 126455515504802)) (lf 1581121) (lf 136904298930377)) (node (node (lf 99516339658901) (lf 210015244501054) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 139648178307096) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 123710025195735)) (node (node (lf 120407060603027) (lf 3326223) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973740197) (lf 138551351017536) (lf 101716973740197) (lf 101716973740197)) (lf 972891882211803272) (lf 1876069)) (node (node (lf 106113677893785) (lf 3350935) (lf 106113677893785) (lf 106113677893785)) (lf 855786745484361882) (lf 1513254010252525640) (lf 13355929156955920744490))) (node (node (node (lf 630829) (lf 1153052362329948336) (lf 630829) (lf 630829)) (node (lf 97318121808009) (lf 3285391) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389089) (lf 1558295504352788506)) (node (node (lf 118208171532435) (lf 141304359002361) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040468655) (lf 1474612) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 9371954918371161194702)) (node (node (lf 4093878293) (lf 3162395) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023605) (lf 126458065109076) (lf 66524816023605) (lf 66524816023605)) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 87650737709102135901454371) (lf 3408201) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810925) (lf 5839151171) (lf 59930565189677))) (node (node (node (lf 1812111379) (lf 16577781975) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 3539321) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 15101239501)) (node (node (lf 10330428900450345582600) (lf 17249018049) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702697) (lf 1638472) (lf 11879702697) (lf 11879702697)) (lf 118211393151171) (lf 123710025179297)) (node (node (lf 6375612447) (lf 3408169) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184553) (lf 128657491050586) (lf 136902151184553) (lf 136902151184553)) (lf 15906480331) (lf 135805726941383)) (node (node (lf 29140078370853) (lf 3162451) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 52232641470535) (lf 16980484325))) (node (node (node (lf 29138736029715) (lf 2072701) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 3539327) (lf 7315234859) (lf 7315234859)) (lf 15235342531) (lf 69825498701915)) (node (node (lf 6789122479188201341064) (lf 3547567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (lf 12101532526851584983048) (lf 7181492323)) (node (node (lf 14966841503) (lf 3375413) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455804051498) (lf 136354877866086) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 7449731143) (lf 66527500738633)) (node (node (lf 810742502202319010) (lf 3440987) (lf 810742502202319010) (lf 810742502202319010)) (lf 69823216705583) (lf 123709622509781) (lf 13503516619794991923246)))) (node (node (node (node (lf 1597603) (lf 17248936173) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 3506535) (lf 57727649128485) (lf 57727649128485)) (lf 35738222010401) (lf 9150593986187843240136)) (node (node (lf 810733705035423890) (lf 141304358953183) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719399) (lf 105564391079976) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 123710025162959)) (node (node (lf 120409073901723) (lf 3277077) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447589) (lf 119860189937736) (lf 103916265447589) (lf 103916265447589)) (lf 58829979639883) (lf 55531981545509)) (node (node (lf 864779649745649816) (lf 3547567) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738222026781) (lf 14027448521) (lf 131407411962059))) (node (node (node (lf 1679533) (lf 811059) (lf 1679533) (lf 1679533)) (node (lf 792726454291169416) (lf 3391859) (lf 792726454291169416) (lf 792726454291169416)) (lf 141300197744801) (lf 14698504347)) (node (node (lf 117658348609682) (lf 17249067257) (lf 117658348609682) (lf 117658348609682)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 9371954918370892693662)) (node (node (lf 12684861595) (lf 3490077) (lf 12684861595) (lf 12684861595)) (node (lf 35737953443865) (lf 139652204838996) (lf 35737953443865) (lf 35737953443865)) (lf 1053962173398221003) (lf 1062975421309026468)) (node (node (lf 15235063971) (lf 3539273) (lf 15235063971) (lf 15235063971)) (lf 106115557187765) (lf 102157552558725185994768402) (lf 68726792429613))) (node (node (node (lf 3422740499) (lf 206716307046456) (lf 3422740499) (lf 3422740499)) (node (lf 129205167038635) (lf 3391869) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 16980385949)) (node (node (lf 101715631349911) (lf 3162371) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953460909) (lf 1835104) (lf 12953460909) (lf 12953460909)) (lf 963883583378350274) (lf 15101272273)) (node (node (lf 4228112407) (lf 3162411) (lf 4228112407) (lf 4228112407)) (node (lf 1116998273120764072) (lf 125359358771296) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1679557) (lf 1108016365720846534)) (node (node (lf 10773132750418941878306) (lf 3424597) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 7084401006900703232156) (lf 1540282755446259734) (lf 16980484269))) (node (node (node (lf 46731190542357) (lf 208915598770236) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009381) (lf 102264782405656) (lf 4094009381) (lf 4094009381)) (lf 46734143692867) (lf 53332690001951)) (node (node (lf 7969822190145161576584) (lf 3227913) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (lf 119310502125765) (lf 7181459491)) (node (node (lf 53330676293663) (lf 3506485) (lf 53330676293663) (lf 53330676293663)) (node (lf 11584834533905444192282) (lf 138554169589866) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14966989007) (lf 13282196222757368004680)) (node (node (lf 1368103) (lf 3375457) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 123709622509769) (lf 17114718443)))) (node (node (node (node (lf 145138219417609) (lf 17248936113) (lf 145138219417609) (lf 145138219417609)) (node (lf 89464347826477860678582280) (lf 3391851) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779502624) (lf 9150593986187843141784)) (node (node (lf 1237015) (lf 140204310388927) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 119858042454056) (lf 4228243499) (lf 4228243499)) (lf 125908377215173) (lf 140202833862815)) (node (node (lf 981886983952629915) (lf 3211543) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571364) (lf 128656283091016) (lf 846777897163571364) (lf 846777897163571364)) (lf 12175328519692063703115) (lf 13134568226422340206660)) (node (node (lf 1335331) (lf 3195205) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 15101206733) (lf 1071986469458690250))) (node (node (node (lf 647215) (lf 2023603) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 3539315) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 15101288653)) (node (node (lf 18143619768329) (lf 17249067201) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 12027736546106405347394) (lf 193520556818512)) (node (node (lf 1319069) (lf 3293473) (lf 1319069) (lf 1319069)) (node (lf 11511056563710483300376) (lf 126458199326806) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 5167996997) (lf 61029942616135)) (node (node (lf 12013887651) (lf 3260747) (lf 12013887651) (lf 12013887651)) (lf 103916399665325) (lf 186922681647124) (lf 16980484331))) (node (node (node (lf 10134659219) (lf 141303956299961) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 3506557) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 1008926177527169180)) (node (node (lf 88520954912905) (lf 3227907) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 2031736) (lf 3959857203) (lf 3959857203)) (lf 1035945575865442498) (lf 15101206689)) (node (node (lf 10805829783) (lf 3309867) (lf 10805829783) (lf 10805829783)) (node (lf 1531963) (lf 138553498501216) (lf 1531963) (lf 1531963)) (lf 5436465227) (lf 1108016365720617126)) (node (node (lf 125905424130211) (lf 3359063) (lf 125905424130211) (lf 125905424130211)) (lf 9298010295745849426076) (lf 135804250415255) (lf 1957999))) (node (node (node (lf 10182981046451145187346) (lf 141304224653501) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11611234469) (lf 117657945423896) (lf 11611234469) (lf 11611234469)) (lf 55531042021443) (lf 69825364451415)) (node (node (lf 50031738740763) (lf 3260685) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286613) (lf 116561118134336) (lf 33538930286613) (lf 33538930286613)) (lf 119311039013061) (lf 15369789635)) (node (node (lf 53330676293657) (lf 3391803) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911276715) (lf 139654889193596) (lf 105015911276715) (lf 105015911276715)) (lf 16040714443) (lf 61030211084363)) (node (node (lf 1324114368627269666) (lf 3514795) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 140200686117023) (lf 119311441666201) (lf 16040911055)))) (node (node (node (node (lf 13423018121) (lf 17248690353) (lf 13423018121) (lf 13423018121)) (node (lf 92919941079177) (lf 3178861) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421873) (lf 52232909840411)) (node (node (lf 1252047977422446610) (lf 1153061708850118846) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 7449600047) (lf 128654135607336) (lf 7449600047) (lf 7449600047)) (lf 1026937276696404162) (lf 140202699612367)) (node (node (lf 1946378261) (lf 3408153) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 117661971955796) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206375243971) (lf 13134568226422339960868)) (node (node (lf 2886000675) (lf 3211591) (lf 2886000675) (lf 2886000675)) (lf 35738221977629) (lf 6107603027) (lf 1071985919098699946))) (node (node (node (lf 1695919) (lf 16712130791) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 3424633) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7121298999747529801888) (lf 16980336853)) (node (node (lf 31338296188949) (lf 17249050849) (lf 31338296188949) (lf 31338296188949)) (node (lf 1369121227842879528) (lf 138550545711156) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 127007083520195) (lf 193520556703776)) (node (node (lf 1302559) (lf 3195173) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 139652339056726) (lf 101716973658265) (lf 101716973658265)) (lf 7315497029) (lf 13208337187768711561254)) (node (node (lf 29139809902627) (lf 3211601) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 14564368533) (lf 130307900350669))) (node (node (node (lf 12013723795) (lf 140754200477880) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064422562) (lf 3408255) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 1135030265628426396)) (node (node (lf 119307280490633) (lf 3416479) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959840787) (lf 109963645616186) (lf 3959840787) (lf 3959840787)) (lf 44535120453641) (lf 6913040483)) (node (node (lf 12819095707) (lf 3244337) (lf 12819095707) (lf 12819095707)) (node (lf 33539064487963) (lf 136354743648356) (lf 33539064487963) (lf 33539064487963)) (lf 5302214727) (lf 57731273498665)) (node (node (lf 99517413531813) (lf 3490135) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 1108007568621101206) (lf 69826438324303))) (node (node (node (lf 117108257235091) (lf 2089087) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 126454038577176) (lf 12685025453) (lf 12685025453)) (lf 55531042086981) (lf 69825364418639)) (node (node (lf 87421711769747) (lf 3211535) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 125357211287616) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7969930299079227113608) (lf 15504007331)) (node (node (lf 123705863954589) (lf 3277117) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844221098) (lf 8781650092566125297862) (lf 61030076801067)) (node (node (lf 127005338427555) (lf 3424613) (lf 127005338427555) (lf 127005338427555)) (lf 1144019871287689390) (lf 123709622493337) (lf 140203773485287))))) (node (node (node (node (node (lf 141841429446674) (lf 140203773452495) (lf 141841429446674) (lf 141841429446674)) (node (lf 1384489) (lf 3408231) (lf 1384489) (lf 1384489)) (lf 35738356260921) (lf 123709622395033)) (node (node (lf 117108525703317) (lf 1720444884026638398) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 98967321215016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111478853827) (lf 123710025195727)) (node (node (lf 120409073885339) (lf 3178773) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973740181) (lf 139650862661696) (lf 101716973740181) (lf 101716973740181)) (lf 1663051) (lf 59930430972003)) (node (node (lf 123705863938201) (lf 3408193) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 1513262256791076940) (lf 13355938164155175485482))) (node (node (node (lf 147339658756124) (lf 140753461969072) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222793) (lf 3309935) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744825) (lf 12765570287405265141786)) (node (node (lf 86871620378770) (lf 17249067261) (lf 86871620378770) (lf 86871620378770)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 8265145767599913156766)) (node (node (lf 10478020867438799962132) (lf 3195163) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 31339638497305) (lf 128657088397396) (lf 31339638497305) (lf 31339638497305)) (lf 129207314768067) (lf 129757741859012)) (node (node (lf 11208532131) (lf 3424585) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 5839151123) (lf 68726792478797))) (node (node (node (lf 3422724115) (lf 1144050661371723990) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 3187075) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 16980386005)) (node (node (lf 88520954929301) (lf 141303956119745) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953460911) (lf 1736788) (lf 12953460911) (lf 12953460911)) (lf 127007486173379) (lf 141302345490641)) (node (node (lf 2080595991) (lf 3424553) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184537) (lf 136354072559706) (lf 136902151184537) (lf 136902151184537)) (lf 14027432133) (lf 135805726941351)) (node (node (lf 55528357437477) (lf 3277139) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 1540282755446358086) (lf 15906676941))) (node (node (node (lf 46730922074131) (lf 25502392428) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 92369177608216) (lf 3288703013) (lf 3288703013)) (lf 15235375299) (lf 53332690034719)) (node (node (lf 7969714099905612644488) (lf 3383707) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (lf 12101532530700077023240) (lf 6913024067)) (node (node (lf 8191210140627843104918) (lf 3391797) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455804051482) (lf 138553901154406) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 7449862223) (lf 66527500738601)) (node (node (lf 1026915284316102818) (lf 3490139) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823216705567) (lf 119311441764553) (lf 13503584176538449985582)))) (node (node (node (node (lf 13020446866) (lf 16040960209) (lf 13020446866) (lf 13020446866)) (node (lf 89462576903014139050622984) (lf 3178857) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738221944865) (lf 8265118743802991411352)) (node (node (lf 954848893111279762) (lf 141304358953151) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228259887) (lf 109962437656616) (lf 4228259887) (lf 4228259887)) (lf 125908377182403) (lf 140202833862871)) (node (node (lf 120409073868947) (lf 3293461) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 123158724870216) (lf 103916265447573) (lf 103916265447573)) (lf 58829979607107) (lf 59930430971973)) (node (node (lf 1008894837821505688) (lf 3391811) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311931) (lf 15101206735) (lf 131407411962027))) (node (node (node (lf 13691617436) (lf 679987) (lf 13691617436) (lf 13691617436)) (node (lf 828755251310133384) (lf 3424627) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115557171377) (lf 122610245001371)) (node (node (lf 1253401) (lf 141304358969569) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 9371950412022486253726)) (node (node (lf 1286299) (lf 3178785) (lf 1286299) (lf 1286299)) (node (lf 66524816023593) (lf 119861129461846) (lf 66524816023593) (lf 66524816023593)) (lf 1053962173263995074) (lf 129757741613220)) (node (node (lf 11476983971) (lf 3162443) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 1744981) (lf 13429720636300764741676))) (node (node (node (lf 5570224147) (lf 25233924152) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 3416479) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 16980287693)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953460905) (lf 1867876) (lf 12953460905) (lf 12953460905)) (lf 1035941177416278210) (lf 17248821465)) (node (node (lf 6375596055) (lf 3195179) (lf 6375596055) (lf 6375596055)) (node (lf 1116998273120764056) (lf 126458870415456) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 15906480325) (lf 1108016365720846502)) (node (node (lf 10773348927599370608674) (lf 3473749) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 9298023808194401697964) (lf 12617996332616565440534) (lf 139104127590605))) (node (node (node (lf 46732801155093) (lf 208915598770236) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 105563317338136) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 69825498701903)) (node (node (lf 7969822190145161560200) (lf 3178765) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 138550948364346) (lf 33538661834789) (lf 33538661834789)) (lf 110514274869385) (lf 106993846205060452603936802)) (node (node (lf 35736342732825) (lf 3522869) (lf 35736342732825) (lf 35736342732825)) (node (lf 105016045559979) (lf 139653681234026) (lf 105016045559979) (lf 105016045559979)) (lf 16040730831) (lf 13282196222757367775272)) (node (node (lf 56627600613411) (lf 3408225) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 136904298930391) (lf 16040943823)))) (node (node (node (node (lf 145140366901257) (lf 17248919761) (lf 145140366901257) (lf 145140366901257)) (node (lf 89464347826477860678565896) (lf 3441003) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238511067168) (lf 9150593986187708924056)) (node (node (lf 47830433718291) (lf 140204310257855) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468971) (lf 123156577386536) (lf 7449468971) (lf 7449468971)) (lf 125908377247941) (lf 122610245099727)) (node (node (lf 981886983818403986) (lf 3227927) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163571348) (lf 136352864600136) (lf 846777897163571348) (lf 846777897163571348)) (lf 120410416455883) (lf 13134568226422340206628)) (node (node (lf 2617548835) (lf 3227973) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 15101206729) (lf 1071986469458690218))) (node (node (node (lf 148439304618014) (lf 1859763) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831877675) (lf 3252619) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728417) (lf 16980386011)) (node (node (lf 31338296188951) (lf 141304358772929) (lf 31338296188951) (lf 31338296188951)) (node (lf 26941189365801) (lf 126455917625396) (lf 26941189365801) (lf 26941189365801)) (lf 12027736550504854511682) (lf 193520556818464)) (node (node (lf 12684861589) (lf 3359011) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703145) (lf 128657222615126) (lf 106115288703145) (lf 106115288703145)) (lf 7315497035) (lf 61029808365639)) (node (node (lf 15235113123) (lf 3293515) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 1531270608053633044) (lf 15906726093))) (node (node (node (lf 10403094675) (lf 136905775325369) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 3539325) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 1135030266031145116)) (node (node (lf 101715631349909) (lf 3260675) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 2064508) (lf 3557187619) (lf 3557187619)) (lf 1646665) (lf 123709622460577)) (node (node (lf 12819112095) (lf 3522861) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399027) (lf 139653010145376) (lf 34638710399027) (lf 34638710399027)) (lf 5436465223) (lf 9076870067985174806694)) (node (node (lf 99517413499043) (lf 3408215) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 122609976533143) (lf 69826438324327))) (node (node (node (lf 10182981059645553156114) (lf 17249050813) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12684992683) (lf 119856968712216) (lf 12684992683) (lf 12684992683)) (lf 46734412161093) (lf 52232909938719)) (node (node (lf 50031738707987) (lf 3293453) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 117660629778496) (lf 33538661720085) (lf 33538661720085)) (lf 114912455598217) (lf 15369789603)) (node (node (lf 10625612834976808796184) (lf 3440955) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105015911276699) (lf 14966972615) (lf 61030211084331)) (node (node (lf 96218610196643) (lf 3228003) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 136903762043033) (lf 16040911023)))) (node (node (node (node (lf 13423149193) (lf 140753462198480) (lf 13423149193) (lf 13423149193)) (node (lf 101716705222823) (lf 3309933) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421857) (lf 1558297154224275530)) (node (node (lf 87421443301523) (lf 1153061708849987774) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 136350717116456) (lf 11879702699) (lf 11879702699)) (lf 1026937276964839618) (lf 140202699612319)) (node (node (lf 4093878299) (lf 3424537) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 119860995244116) (lf 1515577) (lf 1515577)) (lf 129207314784459) (lf 130307497681093)) (node (node (lf 3422871587) (lf 3227975) (lf 3422871587) (lf 3422871587)) (lf 68723839311925) (lf 5704933443) (lf 1941613))) (node (node (node (lf 13825851550) (lf 16712130775) (lf 13825851550) (lf 13825851550)) (node (lf 10994736874783114616866) (lf 3449251) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545776) (lf 14698586269)) (node (node (lf 10330428900450345598996) (lf 17249050817) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1369129474381430828) (lf 139650057355316) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 118211393167559) (lf 15101321425)) (node (node (lf 2214846491) (lf 3211559) (lf 2214846491) (lf 2214846491)) (node (lf 136901614280873) (lf 123159932829786) (lf 136901614280873) (lf 136901614280873)) (lf 14027432139) (lf 13208364209916567142438)) (node (node (lf 55528088969251) (lf 3244369) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138605) (lf 14295802005) (lf 130307900350637))) (node (node (node (lf 12013756563) (lf 1153058410315055288) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 3441023) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 1826911)) (node (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (node (lf 11289668610479358230546) (lf 116560715481146) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 57729796874309) (lf 7181475939)) (node (node (lf 14966579355) (lf 3260721) (lf 14966579355) (lf 14966579355)) (node (lf 34638576115755) (lf 138553766936676) (lf 34638576115755) (lf 34638576115755)) (lf 6375989323) (lf 66527500755017)) (node (node (lf 125905692598437) (lf 3539287) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 1108004270018969750) (lf 69826438324271))) (node (node (node (lf 99516339626131) (lf 69826438225983) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 128653061865496) (lf 15906250925) (lf 15906250925)) (lf 11953868503918762827842) (lf 69825364418591)) (node (node (lf 102815008792731) (lf 3244303) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 126456722931776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 936859236700815496) (lf 15772442819)) (node (node (lf 106113677910169) (lf 3162431) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844221082) (lf 1712209) (lf 13355938164705535475786)) (node (node (lf 95668787273890) (lf 3457381) (lf 95668787273890) (lf 95668787273890)) (lf 1144019871287689374) (lf 136903762026697) (lf 131407411994831))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x165467c4d9f80ba029a63dc3c718f536762a585470e4d366e3fb81fd0e9d36663258caf10f6193463d4d978a8614a26a4c4cb1a9136562a8802f0c9a1f4a6c9c54d09313646422800d0992363e3a68d8d8ea61fdc0ff4d8b8be618145984d898a9a127a6c3c7f7104d361658d876916c1360e6bc8d818fa22f1a6bfc6f10e5535f66bc8d7b8f9a2f1a6bcc87b078a2f1a6bbcb3d0bd22cb26bacd7316261da454d4d738eb61d745474d7182aa05842214bc78c862f1a6b7c5750ad2209a6b6c7f90b1a209a6b5c343031603b26b4c6070db1359e1e183169acb13043a64c0d8fee30326b1c13519a53586167843e9abf12243954d5d864a213a6adcbef109535664148d57854a207a6aac2c90465354e51d884a9aa3074c6a7c1f7045d353652f8ccf1095352e51489a89a931fd43a64d478f3e1c9a6a2c6610d6d350e6368a3a9a832744471c84d11c6290a69fc281005d34f61a0885e9a770d0442e49d598da16e2473c8e713aa171a69cc8671a6f31845254d358fda300252cc8e714b233ba699c39f10d534c63358cef1a5f311c2e349d9947e2762696cbdb0b8d34ae52d89d49a5330ac4fc4981806e0fa44808a251301349e3d988331a4b07843944d238f9a0f2443d4d1187960f246884d21895a1ce268fc6f31071347608780609a37078468cc6f31a2f1ecc3944d159226291c4974cdb8ab2336a689c337191934463e5802e9a1f0b841d683149a1b0cdc167843c920b27ac46dc03711b62412685c8370f2d272e4e58a4f13dd342622e84ce9a0f1f844404d05821e0e12681c7c7005d252e472894a928f28fc4a34d0199ee21aa67fcc75184d33f624a872699f71f2c4144cf98f8e20a2669c7cb19a533de5c8896899eb2e444e64cf38dba1ce2678c6dd0e7933be3358884928b27ec4a24ced8af2209a675c6a119d3201c44d4ce789861d32672cc6113d9320e44e8c83113d338e156803e99c3237c4f84bc99792296266fc967130d337633786bb19b7156c4404cd98676217a4b3ca4f12cd335e3af885099ab26944fdca4f13f5334e3e6802e924327d44904cd1907e306a3a0c7d70e81333e46f8a3c924b291c4924ccd947a28fc4c44ccb82ca1002664c8850ace220a663c68f113d3316170837e998700dc07d88fd124f29244934cc18b8e15944404cbf91ce29644424cbd859e111265dc3b906fd32e62c78824996f125c0174cb58b3616da4a4c38f10d523864708948996720c44b28a5b145532c634b85250c6132be3e8802e9927210c6494cad868a2172655c7f3113932a64358ca7947632965278a4c91bb2374526886a994720fc2f788c710b532866308964993f17a44304c9d8676217264dc5f310b532661f88ba0992f19944424c958bda165c36c4c938bca1a3c2ee4c918d36178a647c3b910f53236167844699171f543a74c8987120d924b7c8e512dd321e1678230990b17bc6194c838d4632063fd803e98ff259c46e8c7d9476213a63dc3c5005d31e651d8a4f12ce0bf263bc8e313a131d62db89ff93fe28a44e74c7385fa31c64e88c6f93ea25b2636ca4f139531ae19f886098d32f7c4b54c67866e31960f0822a98c728e4630ca5b14b1317e39c8c5d985628e262dc8370629316634c85e298af12ac39c4c55935228a45204c5394b2239c628ca39109d250651b894092e7239c4b94c4f898630e24d5c8e3135531363dd887a989712c42e385670e7131262e3888b188f276451f8a5e988b0cec621c8c510b931062618752987f23fc4cfca37133d30f637288309877168c33984b10b8d30e62f385de986f239c51c8850986b21445f6cbed12cd30ce461885a986322ac1e1887a985f24ac4a9ca2512a530b616a839505f130ae52d8a04985315340174c2788f61c62612c6dd0e2d308e18d8c218782307e1df802e983b16744184c1b8bd2177260cc9af148e264a60bc72b0e52153c3e4802e982b1cac394854f0931304e2bc8c02982320242bc803e981f09543ce4c0d8fea00fa605c7eb0f39302641e8838980f1b7c3d0877e980b1b7c3d08b9f0efe292c509ca5b1425300e158803e980320ec456889a97ff1b7c3c34bfd97ee228a5fdc8a711412fe6122838097ef0fe41fb803e97eb229c44f4bf3914e2fc63fc889a97df27ec5f6ca4f1475282e5148a0a972f2e5c0034beb80c616d25f4c05d10712f9e42183f90d46228a5f2c19302cd2f8e453889c97c304ec1bf4bdf91c227fa5eec47b0b652f6e5e489d497b315443ca4bd78f6a1e525eac69f17a71a7401f4bd190821be441c4bcf90661e525e6c8d1000d2f2e46e89cb0b692f2647389c8974f001c0e58ba6978f19040174bc5877a0eec0174bc387062f061738bbf85d2003a5dec7970f3a0a145ddc545005d2ee6453887a976f1fb43cb4bb5900600fa5d9c8fd1763009c5d7c8d311e123364668006975b1bfc293879a975701c45d4c007174f009c4668a4711dd2e8e5d188fa974b26bc5d1ca4713751f063e187c1005d2e8617083ad06fd2e7e1cf8868973b130c2ec4b9b88f62c3a5ccc52108d12e5e01b88d1149223f25cac8fd006d2e4e4338b9191be29425c7ca2b14b628e25c6c46108be1e525c5c1f90ea52e2604485c0970f12545c2c1e10e552e065c08b7897070c945614b8196f607845bfcac316fb0cbc5444b7b863e0c545bccac3064a2a925bbc12b005d) (ReplayFast.packedGroup 6 0x3cf60dd82f89c5720fc7154f3b907e218279cc4890e4d3cde0f08d0e9e6b12ec2ec4f338d32228a798c1530252063a797c1831e5b04340b34f2b8b462c7a794c8c90b2e209a793c4930e4d3c961c2837d025a2ef2681c7c91a05266e523899a9e47220c790c3df1585306e31e86b70cc22ac21ffc16102ca306a1fec3ff00720ff278fc75f095a212c70585cc9e3b29444f88eb710d53c6e33f88849e3320b475988829e2f13342b5857910453c5615582589e271944327802e9e23192c326802e9e1f19947084f0d8cd21aec2ab85c69e1700ac01683cc9e131d644268c5d0e793bee18c8315026e023a772caeb071e2c026d7c54b0b31320e36e8dae860720fc77d88ad190622b464d883f1df60c0c3fd82a31cee1a3c7724f07945a20c2782c4d90d690c0e41f8efb060600fa781c1d50e513bae42e8e9b867e2a9266acecb183b11ec5624303915a20fc3518161183634d477d8bf71dd63c0c64d8e9b0bba178c2fb84a3099e119441c82d3183a2ee4181885c983b1e7c3e2885d067e2b3c7698d75183a2b1c5628a6b08f6004c38a8cd509c930766ba8c1c9dd720fc77d88ad0d32227c44d8d350ff600fc0ae81610c62178c3208eea9e0720fc77d88ad0fe63a9474a889d0d46174467187549e033b6c77fc7fb1dfb0fdc44e4efb8d422fca77cc2c50ff6209a77bc74d0eaa1bf477ac2ad03fd3bce35186a1007d3bc641f885a9ddf2be457a8bdd15e53bb656f8add15c62f762ce8bdc993720fc64d4eeb88c614aa774c1c908f63b2a773c3f5007d3b9641088270f961662771c2d515813b861908ac2983b3b4c5478a95152211ec60e871517be28c276fc5490b313b761f9803e9db700fc5fb86a3113d31a60e48c691c613b660b085e29daf20ec4218b389d373a6c2f14ed58016003474c4ed38dba1b7c5b14945928a084a47dca4711f531a663482f89da3117c2954d298e7234a438a4e15906238542e34a23948e288a767c0370136240451289189d9b0b5417c4ecb8b6627fc38c4ec9914a20ec44d4ec7907622b442d4ec58f42219a761c1ed0e793b0667a85b2939b28fc4e6437b86f620e275fc7fd113527f651f89fc923f28fc48f4eb39d66298275ec8c51d293aee4628cd89d731e4c31849a7947e269a753c5e71d4d3ade09186b69d6b020c18b4c5f9bce1b7462f4eb394161ce26f8c00b00b637c2758c05f02213abe422800b0992029c2f14ead8faa1e5a755c34308793aa60ba86bc9d4f21145ce4ea5914e3a8e3f98e6a9d4312b474fc5c70e7230de50589da940b30dc5024e9d98c6220274dc4cf001600342328e9985d620e274bcd4d11013a5641e885a9d2707e43a74e91994e2132747c387195126a651489a909c93a363ea88829d170b8468f4e898b4636da743c4a30b8d3a164258e839a8616ca740c8430bb139fe17288389cfb14a43cd4c6f8de22e124e8c9d118de0bea73dc46b0b6539e61ef88829cef210c44d4e75949e08d44ba83649ce71b7c38b48ff91fe00da738c4ad0b9539be62f884a9cdb329c4254e6b9082226a734c4db0d69399e3e28bb89ccb1f544124e6387b210f2730cce50d6d28f60ba86b7147a214a4f9c9f513e5397e005810f1be1397672986b69cb71e7c3944e59872a21aa72bc75f1095395646f88669ca734ac4f64e518faa1e7c4124e4f811203ba726cd3710d5392e4338e499a6e2202723c6b71c8b21ac721cca513dd390637287389c7f0f6444e4e3d80c638d271dc083063538e620486b69c6f0d3404483529c6b11ac2e04e339c2e20e2718c1c918491e3e3c783849c5f17dc69e4c3f987e00da716c4c30be6140a715c5f310c138a60ba86b69c4f01bc17e4e2594be282651f8a089c47072417c8c69184d38865318c770b65387e0378db310a1387637c87949c370cc442748e78946239a70cc0df01a6018270bc00900161c0a70ac9d7149e28b2709c59b095a2f6e23d85c717b616ca708c33102ea338642786b7147b338451e4e0f870e21aa696cd2d1bf938361998e089c1734ac51c4e098ed62142471c8e313b9381e3ea88229c0b166c2d94e03835a20e2700c7d51135356e3b28d5b184d37fe19f885c9bfb166c2da4dfb82d61aea6fcca3b10a137de6ad87169beb2fbc38b4df38eb22e3e4188b8f10a137c6295863098b3210c62c4def98fe0c026f6ca651317104c472c8e5131537ae3eb87389bd319ac4404b91972227f26f3c759109537963eb873a9bc71d9c4254de188f21c526efc46f094a13926eec5a51199376e3d088689bb3167c2d08ba89baf1b7c3d1847d0e29375645c885c9ba70e1c18a4bcd800e24fc468ca4911a1234e4698475179937460b98bb3976600da6e7c7870f0214dc2884dcd8f422e7a6e5c06b05f532d60378cb49b930c9416a838905f1371e3cf8c2491df23bc0134dc58656213a6e1c39f064a370646f886a97272e4c51e4dbf8b3636f603785b49b771d9423d8714919f31d438a48cd919e23326dcc3d9070e110a6dbc4ad0b8d36ce6d98a429b6b29546d9cc770b69237e52888df147a213a6d8c06f05f536be23d871513fe16ca6d6c0370fca240c4f48a269b5708dc11d86210c3e03cc07b850f0a162ea26d4cc690e2d26be52389ae87a3117c2a0849e879f0f4401483ce9b4f22fc6d2864f18f5369643d8da38ca2334a6d0c6dd0dbe2d943f58b6a99f3)) (q (ReplayFast.packedGroup 6 0x2d343308b32a0431b7436f90210cc22d3c3fe8b50a0432cdc3fe8b34a0272d04597859b113e271442086dd1685401e56a8feb200a401c5728adf15162b9c5538ae315c21d9c2ce884b1d2e28ec51c8a4318da26446958c6113e637f4310861f0b92221435a807100d2404a803cfeb200a401a80fca79202e29da7f5d00516e62d845518af1167a3fac5968b4b157e07242d1884b06520b5451d8e8518da259c4c889c508fa11d42da82f90c421b8c022811d203b0e445d4501b919a03d480cc92f02ed405e2ce86b50d6e336c47a893302ee046c09086210b6a40564e689e499430f7c5158ca11109404e0a380f90aaa0a74808c927172924261948aad15662ad455887670b3a212c74b8a3b1472290c63689911a5631844f98621110a03d41f28aad15662ac4557859d0b8e16d435b86210b921594090804501622e544848072a01f168c2e4500da01a0cbc1928a86a01b2a341948aa8a00f401c52f8ccf2017213c804ca8906522a92803c885158e2b245448aa5159e2b2c2cd832905aa07244278a3b12ce264417c835b0c4128ae1c48a2aa00b40148038b3f0cea2cc2803c6650cd62cba802cb57167a19845a55003848e1e62800c5c108ba177a7ffc56d0aee140a7fec00f08ca177a7fdc38f08213fe612a8f249fef13d44114ff5994e376a7f9c08b07820c5a7f8ca89066629aa7f7cad30f422b3a7f6c3330026085a7f5cb610ece2a8a7f4c159031d3f9e681802f092e1cb27f2c1fd0ead3f8e12a8f830f2d3f867c187949fbf00f42b98fdd8f3a27d412b4fdb8ece28f27ecc16301553f5e2bb84d49bcb1b946f24fd595823f4e79088849f9f3f3c7e8cb6f0f422d827e7cb6f1f962d827e6ced30f421c527e5c6df0e293f2601c86ac9f8f1c04354c2e310711a96354803b0d493f1637f88389e0f058c0564d998df61d326c8c2e3107206b418a4c69862e0c7417181e694b72a241968a6a949f2b3c51a8aa494931964523c1390b8128ce31d8a32947f09cc3cb4a37811203a2518c00905ca28c24f3c1a913cd28d60e48c2c946718a431f89f5005d28c60418a2f86320c5c14081e694570b541908a2983920be2512c52708d127de2ff886093eb1e5413c879c93d305d4196841893cf09d40f249e3971a1bcc24b85290f2927860e38c2493bb1d7463449c78df636424c2c8c11b31009e4c28026800f2614003491b930a246a488c985122100de4f48036936f27a44db493593d224d2487c9e9121d23d651288f491b3289446c48d7944a235a4e0ca25138126d651289b492bf28944af46ef946e1bba16fca3705bd235651b88d4922f28dc48b490b946e242a476ca3711d926c652489b0929f29244a7493d949224f2484ca491211240e523890292ff291c4bf494d948e2532489ca47122524e651f8938938b293c783445b949e116a4c8ca4f13c525d65278974926f296c49b48f994b623e24c6ca5b13c109c64c6827092f326344bc4923931a248a480c9f51201049e4fa8126931f27d44f3496393ea27720d2ca29034920c651a883092af28cc4184939945e20c249bca2b106124b651888308ddf27dc37745ad938e16b2481c9c50b59116e4c7845a9203264422d42df92c60b7a138c95704e1069649c81a491f324dc0d24127925a049a01bc903006d23d64808036804f23e401348f391e6009a46cc8f5004d001e46c800691af235c00348d591aa001a607c701181d388e3b48e229a531b746944c838eb6320a7e1c84f16a538ce02f8e329c3f0cac70f4fc1917e35f2784c6dd1e113e2e3798f8a8e831b943a04f5b86923d6a655c84119553d361a48f4c99770b8465d4e318eba38c26cdc6fd1b35302e37c8c0a9eaf09d47ab43ff907e0ffa7dfc8bb1eb93ef619d8d0e9e6f0cdc79b4c4f908a313a768c5411da13eee0e981dd04b13ee60ba832308253ede09d865d1f6b00b41eb4fab917e3eaa7d9c01901d93ec600e82311f5f08cc61ec1a7040928b65278a2d18793eb63da887a9f570ecc6b184469f5314943ca4fa7830a111a7d2c57b0ada209a7d1c8210ade20a2672cce50d7528665148a189f43130c2f684fa9f3f3e244274f9d843a13fa7cdc8df1bb53e6600c80ee9a9321146a44f97907a32b2673c84519cd3e566298de892d328fc4b44f93908a20e250aca4f14293e4609484409f1f210444e48fd90762272478cf770fba00dc47e8a4911e2219c3d487a7004d3e36249872e9f171ef43ca85410e4d3e265268a3a9f0f057c1bf4f858b462c726b1cd6310f53e0e3db87b9005d3e06126837c91f723ec01b4f7f8a321e527bec27904b1331e4218cc69c8312b47204f7b8afe1aea7bcc1690d793dde1d3886a9eeb19c44424f7380d60e9c17d4f3d9e7a1cba7b8c1a906f923de01389e911ed3dbe33a8f6d8b46171a7b5c6d71051152e410854b104d3da615a82329ecf20ec42e4f6582b211127b1cca513ad3d860c484429ebf1b7459148d191a2001a5d7c027175e256a685cd0b06f9265e51b8996932b26f452489949ebb0ecc43d4f5b8c16218a7acc057025602427abc1a903d53d5600c80e49ea706c40d7837c9ea320dc37986f704b20df27a7c7d509461d327a6c0190c1603b2526ca4f149a21a27a5c60b10c13d261c082e704b13d1e3eb88809e8b16145d1cba3006d3a5e3328e969e8709541be4f418976177a79fc2e106f9) (ReplayFast.packedGroup 6 0x33bc52f8a5d14ca25a44ba88e506ce3ee407980f714ce2334301890710be01d418f82fa88f30b542d181c91dda11e45ba89b319dd11e616a85a320c607242d186db0dbe194423c888520aa2dbc7898a2b0f82259443d898d04ee187c283879a88f31b7c37186e10dba168c52f8a5d13fa27644c88478a0c7271452e9061910a2b6282fc6032091416e4e08a7e9ddb072416a85a31dda24dc4ab89c51c2a27b44b28963131e297451585c9200e2b62827c90b11e5401e0a683e51102159447a89330c421adc079904e9ddb2b5c36f900712ce28ac776905596de27045834eed9dda3c82827c35b02ee0c9c766504d8096189a803ca5d0dbe2b641aa8fd51ddb2b4c4e0c6510c9e1f044c9cc7b10f5242680383d91212264c5728adf15162b9c5538ae315c22bbc2ce866113822bb41948767109e3a1451d8a3908f611d46368d2b0b6a01c403489910c42415430f49c19d92413456f8ae30b3a270477189c493833b248268ae315ca2b843308adf0b3a275c4f785c70b921ad435b8ee30aae2b7c571859d126e255c4e4898f1dda16cc31084d708fa413c49589c10b09413636e86df15d21ff45754993a09a264a828cb4d166619845a0504d95922b34823c661159540d619482d50b36213c51d8a39148631b44e28d2b13e6171c819cfeb0d69345654a8b4703920ca4427902b1475264e68a8b2316be2d3455a8b3316820b542cd899318da26444e285b50b66187c22c80690a6a40d42e38d2b13da1ad42aa9032a07b12040038998a06b16cc29a85b500d211642ae90329327166c16a89d713de171c2e486b50d6e050481a8937139216d42d9806f00d2112c26c85390902264c489809aa06b1ad42ab84571fd627244c686210c3e03dc2999033a06a1ba43729032a06b3a945ac4feb88ae155c2da85b300d2136429c90469a2b2b1c5648acb159a2a9468a8a889213401481e90351fd6221452f8a5d14c627344ec8ccf13e6414482d905f20c2168c2e385c9209a2a444848b28a09b26442da861f0b661adc090804308a614d423d904ca0c32ce44848a92a0bf2d744848a98a09b41348258a8720bb0b544e2505b952a2d1c484c909109d414654b8b5312123f0a81ed00515be2bc45738aa715c62b8444290510b3a297c636899113b23bb47028dfd0c42187c26b847500e201a482a5035a00a40d45968b2315222c7c58e8aad110a07242d182d51367297c52e89fd13b224e44c886dd0dc21b8c36f84798c42187c07b88d5136611e42e35035a00a40f45998b3d15262cbc55788850392167481a8a5ca0930d1c42f503d9596166c81e8b4d156a2d8416a888514be297453189cd13b224e44c889f30b6637f42e384570c3e1ad429a84d900d2412281ec59b207a2afc5438ab3110a297c52e8a63139a27644c889f30b6637f42e385c90c3e1adc23d847d08ea0484021904ca07b40f44428b571a2a2a8a81ec2d50b36297c52e89cd13b224e44c885c70c3e157481b5007a00e40f482cc83b113d40f6802903d15ca2b7c5788ae7154e2b8c570859d20a231b44c88eed0b6637f4310861f09ae11d4038806920aa258c6958a6313da221444086b70286158414e9057a02203e282ac5c70b92412c0a389c501f20b5c829c8d51251414656f8ae515c616744eb89ef14ba171c2e486b50d6e2214440855702820a7446d88f5138624ac827862113ca273477685b309ae11f42c2504f8282012c08d80f8a07b40f4552504d93f6157482589c505b6235481c89b311e61d7428987a513c1412e36e86e3207140f681e8ac688f3157481c85130ed211e429b871ca07b40f456750498aba411e24089931336233437484b4a08b0f941ef9016a0870f94767503d959640f45445041938a297281ed00515923454566501d8a8615342344d158b3a0b5481e89d713de171c2e486b50d6e155c0a0901d06420c9c68a862113ca273481b89389a2b050407980f702ee345404d501d8aae07242ce90410dc21b8c81b89c913a626344b786210c3e3b3407980f70a66407281bc6e30dc21b742d98dfd08f601a481b50418392167416a893912ae20c44f28c7712de188430f8dfd14563b34079853300de0e4481fc17711b224ca81ec59d05aa31b44b38991138a16cc6fe8a2b0c42187c36e86e10dc61b7c23d847d00e201bc03480f52072171c69589ed0d6a1adc2aa903b82ee144c4da8932a073157481bc4b5000e268281ac2d5138a40ac36e831f166a40b641e885ca0570b546368967138a0bf476686e10dc601c4034839120432334477901388fa16ca803cad5200e4084560901316462a4458f8b1d155a0ca42d182d5109e227c51d8841138a1b745925013954a0b54809859d205640b454b8b4d0652227c4278841147640bc5a7502d8b3a0b548168a990652227c4278841147628e45218b5918da26444e28d2b13e61ba437286e71bfa16cc30f8c3b0d6a01a429c90338a2640c646a89b2a05b0b54816889f108240244278a9b147640be36e89c4a05b0b5419487670392213c7428a3b08fa11d46368967138a37f417c86e300e201a480e502b96662a4c3b3884b113e28ec42089c50dba2cd2809cb41152a404c3b38d52a043401c811902115ca2b8c814c66115c140868108ab3204f2ac43308aaea0430b5481090259476402a811cb21163e198458e50219142404c2ce89c52042))) (q (q (ReplayFast.packedGroup 6 0x2d9454d9095064a3724805c20d082124264848a5f199e428c378900b21533a9c6278ce70af6058c355500ba0162c0c853c6f10f8a352484c8829214b0b3478950a396ca41a454d490991021f5448490a1908a1bc4673874d0996426484d509f8e561c9c84ec28303c9426e3e2881ea13336742cc5007a00e2bca84acb6515360ca442650918722423e0e282f8a117085c10a819703e9420623c90458bd23bc2819d0331e2540d65358347158540ce3e886f310f60a0413b872d0f2e1e6c24785751b2d13464d788ee88f311e42688ad70e0a4014840903316e62d5c5518b3d165a40d455f5033a10240148198b1d16722a4c5978aaf16621674194884f147628e45218c6d132231844f985b50c42221403780f5208940ce5529005210242245658acd05aa1c142d19033110a42541f383e507be1cc4776908b153a2dac84c8761211d40ce2d18a5f14c627344ec8ccf127227cc2e39091109e0ca48198a90a1332a748348b6aa12b168c44087d5212a1bc456387c5103e1c9c2bf846b0d6a425e4e585b2a12b2d9454d83290f8a207c427857f1486424e4f986b4a12340cc594508f9486387c4f99016a11b1bcc3dd879510f6150c843508195b22b248408aa4a1172c7c5928b270b463bb2840cacb05aa422480285a321023bb456950898de61eec43d87270a9a421e09d8654a10b207c2bf84e2a103168c802908115a23a54305908513ae31b45358dbd158d4216568883d0de2168c2e384a320d61d4c15781ff0de2069c82a508186aa42044b18a6315a220f442d885d0c1e420e1a38fd4a103168c2e384a315a21bc441e906b0ea60abc377c1ff001a069c60a44d188f21bbc2688ad6a0ff239453244d189a22b6283ec17513e21ada83dc5811765134655284d1159941e61a3886289a3401456484d1159541de52f8a5d14ca25a44ba88e520eb0bec1b38fb90826046c022813f20e303ec03a890b125113462688a889ddb1b943eb89c514b3297444044d18b460b542d784d107be0c841c48cef14be2974532896913b224e44ba88e51d9a0bec2e385c906ce3ee40de804308ae03cc77644d194b21b6c2689071107a216c3e285bb0e4d41ce2bc84cca0e32964372890889a3168c3e2872709a216ec74a44d18f8a1c9c24a848f08d641cc2689071095a1d8c2e389db12c6352c53184e3110215fc3ea881ea0e341c45798b01092a1eec3935071a00e17fc24a88630a020d1c00d500793822c5252cc5a305aa38544e2893712ae275c4f78a5d12ca263c2e488851102401c0dd907114b141ce57f89c116c529663e28a590e5e1ca425684950de62c52838c7d714b141ae378883d0e9929663e287290de224266d38afe8ddf11e4382900512122d245aa8abd16e22cec5508b750b460b54194884f147628e44b38991138a3184377490992122afc5598abb155e369c554900d14b1242616a890916e62a8c59e8b4b0652168c4278a3b12ce271436d90251b9206ec82ac7c50e5140966d38b0692132b245449005204a242452f8ccf20d641548348b46a0d741a45a9505594be333c8348a6511ca41544ba896705aa16bc83383df06420e247dc82fb06ce0d94766841101e603dc0cc81c5057201d4483894d119a1bac11f50679b4e2c0a484d0551322259c3828ad5159622141ef83e507ce220441586ef15f627045a886eb0dda1dec3ee862711fe03dc46a46ef865222141ef83e507ce2204415884f1472290c69589f30b8e172422b87370aca401c47f81bd12121bba812c2d520ce2a7c54a85a3138a4092833c2d520aa2714832c5a31595415651d906915a941363788726983715ac2cc447988f22b3a484c8d50ef6413223cc6a506aa2424802847918362d245aa8abd16e22cec5508b750b4641a40e48ca120d5306e8028c1b16722cf45498aaf06521d9c83481c919420b5451d8a3915ee27ec4b38c6113820be44428881166e0e4c1c883e707ca1b7c3ee8717172a1e8c5d84c1ba00a415455f8a8715662aec55887670b46306c4258e97147628e44c889c51a56318416d82dd0b8e17244428565029a0f941b088ff0c4e114c46a5055a00a0b54832905520ce2d2c54a8b4703923284194876720d22be451d8a39138227ec4b38c61168a1c5c17c888511021f743d187a5072641be1f383e51765419e16a85a3126e28e48338b7320d22a8a833ca8903920b542d189c514ba22141ef8957131e258c49b896513da419c70a50698652213a82ad065200a1b7c82a9069152a2d144e08ca115f141565b98aa320aa41b65158bed1ab941a636f9069153e2a744e0900d151a296642783df14b228e2834c82b039232848348b030652213c835ca3b1472290c4b389911a5631844f985c70b92401c44250698dbe41ac194884f18c641a2835c9c116d541a665081c90dbe20ac4e0888516d60ca44278a3b1472290c4b389911a5627cc2e39067a00e1722832c2d5200a2d5c54b8b3f16a632842d1832915f6213c4e08a3b16a21b7c4e24479a00a11e4564506381621ada23cc47915953bb603a88d7121911e656684791549306e2d186e10dc61b7c55c89c115520f7c6778a5d14c626444f98c1b1e26187c35a862102e6097c29989b381ee2ea223cc5a305aa11e45518aa11366271452e888507be369c54649b385aa16bc36e86e10dc61b7c54d8a9d107a270454683df0712) (ReplayFast.packedGroup 6 0x2d143ea87869b572a241948ac7109e28e45218c6113e622046d58d1516822d243ea908d168a1f5c8508b429a2b0ca44278a3b12ce27ec42482d503921d9c68a85b185fa20ac2d887189b5722141ef83e507ce36ac80b42b7856e2b5a4a8c5f710bd0ade15b90bd12a1420e41f90358bee216a80fc3e511061f543ef908d168937660de81c51bb125465658ad511021f5444283df07ca0f9c16a8355107e2b1c2ce89511b5640d42fb8a7b203e42344f889ef14fe24e44c8877b0c3d36ae2ce82d5064e01bc6de89c913a626344b7862106b60bea4a8c83f039225442fb85f318e6407c53889f108f627342d94c73864e24c24a8c85f063e24c48418a6a926301bc6398dbc856f298c4f98a5d1322297c4e682d506aa25445948b470b3a199449c8dbd0c42187c36d80f301ee03d4283800716ba09c45b5908d0f7621ec3cd813b04ee0aac32a82570a9a06a4396427188b229744c88a651b561bb4285850d0ef2234446688ef172a0e440e282b704e1001e22c8ca10dbe1b8c4688007126226e40bb86b90a66406e2aa851292a3297c4a88665163e20fc4b489cd05aa216c42e85f70be60c7c53b8b0d00de0bf417d81bd038a0e4c6de85b9206611dc477495192a22c7c80d8b41214e42245a250a7907e298c4f98a5f12d2273416a885b0bee17cc53b8b0d064e01bc17e82fb037606f40e28393215623bc8198eed0b6e2d0c2358d7ea067167c2d088cca03720fc52f89cd19422be480d882b1b7a29dc2fb9048a037072441f8a5f13fa216c2f98b0d0ed2309a4a8c83f14be2734819901b12a2429c2ce8dbd206a17dc53f908914f540d681a885ea15f0d1c53550a796464224593495194ca239452e899112ea297c4b482d507be0e241908fb906ce3b3417d8365082203cc07b81bd038a0ae411f895512a2243c03a859d0c3e24e422c88d4a037429c52f89cd14ba0b5485c8a6313e62644563859d127218846de86b70dda03cc07b901aa14f20fc53288e514ba26444ba82d507be0e247dc836510b617dc539859d1b5540ce41f8a5f139a40cc18f832710be17dc2f9906794e62f745385033839220fc52f896914ba0b54766838720ce2714819859d0ed2216c2f98b08a0cf297c4b48ecd07220e4c16a82fd14c627cc52e882b0dc61b8483385f70be640ac5398b0900ca235435a858311e5419e36e8a5d20ce20ac81550679d2a2c92819ca5f13fa42bc38b4909959a242455250078b562352484cad9121211e416a90a71512419c194900716be2d045ad866513822bf41ef8389110a297c5328969199e239417c900ba0162132803c3290ece213451d89671456401c3328b49168a270457c500783920ca416a8767109a28ec4b382f91456290c4f989211472318452088e1110a0f641f383e506b6401c5a48b0520660ca416a82f9070e17ac2f38a8316323fb415a844320b705a435b5033932240cc4158620a00f0724194896705f20e1c17e87670b8642ec2f585e7200e430482d80131fda019415a844302d2337406188ff122e0272860cb01217f21ec32887c0a177259c17e806313f61704235871d215f1e7c43d5067959e42f465090af208a419a858c23f12a62432853ca8915b2242423c90a715ad42be8228b70a14f429c8578665208a2d1a857d0a7208a2d746509066a14f0b542d785c30652429c3328b410dbe07243b3884d147627ec4b389c50e2e1c6417c82fd00921e8c3d2844f0726240c47750a7a15e179c85387670ec22d647538c4f2152058c37d86fd0d56003c7ff80a10035429e2f3832905aa213451d8a3918c222141ef90a70dbe072481950afa15e1d9c3b58b10a15f0ca416a85af0b86213451d8a3913f6259c630888511020f9c1f283df0fba42bc5a08b0d0dbe072447a89370e320bf4024846f0b5942be194884d1476259c4c889fb214e0ca416a86df03921c5c17c877506b6188a853cda715f942060098175018540ce4fd89670e3238f417e490988f24204484865f215e2d5c5aa8a97167e2d4c5599033065219e433d8b51214e3a9c85d8b4ea14f2d4c1948b0f0ed6213451d8a4112ce42c45a786f10f8a429c851c72921462bea857c909215e42f63328acaa15f242432f908108f22dcc5518b7516962afc81983290cc6199c5b790af1d4e2da485dc761109a28ec8588a40a15f2a8c1948b1b0ed6213c51d8a4112ce42c48578b68a1731bac85bc5a9138942c650582d50dca27142d585a9204a1cec3ed88ff11aa08ec0de81a4a04b07c40f78b969213420423c890916e62d5c5518b7516962afc819832905aa2dbc8588b690ec21b944268a3b138a16ac2d49024a0fb15fc35a502596e62a8c1948b690ec2213452189f31476259c667902505aa0ca42d783891b9241f417d81bd119a241c03a90b582e61ada858caa306521bc48548b1b1c1228ec4b390af8de21f148538729160e428e0dd8dc89d3b3a744264909a10211e456b8aa51212428c52f8a6512d2282466788e521622a7c85a8b0307be0e2485783210822083476650b58c9e3c4c63d87d110f542ce85588eea163213c6d3900ca15f0e241ef8a9f20660c845b584111d9a08246f250ad90962b52855c5830d69428e442888107be1f5c6d39033160142560b48442921324241ef888514be29944b48ccf11ca42543788d5d07122a7c19087c51d9a06ec39450958712)) (q (ReplayFast.packedGroup 6 0x213c51c8c61110a19bc33888831476259c865897518da06f416a90eea1db186487650efa1d643bc2cf85b308a22712877c8d711aa24ac47f80fb052e0db2873c84f1476259c8658a3918c231b444088830ce219bc1f28d7d91f623fc477847121d623521c8c9190c320e444a98d7d0ce219bc8738b031e4621fc6bd90ed909e28ec4b390cb12ea0b5443d838706ce0d9485090eb8b4201a46d544718b3e11c42d950e78c3224641c88d7d0ce219bc1ef89531106439c4b78a4521d3213c56a50e785aa0f7c1c4861921960bec0348ad5109e28ec4ba836721420d92872c5b30db611ac3964d7d8c32254c16a888507ce0f941ef8b03109e28ec521896713e6432c84486b721c605dc6bd8d7ca1c724bc47d90e199b61ad26bec06f05fa06f46be495394be333c4a9884f1605254e52f89692112432c16a8a6511ca29744ba83df0712433c208836706ca3b3417d82b90332254a1c8c2d50c322a7c54683df07120e444278883110a28ec338866f12ce25d486582fb06ce0d9403490a092332a2448c83211f822b0a86ac4d90d75246686a89188e3b11ec38e50d59f8235ec3ea835510f6190c1e6827d1041434e3ea88209afb21ec1c3806f05f625b463b89f31b7a16e435b86b5206605c429c88ee92332a2486a86710cde19ac6be90d311060f641f28f2305aa35e4870896d124224646bc4c738dbe2cda48cc879178e09fc21f8443215e05a40378c73017e23d42d089190139438616a8ecd05fa0e1c03790af087e09fc5e350dd80de436623d85b8a1a7297c4b490dc9afb2a240e48d7d21b23c8a6beca8921aa19bc3388d7d14be25a48658a5d12ea07140de82d50c3243841f288ff172a35ec43d838705f601a486990c2a1c335ec52f8969219629744ba82d50c3221ec1c382fb06ce01a407d892715862994472841105722e5286ad0e121a925461a3883f12a143861f388811afa299447290cf15854356544888114be25a486a8f2121c24376766838721b943860e490d8a1ab1864544888114be29744ba8a6511ca43544b490cb05aa43741c382fb06ce01a403780fb124a24bc0bb8e60a1bf27cc35b50dd9af621ea86dc60b1d2943666c18acea1af17cc28250d592d2432c16a83df0712104476682fb06ce0d9415c82bb037a254e03480fb125224ac4a9823f21a723542cf86eb1271337e0378fb919be0bea808c70104961e5a1c8ca6511ca29744ba8a5f12d20e241ef86191d9a433c1c89010a1a3166c2e450cf871205b4209439187220b540e5826315320d946c183df1519404652f8969219629944728a5d12ea0b541ef8389202210441b382fb006a257e02280fb1256257c15e50cd8b3624e2865c2d50726407e03882faa02329944728a5d12ea297c4b482d507be0e241b3836505f6104402280fb0516404280bc0c1202e407c56b50c982b2110a863c2fb023a0d9a862c7810a6e1e1a84ec72b0e4e069c84e50c3924e253c11f836b008a03ea68bc6f11a2d430637987bf0e5942ee00984e8a06b1bc4394502b947629144b3897511ca41da80fd0350c7a2ca45488329203e19c4337884f147629145e389fb12ce25d4472907715ea0f146c1887b16461e7c3e181c90ece40aa83bc2d507be0e2483b509186520c847e08b02986b07243b38c351d9941d60e4871ca02f030480b8ad6a0e329944728a5d12ea297c4b482d507be0e2483a5017a02e40d631e8b2ca02f0b5430c863d1522407c32f86710cde19ac58e8641178e41c480b8b231b061f4457a83df0712424481a88831312261c4b4897505f60d9c1b28045214f0474850c297198542461c482d514be2974532896912ea239483bc2fb06ce10447dc8413008a046c15c8075121623fa838c83f063e0c9c42f85f714e5405e80f865f0cd62c745e386430c82405c4c48a5f19a640d641f887b070e31ec13e8af507be3ee44418a730faa17dc64d88251836176280bc9691456405a815ce73164d407e16a8619203e2c8c6c18af507be0e241909077110940860229070a03f328480bcfc115e93bc63e0887a818303045524dab9b66213a484c67b0cf242e437688d1172a0f9423cc7df11050ade194859d05aa07243b3884d147631b44b389c5211a0bf437086e300e201a4810419b8fd61d32060cacd05aa242423c819b15462dd45968b4b0b3a03045b98329109e28ec5218c6d12ce26444e289f31b7a16d42d9908d0db601c40348451056e199c6d58b611de237247668387189a2dbc37688d7119a24cc47781770a721af2778c46b03761f143964dab839240aa15bc4510c3e1ad429a855511de26bc46686ed0a250306596859d15460b5441f82b716c2420c542832700de24c46de8d15037627244e9865f126e248c36d8ef10be62c6c00980c1012a1cac60a845d0bc534562ce82d5126236f40de81c5139231b44c6893713de188430f86b501e603dc22c853317510ade41f82d5039231cc81a8a8483370b54484847915120adc1948dab0cca19c43378b1f169234545a0884f1476290451c8a4318da259c50a88e118c227cc80f8b9511fe23ec4978959202e27148468dbd0b6616d4228807100d22ec446a853903361af46e48176a11b0ca4844c2d52121405e4768b1f06520b54415859f0b4223540de8dc905fa3b34038806f072205dc5d886bd0afe160c2998017057e083c844909b033a) (ReplayFast.packedGroup 6 0x16cc35b86b50a7240ea80cca89159a02ec06090192242441c4278b472242431c8418a7721864442841d1211cb2292c6308cef21062cba80cd019224b25bc52b8e58a0330f7c1f283e705aa0e54766908905f606f456586651cb2292c52a898d18c227cc8928e5914aa27cc5258c6121c21adc47d81212031449686f80650cca438435a8b951762234429985a90c3d448e09a80eea243199488844d189a2144a88fc5330d6944760a3804b01f502ee05d8ad8a23705340a180c2a2331b743ae8718817702ec566511585aa0e5472c8a51149625a44b98c6105f60d9c4418885199204740228e5b0296330a880c92701f50fae4b4897681770fac06080bb15122b1c880831f06520c9c8859111910a44368828a5ca21719ac56a911d10be20fc5645101a202431e16a8395218d440630c82d5072a39645288a4b12d225cc63082fb06ce2214022867101f624a448590c300e9431e7bb8a51149625a44b990c6a1bf3ddc67b8f72a18719bc33882d5072a39645288a4b12d225cc63082fb06ce0d9444180652141413e8278074817702ec5444f0da1be29523b6c5cd0b8e013c04d40bb87d6030405d876d07be0c9c18f83e507ce0f6443283551e4229ac885866b1cb2292c52a8c6113e643fa508cbb121c22e524a3c7d716c91db606083eb220202ea284c5810d7502ee88c861922361db41ca82d512d20bec0328f731d9a06f451a9089128e21241f283e71cb2294c5258a55143225cc63089f30a12220405d8f0d11de0dac4a6911511f502ee44083df07ca0f9c16a839521c21adc35a8037172a02ec2c1894312c2284488890c28a130f941f382d5072a19bc43f88ff172a23545d890c30a121e9c375877e8edb25a41ca82d505f6212430c8e5914aa27cc3b681210d6e19ac886511d8bd2180c53a476d9cb229544f98a4b18c225cc1ef83e507ce43841ca89691d9a06f451a82d505f642244a388f5006e23fc5ca890d1266250c4b08a1111da2ec4861807502ee012435e89390b061b9415f80170ed9446e5288e58a2333964874ca51199e43a288bc4950e5d44563ee823ea2231f5c15f876d8eda07d410a508d8b4e012c2e45043996628d2786c2d521120bec46c804518ff24ac07d45ad800200142d6445198fe42321f5c61905aa03041ca904316ae2a8c72c8a51149629544e689d912e627cc888832906420c9c5b98b07150a254459e859b1c0a37f4881893908a201c41f5836706ca068c46a892901f619b409f86b687d70fac0a8892f82861ada1f5cdfd00e2381422891030b360b541f5829506d603ec4948925122e2354497809b0dc605dc2e58feb0d790fae1f58983126a00dc0bb8f0ca22339645288ccf12d2273416a8395109e3b3417d8a3516e606ec0378b61150a420c59e859b1c0a24e423586db0e55410e060904322222b3272dc2d5072a1f7c3f1829716a22d3c1b286f912ee25e44b48a571d9a28d443481bb1cb62d32889c2d514a2292c4b4893912e60d9c1b281a30efa08fc01081c501f601a417f51119cb2292c63088850cde19c4441839505aa25cc1b2829706ce29444b489cd0c32440c47a8b95125603ec03882ff0b6a066487d510f80e20bfa881c5a100d216d2821c0c12206410c5664cc18cfa330287ec5650b8d34be33e8d2f1a0d410e5448f2121fa0c9c72c839514d6292c6308a5513e6438452889d912d2273416a910f03920bfc034910b0cd6166c82185c8a21f442c335859b0d6a171c7f58936a21b29ac790910b92a22b22881ca8922062d4c1949109909e441e51d9105994a3962881d0fd22030ca456a50ff8d6e220435a81690ab6110422288fb04fa24bc1ea811902ed43f672c8a5513e6292c6308a5112d227341f283e705aa0e5476690cb21120bec0de806908e2438633790e088e323ec2388b948183030455250ed80da03126c0cd8110f5402e47d8b95201643ec6d5500b80da019c238c8ef08e223424c5c9b117290e4637186e111a1046e33590d0818303041c88b55023618f4590411b96ae2a5c16a86191f822bec1ef83890642262c08d8a2b05f63b345a6806f037629e48418b310b36402c4418a5f12721b6c82a500ba0aa3f0e37886f3169e25b63eb8b5082370c841c483df05aa25944b6896712e6318463b898706ce0d9444188850826052c14b8567023623ec46d892f13d605e46df868093172a5c5ab8fc115f60c841c483df16a63f0c6e4898b14be299466788e52015262e54b8b571f822bec5a983df06420e2461a8b4d110622143e285670712213c8768a45028a262a7e1c96f148a3f0a1c8c39115ad43ee2cf85a111a125ae4b68c7712d62f7c87950f98de61ca287bc1af04ad410e1f39042a1cf43bc6e45017909e28ec4b390892196290c4f98a3918c206f487790e707ce0f9443f90e28723405c1c880c09af3190c3e08d7887230e4456c50f58712337a848c60b10b524662cd8b3c872324641c89091153e3f0480650918722246484843919f820e42871d0e302ee1ada107c2d5109e28ec4b382fd00de01a484490cb148627cc51c8c61148223844ba8883110a19c433790f51afa23ec5ca88e9125e2564477892702ee03ec35e836d0b06067400b82bf041d43d614882970536083c1b6821101f61dac49488ed002d43ce23d87690b6620ac61350f185220a6c1084d7d909e28ec6368d7ca1df)))) (q (q (q (ReplayFast.packedGroup 6 0x365a8afc2cd088545762ce8620a2b7015404651598c8e2b5a8abc2cd104945562d18620a2a70afc1085151847e0d928a7c06f1b8a098e5f682fa847f0664131823ea29b249488e514b9496263430f514992f2295a8a3c0f701e601d26d8cc7712ad24161918db08d032414340514588c615c4266514398e216da89fc64d227d4506348868d007d32be5ef892c8f9f1f3c657513f9de244f61e28f10a277085c109828d057d44e601389c2a2671bc4673511588ee16ca5cec5ed1739444e39c882b0b8d444641e8860a21f0e6443550b393e23c74859510d93b2273486880b11bf90856148829b0429437e1cb8868a18f08541098267057d430e3d48868a0e30cb40ba8416a0431ba40f7873a9cb7117c2a0849a817702ec5524d159c861af2484c17500e909c6235820b8b3a16ca05dcad9000f0b5405d800704e22a5c45c8b55072a231457d83df0642082c590910d110a33244418e5b1a2a39645288a4b14ae25a44b988e521960d9c209814b121205e2105c32107be0e5416a90210cbe445430c9005107e17a42ec84a31cb2294452b8969134e239451582fb185a10445a68063041a082c2e0846b092a1394587502187be444268ac39505aa44947704271951209c41ca800705aa02ec68a902122422b1c72c8a4b12e631841b388851992220c0a582d5149625cc1b2829706ce29444b4803711ea2e544aa892b2226168487d80fb037a443a810c8c51e413b861938db099ef33dc17d4d1584e20e5416a85af1a2a41c433286711e42430c77090c71cb22944525896912e60bec8108366a1870b5419390df0cca430a838c5af1e424484442907115853ace3f084ab1d66341a898c4950b8144ae2d285c6a1eb396472186b4a16320f456850a3864643d2844c0eb01da04c40c850778bee3cea834c59b0b8d12de00990bb09ce11b425b501790e61e52766c5f31739345600388c50175328641e89f692a726344f6490f8dba24e215bc3df110909c656b8007117202ea003c00715a908263d98726800f402488480bb056e297c4b48ccf000e2d5454b8b53065221343b38761169a2d3c37887c5117e428a003c2b70176082454f8b71202e001a107c72d006b279c3cd4007806a02ec15b820916522dc454f8a6313e629744c88a5f12d2273416a90cb121e083c5a3859d1a2a271430f86210db6141c07b80f504e2001c5b58b5d0f761e6c4f38e7b0e59243e15b8035017608245948a9f16e2186445f89528413297c667906914be333c42788bf201900d615b80bb0b5e00d4332890f153e44cc5b84035856e02ec898890f153e2dc45a3912b19422d9480b8b710b5e29944728a5d12ea297c504896905aa422445f8b0307be0e24867907706ce0d942088ecd05f600d407980f7037a083410480751bca42c2650ca9f14be25a405d88bf16060e241908ca11d9a2d740dd90558de2415289bcb6b0dbe2d72895ca6511ca02ec895913587be44be1c48fb8921f0adc52f8ccf121e41a68348aa0921f0adc52f8ccf226237142d780bb225e2a5453288e514ba25d452f896905aa22fc546900d07be0e246e4836706ca104417d826701e603dc14582bd00ea243c4b0512fa25e0ada898c2b714be333c8988aa120d22dc2898c6190b5e0adc05d9131153e44ce8959071864241c2898ca5f199e44bc6ae9138a25f297c6679068856f0adc566512d8e0220e215bc2b715ad43be00984e4a1d7057c03050e782ee242647a8932856f0adc4848884a057141c3ca4dcb8256015c04642b7856e2b52484c0bb07be114215bc2b701762b5c544832920d219bc33885af2056114645f8ac2856f02ec2288b5516a60adc8738884856f2c8454b80bb1b962cfc15b8b4d0b3a2a5c19482d520d243ac51d8c6d12ce26444e285b30db624242358b510f761cb40dd89e71d9a1e6c3cb85070faa18941ad88829b972a5c1948b210c3244bc8348a3b12ce25d48738883199242841c48dcaa1430b5417d836706ca01a40a590a0a1cf0f7c6e5c8bf15f5114605d8dcb21ce083e3328a9516922c7c5a38451041e0f7c45f8af89b9702ec6e590e795aa2a24563912d226d372e544866f0ce2439c1938dcb0c322b54228c66f0ce211441f290eea1cf19bc33891350c322b54898820f865241a451d896721ce083a898cf21117e2b5a896c88507be44c444283df07ca0f9c8968dc508a2290c4f990e09b972cac59491331b890e4e16a83931b9543d616a90f4a1df01bc19382d51b8a28ec4b390ef05f9402e48f89f088a301bc19382d51b8a114451d8c6d12ce0bf40de900aa27322fc5465131a2622caa89bc88507be0f941f3912f20d2290c4f990e2a26b2cac5948329109e44ce8159131917e2bd280bc3212255083e1949017041d44be194884f17da432a228c32908a144b65b8912b917e2c0a894c5810952139a893c7ad13c1442e1ef80c0a1ff0ccc42740bb81762a92841c88507ca0f9c43588670d6a43841cb853b176540ee1b2836905ba03ea80cc53f0b3103061c78175082502ee56c8a890176030480c8acd22422b2a80ccacd20320c9c1908329063e02ec060903b2216396452a89f3149631841f283e707b221941aa90ff1e4140ee1f283e707b20d544328e5914a2292c52a898d18c227cc5658665110240ec87f8af4a07719944e683e705aa167449c861f0c4215843bd845901e6) (ReplayFast.packedGroup 6 0xa1401752e58cd622042e3856509694b8e129837d05621e5a970c165007d4b7e086803ea3ab20d41bf8385027609dc01745a5985634ac88985c70b9a1f8441585a50b4e4752889cc2b1a56444a96ec33f0682006a96dc60f25b3006c27f52d7867642bc6df8aa4a5ab1bdc39652d38aa204ec01750078b52401a968c2e123853e8642284c3189e339c6cc80a1230d17862f084c30bda165c7d092d10a9a36243248c4f1d4e00bc0b186c10d1a00fc1608d868bc3130c2f6859725a2140c42286f1226635243a987f7007e1a442f080a3014a006c0fc800ea5a321146cc85d90fee4502967c9910c3e457444285610292011408e829d11ea23fc5ca892b11aa0e4407c82db13894b36332884b147628e45218e971d0a264463089f308fa11ec8ae888521c21ad40a4829d1e894b2e3268f1119a64b261dd887aa58f16745c751a193fa25a48d08718a58b07ec3a74de18f563782961d0b110b925fe1ca83a507d225fc47752c1a1561ad435b858102462eca95fc3f5113d4af6455880925770fcc44e52b991623e5a49dc83f12754ade37a92b58dee003a50dc8bf059e20a24bcc6df0f4a08dc3c2836912f2286a959c2e305ca003a958c8831992495c1488b94a55f0b9437c883505c6003c1708fdd08c61d32956cca51a654aae29e92a9804e28843d749cb80e242d44e58dfc936b144c4da892aa257112c89552a7827604bc1c052a58a9e126a951c67511014a8630080e6a53f1b9449c529d87923c4a94dc27504ad4a6609a818ea52f04bc08952958df221043ab5293862e0c6c19f81e6a52319ac35a4ba788fa11d45d3528f8df21fac3a8528d8dba071c944928b25194a2661289e125114a368128b95042209ac5d8528b83e243c439d513f918244fa0e3c1c7251306fc5d4528783860b5c17e4d439a8616da942c59b18eb01bc63a5125a24a30b2941c6f9100247aa926c7fd1139450e00990bb249a139263ac76908f631d48a152818c0a216a93fc39b03960c0293ec4ad24f7168c33085c6a4f31a6c2ee4f798afe3de293bc0990cee434293ac75d095a11ec877526580264992939c38905aa2772938c67b110919f633e8d06a4d7168c93551438392450c4168c26a4df1f5c441526d8afe0ad4411526b8cea1722934c58f103d499e0ba80bea4cb129c2725263a44e20bc6de52618bf622bc42f525f87c62eca92ec6751109496e2d186610b914966401869d1145495e0a18145110949566528986a4a705444c0524f8532493a928c19f032e0be2927c28d082149362ab8586a4971af42ac8584a49311b45d451dd88f647746dd524787720c6a922c8b91d29490e4218838a483230c74a508f8736423a91fc39b05f248f61338410a47717ac2e052398ac61ce291bc2530f3948d61588400a467094c1fb8384a4630e7c208501f873a407a666c84f199a104a254c67d0952171a917c155015948b623a88d4a45722146648680a45316746d55227873e4896037922385f648864b4921f94a234ca4e8c06f13a236fa4b5c06f12d54876419885aa4372314431514383921da48a1521999ee21a290bd0fb172948560ff874ea4271f7447d5211917e21ea907c7ab10cd483602280f88e23255c41889c518ee25bc51d85b705fa1c44428497d8cca221431083d901e20dfa1d5c3ab11b225f2905c4c109fd358645f8d6088370c6420d831a8a23113428852099c1e0dfa902c59d240924be336892ea40f23644be83a8a40b01bc6385203926e28e2900c3ad06f9433e1ee90cea3ff0f9c7ba51fd8b3a16d28fdc8a9113547e629c8e04a3ef47d420981211bf947d60928dfca3e717d42ee51f18d12227a8f7c3951f3d47b60e5839b05f147ae1298796a3cf32948f38866a3d31fac67351e798da271438585b2a3cb0bf438985b89beb1d9c0e48df51099478e0b2815f070133661678232927717bc4638cd8839b40cc49d81cca3c31b8437188cc92d707244b582fca28711ec61382fd1056450a8efc5f70692217a8eec82b0b6d476e07780eb02aa06428ecc1751b7e475e4e586b6a3ab1cf48e9c0992049474603891cf88fa11d45d44e019c021cfa8e6c9371495472e07291c982b206428e3c66b1fa947163d68871874221c2739c1cb1ce51ef63df87bd005d470e0448316a38300ac01487d2a37f0e1c18d51bd8b9630de61b873ca37712bc2588b96a3730f241e5802e985321ec1e483cb185146de43d8729027634fa8dac59d1b7946ce5288868a363165c28151af88ba13528d6c2bd083146ae0978382a35320d41bf838504ee0f5a149c37f04ee0e120cec293033a08f28d3ccc507060aa47be51a5873e0c840e491a393fa25a438b91a1905a0be2657ccaf0e29467e0f087bf0f7a0c5418c919d826e00ba8cdc6e323330b5c49c4ba783862e9a0cdc6f90335465e1d287ad10d1465637182d71389464e5d8918498e30e5417d8c710b69464619c8d0ea31f210c3508807114546364588950a317056c05351898df6461e37e800ea30b158c0a88b94a307019416c82faa303170409d8cb6983f3fcc60f517f803214027eec8371fb945f63b3884ca2f712548b4872ea2f319e46834c35865230d28bbc7eb0e9d45d62d288d0a2e720a48b8c2cd22df1924322802ea2db177c2bb8d08a2d70b1c01f51698c92340a8b3c4970e4d459633c8880a2c719d4599516188be)) (q (ReplayFast.packedGroup 6 0x3f4c56c54858c7e18ec0174c1f8112307a993c6df264d520e14081eaa3070c8c8c15481a37221eca3fc283063551f634f803e9daf197c3308ed7113d51ee3d0914ea8f30784692872b0a9e4b9aa3bc5d71fb151d64199446a8e7230c64d547198a6497260fd1c30632307c140946f82760f4aa36c28505060c72a35c085067231a2a34c6b5216a44e2a33c6f5001d51963e08796a8c715d4a30c63118b2517e09793d2a8bb1774a2dc055014d3e1e0b28f86928b251488c5459895616042735457906a20dc3a98d99055e07faa2ac79b0f2a0aac12b54538152059aa28c7950f321c04a27c2a904ad513609c8316a89722ec6bc54498f8a3c9c8db5447892a5116393872b148e510e2a89441850600baa1fc345243543ae41b816321d550f62b884630a5150ee006852304b150e631c802ea86f20f43a754359012228a966c7590b3a4b329e9c15b27a550ce13792a8a863041c1c1542f8eb22adaa16c4bf0bb150ae3eb8ab8a853232497a542783161b62906c6250c3e052c90654258dbe2e3aa11c3f51db950861668446a83f0294007541d82c20182a0dc79f283315fc40f54178cd6384c2cd8a5f14ba298c4e689d9194a27cc7028dfd0b8e219c435929108fa049425887ad22714d9e41388210afe1e7c9b386b4a82b4bfc113c2270035504e1a48f98a82315a480c540f813e003aa06c183007d502e05d8aa6a8132084a03c27305a1501636481891f062092a01c05101f12ac62cd859d155e1a6455854018be64c3a9ffce791a6e4ce29fec1f9045d4fee2f785d8a7f3271452e888a9c93392476253f78aee338a9fac28106f9173e33f8885029a173a9f9d33927e334dc15b53ef98c2263444288810c3e0a742b08daca7db149429384cca7d7165c302921b068e0d1400d85050a0611746c453e988f612b43ad8d28a7cf166c64153e58c0a13ea9f1c5430a554f8633086b4a7bf166c9eed1cd10cd4f6e57381c91515293e5278a88a7b305841fd53d78c6204bc08853d5805219729e9c05b02214f0e44f93c311354f4655b8aff24c629f24d3c9a709c54f3e2cf81c317550f461e88631025e153432e51d782ea475c6de526780de0c8c93353cd826e0f5a9e5c6a11006226a9e4c80511394f1e26a93c58a02140c2a3849ea787058460953c1803208ca9dfc01904614c5e157803ea4e72b0c8b38a6aa38f459c53a4feb90563faa81bc59b206d25fe1cf897ea29f1d6c98b496b864e25aa638c59d18e13ff620291c69fb70cac8a7400785da001a7e6c32f1fb539ce3b88fcc8eab1e94739475190663ff232bc7550ea1194e329802b0cad25fe1d3897e98e30b54638400790fa001a902c2d5240937d61948df4947b0cc451e5227864249ca8b3c323244d423e190908ea0971f1c8b349e18eba278281cc4532071116622c904a9fbf15ec7ef4fed8ed63fb26f5c6e51bd5449e3ae912699d7210c67553bd8fee4b129ddc83d1e953f9637e8fe4a5df1c0497752619076498294ac7fd25294d4641d8ad8a1ef0a9c87b530f8ae24d4238fc71f261d4a6e0d4929aa317016c8c553b99aca00fa9dbcca910a54ed603185b8a7670b9c41c4dd182da37429d8c86b0d6e09bc92b92c0a75f199435a53ad98da38129d5c7a927531e9c5d953a79a76183a9d2c1a70ea54e8e4f3837ca7430e5490c539f8cde341a9cec08927370cf418c4b8b899a2e2a9ccc39510d14e5e0d881fea72b06c441c5393834e07fa9c8c8c520f1417e41d88b120bd4c5e36e9316a71f06c4102538d8352079a9c5c06306394e2612a8796a70f022418d5385873e46948d95383801202429c0c33d0c0202247cc537f8826106414782bca6fb1fb445a937b87e222729bcc9910c3d2f365e681f2a6ef21043f9874ea6eb0b9c1be53738fc64dc6441829926b94dbe747884aa6db016441c4ec394123b0a9b5c00b01194da67268882a6cf390c43353658c0644429b1c66b0b36171c7b18866a6c309ac1378418a6bf14ec35e426984d20af2284c66f0a114d7636e873aa4c70c8c931535b8f421b7c6ed871726b30e1c9abc1bb06294d56197917ca6a708cc11881a703d54d4623184cea69f168c33a8db6a69b22149a5c14d0b914d262cd8e84a68f0e8c43553458a0e1e7c3ca5343a3ce12029a0c0990cfe172287ec56721f933066958c6119814cfe0ed831aa67b297c52e89cd194a4c142d9533b99ea47f24f5c02713d54ce61c78868a66f0e84208533598c6220a999c16b0d6d4cc623284cea65f119426a532d84d61042995c84b17de1c62994c10f07054c9e3d08716a64b242c03940df872a0bea049c0df01254c8e6528f76a643187c3ba88809d233a444335139a272161298fca0b14c237a2750c59b1d414c7630585ff01254c6e230849ea63308141164e259c4a220a98bc47b0e2a4c565ef8a5310cd4c4e230849aa62327ec4eb530f88c24a92986c7611c3d4c2e2d1904124b94c260318daaa60f28ec6ae530588d6351e6a38866a6071e7c411475590661d52980c0ed01de015405652ff8a0646bc28252fd88c61e5297dc037128607ca97cc2e115864bde1c78ac0a5eb0b3c4104da98ed207246d48a2a9e7f0ee479f524d90824932979c1391b264bc6005808ea5df09543cd52e786320c5409b92e6a5db0b8418a92eb876a0edc01752e985c61bdc18c83150e521cac09b854f25cf) (ReplayFast.packedGroup 6 0xf7c58256258fae39e2b11caeb07be2c02b10c1c91579587e31e8d88ac3b0b1c412561b9e62110ab0cc6331b11585eaeb886b1d8a3b925e9c33b062d22465e988910af9585615482a3050d5706230845f0f36561c5c683790c620594ae05613908a17625e9c3f717a5584657e8d331569583e126879aac1b2cdc3358b50ac171004ae8c1652ba158264229607978220e2639cc73166558168c585daac070b8497595c304ea075cb00d5bd0705570e17095c2abff0de431855fd82c200faafdcbc707763602afccde915c15786aee95e11cb157de31488990f2957d65768e59157557ce4a48af4abe332a442555c98016149cae44d839176360aaf7cb2b0b362ceaaf6c13902760c6aae7c03b2b9d57ae610953aabd30ac444d55e79d6218c2212c425084e1b62af2cd411c09578e05d8ac0abc345241b255df9cfe3f1c00755dd872a0e3c55455db80c2003aaecd00d14b62c0aaebcae712922bf2ae5c54d2b9557566108316a9ef0ac4a7b55cb9cb6572c24d5157918a455aae9c6db0eae3b4aae8c03b02ba3b4431855cf807a100aae6d1b91d31572e00595c98c62571e097815d02215716244800eab874bac18d55c18af600faadfc2b120065142adec10f001d56ee6108e3b85ca38eaa82c2d52a0956e62f185d90bee462aadbc54108be1262adad0a31505017e02f800eab670b541c48366ab6302ec5784fdb87123f6aad7cb0124de2bfaac7cacf2b1e297aad6c45f001d56ae9ed8aa6a85750ac55b55a9895a34a2ad3c45d099956965b687d716cd568e19e831697072e0c56a55a1895a5342acfc8bf1049560e02b9582ab3b2d845968b1b16ea2da47e8914e9f9f3f3c5ba559b95de2af45828a2b15415666015802d07a5565e57e839f156956560eb8286ab270e7c7cf55918ba21332ac7c9fd0e3156361fc803eab1752fc426558995264d5457b558785620aa43cb558591922092ac1c12b0221560605d8aeeaaff21049ca87569a87350c425557d8dca1ceaabdc59b159155e659386e5164955de570859b15bd55d601e803b080155be769956eaae72d6c5998b59162255c62568deaaadf1c647398ab903922a72ab6d009109955ae2138423104955a619c91c2928f251c5b5556796b61f5c5ac5565a01a214aab1c33f2961558619f8314aabf2dd459d866b16a9554eaa98b32aabb2d3c3358b34aab71bf46045559840606e2769ced316b61b945ac5557967a38145965555967219ac5a94d4d9a9a2212aa9c66b1699554636f932a99d32104674554f89ea55362a38498aa9721142ef55498d3600faaa3c02f0a3e3f82aa2c2e10f2e1edc7c19431a5d650c2aa1c2ad080155060ad805b015954fe256859b09c626ac4ab553d805600b41ea54279192509a502c759140a4d72a9dc1e1066e0c724c2c64d1309335e1958cd6aa7305ac35b814f018554de0f895358fb61cea8a9c1ef22a54f3e61391030b724f3c2d9524785c2491aa99ce050b6616745975531890a13fc29f8468aa5f00bc6108e38a7fb074c9fe4d698b2e35a2a96c5f92a0d54ae16e8936aa531ff44515527a56620e2a92c8370631548e378874caa430b9417194faaa3f5464044854d1e2646e4a8ec1dd0639546e051803eaa33022491d55178142178aa8ac6f10e9d26ce07989b2aa27130c32b5511a9f61d32a87cef31d4d52e645394b8aa1b11ec760550b8d1e3a92a84c6f12771541e3789446aa0b0e549cc914906cd540e4779501924a03e25f1c7fb17c550b62f3942c811b1704523808ca3f71a4c8fd54ff858608a2a47c807291d53f60378adb18e22c12a7dc4c9001d53e62648756a9ef0a8c4124c038af6059460150eda47a0aec10b416f82de43b2a7ac827103e09fc16854f38fe622d445054f18a4e5152a77c4cb007d53b6021809ca9d70e3c06088dd130d53a600d8502a9cf200c45154e596222c646ed8b14a9c73bec047802903cd53866528866a9bf15ac26654dd83b60c62a6dcca71291536600f860d01d5535e25f85daa9ab0b1441154d3836206ac11654d18b363852a67c5511176533c221843f026a0d1c017827907020df4798815305d218dc08954cf8aa209fc017812f254e0dfc14f82e70f6a0962a66c7990f2a06dc12b52138fbe484aa65c3f5113938e60428316880f19aca65886b080e213c51c8a4318c227cc71c8cee880f19ac203840d1cc233baa65c66b14a2292c52a8ccf18c227cc4278cef08161adaa64c9f521ed531e4628c9aa98b20fc2f485d8a9870eec7c054c19152331aa5fca6b297b0cc456154b99b4a344668894b8a97717fc76354b9a53a21ea84bc47b212e4f8212dc27704b552de19d926086d30db41b482db05ba0e641cb8ba8a96b075439554b38c923e0aa58c1d3062932ce51586dd196541ce3a790730ea50946128803ea95f05943498edca95b202444e54ab87060574089493387620ebc0174179926605e2a54c8a7294f3694a52c3bb1e2538de18a8e3706354b2e45e92caa947220c6648daca65b09bc996523d84da48f2a50c113005e05741dd824906f9527e3f787f1007d5276a4e8a990ec22d62a4ec7590ece2a6aa4dcb5f0ece2a82a4cc26f240d4a5e1c1837d02ba4a5aa4bc59b292b480c42754938eb2072c612826f05f152463fa948f8982195aa46cb4924ba2dd2a45c6dd0eb21c52a44c7b50f31521e5258c61080a))) (q (q (ReplayFast.packedGroup 6 0x5f1697582e12f870dfc1be81072f715f0652189f3147627ec0ba935f0d7a14e4a4550f1a1e2220c147829904215efe2c286bc944b1bfc51257bd8cde19c45ca934717615eee0f887e326b95ee6126802eaf6f2eb400757b5947632949a357b3994a483a99bc2bb266d5ec63dc9438a71b09d49c6525fa68e497abd7c79f10cd47d68fa886aaf5b11f43d58714af57157c28857a9af4228ea9adc9fb194a4d6a2e2c5630b8a115425957a791925e960c58d68af47072499357a1994a3b12bcfcab715fe37345ac579daaca5e6e51d9799994a2b3c56997979d8a2b5abcac09501855e4e25d800eaf230cbc1988a66af1f2ba43eb8aea97db2fb46e45693ad262a9abc6c31f2f0a3fc2bc5cf2315815e2650c8a60af0f18c409787bc971318045c4519f83c21bcc8cf872caf0b021418e57818dce1ce2bbfc12f0c6139fe73f800e9d5b236c4e1977e92ef25dc52f8365110608d4756414f829e5e02bc1c39505aa0d92bc0c14501855dfe27284e70a72161abbeca3b194a591e435964715815dee12a800eaef30ebcbbbc27906f95dd651d9773994a5dc64338ad6aedf166c563576d9ec634cabb5ca3b2ed33294bb3cd3315855d9634e8bf0aec72c642568b3aaec300fc1bb85210c615d7e3fc8824ac1b162c4124cbf98c232fcaae926f2c194ca61749328aebb078c5e3575bad02220abacd2eb06fd34e669c8882ae6f0b840879736aeaf12ec2345755ac861702ba9c10f05260dfc3189485287204ec2a1865cae57279cb9581e4aea30ce4a9751eb8fe247aaa1cc63528715d3e2f89426ae9b0fbc01f53f5a7ea0792ba5c5250fde1e52ba4c3ed2dd95d1e1d290c2ae8b0e9443553b1910a220414e8b6d162a2d449d88866ada71f5cb698de8ae871f8c47d574183c6570ab9fc63b2b855cf61499484ae7723ec4ac82beae73128cb9c48f9837a0b5c0f788f8a7ab00b49ea57399bd62b4ab9bc6310a864bacb9accc507060aa412c573399822ecab98d2b710715cbe14083d6ae5b37ac568572b85020e02b94cd33160d5c9e19d8a2eae4b00fc0868630ae471fec450572196060e7c55d571f907e178ab8ecf2115b11b3e31c86d10d9e457c0175715ae2a2cdab8dd2eb05c25a929fdc83f27f55c6636a8442ae2f2ae46998b00ae2b2dac9a48b26ae27570c17082752db95c4636e8d20ae1f212cb86ca3b2e173294b0b8ad6ae131fb45c657078dca1cf2b82c2770f355c0e499838097f30eec5fc57018fae3922b7fc0e706a5521ea438948adfb22045b956fba90a5be45df8292adf30b9c1248384ade35bc455e55498d2e5522b7bc6872deb1a2c01f56f385c220e2b78cb1916562a845af896b15055bbe17083ad06765bba83ad0751f962ae283acfcb20ea2a72b77c37d053e10fa942cb15153a2cdc55c8b27250a29fab76c2c708855bae7628ad2add32c445918b332b422d62b73c83506f95b9636f8b6cad4f2db45808b5114fe2ae477296231f71376e36f96a71bb552b642094acadc745ac221568fad1e2202b70caad03922a42b6dd6db16295b7e3eb8ad0acab2104b2a56dda5d60df2b6dcb2716c62cdcb6cc59b1b6d5b5e6ad8ac4adab15b42bd8824ada7297c3728a091a415b0616196c0ada300fcb67c83b115a3bfab66c7db17655b2e52f96c9acfe22021bdc37b0f353d0e1738f42ad8f2f041bf56c5826e0182b57c2e72d5d5b0e0b9937ead8307dc15956bf95361f5c54e561d8ff622d4b0e56bd96d62dc47398b5cad77041c01756b9821a0e12b5bc2e9107145d65ca85a722e95ad637e93b2ad6715dc2bd8756ac43588455056b1acde2b22b57c25507095ab617083ad2ad15aae24b95c29ce739cc5c88dda9f9300f47e456a996b22a6c57f8a2b156d5a9e5c88714ad4b0c6c18a8341011d47c641d88af23e14fc69f88948ad473294b4c56a194765a7e652969d90d62b5ab4dc9491a6e39e2a6dd4db10955a6643595dd154e34cc56d5697abba59cc5535695a04a1cf2b49ce7915515936b268880ac4b2d3c572962515f55a4659b8e05164d5a3e44296230fae59f2b46c577099d5a2e031831aad13016c007568794725a16630968391025a06568967f8fae2b4ab3ecae907be2bfaaaad55516e5246648c8b2cac7f1b2422155f9ac7e39e4afc8ae4acf72b943358ae0acf304b47585677803a0d3c1145675acb200bab39c39f15b559c63f688a09f2304b47c8566f958a36dc568566d964a2c746db8b08820b0414007566b887e110c1a18f30acd355ec5635203a406212a131c2631099599e1a98a2eaccb0cdc18c56638f2a0aac3cd5661865629aab2fc799007a095ab2ec1d10371596e95080eb06860642b2cc805048e1e5ab2bc10b001d54a64209528acab20240fd8756aca7077418a56518aea3b42b27c27706355936564964b8cd62b32b24c0ab2bb5591e1ca8aa4ac8b177cb21c055001d094638082510f2d590617181d72ab158e6080810b2c7158fe5838af71bd22beab1ec247007d58e6b1c802eac771fac70e5639a022003ab1bc059001d58d6041800e81030204007563396762d9c6db8b18ac633b8c552562f966e2d44b118cee97072e0c552522f81de28c491780ea9f9f2d845b78b751f9e2e44762562d959e2b4c7f78fca9b532bb45ae8b6b162e2a7c5b88b0315761b7c3d08da8ac572b9c1ef8afcac53153424d562795de) (ReplayFast.packedGroup 6 0x1f5cafc4b919d8a2e447e559058cd6384ac81cb2b15ea2b7c5938b23165a63bcc815901959e640458a8b1b15e62b74c7999038f424ffac80cacf15a611ec3d08d290fae2b62c7ed8fd159155be23d956eb1ff002c05358fd9da62b64b3f8ac515ae348450389fb2c5a2b1c23d8aceb1f71764987945eb1f315c4a2f58f7967a1f5c59b58f5a8562afac79cb150fae2c6ac78d56716c163be59387d7165963b650498ecab532b1c56b8acf158a3fbc23d95a8b1db348456258eb84f60a042214d419a8237f2c74cbf3007d517ea2f8630b0db16d4038986ca19b433459c58e78fa2076439658e583c61cb2c71cae515be2a9c56d926714d963862ba852ab1bf2d440ba8a7e9d33003437a8e98b1bb525c57b4c2f8076002c29081110c6103ee61780fab1b72b1c5528dbd14d535e64558d78b1b32ad436e8ab6a8c722dc95f4fa990063ea26f8c57928c5016e02d98bb1be15e1e9ea85272f0e53c28cfc337233d635e29289f4b1ab2ef413b83d2b1a7055c0b080ecb1a30cdc0e9831cabab0cdcaea4bd98a3e2f62c67c2c9087950b6421942cb19b228cc65c03d00760feac64c7fb07e62282c47c3f9311d631e3e49484b18b0934a4258c38de65d2ac60cc81104962fe0318dfd158d62f60f19484a9b7536c56058bb8a8618c2c5cc7ed0f661bccac3879725361cb2964cbc70f9a4b22c5bc2e92e795dfe292977f3161616e292985ab1131ed4c4458b5855218a4a4458b3914e1fb43da9889113562c67c1974ab0971b744358a5113fa5eb45258973139a11ec613914f0b6616e43d6882f0b3e0d9c1b2811d0332612a799c8431e6562be7628b3ab15b348c5e35797af2e212abf9d7f30b8d5c5623d9714b1572f1c3e683bb17716296c528b10ae7b18acb9e5797af2e2b3ac54d3d52e6d629e517831903ae5212bcbca3b194a5e5ab08cec52c2162965ac8b232db22ccac51cae915c22b74abb8db6b1432c9458e97111611627e01d803d0ff20fec4505251801600342338e98a2eb259c16a83250712433c4e2925122e962764258a3b31373294b0b589988f63a120a7c14f00260af2c4bc86915ad62561a18444b0570fdcc155893abba21a2c48d423114130b66168aa4b11362245e3588fafce003a75cc10f1d724ca2c46ca3b194a622eb4c8ad6b11300a43f6883328ca09dc5dc588780525212c42c835062d620e35b9872b1031a6473b587f87ea1a7c4504edda9963b7444e587d967661ee57b894915c15ff6bfe8b18b0f35d9401f58778142003ac3ad86f2b4561ce57d894915c961c60f395ecb0df01ec00757b7849a61a4bdb586d80d22e9a6f6cded24dd407e417901eb0d7190c3e04a598b362962c34c24d2651619e3208bc510f5619615381af0409296682e8a58b0c720bc2da586195fe0c9455b585f8c0e0cf404281871f3161760ee802eb0b727d4a4254ff83ee53fac2cc2550371615e0988133062d3cd641a8f35256561565368a6f12922a0ac29c04900e9614641290190f31613e2d08072b09b303c007584b91de54ae819952b11995fee3db97fab09323bc5d888fb137a05b4bdf584785b22352c22c2e7070543260b290c8b0875f841bf584185520dfac1fc2d5126d501616387f128094b9e14192e6b07b27fc718583b848a0df2c1ccf830fe2400ac1bc93307da110a2d8c9fb12ce16c44e258358012023a4eac9d514755ade19b81dd0451385e70b96b6b0672c4c7a38b14b06306746e7582f88ea3a12c16c2f31a8560ae7fc800eb0530e241928410b04f2b8416a8aaeb04b2b9416a8ab2b0472c2c3358b0eb043054c01f581fae022cda883d1071581607655382b71551606e7e2800eb03324ccbe15817a20e212ac0ac2f30b6d5f36c0797ccae870b3c19b88c9184210fa9e7d2570d6d0db63aa8b91232d073623d86dd2fb6453c3d6836d2e86294452589fd139a28244b981cc86db11ec36e8a5f14ba27f44e68a0912ea073661385b3039a167c0cb819926ba21fc2b3836902960db29b8c47b0dba19bc33897db229e4dc43d68a5113fa27349e753718dba465c7bb88ef11f61f8cc098a0714ba4dc2c09c47b13f631b49e757f58f725fd2ba1c66f0ce2443cbe688ef2e86220ac08c3b503ba0b8418a580f8f5a437a63fcb9310950db641785a1039a065c0cc935d10fe1f8c1b6836511ea047c63f580b8e025d2cc05538b83764e2aa78c00d0dfe53c2c06d0331d09602e01f87f104a160264648d12b00f2b9472c8ab2b00b060c36a949f2b09600e1a1818b088d600637f852713e95ffe574894915fd57ceaf98adeaffb2b744a48af2aff7147c977575387b20e12a0ec2e92ea6507401f57f98dfe149cba591eb2e495136a26802eafef041c318543185c250c401757f5876a0b2c12681dd050d5fce85a97f18d6a2ec42ab97ef937a5f7abf6c03f021a5cf2bf5c10f05d25d4c65883850d36094c01f4ff98e020b9c7fc57e9a5de3d0c28f8932afcf0ba4ba9525f87c2497a6fdc0271762270c6fd57e58fc212c439c4dfb972a16146fd57e38b0a1ad298ad1270f5a4c52bf0c3ed2e995f7e5ca85852fbb05b435c57db8f564c54bd657d9a24e2e448e2559584965652babc6ff0a4e5d5abebc527001d5f565728e1114d95f4e3dc9484afa301f400757cf873241babe6d10f20dd5f2e14f8798af930b34a1c57c78fe20b1c1f694050885)) (q (ReplayFast.packedGroup 6 0x2b04a0dcac3018229aa9b8c0fb115a416441d976518021fec76393db0faa34d476993712c2d4f6e2f9803f02ba0584c8c8630a6e358c41fd937102ba141c318537194a2294c49c8a1926e2166c5998c07166d4dc65918c07164d29665ba8b3b2abe2962851d0a306922a0a912c323244948b62cd86dd12925a6c9f88a510fc21f8c33f89cd127223fc2d982db05ba48b29abc59b056e417452e4fd395e651ec58049318b361b744968bdf08f61d6cb88953f0e2a1f54a0d43d380ae04ac0474267907e641207dcad101f62b320e6c34910c103ee560993d107e0734430831f1262231430c8267017664d49ed8349157e636407d4267b27a20fc0e688610bb24f5449888c528de4b7498a8f350976362428285490cba04e4af68e0325250736c9e93d512622314a3788590be617dc0e68adf15de2b9c56e947b229e2bac3cf826726e22a9a133d4f1107e3f1c00782e5062e20e4b2199192cbd0736c9e85f70be624c4462861904ce64a49b8994501762aac55f8abd1552081c3ad81cd27e1099e56c8acf15ae24c446293d528de64f442c85f31e42099c41f83d3040e3f4c1c789492d36294452589cd12e62fac1b380f126ae3f1c318930f0a4e5c7cb21800f05ca4a4a9abd8f30eb6612a5f5c2d3105e2fac18b4fd38dba0bb430c8af30eb651ec8a781cd16021e7c7e98fc729e2297c00789fd05ca4d5c61343d3926223149ea946f10b217cc2fb83d31ae631a4c808139011e128c02a971e84cf64f42fb85f3126221644628b2b16462cb457a990314e62c241c7894927e20f7cb4d83d302ea1d6c5288a570ace19c43f1820713fa239447d841512b20af41358267184965068dd85c6b27b24c4462993d1581471e8e38b75160e2a1455f98fb85aa459a8e3d82305aa471cca05823955e2af4c9b8aa8b027608cc7d875b30254f6e18f8619326a651c5778adb2d320e7c52889cd12d2498c53683492c624f6c17c5947b26a0c7c05d834932521b74ca3593595be64d41a49944a6e34dc456f8aef15b629b4b4c994399ea498a9b8d94526e256d65ba8b052c4e56d29b8c2d52d3229444e690dd22ce29c43ad8a8526e24fc286ecaf321ba29baca0cb3b2abe2c148ec8a82a38f5a6452889390b36471c57b593f9c262c62498c93132820c7cc9f883f10b617dcca1994995d22d9c5b48b4f15fe59f453e97ff24aa0302ca1d941327e326c41f885b0bee18645608acd063e650c19f99290dba6514ca3cad901f73c8407d8a83160a428c55e40fb9e4258c4b4c95dd14a2292c4b4893918c225cc2d0926f23fe220c1b28367154a30b43f1823f219603eaca2cb2b165a29cc57a8aad2d32495489a5943958e2b6456b8acf1e4235cc561838f30962b12ca0c85d107e64fe5608acd2a5e64f656c993915ae63ec5648ac3282e3ff2c9ccb2b165a2c7457a99378cd64fc2c82c60b1d9554be5748b6716d255749f88afe9d972b645628ac9320a2b3a498d52f063e0cec1a28347325624c464d8ecaaa5f54bc16798fdae4e64f432e57278aa264e2a97c85d107e54bc76997272c6264acc9b98fd1aea2d84aa996e8ae4f217441a952f324219742a885430a9218c440f8829054a202c01d958302220024b93552faa5e0b3c1a2993b327b04ec09a8446b2773e0c32e99398a9220a2711c3951c453b2e05d8ae71ae63b2a498d631326a02ecabb8aa72b5624c4536593790c6182cb189935017655dc5458aa72b5629b4c918930b26b02ec56f552faa5e578ac99cf5901c954be9ea8c45067620cc41f886307a254bc305801b32423e0c32e98b129e2164c26a84feb2430f0409c9884aa5f311441f883510660cec9ea801f0c1e54bc01587b70a862f64c5896630c62517c3ea982101ca018c5688ac7159a64846ba8b110ec62a62c90cac91bfa27246308c2b1bd264845b05931956e2ab455a8aaf27ce2aaa719ce33325f002cc708630b25b360432091b8b25702ec574592995fa2b9c55a8b6116462d3453d83df214551b66d885b29d971b7405d940b15be2a2c56e95ab14da11ec4b5882f1d953ba655f8b1b154624647744059850651b402c8314b24f2c9c59b811b16a1649645c98ac80b301640475923864e29aac90d7111635647e1568204b23b2bbc5958b7532372d545418b05157a589c851565f8e02517cb8f93310af2597ac8cd30f2e3d27465968b3d13a22a12c76d8ed15911aa637b86a8b22f3084c8ad8570881644e0558060b22311ec58d527584f609f418d522f81120d04301922ea44358c48fbc93914a25a6262dca9315ee2abc19082d51c4526b69108a2a8b9f12b479086dd14d649d44d289a3135a2b0c4fd8c6d18c230ac69588e514b65f646f091f70b9e316a9c5c33b18424e2ac87c3271c45643619d8c21158a2b24bb786dd158e4e2e23d8cff05a624dc4fc89c9184e4e2c2db4cff88f60c5c18a8063037633fac85c1a7001d63ee57e955327e1608e579982327e1604ec09838f07be34c4c258b1c9a6312b4698581395ea641457b4c5b8dba5eecc8584ab17650f4e41f8fc7321a4c3c318812f27aa3e0c1e981e718b6515298ad8fb0bb9050e98a86dd2fb611ec9b89813184e3b2c75989ef140e29744fe882f0d6e5eec4428f1d12d6050c873590d907e3f1c1e8971f144a517cb21851f27aa197409d8c68b2171ce43f08bb2b21305d40625907ac5e) (ReplayFast.packedGroup 6 0x4f6cb4991c715de646c59551c7ad2651ec8e38adf16422bd45398b272bba0f7c0ba8deca7b720fc73b90592eca1fec9ed558185fe20fc2f985d9097603ec42d8f3b115a63ec851d6a715de2cac5aa8b05157a2dd4ac09627214563ee2ee86f30f6620e4394805d0356003ab53cf3b0c325a9c1a495e2ad4f471c5635693b1f62cb279dc2ff107e21744628f3a9ed34ba40f08233045e0b0c1024f3b95ae2b3456080fb05fe3cec2fb8e2b003a5a4cc7e96a715fe2da4b3e8a7d32925ffc1c78175065a295c54d88e51ed15a9e07d82ff1c565a4cca596a732cf2b4c3eb969b1585658e5378a7f0fae5a6ab53d8fd15b13da620a81e11ed15a4e17f883f10ba231417f80fb1e7617dc715861932c663f40ea98fb238e646c57751c7a8f65a4c57291c714f15a4ec7d969914a2294c5258a5514ae273450c8c6113e62394870968f2d4e19c437287d72d26659c56d926314d9659e6308883307e0f942cf8b95136243ec11d8dceb1f72c1c55f8b7515e263ec542596385fe03ec79d85f71c562cac56f8b2516422bd45568a732bba05d419198fd165a07541ef8ded164d63f617f883f21a722b442e42ff81f6434c17f833b31fa231c64e883532c6659631a8c20b2c70c54cb0c1e3287137762d38ddca5d3076c97458fd81f6434c17f833b188a20ccc908d030cba53a62a68726a45b29f472c8cf51b7d0bfe86980fb245a2b5c41882ff159120c665186f30f660754c6187270c0a165c8d7995d29d10bfe5608ad1158e58c4552859b1946231c1ca8a6b15a601bc3728831126e25bc4e48ee105fe32d454481bb08d632b4419872aa827182ca09522da1a603ec916995f31fa2b42cafc6f30f661c9c0ea95e332bb2314a1f82cf09ea20a2c7ed0d32c6248b4c7e8ae515c255dc5788aeb0cd63bb2c7ed0d3245a63f2cadc2b1101563f605d952f918a0b3c1a298fca45b231441d953f20b1434e8698ad683ab075401a52258c12628a869c0fb245a4894a9788c3282a652cc9a8ac115860074cab8ad915922b1c2cd90d315a1655e0f0833f32ab4ba4ca6c233045e0b1410250d394b6434ccaa8ad3158a20b454487d70ec663b2869c3df071e26245288a5f08224ce444182b50f3e434ac9ac6090682218aa97c83b23e222bc44d82b120f20fea912d22d244a03ea01ac6f30f661c9c39495b700694896a9794152449628e1a48862a44b628c41999191eb2550491288c30c12218c1a4801f01ce061c0c08d0302221c9c0058d92b23320cc31894392b6e641e3e48726b147230c42d8609244b2b0cb188ac12bba2b1c552922514d5505646186050b2e216c43186d9106650540c39439182e340c13d8828aa5f230c41d91f11a6a3004bb287fb32ad48b656b98a3245a54bac51d935245a653407d994b32322b945708af10cd6641c62398a2b23303ec91699453231652e37987b30e4e1ca4adb81e303b65152ca2d9450de6652ac9ad94d245a03ec56080bb326a075637987b30e4e1ca4adb81df03aa5152cacc83b1d8e22b49d3595787f6057474c595592721b94569595383b63052ca8d5b72cc7598c94d879ab29f0d2442e594d89ae48b4563994d15ca2bc4570866b15b655dc7ea8a5f14ba298c4e689d9194a27cc70285c710d64a4429c84b1074251a2ca2cac312922944ca289cd0f661c9c2358e05159165369168acd158625245258c6115923ff456c594bb28a651e4a48ac2b28b292c630990715b164f65728ae115e25a643358a4b327331847ea5935ac625a6494fca5114963184c838919253e2dbac8cd93916413b06c8799191d82471ec12993c9d8364d48e386f30f6620ac393846b1d8164f6aee8afb244a2acac9ad699238e292c3728c612c5e2dbac8cca7914de29d4c9b8a84b21f2c8458e8af5165a2ab453983df226a41fc677561986823d2a760cec12d3156a61a48f4aa45b22b482c883b01f630043fc87fb1a6a0fec0ae8e9920f322b482c883b10ba30043fc8d3502ba574431885430a561bd441c83050e553a6631885430a5664bc74c40fb81f62b5a711c8c30c0a218cb0c94149947231c30490788b9f128c2bf84fa81f703ec461922d063e2b1c2e793eb06760d141a38ca3159e58c44988e232aee2a9c5458a6d18ea2b72711c6dd2cbe2c2c5578e23152524c659a8ab7153629f4c808b128b9f03ec46185cf107e17bc42d45cf95822b4456780fb245a56a456486dd158e230c2cd85cf068258c44e28a071262586646185971ad20384282850308ba58622e7c59b11863b1c2e794159186165c36c81352872063401d8039282a643641488270f72202aad4c0fb245a2b1c56488c30c0a18242cd95a90b9f2b64b2f9631067e2b145448d730b9d56a64618d3518021f54b2f9631067e35ccad4522da45a2b02c80c59b18eb0c9c63a522db20248b2c82d90f1525640e16782310466069ca4181eb088e0a0c7b5590195a22b3c07d88c310c61824302801d309617bc6b98ac71592597cb1886353219612e16782310466069c10282af055a209c36b8444acbf1b742cd89c5140e24c64988ac4aa7f5d94a11522d959e03ec5638ad11186218c2f7885d10762b64564922d158553c64588f66a8f72ba45928aff156e63ec53e53719626182c53e40fb81f620ec45690592eca508c56b80fb115a416441d885d063e0f6469a937106822b34b0b8a5711ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57dc5b4967d056e272c52f8a5d13b225d408d85c706ce0d9422b908d223a068c8294f6389f22cd45928b4f15d220ac32f82ed16ce3d8cca8992b245a43d472c8f4d14a22c4c4e689d91c0a13642e34f6396ce2d3c574882b15fe34cc52890f51fd627344ec85c70aae40da27cc2ed0dba1b9484884f91ec62b9ccaf8aea9ec7424427c82ed1d8334c405d4e3f9ec621aa698c8c5068a0b3c7d286ad02ca3d9227cd0910dba0bb427c8ae71b0264f457744f9a1221b9436e882d105634c46c084f91da534c61768d31017638fc7a68ec103aa4a7ca25ce5916d93b065af8b6130262d3271fc2ed32523b0471f4d3195be2bd458e8b21165a02ecc8783df1e9a34c45845091b2a242428b3cd8328963b4a7f5c82b05da5a6487a8a51139a27647f585c6a123658c34f869d2bee22b441d86e50dba20b436d9167007e1fecc8182a3212265be4138daf9b5e2082cb6c6dd159d57de456883b0db6360476987ed0f6a57dc44e5167807e2b5c569921d15fa459c53d59638d3e1a7436e86db2af22c8c01f921d90764874c81490595a2658c482596b9e1a219a9e4c3f32791658ecb18ac0b2d30d1c305921ab2c73f04cb18ac6b2cf36fc5425963959263f456b59518d3a1a7cca7c03f10760fccc81c8ad31831fec44e4f4d8c1600647ff86ad02c605647a655b5864629aa482c90515815686379921d8f66561a482d8e7158e197c482921ca6af2c1459d935716e9487616a8ad91faa297cabd89389c7f56d45aa4cdf9b022b5a482d8e732062b1c482994119bd316e585838918b5337e32f990305aa2b1c34e869f19be22b43208643178e16646698bb904fa630266fcb3b2b422c62482c8ad0d3e1a7441d8e3f158620ec16a8389120a2cc401f8a7517c60f6466f49058b360e2416a983f12ca24145354e3f85aa2d545828a83007e0e2466f87fb1c7d360645c8d81243a38caca4c8b9329d65063058ec6b237002c00682eab2072b045638ac931fb166c8e658fb8592077c9e043dd87ba56cac73c0fb15a933ee2c98cfa80e301c42da52cf8b3a4b3a944c75d251123c63ef88f091231484448565b8032596aaf0c2ed2bc1528600494a0800f1ac4003487990f23efaa35c3c128d55c463ad9710aa3f0cf4a8f58dd8b3a18929e5c843279563263fe98810df24934675884311361a8c01f82a90f3a561c2a28ce3287a1d5ac61c8bd1a463c42946c75d251942862b390a0ae6b2324c81541d821e5072448c3f91121596e300965aac8320ccb2055f990fa57e284bc59b212d337e1918cdeabc30b54af054a1a942045a4a2c75d128934be2588d2ea8f718dca3d557f85c25cd2367c6350d9d533e37e957e90f321e4a675481805a5202a35c02928d550163ac9372a4cb1d8c93251a785c2469a365c6cb28095dfe34e977eb073229cc4f56ef87da5bbabddc75d2f755e36bc69008ae2700b4b8955b9907e56e2a9bc6e52a6d515e0069456a8c31a64a3053a185aa4e827fec3551ff960ae0149838af572014c1554638d2a518ab5bc2c92d6d23e637488f8aac70b8cab14b9d908a2e72bc3c75910a150d64209434a7cb165c9f24c41908a31027f1c7011fc55c7e45a98c8ad871bdcc7356798a6a5eaaac8c5772b21537617194dca87700f4a1d45118a6a1442979c5bf25e54af642092bca0971bc4825437386e659e2969c28525a5473616a91cd1cb14f061a193c0a1f31eec87c46b382da1accca056a78cda587e0b686b6abbb0f843f18888ab9b19ac7a34c358b4e357451d89671b92291447289fb07120b541928c352926070c6ee890712b25b0c03a55818f66630aa00ca5127b758c449c539580de36aa79dd8dd16053a6639399510e51274676989c492ef20fc2ee94012e3d0bfe2b8850281f70bfc07d88b91e7613e43798e3289f31ed445c887b178e09dc5d6863728f6326c13e8fa309aa20843f882812c3e13e47ad860b0406216c4318501106620d406880db0f3606e431695da89f322e43da887b178e6494b18863728f6326c13e88210fe220a414083871f822b04b8e9395017620cc41087d5105213e418f8ac7154a27444bb8e99139a20acc6d44f990c613e4119539590ba216c1a584f9045a081438093949e7703ec31b8f3a9b0322e46c087c51c661bd45e3828104fa1cbcaa788289e7703ecc9288b905fe3ceca3d93db158151ee3208643178e334c43d827d238d4f6e7ad80ba9e7703ec7e0992511723cec41f8c9b10ba0d2c3208643178e0b2c66991c790523e8c2cc4f3b81f66494b1882ff1f8222e4560971d1e7636043e28e3310662f1c42d827d0502183c41484f50e5d3ceec9288b901763f04c878ed30c862f1c66982cb10f620847d1838705021f5440582af04560c7c5528e9993a2220c52f896912720bec2cd806f14e90bfe07d8fc1324a20ec4528ec920b20ac41fd815d05fd38ce32087c5236d0bfebb298b30c623a6432086431c6614ac669800d08ce57345dc40fb85fe20fc6428f3b01f60bfc8e383450676578a8e3c83f1162428e9ed885a81f72b5c07d82ff107e3cec8e388592b0222b48518341063e51ec5685581af0e63eaa3dcac115b22b0c56699632217252492a910aa38f2b5c07d90a305fe20fc42d85f332964f6c5608ad132ce2b62851d5811e7603ec0ea91c7115a428a8e3c0fb2b02075479d831f05fe20fc30c885b0bee) (ReplayFast.packedGroup 6 0x5e063358ad89a3b347452f97ee9a3b347456154d1895e5e0268ec9d9139a2b1c2cd86b31092099ca68981315662afc6c0811b157a02546f48dfd267a018c41b86f50dee34740074cdf99be1acac09cacd29a21acc66f839f10d6292c63097ef9bd22b62bd5c03f2ef71a7cb9ac3f9113d345668a8b9eabf72294afd417182e21adab16cd331a6e37a2b11c3f92c5948ceb1182e9021e48cab16c10d2d5e00e434f988f2c57149cb925623900a094cbd586ff0a4e1e72afbc3790f311ace42482670d664b2645c92c891a714943f78fc530991ace5528ad715922b1ca688ad90b361acc57e8b4d2aa6475c6998a7b14a229544e689d913e63814c5285c70d6a11ac30585ce8d67166c3598b4f15fe34cc5288a4b139a466c6308cc11c0a440c677847b07c2234a359c6b3159954fe442888107b21f547fc46b3958619ac2cd8d3314a2292c52a89cd13b2466c63089f32206577435a86b30d6d5346424826727b720ecb6788ad2eca51f49ed54878a4a5fdcc5848d38cd6166c6998a5114aa27344f990131c0a234cbf754698072043431885431f6e4f5432e838302725074a00852b001a0962a00c5272ef54f6e45696cf2b1a41626dac60510c51b1607d868b0d0e0cec46386892442218cca586c50d8636d416384450562209a6dac80b080636d29abcad1158e03ec34399250d120cec463868b0cbe4d5c59e8b3b166600fcc0f82c70d966594223535781f61a1c91099250d16197c9ab538b9842111a9abd96d0b362b5c567803f158a0b1cb6c847b0eb6275c9c58ea113f600ac2ca87d52c5a4c167c19584a43b48745605221918618142cb886325ba4bfa90ecad1154a64945648ac701f61a24343868b0cbe5c7456c888514be2b0c01f8ad713b24fccb6c879f1ab22b128b3cc6d194a4c14702503d916a3b04bb28bd528466302760c8b52a7e227a28ac1e132a9115e45398ac84cf099c56a42098de60822133c4570a2a2b447608ac9324a099c56b4db5918a0cec622881f106a1f1cc8b8d0284cf36d407d903d1f92100c356857b0ada15dc56388c50676197c1338c451a62218c7d2881f106a0b343e3975122cd47e67658acc84cf2b1c6da80fb207a3f2420186ad0af615b42bb88c50676197c6228d3110c63e9440f8835059a459c1338acca2cf4b6c8b3854f070e64540174db5958e2314c92833b01f605940b18159088211141c38ac915ae0b3c07d865f0b36459ccb4801f01ca21ac0318db4a2cf2b344358a5114aa27344ec89f31bfa434435b80b114d542463058a7aa07b654407d4ec181f62a9cca88ec08a2b145456848318aae51a228acac10a2a115c4184feb8dd21b9c36e838f10d6294452a89cd13b227cc7028dfd2db2434435a804323f240f2418c0fb0cbe3fac4189925158e1b74848994515ad42465af8b6127e22bf2418c8311b0263627f5c0fb0d3a1a7c372996d0db600fc90e8ad28a2b2b0422b8515158d3b864eb8beb98da32944e28e0f17d5300e2cd894914a229544e689d9127227cc7028dfd22560b7416d90b50d6e23340ba890700e52ac60ba8f0c8a2b03ec32f85151562649455f8aaf303a166c9ed8a5e9563197c56b9487158520c655f98231565145628a99251549145607d851532b203ec456883b3282217418f8ad70d3a1a7c456883b1062640c01f483187b2300c1fd82a310621e7c410483190ce295c472941b1599145655892211579116e5a98aed1fd62dc222bc1a315a90756c5a8be28347639c32f82ed03461a2c343868908b60754574803f0dba1b945738aeb10622b9c5758adf05da14549ab41d58d0e197c22b8ad122ce20b436e86e5158e42441768ca31dc207545694ee1803a0bb45af8b33162229ec1ca96d913ae259c7708f65153124161a2886288af18dc344865f08ae2da457f93f116cd115e32f868908ae0bb436e86e5120a4d5e9ab94d103aa588c59b940116295346b158b33162250064428c472db14d5e5b081d516dd241632f86890d0e1a2c37286dd120a65b494f879f0f662db49f98b00a53f356401f4905807e2d845b785158f66356222dd8e703461a2432f845b164a2cd45748b690b36417452e8515120a3f045b34905918e2c9459a859b15d20b5449b8965072a328c53e806f05f642c418f885c8a2b0adc57f445bb1ce068c34486870d16197c4828ae12aee00fc22d8adf15c20bb48488add095a58c4a68445b95e22b7c30c863715b60a2494f8add095a5b64a688d2f13ae276416b82d918da297c88a88851e8e0f8c46d8b951372234428a846d08b54a7e56d8aef05da35643cf9401173d24160d18637120948b69a8885a9ec70d2c431490585aa639c0d186890d0e1a2c32f8905158e3d8c59d859b12ae258cb6c8b192123328c8294f638d161a1c344865f05da241456382d519463d8c56490530b36255c4e28e1512c6297425698a5163620c4c1950538c0a165ca1f903780364bfa7b1c705072a0b5417698fd007e29d47b18b0b003a3d94c824f638c0a3564a1f921b0f3e3d8c5494f65868a5cd4a1f490588ae241459e8af727e22cea7b1c31f13b924162cd82d505da4d5c4ab8937138a258c5258a5d2db2624c01f879f120a356646185971ab1241657982b7163513e6162882088af2bd459693f11655068ec73865f0c322414415882d09f22d3c5928b3515d23d8c8b38aff0712)) (q (ReplayFast.packedGroup 6 0x24dc5ef88e113de3c74bed892f095e0b64946552f906a20cc2cd8ad925b61f549b382cd2a8e00acc0c83d9282e33ba96dcde91e9b297c750c9cd31b5360e7e0952e8343037442482671b063a847de83ad0676076c0f18c45118a20ccb7781a12afe500408787c70e4e123400741a183c6076cac082090f66068400792db007d2f263358885179237f2750c84904ce4f6c06e8d831092099c7a68ac7159a3a84568539b868e183a750c8c515a62b643eb8de91d42297c41989cd25ae21727a6c6f32b0208243d991eb0e523d3401a89e723b212244999329007e003c1f797e89e9b2314167995d213220a2359c9cd1b7d134e31882df820e197206ec0dd1591068624695c12f890376563884904ce4f6c16f80dd0d666494269884904ce0b841aa861915a22b5c2cd8ed3159a06841a08acf1e9a4f7c4338a51149627f44e68c611c0a404c6fe8475008e4e6c5518a8500da4a229cdd5cd15a53d363d08ad285bf0374359992509a63bb416f8b2516422c8c59698ef164e2cac3358e489ddb20ec4568dfe85bf2b44359992509a60cfc06e884904ce0b841aa8619159a06862cd8ed31e9a068456b8beb10ce297452889fd139a37f4031831903761c5c56c93630e6a37a20d0cf4d03422d443d08b5483433d342cd8ed305da06847e887a10f561eb43358b0117d6384ca0b89d713de5774bf941a18b362c145ba955f16da569469788811dda1e943d18a5f14ba298c4ec8a1513e6046c2e390b5009a12bc47988ef05be26bc0d08dce9e9b166c7698b4d16c22d7cc78939b1bd1134e42482670d6628949ed84d2944b0b8438082551e9a55143f7803f021a0e0cbfd92ea89a71acc424826705c2134c419981b1fb23f2442482670d660b84c9284d310662894c0d9561293e3f640878401007e0a4c1bf856d25a658661688822aac33f641708f87311e43aa7ecc10f1d7251343184a2589a620cc359884904ce0b84bfa981b021e28947e482530c62147ca184a259092099c35982e101ba649426988333036043c19f86ff144a527c200803f2f8a5f9c1bf8d8925a6162c32f8fd7070e208c5638fd92a4a018cb4e4fd98db60c4c112806109fe02542cd90d113ae2fac5b3993f16bd289642482670d660b84c9284d31066606c087833f2fea5582269c6b3324a0374424826705c23d342698a25021e6134b05883900765dbc7ec807f2d8a2154b0c986905a264eab62c2e11e9a613401d810f2ede3f64031985906292896269884904ce1acc7a682e1324a0374c0d800f0a4e5b1401d93d52e4a079c168865f1f0e57b4975854d144a128cc9d8855145e018c5638d2d8b3634b2269c84904ce1acc7a682e1324a0cfcbfa84d3021e6134ab0c03b2ede4b6c7ec9561311f018cc2cc387158e5a766fe89cd14a25a72c26c10f080200fc1bf92d32e954b6e08782e100765dbc7ec831326523e1c96d4fd9821e01847ec941caedf01ec04f806089a7212413386b31e9a003cbb784d29e9b1fc4129954489a7149c359884904ce0b84b62803b2e4a197c7c392eb17b215343ea8a250946134c7a685c713b227c452f8acd0d6e37a4b68cb0702ea2a12b62c03f080262c401597c4ac5b588c01f5619821e0b84975830f0a3e01847ec8630ac174e340f382812651513628f92eaa5b7043c17097e70c620dbc28f944c81bb212413393db01b947663e38f2699771bcc17081db30b1037642482670d6632ec8ec80dd25b6582c37b92b727aa0b84b9b810f1fb255fc1878060ac170b84b0581db2bda305ab05d5fb29d25002afdc02903c6305aa00d2eb005e041cabf52db81ba1acc8ec884904ce4ba4afd802d29d220cc37a88610c1e5004249859303c24b6c7eb9737001d57ee17092eb25da0c5c0f183d32afd53a63e394e89d43166c56b8ad315a24cf4ae640dd958e2b6442482670d663f0c3e3834123b20b84a7486db10662184b0c80dd159a19ac750539b97d62972750cad315a22a2456287d70ec63a8206ec1e132ae03749cd547d8b2613faa00d2ed27a31f1c7c651d99092099c3598cbb05c21bccac082090f6647ac39481db03c61534be292eb005e57042008f87001e01fca0e4fc386823472796c33f28f1347617092eb25da0c5c0f18085005d32ee170992d077257ec68e88730c862f1cbae96a5021e4ca465d82452c161cba68ec6f30f765d7439446b38d662b2266fc62d07011ace359884904ce2b1c66f8aff156e3474afd8b67073e21ac52889cd27a220ec76396cf115a2174bb280d301c600fc34f83f91e5934765a78aff0b362da468e8d8116ce34cc5258c61198233bc14e91d89a3b2da45a78d812c5a2d9a66fc6b31092099c68e87d51b02337c7e196d116ad3f0e3ea87d71f862d443d995810e5247ac3ca8797007e09d408694012a8e0ba4a348f8702c65b1266fc84904ce1acc68e8d81158e337c5828aa927b61f542cd8b070cd61f8c3eb8b010de61eccac0820923d61e543cb9167007e11ac4eb813d280238142e3804113921cdc8dd82d7126d337e42482671a3a51f466f56d198021a7434f96d0a8fb20ec3ea96cf115a3004bb2947c99bf2b1c68e8cdf15b21f843f18aa523b319ac69991d914a229544e689d913e6440c08d96a71d9d60ce01f869f113d347668e8accb0470a4c12c581f86962172c09d94115895fbe3078ec69a3b212413393db1a39) (ReplayFast.packedGroup 6 0x20fcbf5d12d001d5a1634d86972fd60fb401f547781ba20fcb42912d28ee1edcbfc800eb0333f0405257f381ba029441f8c43868a310abf4c20504615d5e06e883f2de24f54bf3969d014e25dc2f18631001e041c232845d0cba1544393569d807600e4086972504b2150cb815685afd6043c1f783ed196200faa3bc65d06f7041cbeb8630814b029407d865f01ba0decc929476a8f75ffc5b35477ab822b647ea8a6313e629746528ac315ae2b3486bd85502ea620a739d70b14b90dee06e80a501f6197c1bd88b9193651ea1bdc37b2ac2578a1bdd693323a0c367ea96a314b9050e7628afc814b050c06e85f3014a20fc964886106f60b8496e834110720c3496d84bf09763f64aa28e1715ae1c0c32f869b007e06b4a3b838725d6164c86b846b2d0a2da45518b6f16c21d74739547785c25a94083905a9fb30b8441c912d001e043c7ec869b28ee00fc03093d1861e416a186c34105c217cc41f86f30d521bd4aa2800f0d2e1a6c087803f20b64bac18693d086f7050c06e85f3107e218496480a506960decb4e8ad715b25d5c32f968314ba5e5665297f2aeaf17cc41f886125920f442ee85d901a212fc25d90d70b2614ac269569da59217cc41f8fd30d2e1a6cb4e96f1001e1bd4244909eade31bdc9d9569d85d2043c01f92379f6e416ec2083829fa717742ec80a109764adc9d9800e86f703740a185f3107e2184052834b25925a74896837b0cbe1a5c34d8d81001e2b6482d8ad69b031bfc29395490fe248da46ec38711b90dee1e885dd2eae61da0a1cad925920dec6c080dd014a050c41f82e110722b5cb7897950cbe5a0c53189f32dde2bd47e98afeaf2b037441f8e1705c220e49648fbb27aa119438181ad036e3beca1888590aa21524b80c829103e0a94168446588ce1194c3356f1a762197cb418a6313e62b0cb77cacd2cff1adca26c17514d54ec637b98a9256d0dee06e8143107e0b84964837b225a3f14c2c86970d362b5c5638ac515a22b3c007803f229e527c129879f265251343cc4d8181ba57040a14d73868221820a1cad92592050c56b97b7158d050e5618ac72592050c6b9865f2d062974652967e9ae7029496480dd15ae17dc00f883f0bb217749ea930f0142028c31881071eb2064401780ef0aa2153418f93b1256e1c9a0a1c0a51ae62b1c06e837b1b022b34b778ac314b6050ab77cb2b15065bc455e8b5f15422c644178c749ae7360406e837b014a2b5c5669077063e2b1c0a1d3b115fe2bcc5468afd155235cc0e48142a7632b3c5628a89154a59fc6ba847b03920e7c8d08a509b0322e467b40a595b202946c080dd107e5bbc2f98c6b2ac2326c45c95450cbe4ec4563979515fe2bf4b808b00a7632d9c58293b12d91029606e883f2dde17cc6359561225a326c45c8ad7014a197c34b869b1e82416ebf582e9021e00fc1ec82a9070622141c38e4c9e83003c0538f40814b3edc2ee905b001e0294bf582e91d7261341549328addf2b64b778d8101ba20fcbf482e1067e558441c98191c2e3bec0ee81d328021c0c015846708ca023c18b838715ae619c32f968590d65a145255867ab7218c2c0cc01d05c220e47e38fc5303161661708fc51f8e20e47ec800eb033003cbf5810f1fb232c434d8ce3007e5fee1628230afe75c5c7628f4915f95fa656380dd2ac25bbc56b97b7af2a2b0a896c2e722595e565358aa52edf650c69956ef917251ea7e9cfd315f93d264338d332e2e1e8455a4d8195b20374ab08d81107e3d2426b85f318d65a74aa2865f2d061c1453189f314ba329452f89cd159a4ec457a8b0514de2c04554886710d605c46de806f074a1e9c2cf85b92d8b009c4cc8480a7634ec452f55458bb2177482d84bf2a895a7641f82091a3e12245e04f4995a20374ab0801d32ae3d2452e8ca51b0256927a4c0dd06f63d227ddc5d90bba4c3c7dd437b907e1bcc10487b32b6e47ac1bd95490c614ec64e693b0ab4b59fc5614f499b023d244e68ac327632b5c5638a6b24c62a927a4cd8114a24ec432f8d8101ba20fc9ea8fb72b4a0f64bf392b71e9220e42f1897705ce003c318845d020e340c39355a5910649bcb8b95a4acff2b5caeecd3315494ec652889f11e8e4ec2ae0c34120ed55861a490769e93462c95b80a7107200e40b08f48aa8f09641c05545a3164f8e9f18630aa5f5e542f152db8a0211849e252d783be1cba933caa515862b349338a6aa3bf077c394505b8bb217742318fbba31618c26d8c28507ad360e41f91de99ff153c2504cf7b0d6619a66fccdf2c1d037606e8ac8979333dc43545c59b6236f20d0c5c50e81037606e884904ce068496b82e11f7a0eb45e483f11dda4e341be4bc9a5ae037419d884904ce0b841d6831700c6231467f8b25169e2da4aae8dfd179231b41ec89ef20b6110267fcac7159a166c96b80dd0676212413382e1075a0c5c03188c52dde3ef40d08d831f760e0c1be83d307b265a46fe89c918c24b6c67f8bc916354b6ec788de916c13eee7dd938c9b070eb47de8a251b06079c3dc97b699ff1b743ad8cfea5af212413393db15a24b5c06e81a1158e2b3456c859b1d9665a4b3f92daa5af2b445638acd034203747e0884904ce2b5c56797811b0623147659969154a2b64a97885d063e166c69786dd215e4b5c544941700de27244e78c6d139a1d746778d2d1856))) (q (q (ReplayFast.packedGroup 6 0x3d4c5625285a50a2d6a01ac0dd1186328c00e817d006a202cbe48cf91f4624cc7b08d029ecb3d9404751578b1e455ca1c53759c9a00fa7b2c0dd2596230c65196f72fce02a4797803f09f3163c27c4d5791863d94912801c934f03744618ca3003a05f427c85951266289441089a7059a279c9ba81e4944b1f24a1c49a78e5e578c39444f9af92209a0bec8c3068a612ca1f408f81ba023c4d382e102fa0aac158837d0c6a4baa0bec0dd1186355c0be89a7011e289415182a90a9620849759431265200a427c4a2581ba4fa4975859514494fa61708cc506fa041c087938d2d49269e04780dd2596355c4d387d50fe22b5c56293e9158d50266ba8acea7d32b3c5648ad11fde4fa29c7c3871a6f221469b88689e4b20d441982531e493d4e4fe8a092ade55ca512c8c328720914160882505664b4c7a949a7811e03749658d57134e28927a9cf53040128964618827058250e2047c0dd2dee023a27cc2832e35023e0be80dd118613e40478401007604349c7880b06e62894007863528724bacc34538f85c253d42ca92eb0706502413c9438811f037446184f9326a0b840be8d5725965f9c96f938f1eb200fc7d187ef238250e40479712a71f0b842a5882125d65f143e991c105065a9227cc17d01ba4b2c461938f1ec60d2c42e883509f2100401d810d0c6250e436694f5321a202c3c8827d0705567659d8b2b16be2c6455e8aa132022a0a9c7c17d003e037496588c30c12216c56b84f907b2100401d818102c2039c31a86392872024472f98691f060e1c13e88210faa4da49a844f9906a13e496fc2d104e609f41be44f9906a13e47ac803f1f4650e496997769eb300ec726880a89f353d42a5858f25be47520bec0dd1186489400e817d0d0e1a2c01f82c509f20cfc43182310d860abc41344f981ba4b2c461922502fa1a1c345803f058a00746ab96e3058a1a2c34392cb118613e442d86c3104e20a498b8f59045a0b9c8d4c28303d513e616288351eb213e42a5959d106a46a41c28253238105f606e88c3244a00740be82c52c560cfc9c78232ac5705f4162803901ba230c6ab92cb2c565b8e91a8827134f15fc4d3562b82fa0b1401c803d01ba230c912801d259658ac42d96e32eae4c5c116828328715d5e3668826adc70b14b7180dcadcf2cdc57b8aaf1666301459d56e39186597e3668828ac570b1441a8f5909f2152c8ea959d820e00bc6d8983a9eb300e401e82ab262e0e141be822d020e5cba0bec0dd11864894965817d05c20cfc4318f5908025f9c77d938f83ba50e27acc03b28721b34165990c82fb03744619225003a4b2c0be8401007e18e4a1c82cb1f4609e41418db1045a4e3c1be417d81ba230c01d817d10163d6436693a3903e209c13f94389eb3043496588c310b618e4a1c88350596208478cc2791b620e0a0bec0dd2f6205f24d3cac915ae2b1c5618ad1158a2b3c552921f095a11ec3ad89a682fb03740be80dd1aae3c6416594389e3303741ec88c310421f5456c88c315922b1c5688ac5159e597c256875b1e3105f608688c3244a4b2cbf380a902ce05f48d486d110b5355e06e88c31eb21a1c345959d2c5600fc9d18d57246a0a8c1548cf910421f24a184d57adc6041c1e98d032e2600bc2ca8d5719f15b8e1708cc5070a4bac14f8cf8a7471a2c461834b1ec6217436193a3246a5a161518826ac57567406e8f590d161a1c4618609326a216c01f93a3246a0a8c35f8826ac37003484f53a3906a20cc965961b020e305cb9793a2ac3718e48d4559d81ba3d6434586872d093d6606e92cb1186586cb15803d08025f9cb718f590c6a18e4a1c8d032b3a3e8c1a5827304fa5b9c42e56e3918618e4a1c8d0305963e8ab15c0dd2c3658acb7197570c6a18e4a1c8e5f2b395d5e7ac92cb11860d2c01f8f6310ba20cc41a9919020e340c60b972f13ce0df436694f69eb3007c96588c30c1264d442d8833106a646408395411eb2305c073972f13ce0df491a840105461b5441356e381ba5a164619225003a00fc1628cf90c720b14681802f09f2077c98b822cac5708243d997f91b25586e06e88c3007600e4086991910b6586c40586390d9a340c40f561b84120dcc6c955e388c21262adcc6f3049a1ef43cd4bbbb20e2eec393559d83c65c6aa3bcb69167a2c6c9f48b60a147495c2094e4d86e60434bf396af001d0dce01c803b2c55037606e883f06e61a6445690a29b030fc444f437381ba029441f8c4306e63114af14d6f855e1e721b9c0dd06e6531c0524465b1de2c921b9c0dd014a60646c083730cbe23144a8869b08ca2b5caa482c71ade4a642a598369adf0fb43ea82ab1ade0e1cb0d83809adf56744bbce4d1101119606e80a52fe60dcc46289510d361a5c41f96f1188a217442d85d30126003caa486f507da0b1c84f9099104e123415598371e625c0a049c2e9021e00fc030905b026e024a1b9c0a5118a606406e93d51b0220fc4a88d6f1c2e0dcc00682e7107206dc23283ef07da029c01f89770bc615ac3188c13020e19742a8881e88cb23141be838512664b4cadc8549099e15e440f4373918a254441f800f08ca20e41b983ef07da5d821b9c83f001e2314b4e9299014e25dc2f18631098a0dccb714d6f81ba23144a8883f10ba5d5c21183ef07da5c9c01f865d1ade5fda6c0d819014a0374a3b8d812d0a) (ReplayFast.packedGroup 6 0x1b1e06e837b11861b1ca0e96f68d8f037441e837b0d8e230c34389312ae600fc047829f1b0d55ce06e91891a61521ebc48786a82b2f1c7db53b388024faa90ac2a7011d34c61bd94150d1603747a9869b1a6205940868039107a4ecc3f596af24294ece06e8f53282a00e41bd868b0d3604340b28d31290e20f49d9956f8072003c17493eaa90f231441e800d03fe1d4c25e939b9d2a4e6c42e541581ba20f41bd9431282a514e6cd803ea82b3d4c06e88c5107a0deca188d05290e1ab42648efb282a514c0075487a8625bd4a0ec7f7058e361c2a586c9306d12862a684a0a6af4e341c14f5386f6197c06e883d259250c49ab82e71b3600fc0b28f871ea60e1c3ea8ad911025a7c52e535781ba20f41bd94312592197c7b5941d0336128c9ab869b290d559e4ec9476a90f515c4eb9477959259a42e353579df64d5c01f541d81ba3dac964837b283a00e434593d51f6e09648f1546994ba515e65295a4a83b20f4a188efb283a003c01f94538862023aa0ec83d2862002c01f941d0fee4a7c46186c7104d50c62bb857b0e99507635694fb1a09505635694ef1a094faec118384a7d318240e653579002094c3ce808f2fad4a7e15282a10e9d1b1e36186c710b510c615382ab0e9d0dee06e837b08621bec37e86f911864a7c9ab8429001d4d5e3fa84f8a53f1be437e86fb253e10a48c4529f8c6e00ec01e800f08025f9a218c37b01ba10c446187f50b1e4e8a912cca3118e18142818905003547c623d81c9151d43764fe871b05e624e281bcb2d32ce2cf272fc3e3006d10c61bd80dd107a397c218800d1b3600fc797c10d27c510c606e837b118650e431a843112660b3481b803f07de35c4797443186f6037472f8429001e50e481b97251da2118c9f28430a06f230c41e82c1206e361a218c0dd107a0dec72f8429287210c431b8f6b11861d3468287530faa1fdc08697251da2641c41c939710b61b3c3688ad70152059c1ec8ad9154a4da44418ac7073e565c52f89cd21b940de366885a9cbf1faca1c871d849a1ee43cb4517a64e1c72218d4fb27f50dee06e92c906f61bf437c9189021e10a431893d5007a145c8f84429821e397a1bdc0dd06f620f42188009001a0b9c6cd903700761fd46a480fb27721d340fc81a7035e537c00f8401015a3ef446288270852108c20e8863070664cc307503781ba20f421882e725920dec77d83ef206d48763a488229f6b00ac7da443181ba20f421887f503461d3431884c72b7910c6964837b01ba20f477d83ef02c2043421883d91ed640dcae8863105a60ba4283800f08c61d34a2b875319221f54563921d15b2220cb738acf14be29742cd893923ce5b9290ec83d1afe1c9c10d880d10b910c6964948701ba20f477d83ef086147c632e825902764ca28abc2490705397ec5d8e5ea06f03747b59468886304342184efb9a0a338c609874e886303747b586311f6e150c293865d001e04e4174905b28390f5e3bf978911050dee06e92c92fce0f5c8c48d491eca0dec81b43d7a5925f9c06e883d23120f5c3fa874d098e003c1738c0887af4b24bf380dd107a0f5c462837b05ce366c01f810d06fe21741a3843128a50dee46292c92fce037441e837b001e4f54b4e8d05007e12f416387f732dd0f5e96497e701ba20f481b800d05ce366c01f810d05260dfc1c281a9035e1d4c266813b07ae3bec1a08be581522f9277dcf4b1df540de96497e701ba20f41bd800f206e118cb9286310fee041c3a7865d05421544829c54910453936231800e86f75f9c726837b1f0540de96493d501ba20f43a9874d0fee4c5c12c810d1ed63edc1c04b99898e2e627b5c2e118113d96173955a8e3b1c7458a4e4d9c9a4a0c01f4f59897a515a774c6df1dd13d4e3a781fd035e5ae401f4e239602296c9424cdf8c822f145e386430f82093466f4d7596462ccc5b0955320d134163a993170e99068e2ba85710e9903ee3a785790ea5037606e81a30d1203ec41d91f1115e5d945fb4a258c62043c1bb9730934f63cc58946cf91864892212c57109f5068e06e8035107e321201ac0dd109200d421281a301f62a943439220884b037401a86050d9e486ccb485970676414c34393eb084a269a50bc8c70c0a24146519036934f1814463885b106a20cc4828635126647541be810713ce00bcbbc87288d9f037401a86051186165c36789310d16055c36c46cf81ba00d430288c310b61b3ca0a86870d16289494f4931a46a5a1420046cf9c4618d431591d48d8b09e4994417d8dca1e02047c2e91a0900d606e8849006a068c90e8aa50d8a4d5a01ac0dd011e00d41708fbd075a0cec18b86cf194600741e9838302fa4e32367d9611f7900d604780dd259600d41f783ed0d9e355c56b8ca3007e2b1c49887ef2f62455a498d40915b224c450b8ad28d9f0374461803f2f9228947d1403581ba4b2c047803519461b3c6ab959d158e269c3ea87f1281224c67698ac5159e24c4ab789f91856348456449a7811e00d44d380dc942f559c3eb8930934f0b1c461854b104e1b54c1b46cf858e037446189a719f20aac499983706fa062441a8d031ed6216a01ac0dd25963d9404780351186355c65196f71eb200fc3f78ed315ae1f54be48fa30f3e4b4c21f831f250a35d450b8781046a0df441a86cf10b535d65048acf1aea6284a3b8acf1aea)) (q (ReplayFast.packedGroup 6 0x4ca495a4f4996f2213c7a48a3a849328cc83c846f2fce584417092eb2e260df4044824504ea09cc124801d263238dab08cb79109e28ecb088833320e3d2656b8f4916025e8457e4f4996f2213c51d8ca51e91584645187d52c22641cb789466ac2329045058a3b194a6134bcf9611166e2c54b888b5ab09b2d9c59d8b1916da3b0c72056bd803e03928d2d85b157945d637b81d90e513b0e3ac875f162121b6160985888df1a2434e863b0b32521431f863d20f228cc34c869f22ea00fc58b8b3916d62dc45b287fb08de0b048d284ad0dca2c0ccb7882315da0e3c449879f1a0609e44368b5d056629443ad8ec2a2eb1a2434e869f22ea1a2434e863b0b32521412f863f0c7a1a6432f8bd505121fec16091a51046340cc359892a34b1a2434e87fb07ee61328bac46f007d2f363ec917488df1fec45a82c732dd065e5818b6516ba1d6cc2b84ad16d61b945b88abb2e422e7cb5e8a5108de27f44ec8a09234a4c9c6db873d032e169c5e6579faf3e2d8ac73c2cb04660a0c411424f85ce00fc1278bf706f9633619e94789b532adc1ca8b66946728cc6d498c90df25dfc45987fd310318fca42863b1f0616643cb967784e6208aae5c84b1dfb28ec5228ca511ca6154b4c8b5515de2c148978abc9b5328cc34c88411b521bc43f98f331a9262a477d4da994661a643f998a914661a6477e87f31e66572c31d9485310222d431e8633108241e4c73803f19c61664c6682a30df6462441193e300ae0a0c142923b1c7659dc6d458e78d322104bfb58cd9e66338c31f869910821d5c26493e31d62490ac60cb5f157a37d455058bb82164f8a608cce3252928ce60887fd0df23bf44208a332a525724bbf97f8946730443fe86f9146562dea5f884e98231fcc6088efd1082226c45a98a9315b210445197f7315a1bec77d4da99b52566cc5ad00d18f962b642088a307f65fdc15684cd0cad62a6420803b303162865288ccf3127620c425588f8fe6228a5c5d1891716003ac41cac50eca2b3a83dc2c9087a086c1434c11982218f483c86890d3e1a7432f8efd007e5fcca42825f20f661e458b8b5d0ed22a7ac3cd851159d41ee144986730d6212c58b8b3916d62d4c5ae8b7116061b7cb0b8a5114aa27f44f98de10d6e1ad4b53817320f561ae51d8a43194a27ccbfe961716aa2cec58286b70d6a5a9c0b998698b0641eac33c8b52d3d566e4b38ca52c2e566c5af4da9a07a36a2bf9c841101207ec3a7969dafe6195a608c8410d3a1a7c7f286f11822123cb4e585b95de56cc58256eb95ae5bacacb4b998df62e6401f56b587ee62dc0074bbf8de2123cb788bbf10713bf64208efd12621fcc45183f9007e1b1c01f94852d6a1b129edcb1716d62d745b88a9f30ae1b7c762876927b62942362c00f021e18c42b485710cae07fc1658823050a1b12363c8410df61b1a755c17f1d553bf6420869d0d3e1a243f98efd007e224cc2658598b32208ac2bcb6b16ba1e845b858518eca1d9c547584da90a18ec3158245058216642e9838098231a7c34e88410de2641c3958d05317a07945ea8c11309707eca8a53db93fa333c38b956d03922aea83cd4bb20f130b64b493db185a2b6ac20ca4f15815ae625e84faa7a7517c29593e300564f4ab4ec69d0d3e58aa83cd0792d3a20ecc2088ad0fe65ae476357d783f6195ab5cd6b91136227434f83fb055a5f5c77d5841a0f220ec45697650fe65dec77e583382e6104a77ecefd007d608e17095c3076a09d41c15819914605749f186313023118c6cc57f9899a1d32bfbc80731995fce37d84cca1a720ec86957d78cae1becac857c58fe63002bbbd77726015ec6a4281df046609fc39757ab8d3a200c292985b0c621bfcade5777826a0642bb0c1c31bb941e64569078aeaf1bcca23573180fa17026b9c6031ae55b8e2ff8c6aa7b758c452889692dc62a9238fce5b0e3e1e6283cd3db20f234d434494bb10761fb444e97652d3a5d5c15482a32fa66142b73d33915811c7e72d871f0f3941e641d976520f1494619f9810a0f3411483c86031d8d41e6b98883b2f565cc4b4e883b2eae41e4776983311330fec44c815d0c6249449f15079ad3a5cc4bab883b2dce21741a5983307f6226483c56e7ad3a5cc4bab87d50c7a52ec769940915ae5b9cb0b57579076300444e869f07f55cc631994bb10761fecc81971b854665bab7ac79f29ed5b9e52898ed15a15b967188a88ad535aa457456e3873e0be2b5cc69d19d15a7e1f994acad3b5a74458883b2eca653ab4ec8b10d3e0fd482c5685a862068c31852c585ca3022400c801258958ae2668d049d9b20f476655e38346118c68254e3a9c628baab9c8010f3930be318812f185d551e06e883d012655cc456977a9f6f04341fc803927d60b847db93d52a8d55ce04980dd107a22b4b6798789fcb003401f84cd10123f92a0ec34127754856404800f097a3662698d857032124c61fb94348d8f201c263874c812703741bd8d310df61bf437c8093021a0594ab745d3a5a6208a049c0dd1a621bf41bd883d0d8e24c44628c43188a217442d83472312485434b85d3012548563568fc90c1e07fca4849318d8e4b2406e8d310df21bf441b837b107a462408793b3007a1fdc7e4905b1f6e24c432b8ce3242924c62eb85d100c20c3c43040d18de220f426185f325b6177c43080d10035) (ReplayFast.packedGroup 6 0x521431585bf0582090caf08da930ce22d41f996c11da620843cf8ad52adb5274ab68b93318136a68e48da9069e593cacd8a3b2df362dc56a564f858207dc0e8822aabc30fdcb7c4da98c023c1c07492a100320d3206bcbd501ae4adc071d9072909035e3fd863f290a0b046d488b507e62084969843f08863fa407180d70b8136a6035862920f21a64a42863f0c7a1a748e495e115aa593c16087fb1b526136b8698b6acb7596c1a680e89b532de4b1886010b82018cc269565003214042518fd7265e36a400681ed05d608b441c8f57112e0acac26cb5f2b2e61aa6d4d85b1e1236a2b27d18930995786a4282c10c5218ac3fd86990c7a01ac83c83f7048a5cf4b278f0707020acc41b82d32bc211a41c392d303da128c41184f109e602342e080ed00c60c7cc35985b31032aec5b89857243161ae55a8bc916bd616e7848b6316ce1e84c2d5565ab36527451d9564af3b5274bce585b9f3e2d9ac26c86d26ee07f400758418eb22b3ab16ca3b12ce610456b547fa5a651fa760cec12c59605e3009730afdb00ec29293d6af63598455240dfac622de45528ac101be2b5abd5c1df04555e563789906aecb15c423193e29f670d0c7d952d583b64b52bb0c3f730755c8e419889eadff0fe40868292acef38445824da99b522ba2127d2eb049d5966170973cac9f18aca4296f92d6957868c4886cab9740244278a3b194a219c61798c0ab771b7cbb0983eaa5f14e435a531595de60fc55e4c2f96da1b7c5af4a338d6a2d52436c4bd08d1160e5668a6b32122b0a035c63300d61fb498a85830de61eccac090990f2e1ca4411829f2535160e83c8a3300d6160cc598b710fda4c545768b5d10da00eca97863f290a18ec55d95f51f061664528881f104625a445a82cb160628ac54f486da0f228cc035858331662dc43f6931515da18fca42863b1f0621b4292977f185e1e644198abb046a40f492c83d92bc121b6436803ea0330fcc40288a0946718cc03587ed14664064a97c03b0c7e521431d8f8320221664411827304fa09ec5d698a0a03328cc98a806b0fda160c31f94851f065964617d011007a1494617800f0f323f74041929b2c9d28ce03587ed262a5bfc2c19677007628cc4518833310128ce03587ed20f24c54b7f8a331d8659dc01d858331660f64ae483f502ae05740b0948520321ee4808801f001e0d34ae5807d01c928ce03587ed14664c54b7f95bb2a5d5bfe37987b32b024264394879710464a6c16289e6acef54bc03593152cee3b0c4258a3b194a5964bbf88332eca22d4b4c565980d618fca428f83007e01ac3f685832dfe228c4199658adff0a8c31f863b1f066162b3bd52f262a28ccaddcb13156e2ba45ac8765302d4066318948520321ee41658822aa5f01ac2c198b315ad4c56035858317fb1fb4a428ec10e3a20cc5fe50c183c64302867c6f3320d3b064018525181e5eaa4e0cb312e222d32341c8ab1381160e035869d0d121fb431f94850c7618a47c1859908df59dc3cc438d83ba08b2035c63300d509261fb9722829f40f441a88b52e3e0fc445087f92fd901ae035907915a901ae237824910863b041248a33108611bc34193150bd601aca42825f0c7a18ecc79884316ce2d5458c8b6d15de2a0c58286e50ebe0cc44298175147a29045218a45141624844f988e50d7a15642c189eb0e721f543ed8f3307b2104c20b838d1762256c0a78b9493d7128c26e952e8d0718eca42846f2dfe092403582e1248618ec9758843290a11bc51990792f2a4c4ca8c8fbb0b7a570c18b81dd06a501ae124884308de3b0431e82491086170ca42825f08de28cc43e86192b764c542dd85eb003a01acb4c8a51199e212c427831f201a6184bd88ec280d72d9c5aa8b19160a2af45778a830ebe0e2416a832519ae05d470882631486291403589f311ca1af486785590b0627ac34155bb8492210c31d948508de61acadd9795b18e5bc495a800f0dea123cc8355bb96f2213cbca8a3a8493616c31d9901184218f41248a3308de521431f971f116a0b348e3879f1a060a0cadd99050faa1fe401f83f5087e0c7c4278a3b1482329450588673099641645a882732de61fc2b493d6b203616c51982490c7a18eca42986b31e762f45288ccf31e563f616581dd046563ce427831f109662dc60f88372bf663b67618ad0b17b5214b0b886b2bf6078c37b86f5070e628671d800eb0d718f456b4e078afe381ac2dc63d049228cc31d94850c7e2f3445a82cd15ae471c3cf8d032f3f62844334bcd979a5a645288ccf1096213cc30875f15e60c945554bcd96ce2d5459d8b1916da2c1455e8aef0dca1d7c6ae84ad147629045228a0b11ca390439e87db1799092631d948508de0924b7fc3f1116a0b34450889f0ff220d42cc97791051092631d94850c7e41e412485bb0b7e5e7c17092eb2e26608cae1831707f255040ee8191003e5bfabcfc2490c7a18eca42846f1e92631c24791752c23003c95ac10f085264bc3188569104609cc13e9328849318f431d94850c7e28cc12483f707f24ad49759611318e62f43975611ac22213cc5b831f25a1584612f8a3b1482290c6528a0b13e62b5c98c8ec315a63b14b088afcad9b0074116561190d63b1443383a316662c445a6803f0f4e5a9c72085532d994c665b18ec516b14ad67a498c7320e1cbc37a972f04ea)))) (q (q (q (ReplayFast.packedGroup 6 0x41e431e84952bc2033402d94850c7601ac06b84870b7e580c83c863d092a16ec0c787f32ca21fec3fc863128be608451b9381063e2b5cc5e8a51199e2b5412dd49d1099063e066805b290a18ec03580d7090e16fcb01818f0b1a632c451883528fe49d4411418f819a016ca42863b00d6035c24385bf2c064f8c0c780392ba262a40858153001e228c9c082e303ae590412d831a831f121c9e993e30b7e521431f81911d6200fc950947f058213dc41140d7a90a18fc02d80d71a065b0206bd0790c7a035c035805b1712578206bc06b00b62e2431d948520f218f417092eb2dfe5d8401f87f905c24bacbb0803f0b1a035cae1947f04f6208a06bc5bd0a0a006c16588230f3e5dd4b7c405b819a41e4035863d00b61254243849101ae5c7c45a814f022218c4a4282cd1ada00fcc108da92ba2003c22294f3113e110c419883504b60a04aac83431ef1044645a96511da216346b6881f059a1f4a06bc06b00b61254066863d20f204442df818f0fe659443fd87f90c62517cc1080d711320064950418f822201ac02d84951132016c31f81110b7e01ac24380cd20f2063c45195d131964f4c4d6418f80b616ec31f81110b7e01ac2438495019a41e431e884101ae00640c7803b0b1a26b4c7c8502831f4f8c9e989ad02a64a82088c05b019a0444b2887fb0ff25c92088c06b00b6124483c80cd0c7e52142df8425022226b483c806b092a2232088c63d00d604441fb803f285a550405682e91e324ad2088d7e71e6602b202dc0cd20f201ac31e805b031e044445a8e430fe61fe4a4282cd007e0fd444f8833320e45fc7bccad515ae3de4427884b159e5984a174f799476290c65289f310ce21acc03879f070e20a47bc8442a2ff58c4300817f0b8211142218063063e0d0c1c3986b31023b4cab68ad30f422b5a721c8b500d661fca4282cd1ada00fa088c05b019a01ac31f94850222340c8ba99070e5e1bd413d800f1b521fe42c688229b5362ec01f41118222063c44c41d9909e61840ec8de7156928ce5a98abb15da2dc45818a812bea495489748998c7a41e4af04111a90a18fc03581111a0645d4c83981728cd04460358601031e016c06690790c7a04443f987f901ae28cc00c8505102636a444c889e9b53521483c863d031e035c165805b108636a2088c06b031e016c06690790c7a044401d98a901ae28cc00c8e4302ba3fa6bb286309c87521483c863d031e035c165805b1e6636a626a800d040a08c456a831f15ae30b646f9616822301ac300803f0222605c9eb41d99bce371453d418f80b603340ec818f116a0fc4450889f0ff220d4a4296ff007d076603598c70e5e33f4a42863b03b21bd4b08488d8c7a2b54c5b8a3b194a5bac446418fa0f218f40c74425821a0fe48ea88a2831f3d2456a41118b1a109202dd0790c7a0334035803d00725c7c31f9485031e0444005805b27c6560c4d695e11a061cbc0dd81df2bb22b5cb4c8c2d14a126b60c886012cb504460c7863b0c7e00e401e80cd27ae14ac2338bbb20f201ac3fd803d0c7600e4066818f27ae14ac31f81112eca26b4b8f863d01ae5784519c60122fd035eab280d6935b21046cc418fa90a0b04066971f0ff641e4035863d12620fdc12288a3056620cc41a81ed320e5d841c392d3104615fc0c7888d16a62aec5b8985716062a040ba8d14911b5a84c5b418f8c022b545bc979d0032140456784a330b5035ec2b9226819b1a7434f80d7007e1fec06682e5010652140c782c128fe22d4410418fa0f201ac34e869f007e063c0668da9092a197c31e964f01ae033404182e520f218f4035818f092a124434e869f007e1fec32f94851b520b04a3f8c1f10460c7c72140cd831e1a7434f80d7007e1fec31f94850c5616fc160888d116a0fcc410889d25a620d4221843f00c203347f4488da0f201ac06b869d0d3e00fc0c7800900165ad424a865f0c7a593c31f91c90c7a035c004869d0d3e00fc00596b5290a0b040c785bf0b7601ac24a87fb0d32197c83c89ad0e06596c02e8839111a209c2bf84f726020c7c56a8a33109d26b6c26959b153e2aec5768b5d16e226b4581559ba01a566ac26c2c103f6596432b828309d6208ab2cc1fb003208b2acdc2c1109e28ecb2c959b0afe07ec00c8823050608b2913cabb15da2d745818b65244e2a7a0c7c0d7031e61341728083290a51fcb60584da0f2035c0c7869d0d3e00fc3fd800b0012197c31e863f290a5ad468182c10e5e208c41081df0afe613445a8a33314340344274a339476290c65289f32d3228ca0c7c69d0d3e035c01f87fb00d618fca4282c1031e22d41f9882125a6110cc0b8fe8b09b2d4c55d8aed21ea2dc20c7c69d0d3e035c01f800900165ad432f863d00d641e4c0b964e81af2f54035818f0922121c24a80d70d3e1a7434c865f0c7a41e43fd800f05c6093c2df863f290a0b040eb947f1846208c8e48f0709ee4a84b27418f8d3e1a740c7803ead83078c39756778fe6195a0c7d88700d6063c95b8d0319f9063e06b98870d3e01ac5c4818f20f2197c31e9485058236a4b2788b507e60efc2214e438afe59644278b5316e21ad47219616acb328ec5218ca513e6585c519564f95aa62dc51d8ca530aa585cb3b8b54abc3613456a4da987ee5962121c75915a1035e5ea806b01ae121c24a90790c7a1a643fd800f0c7e) (ReplayFast.packedGroup 6 0x9c5d889c32fbd01d65908b272af22bd45928aad16560e7c1928d5d1f3e28ec51c8a45199e1ea43d389671a56239478e88d911ee23bc486896100ea24dc2e382d905ae12bc4664075905e169c6ee82f905f606f403a819182ea4dfa035c07d00b61a640cb845700d6099c0c88b35161661f43af8e6c8323186402d865f0d3201f40cb845700d6099c0c882ed0b361094425846f15a21d7c58a8af315ba2c6424ec6e5180511be5a7875f161d109651d8a39194a34acbfe8db728f506465908b1d164e2bd45928adf16122cac1c7875f1e3e12b44258a3b1472333c65289751a56444c78e88692cda1ddc3d4882f06d64534859406b832e115c03e86990512197c1e7806b16a62ce45818b65162e2dc4b6c89d713b232944f8886b2d4e0e84960406b832e115c03e86990512197c0358b3516622bdc5858b3b0ebe212c51d8a43194a27cc43586b7074205b4960406b879e065c17083f706aa016c22b82ed0d3201f434f865f0b361094035884f063e0644315838483230fdc153829f316e31940c8406b8b3628ec51c8a43199e31b46528d2b13e65b6c03590692c66381478e886b10ce1ad4a978f050f5220c4a4c4425884a63b442544619626116e3b28b58884b28ec51c8ca51a565b6cb198ec531490f3e02d8ac6832f1a6403e805b032e099c5e681970ff61a74453996f058a0a8c5f188331c6611ba0cbc07d0d32197c02d8ac703d2065c59c8b65162e2dc4b908e3f2db1065e0f48699032e2abc57b83cf260d065e0cb834f96f2213a0cbc197084a016c0f4807d158e28ec51c8d2b069d109641989ad256d0f3e5578af7255a2cea1a7c6990cbe166c8b39632832f07a434c807d0512197c1a78b39032e2c5a1a7cf4903d30fdc0f4407d80b61a6434f869d0cbe210403e87050de2366c9de8efb1a0a2f8c251834f079e48544d69631158e174cc508b391576116c449434f8d3201f442086f100b61a7434f8efb17c6341425193bd0cbe569c1a788391afe0b84182849d158e174cb7c434f8d3a1a6434f807d10821bc468295a71b364ef484f407d9082016c34c865f069e115c03e8d9b242a023c5678ac705da10945b58b5316722c0c5b88aed0dbe300a212c2ed10821fec23084248ba728ec51c8ca51a5641a4c3e4425884a128c3a686db15ae585c5288ccf10961d9c54b8a8d2b12300c5454461afae128c212cac920d25c2c4eb408f8ff60fdc087808f198a0a7c97585930ba501f61a7845700b61a7434c97f300fa10945ae8a9916222d7c3b5989c884b11843178b17153e1da4212462fb0a25c3a230cb29164e2bd456f8b2315222cac197838f1f35109658b8b7130ae11ec5c88b6a80fb2b3c02d86990d3a5fcc563807d16d62c54c28971480fb21041fb8be30d321a74bf9807d1672562465398ae80fb016c34c834f0d3a5fcc1fb884117c62b1c34f8fe50ff601f42128b1716e211ec7628cf51c091096c28842480fb569c03e8d04884b166c170865f109628ec51c8ca51a5643448348095094610940878061198a018c1c38d4308f65392212d189001e1d5c23482a70c5e0e121a7c8410d32016c2128d9b242a26b41a784612c622b045678a3316062c0457b900d0dbe525a519ca33146e2dac55c906d153928de36f889294672ce4557906d1525224e2cd89c5316a2b521a7c8411b360b140fd88932cb20d3c11548938ff63d5c0f582b30506224c41049ad80b60fdc08782e917c648da212c05b0d321a7c34e97f3084a11be02d846108de1a64b18834d093a388c4d68b5d156a2bf47ed8a7a935b576436f8f3b135a525c56a49ad98b62aba24ec01f0d32016c306869f2eed11be5768aeb15ce2b74ad586df1ab511865948af515be2c8c556906d1521109642083f717c60d340c88e232b3a2b3c3d095cb27b5064600f860d260206440948131026653641bf805d1e0d0f3e3788d05097a549a0f4cbc70c562fe203ec461093901ae5a78b21161e5b64598405b8c66016c3f6863f290a3e0c03588b5111901aea42805b0fda18fc7c19011300201f4212863b0c7a07a41e7806b001e58e4172808300c20584451883331aa1e5c94d8e3a879f016c03e863d1d8107a602d842520f218f45fe8ad5029f2de4c46884e80d7016c035807d0fda521431f8f83007e1634292846e81bf210437c93b880fb109483c806b00b618ec3f6863d007248ccb8f88990c7e52147c18191029e6004c1582470582602c36d8833106e1bcc3168823001e228c1ec80df00fa020c03080ab17124e0460f846b15ae0c7c56a884f293a28ec4fd8ca52bae1c640dd8e0f1c7501f61e78287037601f40f440df8bce3a042ee84eb2ea901f606f860100fa3e6418f89ad109e2aec576912516e126b651d8ca52c8e2b5a06fca33015662dc0308a3b00c6259c06f4899807200f442095290df23bea446c2cd104110965ea805b290a18a4c15414f9f0659d2088c81901af0a7c3cb40cd801636a202dc63d00d6033402d80d72e3e22d42128495090e12440a78c21022218c4a4282cd1ada36a4c1095c70885109606680d7116a5c7c02d907900d618f45c49485059a0efc6b6803f07ea227c221843f106605a40a9831f066e641c318801b2eca13fc2bf842516d62d4c5ae8b710d7a5e844f74425909e290c4f986bd1599063e94c844281af016ca42863b00d6035c24385bf2c06)) (q (ReplayFast.packedGroup 6 0x784a9247779592174c127806b079e1ddc56b8ac31b862a941708a9922ce28ec42798b7319a2df254cc05b27611dde5688ad70d8f2b4c3bb8ace8d8b2c14580877715f9174e0a1806b1082174cbfb87f311460fec42098188ba7093c5e685d315322de442794571475174e56b8ac302861fcc420806b11460fe401f86c7159e370c3b38aa51512174c00786c52e6d2f361278ad3109628ec65297972b4a2a6637888412de5093e7e0824e8cdb28e4695866d15325b642c2445784ea0962127c24f00b6115cc5582669747078419e831488af2b4c564824f079e62ac56886e508ae19a65bc9631292d12c62588668973704341fc88a30c8247525c8c89f19d23b9a5c4d01313fe375a54cca4313e628e4695866d21a2050435d46698cd241a244cc063248d174e37e81f901f50f5623d8d4283d32c845cd8b4c828701ac02d814301ba2024600414395aa07a4402814300d62b2479995a111322b4454c84d283d30f542e9806b2e3e07a4568869f03ee2a662e983d500d65c7c51d8a37994a2b04ca38ad683d301ac0a185d307aa2b243fd8f33055a5c7c01e8843007207a49e98c5909865454c41970e935b077418d45d382860fdc3fd8f331591050e56a85d307aa01ac0a189ad2e3e2b4456b8ac103ee274451d41f78e0a212c42798b70ebe1d8418f8b7903ee2df45628a33803214520fbc84f063e07dc57949d1994a651a4d6c5d300d6050c1ea971f11272b4456b984129b62b0a418ca3b0e6732944a48ac08d3f5c3434ecad109a7379c56741438ba6016c1ea803d00d648cc1fb83cf0ff6228c41981430d3a1c9c768854d09a51a7668187c7020e47520a1c1430d3361045684143a4663b4c035971f0b36170c144805b109628ec5208a39148631b46528a0b1a5627cc34c8c4b02862d44b488b6d16b62c0423d847d2d4e471446d8bb3138605ccbdf4143909628ec652806b2e3e1a740a18b048d3b166c4258a391a5648cc7698a3b194a1a645208a0b1896290c4f9806b2e3e0a2456b89ad268e1a74336886b10ce0e849d4469daf422d3234cd31916cd18be60b81df005d174e1ea85c3007201ac4209435126220241f982ad0546545444c970d15aa213cc5b831f315a4efc5bf43d580d60d3e3fd88a7069e0a8c6bd8820869f1fec5fd424f80d63a920f4c00b0df61d5c03ec46327ad01d63788d0480d72f540358075107601f4c8141918df2200203ec05b01ba1be441d869f0d3a3bea03ac06b24661a6402d819104ce01d46bc83f3100a197c03e40b1947628e45218ccf18da34ac4f98f1d1bfa41a486886b50d6e155c0584191b0ce01d602d8699032201d432f806b2466099c5638ac915862b04568824f03aa212c4278733064a07a20eac1d51475093e83489d703ab32940cbc94915ad01d6035988900e9064656a806b0266128c42080750df24ef491986990cbe0f3c2e98b7f109d04ce420819a80eb20140ea406b80d60fcc34e869900b601d409982670ff622d4163903d0a96208441a89332ef25aecc21413380d60fcc32f8fc10ff601f645a82c70a962084413879f0afe023c18f807d109d023e21f844512663084142813307a901f656b8acd1476290c65289f310d21aec1c3909480eb619c035c69d00b61fec03580dd1076640c45682ad05463a5432b996f09e2361a035c699159201f434c805b011e099c035865f032201d41768ac7032e213c425831f15a2379c3b081f703d22b3456b86e51fd62baa0fbcafd151a0b140f08233003262da0f4cacd15ae300c5604197947628e45218ccf0ba6329469589f328f643442588c6d194a0a240cb8ad71c0a1adc435952f03d23c746fe80b1828202c487341e9a16a5a9c4494197b0e62d5203ac05b032201f434c808f04ce197c03a859b069e28ec51c8ca528f6065c575944b1571065e37296992629064603e869900b6023c133845716f2213c569805b0cbe1fec34c807d011e099c45384570322166c03584d7147628e452189f303ee1b94127842503d2065a212cadb307e2aa20cbcd2b20d212c42cd89fb05122a9485a86e5307e065c573424f956660fc57241f7947228ec55b8ae905aa60fc4e886db1c6506465908b272af22bd45928adf155a357416a8a3b148627144f98191164607a683e909a83230b5419283891aba28ec4b382fb1b92291447289fb14721d6451587552b7630d44ac8190811f01ac26b869900fa016c144865f03d2023c5b58b5316722c0c5b28b2916e21b942cd81f71576093c5ae8ec514a229544e689d913e6404c83486b52d4e12c47a241f796ca2ce46998a5114aa276486689f3084a41a2047c1e900d601f434c808f166a2cdc57b8b3b1b862abc12787771665023e02d81e907ee01ac26b869900fa1a7c32f862f05c2023c1278831109e212c18f949d058a62dc0568019277e63f411982a703ee50041be802b0626472a418c8311da60a2451d8a39148627ec6528d2b13e641a456b9319096226b45a88b0116b642d43ac97ad238a5fc24d6cca518da5e8457e8b4d268e381443596a72a5e224e1d08bb290632c9c5928b2b16461ddebd48de6849f023c34f869d256e4764afd824f280118be1a7805b0cbe01f40f4807500d6135c1448a3b1472290c6368d2b13e641a48688acd1c0a1ad435b952f0aae16140a08ba2884b0b6416b96a72375065e3ac8dd70eaa) (ReplayFast.packedGroup 6 0x1ac12781f705be1fe427c42df86e201ac344824f313e07de12781f700d61a2416f8cc7112600fa16fcad315920dc41a781f7049e0f441e782de8a23077c60b43cf80d6144401f883315860f3c1fa818315a21b94290831f2f921112290c06b109e525c51d96312f422b3cafd94388a232b0ca31803e87a30b7c1b8824f03ee0d3c564805b00d61a242028ac715822b44372866907a260842888a3b109662dc3af8d691589144620289d087a3166c202806b0d124f8c3188467129227445288a3b1272213cc5b8de705a62df4c668ace869f093c1a743798f4e1ea44794377951a0ccc53742df85be2b5a1b8c1f7049e01ac1b8803f0b1e1fe49d1437180d60fe4086977b0c6a47521a7c06b0d123a8a0fbc1f715a9092666382b11ced07de0358689049e0d3c124837115a25c7c3fd88a105462084413879f0b2e07dc51d8ca52dce2b0a0fbc1f71d86212a1a7c34f15ad0dc6420880911350d3e0358689069d0926127806b0d12092216fc63700d5099e3789526849f22cc035410f82fe6252035c06b021e016cbe280dc83ab02a45f2813502cd065eaf696a4832b118c266416d92c6172a087c10f15a9053e3e48822828732944ba96172349043e03581d5029e043c6f88e77116a093a087c14f021e56040a781d5032a07540878197029e05b4421806b144a5bc42908510821f053c0ea88430286200c2928cb124b2303c083810f06f2003c7c18bac8287053c0ea8143032b0fc40b6c7f91e65050e0a787f903aa01ac42181430bb231640a7803b07a2385c05380cb01a6065c7998e7702da0b9c41c81ad06323d220b6c05b001e148444886310b160b7a0a1c3d100b6065c0a7855303aa210c0a1806b094612fc2bc8571098a15ac799863107b20fc49ea810706ee0dc4288865d0aa2208c15a82d1040e06547698839035a2dec4278a41148a2b4450588e50d8a3b0c133873d082e0a6c566816d25f50f4602d81d5032e01ac1e8814f0076050c8c784cb100e2e641f894cf0a23050c035805b001e4f5412c9737282a4ca2127cdf131963cca0cbc1d500d6210c5f9814f80d6093c0a1803f0a22093c0cb86f3029e01ac0a181d5108600fc35496230ba60f64ae4816118b2133ca938b9b1dfa62da0cbc24f00d6050c01f851100b61aa40ea806b0286210c01f824f0ba60574318851f0cba0464b1195c9029e058462c84cf173652fcc5b8ad109ae128c0cb8ae717f21d6454c419783aa210c0358143007e093c35485d302c2588cae4814f18b2133c5cd94bf316e28ec6528a4511ca0f64566819728362c125fcca4314763294c2a89f315ca2b6c5738aef21ae5f0478491c50ace0a6cc24414f849e01ac0a181d5108600fc35496232a521be4ae483f52bbe053a5f6c1f926ed2e6e05191f295332b9c62f8ae88d5301acc59824e84cf3b0c737424f83aa01ac0a18843007e224c799889f1532204c40688b504ce093c02d8ad10d52518464885d92ca2025405193d30c2e52fcc5b846709fe28ec521801100363294490985501862e6c692988a97371b14b0b817516a91aa603581d50286210c01f8893049e227c7998a99116a099c40687d509462e6c5f684bb27a64f8c2ee810b0bea003cc5b86a931192fb62518b9b266234243934b9b95a23b4cc208e6e953307540358143007e2a64449c16102ba3fa462c426783aa210c0a1806b00b6563444f824f116a00fc0868fb7001a4f8a127c06b03aa210c5fa41d595aa0754127806b0286099c4018b9b113622d44494b9b8a4a20ccc6b879d2fda002412b4893b1964964419977e83ab093c0ea806b28462f62288c3f517b1075612788930de61444133806b15922e6c5f685d32b922b0456181d5063e2de49748e7e97db016c5688ac70de620d456b91671476213c42598b716f21d84c668a88912714441338b9b1126508c5cd851100d6093c133889317b322d4b3841d583aa213a5cdc51104ce093c0a1806b108254a43fe86f9007e0fd4ae493d902ae066c3a784cd1586053c56081d5109e62dc18f8b7d03f261bc7aa48d3835e07fa3c3cbed109d099e127806b04ce234c41988950f0e1494aff879c91a7093c03587870a4a5dfc3188837021e234a3c3c26707f2050c01f4267849e1e1c419883504ce200c7d492d317b25f0a133c26700d6093c0a193748f0f01ac12785d38fda228a133c267049d1446127806b3165099e0a1806b04ce200c5fb803f06e60434b578cf7001e21dc75c8cde84cf050c0358b9b04ce00fc4198525202e33da133c06b02862e6c451889b007e149431888732bed093e02d806b0ba6093c5fd8bd504cd093e5648bf917f6093c2e981430c320f3c56b86c715a6166c288884b15a21b943b08a8915822ff48e68aa48cdb30f49e045118b36101451d8a3918da329450a8acd1a5638146fe886710d61e9c3d481251762009c4de89b915a21b9451684b10cda3b8c2888b95293208e43ed87868d8f1b1c5684bfd859e0cdc63392e904092fee2e983f1028601ac45a889f11421fe401f810d23aa4f8c28d863097f301ac2e98bd590821fcc45a889a8ba7174c56a4a999082623a3bbcb4f1bce2d3234fc6fd145d174e02d824f0ba61ddc5698ac9158e1a7c5688ad715322b0a5e6c1e10e5d2a66372859b158225244e88dc314a228ec55289cd1272213cc5b8dfd05a60c7c5be98cd00c6))) (q (q (ReplayFast.packedGroup 6 0x331c56b809d12d229442f4883f10c20d1405fd767154902762f4883f10c20d145618cc70bd220fc430831f068a018c6cd8ad9154a081c2e18d7b05f60c0456782d903962b145358acd02ea3ee49bf83e307c2256448988fb013a142480580be9b37515c4c34d7b873e2b5a66fc5df0bb2058c66f4d7991ca35aa6b7cbc52d8d35ae5668aa514d62b0c89a8ac09aa30b9c8ab4d4faca600ba67bc5e9107e45b46684ce98076058c68494c499bf029c005864f0935331e45c904498cf20fc2e0808d00aa002c668968d0bbd3196301973098bf078c0174c5d8f8a33f262dc4a709562e5a62cc8c510b530f634694d6986b1d949634c1fa3c21bac3d74c0fa32a0b5c3d786ed13892fee1cf922297cb068c2954b99a1ee35ba54cc8db1342166c86885c71d9e000c25a488991122b62512c4bd091213fa2b7c02f0f9e3c9a2a3c0cf165107ae00c834318b6027c1678c87278207e401f817f0a8e07ac014828304ea0a0483d844731a622fc46486010cb907ae00c809f059e0d0c64393c103f2151c0bf802f03d615bcc8584bd091213fc512810f088e058409b80e4944b205c826456f868601e45124547805600b42c981eb0926340c90e84fe813f0d0c00c809f17ca151c62d93fd153200bc1678c8727821ddc01f817f01ca01ec2b784bd32151dde2c98c590fea303a3a8c83708d1151e1a180190a8e321a356c6dd1bed1626242803f097216222a3c3430a8e018c356821917ca2e6c33682af0b26154441146ad813e0d0c7aa831d08664f022a3c5470bea1804303860b0686006435684a309e23da416793bf03da1d4445a8ef90cd91d463a88b39166a1ddc59947518ea22ca4aaa8d2c8ea31d445918b250eef1d646f38c5d19e11d462cd8db30eee166c6d987511796275a3a8cd7520d2379c3358b688d5b2f945cc86ad007a1d425f2c09f068602140c28f54973300e43a8c2cf0cdb0d0c00c866d04611ab61a180190d5a01ec01f8b9b058608c498b8593183d1ab600c8343173215be1a1801931fa00bc00c859309fe12140074547813e0d0c00c80eb0ade3ecc03d817f0d5a1d445cc8be517f6151c3a8809f1f6605fc00c834318b600fa2a3d2ff0a02151cc7e802e97f7027c7d98019068603ac03d856f0d5a1d440bf8b9917ca003c25e92ff329a07742c9802e97cb5e4c2ed4751813e00641a180eb00f60d0c00c82cf0b1a08c49e08503034e12e400746ad80323ffc04f8fb302fe00641a180eb00f635ac3538b992f2600641a1809f1f6605fc5cc8d6b01d601ec2b786ad0ea12e660e994ff007d1d4600c8343013e61bc07546ad8d4e00343a8954b329a54c4c2e46a78d4e016c3564a9983ba0b249e0456f868602140c28f9886275adc01740cf8b6a031e2ce859b165d027e04f80cf06860064063803b014605fc7b49381062600349e34313819e0d0c063817f1f32027c00c8161329a0c4c68640c7813e033c1a18019018e2f942b7803f097e02b40048205190d15be0678be5013e0d0c00c82c3278208c40e98a9901425e4a063c09f019e0d0c00c808900f602140638b992c8615bc28084bb01592e6600681d325d2353c01f80ad097e4f122b7d643090a308401782c917f5027e067834300324ff462d809f007e13045f285030a02022403d96430ade122496d8ce70159027e1a1801927fa033c04f816102fe003c7cc84bd010a140c28085470bab3084c67802e819f0d0c00c8b9927fa30d401d80cf184230f42ea4c3580320d0c5cc8c5b019617d4300803f18be316c01f84c1186a02b4005849f0b1a13fa62fcb99003230f462c4c5b83f60b0c11845d5813e003c25e947c819f032c5cc85d5068600649fe80cf063a2fe401f809f02c2003c8c4843d097a08643a94c59898216262c484fe987b032c5cc834300324ff4242854f001e28941678c0d1fed30d6af5849318dd307e27f8c0f8a9e208a5fec8b51a252e66067834300320b3c9df93c1034e2fec61083430032164c5cc81d309fe153c167882304620abc1024bfbafd22fe601e8039058608c4671843c97cb0d0c00c8f990a0614040c2854717373084a8e802e97330d0c00c8b99014212fc25d80a3001e354401f4b998686006416782312782069c54cc205007a00e454c45d5868600646438343106a0c640e995d51066006410c8b991f3217540fd87470e9654c40078a25007e162427f854f1fed17561a188350632074c2ea803904092e661a18835063208640e998852baa00640c5817f083e10dc7ad8b9901d617d45cd8205007a0abc423805b0d4e22825cdc343106a575418c8219310a10dc3a3854a973300640678b9903f61d2c01f85890a052e6610282af0a952a6626a8a3f801602b22eac3430032504c0728f990baa181c423820500b600f4353971e944b027c0bf8f5487b70ae41ed907080cb0cac16c806505f927465b08919165a01ac46748938ade15ec36c489186763fca404c5ff28e9200e04583410c06448a362c2d1053e0a8c1be46a9878622ec43d4689aa361772334c83d1ba9174e170831725da022ca204521974e16da27ccac127322a921e8c543005d0f3e31e864715c61994572424f8de23e4a0fbc23d0f0901ae596991116c1016e02d81f701ba01ac34497c483ef07dc127806b0d121fb444d883328720dc63dc8a3f10410d3e0f1872885bf210475f41f795aa) (ReplayFast.packedGroup 6 0xb84762886b15a60e1c7e28dd483ab44442f49365107a434c182807d188a28c40ea8ad9159a2b2c56490050b462b0c71189d90b8e128c7398a6313e659fa739c8810faa46243a64e2393e259fa0ead111107a19a4869830500fa31140ea8efd0faa1fac71186fb18120b847958ad91ce6220a79dd8af1665388e5188e229dfb28c477e8e239c46003a77ec5e9107a003437d8d990e9e131cc438efd0d4e302417095e69dfb00e40ff41d580fa28c488885e9194220f40ea9811230e068cbfc41d580fa28c488885e926ca20f48698305188a1fd43fb8efd07fa18b431481d5007d3bf617085bd314d0156517805529c537c60cd84c91c75376e60094f507f215b43534c1d8df611746c7455b8ab6239c92285f30cd20c7c03e8ddb324a5704182883d188a2b0c5668a6b158e0f6e565859d02ea3cac1ed86650d6e27c451bc9cd13a716cc60e8ace87b72a8c5788d85163601ac00985b3139e274c63688e11a96248c47289ef217605bc1ed90ed2a7261a2473c55b2b82006c03e883d188a37c451b8ad711ce2c1c5968a85169605d42ce8e2d1292219c5788f191cdb1be47b54e2d965a294452a89cd13e616cc35e806b0afe38b2473c83d188a2b0cae08a6b060a01f40ba8ac7198e2b2c2ce86b713de32944c888670c3e1e7c4738f26946f20f462283050ab65704aa38a369c7720f437c8fc71c7528de5618a5b1c6507a659081e90b65239e37c87eb2055156e1828acd159220f4622807d146e551c18290051bb63bf456180c711ce2b1c5678ad714d62b2ca0e8e6d158a33bc6f4847b212e0a741f1855b1c0a23ec4e690b314a24712473c83d00fa2cb45518a85283a36140358e051f9e2724473819a9cdb298c4f98a5d194a297c4ec89cd00fa031c41e8341283a007c2e485c70d6e02542518169033603940318e6d23fa2cac799cb231d8a2c9a77eca372a8e01f46ed8305107a311406390051be22b0c730cac902ea1adc4f68c6113de32944f889cd159e2b1c56c8ad71982404c8e2925f19dd376e17088b9077221ec66995ed025e4d5a51bc305107a3114b348ddb283a28dcc928acd14d62b045619005159205d456c8e611ff928de41e8c452cd2376ca0e8df1146e2a145368a6f14ea64dc5414df1860a2b3251bcf2b1be22b646778a3714b937c659d8b3d15ee2b8452d910a9bb70c1403e883d188a37c41a086691bb627445ba4ddb9dfa2b34795866b19de297c4ec8ddb0b8d3bf65998b1d16165434c3e4df1860a01f441e8c450c1e49146f89111063e3bf459d8a75167a2bdc8858ae09dfb3bf46edc4a30336376a77ecac71e562b5c4e88ebf8cd633bc623906893a301ac5838af12aae33d44a44305b1860c12467c67520d10c1641e88c31bfe0c1400686fb1b1e118c46787eb0e9e07fc218879c9233246402d80c6919f01f441e88c310b617ec3028dff188a233caa38dda919f01f44e888ce9bb70dec6ed48cf80fa230c41e8c851bfe216c30285fb018e2b5c75f8c45158e2b3c5448ac51e4e376c3b4847b119e0e1c97c968a9d7f0c1441e88c30df63afc42e49d1959e1b7c569437b95864bdc56b4305907a230c42d86051bfe3214622837b13a20c1437e93a4860b20f403e88c31bfe3114642885b0c0a0dec4e8885d06220c140f392750506597a760c38306fa057491a4e3f87b20df4795437b899a537c01e837a93a320f4461885b0bf618146ff8c85326a01f4622819b1c46363c36d8837318638fcaa38efd1e661f543fb8ec127d64ecc1ec8161001e01840318ac71cda47f44e48c6111062c6c5518b611e321da44e84e6d9e0e39b2760c3d306364b4c7604f338cae07fc15082ad054e152cb6e4efd8fe65b3c0ff86569c7f630c41e88c31bfe388c6c788370db6066c42d85fb0c0a321403e8c451dfa0e1c18d80631c7e2b0c1c78ad69c7f2b9c56e8adf15162bbc57595770f4238fa77ec07d107a230c6ff885b0c0a17ec0cd8dda818f3bf40638b1c9bb72b1c5678ad315122b1456b8f270ed211ec6ed4f2bae3a2b02793cfef15ad3c667e88b749e0f2d045a487a116893b9e58c847b16bd39b65978efd16822c7c54a8b451cda2c32760c31b2b860ed475cc5952e0139b636f8e3f88f61da44674e2385c6556a1bdc7f529e901f603e81db0de2305c17195ec80fb38fc71184c91c7e388c22e8c6f107a3b043788727101a54540ff88b9115a3ae44618c4500fa444418f83411f92194c1bd8e329c471bc441e95231c4639b203ecec1118620f471f8ee71d72183c42c88ad00161bc46228c6f0e4e39b400f8d030f8e203425180851f8654540ff80391f9202b4072816900fa4014ab389f114be1adc7ea8b569dfb031c7954ee7891212f46378e6c9d733b0446188ad1c7e1bc4afd883d188a412c247802f0e4e291cc438ad9101a17a442c8603200a41ac96984a30ba63ae47ea4ec19c7e1bc441e8dff10ba39b422e8d7f1d7f0c146044eb994be298c4ec89f31d6241942e34eb194ea2cc47148af69d474a7c6c34e6d8de23634a914e43807a0b4271fc6f11c774b140074e33959a2b0c56c8ad714d6442c5604e239bfe20346924df1907a216c4618acc9bab0cfcab18db3ac6a0c5a6d4d3a12ce648626cdc293279a0dfa6bdc9132d31331e85e8acc922735e452b409d8bd220fc04e85c10a9a126c005845d2002029c0b185d8813b)) (q (ReplayFast.packedGroup 6 0x1de4c6e4b4b98da16cc29e9103181e233258fc003008a63748ae8b0d8abe144a571c66b0cc22ac656c8a3180b62b2a4e7d09314c525e698f8d2091cf20fc6b94887a34646ca060c305159a0304443865f2f8a2b6246ec599005a0b42443c0c100fa20f4622888711ba239c5838b6102ea1adc4f78ca512923b145788e6d16dd239e44388dd00f60d04182807d107a311402d88ad11ce25e45978b4131923b145a24979907a311403e830500f60d0444388dd11ce1fcc456833f10ce1e7c410881f0afe1ad44f7899112f216744e78d350df24934a18929f25c1273e4328f33208a3cec59b497990d60e1c30f86210a0e03c470e961705c20e0c13986c491cf22b402d8a5114aa27344f986b71d6205d464d90451dde2bf246ec0c100f60d0403e8a8514f629d446e805b115a294453b8c9b208a27348334887818201ec1a0833f107a31144438a8500b622b43f98a770b4623745288a5513b227cc2e386b5094615fc32b94f50542209a46ec07b06820304542807d14f6219441e8c451d8a615453f82e117a1221e41e8c451586170c060807b067e0c1441e8c4502ea1adc4f78ca512922b6456088ad0fe65b3c6ed889c882b00a432c41d59f8a39fa060c305159a20f4622807d00f60cfc432887d11ce03040ea8341060a1052334c38712ed10567368a6b1586331c7f7817532d507567b586fb05c2556c00780832c165cfa060c07b06820c7c182883d188a2b340ea80c11581075603e883d188a219cb0b879f03361be43f592fd1c75030652b88e514d621f479580c1158501ee182807d107a311488890d30cd2075403d8887159a237480289cf2b8217cc00e8ac712f2199453b8af9082a2b8a4bccb0716962a14578859d02ea38b44a448dda1a62b6433488dd15ad0e2e1c5897891bb221c46e8b0d107a31140ea807d222257042f9801d158e585c5288a4b13fa27346308a3115fa2bcc580847b21b21b7c3d08fcb00c61c6c3b4978b03762a343ea952506324ff45584a31910e28c45604b0d907a37c2558c2e52a2128c603e83052222075403d8acd0cde19c446e95c10be62b1c30c894907be0e3c5288a4b139a31844b9841514f629c423d85b30b7239e441785a113a30d9c8538364882b01f40ea894914ae239452a89f31496318452889cd13fa0e3c1ef90d3060a444456695c10be6007456381750d7a10542bf82b50ab62b3c562823308f606ec2d98e7910561f54981871a91bb2b2418290d300f65e0456641e98b3a07a2443c07b03aa19a48699111060a01f41709547200a170c2f98e6d11ba2d544438b2091bb23744e7886714a227f44e689d10cca35dc035820a93a32c7c5868b41168a436423d86df00c61c6c0dd8318939f2dd43328b4891bb3c643328f0680f701f433481d5107a0c1462289cf00f62c8457a8b2b163a570453981750d6e27bc65289491e6639b456f407b939e01f433481d5107a44448698305188a274403d8afb16ae362c44393f115c9221e182807d169a0754aa38e6d167e2d442ce8ec519ea07a203dc83d188a01f4182911121a619a40ea89cf13a201ec5838b3d2b8217cc542806b02ea1adc4f889ef139a32942d989490b3a2bc4aa38b4a80f720f4622807d060a4444869866903aa273c4e882ed11ba272463689cd18c227bc5288f1d0d6e1ad4433886b0a7609bc03d987d2b82435c841920680f720f4622807d060a4444869866903aa273c4e889cd14a221ac13783871392263463082e12a8e0c5c03d95c11cda3c1c518859d0c3e1434762877515fa497c4434a31b1be2c0203dc9cd14a231b44f78b331d6262bc042807b166e462472648dd907a311403e83052222434c33481d5139e274446e8b3314620b84aa39533019e11ec0318b0b062e50741c38e451d6128c657b93f115c1237641e8c4500fa0c1488890d30cd207544e789d12b8217cc46e85b91462018c52e8ca510d60e1c18b82e105c60b94b0b94fb0335237655882e12a8e2f6c23d8afd14f623745a04bdb95e629c458688dd82ea47f435b806313de237418b4ab197b611ec5798a7115625ff25edcafd14f62ac4aeb4a318b6616747ea9547159527465aa8b0516ea2cecae085f315063b9c0ba86b713e227b44e68c610b660adc2ce8aef2a8e2d224e7c07d0cd2075441e90d3060a31142e18a31283a27445aa8b0516562dd45af95ef16323b9c70289c9139e31b46308d2b131a2f7c4f782b720d21ad457784a309b6551c0cd8b49185e2db4440861f0eea1c524e8ca31283a170c03e866903aa20f48698c4517b62cb4035891913a23814aa389c9139a2d2c4c68a510c3e219c283879f2c763c625edc30503aa28c456680af0e622f6c5288a4b14aa27344ec8c6113e643846f48cef053a2b1c49790691c0a3c1454c4bdb907a311403e81d50cd228c4a0e8dd52c2e066c2518bdb2ffa575c9f88af520d211ec730d3ad13ad2f6e2e18ae715ba2b7cabb8bda9bab20f403e81d510d60e1c51882e1062e018c042807b231239346ea8f329c9b066c3f58fe31c9a3f826eac83d1bfa34b44e484a318c239ca518c305159a20f46228ac300fa434c33481d50b8659a47308a6a83ab0c1456691110bd2434c0ea97811591075633490d315ae2b6441e8c4526ca07545188dd50d6d388e041981a9bab51345614a3180fa20f462289ef13da32946308fd5159e) (ReplayFast.packedGroup 6 0x5d5a5dfc6f3225a347c84f82e9091e003a03bcbbf213d010e06180c5008601da94bc0fb0ea641ccad3961aa42b0034004990b0e5111ce468847317613f663da8fd915ad400e17083829fb31fb47ec8ad893bb0e544ee4fd98faa1e7c1ec8d389113292c63088889f5f220c56c4e2fa6d22b62658c7970aea1e6a0aec2e119620574604c6f9181132c641f82e1007a094c82d837d0562462c658831b062e44b441c8e2f03ce485437f85e9005a400caa385288a8b1e5c3ce85450a5138be01e82e1225a20e42ef81e7242a1bfc7ec802d0a52400a658c2e120b620fc02b8fc52fd505761708cb1062a0c5c9c6837d07060574717803e996332c441f82e125424e3412a831b10721bfc007964300ae0dfc94b803f02ca3ebc76c5297907e00ec94b8400a54320fc1be83831d9605748c5803f252f1a849e588590bb938be41f805702560f4c08985e90d2e5172658c83f05c23ef41d6833b271a0c5c1be91a507060fb401f805702560f4c8c581130bd2177c6588e2ea08f411c2e3430fa5d60c3c2a685c0a50f180c1a0808901d5496641f84cb2862531292ac12321cd22eeaa38653117222ea924c9fd139a24e4923d815184d475e4c88c6112f93b2e1c1837d02ba1002646d6a70d6a03e44dac555136922ee5668ac72a8e194c0cb88bb191a475c56395470ca6065c45d8c8d1b06031c1a48f5b329240b441d92c315b23b2c564966f1fd62764b654d83958e360c56691d795862b2c5528a6b0b3a475a646c65f2a8e194c646883b1136227c15883f931d1323656c9547198d22eeaa38653068a0ecc7df88bb0aa2195409a8c8ca46f1994725523586fe5de4097802ea46724cc1bf52319faa2b62913ca9116462c9436e875d0e2d488e99d8866a22b16748fe85b3222a01b40339248a2970954c2243e58fc60f9444150b7a296219a373c6e7216d3bf624a94b483a3074477e965ca44312f427dc48709f5487637d84c92c261a3490cd54b1b6a584a65bc7290e4e078c65b52158506079a8f9d4311a091e2637c8545287a1e228e5c86716e946ce41a8314a36307e40dc51a587de0df28c7d44f05525d328bfc5e30bba130c30b4ed982ca3b626aac6f128f108be11785511001353e0fc81d3059e08aa400c3371fe630846a7422f866e0b8c172800f045e369c6aa848f0a9e47045cd8089061620026aac5511b4e08bc63782cf238220d417282e3106e003c19b8c21173600bc04498fd003a12f4436874d2bc620342238157011d0b2651d8a39194a3184433948d167508be8bf830b05c620d4045808901061be419b800f100208bc01782c90466007425e886d0f131e243a648018a9e121c017801d1aa908be41a86f910021514957846910da1d2400e822ea2ff1be48c78835100215448bf518f866e4b4c18b517fabaa1fac957517780d6555a29fc7eb0df21edc411853f0f2945b63db8595103d455e7ab822ca29b24cc1f784429f63180c7d851358c12490288dc4c32caa543a658ccb1025e1be4c5850ed8df21fd445a884105be4df42b996b32992302a872c6f922ed436643e900505da3f546bccd7914c9435e37c8fe0a1a322dcb4f50cd8d421a8c26190bdafae00fa853c08b005d426e57f87611519425e51c8c6114762644990509598a63f52849c607003246c283fc00b011941f63e28d24a0f7329c81e50798b3a4f72838d25d188e49aa827c54d02761962000c1c300024a1c17c8125209d41b6583805b15f1419e4c68a4a8a2b0cf400c81e1319a4ba428a8d7f05ca571281ec7651095405e4158ca51322219c3bcc7790c3d4036440829d110932f61a18cbca003446c4bf4fff95b24a8c5644ff78676231c4314feb8de61eec7f2c7271fb715348db4ef18c9a3bc25dec799177a2094233858f0a513f46cb689389f9f632c44e857b113d3ede01d81153225065e45c81969f5f17742f993309f5b11ec5384f93907e17720cbcf932592065a7c9c3b910f615447c982e100123ea4778802f234e015ca404fa9805204e49494197877221ec2a88f9305c24a5c13c8f13005e065c09c81a925253e6e17083b929563cfa7c9c2e1077221ec62687cf0fa204bcaf681db2afd3de633282b684931a3c1244f6b8f4e219a1d5c2fd05f2049413783aa9ed354bc2d94f4980263ab279dc5f92361083e3dd86f3041d3cce63690e513893c1e3af88e31ce13c1637887529be71b746f94efd84e608b2777c2cf1e5139fe441907f246132ce16a8cb2903b56a441e881c86f311b446a83789ce717fc62c4e6d8b3a24da726c605236139169a2861e9c7722fc7d64e2f8aee12fc7dd481d8c0600647ad83492eee00ec01c92ff103a3ebc9df4e2d8276196a6f8cccf316d2376cb788dd29e9376e05180a128a6003a6eac8450e9a545c8c44daf9d464a7c3fb8dae9b6b21142eb81631a09363696788809b1720fc7174d77867e01ea6b9c83d0de236348354cf587861f149084c1f94be222a607c8352eb12f6e97f803b1ffe063636c813503192f4641f883d0c0a165c46192211b6a00f419d92dd29ea15e42814b4ba5a604ec37f872d0a9a117cb82802e9333123c969872c80073294636859d10d6219c2d9826f024a14f447788d9004e24344cc8a2117a2000c03982f11696307c4e240038006011c9a14bd198da16742d9853d132211ec23687af169601cc0238045138a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b365528acf151242bc562896b158d1356cb7803d0996352432b86fd03fd0f6e30783db104e13c477b43db818e0f643ea87f3200a2b647a6888a85d3216c42e85f721b6034c06384d5106e0b4c1ed8f6505d2363c00784a3098e65bc3ea87f3181a4014352816707b21b349fc8c4918e51b365518b61165a2dbc6c28ee889ab135437d883889ab20e437e8e19001d0f6e41b991b19da41cc3a682af272d065e45c885b10ba0c7c05287cd1e262f1c11187b51b2a4b4c66987cb188a065c6ff8d3b07b621f41818fcf1232183c26a852d106e0b8c172800f0d9a307443646cd9da60b4c4ab8c7712c62b345648ac72a66411c23584a30ea10f6e2ad8ed312ca17cc1ed86cd05a657b40dd94091da62b1c66a8ace87b72b1c2ce8af9167e0f6c53b46cd95b2331c76986cc92cb401406384d505a61b3649c8a5f24611356af68e031f5103360528cd302721f347898bc704464b4c3e5879f106a20f441f80c7019a13547d48e39062e0bac514800d0036215c24f850489ab22e40668827014a1f347898bc7107e088c3da8d95107620f441a8cd3027204d409792d30f961e7c26a8965107e031c41e8ed3107620d4698880b05620aac82d84431c7e13d6b1886cd15b11356063900504463b4c45c88bb09ea58c44ab89632d61033605287cd1e262f1c41f80c704461ed441e8cd30f961e7c45c80cd09aa28a2698c83f018e20f4769883b1a62111caba91d52c6239f456c4d31907a20fc063883b200a3b4c9a88d31068e55d48ea96311cfb3cac366d0410d9934c641d9351063e20fc41a834b250a110c1ec95cf070608d48588c298fae222cbc4817c94532b1c5678ad119062b1226ac0a50f9a3c4c5e3883f018e088c3da8d95107a3b4c41a8cd3027204bc969879f1172163427a89651f5238e418b800d0036215c26a850092cb20fc063883b200a20f441a86a906fe0e0c1ec823515b220f4769883b0d9a297c52e89fd142a2b3c85896e5157263d43c046cd907620fc802888b15a61f5c85846a99da658c449c895714be31dcc6d9969246113d645d8f5b05d658c4250c95718ee636a175c33f062d033641f80c71b2a20ec802883d1da620d409c8135025e4b4c2358cff1b1213d42c684f7001600344318fa926a20bac06688bb3146436455242eb8886463c1c1963128da2b1a066ced30696039c04a80ad02c24754b188f2b1af2255c49b8a5f12c6259444599270fae5aa2052c223117221ec1c3813b1fca033441d883d107e0294614854d005e31ec5e28277050209f4b188f2b105220847d187d5094218f42dd8647200a1b3443191c7063e4d4427b888b045a297c4b482ea8943153425080350b2e1952052c0cd107a20ec41a8fe5117221ec09d80a5005a150cb93864b0c82193c2a4881f054a28a435481972e020cfc4318ad91cfa34c40c9803b01b2202cb3183189cfb20ec41f883d106a065c45c86410c9640143548f2b0faa222c52f8ac913b2273419f81970c9e1904063864b200a150c43d813b0b92171c04a84a3203a62fc15283192cc6074c112880b001e03947db4a29917220fc063883b200a088c5148fbf085e0b3c219886321622b3cb18883f0dba255c63b8963158e16d40318ac9107e41a42e484a3012a2d04cb492d896835af43074a2982765c0445d83cc814b033441f883d10763f9445c887b02760e1c111802f237231ec5e28277050209f47959631105220847d187d5014a191c31b8597018e4d443668a291af2297c4458b4116861b744e28a07158a5c445644b43966a19d45a14b41a2c62d026bcd63112d23f44b544a298d9e5b32366c9b7040a202c0068e7c814b22e441087d510763cac41f8223238e029432a90050bfe218c18f93511116297c532896911ca1b3440e8d6a8d9b58c4175caa5159e28a454440a5907a20ec31e80a4819b3f9445c887b0276216c766802f237231ec5e2827d105220847d186cd0faa471c30585ff09e2421c02d80a503361fdc3a980cd107206c417540cd80b60334795865f15b235e44454fe5917221ec09d883310b63b3401791b918f609f441488211f461b348e385ff263a13c4843805b014a066c60687f7231243ac0664ecd9172217409d802d2e4e192c3278549085e5c0445d8dff0799088e45c87c51d9a3f94419885d10f604ec13e842f005e15342a4872f04465c027f2c7c511723f92766c7c5117220a476687c5117220a4419885b10f61b34b93813b238e00bc27a82810e5d3b366ce91b6936f0abc15088208af717cc2618ecd0af648622afc83b11624dea11ec55f047a25544db80370cf659e29bec18b1192111a9bac2c707e611129abccf528d6334a9a2c823086a207a9a1c48f0e5948d62a892d324694c7e98f8f10a6431f549b4531f878a5082374c6e9138a067c39e4fad9f5a29ca962c2e325894c6619e9784939f273c15b5027955e409c335805b157d448e0429122a62b13241335307801a1bdcca948758de2078469287cf10ea5e12981c1650d4d421e843887aa5fb1bdc0f247d18fa20f2478847d1915221ec3e88f1080ff01fc00752f78fa20d3a970cd9d2e014b6e275954ca56f1a4c95b52cf8af61a9a964c83b115e216a962c2e105ca56b4a2a4e39868238e2107c5430a9a083a95bc695007d33b626694df19d94ad61a4936482db05b44ab522d8bf6230c91652a18bfe) (ReplayFast.packedGroup 6 0x50c0499111068a0c7c5e392b500c2016c01e81fb2fae544ca1b8837231218cc56b8fc9058a10a41fe8425056613bc8ab41438126131c0a1803d03f65a74a1b44c7978e4ad402d86330139050e049883d22220d1418f8061178e4ad402d863315ae050c41b86fb02161004212863b093510962e080631b96366cb4c96311496318456c8acf2c5e2a943d08da88217462437e883700c2016c888834515ae2f1c0858c290cbe05949f5830d15b1050e18f874f0e9a07e410f8143007613340cbd5a720fd050e02d803f2a8650c4263800f1e2e5f9c3cf92a52c6217040318da91549024e06e842506924eec21280dd14b2024c01e81fb286e195c37d95610999024e02d809301ba10944898c77007e2fec6bb9631107a01840a186db2ac2065c52f96691271050e02d8d492d0a03c40a14bfb86922fea63bc05b01ba20f42128c131226024c0308d7715b22e2c32f94691fa9065e56c96311e5658bc0cb8fd50dbe557cb3491f682872b647958acd028629746778ac8971700ec61491891daa2e2a52cc913084a037441e805b012601843ea86cf1aee303452c8c138bee028c93c4a5995b25e2c52e8ca52c2e29625fdc609222115ee2bd8ce6884b037441e8c430849244e06e883d1885109602d809301ba304c212883d00c23214b49991d1226585a212cc1300b6024c0308425154a2b5c5639631158656d45fd806f1fde36a25fdca7f14e229ec53a921f17f61b7c3d0847b0b364372212c061182630dc06e805b012610943029240884b64a4c8e961714a2292c630962f0dbe1e8463b8425321e2b7a212c42515ee5dbc557442598c227342cd8939084a6094931866b303931de5398a6d14d229d416a93de986f016c56c4c29801600ecc5d4a59985e2cac5778a591579304e6bb80dc8d9b20dc17186cc97bf111c21f815725312f2e2ee91c901cd2f1e41e8c6a977b13246cc4b41869240b257cc38320b60962514c2ad0405277e3478e7692d74cec6994965b2462a22496cdbd0b663eb453d416f82de2f2c48e49238d421fe473b48bb95ea29bc55494fd15f122e607f838491170034005883f0be612ec2ec85df02c63d0243cc3d91dad215e3328f46903707e462046cd85ca53ec6c746a982ca3f3c35345c5895a30dc6db42a18b5e0a82297d0150c3d13d63da8796894317642ef8cdf02c6516c2e04303a0ca2b22175c27704fa2ef2174cabf16c22bc45838aa319662da2150cacf154a2a245638a6b18ea2b12111c03b0072202a0cbcb4d19de2cca0b6ca9d151e55c454940cda1d64622052cd6b15b1018605287cd0f6a088c45c8d951e260334408806110760c0c44e889b0c1e217421182a30d4e0b4445d8fce80c303340528cd302721f347898bc704461ed46ca92d305d2018445d82cf02da065cca4896a82db22ec79580c7044620d441e82eb1da613d2030c223014a1ed43e68d95178e0ba478980c7019a206c4088cd3027204d409792d30f961e7c45c806102da31a496e833b032e215c168803d25fe28a20b6ced3200a031c0b684a110b60a8435489c5125a255cc9894092dd2275c5ef8c77195e1c5cc36966c89432b248028ed3018e2a944e289d709422c8cc5285c5212112864968bdf09425b8491344a192ae31dc4968bdf1b7e51b423d84a11c624dc2250ca670c162a3a150ced30d4a4014063883523aa1b1482d838308460fbc12c8863007e002400680ad0a5e2d042be860b09463854250416d85a658c4362905b06fe0e0c1ec842307de08d412c885d10c6002485880ad1682182c4b28c2915a5018611180a50f6a1f346ca8bc705d2401478980c7019a20446698139025e22e441e902d248a156c36682d105460a8414f929f0cae4a9c36d88370df6461c25180611c3202540b698270b8e277c49180bb31c505b60b684a08d9b031c21188792c622a9456790af15a6222c56344a1955e2c7453a8c730b890ba605280cd0f9a3c4c11188b9107e326c42e819705d2310c21188790d9906ce32b874d036607fa174c8b9107e065c05287cd1e262f1c11187b51b2a2b641748cc71b050ba645c883f10b617dc0cb981e819b02943e68f13178e088c3da8d95117203340cb82e9329222ec62184a112d6360c6638ad892d72a9486c8ad8894302943da87cd1e26088c6ca82e9117603340cb88b92c62652443e830312d62464624860f0fe63b4c250460f913a059444d42e9819a065c45c885d044602943da87cd1b2a183c181896b05d265046098c49807e1a9c3fd8c009827334c09a92d306962cfe1fa844285d3183c18182e9014a1f3478982230f3e2b445678ac715924f9c562496b9f4a2fca0dac12f254e0dfc0da82588c1f02943da822305d203340cb88b910b61f347898cd3026a365496987cb12d6183c2fb8ac723f22b42307c85d0696110c60995cf10b62cfc3074c13b2b665ba59fc443306e453401f8fa51c2e029c2f1856b1826209a4b5c7b504463b4c45c885b10ba1f347898cd3026a2f1c6ca92d30f961e7c2f9860b018e40144b2801b06961aa42219837229a0f6401f858d104e1f542bc93f909fe0b4c98d883892cb2afc5518b6116d260f481b44d595e20b5455f43db82ca2272174c0cd032e22e442e885b014a334c09a812f0f9a3c4c5e382230f6a365496982e90696110c1ed85f309aa30341f786cdac621b32445c6df0b89)) (q (ReplayFast.packedGroup 6 0x19dc04c85c894b30cf452c4f7587c63dd29d0c3a3276d13ee25d84faa73315e4405429b8e7a0a6c39c50a387c6428a701c8ad2d9e248c701409d902a558404e537b9356298433e8f48a6e325a44ec82f9105e36da9b6c83f0bd23aea9a6c83b118a5b3c95b8d80a67750149cf933b0ce223ec4dd97bea6773c74994d1390d7505063308a3b1472290c6528d2b13e621ac13789910b46172475b86b7138a18840a0804d11de0d74a80531d91920b3c96e531b8f523d1c93791931bd54b762cb8828a5b300fc95ac58f245d4a962d18b8ea143248c85052998c063a52943c8b3250b3bfc95b889aa4f31fcc5f346958d2a47e2934c58d007d498e0868ba09317262c28952598b3a6262922cc0d19c6195a91cc5a32eda171a22dcec308b548be45a975ea44f20847d1880aa433018456b4c47988e37a28fbc8c9181a49a48fb51f987ea53ca8fbcc0d007e0b1c41051db800628ea050c8452a96176405180a123e5376e26484cb108a376a8e9cc21083a58328e8c67f269947264648c21088210fc0c49189859a00ba8c3d2b711413e3e45a87f307e23e3a8b1c8410fe640d445a9157aa2a26dc9c95149909e318c64b4b3f83062cfa875d4272c3a4ada484c6b50d6e14ec6e840498092242286ecd070fc248e2274c47b0eca20ac9958dbb0392072c0e1903311d223bc29d85b909d201bc00a4ca79096329c7bb50d98fc2315a86bc2cf25ea208c4649410a19719ec1f18884a17f062c4648cbca143508c779889ea123128c93d496b80de25aa843d16713dd41fe7e39634a0e717ec92050658bfe3a52820c6712fb934f63048d3ca03b54dc80e50378dea58d272ec6611cba49f2688cd11217d407625685a3134a275c2e58c3b01323ab2027c9d91412171c2e68cf1009e474a80ac66b14a2297c7bb867d1e3640345d94d7b8bd220fcab08c6b188632146bd4fe58cbe33427e8c60310c12c7e56e927d15c116c60e185b12329265645482eb80b61ed43f6864d1e22192c1758ef08acf159c14888fa85eb049420682f52931120624089950b0900ce2ce86210c3e2c7c07c80330a253f26167859710523efe3da87c50f9a36527dbc7c5206a077c7884bef8eca40f45f78fca9f5301b46d54f9b80c6576a7adc84f14763294698853d10cd3d4e9a38f6b11de497c7a6d21311053d063f18f189e4f5ecca028bb29e370f8c78d4f1987c2220a0bbd25702ed3c3633893ce9def19c49994ee9824a16e2001cc6d000647f276dc2d900d20bf22d8c82b105e16c276bc8411d4a1fcc6558fcf0c1e1a3c95b8b8b19c63be437d86570b2e537a239c3910e2e1c540e184729dab1bec37e96429d9b1ef465b4eb5a7324524bc14e7d8bce511a71fc0fd2bb5136626c85b2914b229447e45c58dba171260ed0cb214105be036816e903b1b3c40e42a5801a307206fc7fd01bd044615281109c730244ab7455b8fd6435a084cd770ab500d602d803482071ff470e400f8206003a07ec0fd001d0246084800e80f301e4007405d80ba003a02bc057001d0106020800e8017002c04841178016045a089c00b022502a600580a88013002408940a78012029a70cc59d08ee3a125e3c337178d2cbe5578b2f1c3229d25a4cb4916aa198459d4e319782347a70cc06f2445385e03191fc9c0720ec76d4dbdae6a00fa5f4cbe90151296e52d8ac2900b22bc41d9059113a201495b4db196562b7c5398af529d62c826d4d8cb29cd361633a8ac89b070f642204d3fa5d201fc18b4d3b8b363302698c59b1d06213a632c4892d7130f62f68c3c810704e4789863d010609d47cd48e78aa2110421f813504fe00ba401c767284902c651c80b118c24032172c22f1a4902b604483410c06007c4018e4f250e055463288e7015a48bc1728497238634fc18c4c65a50e0d043018e4f02aa3194a8c80ac9a03069c1004ced80723b2a66fd1d106013356310861f023a11345d44cb3a94a42fa018c03100661f924bfc66b1c0a272463689cd18c227bc5288885201a42ac435892f12fd32be1f88440814302848c44c779a020be2614cf5324b258245fdc4c924312f1e1e0843c9717059477d4a598112476a4b6c96d169d024e319809292db25b45ab4913868a50fc46282cf0bfe3ec401e996e91130c8cb6f4815907e17a463547499e8e37ac32f84a329890c8e6bb8322898f20dc75a9188864720f46218322884b303432b4323814a024c95a85fb0bd2018410fcad71e4e29ac5668aa51586050c0ba8f0d173d065e5358aa506462b0a0a1cacd02172b8c56440a5814a050c3fb87f50215050e05287d5012620f48888345178e4ad40308ad70fea30340a184c7043e1d4c0cb9072843f016c10f865f084a292c630888115b11096433886b2e2e3c647249596843f07e410f808d985218c4ad6808c843f04345c54143814a20f442d91111026050c11087490a05050e04980a5107a216c4099221102a303495a8bc70ea6050c41c8c29001e023427794d28287024c052883d10b6018402d9111068a204c9108c0d15ae1f545e3865f02ca057c0a18f652add050e79588892d3102960499111068a2f1c41e92b502861094489810b0e9e1d340fc821f097a18cc007805b00c22b5c52c84eb10461e7c8e08db11efa4ca427c8a5711ca029252cc00f26da1702489c4c10cae0884214c58d0a05042e085803e884b) (ReplayFast.packedGroup 6 0x4aca1c9cf1307920e4a20cc6f7206d0e4e3288f130f9e078c1c9831b106e4d0c95943939e26078c32887cf0b7e1cb4b61903686f31984831925a86db1bf441c4327a56e36f2147cdf114bd087e395872f0dee1bd468187c90762003c57c41d183f207420fbc6f92c1105f615895fc82df63fc2674093a59205f4182860914d6434c18f8061012605bc560887d0bde17ec48c86050c1222bc41d805b158e2b1455281f718ea2b3a049c17d02de024c2f785fb0c0a1824457902d043e632c1a586f10fe64ddc835821b2b4e35fa10fc6f110760fcc7cb821e82fb17bc564816f158221f42f785fb1232181430488af02fa26944eb8a0700c259bc32f883b00b62b1c5628acb14d62b4425686770ce6172c04b828f15121d8c00984e508da4094700428f840e37fc656819703ed05f614785ef02de2b04049887d0bf624643028609158e2b145358ad102fa2b4c3d986f32b0e4adc69a417d80b62b2c516817d2c621f4456b428f959e17bc2fd860500b62b441478c6d158a2b1c23d9532851f018443e891900b6275cb37865f1a6a2b4c562875b158e067456b416f81260fe41fb803f115e20ec95b8bf08127024c0b7428d964a481453e41fd950e2a54548920514cd01d694b821f007a00e40fe962b00ea117484f421f8dde4a5a109cb45164e29fc55c8a9d064e48120cec47b0f4254cc4ff8fca82fb31b46528a2d05b644541cb90c282df2014569816f02fa2b420b7c19d0bde17ec3028609115e1ac40308ac11076016c0b78f67063e07de56b8a6b15962b1c54492051dd505be030883b10ba1b94560887d1232016c18f816f067658c449b89c9158e2a9485791b5159505be56b8ac3071e2b145358acb158e1d8c009836d02de31b46528a2d2a6621bc16e82db06f106762f78ac8812722bcb67809282fb22bca568093a56e416203dc0ad1fde2b3c569807b012641cc2fd8ad1287e006c544875d033a2b643eb817d158a165c7268505094611ac694419d8bf650fc544907315a252dc9a6821f24c105f653580930bf650fc544801309ae41cc568875d0036231420287d703ee2b2441f936d10be2a94633831f03925e8c23589f914062514509894b12de07c40be8217146a09840ce82bf129e256a0fbd07315a207dc50689630c664d3c5654093918a29ac5668093107a3e5c8169065193a4114544831f158a2a94564814300261da40e497a313f228045018c61124227cc4a5896f0426085c51a828d15823e3c56c888719de42ac8004093918a2b44049875b0eba2b1454485ff1209024e5688acd118a1b7c0498a89287e0d1448990450bfe53c43ea8ac9158a25e456c409395a22b340498ac529c2275c147839315b10a3e462805b10762b2c93e8ac90bd2380c9b6885f043f2b04b188aa5063e2772049d4bb0bfe486c56c833b154a0e4c4fd97a280f72b3c56980ad14d63fbc561821f00f60c7c049834b15120a3c566817501822b4420c8ac529762b64a70839288332b3400994e1123a27bc061809507262b6402d8acb1cba1adc7f28ac88727297450387492b9a2b22147ca8900360a3a1b6c01306d90a3e1478ac286db281c80e428fa0e62b442fd88c30dbe41147638ac915b21f5cbec93ff03ee281c50589fb142a298499387150efe05f47a3926f037e0a5411e41f78fae37ac72084a31c9a2b12049c07b063e087c56180ad14d62b4c5678fef040e0cfc55281f7159a230c83980930bf648b48228ad115963b1c3eb97a114ba3ffa0fbc39f0dbe05d41b68b9f14a2294c52b89fd12d2468c50c88e50e2a460c0e18fb926fe10644ac895b051e25344668473089a0e4c0fb407b843e2b0c5678ad30dbe02b45358fef00f62b443b78acd123e17a42ff84e11591247e4308ec7106a20fc56c8ac92b9a2974652935b173e2a923b7c8c30bf6218a03dc0ad10ca41cc03d911089c32b145688ac315a605d472e8acb17b630da10fc4e1159e2b4c10f94bb0bfe32847158ad910c62b4446187d70286392210fc4e1159e02b44328ac50eb642c49618ad110c2230c03dc07b0bd2087a270cac3159e02b45358fef063e207419f8aa50ede2b143ad8ad120e62b340ba88671a2a294452a84e1123e27cc06186b7012a197c66881428edf02b4567881d067e2a945618fef297617fc56c8b9f149631843b78c9b1d2a2b24b418675028621563198aca8edf3fbc19f8aa515862e7c52b88e51496318426b839f14d62b4c4618855159a3ee43b795cd1e8e2b2432f9545198d1dbe1f083e3040e2b4c567884915a21dbc0528a0f1596484c47d850d180920761a58a890eba030456840ad9fde180c5678ad30dbe02b4cb48ac312a2207418f834906822a24552839f173e072452889fd12d21c6c71e8300903b65a49b2907715a220743ae8a8892a365a456194bb15b225444618acd19463d2c83b8835103a2b245449385154a4d6c8588a5d2b99328e1a4834120bd254630198a310c64a64544834115a21d7465140ad959e3fbc56280ad068e0d241a08ac315122a943b49384815b2b145678ad30dbe3fbc9b28ad10eb6254456193a5115a230c56c8acd0fae25e4564956101594e965698acf0dbe2b149b28ad10eb6254456186031fde628c056c0ad20bf2a24651d38515492546462905f1946254456c8acd15922f6e3eb8978844f165c302882910c6089c5ed53a38b46))) (q (q (ReplayFast.packedGroup 6 0x27c9a88339015e165c46497a51af25bdc98d8acaa5ef3e5c5638ad725ee630c5664f97a56618047cb52f7a69a2b5c04f935105c22b0497b8ad9061e212c51c8c6123fe290450592b308920b4c26b8ad107ca4e7c46d89a126ae480c2cd85a109665a529abc2e1106e1b743728acf0f762b4a9a8c761061e2b429a6c09f15114c7e4258e85147632948f3910f10ce21ac29e826f2d894c6e8ed884aa5ef0f0c455935710f54b269598f9781123e5a961c597284e35e48a052b983160ce494cc8c1263d4a1eb8f803e9a7f4acc69f50a5a14a471a935c6f1061e4764afd97509ba7374c4355261898617d4050524b913a39dcac38ef29dbb4f2c76e52398fde3fe2916c72b0e5e20dc37b86f51a0601fc18d40d583c20cdc16792e9046608ac8f4953b1abe647c00e80d51a1947a619b81e1059e08cc9748c2107821f1c60b872f0dea5494249986f003944c62f39130a35f125420c85c0a3470e1c6af519da22e077c789518191861bcc3d98209103e163c8b08794947f219c435861f0c4209bc29b811f255103ae04493812002006419e8181256628fc0754bdb8dee1bd45ed435b8c420d6c4424d879b0e0a8c6555027a04e2aca8bfc255049a024407f851d005d45960308ad4a22b031cc6d50c3b2de15ac4134c15959229ac5638acb00de19d46964a7794ae551cbc548a5914a0d24869496f8e56117460a48a58df21ff44528ad700b62b2c4b78093257220f40c890c300b60c0c0a18ac3159a05d435b89ef194a264430f850710ce1e7c081496f81261ff495c86f9107a1d3425181912186229402d8a6f14ea29e453b8a830cc235dc91c8a68914b20f43a6896f1149430e77997c4a15f21041934db9947628e46528c6110d236e44414ef98bce12545234b3f8b2e3be4777931d059e1fe401f92d3167d0c9e45992871dfe1fe4193506d859e41b26afc1e1062a20dc6af92b2a0ef1064395506d86864efa832c3b3106a48d443d506386fe417e007802ea06f28ecbc3501d8eca21425fec8b50786358c5fe4e658aa239949b45001a73a3fd60ee916e9fcb1d844264fdf9fea212a500c7b310091eee87c975d25ee1eec393966314023c4cadb4fcb98f638ea7dcc2771e213e5e24385c0869f1bcc1a74f67a56620027b1d02103de33c42b284b29eb31be48f44f4ba4961ada775c33926f93b8612683829d930cdc6874e7f8e4e1ca424b81df0c9200ba730c0e501d2181c00f4e5da6fa39369698fa29c930bb48048acd158642fcb304bb5916e4f245da4e3f916e21043fe8e24976b22dc7129463176938f69ba92b69c5b2b4436e8b329c0322cc3fd92b71c0138ae45988a1284645c495a4e25913a52bc44d4bb78de62eda700d7230e5137c62b991610e5936f624b91c6971750c45c54d9b8c92305a402c6f9100933966728de89af30b1c464818b26fa111496994f69ab300b4014865a8e3f1c7c5ed4cd1a90a5cf4149918b19a134a6243936b0b8134561c793b699bf11ac9da4cad8ec22a8a288d4850c7e144263acc750e4d27568dc831506360c7c03189d5109d328e1789862994321148bf44fd8bce54642e08a47003658d401784bb09f93276c3b95da98eb1bd4c374c378cce587a2aec4b30aba158c30f4c1f8dc6306616d8936980b2364479892b11aa11349064bf1824604940624bdbafa217025e8c00d0e02038254ac7a72635182e140919c8b9f182c2e74a5794ae2202533d7bb0fc60f8471246058c0a3fda507c7b30de61ca4507872694af361456545918b22124c2824a35a53600f48b044ef89de039a507c9e70926122407045cf9c0a11ac35a85cf20d1280ea0f8e3e94031bcc87c87bb2cc61c9c8b08493091200f494d80e086430724190839f1a664e1463b8a510f5a0b6416b896919be4682187cf5925650576187815c93ff0e1c0ae44fd8a9213f2405d27d0006275a357c0890b9515e608480dc818705d419680c28aeb444403e8ebd06950ba60c1914c81c31e5c3cd85750a51036e461859701c2036c016854f2e01036e07080db0c0a230c50099350b2e0184049924128e64a0406e8833106a38b432d8029030e5c0436c82e90f66283ca7a889310150ba60149701093e4704174800d1fbe00f47d2957525bd0ba632f80c70d5e00e47c394f505d21f542bc4863805a1544b8040e1a7ca230c2cb860510c6280428280e10db215dc32f80db326a024c9209473250203747eb932f106a4d4406386af001a00e40b2815f213e53d43ea880b0af227fc3db91d48af33cac6bc8c1e81b7280430288c310c6165c2bc85c101b614122bcc8c3250220cc82290731402181443185970126121c24885791c9a0384319916f0db2280c507c03d00721aba501d4f5112614a4c86880b102209cc3cd4579a35e00f42bc94f49403230c3028c3317a23d8a4ffc5971186356496f882893bb231c6564931807a00e43538930934b398483448a5907a3b245c588a4933317fca83496f8aee3b224a8c8370dfa1becb1a869e92970ceca7849459dc249aa48fc6fb0dfa58d248ec5ef107e4fec2ef869131fd22be60c851290bf06ac41c48058fd61e5a3e8c07f2bb51f263b08a2d1bf10ae619082b907c21f7c73f47a1a19623ec90991648ddf372c6cd45cb88e6078c8c085c1062e123c9594473863211cc18e44e58cc219ac83644e18a26187a239c8371332) (ReplayFast.packedGroup 6 0x3fc404886b070e0dfc8c78ac3073e2a940459292901300d45668361159620fc181883b15b220d45258c61131a04ec4be46cf906a20cc3cd879d1f063f6445c949e8c0b00d406d852f00f620ec56c883f028620f441a883327e22b0c36780bb0c0a22447c1879a8d9f244ca1f8345059e1fc42ff8fb08c0b20ec56c8835106602ec9c6889106763f8418a87d50cd10d8606d8acf0a5e01ec41d8ad9006a2b34432883f159242c441983610c0a1f546f48a5f14ba28246529711158a17fc367879b290a21ac126837b15822314482921b067602ea367c52f01b601ec3028791107e2b2456787d5216200d4566883b15b237a452f8a092e222b142ff8a5d194a219441a862d10d60e1c1c18ac106f6441490d833b154918161b080db0a5e01ec41d8ad9006a20fc0a1883d106a20cc3cb87950a3e149c302802f202209d413b824d15821b3c18d80bb12260c32367cac115b258d4be88aa50176441448989871ad5181631f852e86c3036c29797d300f5089e29780db00f620cc113863f3161089e29780db00f61fbc2a990b1159e1b7441d8ad9006a2b3441f8143159220cc5658303044e3f843ca81190f3e219c9ee8a4b18c22634677900d0c420d84028814920ad089e01a8acd159620fc181852f01b601ec3f78553159e20ec56c8143159220d441985070a46146430f90b71322263c3d58a5d14aa33bc43583d92f9a0e1c560871d2472418a06dc83f006a050c297883b15b22b24858883310122b1406d8ad30f66089cba587ef15960c0c3ca934f0a0e4de44eb422781b62b4c3d982090a5e20245628035159a20fc56490b110762b6441986cf044e18fc30246cf9596278c9a787d5188d089e29780db15a6082424787b31a3220ec01a883510661444a4280bb13ce45d414096011581036e01a8acd107e2b242978809158a42c441d8ad910661b943eb95cd12f2297c3b189d9151249f42888aca806b14bc01a9169006a14bca59807a806b230c297883f107a20cc01a8cfd0b2e036c113807b103e1fbc50b40358d9e2a94461852f107e2b24858883b15b220cc56284ad103a1c9c3948e7f08d6125c24789e715121d8c01a8ad30fae39045038a0d220a26ac560908510661c9c24b848f006a1ca4461916f107620f441a828104f63b041be83ed244d00d641f883d106600d4070481d958a230c297883300f6192440e916d06e200ba40ed0b1159e1d6c297883f159212b441d8ad90faa33cc5058a6114ad1dbe38e916e8d9f14bc2fd86491066181403d8f83159e230cc9a8a6b0d6220ec56c883f159242c441e876f1fee0cfc56182270c8a20745448ac5005e299c25683710faa527c679813d141a282c9bd46059a0632da297c83f10762b6441e80dd263e2b145648acb0cea2b1c06390b10c0a2a942978acf0dba34bc3678acd282e4734442900d0e6a26048e88e53125d1b3e56380dd1596230c2cb80db14d6305403784a3244648943cf822681b71b3ccb480da8a5f20fc41e80dd158e031c419933d107e2b2441d8ad9159619d4858883325463d1c3ea8ad304121ecc23587951c0a141c2974605a63e2b1441f883b15b220f406e8ac9159619d456388351066181456193f11582269456791d91e5a3f0c06d8a6b159a421c71449a5a1621b743028ac3107e20ec56c883d01ba4c7c5628ac71596031c564873514ba505c5f58acd067e036a39acd2f0cea4a8c4428f47201a432c46d89b90e6a34b483489a513ae251623a8d8c8e6b1b7433a8735095e5f6c28990b70c3e1eb44c78a5524bd181698f8ac5107e20ec56c883d01ba2b245658675158e031c858840532d2181419d8a6b159a34bc5e98acf0dba505c5f58945110a40344f7809902e21adc4c0910d14a2420a5e9c8c5067620ec56c883510664764afd933d184200bc4428bd30262360a98fc83f159220ec56c883d01ba2b2c33a8ac7018e42c42568e132db24c7c4d289d713b211dc652899114be188408e867510d6219c7a39432a63f12b46964a579592295c6f48633159900d63198034a5ef0eb48d252c993fa4462961cfef1ca94ae65be8d1491fb23f41c2815f259d13d63f684f4a463318491852878df61bf4a0f526b8bea4b0a7e0d2b31f8149560bf80a301d1438e45a8923250d3e460d6986f0dea079a657c8b500b60ce41d682e119320fc46578f9102fe044c0048fc1b0de0c5a657c3ad195d38f64de8f4a9acf403478e90e2889318042244c75801a5152224d2c92ad10efe9a683bf08920ce4202926b2ad2359c5658e3d1476290451c8a43199e282c63089f31f822b3402d8ad9194a31b456380af15ae219c43590e10f3e0c5c03185b50b7259a4235853d24aa4ba463a525584de135c5678fef1eb22b44bdd933b24ae49526b3c4492ad22b1c2ce8449067202bc71e8a3b18da000c2da8ad700c6359a71ed34d013e38f2935d34d07862b5c04f838710d629446678e3d9096378c3b08acf24d62b421dfc8c908924ae456b8e3d15b20ce40c580af2f4a197c1df8ac70b2e4bdc2238441059a0f64a1c88851596000c52e52f7870e4b4c4bb87d526890efeab483bf22dd38f619c88b7031638f4bd24449a69a3e5c563809f26a24acc22482e115820b4c26b92f726ae2b34425931f147628e4521859d2cd2329463089f3159617d479a910f00b6197c8418ad8a6af4bdc9a68f97158e)) (q (ReplayFast.packedGroup 6 0x3f0e24a8bdb19f92f463278f130c7a092c5e84c798652072463c917c9f63164c2824f7d840a61943f887969ebf0f7c9854087810e04d47cc4a5980320cf48918a589e5f245c47f4429898210a20adc15302b603b2796c3a126c23e7a792c7f31b0e53d2766cf25230d0ba6ac2858f0b2a0ba401f412b85c20c5c18a938d200633b41e9812b0012044cc374e7f873e19ac9b890149ca700d41a48fd09c87279c9fa4e2f8dea1bdc681800f25a60dfa6dac39f1b1b05d47234d8385be2e2c92647518ea22f026b5c2e12401317601e80390d4d0f2e09c83cb062d06060c0940f01cd03163788c5d018922be8cf849710010cb66738ea7189e1fd46da40c58f8a22fc82586472149030e0ba832d018653b40624345868a53c21b9c44d0a6a22bc1b94d678aee51726b1c16527ed34a624a85010a0a15ac997944699d333a467b4ce1b1ee2cd246ec8ad180223742b694f49923478c35547cf8ca21f3a645cef90f9f1f3c8ce4c479ece20042438750982b1a84a164bd3807a1fe4b0c4415805a10525b9c6f31d990db6171836c96d70cf4a8e4b47850e3c4a530d40f2bb503ee01e8839272e03ea52bc34b193d285eb0a983a925f00d4353803f2bd24162436c6fb10d911ce044833d03c211ca489d701238e390c2cc40e3892e038a2fdc0350bf630ca448c6f30f2922265358ac51586420454448598052053c13d8c168f1b022c611463381161064c72802e8907078488b443bb03a2afa0b1c1631b3d0e365a68e2914f50dce29a8482844f1bd437b986e81c71f1c39740d383a63b22064c38d30f10296a4e884a811b00e408680e30f1a00341b9808d05c24fac0b294850c6218f41da8467200620e413a803523660c7c069408d8c7a0dcc3c6800d01c6043401c843b011a197c0b293eb106e0294bcc8a5c814b016c56c803515a65a0c440888903fe322a046c039021a0dcc21d87a300b62b6401a808d0c66038c3c6800d007618c47f4863f1da2119c0648ad71fde241452580a50c06064c0b383d91a7232fc3ea8d98814b24145258c610286016c56c80352d0602946c740c995b202a430180c92222089c56b47a3aa923fa4a62443b80b60dcc046863301c61e34006810d0072232c21d9549290a3fa43d18835108a088c42c83831efa09cc410485986e610ec071808d00b618cc08680392a923fa43d1884504465214465827d050a20823d1cc9101462b54bcd98b686e71e341b985270dfe5214126960f050a478a21dc05b0c66038c0468ad5170604f421d92c32abd10ee56b8fef15aa2e0c629843b157e564c583443b970622045698aa5109e28ec65288f0875720d441b84bd0e9902363c6800d01c618cc086803900b60fbc931891327d620dc41a83ab290a18c47f4863d0c760ebc2839703046a09e41398f570f4605a40bf8155011a178c21d843f118a216440e822b30ca1d343ea97b11076224221dc169063e10ec42c85ff238d216642c890514a2295466789f3109e2d4c41d86b690b32dc4aaf8ce116a91e8e1f7926301c604341d5863b2e06521413989130c7a00ec3188ed1075e1e340068167229a10f418f80c9011a2164069cad721d22412064c0d3019217021d5c05b0d361e34006891302b2197c1f7810d00724fac41a82d3106e498c071863300760d5431e94850c7e18ec31483af2e0609e4139914d087a0c7c1d5892f272e0d147558d290b32208c3ea8ad7120a29445258ccf18c2213cb7e43ab8b76216423483ab10da13c4111882287570c7c202861506864f6c4278a3b194a259c4828b6d157a30bc5af98c12c421e8c1d5492f82b210f402d81630cbe285c462831f0ea61d3c25e845d0faa17049b5834327b6213cc3c8a3b1d3a27ec4974a17863e00ec02d8223118a208c2cc8d291f662b5c7f78ad513575274748491387de043431d9485049a5c0a482cfef10cd088607480e704420d323c6c913021a5214126805b17820a4c1f78ced25a61e3441987970faa18f41c383d91c5e2b5a3c6c10d120a18f43198bc1290a0a4c1f7805b1356232c489824d19da09f4969863110721e3441049ab821a18f4a42805b17820a4c1f78913049a33b41c3863307b22b641ff8ad710d6292c63089a582862212482cbc1120924be5b78b61157e2a8cbd18b7492272f0401d8f2f120b0594b9e489196e62dac89b94871101038e08688912df6123c37a80e291735bc47188e3891230594a4288b911220434a4281612ba2123c3d98bc122ea576a45cc165290a16fc448c03b320e433c37a8f2e907f507caed483d8f521e9c477483b96a62ce4aaa866100b62d1a40ed00915a92026c3b85dc8d9f076c8c846059ac6344a297c8ab07e24192272c24b005d0f464f88d66873b0e74c1943619ebe2c921abd2e31d95089e7f788671592292c630964b2d05036e57d84e515ed00d690c883f159242c441d8ad9106614bc01a8acd0286036c567807b0dba089c1b08acb0606181428391610c3e27944c8898f13b224e452e8a5524fa33bc6f4886b158a0d5c3ea85ff15821c7452383d08c0b00d45668361159620fc18182272162036c56786dd0a5e01ec41d8ad902862b24419860515821b3c1268253007e04f44048fe1005e1f542988de912ee297c52e8939194a264443386210f5a014408f95029013089c29780db00f6181456086cf04a600fc12a824d106a) (ReplayFast.packedGroup 6 0x84c0fe806924e617dc76342139c063b8a0fecac903fa034456841fd959a07f4057806900b62b2c405981300d107f65528a6b01a2050c034805b15961674566803500de46d44e489cd185634ac4c68a5115a2187c3108d330a0e03c456188b103fa25949028ac10abe0fc46c087d518ba4b3c09e8ac91a5a12c48468a89095e40941098acf0eba4d72109c0352de2016c565859d1a5a59bc2518a0f27d638e4244875083fb01a402d8acb14d646d44e68a511a660d1456140d180d2016c56585790182229406080d10af615e42d7806900b62b2c2ce873511a6434c7c7831f158258c410981fd11ba29ec53486df208523769028aa48e6b1cd42bc80690b5e5fba068c07d0de215ec39a80690b5e00d446e88b11d2a4e6c3f980d091bb15ec2bc80690696434a2bdc57900d2016c565857b068a01f4452cac3154a25ac535457b9aee01a445285790b5e016c565859d0af5233e26584c92b22624239ac6a300d115e603488ad1682436c0348ec7205a17dc1a388dc861b1bcc3d98e98825716745288a4b14aa27344c689f30b6a188471490b5008a01ca08fc66518c22634442900d273e18840a4898082132aac0378a7080d316bc0348acb2a8e2b0406e8ad9006a042405d8c43061a5a64b4b8f210286294452593692ac225a44b98197183a2a92034c06914c627cc52f89cd14ba16740958acd0b662b6465288670cca16744c8861f0a6e21ac1378621023e1e7c382846b11de28fc3978727124a405c0d686f5127201041ae80f92666000a034cacd15b219942ce812b0af201a42d9846b04125a0a034cacd00d204ac2bc8ad90cca16742d780350de222043ea906b0e9e128c4b781a70e6a1e7c3bdce7b20991cd656c8665201a2204442859d10ce42dc9b18a51149615844c6862102921cd45ca475b808a047407c47358faa1cc456c86650b3a16bc01a8ac515922ef42d993ef008211b4084877b11a24664552457995b219942ce89c9139a263452881af90ce21ac1378621023e187c29b8885110240340a48561176504ae0348acd15b215e4565859d0cca04ac5628acf15a21cd436e914f0eb627244e68f1d1d661eac3d68c61131a2ec4442900d0c4205245ca412b8af22b2c0958069035e29444e68735958a2f7456741af918a00d443389050f3e3fdc3f590e5103e26dca0881ff035e1e622bcc5af2a8e2b040958579202104ae0348ac5159e2b3456c8069119e2b2c39a8a5513e6292c4b98a51139a16bcaa38f2b158204ac23d90e12f1647fc2d985b9105e1684561838f13a1233e0958ad90b3a19945678ac517ba272463689cd131a27bc52886210d6e219c435813f04de4034960412b94ba329439a812b15951cd62d7886b01ba551c0849696825716bc56c8a5d194a24143b8886b10ce09bc4c88a5f139a1674332861f0c4214dc08f92a917ba2bcc1cf93f115562b0408485af15b2297465286650c3221ac1c38a6313e6297c4e68bdd15e62c4c1cf8e29282e2aac5388b0b2ac204aa35cca5d194a21ac52f835506ba5ffc48795d68be7316435c412b868204aa034c0690b5e037443286528b9f01bc00144c18d6e05d4001433f994a02fa191cc61131a25f2063c39f158501a603494c7067e01a41918acd15b216bc01a810932d202ec5609547018e13040cd857b920a3a8452844c18946130425e857b0f3e3fbc94190e50fd607fc37c81af0a8915ee9b18b2e867f01a41918ad90b5e00d43788c010212531c0a190111582551c063933d11021f54068c74d0e9e13b484e406986462b642d7803500d21bc408480d102862b24186859b22ce551c99e89d7159622047a788ce81a31bc401a8c9b098644cc6b98753101a4852034c3230b5e01a4068857a80d3135c0a1873115b216bc01a810915922b3c186859b2a8e2b2c4a288cf0946066c7f78905216e2a949118a5100d2466c81c43238b9e0cfc5668ad90b5e0c8caa38acb0cca1cd417682cf118a65a49b387d51102297c4e691148b9f1cd401a95a921010cfe39a85f3287e558484043238e6a0cfc5668ad90b5e2b048828a5d0b9e31ac3328acb01ba0c8c37c857a98d717cc56c943f1fa9173e56687351cb229444e685af220a27bc4eb82ed028659a4c6d85cf15911cd62d7873501ba04245524735806a310c5528acd15b22b2c01a833f0b5e042463585f315862b442ce8acf1592505c39a433f959a2b642d780352b52310c8409085210e2b2c3328a6b154a05d419f91a31c8d421e06e807d1549421601a8c431585420617697b69abf357c63784931841283e02d8a0e91a700d445288d2826304c40c94ba9942624dc3bf878105b6143c2858237175141964619280928b275c4ec8c6d14be38144a285b4a0c702441bf505988fa381282bca5d1322297c4e685b5023a18827a2d0cb201a2e5266dc5e91801316666d8f44980300d462c48d380b61be43fe874f0e9a130425e8545054f0a9c46948dd81261fccbe28c5d11b91a8e45687f31d2a415c60089230d4617449225057915a32aa80ac05b07ee094c95387990a8619627b2c03907f24faa22fc6f508be1c9a171c2e3267d01de7b280350de201da808c0bb1fef00d46214bab80d22eaa497c035113e226c1fc87f9125d3fa616790c30e99043e1fa810e93832c3c4e08b4e9fb33a9c42284c30d3647ca6a8c64f1e2618f45e294a11aa1)))) (q (q (q (ReplayFast.packedGroup 6 0xc1654d8f471539080e0b98e46833b34cc525898d110a0f8c806839f1e8a23fc49390070c421d6c0ce41fd8dde07f42e0419d97920b6407c419595b206541768069006a2b1c10182a10cbe050c2ec8c6708ba153424d819d198d0a860ca821384262b0a101c1951586080c0a182139a6629544f996ee840721940ca8ad915860e7c1768d7b04262b6443280351af6222c5e0820307b255d41ff82a1290a551432f8d370f3e3fbc156c1df222d0a8601f86ab0bba516c8c585c1209e416a109c88b178200d4950912d0406647caba83ff007e527c1628253042600d4a4192d3045a208c27984f72c8a1702109d60120b63244b4485dc84071bbc2e08cd103fb153432c812f17c106be5038a5d0e91068e01a8bbe833b123c729801d15b200d46bd8cf7178238c428894852316334439182cb0f460ab411641958bf605ba0c6d0cb22f223ea0b7c069158d037655c806f14fd035e33a86dd185634ac4c685a52f765f949a0861f095e262a053c1a3032901d637e86fb30de1a7a034c0750b5e01a40498ad9006a0c1406e8acb0b3a029c6198c450bde035c99e8a770faa4604b41867531ee2d0a06bc07500d2230c053803510ba16bc0fe9307188a30cc69e8dff060a024c41b86f30dea035c0b7818d033a06bc9e895da835f0f4c0078d03068a317cae1419d807e10049d992df001e340c7d1418d8072088ca7a85952a9e4bac7658091245a09d4abf416f80d2024c03a8305006a30cc2f78c450b5e037456583db15b1035e05386f3106e01a40498075060a00d461985ef118616bc0fe9307188a03745658d3d15b20254aa080ab007205849f58ac11e562b0c8388ce12d35029e01a806900ea230c69e830503fa035c0ce85ef031a05bc053803b0d224cc49fd418d8bbe1774346933082df01d403483050126230c0ce85ef02de035c41b85af006a34f40fe886515b2462c101818d007a00e4998945b31fe176418d87030cbe0e1c4358a4b18c248c444282532ea506362f788c3031a163c0d74203918600d41828dff01ba35640f341afa66200fc48e941e833b00d403488c310b601a40fe8075060a230c01a8dff1a7a16bc06e8acb04061e7c06b859d02de067437f82a1007a1fc41a288210a525f2a0b7c0d70b5e01d4034830501ba2b2c01a88c31a7a37fc0fe816f0e023fbc101416f81ae1b6c03a80351d7616bc034830501ba2b2c19d80930b3a2fac52e88c3106e37fc56c8a2f00c6488c3cf821302de29440f38dd281af16bc03a8069060a0374565859d006a230c69e8dff03fa024c56c80d706763aec49d82030f3e084c4f28a5114be21ac1c3816f18d2018c0d791fd03ce272418a8fbd05a62b0449b835b0cea38b20b7c02d059a47240b783d91d1a56120d7c1393069035e06b81af054301a40498075060a17bc2d780dd1596167401a88c31a7a37fc0fe8ad9033a080c3cf834505420f6e5608ac31b0a4fc21a2c02d1d710a8617080351bfe16bc56c92eb1d964e3412695c305a2018c41091fd0faa27246308a76835f06bc034418d831a1a4436c81551f25063601f868d0319035e03a8069006a0c142d780dd1596024c56c803901ae1f54a4f8905149631849518c851591035e2d7807500d20c1406e8acb006a230c69e8dff03fa035c19d8ebb058e05bc412879f040505be36b85952715035e01c803d00ea01a41828035118634f40fe80d70bde0a8432f93fb02de1772150c069012601d456c803505425bcc7ea42a18b5e0374565859d00ea00d452e89910c425bcc35c8ac084272b2c2ce81fd146d035e2d7807500d20c1406e8acb0b3a00d44618d3d1bfe07f40ce82030f3e035c41042038b3a16bc433922314a227f44e685b3159e3eb423a847d08f6019c0368a8f25122c4a0ced4091fde2b145678c83033a2d8a100c03f0b1e1a34ba7400b801661da03ac069006a0804463821300ea08040fe80691aae080c565859d0541080e0fe80750b5e01a41008d57118e00d406e9547248240b456085ef063e080c1a28fef09f10d165288969149d080e37c87eb21ca066c1b890f727da302a100c069006a230c101885b0bde0802101c06911862a9403a81fd0b5e182489a98a301ba50245688acf15961b742ce80c710d62b14528847b249106be01a8c3280eb01a401a8c8504062b2c2ce81fd0b5e01a40498ad9068a01d456486752cde275c4ec8ca51322297c0d7434580d200d44ee93e90401084e3049048840701a40fe85af01ba080c01a8c8500eb1bc401a8074840701a401a89dd0b5e551c56080dd03fa024c56c88c3205a084c3ea82031e45084e37880352a2a41ac10d896e840729748828aa484032a945358ac31a6629443598ac883fb01a401a906481a308041018a29055e3fe2034c1fd01a201a401a88ad1dda084cca08c9b0036252c1ed82e1125e3bfc1a28f8702ca4bac1da889d11fa164cb8087ed04b2153c0068fd709fd0f6e0fe8069115a084c64d814312960bb40688acd1582127469a87ed115a00d47e783db189112765698ad1159212745614345806a22b477f892f18924b3c2c694f4842701a445681fd0b5e00d410993a71d8d084e03481fd1dda22b46c58035188a296c7018ac100b62b2c566884910ca2b0c535837b02ea53ac43c8e4683fb2a940348213068a07f48c6896500b62b2c7018ac1240a29aa109c1fd00d2) (ReplayFast.packedGroup 6 0x144c0289030809f00d47638ad8806b48640b7808d015a01f4568807b159e0274544875d00ee29ac01a8acd009e2b142ff8e7310c22b0c52d834b2fb2299c0ba910b1582057456481430dba1adc72389f113de27b41d18a09194a3184bf2920f1e362eca027cacd011a02b403e8ad100f62b3c04e8a8900ee29ac01a84d7009e2b242f48cdb1586296c8858ac10182197c7dd8cc6818301dc5358ac302ea027404682a11c8e27fc552404f80261d7436e84ad15c625e42d28eb30fc627e44f689a3224e377c02790b31dee23ea046c0ad00fa2b4404e8a8900ee29ac0468ad901822b143b180fb159212b40b78acd028616944d190ef08d60824b698ad282df17ec05640fb815a01dc04e85e9006a216c64f80fb118a0d2a07dc0ad00fa01dc04e808d018203ec6748cf71b3e02549798497006a327c18f8ad915a229ac19d8ac302de078ca3f831b2b860d3c1c38f2b15a637b40ba8c85159905be5618077013a01f4056808d01822b64535916f290a2b3466381751112402c35b40fb806a327c2f48c670b820c4483b40c1803600d44fb85ff092a30046948501069612ec8d79526811b02b404694bb158902360308ad701262b3402d8acb0e0a02b42d7807d15a20274544807714d6004c3b188ad208a2b241818143095a49f44eb89db1322352c30f912921de0dcc3b184ad24fa275c65286e51d3e1dd4433407d811a01f404e8077006a018456b80690182295c563408d918a01f40308ad7208a05ba03ec19d00ee050c03e809d006a018456b80c100d22b1c0ca80bb15820234565830301f615d43788999252e16ec84e40fb80c22b5c04e80c1032a2b640348ac700fa04f4398807b0ee203ec9f78a4b017d065603e809d00ee00d445690d30fe6532c1a5407d813a01dc01a8061181a2b5c0348ac720e601f403d80c101f60d2c64f8143032903ee01a90e5054e066c37c8ebd1ce617a40538c0a80fb018456b8069158e027403b803500fa15d4378899920d654542f4909d01f6569a0cac06100ee2a9456b8069158e41cc109409d80ee29ac01a819503462b3404e814300c235dc6218ad7154a36d4561409d832a02743518ad8813b21f40d18acd032a01dc535803500c235dc6218ad7154a2b0c034839f02ea2b1c2f48d7b013a1bc46148cc71c8d02760308ad700d22b1c0d18195013a3d6403d41a3832a067690c806920e62b1a0cac0ad032a17ec5664195815a01dc0308ad71fee06742f481a3154a3b1c0ca41a3833a2054056419d80ee29ac7fb8ac302ea06740308ad70d6202b401a814315921adc4f889ef13b23294b3796e3017d067601a8c4300c22b5c35880ad00ee00d40ce81430bd2068c0ca8e9b10c1068e05686b1033a050c2f48ec6833b067456480ad00ee29ac561817500c22b5c723839f102a2a920cec07714d62b0c0ba806115ae02b42e183031c8e0dec1cf8aa524a2521203bc0ad0c0600d403b8860815b2b1c034921880ef00d4301885b00c22b5c0ce88c300ee2b3c05681cc80ef0d1c5618341154a0e7c4358a4b18c2329402d8ad90c7e0d245448d030e6a2b1405d8ac1034601dc5698ad12d061d8c0d78142833b018456b8069158e394c5448603159600d49c88fd110b63b1c561831f0682230c56c8aa5198e02fc5288a4b12d231844c68301033a0724567419d837a06ec0308ad71586346456996830de240d460b879f02320e7c9f989770fba0672180c39f18ee4494180882f05ae188430f8977023a15840ce41cd958a018456b8069158e180c9c88ac3006a3f441a08aa5073e216c4618ec715b20c7c7298a8903921da444387ad0f5607345658cc7017e31dc5288a4b105e0b5c16c89692342263466a8300839b018456b8069158e180c7638ad9006a3f4418f939115860d04552839f10b62b147298a890ed2072444387ab0f5a1e7c382807b11862b340e68ad11cfe02ec5648ac1182644b4a4f98c5175a1c7a0e6d0e5054e2012056c069158e206456180350bfe07345448acf10c20c7c1a08aa5017e0e7c0e48a5118ee27f44b482d3015a0c04031884918122b42424c1c91c6a446240cc0351ce5202e56880d509a51fc64f88a5114be3c7435a886710d6420c29d94988f47333c42798b710023fc23a8c6f92de51d2641586db194a264472288668e6b18047e143f7adaa60e21b7c3f907ee00fc3fc87b50e6a2fcc2b9836f0f311cd63da88330f2e0dbe1b7887a8e57249c3ad47039086248c78046ef80b61ed43f6860f249600fc37f8d972b7d1b5e26196768d73167451646b3a06a1fcc420915686ef5e441bb469f90ce21ac9a3826f25550c4e2c7859511925d0c6108d1302ae062467183128d1b0784a3c872b2566122400e8cd88c9b089ca92441d87e60fd401f841d25a648ba325c8351c4918261f891870ff200fc0c185f7a2de19142f7c2cd2299177e2cb85f92c3a4adc8b786d9059a060c96c457b892a17e42cb916f0a0a077c00d45799b8a0cac51d8a431f3e3e54652932313e60e943ef87dd1ed637ea2afc085044e305a288c50b0c3d13de1a18fa6893b290c4f98a3918c23c321adc49d06b6484224ec35b0faa21f41e18c7b076650ac2a4864b2f1e567c4b682cf000d0ffe167980287b710f440c844086b721f4669864d12da190c03089471b461f14c7896df16c62c9c9668b44868b1d64996923d0d59)) (q (ReplayFast.packedGroup 6 0x3ee01a96f880f701f4323803515aa013c5698ac500fa17945648c2b01862b443f98841116617f45358e25297a01ea061c75f1c8101ee56b88b3006a2b5442087f3195642bc03d889b02ca0fec7cf86c32de902fe4e282dd1751025ea5692b680fb00d403e8615108629ac5668ac5009e2b5404b8ad7017e22d40618ad10fe6233ca918acf20f62412061c04f159a29ac04b8ad7017e22d401a8ad510862b4c3af884b14763294433886b0f3e030c97a87fb2141030e01a8ad50ebe212c52189f3124229045058d4b14d62a247f880132a6e51645f880c1aa724eaa05fc05b159600d456a884314d62b4c56194bd316e05d47088dc3147629045218a450cbe198c3338aa5194a282c49089f311ca2524433886b120a3aa47968ac10f4e0e8c97c89eb2de62ec412786db172a2b443af829a812f210c01a8ad5114e52e46d38703154a2b0c5608dc5148a239489783d9113e2f8c779407d809e2b4c2f5814300b60c0c5648acd158a2b2c01a8ad500a228ec51c8ca51a5649ecb5884a310821fcca91874d159e1b6c3b28ec524062b5c03bd4b9114e529cb1840619476264465288670ef20502028cac5006a2b540288a890ed6212a028c03515aa2b1481e8acf08e62a946ae884b15861d7c45a8ad110821fcc3788fe8809f00d456a804f151201442fe86010bd62b34562814300c22b5c3418ac300ee258c521903d1aba2b3c2398aa480ef016c565830300ee2b22030c05b06062b245628771159600d456a806113e2276403bd27b2d62128c0994061a1561ad42c0806114a22764667927b09b6212a030c86710d609bc75b92a9004e40f44dc8a3b0282264437084e080a300d456a8a6b00a22b3403e8ad100c22b1430a80970de62b3c81e8a3b148629146678ca513e6239403b8ad710ce1e7c3d680bf0cbe3bcc35b86b521660a240b5858111f502fe3f68843006a2b5473b88a3116a0f6456194bd02ea3aa49368416812f025c567884300b61fb410487b32496123c4f188b51c621a846d44097806a2b543af8acd207a28ec65280970cbe210c01a8ad50fda01dc73b8ad7116a57c405f96f306f5025e01a8ad5207a28ec65288430fda01dc56b88671c221e7c56188b524950186028807d15a229ac0278a8900b6135c2f38ac90606050c04b8acd00b62b2c01a8ad50de61c0437f8acf0082379c51c8d2b24f601843418e111585025e02d830315922b345358acb018228e45218d2b13e6496c04b80c30d062b0c0ba8d4481872b345648a391a5649ec51d8ca50286135c56b806110ce2b3c3cf8cfc818300d456a8dc51bce2a945c38ace80fb01445668a6b009e2a2402d8acb006a2b5442087fd0df201f488d8ac90e9a1d3c25184bd03f249ec4b18a431b8a2a9404cd2b303a901f637c805114d6013c54480350c2a6324420803515aa22d44538d49277a2b0ca5e8ad7007e213c93c883080a300d456a85f9158a01443af807c80a3014403ecad1116601f2028d1590bca2b242fc8ac5095a1cc4535803515aa013c02894bd1586016c1818acb2b163c1c51d8a41147202646528a0b1a561ba4b378c3b0cbe02b456795dd009e2a243f688b31a4e226a028c01d158a29ac544803515aa38fc5688bb50ebe20d402889631486335c4288aa5063e3fcc3f682cf06264c12028cbb5106a00d456a8ac51c7e2b443af805b06062b245358acb2cde4e8c61d865f00a2335c4288aa5063e3fcc3f68f831c55014645b90190d062b5c5da88351c7e2b44256803515aa1d7c5448a3b1482282c3748051115e2b3c056c6dd19e20a6c97d4051947622dc55291050c122b02027c03515aa081c0278acf0de61fb43d9879719fa0a9c562876b011a2b440568843159212b40288a6b0c2a004c4598e0d1482352ca0c84e680a302b44218ac9009e2b3c3f682070de61ecc3cb82a7011a2b4401a8ad519fa2b143b5805b159617f4566805124f902b60278acf0fda081c37987b30f2e0a9c0468ad1006a2b5467e8ac50ed6016c0568ac9060603040a18db700a3258c5218050818322cc44d86c3103d02b601a8ad5009e2b3c37987b319fa2b143b587ed00ee490c9258ad7116a2b0caf892f9013b370c552408d9082545203ec6f91082360a03dce25250a0dea027c03515aa081c3f6804f0b86210c2f585e70bca29ac7f88ac5159a004c7068a3b1486329449089f300ee2b5c433886b2a721eb43d58bf1176224540618ac3116a3b7203bc8430fda229c65993cb0dde2272027c20700b62b2c01a8ad515920c0c02784d70c0217e45358ff1159a050c8be8a3b1472259c695925b208e025c0308da72972229c6598ac3154a28ac5604061947626446528acd15ae219c30f87ab08b20502027c05b06062b243f6803515aa1d9c1038acb009e29ac2fe8acd0286014451c8d2b24f65ac425186f9252a0a9c27a879d0f2e2b5c283879f216d014601a90ac809f2b14564803515aa1d9c02d8acb015e383430a8a4114721ac44598d4b141634ac9d1804f0cbe19cc16f8ad10dba12b414d8f48809f22cc02d830315925ac42e388411c7e493485782df094605947e78c10806b01dc535809d151201f456880ad011a2b3c36e875d006a2b6402d809315962b340308ad7009e17a42ff8ac902860c0c56284ad24fa17140098e1513ae276c0f7807b13f626446a587711bc2187c3108ddf2252) (ReplayFast.packedGroup 6 0x2ec4130903a8d1b106439196aa8d0720ac3868d428c3b473c742460ba1e63d2c00b840f042d182604495a28c0b1bf45f646038de221047528b8b07d117fe37a93428bf732cc43985e99a16093478943bd913a150c5e7436f8fda229c3da8bb906de22745e283bd1066169e2a18fe08b0321143a64579947628e46528c6111e222022bac2cf1f4914be45592bd10822e4228cc8bf07660fc42978bf5113a4b3c86488111eb9145614c89808a13439c35e43a98f2a0496a088822804709bc4bd89bb143a0ea40118125024614243d7450b875a0b8418d8317066e079a284c5b908f63d2a27ac7a71d2113c63d483971f3d13b642188b509da3bcc3fd92ba89db22d442192bf21c5139e45f83c30c0913861e18e3a890719446a84459b01e3c9a224c15f1ec90fa64538caa87a3165c4598f2486e7169c4e240e1af7203821b4c2cf19f10d2e2cb881e86931d84a9b86e521ba49bc9298f46868f094c126917f007e1464a1d905e868323242c78595007e3084b8f83f3058e58fa19dc2cf066e10fa135c26b2e750c063d58bb08593210445b90d128c63894403803e85430cdc6af4297831617f43228e4f18426024224801e84cf1b7486e8f26846f027c114c60114b10886167937c843707843268514842757ecb80420d8f8a2ee42a68bc483db0cf45194197824a481a022c38905aa26244c3896912ea0bec1b295b3052e052c022811d198504fe1c482d5064a297c52e8a6512d2333c4ba88e51b920bec42683652b66104c91f8411041a0484145813f12bd06562f2868f19264f0c7404177909e28e46608f5b176501a63f9806881cb130c2f1409396562ca46e18af480d32104378874d097a099c42095150de21d34c25950902c2055c1fa80fd00d2006442095a9097a07e437888392c6e0394110821b09da35fa034c84117163a941fa83f900b60f64034809315ae065cb4b8dc115a901a60cb8db102ee01a456b4177832e22ec56b809d15a903f60ca849518de1bc4a2386010bfe35fc0dd8cfd0f3e1f1468192d301fa20d40f6812f06fe2b5c56a97b102ed07b63788cfd0f8a03f44208d032a5a39f43cf83d90c7e401456b88671496068e630906081fb1bc467e81951a06511c2ff849518de1f140b586012a5a39f4bca8d7f0f3e4ef40f681a3097a13c45f480fd290a04d410987f30d4a2b540b397b1109e0f6416442138de2545410c882704260f645c5822923f22b5416497b1109d08a603d88ca8427059c03d86a483db065424a8d7f0de233f4a918f05101e3e720d1cc0d2a11065637894470c0217fca968e7d092a35fc67e879f09ae1f1468187b30346076c0d481a703564ddc0ca92d3235507366e5860b070506bea429004832b02ecad8967b0329068e3788cfd20961f14a2386010bfe1e7c24a909f061e2b543d18a512ee106766069514832b2bb45788aa715de2bac5708a6d0af22b920bbce5515764494576416f866e1a320b5c6f71df905763f5882282675f440c04127948627cc24e90e1130103ce1f489811306142449a81768187333c24e83d081731bc41728473297d02de16787eb0a7e20041d58f6681670b3c21f8d1325ea055c606407b806a2b54027807b0c0217e42f38a6b00ee292c51c8dc5154a02cc56b886721fe24143cf8483151102ce535803515aa3714a5c8aa480ef2b4c02d830301662b5c4538077126e1b6c36f9449159d02ce5668ac9006a2b5402d8acb1a5649ec251898d02860c0c5358e110c3e2b0c283850b116a018487f8dc515122a94167880b188e1fcc2a5407b80b62b2c0278ad310fa00d456a8ac500fa1ac42fe85e514d62b2418188b300f61f540598d2b274602e405b82890fb64adc7358ad0816f34ac87e8c2b006e289c3f4875f095a02dc39e40b99592016c18187d511661b6c3728ad110821d3425185c70cbe226a05bc937033e4bec7068c551e9102ce02d83031592007453586b1158a2b2c01a8ad513f228e44d1813315a21d7c25686e519ae1f6c3ec8aa531862b5c07d8e0d10a22a2418f80d5059e2b3c99381bb045207b42e291bd0cee02e4756407b80fa179456485fd158a013c569803515aa01ec4ed8d2b141604cc0618ad080f701f4459805b0bca0c0c56485fd14d62b140278ad3159600d456a93a302ba05ac03d80b3185625cc4c680c315a21fcc8578ac122b203cc1cc86250c42143c286865f11420f641b3836905ba0b6c11c8b96816722cc02d8303159229ac5628acb006a2b5451c813315a259bc3af8e7119ae030c32f8aa5141a630c56b80fb10a25c7c30480b701662b040798399024d05ae02d8303159229ac5628acb006a2b54285816b147204cc56886e519ae030c5528a073186285456b87a70efd05ae02d8acb0a1600d456a8c2b142626340618ad1215e2b043238ad70f4e187c31287830efe19cc07b823b04721bac5cb415d80b60c0c5648ac5159600d456a815d1856284c4b980c315a221043f990af1582456411b87a9072e1e043c1882d0dbe0dac567861d1d0e548a0aec8b300b60c0c5648a6b158a00d456a8a3902662b44b3786e519ae030c32f8aa5140e630c50a8ad701f61ea4b8f86090f0208dc560407b80b62b2c03e85fd14d600d456a85e515920c0c3588ac5004e270c03d8a39134604cc568875f095a39c461d858709ce02e44284133947222cc42087f31c4a))) (q (q (ReplayFast.packedGroup 6 0xd43cf827700f20f3456a43c194a2333c34e40518f3e01e43f6805b111601444218be707ee0f041b7c6f906dd0fde13b8ad680a3222c3cf827700f2014437c83cc80a3222c3cf827700f201441e6cad707832e4c34e43bd9bce2b42028c79f04ee1fb402d8acb10821d34251805117ee228c32f83bd1eda2b221ded77313ad01463f6805b108202b43a684a311161e7c13b830300f22b2c6b2805106eb2d5459d8b1924f6258c521903d16bd0146202886714a2276466798b702860144a3b436f8eea352401f4303806a09dc1818ad484ef1fb41b788a70f6a2ee413b83c506ea31ea13bc8a7077a1ed41b787ed00b604ec1e6827d04ee0fdca3286ff1b2e52221dec7b5114e0dbc3f68d2310f646e41bac3bd0a8651421aec76531310c0e56182df85be01e427681fd00b62b2c5688303159d0d1e89c86b486071b746f38a3b194a2b5c564886705d71eac0a042df815a2b32154c9910c4232943a4886b06ba27120fec4ed116a02b43f6884117aa43b4a6586a681c30a6c3f340ad81c22b0c4ca8ad7111601e445980ad19562b4456787591aa61fb405687e90e6502b605681fd215e2b420fec0ad0fda22cc07098cb15a2051602d86f905be059495b8ce305524a54ab984630a8902b601a8ad500f261040fe8bf715821fb403c88b301c20f640fe8bf705d602b44ef87310b2e2b5c561837b276e4ae407d80190c0e4bfa056c9df00b62b2c1ba8035015a02bc5678ad515860dec1818ac1158a2b2436e8ec310a2333425692a5148a0d1c7838f09028a0b744728673249e3b3a1bac03500b62b2c05680af17062b5c5678ad506061b747618b7f1096480c51d82d30006400456340ad815a03ee01a94bf15a902b601a837515922b3c56a8ac306f62b045358ac501f61b747618ccd095a290451c8347254a3c1c0a280b51e12352c5058c1f0ce60b740568ddf20490dd601a85a316722cec5708af71d8652fc68a434794722b146958db7159107f63f680e111661a4cc4f889b10661c7441a92cb0b1e00ec4ef807922de0d1c09c8135025e04ec36c914b06ea1e542be879f03fa35a425c964883fb00d409d81390c2607f4ad1987083fb00d40fe8ec30e622e0cc98885114763294bb38ad686eb163c34988b301c2627c96587ed113620cc38e916f068e04bc41a813b07061e2c40f43478fda016c2d3865a81c322cc1ba80e12966177a070c8b301c21fb4712889705922b44a1183752f4e0d1c2c783f100f244fc32589df00b621f448c888b293a3fc4428841d0782356420d43c1a3a60f047c1441ba93a3fc44288a3b13f631b456385b500c61074567841b18d206ec6e3956a883b28ecb18902f159d0dd601a834701c20b2456894230b1e1fb44598e2507e201e489f883313be502440f882706e21e7c7c18423324245bc40e81fd2c5a21420fec03516722c5c0fe8b28868f00d407094230b1e1fb44598e25112e277c59f82cf256a3e0c3dc81890db210748b783ff0c2507f69f38b5c81c322cc3f6918717b21b2c163844325a61afcb0e407980f222cc37987ed0f661e5402d881f0b1e458407095a1007e0fe4c5c40e180f21fb43d988870de61e5402d87e9115d01e6458888704a61fb43d986f30f2a01e41fc803f0a4615a440f888f2c0d01e610488b106ea07f41b788870fda1ecc35186f30f2a0d1c44586a100b62b2cb8491610a822f04070857329ce303c1bf8079070e576c5bc884f012a28ec51c8ca51a5621ac34fc80f16a90dd644387ed0f661a8c3798795068e016c1f888b525ea32645ec972b1be107f6458836f11161a8437987ed0f661e54283870500b62b2c43e877103fa2464c5b8a3b18da32944c8861f1692408c06d869f0b6507f601a8375106a221c3f687b311621a8c3798795068e0dbc350805b19fa1bbc30a888f0ec60dfc0fe854125d50dd63f688b1110e22ac45183751a3d22ae02d86f30fda1ecc3ca8573115522c637987ed0f661e5402d8887115f1ecc3798729146a0822456c0db30e6252481446a18fda1bcc42188870d42228c4568375248522b642187ed0d42228cad087b30de6221c94d87288d431ecc3f686f30f2a016c35088aba2c20822452c69f2a65227601a805b15962ce42d1883b0c3d222e01a8ad4911361dc2f148878f662eda43cced304b628ec50a8781153a2d6c6fa8ab890c3016c565884f147234ac8078af710bb370c557485b80b62b2c8ae8b2a909301bc91448319782418a40cc797068e1e5240ac0792bb5203e92d8b3a8fd322cc76683268f473844541478f8b6616d403691ce8eff0ed412290028ef320cc422877f0ef22bfa3c1c0350c1238da3bfc0351606210cac58a3918c22904505884515fe2c1c58095af2d0637ac1ec8f2b0cbe128cb028c0e8ef300d4581875f15e600d458187590ec22bf45c38a8c82c74acc79a84bb02c630e2185c30b1c4501d641b807488af06a422b47758df2094c94187892ae514d6226853519191da65e0878f2c0d1d8e52485510a861e522e9d2eb0ba51d3e7bf802e8e4745e47a2471f947231847958c9715b11c3619291ec850f0b2c143420d9cce08341c38f3c8b8f1ad42e3855712111bbe3d986f319fa1b0e3ca9411103d1a8e380938886e746ec16c837288971d6436e832529260d140e582d910fe4cac468844b19e5103e9af886684c30f7c958840f124e) (ReplayFast.packedGroup 6 0xd4465412b806a2dc2073c0350c29038601a8b3881bf00d430b40cf806a2ca2056c0351575021e01a8a8080f300d4423405b806a2d72028cf75201a23ea025c0350ee221f402d8acb0fda01e405682770606014406f836f0096246404380e716a62dc45ae8b65167220ec59480e11c26080c22d846b019e3812073c87d1232016c5658ad701ce2c948118b21163a0d841548b2281cf039c5a68b31169e1d646f386dd2be24d249018a3b148228e41c783a3074211d423e8991141634ac4778c4b124a26bc289804e81cf039c82886610cc60d7459a87591bce57c47428a3b14860e8c1d0847d000627cc89c8ea881cf370c708800313de28ec35b86b5109e10344358a51149604ac4e6898d120e54cc30f89af2a5e113480d40e1806a21f448c805b15962d4c5b88b5d16ca2ce441d8b2908b6080c7098b17019e54cc23a80e113e227bc4ec8ca5132230ec8e284d11139038601a86b51c5215fc54080030032275c84884fe819f272463689cd1a5627bc5288c3b0d6a471489c4087806a21f448c805b15961dc40678b5316e22d745b28b391076021c5948a9f08b61b741018e130eba0c84bec88ef11e6300c49289af12162b04351804101c227246368c2b1a5627bc625834681c300d4594883b16a6151ca99807308ea38a44a98032819f016c565887d293a212c51d8a411472290c4fd8c6d132223845058d2b13e6033c5aa8b5f16762d245b38b2b10b62a8461b927b1876416485a908d065e12bc94640cfa93a212c51d8a4313e63294636877101c2033c5a78b35164a198426040e1914a2c8a067d49d2be20e841d18387109628ec0ec8ca51292219c6e1899118da24643d586dd11de480c49282d3009e141c3ca87990e021bfc9c6831b00c661bc06780e0809f187c312814b2805012e3f680ad04ee014402586ff2e12016c0278762810f00d437f87950a46141c006805b15962dc45ae8b651672227420d86dd0b4627944c7881917ee24e452a82d32411012e01a836f01be014413b80ad060601e43f6805b15960f34025808715aa016c5658771293a039c51d8a4313f6264420e89f306aa1a8c02081d916aa2d7c59d8b492c421adc36e85a30c3e188438c81730a69076651d8ca5080a219c4358d332b2e2abc55998d905d5021e025805b159601e405682770606037c1b783cd0b5e014420287ed10fa021c17f81d91476329456b8d3301c10bfe01a840516a62dc441d97211b1a2a02043c88b0096016c5658079015a09dc18180df06de0f340738a391a56021a073c84f1bce0c9455a40878096016c5658079015a09dc18180df06de0f3402887ed06ea006430080e70f2a1c04be8808681cf039c2a08fb081cf14a42b482fe810f180400c805b159617042488659010e04d418f80e7012a1a7c2028dc3204e21821bac3751b862abc559927d1555012e02d8acb00f202b413b830301be0dbc1e680510fda4acc025888b07ee08dc3048ec3070e57c41bad76306e90fde02d8acb0fda02b413b8079060601441b780df079a222c17685af10fa03860708b5516921e8a070c77107ee2d345988a790eb21b746f385a3066257c451d8a411472345474883a3074226445058d2b15ca1eac4778c4b27461a8c49289af1446010407c80e10a2618921fbc3f7166638b453a87591bce0cc40ba8e112be2290452197c10cce198c1d183a1141624844f988f311de1af448588fb2272010c14dc4dd05350fde2d186611c2229ec36e82a99bce116c081ca3b02825382025c03500b62b2c1e685af00962d4c5b88b5d167220ec54f80350b461b741fb804102061a8c4eb82a915d90fde2d1845b2fb2080c477892507ee12bc93d89d713b232944c889f112921884b5380f887ef23cc4cb875d0b46071c46a81ef0b8a11fc1fb9119262230ea101c3a30405116e3d594e1216e27bc88f43f7838e23cc89c89970d6a11fc96489f08207403c2d1804d211a255c4c7862081c312bc07094d0809752744258a3b13f6290c4f98a391a56290450588e11322016c56583cd02062d545af8b3b16922a8435b86dd0b4649ec625925b2d4e1ad419781730c3e1884257804b0a664a32081c035293a4acc202805b159657c41c383f702061a8cb1a966682071014a4e884b14763294c3988ad02051056b1a846287ef4acc3c1938d0f2e1c0420a81e6879b00d45a78b6516ce2d6459a85a30cc2370c7088ab714fa4acc1e68a9b293a0cbc9aa8e912be228ec51c87ad0f560e8c4c88d2b11de0504310908d23c10f3601a8b65046e1824589838708b657c21b7c36f015a016c13b865286df0dbc03c87ed00a20f3417088431f8a41fc056827707ee013c231d6290b810fde5f38c15202a00fa1e6c035111609dc181840517062b5c63e8ca52bb90dbe1fb807904ee0c0c20280df11160dbc1de8a3b194a0dec43543c1a07a2b121b7cb5f15ce0f044a44103a93a3844bc88a831a2a29b206fc7ed00b621041e680df17ce0dba06fc0510fda1be40818841014e01441e692830fda1a8c08186f910820c0c202827700b635943a680df097a2fdca1e8bc1106207547da40a7814e1d321e6c05102061fb437c87971082016c1e690f7005a50f40cd441d92ce1014b518aef16be2a845158abc883700d45b88aed113a419c4a443cd90824392028c05b0f7201441e688410f12439487b8c0a879b)) (q (ReplayFast.packedGroup 6 0x50c2e44949b1f619b48368019059e08cc0d38acd25ea208c45f857f0b1a164c56b81eb005e647c0c2843d026e0ec47cc8ac10bea050c87a46ad8836103444597b10cda0c7c8368019059e08cc0d38aa5159e4d4ca418f5723521ab2336d06d059e0abc33687f503d51ab64a4906d00320b3c11981a70376639c2c681eb15a2647c445875915ae1ab44258fef1476342c4a5d105158125268368019059e08cc0d3840508a2358422392f5323e251e0bf8c0c928b222cbd8840d0836211cbd390931ac641b23e5c8bf059e286c3e58cd318f613da194c5a3254640348e892e521fa30fa190c2ed06520c8249dc8d5137d24d68fe8636842734942cb8212925f0f84340492d983254aa492c62101e2331248ed00d0f41246e37d84c908d124563698820921f22cc45048fd8202059a478c63511cf18e401748dd830630321b4c8c906d10aae16382ab1049234e31a8639231223247d188292fc25c62376d5b717751bae37586ec84e709cc1608eca919f2324167818319f24532465cc210b2a5d3a376c6ed1755231e235904c916323241ff82cf25ea007491382af045921ee9c986568fef33f41678dbd0e4d1dce30f89530d6d13ae18b831b03c20d1a25ac5410de2210481a808d0fe61c9c0ed8ef503fe548c25a929f104613ac84c42a58de20a94393445f908a363a218c4d10a862f92215cbc1007e514c21888b0848b318449b8773110106a637887f703f60b1432b88230a661c9a0a7c1a9029e223c321864110ee00bc0ef8245050d053e462814f020e203c37a87270a9a18ba0a7c4d10c86190422f852b31c200bc2b482cb029d06a643d8641178903fe81a91750352514c01780ff070102464228d8f085600e40488457070110ae60684af29dd109607e904b118624cc81a88c707de0fb46069393084a537c78b842b103d231e4618bc1206a3dc44618bc10de2390c1bf800f196d231637b8f0291871bd42478726915f1bc48ef45318a6222bc862468d83c23494346872e914b190c45248c1901e576a45dc317062a0f4c45148b78112490c346923a83db106c0f6883a9163203c1c248af846a2f141be405198c2330402848ad8bfe58d2455c6650fe12296320802e9147400c82d8456913f3dd46648b948ebb00e422b86a08e832e544d886df17fe373c00284531bd61d043ae92fa913b22fc7ae477f908a0b841b688390c86190437d802f101e192c3bf986f1daa223c1ba4897908a20e437d836d30ee3b541e686430c8246e44d6802e911f1a6c34b803e910f22fc43ac87b0c8231ea431c15f02291ff637e86fb2fa11e1680388f28aaf26442ab86258a1e187a2abc991138a457416d89b2896b201ca9185770ad653cc25a40979152025a25ac5412bf62f4a04bc841012e227a0a2c7fd108222a48fd81452499026e2ab85a3096a268448d809b211a18821b1ca15132220bc416878506c61892430c6e5249e54d23ecc6e50fb2315a42dc2ab04b915ee2bd86491a061cd22bdc57b22f502fe51d80bf1471211ebd890bf081901862d18a3b00c21e9ca70483b96fa222a0cecce3033901d63788074903b07ec21243d58eca0f523f6c75d0fd9000616b8000903703ec719404f905e013a058c66b0161058e2f38162836b00a40da40598052016240cc6a3103103ae07582368d9b20d4366451989da146230bc8450c2d196601495b88c33186432c46ab8c321aaa32dc6190cb5195630c8654822f186408b40098c320022089c619022514b630c852c8a53186429441158c320452352c6190d492056b2b8aca901f56f45654105820a2b2a314c629159518ee31d8aca8c7f18fc56546438c862b2a316c62d159504060808aca8c5718ac5654107820e2b2a086c10d159518f631e8aca8a37146c56546418c822b2a34dc69b15951a2e3458aca8d0f1a1c56546858d0a2b2a31cc639159518de31b8aca8c6b18d456545258a4a2b2a34bc6971595149e2938aca8a3f147c565480b8a9239923f6c0051ec51fa62fa8fd281670cdc059421f8412087a3f3c5af12591efe4598ed68f7700f46d7458381f6160a3d1d20f2f99024e959809282c73e5c0b147898b3a415a3c1c3972f9d1dd67ec90a88ec720dc7174749919239720dac13b0369016614280588e67211498a44818a721202288c59d0a211ab63ac86ac81d7181c07546cb864a3922350d1a519d91a7e2a488628ce71bf490a4653867a21d22eac3370ba9192e01698228a334b2c28c429786720a5a172c6f105c918c637987ba8c2f1beca7c461585c24bda309c8b5167d13ee2f384fa8c231bc44a8460da5a6239a2efc8c11f91171641b92c48b4f1fd46b24581866e2e6a241c3e11cbd086e19e821a811b1fcc04642e785ce120a1a7c7bf069d15f637e881a8a8f21145de454580962b622a0c6f11a4911be23783028a6b526c095453388ba4b6a190d009064113463188aca89831d7c72b84ad147234ac889876d0fc21f8c79744b98e6a12543008a471a0512be411881f058e0762231d8771029116e37c8580883b202cc5b4093805e01fc61195d503cd00d601a8092883700d45c1440d806a20721fbc03510750f3601a966686eb00d4650436f806a44da1a9c0351c6d0d4601a8da0869b00d43064347806a0d4a190c035153d0c0e01a8b5285ff00d458142eb806a1842154c035069909de01a835083b3) (ReplayFast.packedGroup 6 0x132c0d643f3917e573c2018edf29ed002ec7d84b9005e061400543c7906e1bfc4078382872b0934b0797e10c5a5c0a0a5c5f12506052a195c5f12282107c422880884734a0c37c86a30f2a1494293851f2fc200fc4998830835b15b46ea41018df21ffc080416982d21e520d3c8db144223ec433826f00461ebc88790e726bd05fe3ca871d02d3147c017414ba2821a2209bc66d25e903ce4408e070d69028642280a11bb61772047c2cf19a622fc047400b8bea0064079814b01de00fc005813717f1052e05180f38bea3eca047c3c709ed014e20d8405081a0c7c4458aa52f620cac0d682cf00a62b64518804b116a2b4c08780e90f3e1f1468187c7011e04641ec83f107e62b0401f85530ff2209c2bf80f30e922b32079cad710ce295475a950513e608e407a850881d322d416792f51f463202029c40d035a106c16781a7086e1ac402980e90faa208c0a58ad10de203cc84c414b886e1ac40d38053081a06b420d82cf01d21f5441194110fae224456940f380a610340d6841b059e03a43ea88230ad6162c01d8437034e2b14445843515ae5ec4552831f0de204b432b8ac9209a40d4317846b043a06144bf93010b762b1a074c053034e2b144458437086a2b5c20681ad08360b3c55297b1063e03cc07483d91106297c52e8a63199e44144f98e5715822b44bf083ef181a04b44118ac90afe4a42079c053034e2b1444584370d6210d443e840d035a106c16797b102d205fc079888314be298c66789f31cae2b443788c0d072a352441181431ef503ce44597b1083605fc0b48053034e2b1421b86b1086a2b5c43e81ad154a0cac202840d029600fc144839515a2395c51d8a39148632948828c6113e63ddc079867111010e5601f8c0d035212bc82585988297014c21b86b1081a06b420d82cf02962b443fa812d10462b240a1857f19c9052e02981a7158a222c21b843515ae2a94195841b080a1d7c72b8e971476290451c8a43194a44145058c6113e63ddc440815101e60a646f2873b15a61b6c3f781018a4a1e52074c6b111162b5c167843d070e19a40a180e9020204b63788d4881d30e1c358888b15ae197c0a1866501d204065688ca91cad03a63788845277a00fc05181670bba178c08681010bd61324a9e802f09324b5a029c437111610d456b840d035a069c56297b108361e7c6818185025a29445258ccf18c2395c56886f102962b246a48845277a00fc0518053110648dc1ec888f11f9014e0d6888b086a2b5c0d38ac5086e106cbd8812d14a2333c72b8ad10de210340a58ac91a921ecc5698d03030a04643cf82cf063e03a421e83d92fc2014a0a5c41b11165ec40d68435086e04b45258c611a06061420682cf063e37a467780e91cc504b63cf977080a71f7c3ee8aa52c622b0427c839522423ad4a828a4b1a6e1df40a58937172a014c88040e9863e106c206888b2f62069c0d6887d086a10dc3588d030f8e1f5421f87b315a61f5c56886f10fbe1f740c281190f3e2b5c552832b080a0e1c2108137025a0ec44348ac114a2292c52a89d9199e31844f9884b23fe439c47f891708a2352442295233096376c01f80e90ba2059a228c1a7158a222c21b86b1154a0cac56481430d76136c3b6443f859e023c27b996f0762573a21bc88b081a106c1678aa52f620c7c56686cb031623249be83d90add10d620681ad08360b3c0d38ac511165ec4202831f08a21f143e588211f4621d43ea8435159a44f49be443591161ac474b90990ebe1bc456840a7814e27d44784433875e45ba20fc5f1243906b60d681a7158a222c56787652f622a94206841b063e0b3c20f8ad9009622d40878ad309ee10fc1f883f3158200fc3fc843315ae0e547ef443394624df46698da72b3e152432a442d9472318433280c2883f2b3c44581a7158a5ec418f81ad08361034167937d159a40f452189f31472318451d8ca5083e05a40bf86bd0afe10b46b08ad710ce24143cf949f104510b620d888b2f62061420682cf07b210b42198cd31d1a567a219cad711063944433441f959e222c0d38ac52f620c7c0d6841b081a0b3c9be8acd207a290c4f98a3918c229045058a3b194a2a9421e844707b222fc56b8cef199212744419105241e465c7bb8905159228443ea8ac11e4e0a241f78ad129de116a0d6cacf035a2b4444597b10836103420f87cb0a9231ea20fcad7070e222c161cca91bcd06b644597b1081a106c18f81ad02fe061421b841f0866303497a854b19a6023a0d6cacf11165ec4206841b035a0b0c65e83d9081a106c1678387034e2b14445903d147628e46528c61086a471c63d879f312d10d6206841b059e152c3ea87f31f5d0b0e0d38ac5111640f451d841b086a0e1c0d38ac511161d9455288bf15ae44147ef8ac115a614fc49941ad834e222c206841b063e1a5416181fb0456520c0d6800d108e00e401e82b11df6195c42284cc8d2b106c464888b081a106c18f8847059e39341ec803f0d2a2b642b7c38725324b4c56b9321104107ae1e3856e82b7028c0bf98d302b61a6c0b3400ba706002a0d3c88b2f6225142068019154a106c18f82cf20da08cc0d386ad1292340c392818512a20f6c27b991f102e482c0f5495191165ec44a2840d0d5a12e4552831f083625243e2879f2ee229444ec8d03030a2b1c09b8f991eaa17d404a957b1592))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ec4ba81951fa904860908ad9111618f478983bb0c8e004420d8c5303261ebc3ea83d90bf5048656c888b0c7a3c4c12f864700220dbc18180af0836314c3d7819310fe0a744278a4313e62b4c5628acd02461f7424e90ab0d6e2e540908bb08607106c62987af032621fc14e884f148627cc51c8d2b147626441aa80e7060617042d190fd0cd211ac3108b95124e1d6c1c9436f8c7a191c008841b18a61ebc1ec8f1304be193c328806309de02bc091c41b18a61ebc0c9887f109e290c4f98ac506de2b3424e90ab0d6e1024091903e89df372c9b58d6e895f12bc086949e86df2b3c1b783cd8eca2b121c9c41b109e290c51c8c610f5e064c43f829d13e628ec4b38aa5159e2b0c5668ad324fe2b143ee890917dd0dbe4278a391a56318451d896715a6353474e900d0fba2a9417d882f05b22b0c56483e31d9e1722183cab515522aac5578aa70eca19d41ef8d4c83af0bfc56c80ad01c22b041b782d51ebd065633a8af715c231cc1c483df307e186c2b541179086065208ad25d159103ae16e88d081932d5c1ef8ae480234a740084083908a0db2008d4b9002203247cb8609010602241c9831b271a1804688888b01d60494323863d1e261944327887303ae17042918487100a52742b998772bb6218c08a85db02a613ba008c08307263c4c0648011079a20d495981632972045a008d4b9010634444398bd12c6a16f42df8063072618f432380c9111603ac08b84a10dfa12ec79585530a5a0c1c00885008aa72d348a48b608a5b2b643ac8aff169e3c3c53e43079e56213451c8a4318c224845668c97160e64245424083a972032444580eb010602243008f97318618249c38393271a06ec31e8f1303ae17042358487024a0c1cc3b8c4f159a2b64a4e8ed32b1e325a183cad904bb314c3d7412587b23cfc79540838192020c1c98f13024a179c2e0848725660f32092c083318618f444580eb024a1fe20dbcc5303274a8c44086651661020e06486470726064c31e8da30c9e222c075808315b21284045802f0bce126c52f8ccf04b60774165828730ca08ac183825d036e20e43bc884d159e1d6470d8a7c84bb179cb1a825d097600f401c945b0d56176a250c91f0659020e6d185bf0c7a022c327802f0bce0b841738083142e58d425d84fb0b1a14b401f84691f0e20cc2ec449b8f9658945a843f98b461ebc33a83d912490c0e598883b1d61064e44598b7318628e45218c6113e618f41818acd1e5620ec3d781928607630c31e8da30b7a193c789806301920b84173808304e6285cb1a8353060608141168011148624842c14303a442154c2c6852c819352e478980c90f860e4c32786510c7a191c44580eb094202241819879003e148c2dd95190bd64c4c72d849b2cc60fe49c380a3106a2f2a2ddcf2b0ae7214c51c8c610e8d148e17094c3049a192c3509575022614a436544a18192191c1c9863d111603ac37e8f2b109e28e45218c6113e62b344488c9703275b4435b41178c8e18f43528f130ca20fe40c983930dfa02a41fe811702cd0fe637f949f1fc25194291963c819352e406441d187f2044a064c3930c9e1944789863d0c8e222c07580c901120c0cc3c81d12a32126c2508acd0e3e2132250c2e12b861a2432541d1b0f2214c51d8a39132231843a5864b2e2603c41ec87af16ae2cf441d915481930e4c3278f130ffe03242dd85bf09360f3422e8835094103263ff86470726193c789863d111603ac0648125079a4acc0e8877c879b0c6c0eb83cc83a3246c296803b0ae63aba092c3930c9e3c4c17388fc819303ac44586470c7a0e4c3ff8f130b7a03243be801d108a247c25084c9256658d40eb81d106a50326075888b0c8e18f41c98da3003a3c4c1708273010604945a3884f30ca28e40648c61159a2244b418b07147a2a12448c66515b11ffe323865103260e4c3278f130c7a222c07586a50ffe22442df849b001a02a422e88fd07fa045c0b38c0d079a20d46cc43cd879a0c6a47ec2e12b860f360ee83cc912303ac44586470c7a0e4c3ff80e7003a170409287f88fff213c5208a391486282c69589f30ffe20ec75888478b4659ba41dc6610cca2cf23ffc96d13811fe64278a3918c21d2a092c2e102491d2e79587478f5e2b62092c91f1072368c789864705ce09cc041963506a608b43a58747024a11a23e5c6652d1d1ebe64b925d16611df64278a3918c22b643b6cf2b192e25b4bc5473b9f8a41fc18d46fd8f6a2f4468888771e260b84bfa835301060f32365d49f29111a56583832f15451a263ae811287930454aed430387922daa075c0eb29722b62075c0fb0cda547c323831f0d1203ac1c986ad063e03ec344866d0c8e547c17f830301c22b047fe8c630d291ab643e8f2b02861ab4c498a3915922b345608c611ff91ab657e8af30eca353234ac0fb0cda547c07583933126222a344c3b925a119b641d8b7f05fd19a60a8934a8ccf199474e45f58cce2e522b7c03b1acd15aec13836715c1154e243886c8a9300345e08fe304aa0ec48d545098c6a23c461082cd0f72601422343518db60d443cb44f9a56652c4b1a44f7906e1c0437f8db289b7147c3cd44cb90322e82257c107086a3f8c4074451859e20a421fc549238d10f686b8e1c886f435c3ca412ba2ca04aa21ac5270dfe1e52210c3ef1d55103637e8e92835b) (ReplayFast.packedGroup 6 0x35f2229d15d0e563d1221dcdd10d79014633587a500a223ba20bc2d5071245446e443f7acfa2ba455b94a311060a44c1443dd80de460c2908dee879f11dc236892d11dd06663ec86e50b3a12b40cc96d92e0e19dc81243bb8392167436f8851100628ec16b82d913f631b43aa871906e6473a1c9c32f1fc90e463aa88ee86e71674038436f8f3e334c38b871502322e9a1a8c587096d045644581150c6e0dccc6187b5117a4b2c3798c4d06de3c2c1a88f1086e70dcc31b98c300224b2cb188391159e2b1c56886dd1cd90e460298c5086e704543da87eb0df21e5c1b7c8bd1f723bc208acad9022a18dc9658f2b00222b1c5698ad10b3a1b949378a5f1272630cb1843678faa0d2c4d34115a596045445e83670f8a0c1a1b3c6370022630c02996310bc22b3c5638ad3158a1b7c61a436598da27ec02985e1158a2b3c5638ad3154a11ec36f87650b3a16dc38c82f3258d0d461408cb10f362d2c2944115b186014c42792cb15b23cac51c8c61022a18da183c6f11fb64132181c0531bf10bfe0a8851484d3105c134841285f7067c0f942f989865f5c8a08b9c85cf21143a8426393f631b492389c4847f1a2c01f41cd8b3a404a0b4c7c102d1070612a8830833311b428784a5120105c60f18898824728ec567805baf0e2b42024c84117ee201c94240119116012402d80111cce1f147898281222d03de58f8ae88023191c024812300b6004407b8843114e399c4918f130c9e0a0413e85990bfe209426787fb1de600fc76c8bf48023004402486470836213c51c8d2b02462b345188ac90cc2211a091c05b0de2012407b88a7209646da07bc7c500b50126024864700222c1c07b8afb0836213c51c8c610c7a19947ea40f78c8e012457d8b0700222aa402d87c503322bfc07b8af319fa1cd488b88370de629bc0e68b011b8a2bdc51c8c612b9903de024864700b6066457f87c515f62c1c008841b0ebe395c51c8c610c7a199c64b88570faa0f6458082fb0bd1012602d864700221f1409180490e6a1f3cad880bb079e5f52024c12302e2016c3e2823f0022191c20d85af0c7a0b9c5ab8b1b15e256c426a8b690ebe0e2410388c51cae098c461804114762904522896712ea1b9c50588e51b9203dc0dd90f916de28b443087d911fe00dc48588d512c201240e091ac85cf004420d8c510022191c02d82e70cca64e2173c41b304a2b942378389109a28ec51c896718c20be424d81bb21f10736898864f1916279c0e6412395b2004402d841b0c7a048c4278a3918c21f14332888105ce1f5418182fb9f162f12173c2e7024618f442b8ad285cf08fc56842c5966e3a2458a428b85ae611a11fc0110c8e106c02d9055037605c40cc863d0f0e106c5788ae50cca42520ccc05b0f8a230c82a904b01fa00445e28bc11e260b9c457827b04ea093c72186a11e2e55d492240f781ea0f7202dc05b111503264538ea50fe603dc6758ef3219a0b14cb7405b959e2b0c02d804b01920044b1881990c8e106c02d8aa5159a08fc4278a3b12ce1c3451885a90b5616bc52288e515820e246e48a2b05f6070c80388d712ba24349bf804982e6012211fced32929075e2b8852883330664064801100b6210432388a719561fcc6d28ceb0c1e0fec7858ce30dae16646d194f68333016c32380c901ef21044538cab0d523a92064d4a900b72b6444582ff00b60044323841b03ae18f4064835101ee2bf47ea8a5f199e21346e28759060d03de008864700b60bfc0eb863d01920d4420d85af06ce297c52e8a6512d2333c4ba88e5109a386c1b782d507be0e246e495b330520bec1b2819901ee0a2c8a38907129a233485c823e86df2b9c536875924c22ba21b3c0110c8e016c17f81d70c7a03247ea43518836314c21d40c98836197c3328ea7304a2bec5a68ae5156603245a787590dba213451d8975138a186cad9430794de498457f42ff85fe2b62181c88511020f643ea85e885ff222c008841b18a618f4091866500b6075c3278bc5192e22041ec87d50bf6193cb41832d189e3e8437d918b1add075e31e864703ae2b320fbc4530c3d075e32380110836213c51c8c610f5e064c14e887f1a5628ec4c8805b09ae2a945678ac90b463dbc3349195198200dc51381f70ee2075c3f241f7ad922b4c2d186250651075e36e837282e3004455241238c8e2b3202dcad9111618f402d80110c8e106c84a841b0cca609457d8b4d15ca2acc06481950712213451d8a39148a25d463088e506ce60a420980f70c364ac41c8905c80b72b6444581230c8e18f402d8011083604840b88ec308c21fac2a381f6832b2d343b28b0e82e332cc4268e9d14721f54630888507b221dc2fd41239116004420d8c530c7a048c44087d5201a191c008805b083605c456680af0b5e2b4cb418aa5159e2b143ee86df0eca40f451d8a4313f6259c4f98755215600040ca923b08d6127438a88ff200e425a0cac7fd0a8e58220b8c1230022191c31e8acd0836213c5218a3918c227cc51d89fb15a62a945678ac50eca42ac3aa8ac3123a29ac0b888ee8247191c31e81218cca2b3202dcad90c7a0484008864702461ed40ca82ff015a038402d8ac107ee0b541c483df056e4c2c52e8e7506a1065631e81210c8e004420d884f1472318479587ae8193032457d41238242004431e81d70836213c51c8c61060e)) (q (ReplayFast.packedGroup 6 0x7745bd81aa838b1fb40df8d5a8357097c10381dd04d2275423e8dd082e320bc16e82db159e23443ac982e82d31ed425783b92006190c32097b8820300543da81150fd61be40808bd7086a1e5c28f92b32372190c314862d02d205fc1258275048e0ff418d803f30de590c0988166802b005444540179322167430f80170a1e0a2c49441258cca325c39190cb124e005c4f78a3b0d6e102c42740178b3a31b411d4015802e00543e281150022049456c8f2b0e0a2b1c0b8876d14ba298c4c889f315a616745668665029e0c946a64171a09a11ac566814f8b3a388464b412595b2005c00a805f1472318451d8c6d022a00445638125159a1994b4141258b3a053c00a405f8f8a213cc5b831f083619b468e854d1799005e5698ad9024a06ac00b86e5002a05c420d884f147231847ea865f15a21f14826824f108a04b4768805e82e31b9436d87c51a4a0bcc5684125802a10ec00b882b024a106c4278a3b18da1b940b88ad083572b6400b86e50db610ec00a87c5022a00440d5904d08d63f6c0e2884f316e106c329866c838b20ac74141ab83562bfa0b8c82b029f1f143bd412585c20ee45c086430c8236ac0b8802e82372bec57b95cd15fd005e56c8ac30022045408d8acd024a106c4278a3918c25a0c338866f148a23945208a0b11c228ec4b38c6d002a10ec15287c5154a2b4403887d71e825e2c47f814f11da2a243b08deb204235f41cd908f038a0aec16c821713d2316c00b41259586046c00a81ed14723184b41811b002a04940f6c84f316e07b45688e571589049608a811b159a19bc00a870510ca28ec50a8ad10fae49bcbc583d9090604941708531143e08d432186410f0200bc12f87b0854b2b0c0d5c1432d06297c4ec8ccf109e62dc0f68ac92cd259ba08dc43b002a1f1408a90550de241340dd846b08960c6420d884f147628e46308d2b0236093c422812d03563b4402f865f0d36223c5c58fd5181a612c315972a80bf41540d586f10f8a1344321864100be18bc152411b9586259c636841b1eea050c440900d15922a943ee811b196a3b6c76743198f8a4134235854105e619b46988ac885e71b3412740e5a56661bc18c4015802a222a039c9fb07221d5463686df0b6240cc4e282d9239e16dc1799550809b16842cf8a41141628ec4fd88ef038e266c8198c270fd9005656c8ac301ca013400a8115002201cc5a68b2316b6213c425859d068a297c52e8a63139a26444f985b3064b187c35a844d0a1a137c240407395a603940088015009a2b1c70d859d0dbe112c427903d064a0d1452f8a5d14c61e244e68939132227cc2da81cd0c3e1ad4023850d0b0a01cc48889c2868b1674440888521960adc3ee840b1e8a1adc49389f113de273411dc9910b6a1d6c8ae40e5809a005408a8011147628e45218c6d132231844f9900d01ca2bd457d8b0115fa14445ee86b5093a3162072c04d002a28e4630888114762644636801121960adc0728b2316b616743ee84530b69039651c8c61009a04548658015002203945938b510b3a4b349f740e5947231848068881147626443d087dd137610ec288844b00a3290c4f98a3b18da2f74bf1404d809a0054028409588ea4caa028d6870d3901365618acf0876112c00a804d00a240f4c5b9261158901465698115148627cc85a8a3918c229046a58a3b18da27ec02680110dbe3f543bf8aa500a229ac9308ac50eca13a46ad83d505e6480a028ca4313e638a2026c7310022013470d903d26aa213c42598b7158a2a2418f841b064a2b4c564966900321b7cc7e93fd00a23cac5608fd51d7e297c53189cd13b224e44f9901305ba0b6c85a9039012a0f5c3d2870f11e64c942db409582361f743ef8a992082051c1c5913880a30ee4170957f0c822ddc18b404d95a6290c4f990b5147631b451c8d2b18c227ec36f8881201a3dd456487dd2cd2046c4e29013009a01447678dbb02ea17ca00ac0150cca112a00ac011089619bc33880151da6025457a8b0115fa2bfc3eb87591bce39bc51d8a41147228545058c612afa56bc14c918513021d041af823b21f6271204ac0150896004404a841b158e2b3c4278a4511ca28e46308a41141628ec0728ad1154a1d641ce40e5909e29144728a3b31ea5b7c5b187590689025600a844b0ce219bcb40809515a60f845688125159e379c11a8a3b148228545058740812b2b3c99a83bc802b2b0c5678461089619c4337865f022a004400a80e508762b4c20d884f1472318444183e111f6106c4278a43124228ec4b38c6d13f62a94038809524c22b143b283919bae0e4204ad267012a0dd221dc011158d039608a80110efe5e2c52f8ccf316e4984c49401588c2112c338866f0cbe004443f801508362b1c569887f0ce219bc3ef921312b21b7c4278a4511ca290c4f98a3b18da27ec21d87650ece09a40ba8ac524c229aa00acad300222b1c3ea921311d20394198832f01f600549308dd531262b142518a410eca11ec4d440e58fbe484c36f8011158e1f54422884f1476290c52289fb18da27cc472843b0eca151c56292b3112e039221dc9bb1bae11bc477843b1ba21614209847b1dd111be3d2923d0e2d118608a8142889704545664071a03e01c21cec6dd1cde259c63689fb0b62220c7a0918521f6112c038901323250d163f187e10ce221fc2d8839d068a) (ReplayFast.packedGroup 6 0x214451d8ac718da167456789350b6611ec084428180220b3c45f8fbf244e286c158859518f65c62106c0111b4e083400882cf117e0a0493084c319f631ec1528c0d104e5f5c93442a59ae243241ba4281958e08344458011117e0a04047845085030a04123c011117e091a140c053050229ec4248ab485031674124835d15550926029884914d5091e43a87cd114908363238acf111600442ef81ed041a18da11dc0110766085ebf08442841b2b14029901d06ca28ea0f6c011117e1fac3da92f4839b17e428241cb8672061404280ee838b1bcc1ca85250cb105ce21397aa829f16741914145a7462602091c52709a104565738adf1b762b7207ccacf154a29ac562806f23b903d64008049906a058a00bcaad0b362aba00ac59d1f0900464458ac300920054733813b0f8a012c07a8aa5083628c400880f90d6219544278f0b1476290c1aa814f12ce27cc5638c37041a2b4c0a1801681f3012400a87c51cce012c518843b0b3a03e408a8acd15a63c44372828128da11ac397411581ea58c49658acc81f32b4402486030029032607c86268093222c00a804b0091025e5d582fd00e71c243414049802a28c400880f5154a012404b80730876167420d884f14763b4c4e2814f2c6101ce563841b159e2b0c5668ad315a22b240a18d5d0eb2272c0398a3a812f005451880970876167442080f50092106c55288a707d21fcc752814f0192248c30796310552338c36b9879003e214451d8c6d138a574c2e885d721121f9a04bc01100922b1c008801510fa246439880f5083628c44278a3b1472290c63689911a5627cc5618acd022a2b22024c88b002a012c02480f5002a106c4548a3100223b4c04b868f29820924091963107f6055c563859d138a28ec4288c9531d9048e00a814f012f012476980f5002a106c43e801112324b2cb1889c50245012600a950b002a28c40b9859d028a012407a9631012e632c420841b11521fcc75287bf0c1e197c1e88ce330f2214451d8a39138a34ac6398e872ba505ce00a804901ea58c443e801102e6542c48c417380222c8c00a8145164e012407a841b10061efc54840499152012404b414f914e1c0a092c6630be904761708347117503d607a888a822b30dc04dc5b30b6a198493d925b27c20de489584d9013503d607a8115109e62dc18f866d03c2157ca92907c822b0054518843b0b3a03d451d8c6d0b6611ac4538e670f8a2f3434f91b881eb00540258114817f1b7c51d8a3918da26444e28d2b183e07342d985b50c42187c16e8f6d0aae11ec08e80f520721e9405f87db237504565678015114e040456998c308762b0c00a8a310b3a0d7436f88a71582049451d8a39148631b44e28115183e27cc0e685b305ba1e943878475159a187446881731c79049600a884f1bce19b40648ad0822b28c42ce8c6d0dbe271416e85b308ea0b6c46a89bf06c6143456681cd06ba290c02889f30cbe050c7a58e7702e61f5405f410187720b846478cd32bda04bc45140958cca167451d8a3914861274636899118c24fbc4f98f690b66187c8069179089a262a02fc59d0cca017c1ef8f79139e35340a78a5d0a72137c4c8861f089a15542898ba50b09017e332859d00be297c52e8a63139a26444f98f690b6a16cc30f915d186e1ad422689b50eb5017e332859d2196325c8068881024a102c6d685610ee500564458ad91586017c00a80950ee204540088053109e28e46308ac721961674566866527de3de4092405f91162b640808095022a00440e581c515ea2bec56d859d00be0ee41708a3b23ae28e20e5c01502020d5431841c5802a040468d866d012a1dc408a8011109e28e46308ac7219616745668665024a4fba080c095002a1ed408a8011038a04044458ad9158e2b0c2ce8acd159e4b343328f7915a229743f586f91322072a0e2c1c51115072e815861e838b2b640298771024206ae4278a39158e2b3c566859d259a12749f7410191162b0456c82e1002a025408a801102020c7c1e586550a86156c0d54101802a0ee404a81150022040417381ab958e2b3c56692cd15a104064278c5314762b244c883f8812b005404a81010c62045456080bb21f2077c4524169940206a494d4095812a222a080c641002a1ed42578bc5229605a40808ccb04a60f1cac34101978a0e04126810082d31ed42578bc5114a1344126852717850406321802e812b2b6400a8771022a04040b480951e562b0c20d8acd109e28e46308a3b12ea259cbc58f7519922b443f18b951582253c20b8aa4812b025456141718dba1d644278a3918c228ec9cf85b1242e480a04ac01502d2004408a81010836213c51c8c611476259c6368acd1eea2b1c0b88ad107c22a949cf88ff172a2b3c03887590dba16c487d8d7d138a072c04a828a82e31ed444187d50d46190c320802f02fe2f1412683c682d30454080841b109e29144728a3918c228ec4ba80150f6a1dc439887eb0df21e5c11a81691e562b0cb18978b02e23dd4a518291158260a4552417195ca32245594169802a1ed43f586f90c8605fa080cac3020200540b48ad109a628ec51c8c611faa04540088101002a05a45638f2b159a2b44560978b32da1ed43358f41113e05c43ea8435256619bc33888db134223ec4ac89c50c8246e4321802f159e0ef487d8a41148a282c47281c51512))) (q (q (ReplayFast.packedGroup 6 0x2b1c5678097154a0926080976b109d025e02d8aa509ae09fc047c0971462012c769808f1fde41e4106ca3100960924047c0070b3a2d9c5b687592f0e28ec4fd8c6d232a1d541b9808f0b65025e202884f147628e45218c6d194a259c63089f30202465c7bb8249012e08343ac8b4f16d23954907849d21c2479489c806f207e1af2106c84f147616c41064249909e28ec6528f77232e31b441782d705b2092213fcaa5109e28ec6368ca512ce09fc0809105232e025c15d82e79eb2241204bc82b0dc6025a15dcca5292e2714570859d10ce2414149c79f05031fac11c40978dc2404c04b427f909e28ec6528c6d154a20bc16b82d90202465c7bb8249a39e16ca02dc05b1115091e33f8d4d029a3c7a02dc05b158d08ee1d393b6842f041c7c184ae80b72b3c552805b00a6090c080820f909628ec2d8820d105620b48f3420d909628ec652919713f6329cbd688ef2066480c16c91cf305a4caa02dc05b111507b613f8d9480b7016c5634135908a1fac0c8840d0655049e4278a391a5631848e8817680b70404552812700b602bc029884f03d6333c09a921f158507ae8ed884e83673fbcc3c8851147627ec28b91f120e9031e0638f9e81f31d94584405b91162b1c56780f9024e2a94080805b14d501ce293891a80b71be4422806f00a6213c51d8c6d194a259c7bb883905a6389c039805b0b422e9c2dc418f8d0a2e7207cc0f9111504de1d8821681f32b1c5678aa5024e014c0808a6b00de04dc4278a3b194a3ddc4b38c6d158659a407c413780a6213c51d8c6d23fa04d646487eb0df20dc447841278202014c9614109994a2412080c00715ad03e61cf83dc818b487c56d4051821a004614988f0800f001c0088985000e630c0088da70022001c89f8050817f6014221405191160144123405b80de1c42028c05b15122b3c56980530ece2a941dd8ac6800f03144458011000e0f0c02d824709c203e4028887d18620aec7338cd3123251ac7f88a8915a62b3c5638ac11592050c05f917c80a300440038cf50022001c270824700b62a240288ad881f3004427088bf020101465668ad3159e2b1c33287670b3a212c74b8b89093a1f7490989bb00a1001e003888a811f440c8e740078022369c552808f00221f1402d80071cce31ec1e2854d0e4e4bf4397400781f2001c04740f9811e04dc00888bf0f8a0424b18824700a6016c54b8b2116a2167409a408f8022369c123805300b6004407c8015011e14640259631024e210495e852f07d21fcc1fa86a70aee06ca093d49d1da62e3a047cad9159a03e40478355024d03e615d8ad901f20aec02d80bb024f014c00884050cca213c51c8c61201a049c64b40f98576004445f805300b62d3454b8ab31642063c5a887b51eba03e20c7c767077504d63e48307169d001e09b8011117e1f14084824700b604d40034137802222fc02d8c4d041e31ea003c321000e2dbc55184d5165a2da42ce87c8800f001c545978f15d21d8474b41358f8a004445f830682133d7400840f995b21dc407c800715ce2a2c56f80951bc503e605d8ae4811f016c008840501762a9c5708321026d016e008805b130a004402d87c5143622fc16781eb19f6264a02dc08f00b6630c564801100b6177c084805301f2168c2a28ad90a320b24b188157111503e60848ab080b7023c07c805b159103e60088bfd01f1016e08482470a8a168c00888bf011e014c44581350a3258c402d81570a5e0fa42ba930282af3b4cc768b8e80b704241238545002204d428c96311116014c2d182cf117e33ec6b68c7b159e016c95e852f219200fa02dced3138a28ec02d413595b2042609a92cb026a630c0478109159104d6445887d011e004420280f900a6091c09a8355159a2b2409bc675109e51c4629900d024d04d60478ac910fa03e4084c0531116091c56796310212168c56986df292903e600882cf117e0f0c19b8d13067604d47d5815719a603e41f9410983da2b44008913f0022369c0f687b509c21dc444582cf117e023c123801502122b1c1738cfb1f46195409a823a8213014cb188df3159d03e600882cf117e33ec09b8c7b17bd03166d38010811f004445f82cf057603e404787c51fd6286c08481eb026e03140c741eb802222fc3e2843e818b0aec07c808f02121f140088a1b117e0b3c7d192f5018a1bc460688af213207ac1524109802222fc7f587c525ea3edc14040f989ce0042047c0111b4e0aec56c8109002222fc07c808f026e222c1068249002222fc1ad887531da3a5c566424981f2083415d9165049263b417e831916c22c6c5968bdd18da0c0a18cc20d021203e417e824922ca1dc41738ac685fb0044047888685cf63b40298851012a2b3207cc2bb15b20aec106810901f209240c787cd05ce22920c7c011059e22fc67d8c7b25ea489c11182b1031d0b9e07c82490212083415d888b05ce2c845918b2508ca1d6474b42e7841a042434c80530b3a3b4c0088851147627ec4e28acf2c62227417e82e715650bf616c836e8493004416788bf19f63f2a07cc24911162b1c10698ed00a6214451d89fb18da004445f88750f3e03e2124c20d04924592173d2cd156d092656398ed00a6214451d8c6d159e09245ee8aaa821300441738da702110b9e008818b06864a6215dc4ed0021042610680110bbe222cc76863700a6) (ReplayFast.packedGroup 6 0x31e40329852823f045c3ac884d000228ec4fd86dd194a09b488297b3147231845208a0b21ba50145668f7704ce19c492b88f31282290c4f98405138a0a2c08f8291040e0bec78484a726510a46169805b110a0f64b188291042e18ec91942919fde37d418241c9948627cc35d91391e3e2b22032c1c911f24464032844f1199073610b837f20b65f8444781c38a4a13420c6ce9d2a7e1f5402085270f3a1344129888e822f016c000818d15a2012c45981c302023fbc08b804b154a28c481b86dd0eb227ec6528c2505de27142d18af71b9a2cda0e1c18d00b60004552810109da2b4481b81cd0c26012c7f78ad10dba1d6451889fb194a44146128291138a168c59b8b0b15c2070c1ac8a748523012c7f782ee839b012c148418d8202016c0e6834515b2063442a42698eb2213451c8c611482282c9b98a3b2f661b744fd8ca504da291447282e924ae0f8cbda8baf04d10ba63ac823da742099a0c6c759109a28e46308a4114161b749b98a3b2f6627ec652826d031a2b0a0e6cad9068a08f40e6810100b621543ac86dd109a28ec4fd8ca504da28e46308a411416437416788c906be2a947bb8f27027a19eca4f888507b22b04a59958505d2165412989331a1509b63d6886904da1c5a1afc759109a28e46308a41141628ec1ad8399276d0d6e652980f0eb21b7486e97b31e4e41bc93841c38eb227ec61281c30eaa32946f0835b05df0bbc437435991920d621adc967145a3dcc3c2435988660ffa1a2c00115a108f60808fef047a0af63ac8e90847b04040008b632f52213a0e6cad902022a9411e800104b628ec02d976904b628eca4e8a3918c2290450581cd0dba437415e829305af1e7c74842bd994a465c09e8f771e4d0a4e464949f103e20842c7916a839b1014a4e85af15360734748418d909a28e4630818d274223ba0a2c14524b908f60808001047a0a467f78ed304b637d451d97a1153908f67f78001293a2afc55b8ab9150e50ac4268a051d3a21e451d8a3903e207bc4fd8ca5142a3184a4589e110d2301c441835904790006080800103ef237c025890483231fcc45a92f4818f19942d181f724f5000656c8007068a0b5c0008aa500b6040414981d90322031c37c87eb04c21b0a063cfef018d03164278a3b199e441406241918606213c51d8a39220a318402292c30322098631f8f8283231fac37c863f02fd0116b3d8fd4804b17940c84021800e2c14577962705aa0e2409f8e79056e332402298292146104c148856712b20af40108025247e0fac1304345800e0b5c000829303b20404195c3211ca90c96c3c8e9086431e7c7f786f906331fac183c79706e2208414f82d082231be43f587970b2e0d2c4118111280d0b5e0008aa50202213c51d910505ad0c0e1968ea70986313c943881d111d0bf66958c6123a25cca17cc79f05023fba16bc84f14763294433879f1fde0a04560429390aa016a13fc01317e100060008ace8063179c018400180022b62106c0071caa2dd2000c001109d00c60038f590eea3a9c62792871daa170460686ab0a9a163430c91c110450006003810100022a9451d8a39148632944f9820d0062076443389050f3e1fac40f857f275e2b32018cca500b600c42f281911fde2e7cbd08b008323487442287eb0336064420694ef2282507c2ee4031a20a2644652873100b65e8401880c9958a023c5644031a32e3ddc63087310b2e17e49108031173e084457b40318e623fbc3d588f711b2289c4958d85110240347ea8ac92a7e00c43f285a300821584064420d82020004167820d14763294398827f0526219c15dc79f1fde05743f5853f1836116a149cf59021109fe51c8c611476064c3d7887f04c65e841088b3084c7290c4f98a3918c228ec65288670f3e03ca106ca3b194a083443342119a5631842d18675254633048e8900d1b5908363cf8fef0fd650a20fbc1f70651055e2fc8597244215f40ab82f88003000456740979a5631842d180970cd24972000cad90002395408041f5a1961e849098f1882832324be3914080032a9402d85af02820404000876715110006398884d199e487c3d687ab109a28ec6528f7711e6265c47b8961128628e46308a4111c2259c4fd800115190506552873100b616bc202814102022a240e6c7ad109a28ec6528f770f5623dc4b088f3132e250c51c8c61148223844b389fb00010506003879f0a6a1d9cc3c87071fde1eac7ac81cd1526050454b4001839243c415f821103ea001400086e31fda11fc38c41cd9192165c8b941b38b2e07320b8c3d91ec1055e627941f181904de0c4813682830504427409798c2023c90992a2811f34ac63085a324ba4a8c8e884a9053a36b2038c5cf1475016e4458ac700a62b3c02d8097154a023c518804b0b3a05c40d98071041e08340ab420f90821fcc45a82cf32de209c2b6889a82e3001c58c8ee7185e1d9480e82631475023e003805b012e2a944278a3b148228e45058c6100e209fc04798ed08f6083c5ba8b6716aa1b749b98263105e12740b84071909e28ec6528071041e1d946998af280e3001c4278a411a9628ec4b38c6d13f62c647738b050eca01c42d884e907aa404c131882d0dc21c345d5427f80b6025c4278a3b194a2a940809105041e06543b28ec516362b744828867012a0a4a04bc053012d043e08780e8812f)) (q (ReplayFast.packedGroup 6 0x2ab417781bd81622aba0dbc84f147234ac63082d522120a2c11d8363052241a44408737292d068656f81c301622b820b5cab304c64424572400b880a0204005816b05de2adc5538ab9109e395451d8a39199e1fc427887a7194a3184337910f20de49ba0b5c40502d62b7c0e18ae915d6213c24e86e51476290451c857918da32945058c610cde0524435926f05fe266c47d8ca30ebe0a640d089c480170204552800b02d74424080400b80021ecc379877115be213c1048729118a025451d846b03be31b42dc945500de56dc292851f14da0d0c00540818102222a0a6c079044905267bb8f6b074d020656c8149010202ec0008ac1029a213c51d8a39194a05ac5598263255a2bea0b5cc610246046c0db816b1b862ada0b5d7172b9a2172091c1d9024505365668081017605245608001109e076451c8c61024605340808a3918c25a0c5698ac515a228ec6528f6b147231845208a0b0dca1f5c937875f0e722a94abe8f772e8e0a648c9414d892a179c898839d28ea291c8ad85dd0cbe5a0a091c6ef0faa2204441865f0cca0f6431d821723aa048c3b4414995b205244278a3918c2101404080bb00020e0c0a6826302d606da0a6c081017605241478acd000210144278383147231840b58cbf029a2abca158f94829b213c51c8a4114160ecc51d8ca51eee290c4f98a391a56318452088e12aba2c4c59a8b631536403485597470af21dac4778bb105fa495c0a68ddd12b61aec2e681bd09ba44ea1d9cc6107661d841a48b15166e12b4123866b0b4a13021d9ca9d2b9a2a4a0b5c7b302d618ec0e2811687632d3c5a88349152d0a3e00084950412020405d8405051e213a1c1ca3918c259ec5748ae115162204442900d1a0e1d84bc786f30f6633f456e8247130105260a48ad8818303044334149810202ec0a442ad909a290451c8a0b18c20d220a4c84f080a2b040a4828f948228e45058c6115a206be5698349151105260a48acd0002314c0b5c6650f661bcc64b88812a7e0f643ea871d103207942ff8fe717820ec41bf4081800205ac0ec8081035e2afc5598aaf1f2a1f54377942a835f213c51d8ca502d606bcb948240835f0404040884f1472318451d816b03b2000488281af00f208946e1811a844b1ecc68f88c3178106beafc81af0faa1bba0dbc28b06c63d1c180411b82362c020d7d78f2bf102060408aa4818b5a64177408182022b64000816b03b203140db8acd035e125c2478081044a1e7c681863f0cca538452e9682844b06bc24b848f01022f0446291c7059600bc31f800f0cca118c147968281032f0437987b30d8618bc462949f001e020441f41b784120e74c5b8a3918c22b34b41866507721cbc0ef83ba835f12542f38ef91a060ab488b802f1f620894b93416b82d62a920b9c4f109ea2ec20b5c101059e00041cf816b035e01e44278383092e123c5e08d1f15b205cc0db83b8870706bc4278a3902d600041cf82cf04122b640db8cbf07b20ecc3b186f50c7605ca0d7c16b00020e7c0d783c315b2213c2478497073e0b3c0b98d03077a18fa0b9cbc112660b3c46291c7077a203c1c1905b06fe61940b9825887872b64000884f073e0b3c1d98837043e077c1dd83bd80b62b321ddc63f0c7600ba1d9c84f147632946a38000873b17ac5ed9444835f0b3c37987b304120e7446288c3092e3df45e089330c5e003c231837f003a109c118416b95b200041cf83b3109e28e46308495041205ac16781b7077620dc37a821f101e077c39081af110a22041ec87d506fe208c2c98932836f213c02d896d036d0eee67e83b98c7e340a1d9c16b0972179c73e8ef9226251d437a8d0322b6591415685dd0ade00bcbf0863b11721aaa1d3d74711dd0e7e883884e85ff49bc7a382ff1bc90e7637987b30fed0c0e38e874e817f23248b782cd075e02fa048c7eb0df21b0a018c03106050006000888a800f001c048439b800e18621cac0070cb50b7e00382de806b001c01a4391800e472a1c5c0072bdd0dee003837a8703001c40d4379800e51ba1b9c00731a90dbe003972e86cb001c9ea4363800e557a1acc0072c4d0d160039598860b001c8e04301800e2db20ecc00703b10bee0038b0485df001c55e42e9800e2a0a148c00716550a2e0038b6684c7001c5aa4241800e2dd211ec007163108ee0038b3a83ef001c32e41f3800e1f4a0e4c0071541070e0038aee8293052410b97e10d2e070a0c6c7ad0601052631d82172e06047e12681178c7e00ba02dc66504c5000656780070002016c08b81f716cd045e02d87590096213451d81090201016e0008ad100b6045c56c80070eb2213451c8c611482282c51d8ca513f61b7408f8abd15662aa41368f750479047e080811f0eb208ea08fc759109a333c08f921f15f5047e3ac884d1476329436e89fb04da28e46308a411416099c7ba8ac280b704041a28aa500b62b62032c7ab1d21016e3ac884d1476441436e89fb194a09b452189f3147231845208a0b1322259c08b805b0b5e5ecc86e9405159a3ddc13388f311ee009c46c88ef0ce2495c4858941133e25544dc88851e8e09040a681490392170c08f806515820a2c2d6818d03e63fbc784948b08aa4354259428b8b52144c311418d8b861d644268a3918c222141ec85af0b5a085c31d81f312663c241bf8455106e06344814065905e) (ReplayFast.packedGroup 6 0x146075816d027e060c34583ef021a01440b380a9178105b6464818b027e18d42f788f0827f232460686391a06207c4108595231103ae37888450d0a352407589c7027e043421886390fd61ecc0bf413f8de2067421540eb90aa1bc46a48685031e21149de803f021a134431c88f12b6e340c96b40bb836a2a9200bc88b15b22a941248ad10002001c00b813f01760d5420280ea81e703cc0b6416b95222c9c3b082ac827f1ecc31a81c511e103ae4278a3918c2290450581ae81770da449986391a06234a04ac6851192062cba785950b1e23c449997e122bd005e56c888b0176001c04a813f02021ac44278a3b148228e46368ca512ea352c5058c611a560e7c5568ab7154e2abc00b8aab23ea0f947ad84ad1a5e4744738875f11ea2e5446d81270dd224ac4e18397223a161c7cf84e304ca11b4075836a827f025405d800702d606a417782fb0522070c1ac884f071204fc51d82b71cf2259c4ba8c1c83535a5c1cf8aad156e2aa45538aaf002e0f7c42797b51f3e28e45228c6111ca0f94996812682d700040b582ef05160e2c0e1814906021b94c1f8a3910a21d840e481a92639052646487b3029105ae63e8c6d194a252c5568ab7154e2abc00b884f23ea28e46308d2b23a20f940bb825f11e1025604a810102d606d455b8aa9154e2aac3af8d14836b0e7c080416b954a0254b4b80070b861ac414a816b036a213414c9105055e261c52e8b6315362bfcb3e82b9037906d651d8a41147206d46529105149a282c6308f7715d22a2c5758f410ec22a520b5c0952d2e001c2e186b10002441c11c85ed0d0a05ac6e288330dea1bdc4048a6c852b0254b4b8771220e213414a8299220a261c52e82af15fe428c1fb42af8ec22a2214ccadb15d20e4c545429580021bcc0b5800684733cac568910514ba261c1f28ac3037b428c915416ba3b218e431740958b86001c358800102d605a404a8ab7154e2aaca158ab90dca1d7c737884b095628e463081b6812b025408041b79d3a220c1f283e70d010256000800702d205ac20280bb012a213c0daca3b148228e48828a0b18c22ba4545834915d5025600388c900020b3c0da879f1a06062404a884e836b0b3c00388c925ea489c15882af217e0074427822d147606ec4b3828f220a58c47138a6c82d305a40d4c6391a0505ae05d8001000e1ecc18681699192052696e810b859a23c207fc76101e71d7c54740bb90aa001a04ad1ef2f1e36e2040c7b30525001e003888a80e302c457b40078202001c5528dc31585016e1318a3a806b20f443340218b3a002e42780711b55001e5668101080a002c39880070042213c51d806f18da2cb40628abe80430004005802100b600d400386f1109e28ec6528081012a2cb455f8b6f123236ac43588670f4e0bc413786eb138902564278405012a06f45564095880a213c05d849d012902ee59380b1166d02560858578810321146a489c72fc210ac01c869b0101001e010800100161bc482580fd109e28ec652803500b624cc433879f084a230c81a88451a925f8484c80ff000d01be52189f31472318466786651102403424e90e11b5a15e43f8405b8042213c883940a806b28044f38d168043002c01a8ad90002213c52189f31472318416784050de2016c0378021158e3954058879f035203cc32f8ac901033524bf0803f021a13440da854303ed01be3f587b3047205a468b4035859e000400586f1209618bc56c884f00b618fa010d77d109d002e44580210016090455f8dc3160d002e56680810016008401a80bb020202545604021801602040008705080a01bc5b48b2d04822d5c55f8aa32b62213c3b08ca7147629045218e91276e31b44708a0b13e609bc1c38ca300422dbc27a8a2d2a6e20f45d890331bb2256c8a9406f959a0404040800b01762b1c4278a3918c229045058a3b194a333c20280010e0a3954435838700de052455b8a870fe20d2432f866503422ae20a4ca3b194a21ac1c3826f18da290c4f987051eee00845688a3b18da32944358ca3080a06dc35c8ad280df213c51d8ca510d639541378a3918c2290c4f990e1093a31b45208a0b11c202ec545992b154e1d841a48f77255214f49af85b30b7220ac03782f72516439a005c00b111503168da80028017002c56c40218ee24aa429d853d0d6a16cc32f859d0341002e56680810016008401a8101012b213c52189f31472318451d8ca518da00043828e55093a21ac870826f012a2adc55493471e823d4c47d92a9120e14f49af85b30b7205d4c27409594763294435838704de28e46308a4313e6438424e8c6d142a0d54699932319462bfc0588af7012a5c5cad786e50fae215c0a44095948627cc51d8c6d0ee2025495482170a7614f48a586b50b72197c031806f09a229bc2938bc1193900d601a8aac804305ac1038295109e28ec51c8ca518c2031424d8020852b081c3b8884f14763294062828f012a0086b4c8020851f0a448828ade84c731b46df8002844b197c0d0400b801602045638acd109e040452189f31472318451d8ca506aa0b3c202805b10ce1e7c43580f3070e197c0d08aa5036f28ec652886b1472318452189f321c212746368a1519462b4456986e50fae49bc0a4ca2d029226042cf89af052a373a0d0c21709a2149c2928bc13085002e202808102d6002c42781a1036e)))) (q (q (q (ReplayFast.packedGroup 6 0x8600586b1012e001c0258a31000215ec0108ad300ee2b4437280ff10a2290451c88e11a96282c6958ac90b46312cb37867714d62b1454484ad010101de0058001000e17f48b490eb0c8a45c495a818b116a508c221813b005e63ac70086bf121d008600580010af6025c0038aa5009628c40108ad300c2005c568406187e20c9c4678835246a03a200bd63100c2168c5858ae1002e29d2030ca2d147621443af8ac480430b3c45a9169021d002e08080970042001c5188aa5002a002c56340218202025c0038aa5009628c40108f8f00c100860008705000e28c40258aa5012e02fc03b8021018a03041f888b500961fdc07488c5106e1124b9140c5818a2a6c5898b35169e016c70440c581fe2b3442886e509ea040c5644077818a001c0258097109e01dc51c406180c2213a062c0010e6a03063cf8e54817f2d4459b86610b46213c51d8ccf194a2644a708f1d2e8a187c29b92a8815b2ba43728adf03524b1a054caeb164e0374638409d8026030204bc4ed000d018651d910515ca2bac570805b8cc20182010c84f147628e48828d2b01ee2b9200bd1051476335a003cad91116016c1aa80070042005c0808087013a222c00a80ad109e19d451c8c611a5633048e8925d201a2602043c0af0379016e003802100b61cc400b80a9010e025cb188015109e02b451d8a390cea0844652824510ce0402054c017000e222c057884f147602a40f58100815b00540708aaf14ea4e5458e40a9851e2ab204bc24101522afa003c0210002016c3788731002e001c82580fd027e02fc05682a9018a025c08c8d03182e00bc1b780c9118609d401c8bc11d95032660680fd20961bc46818c17005e230c8ba827b10b22f0478b858f248a390a062c0fd003e031204bcad9111662dc51d8a39194a31840808ac5019200d40fa809715ed0316062904b0de230342fe9301030e340c60b802f04f6245442c40bf827e3cac010801715b202fc33a80e104762b848848aae827f222c0008007002e008402ec84f1472318402e81338faa3ffa095c0fd118640d4266887a818b17f407e801f22d245bc4619175026502fe0d18a39109e222a056c00100b6001c82586f10c9218ba02ec8c922de45a4446402191160004003805b002e01740108aa4810f02b40438ac080bb211437885e5243a017434885dd283e217c3788d9a80bb093c422812d28a630342f2921d0de201748b785dd0d7e216202dc05b111500860108100817714f41d092a880b72a9402d824881033d2400981f1042a1cfa02dcad90176005c003800100b60bbc55b80bf155e04fc5558171010102fe1778ab7080a0d54003800102562aac3af884d1476329406283ef0386060c05f40c585de2adc000800702562aac3af884d147632942028355031206d405fcaad14d2167443588671c323ea4a4c405b8176005c003805b02d605b40a6884f147628e469580bf03ca03149a78263161103160628b1c817f05b400088cf109e28ec6528f77147234ac6308a41141610141aa81c507de1ecc05f414d802e016c0b5816d029a00820f2cb2504c62cd20dec1eb158d053600b805b02d605b405d800700020534000840506aa213c51d8a41147232945058c611a563ddc0de81c5838a2cd45898b6303bf025c01a41c581e60d2459b8675058906f6379949f0edd05361b4814d126619241b48d03005e077c458416b80b602ec00b8007037a0fbc0e1818302d60ba4145823d05221d7c2ce8e1e82d70004467840506aa1c144278a3b148232946a58f77018a2c940b587710389031663680c4838b2c245488a730ebe4edc74883a5255214f429d90ba83071a440c180a32e9e059c2ca812f0729070e0c188c90bed06f6080805b002e062401041b59192062c10082c719f260da010c021158d062600388c9036a000202dc05b020104ae067812a80b7001c00080bb002e016c0b8c00707de000446781831192213c51d8ca510d6219c1c3879f08860d2c16682231e8620c40f284890e5d016e2bd812b01022c9402d8b34810304ac04084d7119210141aa8171109e28ec5208a39194a282c63088670f3e0d9c9518b3706922a4a0b8c8c906d24c741678eef12661e7c68187d502e234e2095c8c9025606f400d926b031224cc2179726837b17b42bd85971192140c2c884bf072a00fc163813683132324bd3818b2e924502095c5ed0af623241b482cf1dde0e540c48893026d033e0c188c90b2e033a02dc05b109d033e34885ed0db102ee05d888a810f033c0959205010d06d62f2916f059a19246818081105220847d19227036a1b5498b82b1003a1114c75822d04ed06d68b7839d22ea230c4148fa330ee1afc68485da83532ba43af8adc833b213474893b7148228e41cc8a0b18c20f9454a416d851608ec11e813f8ebe238c9a7410d95d22b8456e934f1c16395a054caf1150a481459640179116000400b86f1000e02ec09f80a90d1604340ce84d110aa05b20cec10d0d1600ec00080510b2e18d431c88f11a0613440ce801b02222894295419d8596077c0ae8ed10e5d063e0fd97fa827f0144378885501521a2c086813f09a205b631c86ec827f0434345803b0b2e181c63286391782340c31a88f101d6057429584d081533034054803f0c7223c468182c110421b4c41140a98de2163c05440eb84fa09ca054c85911e1) (ReplayFast.packedGroup 6 0xb6c16e8c4b27462b1c5448dfd2a6e01b447d847102ef20f486f416ba63629ca082c021009604145668851004228c4569805b1591052653f805b14e902763ec9537013901ee0008339015e02b4010814900f61aba0a4c021027228c2082c4ed004102b656898410042012c7f78e9080430404010802b80562b02010c021158501760ce8000808323d40bc8f2c80570e3c6e0402182022b640208ac100421c14015816b00ba00544278a3b147231b46528c61015a3ffc563910f10ce21ac2d983970a7a4aa43ee818680bb01740104053909e333c0a6402b8056065c000402b800200840208ac1109a28ec51c8ca518c201e40d18ac902922154563910f0b3634ec02986f3020a1ecc015802903124b54a2a81719072149c95941058002340c0b880010de6041441c802f05a6078c79940538b363d6c0298ad3034a13c43ef817682930104560884d1472068c56488c918c228ec652802109ae15ec0a48ac7221e3d6c69d81a505ae0d9a0d2c88320de13c456941a38002010403c884d14723184010964d0faa2b443eb8ad3033b1bcc3d98199886a549a0b5c16b109d01060008041032f008406a8182830f0e5c47792a90f063d320c1ca890ec22b4207fc0011cfa1064898405981fe2c4c3b58a9a808300040208059109a29046a58a3b194a170c56080210e0a03540b586b102d2006c563910f10d6219c2ce839703061e7c0c38e85263614f49548bb1033a425c4ce89bd16262a6c33c8350830f23242f6859725ba0d2c28182c72731060e382877125563a120b4c0af02734c6c56340418002213451c8ac10b860104358805918c229045058d4b004203540b48ad115122b141f2813914d6061c56986390305061e3eb87d9036d060e0008d030b86060c01790c108d612645c690ef0faa527c2558e9d027a1a0209cc139033a2b4a0c1c7bd02e5041601686f30f7a147ca2a404195a20004020805900422b0406a884d148627cc51c8c611482238420283e5158a060c53581050de6061c3d981730052062439681bb15122b347f6849d21c209ac7484189ab6e31d424c41879a0605cc0fb41838002010402c802115820ce408286f30f6605cc0fb8029010a5d44a6e92b30a4e5152082c84d147231841f28a3b194a2b34887810482e7000401686f30a3e51540b8c00d1b264b52020cad1000201640108ac1109a0efc06a801b147231845208a0b07ca05c40fb811900822b34082d1ff273e2e540b98ad28083000401480d5148627cc51c8c61147631b452086f30f660824394966308d612242e281bb03b63404292804100fe0414aed941f151200fca4f8acd158e568416382b3093a43842d98235172a20ac417859f21f640940d241718926164c104973909fd0166426802100b205ac0b6c0010c9245bc01681e31a0617fc9598c230b7e18ca0b5cccf080a053656680f5817e22aa02cc85515a200845608001018a0164202870501aa29ac5628acd109a28e463083e5148223848ff939f172a23ec49e89591512004c86381ef01ea0e5c9db40f5817e073c89d40c580020ce42f586ae80b3000424a91310c760b5c319402182022b3c56c8ad100421b743ac884d1476290451c89fb194a282c630826d21ba2b045648053221e3c9a011c001066e0efc98e805911e100865678ad10202008456087591a2a2b0a010cacf15b22b4401080c515822b1c3588759109a28ecbd9835f057a3fbc51c8a411a96008c09c8a6b027e1d6436e8ac508f6356c54481bf24ca03d48a1413f800223247f783370a1104ee05f886b032e47f209cc00111920ce4284402380021a147f788c90bda165c06786d9021e10e42844021880a2b3c56c8ad1109e28e46308a41141628ec65289fb018a1b743ac826d0042008a087c79f1fde527c41240f5aa5626ea011c0bf109a290c4f98a3918c229045058a3b194a31b45748adf15ca2b9ca028867273e4edc7628023093a23ea062c10115b2031442a80f51581040e7fa800081ef0004322974281eb2b441af8ace818b04040628ac115b2527412d8a3b147231845208a0b159e2b44064cca5301e0082062c207018a032468a800131da08dc567875916d22d3c8858a7c818b2b0406280f5159e2b641af8ad081eb000407b98ed0c7603d207bcad901ee2b3a010c021159903de4268a3b194a603c51c8c611482282c566802115a103a600080890c7e18ec2c040e1af7a1ada06ec0bf16c222ac5a640c995d22bc41348ae6818b2bfc57e8adb160e2bec3ac8de71476290451c8ca514163184c078020817f0bb400040b1875e3e02056c3e724e102a65868032812f2b240588ac6810309344784077952a5382029c67f07ce2212000c053000101a6570967b15ba091c2604061a21e0d6a010cca5221e47fc13340018002222a00bc7f311660f442cb80691b0e461a000c0010201002e2f39131092a04e4282859307350006000884f067e28ea003cd031f1a00ba000c88b0202002c00382c90016025c0038aa514620084000801715a200545638a6b261a2a2200bcad11462005400b806101fe214451d8a411472290c5168a0b1a560b645648ac7158a06645444061831622d42cb86072f4e43ac9698693256e508cb76401780962b4a000c0210016025c0038aa5009628c4000861300c258c403b80a9002e0a340564077859e42fc1a187492845)) (q (ReplayFast.packedGroup 6 0x47a498c8d02822b02340ff80390f760d0475140ab8002036c8258c21036e00bc04582e305ca230c95997510002230c959824f036e412c017808b025e576c055803b007204cc09540dba09606dc08b40d98592083a04cc001045e0642049cfef13f632944348ee501260e3c5798afd15ea1b7c6dd409395ce1b7c08a404595e61d9457e402591be0094482402b95ba2b7c92c8ae6804b00ac0608025004207f40228771002e1cc40498015037a61e44288a3b147231b48bb8211011e2c2cc4c8b32811f2c24596808f1639024e00b8021035261e401281fd008a1dc44268a3915b20084398808384222b22012c021002e00943cf832500e700047c188450fd61be49de8d49081a151c957803f00fe280a012c0450042009400b807330f22b1c2ce884d147631b44e9406f965a01bc59040738fd61be41678d49285214fcc2c40258002008400b80250f3e08bc192402580421fac00b80250002211437c80830f2e02641538616804b1be416780251a92057429f8598808b024c00b804530f2213451d8021194a036c0b3800100e600840498045002e61e44268a3b194a036c3f586f90f2a1e5c21a9145271a4acc15387572bda23c41b9824b23660c6cc37834680e70004010801701b21fac37c884502ae33fc039952682af00040ab802081b728c40ec832110cd03660498045004228c406d885502c5011604980211462005c1fe80d9008a04c40b3c6391f0504c63f586f90f2a1e5c8a2928f21ee0b2c1b886d302b9036600087eb0df2211422d8547277a1034a7792b3111e507c40a85dd02ce576c06c86d10261024e04981990f3e005c19241998002066400b8021036a024cc3c87eb0df21e543cb84350a3e4e349598c210636018c5638d411591024e0008199002e00840da8337059e14fc61081bd0f72071400e8c8727fa43dc605852701250716000884f059e10145188eeb012d06f63f5843c836b1fac0d4826100021be431d8797086a4e349598c2301161394b1a41a980021fac37c822f086d066606d802082af1be40cc40db800221143f586f91f8e151c04c40b583ba024a00bc021016a165c06d815700961fcc4598017069607b4413415781b606a40ab4197a37e3e7a0abc0010042065c187815701b602d4088884f147606f4c4d904d08d6093c0da41bd81b600840cb80b502224b0c0dcc8f1036f000437895fa836b00540d9c84f147631b465285b32be506a63cf81a2834b00042cb860704360cf400c98fd0a0a153c0f94197832e1e7c06d81a386f63e7a0cbc00101b600842a081971859060600085970c0e0cf400c909327fa10a425e81a330de06020cbc0db016a165c01087310ee23d642a2815d0596213c51d8a39194a23c4108987a82af000406d80b50b2e008407e85f924424acc0ab81a5032e06a400d83470366124497381f2835300048b78283050a4e1a0cbc001004202d406d8157034a03f47f785970bf248849598f2b032e006c1a38f3b0c2206a44118745107106a600085970bf2488495981a922dd065e2cb81b510461f540cb41b5800202242cb85f924424acc93a916e835309f413d8352834b19247c1811082af000401080b50b2e17e491092b302ae21546298fff0faa45bc0ee82cb104609e4a3f891f236258d20d1cc0d29aa00fa0cec0010b2e17e491092b3033a58d48b7927528fe05720cec0010df24acc0fc81d30372092c8b741979a722b6206dc0b500420b2406d418980021bc4afd91d911cd036e01080b50bc2213c51d8a39194a318406d97af00021bc4afd88c906961f547ff88f081b7008405a884f1476329406d8904825b000477788dd3011036e46487eb2f5e0d2a05ac001004202d40258e550f3e12d47f740b5804202d40968189109e28ec51c8c6d194a3184433879f008a4134235955702863f52022c84f14763294433879f147231840228a4511ca3cac0ec80212c2e1fac4108545056a3f547fd80da831302d40109261070104b605a8f2b004203f4096884f147628e46528c61008a06247f79339160e036c4424189816a04b44278a3918c23cac4d2854482c7213c51c8c61008a28ec65281d9004206240b18b068313213c51c8c61147632940108fd501b6058e1909338808b0114578412d804203f405a8ea71eb20b9c32f8fef149631847ea820c816b101405a812d109e025e56c8097159904b600080b500420efc42284c31eb24b0c3789133054204b48ec87531a0a363c6108673101a204415240b58002008407e8163077e213c5218a3918c234ac5608ac914d627cc52088e11476329420284d70e622b645668acf0286603cb26920f221e40346fd8bb10fba33742b2893f12b62b4c2e682bf016e02d454487672115058e00080fd108a0cb47ac85e709420b9c0b186db1fde17042a68a5108d6308c4fe81bb0e362b3a0bcc00125d2219c435879f070e230c7e0417780020cf42cb860721260064282845d31fa45bc6c4402182020084015c02b158504165668ac924fa2b12056d4790001008600080ad01aa060c010407b877e0002010cad102f20084082807b015a012c518816d10a228ec51c8c6d194a2b045358ac715a62b142ce85b30b6a1b94236806d125a05dc1e7417980020084082807b015a03540258a310af613b400a88511476290451c8c6d194a282c6958ac114d62b4c3728a2d1592) (ReplayFast.packedGroup 6 0x45c18f8165059e2114066803b02ce0584a0f8155250e2f1c62085d525e254c410e966480770004167803b0b4e5244a2d95252baa08743bb40cd86ea197c7ac84c31fde04fc0b3869b2446392c03187d5019a339a0b3cc0d217904fe7ac8fef00761fd42c686970a8e208c911830500c60f22034c00d002e0c7c034813e80d72dbc58d806b17dd028e42280a31bb661dc6068d98827f04fc08041659a9e000209fc001022e0b3c04f82bb027d056e32f8e4a827f000404f979e811f1234826402b801a1cc4015884b147628e4652910f00062c7458481df011d0436001804981ea2c82006c00d0091042600085f1200211cc0449519106a4acc8b7845d0bb20b2c5b5865f0d221b0435f810f271d012608080490002005c07d8b7f063e078432695fb01ef157c1bc831c80930dec56882c3159d008e5468407152d00360808001002e0124006802301ee3fc456c80af077e0a5c02c8103909628e4695931b164a2c749a78b0881ef000401180491192005c18f8ff115b2062c064c10b01924df2030c687047d008e000800d009203540118ad915a22b3c3ac8061263a1e7c63f40618eb204344258a3b148228e46528a0b18c20182076c00118425d0cc0495cf05625032006c0010092232400b831f001a3fc456c83bf0be2062c00f80cb81da028c10082c7088e0326222838718420f6440540c595460ccc542400d8002012400b831f01aa008c56c800d018a63b4015884b1476290451c8ca5141631848878ad106b62b3a062c2cf1192165c77780cf263a043c3ea8d3907b21832006c001059e040c07b822b323e00343228f6680d3000485f822100d205942018c210b2a35e2011c00101aa012442a8023027e000406a98ed18fd01a600088cb04410126000804900d21c1400b8ff1077e01644258a3b194a2b3452189f315b202bc2028ac1147231848ff910f15a20f949cf90e7081e0312034c001002e2b647f883bf00b2212c51c8c6115a229045058a3b1582032456740498002012410380d501962b6400083bf31da212c0348acc8197032c5604069800202fc51c8c6115a24e7c2028017015e0efcc76806907ca47fc47d8971066903a666780f4818b28ec51c8c61194a443c8ff80c30cde056a024c001080a005c0248ff1015e0efc02c884b15b22b3421680010092005c7f883bf00b2212c51d831f194a0314560910f01d21c1451c8c61015e10148ff80c30cbe19bc084886702b61e9c569415b90ce061c43541098002005c7f8831f0f661bcc0b981f718425e3404281db2cc662140d140e98002012400b8ff1077e01644258a3918c229045058a3b158203a45a78b4d01922d5a074c0010092005c7f883bf00b2212c51d831f194a031451c8c61015e2b042028ad90186197c48281090faa03a4419816f28d6147c0178f83059a0ea2084cacf0362220a074c0e90212003426785e301465ebc1284109834604240b740c58002007c06285eb2a3251ac0ad863b1cb64c4c0178905293e27d2024c0011582035406580af077e0124c76884b1476329498d8ac70002005c18f81670bd60224a8c883724aa396c4828867293e27d43cf85c48197000420e8ad91476290451c8a0b18c22b34652910f23fe2b44567939f08b10126566800101aa0efcc76884b147632944828001009203541df98ed109628ec6528ad9002e0c7c06581b303a6383c8d941b3800220d441981b332420d947c194548367000428f852730de5752065c00101aa0efcc76884b147628e46308ca5015e012456084050186197c33781b301961f5456787a31105032e0008701001a03a40b784cf0a3e17642f18c21019663420d9c001034613441b2812f10d63e0c1c39455106e1bfcc3a41a38a4e4c3c444416f89a204bc7f041098dfe4cc444440c39472318406140e9807a1a5c29284d106ca04bc7c194cc8093000406a8ac1002e0c7c074841d15b228ec51c8ca518c2012400e810902de20d47e381a30faa2b3c4408883159a06c633787a2834700049598527106e0b3c7ee89f5173208c20b7c0010c762002024c5e70091059e00088010a9a5462090c58d0fde208a05ec82f05ba0b6cc3190130b6602f423a893b1e95012600082cf063e2b6402488010c76164c248855109f6208c2e087d509f20e1c090897680930124000411580020cdc6aa402582de0002010c001011a045c08a9163260e076c0d88d030f8e1e3200bc1010042009400b80ab9caa00043cf8541096a22cc3594017909e28ec6528867000200840128167002e02ac3cf8541209a11ac0d982f30029005e05581a30002009400b8021036e02ac378879f0a820666478819783b24b84489415d800231bc0f08b73091e022c0ae41679caa00040108025209606dc00b80ab0f3e15048b781d9122505769598196824f166c09340c180020ce42fe86ae81570304055413396121dac54840ab8002008400b802501564c1c08a8133022e06e4378872723ee00ec01c815d2b4e07fc32b884f0faa28e46308ffe82c72a8c3b58b1a8267000400b80ab004200949838115109e101409940ab8002008400b8025209630840db802f01160b8c08a884f147628e46528c612f5e02aa08ac001022e1bc442088b502290576000811702571bc4095415787b24182099c09700021bc4983811702571ccc22f411780021bc42a0816f03c2))) (q (q (ReplayFast.packedGroup 6 0x5c03c406b98da329409d402182020004006806b195e5ab41d680af00f661e40108eeb158e4c6c085406b8202000400683ad0672088403f96ad013e2b1c05782e100420654c7680990b3a026c7f7890500d60c8c525409b8002167400683ad05c215140de83230f3e292c4334099800200341d682cf0842027c05796ad0672088403f802131da30340b2819505f2219c5288a5513b227cc04c806b01360f34aa98b111cd235d204dc00105c2151c051986f1181026600082cf05c25fd429f97508043212c51d8ccf194a31b420289050042024e98d810d165901fe00082cf075a32641f888b52cd50086000800d075a085c00b8ba122ee0f641128d4c802f00041d682e10399003600b8021001a03ea018c8ad0001003600b802116fe00040188473002e0c7c0f0864d001a28c46928101182e2e143cf931908d60e1c563886f14a2273410540318042005c5bf800d009600c4080807d9fde5e7c080403180020404006804b02ee3fbc11b886714a2292c52a89cd13b226344f980310e6249840068a31002a050c3108ac9201e051c566809b158d00c63638100804b2c943ac8b228043005c0128ff102020004012807d158e0efc0068031015e28c40108059263501f60008031001a005c18f84b90d5e030403e40318062040203ac04b00e500c60008025001a0efcc3c884b1476329416f8904804b000403a8031004a0352018c001159e0034518810100622b1c02588b5059e3fbc4828c7f14a21d644e68ad123fa06443f98063060a152c2c040758002027c006804b01b2035408098ed00e73fbc63f40318002005c01880b901a900c60068099001a005c18f804b116a3b4c5688101159e1d647f78001059e007c6fb8031070e06ec41a833b04563644c8f40318002007c9ac8df680572a441998a72804b1bc4012401f9f12212a006c001002e0c7c006801f16fe03ec01581b703c203da015c001002e007c0068f2b15b200c40398b7f01f6040403a8069297a0c7cc41802b109628ec652809302621be43cf8f8310d202141c387eb310a029a03ac001200217f40448835256645bc2e08b6b08ba0e1c9908d9880e7000400b8b7f01f601a4080831f0be2107c09a8109256635540498a5d1faa197c05040698002617c0c08f83034900c60008017003e040456c8f2b16fe00340ec803100d2050c3568fd50a8229743cf94e080d30004018801716fe040407d831f108a01a46aa854118de078497492b30f3e11742af831d0146178c1c3865f1a6d01a603487d50fd63fbc69c4069800221142a3840d256661bc03483452b4501a60348827103e0b2c03981f280d306b42cc40318002005c5bf810101f60c7c930821b0032050c0c793fd31fa3f5412b8a5d194a219cb0b879f1009007e000800d002e0c7c0348ff100ea007c01881b700fe1fd4a74800103164724017817d010a398203fc8c900fe16543e3881e80ff000497481b723925d4477a88352a2900c60008031002e01a47f883bf003e0a5c0c588c915b20404057831f30f200ac064401f800201a400b8ff1077e007c56c8101001a0c7c03a8031080a2b3403f834d039602d44259879036e4ba4681802f209a3674246986f1f8203bc4a39344816b025c080407f8002005c18f807f036e4ba406d904b02f230840178a4b1f82061463088c307b60f643d7407f880a61e44258a3b01d232940da890480d300040068017063e0b3c03488c900fe02d400e8313104e20a42a880ec816b0004096931d0aa2308203fc00111920b3c1109727184101a6006811700d20404567807f120a219c3cf81bc80ff294466783c080d701ac5b040698002003408b8031002e0c7c26b83bf15b20404566806905d602d43f5807e816b005c5668101158e2b3c7f7890514a229544e689f315822b4c53586df017a4f7c564407f80020b3c29f8c21019601fc25e819b0cae08748d9407f80020b3c29f8c210df2059408b80b50e9a4394279821d10460c7403f8f82816b000461080b52365032e00082cf0a7e308437c8117190e063cc7e842921ee00fc017817b1a26032c25e8797093e205c28240cb8a06205c40240c38fa20002034c00102ca0b3c08b822f016e3fbc0348c2110023d9c26380b3106a12f41d5848710261d4c27f885b043a0a1c853831c80d3164c41187d5246e18ea018c001002e0c7c0188ff115b20efc00f810100d223240c585f1019501a600080170062003418f806925d204aa034c001002e00c456681011fe20efc006831f00ea02bc56c8845080a61e44258a3b018603a4652865f120a1fac0b8816e806300040068017063e045c1678069006223242f0801d062608cc41388290fd60c14a2140318002005c0348101001a045c567831f02ca0b3c018801d0576321c0c782330376033406f8ac702aa00fc0ac954b2a4204fa0acd41f250e2fea0aacd490db65b5a09fc0df06ea552c44784c929de488c0af8f9a819b000409f80cd0612367c0b081551a1904fe0008845019a20dc95983091a92132401f85e31db2056468640cd800208bc16788451002414c3a1883880771fd42c58822806300040348101001a045c5678ad9059e21142618f5900623fbc01d88372566339c6a48d050faa3b640ad837502aa2f1c68685d5070e1214435886d14a6141c28d8a19180e48dc5a8403b8002005c56384c30202) (ReplayFast.packedGroup 6 0x5a0c5618ac50fb20544497401180020b8410b801081370004010800d05c200940328b7f109a29144728a3918c228ec65281d90136332444187d5014256bc4b696bf1eea4cdc7a98ad281431ecc379830681372dfc4268a4313e628e46308a3b194a2b0c1f083e3268e2b3472a90e1276e23ec1378409081e23ba032c001067a078432680ac805300040068021004a019430385970136086c0c180288137000410d86f1036e31948ec92eb005e0214171800f01361facabf409b80021bc48ec92eb036e55fc04cc0010f661bcc8f5834f2c31021e5488761164900a60008029004a086c0108b7f09720176057809b109900a656c8001001a00940328087031201e42cb86b1043600845bf84b9015e0b8404c884f147628e45228ac7194a3184472909b268e028c44187d500ba18e40148d030dea1bdc411880f01d60b44151829f07090266000800d004a019404385970d62086c0108b7f097202bc170884d147628e45228ca518c2239456380a1268e028c04c888281470f841f18ac9008334ec02081268143008456140998faa18e46818823056a03ac20883870d89021e00086850c721fa441991d92bf600ba032c001001a0084012806504362dfc25c808681232a5c3b08b4e80cb00040ec821b05c201943d986f30126085c79c830730de2984a4f40658002076410d80290dea1bdc113880f0c9655fc34f92ea805300048ec95fb25d600bc083808505c655fa012c10115b2000404c8021004a0244c3c8b7f109a28e46308a41141628ec6528029015e003403293b71d2224141c3879f04de028437c87eb103233141ec957524ba028c98d8b1c814721140a540a1815e028498d8b2281430084057931b15ea027e59290cb01410196000987900422dfc4268a3b194a003403293b6813300040108025012261e45bf884d14763294014800d011217f400082e122de24141da947f24ea0934aca8ecb06ae1054233982a812300a4012809915b200845bf809f0122395204fc02116fe527412d8a3b148228e44d58a0b18c22b3c0108b7f276e09bc56190cb0746099c5684099805200940108b7f109e28ec652809910ce24143cf8110813300045bf884f14763294006949d2be201964828387042e0192048c79f02223fba040ca910ece2c8a032c081200500a60128021015e0764014987900ca026463f931b0f3e3fbc0488b2c81330004012802900422dfc0ec800d05c237041c39387271a0df47658ec12aea5c6a032c025005261e40108099109628ec5208a4313f631b465288e113e601945bf809f2585019601080af16c22a8c583869500c90266000800d004a00a4c3c8089109628ec65280010c7e18ec482802f042e192a014c02915b101965ab8065165a0e448e293b7268e063447788eb137a182c38981bf301900a601081d9004a02645bf8029065602bca4e813881430e8c133402980422dfc26b80290e6249844278a3b147226446308d2b159a031c564402980422dfc057800d04b628ec51c8a43194a318469589f3005209740c9829d10fe2b345648867159e10b42d191c50b8d00a600080892a32124448292eb0736570c014812f2296079a04cc02103b200945bf832b00e32dfca4e92c300d3003404980948047008c549405f80e22bea012c1010132017c01298830141009602f8099014200042cb8607003214142358069001a0b848008025041631b451d869c8143000400682e1200205a204dca3b00ff000c563405f8002026419e80af001a0b8402f807f16c22c6c3b295f126360e1c8e18b2c80ff017cc41805f013201fc01081d9015e31fc039931b0f3e0246048809a80ff000419e800d05c2470c1c398832be1017e04c8ad90002008411484d7014201fc2ce8acf0eb2090c9308acd0cca017c7f794e1216e2b4c4eb8a5d0a1e0ca4564405f8ee219940d5805f15850286057931b00fd026608080990142620c05140a781f22c8a051c00d00e60004bfa88f08143000404c833d003263f447840998042026456c807d80fa027e006809331060252049c001042e024a04ac001109628e4630800d042e0b849b7900320b633141ec8ccb0802220c26881610faa025200fd883003d026ec76884b147628e46308a411416329457a8b2316122c841b08b25238a483c86c8f7526e63c9cbde820281332b64000833d003263f401081d9001a0b841aa807f00f61b1c930818f27fa0964765838710d62944525814313b231845648acd110a40342cd8d3b23a2101c4c0407b8002003410b80930002003410b82e100f6400c82d8cc51996100426881610f2202563c985270f16030c0bf409384aa452c38092eb0f6e136a03fc001004208a4563407b800200341c392eb0b26003410b87b70a3e207c26887d50cbe25da010c001001a32bc080800100420ce40068d1d05c20eb418b86cf30de12345d196ad080a02bc3e3807b209a016403f809303162324ba4844107de08040818ad88127212c51d8ccf012501fe0008021001a0eb41708ba300f60ce468e83170d9e61bc24687c7209a00b418a8f912d5a02bc28d883908d2128c03c8017098a1d7401f8289012a003403c801700b21c14202884b148228e45058c6100fe57c456c80bf148627cc51c8c611482282c51d8ca518da00341aa83b1093a4384b9681a680ff1014006835515222cb45928349164e)) (q (ReplayFast.packedGroup 6 0x57c47428a3b07460e846368ca5132247f4433853d004e23644dc892b241a11340544005809600147f7808d00b90016046801d015e1dc4103800d00820254008884b147629045058991194a31b451c800d06aa010c00a91fd10d602240b59347074216cc43380670a7a3014954802711b2001437491e7137224ac0198563009d02be2e18771011a00741038011015e562c51d8a4118da32944c88a0b00821674435886704de000c03591fd04164d1c033853d25521e3c479835d23ce1c2c23a819f133e157439e8ad0808300445398af5165a2c8c0208b24809f144c02740af801a023404ac093012a2b62046c073003a2b1c202884b14723184042806b909628ec652806b10cd021600680c7042e068406f865f02ad01fe1f6825302dd01ae2ce800d06aa212caf88e85147609bc29e806a803b007463f405d802203ec748401d9fde012c00e4041866209a200ecfef0f3e0044020801d00fe03ea021c84b148228e45058c611a56021200ec011003a03ea020c0411fde1dc4103884d148228e45058c611a56010c03f8089010a017456c4089966a08445b44085802200341aa8b0714de2bf457b8aff22f24dcc0a2407f9fde003408680d302c205dc03c817a80cb3cc407240439fde01043cf801d15a200347f7884d148627cc4908a41141604342d7820700222b0c02e8b61150a1eb43d586dd276e0e8c0c688f31216010c8b78b56808726f40ba8a3d00863d2c35e829b024901761348ace803b00340868011019a031c04d82cf01a604ac0bb8185030647ac245851d08d2081425d801d046101067f78021801a04341dd401f8c7618fc08180bd005d006606688388023040400680cd00320194008804b004201044598327215e20cc02e8059003d01760c891d91a0603cc0428169025e03ba00fc011001a010400f8021019a00640328b7f00ba28c2020c00d00220084066801900ca2dfc51880af109e28ec03f8041001a033400c806500220224082808d1262412c9c98102820b0064010800d0022012c066806516fe01044278a3115a6041459a805b169d041600c84b9001a0334032802100222dfc020884f147234ac0828a30808300840068011019a00640328b7f0156003400c8011019a062c010806516fe28c4057804103d6021a000c11d0001065645180008323084c000418f8d1a00020c5c8b70001062639d8000830f132c000418589ee00020c1c4f900010606275800082ff0754000417b861600020bccd1b000102de05b800082ef142c00040b3816600020b9c3410001034e069800082e30db4000416f9ad600020b4c2e30001059e27e800082cb34fc00041619d9200020afd22d0001056e30a800082b30d3c0004155883200020a8c5cb0001052e64c8000828f2dcc00040bfac6a0002021c0bf0085050e65b8000827f4c1c0004139a006000209ac22f000104c62a0800082572004000405580aa000208bc5d30001044665d8000821b5fd4000410baafe0002084d7130001040eae1800081f30d4c00040f7817e5262079d2eb000103c6976800081df469c00040ed945e0002075cf37000103a6687800081cb3434000408b81160002044c08900010216042800081bf2e8400040d98636000206ac31700010336170800081970ed400040c9876e0002063c3ad000103061888000817b078c00040b983b6000205ac1e10001026e19b8000808300040088a31001a006417088b702d100660808011001a0064857804b004201045bf8fef1355010600080110096003400c801f215e28c4057833d02ee63b4000800d05c2212c98d8a3b16464d6c593401f80020c9c45982e1011245bca3f971324ea2fdc44a8cb8803304040008021001a00440258a3110fa0b847f78041013624c400f891910ce5e7c72a8a4b063e2dfc0a1898d0c0a006431098fd01e22be47b292eb007e1624a4787770432039200fc01100963fbc010801f16fe395200fc0010042003417082290c120e1c00f409b808200440258fef24c25e7a020c01100961b1a014c07901450046080801115b1009600081d905c21bcc10b91eb060e0d5c447879109a100460008029001a0b840128065004202bc0088059036e010405a8b7f109e28ec03f88f080830004012800d05c20194014801100b21bc40db8021032e1e7c3e38d1d063e3952008c025015e0044020809b027202d600086f12bf645ba04dc001004a010437895fb0052003417080650042065c3cf87c71a3a0c7c74840418002004400682e1004a0194010809b16fe213451c8c6102d2010403c80ad1b0a5a0a056c00105c21bcc0688cbb03a9010600080892a3245bc24b974080230004014800d05c20094032802100221bc4afd819900021ecc68183b7020e021417191a680230004014800d05c200940328021015e004404d86b110aa212c51c8c6100f22b0c0518ad3008249bc56840a39d160002050cb350142166c8e84041909628ec5208a0b194a28e41f180a101e60cbc02040a198c22cd45928b630b3633047a987a910e101061f183e1109628ec52288e51482282c6528a3901424d1c0208b0b31ee2cdc74e87d90d0102865848b1d31de55e469040118002003401482e1004a01940108b7f109a28e4630809b0022220c3ea975b0de61c7447840118d622dfc4268a3918c2290450585c3001a0f64568801115a6) (q (ReplayFast.packedGroup 6 0x5e01a8017164d01860348af48063016c018403583ea00d202dc05b080a00a40348ac680b7002c0028029004e21340358b6f001a017c030805b167901ae002800b080a00a44268ccf01ea01860db916f1599017e066824e805300a456c4031800a017c00540298052002c002802700be001400680cd049e213451c8c61147632945618ad3009a2b2478d8ac7268e34ec018405f802200340668071209606dc1a380f3005e022c06a4029801600140dc800b000a00a400680cd049e101404b884c8053002c06d8004804f2b64002800b001a009c0148a0102f21fac1538209013214cc32b4029800a21340058027002228e4630800d00520d1c016916f00c1017602f8af4806f03240458180805305743cf8130804f0014005800d004b033408a86f114021ecc3f582a704120a043ca86571f162e340eb401790d6219c05d820a8017005c0058025004e2b644268a3b0b5e28e46958c61194a2b0c0508ad3109a28e4630804d147632949a38a4114161b9493790dd07c600c2013c025000a00a400640258016005c4268005004a009c56c403191f620f47484027909a28e46308a3b194a2b0c9a38ad3009a2b4451c8c611482282c03b8a3a804b28ec6528c6d00220034066802510d60e1c70b8180804b1ecc37991eb02f2085c0208025111e13442a180f280172b1c0058031002e0014008800d00e20d1c0168ad9109a28e4630968322de213451c8c61023600dc013955c806f004408d819300ba3c3c4b64027909a28e4630806b1486003452288e513e629045058a3b142a32941aa8f41004e2cc45a8896d1e3619f43728de529a2538401b88db0f5225544dc983080d7004453e8a7f14ea573453c400b8062005c4268a4313e624845208a0b147632940028011001a2b1c038807500360d1c016916f001601cc035402d805a02f40784075802e215456c807395862b345688011109a290c52288e513e628e46308a3b194a29ac013cf4102ea3cb40134071816a063c0718d030116040a035cb69150a2a8c5b78b57160e2c6c9d0809c80bb29f453f885714f100c6002800d02f2017456380050f6605e400b884d14723184008800d068e0344088803100c22b62032c387276d00c62f2803102a101860068123159900c601880bd22dd005e0328061001a10140028069002e00a2034c84d14763294636800d06aa1674435931b1d22082c7d480678a7a03da027cccf009d006603c801902aa007a030c06100cb2b64568800d000a03ac202884d147231845208a0b06aa06ba030cac7000a01940b6806080cb0034075805c80c321340068405199e005c0a68ad880bb01e405640558b3a3ea2026c3e108f1010647880cb019a085c77088f0800b0014080401d80820032002c0750009004e00697af0501001600280131fde0172002c0050ee2004c026801d158d0136034854480931be43f5876e80871be4006801106320d1c03540058026008400680cd000a00ac3b8873100221514ac580831471008600680210085004e4258a3b194a004c482404781be10a4bf040138ee2004c4258a3918c22b1c00e80848027004c039403b801a031c00880cd02560b3c09a803b01665f84464806506fd004e006800500221be43f580131fe20b5c38e81870d465f840bb808b060500ae37c884502e205fa009c0b703510016009804b0009004e0098005800a00447f88fef000a26aa013c40f01c1004e3b880050022009c009802b002a011c425801d147628e45398b23164a2a4458e97b301ad011e0088005165a2a8c5b08b69150a031459e95e51a8245f436e847d08ea01b40338a3b148228e40e389fb11c2282c6958717251649dc61d818d172900ae0068217009a0124002801106ee096c51d89fb148627cc51c8d2b1482282c4708ca518da009c009802b165a2a8c5b08b69150a2d5c5838b3d2aae35049a386dd09625a9cbe0949708ea011c9464049801a00440138013000a1014063807f034201847f8809704b5004e0138771000a0044009837704b628ec5208a391416318402489ab276e09bc00e8af5165a027c5914049801a085c024804d91e2032c12681388093004c002801106ee096c51d8a4313e632942e1802700562cb45518b6116d22a145ab8b072fb21b747e681752f824d1c02686bd06ba156489c402b800a01c2009c005014a003406380050ee2009c202801700920504464807f0022033451d8a411472290c6528a0b18c22484433886b0f3e09bc00980cf0b2e17b4a4f803f021e1b642a48c3d08720152009c0050ee2009c2028049002200740b5829300562cb45918b2515222c2409e917900262fc47934049909600746678049165901ae3db81168087033431d821701e6010c09c4027804e0014008834706ee003406689ab276e1e7c1c3818525c63b2c021d38d01f1010631d821701e6047c09c4027802200140068ff100fe031c066802700f23f14019949f007e26ac3cf86a3017e06240768177271a02c43cc85692ad500ce063815b07de0702013c005002200347f8825b199e10141aa801713564edc3cf803301ba1eac07b8119004e00447f8825b199e01040068355135603743d580f714862484021804f81ea2b62021ca7904fe2c3a020caa301ea2a5a019c1c30525009e1cd802d0a8615349778166800b0014363401d8b3a00341aa884b00d6) (ReplayFast.packedGroup 6 0x222c080800f0012001c0088ff101560054002800902c600447f88019000e003c00180170016213c51c8c6114763294009800d019a093c0008ac3070e2b4c9a38869009a1ea40938ac8802f00440048ff1000e003c001884f1476329400a81b70de25ebc0cb4003802a006400880091fe2001c007800d06aa10144278a3b18da329400b80290b3a000c8fe88670b6621ac03680668033004c00481330009005e006800f000e00947c780c7080a004c00a813f036e006c0858107101e340c04781f6802b001c00680171f1e005200bc017001e001c37891d9001a03cc00980090022000200ac00f000e06dc37891d9005e04642028019003617840098015002200247f8800d06aa213c51d8c6d194a2b1c00f85b2803700440048ff10026001c00787311caa213c3cf8a3b00de413463682708033003c00381b70de2476401780130022002400d800d019a093c014810705d6011a00bc00f0012001c00680250065004e0078009000e004400680cd209600dc07980d500620d1a007c009000e0044006800f1f1e012c1bb92c2801f003c00480111fe24b0a007c009000a2b64c3c800700223d64007808100260ddc005884f0046290c02e876713e6554c1c6401380120014007808100222b642028ff10016213c0298012801f00240038ad90022003400e8ff10092014c20281d900850026006800901d6001c098879f002203ec72a4009801a001c0048f8f0022012c0074009802e008400c80170022001c00480050a8a03ecc5b8a3b18da00ac7ac8045014e009c787800b03d100ae3b880070e620044c5b8a39042203ec5618ac714ea3c3c0058acc8033006400b80218022003a00cc017001a1514020807d03b201ea00bc0173106001200bc00d000e002456380c7080a03340968017003224145258ad9029e2b3200cc59d001a03341aa854500a62b340a786651392292c4f686b71ed247f443582f510cd005e00680070136002417c886714963184042800d018e004406680e901aa0f4c0ca401394763294009800680130014004801700320114010802706624b0a013c005002229ec3b28a708043001c00680cd0056008200cc0170012004407d92c3001200442a2801915863c3c5354021802200240038731000a1dc42a298b714720844567876516150066003819d1599005e00480110042003e07d92c2801300ec003c005001a0024007828b0ec21d7c0e4823d00e2001c148400f801a003c00880170096006401380011d1e62da013c017003200440068ff10012033401b81811d1e213a00cc00f000a012c02c800d0012004406680c702960fc427688b502de00641e980d902d2042422b8f15058e5c7c7948c5c80330044006857b1e6200d200bc00f1462005c2ce8009001a03ac00880fb019a00f2003c00f14621674004800d01d6004407d80b5019a001c98480d8802f00340048071158d003e080800f003200243828005002200e41bb8059213600b40198027109e370451d8a39074631b46528c61002d009e01380048067004400686f302b21ecc8ec8f3901e600bc1a38164805b003c0028039003201640088377001200fc0068005010e016400480cd109e28ec6368ca510d6219c1c3879f005a00cc008800d019a018c1e985b9032a11ac0af403f801a033437981590f66085c04980410146476479c91eb03b2475401782d1060e030c7d1817c807b62dc6d58a3b00c632947078180800f003406580c9000d00e60088019001202d4007800d019a62dc51d8c6d194a2b1c435838701b2337c0af4027995a2da200fc86b00ce219a007c0090032003c002800d01d6021c02c8027080a0d544278a3b18da3294435886704de1e7c016801f041614f409d401f801a031c066801f006705a406c880f017a042a00fc00d018e004406683d3003e0654074402d8dea3ce200fc00d019a018c06085b908d6087a007c005001200340758059018e1bcc03f815901a21ecc8ec81111e7200bc0b28033001e00fc06f84230241006600c802d00120014008800d00e20ddc02c909b01fe15ec048884f006e007c41d8e11029100de04581551a06050a016c009002200340668037028d006600480050022003420280eb00b215ec07f809100323fc4027884e8017213c51d8ca518da001400687710082000c105886b10ce015429e870f2865002634c800582020024008800d001603ec0168a31000a03344288a3b18da4dbc0c0806323fa2b1a016c03d001200340028071005a004407d8064805b0034002800b00220d1c0168a31019a060407c808b017200e40ca81d100ad00e651880cd06fa0dfc12c80570072044a01ec04b00150026006800b07e205bc0a580c7000a0044066804b09da22d400483d302d203640848f1508ae228401e82c72e92317436481371a065872004c00b116a012c00683f102de052c5188005002200d409481531e62340c004811302e60aac12c80bf021100d606380cd08865d241668f5108ae03640458fe68063003407580c701fa0044066904b036e00bc02f808b084a036439285c10c92039a005c00b020100a6028800c8017002c0028027002203ea013c00d002203ac7f8400b8062016c0148027109a00140058a3918c228ec6528c6d0e0a01849d08017165a3a44105879f118d))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h110 h116 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u120 := (R (R (R Z4073 u27 27) u56 56) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2845,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z948 u67 67) u91 91),Z3782,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1585 u91 91),Z2264⟩,⟨⟨Z454,(R (R (R Z3232 u59 59) u61 61) u64 64),Z454,Z454⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1716 u2 2),Z2404⟩,⟨⟨Z610,Z3386,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4097,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1849 u116 116),(R u121 Z2532 121)⟩,⟨⟨Z772,Z3610,Z772,Z772⟩,(R Z1478 u125 125),Z2016,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 (R Z2907 u116 116) 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z985,Z3817,Z985,Z985⟩,Z1617,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z504,(R Z3261 u125 125),Z504,Z504⟩,⟨(R u71 Z1142 71),Z4046,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1745 u66 66),Z2425⟩,⟨⟨(R u6 Z644 6),Z3437,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1386,Z4115,Z1386,Z1386⟩,Z1889,Z2574⟩,⟨⟨(R u1 Z809 1),Z3651,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1496,(R u57 Z2074 57),Z2758⟩⟩,⟨⟨⟨Z368,(R u121 Z3036 121),Z368,Z368⟩,⟨(R Z1028 u5 5),Z3862,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1636,(R u110 Z2363 110)⟩,⟨⟨(R Z551 u44 44),Z3306,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u120 Z1193 120),(R (R Z4063 u27 27) u91 91),(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1778,(R u110 Z2464 110)⟩,⟨⟨(R u7 Z691 7),Z3501,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1417,Z4133,Z1417,Z1417⟩,(R u70 Z1938 70),(R Z2620 u59 59)⟩,⟨⟨Z850,Z3692,Z850,Z850⟩,Z1519,(R (R Z2167 u105 105) u122 122),Z2787⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z3102 u116 116) u122 122),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1060 6),Z3884,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1676 65),Z2383⟩,⟨⟨Z570,Z3335,Z570,Z570⟩,⟨(R u121 Z1249 121),Z4080,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1818,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z729 71),Z3550,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1440,Z4152,Z1440,Z1440⟩,(R u7 Z1974 7),Z2656⟩,⟨⟨Z886,Z3733,Z886,Z886⟩,Z1543,Z2221,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z3787,Z952,Z952⟩,Z1590,Z2268⟩,⟨⟨Z463,(R (R Z3236 u59 59) u64 64),Z463,Z463⟩,⟨Z1110,(R (R Z4033 u27 27) u91 91),Z1110,Z1110⟩,Z1722,Z2411⟩,⟨⟨Z618,Z3413,Z618,Z618⟩,⟨Z1300,Z4102,Z1300,Z1300⟩,Z1858,Z2545⟩,⟨⟨Z781,Z3616,Z781,Z781⟩,Z1482,Z2038,Z2729⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 (R Z2911 u116 116) 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3830,Z998,Z998⟩,Z1621,(R u110 Z2304 110)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3293,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1150 71),Z4050,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1751,Z2431⟩,⟨⟨(R u70 Z661 70),Z3445,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1390,Z4120,Z1390,Z1390⟩,(R Z1900 u69 69),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3656,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,(R u57 Z2081 57),Z2762⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3052,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z3868,Z1035,Z1035⟩,Z1640,(R u110 Z2368 110)⟩,⟨⟨Z556,(R u120 Z3310 120),Z556,Z556⟩,⟨Z1200,(R (R Z4067 u27 27) u91 91),Z1200,Z1200⟩,Z1786,Z2470⟩,⟨⟨(R u7 Z700 7),Z3512,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1421,Z4138,Z1421,Z1421⟩,(R u110 (R u70 Z1946 70) 110),Z2639⟩,⟨⟨Z860,Z3707,Z860,Z860⟩,Z1525,(R (R Z2193 u44 44) u59 59),(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z431,(R (R (R Z3180 u58 58) u61 61) u64 64),Z431,Z431⟩,⟨(R u6 Z1071 6),Z4016,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1687 u105 105),Z2387⟩,⟨⟨Z576,Z3351,Z576,Z576⟩,⟨(R u121 Z1261 121),Z4084,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1825 u44 44),(R u57 Z2503 57)⟩,⟨⟨Z739,Z3566,Z739,Z739⟩,⟨(R Z1452 u61 61),Z4157,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u71 Z1988 71),Z2663⟩,⟨⟨(R Z895 u66 66),Z3756,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1555 u27 27),Z2252,(R Z2831 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u120 Z2889 120),Z141,Z141⟩,⟨Z973,Z3799,Z973,Z973⟩,(R Z1609 u64 64),Z2272⟩,⟨⟨(R Z472 u66 66),Z3246,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1120 7),Z4037,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1730,Z2415⟩,⟨⟨(R Z627 u69 69),Z3420,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1309,Z4106,Z1309,Z1309⟩,(R Z1874 u5 5),Z2557⟩,⟨⟨(R Z789 u72 72),Z3629,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1486,Z2048,Z2742⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1002 u116 116),Z3839,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1625,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z528,Z3297,Z528,Z528⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,Z2435⟩,⟨⟨(R u70 Z670 70),Z3470,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1394,Z4124,Z1394,Z1394⟩,Z1905,Z2594⟩,⟨⟨(R u65 Z832 65),Z3663,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1510,Z2126,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z3876,Z1043,Z1043⟩,(R u1 Z1650 1),(R u110 Z2374 110)⟩,⟨⟨Z561,Z3319,Z561,Z561⟩,⟨(R Z1210 u72 72),(R (R Z4071 u27 27) u91 91),(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R Z1796 u67 67),(R u110 Z2474 110)⟩,⟨⟨(R u7 Z706 7),Z3521,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1425 u91 91),Z4142,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u110 (R u70 Z1951 70) 110),(R Z2643 u116 116)⟩,⟨⟨Z872,Z3713,Z872,Z872⟩,Z1530,Z2201,Z2797⟩⟩,⟨⟨⟨Z440,(R (R (R Z3184 u46 46) u58 58) u64 64),Z440,Z440⟩,⟨Z1079,Z4020,Z1079,Z1079⟩,Z1698,Z2392⟩,⟨⟨Z580,Z3373,Z580,Z580⟩,⟨Z1275,Z4089,Z1275,Z1275⟩,Z1830,(R u121 Z2516 121)⟩,⟨⟨Z752,Z3581,Z752,Z752⟩,⟨Z1457,Z4165,Z1457,Z1457⟩,(R u71 Z1997 71),Z2700⟩,⟨⟨Z905,Z3760,Z905,Z905⟩,Z1564,Z2256,(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u120 Z2900 120),Z187,Z187⟩,⟨Z978,Z3806,Z978,Z978⟩,(R Z1613 u64 64),Z2276⟩,⟨⟨Z481,Z3257,Z481,Z481⟩,⟨(R u7 Z1127 7),Z4041,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1741 u66 66),Z2420⟩,⟨⟨Z633,Z3427,Z633,Z633⟩,⟨(R Z1319 u122 122),Z4111,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1881,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3641,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R Z2059 u72 72),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z3858,Z1019,Z1019⟩,Z1630,(R u110 Z2359 110)⟩,⟨⟨Z535,(R u120 Z3301 120),Z535,Z535⟩,⟨Z1168,Z4058,Z1168,Z1168⟩,Z1773,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3483,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1413,Z4129,Z1413,Z1413⟩,(R u6 Z1918 6),(R Z2615 u59 59)⟩,⟨⟨Z840,Z3670,Z840,Z840⟩,Z1514,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3097,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z3880,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),(R u110 Z2379 110)⟩,⟨⟨Z566,Z3327,Z566,Z566⟩,⟨(R u57 Z1226 57),(R (R Z4076 u27 27) u91 91),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1800,Z2486⟩,⟨⟨(R u71 Z721 71),Z3545,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1430,Z4147,Z1430,Z1430⟩,(R u7 Z1967 7),Z2649⟩,⟨⟨Z878,Z3719,Z878,Z878⟩,Z1534,(R Z2217 u105 105),Z2818⟩⟩,⟨⟨⟨Z448,(R u110 Z3204 110),Z448,Z448⟩,⟨(R u70 Z1093 70),Z4024,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1705,Z2396⟩,⟨⟨(R Z601 u5 5),Z3380,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z4093,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1843,(R u121 Z2525 121)⟩,⟨⟨(R Z761 u8 8),Z3596,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1468,(R u71 Z2003 71),Z2706⟩,⟨⟨Z928,Z3775,Z928,Z928⟩,Z1576,Z2260,(R u120 Z2840 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2846,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z949 u67 67) u91 91),Z3783,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1586 u91 91),Z2265⟩,⟨⟨Z457,(R (R (R Z3233 u59 59) u61 61) u64 64),Z457,Z457⟩,⟨(R u70 Z1102 70),Z4030,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1718 u2 2),Z2408⟩,⟨⟨Z612,Z3388,Z612,Z612⟩,⟨Z1296,Z4099,Z1296,Z1296⟩,(R Z1850 u116 116),Z2537⟩,⟨⟨Z775,Z3611,Z775,Z775⟩,(R Z1479 u125 125),Z2022,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 (R Z2908 u116 116) 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z988,Z3818,Z988,Z988⟩,Z1618,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨Z507,(R Z3263 u125 125),Z507,Z507⟩,⟨(R u71 Z1144 71),Z4047,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,Z2427⟩,⟨⟨(R u6 Z647 6),Z3439,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1387,Z4116,Z1387,Z1387⟩,Z1890,Z2577⟩,⟨⟨(R u1 Z811 1),Z3652,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1497,(R u57 Z2076 57),Z2759⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u121 Z3037 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1031,Z3863,Z1031,Z1031⟩,Z1637,(R u110 Z2365 110)⟩,⟨⟨(R Z552 u44 44),(R u120 Z3307 120),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1194,(R (R Z4064 u27 27) u91 91),Z1194,Z1194⟩,Z1780,Z2466⟩,⟨⟨(R u7 Z694 7),Z3505,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1418,Z4134,Z1418,Z1418⟩,(R u110 (R u70 Z1940 70) 110),Z2633⟩,⟨⟨Z854,Z3696,Z854,Z854⟩,Z1520,Z2170,Z2788⟩⟩,⟨⟨⟨Z421,(R (R Z3104 u116 116) u122 122),Z421,Z421⟩,⟨(R u6 Z1063 6),Z3885,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),Z2384⟩,⟨⟨Z572,Z3337,Z572,Z572⟩,⟨(R u121 Z1251 121),Z4081,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1820 u44 44),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z730 71),Z3557,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1445,Z4153,Z1445,Z1445⟩,(R u7 Z1976 7),Z2657⟩,⟨⟨Z889,Z3735,Z889,Z889⟩,Z1544,(R Z2222 u105 105),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,Z3789,Z963,Z963⟩,Z1593,Z2269⟩,⟨⟨Z466,(R (R Z3237 u59 59) u61 61),Z466,Z466⟩,⟨(R u7 Z1113 7),Z4034,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1724,Z2412⟩,⟨⟨Z619,Z3415,Z619,Z619⟩,⟨Z1303,Z4103,Z1303,Z1303⟩,Z1860,Z2547⟩,⟨⟨Z784,Z3619,Z784,Z784⟩,Z1483,(R u120 Z2040 120),Z2736⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2926 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z999 u116 116),Z3833,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1622,(R u110 Z2306 110)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3294,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u71 Z1152 71),Z4051,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1752,Z2432⟩,⟨⟨(R u70 Z664 70),Z3446,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1391,Z4121,Z1391,Z1391⟩,(R Z1901 u69 69),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z826 65),Z3658,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1505,(R u57 Z2083 57),Z2770⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z3873,Z1037,Z1037⟩,(R u1 Z1644 1),(R u110 Z2369 110)⟩,⟨⟨Z557,Z3313,Z557,Z557⟩,⟨(R u120 Z1202 120),(R (R Z4068 u27 27) u91 91),(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1789,Z2471⟩,⟨⟨(R u7 Z701 7),Z3515,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1422 u91 91),Z4139,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u70 Z1947 70),Z2640⟩,⟨⟨Z863,Z3708,Z863,Z863⟩,Z1526,(R (R Z2194 u44 44) u59 59),(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z433,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z433,Z433⟩,⟨(R u6 Z1073 6),(R (R Z4017 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,Z2388⟩,⟨⟨Z577,Z3352,Z577,Z577⟩,⟨(R Z1263 u91 91),Z4085,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1826,(R u57 Z2505 57)⟩,⟨⟨Z746,Z3568,Z746,Z746⟩,⟨(R Z1453 u61 61),Z4159,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u71 Z1991 71),Z2667⟩,⟨⟨(R Z896 u66 66),Z3757,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1559 u27 27),Z2253,(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u120 Z2893 120),Z161,Z161⟩,⟨Z975,Z3801,Z975,Z975⟩,(R Z1610 u64 64),Z2273⟩,⟨⟨(R Z473 u66 66),Z3247,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1122 7),Z4038,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1731,Z2416⟩,⟨⟨(R Z628 u69 69),Z3422,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4107,Z1312,Z1312⟩,(R Z1875 u5 5),Z2560⟩,⟨⟨(R Z791 u72 72),Z3632,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1487,(R u120 Z2049 120),Z2745⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z2936 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1003 u116 116),Z3840,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1627,(R u110 Z2356 110)⟩,⟨⟨Z530,(R u120 Z3298 120),Z530,Z530⟩,⟨Z1158,Z4055,Z1158,Z1158⟩,(R Z1768 u3 3),Z2444⟩,⟨⟨(R u70 Z673 70),Z3472,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1395,Z4125,Z1395,Z1395⟩,(R u6 Z1909 6),Z2597⟩,⟨⟨(R u65 Z834 65),Z3665,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1511,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z3877,Z1045,Z1045⟩,(R u1 Z1653 1),(R u110 Z2376 110)⟩,⟨⟨Z563,Z3320,Z563,Z563⟩,⟨Z1216,(R (R Z4072 u27 27) u91 91),Z1216,Z1216⟩,(R Z1797 u67 67),(R u110 Z2475 110)⟩,⟨⟨(R u71 Z714 71),Z3522,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1426 u91 91),Z4144,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z1958,(R Z2644 u116 116)⟩,⟨⟨Z873,Z3715,Z873,Z873⟩,Z1531,Z2203,Z2804⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u110 Z3198 110),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1086 70),Z4021,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1699,Z2393⟩,⟨⟨Z590,Z3375,Z590,Z590⟩,⟨Z1277,Z4090,Z1277,Z1277⟩,Z1832,(R u121 Z2519 121)⟩,⟨⟨Z755,Z3589,Z755,Z755⟩,⟨Z1460,Z4166,Z1460,Z1460⟩,(R u71 Z1999 71),Z2701⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3762,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1569,Z2257,(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u120 Z2901 120),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z979,Z3809,Z979,Z979⟩,Z1614,Z2289⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R Z3258 u125 125),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u7 Z1129 7),Z4042,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1742 u66 66),Z2421⟩,⟨⟨(R u6 Z635 6),Z3430,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1320 u122 122),Z4112,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1883,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z802 1),Z3642,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1492,(R u57 Z2067 57),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 Z3026 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z3859,Z1022,Z1022⟩,Z1632,(R u110 Z2360 110)⟩,⟨⟨Z538,Z3303,Z538,Z538⟩,⟨Z1174,Z4060,Z1174,Z1174⟩,Z1774,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3488,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1414,Z4130,Z1414,Z1414⟩,(R u6 Z1921 6),(R Z2616 u59 59)⟩,⟨⟨Z845,Z3689,Z845,Z845⟩,Z1516,(R u110 Z2154 110),Z2784⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z3099 u116 116) u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1054 u69 69),Z3881,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1661,(R u110 Z2380 110)⟩,⟨⟨Z567,Z3328,Z567,Z567⟩,⟨(R u57 Z1234 57),Z4077,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1805,Z2488⟩,⟨⟨(R u71 Z723 71),Z3546,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1431,Z4148,Z1431,Z1431⟩,(R u7 Z1968 7),Z2650⟩,⟨⟨Z880,Z3721,Z880,Z880⟩,Z1536,(R Z2218 u105 105),Z2819⟩⟩,⟨⟨⟨Z450,(R (R Z3206 u122 122) u125 125),Z450,Z450⟩,⟨(R u70 Z1095 70),Z4025,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1707,Z2398⟩,⟨⟨(R Z602 u5 5),Z3382,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z4094,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1846 u116 116),(R u121 Z2528 121)⟩,⟨⟨Z768,Z3598,Z768,Z768⟩,Z1471,(R u71 Z2004 71),Z2712⟩,⟨⟨Z931,Z3776,Z931,Z931⟩,(R Z1581 u91 91),Z2261,(R u120 Z2841 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2847,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z950 u67 67) u91 91),Z3784,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1587,Z2266⟩,⟨⟨Z459,(R (R (R Z3234 u59 59) u61 61) u64 64),Z459,Z459⟩,⟨(R u70 Z1103 70),Z4031,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,Z2409⟩,⟨⟨Z613,Z3390,Z613,Z613⟩,⟨Z1297,Z4100,Z1297,Z1297⟩,(R Z1851 u116 116),Z2541⟩,⟨⟨Z777,Z3613,Z777,Z777⟩,(R Z1480 u125 125),(R (R Z2034 u8 8) u56 56),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2909 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z989,Z3823,Z989,Z989⟩,Z1619,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨Z513,Z3291,Z513,Z513⟩,⟨(R u71 Z1146 71),(R (R Z4048 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,Z2429⟩,⟨⟨(R u6 Z650 6),Z3441,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1388,Z4117,Z1388,Z1388⟩,Z1892,Z2586⟩,⟨⟨Z814,Z3653,Z814,Z814⟩,Z1499,(R u57 Z2078 57),Z2760⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u121 Z3039 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z3864,Z1032,Z1032⟩,Z1638,(R u110 Z2366 110)⟩,⟨⟨(R Z553 u44 44),(R u120 Z3308 120),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u120 Z1196 120),(R (R Z4065 u27 27) u91 91),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1783,Z2468⟩,⟨⟨(R u7 Z695 7),Z3509,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1419,Z4135,Z1419,Z1419⟩,(R u70 Z1941 70),Z2637⟩,⟨⟨Z856,Z3697,Z856,Z856⟩,Z1522,Z2181,(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z424,Z3158,Z424,Z424⟩,⟨(R u6 Z1067 6),Z3886,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1682 65),Z2385⟩,⟨⟨Z574,Z3339,Z574,Z574⟩,⟨(R u121 Z1252 121),Z4082,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1823 u44 44),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z732 71),Z3563,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1450 u61 61),Z4155,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u7 Z1977 7),Z2661⟩,⟨⟨(R Z892 u66 66),Z3737,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1549,Z2250,(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2887 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z3791,Z964,Z964⟩,Z1599,Z2270⟩,⟨⟨(R Z468 u66 66),Z3243,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1116 7),Z4035,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,Z2413⟩,⟨⟨Z622,Z3417,Z622,Z622⟩,⟨Z1306,Z4104,Z1306,Z1306⟩,Z1866,Z2551⟩,⟨⟨(R Z786 u72 72),Z3620,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1484,(R u120 Z2043 120),Z2738⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2927 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1000 u116 116),Z3835,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1623,(R u110 Z2311 110)⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u120 Z3295 120),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,Z2433⟩,⟨⟨(R u70 Z667 70),Z3456,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1392,Z4122,Z1392,Z1392⟩,(R Z1902 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z828 65),Z3660,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1508,Z2086,Z2771⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1039,Z3874,Z1039,Z1039⟩,(R u1 Z1647 1),(R u110 Z2371 110)⟩,⟨⟨Z559,Z3317,Z559,Z559⟩,⟨(R u120 Z1204 120),(R (R Z4069 u27 27) u91 91),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R Z1794 u67 67),(R u110 Z2472 110)⟩,⟨⟨(R u7 Z703 7),Z3517,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1423 u91 91),Z4140,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u110 (R u70 Z1949 70) 110),(R Z2641 u116 116)⟩,⟨⟨(R Z866 u2 2),Z3710,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1528,(R (R Z2195 u44 44) u59 59),(R u120 Z2794 120)⟩⟩,⟨⟨⟨Z434,(R (R (R Z3182 u46 46) u61 61) u64 64),Z434,Z434⟩,⟨(R u6 Z1074 6),Z4018,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1695,Z2389⟩,⟨⟨Z578,Z3353,Z578,Z578⟩,⟨Z1269,Z4087,Z1269,Z1269⟩,Z1827,(R u57 Z2506 57)⟩,⟨⟨Z749,Z3569,Z749,Z749⟩,⟨(R Z1454 u61 61),Z4160,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u71 Z1993 71),(R Z2668 u56 56)⟩,⟨⟨Z898,Z3758,Z898,Z898⟩,Z1562,Z2254,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u120 Z2894 120),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z976,Z3803,Z976,Z976⟩,(R Z1611 u64 64),Z2274⟩,⟨⟨Z474,Z3255,Z474,Z474⟩,⟨(R u7 Z1124 7),Z4039,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1733,Z2418⟩,⟨⟨(R Z630 u69 69),Z3424,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1317 u122 122),Z4108,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1876 u5 5),(R Z2562 u58 58)⟩,⟨⟨Z792,Z3633,Z792,Z792⟩,Z1488,(R u120 Z2051 120),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z2938 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3841,Z1004,Z1004⟩,Z1628,(R u110 Z2357 110)⟩,⟨⟨Z532,(R u120 Z3299 120),Z532,Z532⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,(R Z1769 u3 3),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3473,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R Z1396 u27 27),Z4126,(R Z1396 u27 27),(R Z1396 u27 27)⟩,(R u6 Z1912 6),Z2600⟩,⟨⟨(R u65 Z835 65),Z3666,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1512,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3085,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3878,Z1048,Z1048⟩,(R u1 Z1655 1),(R u110 Z2377 110)⟩,⟨⟨Z564,Z3321,Z564,Z564⟩,⟨(R u57 Z1223 57),(R (R Z4074 u27 27) u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1798 u67 67),(R u110 Z2476 110)⟩,⟨⟨(R u71 Z717 71),Z3524,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1428,Z4145,Z1428,Z1428⟩,(R u7 Z1962 7),(R Z2645 u116 116)⟩,⟨⟨Z875,Z3716,Z875,Z875⟩,Z1532,Z2206,Z2806⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3199,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1089 70),Z4022,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1701,Z2394⟩,⟨⟨Z596,Z3376,Z596,Z596⟩,⟨Z1281,Z4091,Z1281,Z1281⟩,Z1836,(R u121 Z2522 121)⟩,⟨⟨Z758,Z3591,Z758,Z758⟩,⟨Z1465,Z4167,Z1465,Z1465⟩,(R u71 Z2000 71),Z2703⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3763,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1570,Z2258,(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u120 Z2905 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z980,Z3810,Z980,Z980⟩,Z1615,Z2291⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R Z3259 u125 125),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u7 Z1130 7),Z4043,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1743 u66 66),Z2422⟩,⟨⟨(R u6 Z638 6),Z3433,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),Z4113,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1884,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3644,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1493,(R u57 Z2070 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z3027 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z3860,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1634,(R u110 Z2361 110)⟩,⟨⟨Z539,(R u120 Z3304 120),Z539,Z539⟩,⟨(R (R Z1186 u8 8) u56 56),Z4061,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1775,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z686,Z3489,Z686,Z686⟩,⟨Z1415,Z4131,Z1415,Z1415⟩,(R u6 Z1924 6),(R Z2618 u59 59)⟩,⟨⟨Z847,Z3690,Z847,Z847⟩,Z1517,(R u110 Z2156 110),Z2785⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z3100 u116 116) u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1056 u69 69),Z3882,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),(R u110 Z2381 110)⟩,⟨⟨Z568,Z3331,Z568,Z568⟩,⟨(R u57 Z1235 57),Z4078,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1806,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z726 71),Z3547,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1434,Z4150,Z1434,Z1434⟩,(R u7 Z1971 7),Z2651⟩,⟨⟨Z882,Z3722,Z882,Z882⟩,Z1537,(R Z2219 u105 105),Z2820⟩⟩,⟨⟨⟨Z451,Z3211,Z451,Z451⟩,⟨(R u70 Z1097 70),Z4026,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1710,Z2399⟩,⟨⟨Z607,Z3384,Z607,Z607⟩,⟨(R Z1293 u58 58),Z4095,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1847,(R u121 Z2529 121)⟩,⟨⟨Z769,Z3602,Z769,Z769⟩,(R Z1476 u125 125),Z2005,Z2713⟩,⟨⟨Z937,Z3778,Z937,Z937⟩,(R Z1582 u91 91),Z2262,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2849,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z951,Z3786,Z951,Z951⟩,Z1588,Z2267⟩,⟨⟨Z460,(R (R Z3235 u61 61) u64 64),Z460,Z460⟩,⟨Z1105,Z4032,Z1105,Z1105⟩,Z1721,Z2410⟩,⟨⟨Z616,Z3412,Z616,Z616⟩,⟨Z1298,Z4101,Z1298,Z1298⟩,Z1852,Z2542⟩,⟨⟨Z778,Z3615,Z778,Z778⟩,Z1481,(R (R Z2035 u8 8) u56 56),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u120 (R Z2910 u116 116) 120),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z994,Z3824,Z994,Z994⟩,Z1620,(R Z2302 u61 61)⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u120 Z3292 120),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1148 71),Z4049,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,Z2430⟩,⟨⟨(R Z656 u46 46),Z3443,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1389,Z4118,Z1389,Z1389⟩,Z1895,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3654,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,(R u57 Z2080 57),Z2761⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z3050 u91 91),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z3866,Z1034,Z1034⟩,Z1639,(R u110 Z2367 110)⟩,⟨⟨Z554,Z3309,Z554,Z554⟩,⟨(R u120 Z1198 120),(R (R Z4066 u27 27) u91 91),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1784,Z2469⟩,⟨⟨(R u7 Z697 7),Z3510,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1420,Z4137,Z1420,Z1420⟩,(R u70 Z1944 70),Z2638⟩,⟨⟨Z858,Z3703,Z858,Z858⟩,Z1523,(R (R Z2191 u44 44) u59 59),(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z425,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z425,Z425⟩,⟨(R u6 Z1069 6),Z4015,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1685 65),Z2386⟩,⟨⟨Z575,Z3341,Z575,Z575⟩,⟨(R u121 Z1260 121),Z4083,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1824 u44 44),(R u57 Z2502 57)⟩,⟨⟨Z735,Z3564,Z735,Z735⟩,⟨(R Z1451 u61 61),Z4156,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u7 Z1978 7),Z2662⟩,⟨⟨(R Z894 u66 66),Z3739,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1550,Z2251,(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u120 Z2888 120),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z972,Z3793,Z972,Z972⟩,Z1601,Z2271⟩,⟨⟨(R Z469 u66 66),Z3244,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1118 7),Z4036,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1727,Z2414⟩,⟨⟨Z625,Z3418,Z625,Z625⟩,⟨Z1307,Z4105,Z1307,Z1307⟩,Z1869,Z2553⟩,⟨⟨(R Z787 u72 72),Z3623,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1485,(R u120 Z2045 120),Z2739⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z2928 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1001 u116 116),Z3837,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1624,Z2317⟩,⟨⟨Z527,Z3296,Z527,Z527⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,Z2434⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3469,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1393,Z4123,Z1393,Z1393⟩,(R Z1903 u69 69),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z830 65),Z3661,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2117,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z3875,Z1041,Z1041⟩,(R u1 Z1649 1),(R u110 Z2372 110)⟩,⟨⟨Z560,Z3318,Z560,Z560⟩,⟨(R u120 Z1207 120),(R (R Z4070 u27 27) u91 91),(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R Z1795 u67 67),(R u110 Z2473 110)⟩,⟨⟨(R u7 Z704 7),Z3519,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1424 u91 91),Z4141,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u70 Z1950 70),(R Z2642 u116 116)⟩,⟨⟨(R Z870 u2 2),Z3712,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1529,(R Z2196 u59 59),Z2796⟩⟩,⟨⟨⟨Z437,(R (R (R Z3183 u46 46) u58 58) u61 61),Z437,Z437⟩,⟨(R u6 Z1077 6),Z4019,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,Z2390⟩,⟨⟨Z579,Z3372,Z579,Z579⟩,⟨Z1274,Z4088,Z1274,Z1274⟩,Z1829,Z2511⟩,⟨⟨Z751,Z3570,Z751,Z751⟩,⟨Z1456,Z4161,Z1456,Z1456⟩,(R u71 Z1994 71),(R Z2672 u56 56)⟩,⟨⟨Z902,Z3759,Z902,Z902⟩,Z1563,Z2255,(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u120 Z2899 120),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z977,Z3805,Z977,Z977⟩,(R Z1612 u64 64),Z2275⟩,⟨⟨Z478,Z3256,Z478,Z478⟩,⟨(R u7 Z1126 7),Z4040,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1736,Z2419⟩,⟨⟨(R Z631 u69 69),Z3425,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1318 u122 122),Z4110,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1880,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3635,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u120 Z2054 120),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z2943 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1013,Z3854,Z1013,Z1013⟩,Z1629,(R u110 Z2358 110)⟩,⟨⟨Z533,Z3300,Z533,Z533⟩,⟨Z1164,Z4057,Z1164,Z1164⟩,(R Z1772 u3 3),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3477,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1412,Z4127,Z1412,Z1412⟩,(R u6 Z1915 6),Z2606⟩,⟨⟨(R u65 Z837 65),Z3668,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,(R (R Z2141 u44 44) u58 58),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3088,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3879,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),(R u110 Z2378 110)⟩,⟨⟨Z565,Z3323,Z565,Z565⟩,⟨(R u57 Z1225 57),(R (R Z4075 u27 27) u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1799,Z2479⟩,⟨⟨(R u71 Z720 71),Z3534,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1429,Z4146,Z1429,Z1429⟩,(R u7 Z1965 7),Z2646⟩,⟨⟨Z876,Z3718,Z876,Z876⟩,Z1533,Z2214,Z2817⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u110 Z3200 110),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1091 70),Z4023,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1704,Z2395⟩,⟨⟨Z599,Z3378,Z599,Z599⟩,⟨Z1286,Z4092,Z1286,Z1286⟩,Z1838,(R u121 Z2523 121)⟩,⟨⟨(R Z760 u8 8),Z3593,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1466,(R u71 Z2002 71),Z2704⟩,⟨⟨Z925,Z3769,Z925,Z925⟩,Z1575,Z2259,(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u120 (R Z2906 u116 116) 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z982,Z3816,Z982,Z982⟩,Z1616,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z501,(R Z3260 u125 125),Z501,Z501⟩,⟨(R u71 Z1139 71),Z4045,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1744 u66 66),Z2424⟩,⟨⟨(R u6 Z641 6),Z3434,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,Z4114,Z1375,Z1375⟩,Z1886,Z2573⟩,⟨⟨(R u1 Z806 1),Z3645,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1494,(R u57 Z2072 57),Z2753⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z3028 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1027 u5 5),Z3861,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1635,(R u110 Z2362 110)⟩,⟨⟨(R Z550 u44 44),(R u120 Z3305 120),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1187 u8 8) u56 56),Z4062,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1777,(R u110 Z2463 110)⟩,⟨⟨(R u7 Z688 7),Z3500,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1416,Z4132,Z1416,Z1416⟩,(R u70 Z1935 70),(R Z2619 u59 59)⟩,⟨⟨Z849,Z3691,Z849,Z849⟩,Z1518,(R u110 Z2161 110),Z2786⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z3101 u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1057,Z3883,Z1057,Z1057⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z569,Z3333,Z569,Z569⟩,⟨(R Z1237 u27 27),Z4079,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1811,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z727 71),Z3548,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1439,Z4151,Z1439,Z1439⟩,(R u7 Z1973 7),Z2655⟩,⟨⟨Z884,Z3724,Z884,Z884⟩,Z1538,(R Z2220 u105 105),Z2821⟩⟩,⟨⟨⟨Z453,Z3231,Z453,Z453⟩,⟨(R u70 Z1099 70),Z4027,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1715 u2 2),Z2401⟩,⟨⟨Z609,Z3385,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4096,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1848 u116 116),(R u121 Z2531 121)⟩,⟨⟨Z771,Z3606,Z771,Z771⟩,(R Z1477 u125 125),Z2011,(R Z2721 u61 61)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3780,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1583 u91 91),Z2263,Z2844⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
