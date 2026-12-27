import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 203416228479026) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 3506553) (lf 101716705222821) (lf 101716705222821)) (lf 15369543875) (lf 8265136760400524181660)) (node (node (lf 954862087519248530) (lf 3260675) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226791) (lf 2031736) (lf 12819226791) (lf 12819226791)) (lf 7315497035) (lf 6913024035)) (node (node (lf 10805813403) (lf 3309873) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703129) (lf 138554169589866) (lf 106115288703129) (lf 106115288703129)) (lf 6107586579) (lf 16712016103)) (node (node (lf 87650737709102135901454371) (lf 3277145) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362592303) (lf 123709622509721) (lf 9298240007368016167116))) (node (node (node (lf 1417373) (lf 2072811) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 105563317338136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14430101703) (lf 6376054863)) (node (node (lf 1253401) (lf 3260685) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 123158187999296) (lf 132503030849705) (lf 132503030849705)) (lf 15906480325) (lf 13134568224772871192612)) (node (node (lf 2080595991) (lf 3277117) (lf 2080595991) (lf 2080595991)) (lf 33539064487963) (lf 12544200349672429617172) (lf 61030211084363)) (node (node (lf 99517145063587) (lf 3490145) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238779568176) (lf 52233044189259) (lf 7449960527))) (node (node (node (lf 1812127763) (lf 16980484317) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 117659019165736) (lf 7315267629) (lf 7315267629)) (lf 14027366537) (lf 53332690051161)) (node (node (lf 6789122479188201341064) (lf 3277079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834789) (lf 119861129461846) (lf 33538661834789) (lf 33538661834789)) (lf 14966989007) (lf 13208364209916567371846)) (node (node (lf 35736342749209) (lf 3342661) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860077) (lf 12617996333166656897046) (lf 1071986469458493610)) (node (node (lf 56628003266595) (lf 3457383) (lf 56628003266595) (lf 56628003266595)) (lf 106115288670369) (lf 53332555817037) (lf 1974385))) (node (node (node (lf 46732801155093) (lf 141304224686273) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 125356405981236) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 123709890961569)) (node (node (lf 120407060603027) (lf 3211559) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167217803412) (lf 126458870415456) (lf 101167217803412) (lf 101167217803412)) (lf 15101206735) (lf 66528037642343)) (node (node (lf 123705863938201) (lf 3162451) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 66526426882073) (lf 132507057873125)) (node (node (lf 26940786647049) (lf 3441009) (lf 26940786647049) (lf 26940786647049)) (lf 6644392003) (lf 105181121531399715726917660) (lf 141303419347177)))) (node (node (node (node (lf 1335443) (lf 206716306915384) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 3375485) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15369609413) (lf 9298167940976408625308)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 117660227125306) (lf 1450033) (lf 1450033)) (lf 6241755205) (lf 1876069)) (node (node (lf 10805813397) (lf 3424565) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 48933972369429) (lf 16175145189)) (node (node (lf 93469629776035) (lf 3490139) (lf 93469629776035) (lf 93469629776035)) (lf 11732417495893935505438) (lf 15101272277) (lf 9298226494919463764140))) (node (node (node (lf 385055) (lf 1925307) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 123155503644696) (lf 129205167038635) (lf 129205167038635)) (lf 127008023109831) (lf 123710025195727)) (node (node (lf 31338296188949) (lf 3211535) (lf 31338296188949) (lf 31338296188949)) (node (lf 132504104607917) (lf 131954281152576) (lf 132504104607917) (lf 132504104607917)) (lf 5436465223) (lf 128108474179749)) (node (node (lf 6375858207) (lf 3309887) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 120960776315076) (lf 61030076801099)) (node (node (lf 125906229436579) (lf 3260771) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421881) (lf 52232909905995) (lf 110620845065368920025317422))) (node (node (node (lf 82814444134824463330082835) (lf 1153060608667254972) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 126455112319016) (lf 11879686315) (lf 11879686315)) (lf 1044953874766020804) (lf 53332690018337)) (node (node (lf 7969822190145161576584) (lf 3195163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 128657222615126) (lf 33538661720085) (lf 33538661720085)) (lf 14966972615) (lf 13208364209366475784230)) (node (node (lf 53328528777241) (lf 3342663) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311925) (lf 122609976533143) (lf 68726792478821)) (node (node (lf 127004935774371) (lf 3359083) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595545776) (lf 68725718605909) (lf 62129856913489))) (node (node (node (lf 86321931657363) (lf 141303956119745) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (lf 120410416455883) (lf 9445746397716005191888)) (node (node (lf 1286173) (lf 3424553) (lf 1286173) (lf 1286173)) (node (lf 35737953542185) (lf 138553498501216) (lf 35737953542185) (lf 35737953542185)) (lf 16174948557) (lf 62129454227497)) (node (node (lf 1008894837821505688) (lf 3391829) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139101174472885) (lf 66526963769369) (lf 139104127639781)) (node (node (lf 57728186064937) (lf 3359091) (lf 57728186064937) (lf 57728186064937)) (lf 13624729795) (lf 123709890977949) (lf 132507057660081)))) (node (node (node (node (lf 17716936713) (lf 141303956185273) (lf 17716936713) (lf 17716936713)) (node (lf 8560118009301034123400) (lf 3473789) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 53332690034719)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695672361) (lf 126456320278586) (lf 62125695672361) (lf 62125695672361)) (lf 14027432139) (lf 59930162520101)) (node (node (lf 14832345237) (lf 3227961) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 51133264076869) (lf 15638241449)) (node (node (lf 55528894275619) (lf 3342685) (lf 55528894275619) (lf 55528894275619)) (lf 105565935583390) (lf 14564368537) (lf 7584211047))) (node (node (node (lf 1433759) (lf 68726792364093) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 131951596797976) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15637995717) (lf 122610245099727)) (node (node (lf 84628054252200188107210760) (lf 3326223) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1080969475564863656) (lf 119860995244116) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 6375989323) (lf 127558718357668)) (node (node (lf 14966595743) (lf 3440961) (lf 14966595743) (lf 14966595743)) (lf 11584834533905444192282) (lf 990910679573102740) (lf 13355938164705535475754)) (node (node (lf 125906229502117) (lf 3391845) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744825) (lf 12765570287955624935450) (lf 132507192058063))) (node (node (node (lf 84672462880915) (lf 770110) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 138549740404776) (lf 11879686309) (lf 11879686309)) (lf 1044953874766020744) (lf 12986944728738600452128)) (node (node (lf 50031738740763) (lf 3178785) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464594523139899412) (lf 123159932829786) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 130857454854310)) (node (node (lf 10625756950164884652056) (lf 3293515) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570810909) (lf 999917878962077846) (lf 68726792478765)) (node (node (lf 126455112851618) (lf 3195245) (lf 126455112851618) (lf 126455112851618)) (lf 9445602263833815416992) (lf 53332555767885) (lf 13577312605488242360368))) (node (node (node (lf 117108525670547) (lf 1157563659344150720) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 1736788) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 9445746397715736690848)) (node (node (lf 6241361947) (lf 3195179) (lf 6241361947) (lf 6241361947)) (node (lf 66524279119913) (lf 136354743648356) (lf 66524279119913) (lf 66524279119913)) (lf 5839167571) (lf 13282196226605860044840)) (node (node (lf 2617548835) (lf 3539285) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 12691900407449987498008) (lf 139104127639725)) (node (node (lf 89464347826474012186542088) (lf 3506547) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530505150531) (lf 123709890928845) (lf 9445818464107210014896)))) (node (node (node (node (lf 368669) (lf 140754200232120) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 92369177608216) (lf 58827831877675) (lf 58827831877675)) (lf 1468229558850871362) (lf 6376087639)) (node (node (lf 86871620378770) (lf 3293449) (lf 86871620378770) (lf 86871620378770)) (node (lf 11216124826914795126824) (lf 138550948364346) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14027432133) (lf 59930162274341)) (node (node (lf 2214846491) (lf 3440955) (lf 2214846491) (lf 2214846491)) (lf 1116998273120665752) (lf 12544200349672429731908) (lf 16712016041)) (node (node (lf 55528894341157) (lf 3342687) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260913) (lf 136904298930329) (lf 7584210991))) (node (node (node (lf 1543675923) (lf 1711436585126035516) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 1376296) (lf 4094009387) (lf 4094009387)) (lf 14027382921) (lf 1008928926708908190)) (node (node (lf 119307817394327) (lf 3227925) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840803) (lf 128657088397396) (lf 3959840803) (lf 3959840803)) (lf 7449862223) (lf 61029942616163)) (node (node (lf 14966579351) (lf 3178821) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 52232641470535) (lf 16040960235)) (node (node (lf 1026919682631073957) (lf 3539301) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 141300197728441) (lf 14967070923) (lf 1080995317913796814))) (node (node (node (lf 29139004465171) (lf 141304224751857) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218149) (lf 116560312827956) (lf 15906218149) (lf 15906218149)) (lf 58829040083011) (lf 123710025179345)) (node (node (lf 87421711769747) (lf 3457315) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973625493) (lf 131956025983066) (lf 101716973625493) (lf 101716973625493)) (lf 1513262256791076940) (lf 1908841)) (node (node (lf 106113677910169) (lf 3178833) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 66526426882133) (lf 68727060930605)) (node (node (lf 31338833174565) (lf 3309935) (lf 31338833174565) (lf 31338833174565)) (lf 6644342851) (lf 68725987057693) (lf 132507192107185))) (node (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 1867876) (lf 16040468655) (lf 16040468655)) (lf 1679437) (lf 6778806339)) (node (node (lf 4093878293) (lf 3326251) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023577) (lf 136354877866086) (lf 66524816023577) (lf 66524816023577)) (lf 6107619411) (lf 128108608659625)) (node (node (lf 2886000675) (lf 3473751) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401632412) (lf 136903762043093) (lf 139104396091597)) (node (node (lf 101716168335525) (lf 3408249) (lf 101716168335525) (lf 101716168335525)) (lf 1459221259950268482) (lf 139103322218653) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 548883) (lf 2039929) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 3539321) (lf 97318121808009) (lf 97318121808009)) (lf 117111747289283) (lf 9298167940976811344028)) (node (node (lf 954862087519273109) (lf 3326211) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040452263) (lf 2064508) (lf 16040452263) (lf 16040452263)) (lf 5436448837) (lf 7181459523)) (node (node (lf 10537361557) (lf 3195187) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184565) (lf 136355548954736) (lf 136902151184565) (lf 136902151184565)) (lf 102157552558725185994768402) (lf 136904835915945)) (node (node (lf 11208532131) (lf 3359067) (lf 11208532131) (lf 11208532131)) (lf 4362592287) (lf 16711885015) (lf 9298240007368016167084))) (node (node (node (lf 1679517) (lf 2072795) (lf 1679517) (lf 1679517)) (node (lf 10994736881380318609451) (lf 116558433779736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15503843527) (lf 6376054815)) (node (node (lf 18143619768341) (lf 3293453) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 125357211287616) (lf 132504104607919) (lf 132504104607919)) (lf 15906611405) (lf 13134568226422339960868)) (node (node (lf 4228112411) (lf 3162431) (lf 4228112411) (lf 4228112411)) (lf 34638576115755) (lf 121510599237829) (lf 61030211084331)) (node (node (lf 125905424130211) (lf 3514795) (lf 125905424130211) (lf 125905424130211)) (lf 11806208975238779568160) (lf 52233044189211) (lf 7449960495))) (node (node (node (lf 3422740499) (lf 16980484285) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 119858042454056) (lf 4094009381) (lf 4094009381)) (lf 15638143173) (lf 53332690051153)) (node (node (lf 7969714099905612644488) (lf 3424537) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834773) (lf 123159664394326) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 13208364209916567371814)) (node (node (lf 53328528793625) (lf 3162439) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 12617969311018801217558) (lf 1941613)) (node (node (lf 1324083581899038754) (lf 3539303) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 141300197695649) (lf 68725987057755) (lf 62129856946281))) (node (node (node (lf 46732801187861) (lf 141304224555201) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 141302345474257)) (node (node (lf 102815008776339) (lf 3227943) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366241058964) (lf 128657893703776) (lf 103366241058964) (lf 103366241058964)) (lf 16174948559) (lf 62129454243881)) (node (node (lf 123708011454621) (lf 3227987) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 66526963769429) (lf 139104396091627)) (node (node (lf 57727649128485) (lf 3457393) (lf 57727649128485) (lf 57727649128485)) (lf 97322144410151951708749891) (lf 123709890978005) (lf 132507057856721)))) (node (node (node (node (lf 1597587) (lf 1693419987324829752) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 3391869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15369674949) (lf 1826911)) (node (node (lf 1252017190694215698) (lf 3482023) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 35737416622121) (lf 119859250413626) (lf 35737416622121) (lf 35737416622121)) (lf 7315497029) (lf 59930430972003)) (node (node (lf 12684894365) (lf 3473717) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 51132995625029) (lf 132506789388457)) (node (node (lf 1351717) (lf 3178845) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 136904298930389) (lf 1957999))) (node (node (node (lf 647199) (lf 1794235) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (lf 1035945575865442498) (lf 123710025195679)) (node (node (lf 48930482233365) (lf 3244303) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607913) (lf 136352327729216) (lf 132504104607913) (lf 132504104607913)) (lf 6376005711) (lf 130307497435301)) (node (node (lf 10805829787) (lf 3350935) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 120960776315028) (lf 61030076801067)) (node (node (lf 99517413531813) (lf 3309923) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744829) (lf 52232909905947) (lf 132507192090855))) (node (node (node (lf 10134659219) (lf 7449862207) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 128654135607336) (lf 11611234469) (lf 11611234469)) (lf 972891882010476680) (lf 53332555800609)) (node (node (lf 7969822190145161560200) (lf 3244315) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782372) (lf 131955757547606) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714439) (lf 131407277777063)) (node (node (lf 53330676293661) (lf 3162443) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 122060287959238) (lf 59930565189709)) (node (node (lf 127005338443943) (lf 3391851) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545760) (lf 51133398294557) (lf 13577312605488510992464))) (node (node (node (lf 99516071190675) (lf 141303419248833) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 138550545711156) (lf 4228243499) (lf 4228243499)) (lf 120410282221763) (lf 8302034753247350751392)) (node (node (lf 2214830107) (lf 3457321) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542169) (lf 126459138850916) (lf 35737953542169) (lf 35737953542169)) (lf 132506252353741) (lf 66527500738601)) (node (node (lf 1008911880453079196) (lf 3424597) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472877) (lf 12691900407449987498068) (lf 130307900350669)) (node (node (lf 89462576903014139050622984) (lf 3391859) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 111063963566275) (lf 121510733455565) (lf 141303419314385)))) (node (node (node (node (lf 17717067785) (lf 141303956054201) (lf 17717067785) (lf 17717067785)) (node (lf 8560118009301034107016) (lf 3506557) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 6510338135)) (node (node (lf 118207768879251) (lf 3178761) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446957) (lf 128655343566906) (lf 62126769446957) (lf 62126769446957)) (lf 13758980293) (lf 55531981545509)) (node (node (lf 14832607389) (lf 3277113) (lf 14832607389) (lf 14832607389)) (lf 864792845361676440) (lf 51133264076821) (lf 16712081641)) (node (node (lf 29140078370853) (lf 3211615) (lf 29140078370853) (lf 29140078370853)) (lf 105015844126878) (lf 136903762026649) (lf 62129856897103))) (node (node (node (lf 1695903) (lf 208915598770268) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 136349643374616) (lf 1417261) (lf 1417261)) (lf 13356277897) (lf 122610245099679)) (node (node (lf 84628054252200188107194376) (lf 3490067) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3959857203) (lf 123159530176596) (lf 3959857203) (lf 3959857203)) (lf 7449731147) (lf 129757741613220)) (node (node (lf 10671579287) (lf 3522881) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 1761367) (lf 13355938164705535279146)) (node (node (lf 810742502202319010) (lf 3424613) (lf 810742502202319010) (lf 810742502202319010)) (lf 141300197744801) (lf 12765561280206010400794) (lf 132507192058031))) (node (node (node (lf 1220629) (lf 7382745150) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 1474612) (lf 12685025453) (lf 12685025453)) (lf 1044953874766004360) (lf 12986944728738332016672)) (node (node (lf 50031738707987) (lf 3211553) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 125358956118106) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 53331750412365) (lf 1071984270166769830)) (node (node (lf 10625756967207516225564) (lf 3342667) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 95507501207548606221221916) (lf 122060220711062) (lf 68727060930661)) (node (node (lf 126455515512999) (lf 3309933) (lf 126455515512999) (lf 126455515512999)) (lf 4765294659) (lf 68725987057749) (lf 13577312604388730732592))) (node (node (node (lf 117110136283283) (lf 1157563658807279808) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 1753174) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 9445746396616225063072)) (node (node (lf 2214830101) (lf 3244331) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119897) (lf 138553766936676) (lf 66524279119897) (lf 66524279119897)) (lf 6107603027) (lf 132506789404901)) (node (node (lf 2885984291) (lf 3359063) (lf 2885984291) (lf 2885984291)) (lf 7084401006900703232156) (lf 12691900407449987481624) (lf 139104396091621)) (node (node (lf 89464347826477860678582280) (lf 3539315) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042021443) (lf 139103322218709) (lf 8892402629997261095088)))) (node (node (node (node (lf 630813) (lf 136904768684216) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 98966247473176) (lf 58827831894059) (lf 58827831894059)) (lf 13893165251) (lf 52232909938719)) (node (node (lf 117657945956498) (lf 3178765) (lf 117657945956498) (lf 117657945956498)) (node (lf 11216124835161333678124) (lf 116561118134336) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 14832771277) (lf 13134568226422340206660)) (node (node (lf 2214846487) (lf 3506491) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 12544200349672429731860) (lf 9150666052579048063144)) (node (node (lf 10773132750418941878306) (lf 3375457) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356260897) (lf 16711884953) (lf 7449960551))) (node (node (node (lf 1812111379) (lf 1711436585126035516) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 102265856147496) (lf 7315234859) (lf 7315234859)) (lf 14564253833) (lf 1008928926440472734)) (node (node (lf 101715094462601) (lf 3277077) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840787) (lf 131955623329876) (lf 3959840787) (lf 3959840787)) (lf 100949364644900102929465414) (lf 61029942616135)) (node (node (lf 14966841503) (lf 3195205) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 52232641470487) (lf 131407546245323)) (node (node (lf 1368103) (lf 3359079) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 999920078253801626) (lf 1080995317913796782))) (node (node (node (lf 46732801122323) (lf 141304224751841) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 117659824472116) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 141302345490641)) (node (node (lf 102815008792731) (lf 3522851) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 136354072559706) (lf 103915996881045) (lf 103915996881045)) (lf 1513271052884099148) (lf 62129454243941)) (node (node (lf 123705863954585) (lf 3211601) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 48934106603545) (lf 68726792429645)) (node (node (lf 57727112241189) (lf 3342703) (lf 57727112241189) (lf 57727112241189)) (lf 5033746499) (lf 68725718556749) (lf 141303419363561))) (node (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 1884262) (lf 11745452199) (lf 11745452199)) (lf 5436448843) (lf 6778806307)) (node (node (lf 6241361941) (lf 3178801) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 138553901154406) (lf 66524279021593) (lf 66524279021593)) (lf 5839151171) (lf 136905372803303)) (node (node (lf 3422871587) (lf 3490135) (lf 3422871587) (lf 3422871587)) (lf 9298010295745849426076) (lf 119311441764505) (lf 139104396091565)) (node (node (lf 92919941079177) (lf 3424633) (lf 92919941079177) (lf 92919941079177)) (lf 1459221260487139394) (lf 139103053717709) (lf 811091))))) (node (node (node (node (node (lf 548899) (lf 206716307046488) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 3187075) (lf 128104984289445) (lf 128104984289445)) (lf 125908377182403) (lf 9298167940976811278492)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (lf 6241787981) (lf 7181459491)) (node (node (lf 12684861595) (lf 3375413) (lf 12684861595) (lf 12684861595)) (node (lf 101716973658265) (lf 138554572243056) (lf 101716973658265) (lf 101716973658265)) (lf 1744981) (lf 15638257833)) (node (node (lf 11476967587) (lf 3391835) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 14564384921) (lf 8855504637150434525356))) (node (node (node (lf 1679533) (lf 2072763) (lf 1679533) (lf 1679533)) (node (lf 96218878664867) (lf 117657945423896) (lf 96218878664867) (lf 96218878664867)) (lf 15503909063) (lf 105784551419033653416149022)) (node (node (lf 18143619768329) (lf 3326221) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766697) (lf 126456722931776) (lf 106114751766697) (lf 106114751766697)) (lf 8707854109071898132676) (lf 130307766132933)) (node (node (lf 6375596059) (lf 3211583) (lf 6375596059) (lf 6375596059)) (lf 34638576115739) (lf 119311307415701) (lf 59930565173323)) (node (node (lf 99517413499043) (lf 3195235) (lf 99517413499043) (lf 99517413499043)) (lf 11806208975238511067168) (lf 51133398278219) (lf 7449927759))) (node (node (node (lf 3422773267) (lf 16980353213) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 123156577386536) (lf 7315234853) (lf 7315234853)) (lf 15637979273) (lf 53332690051105)) (node (node (lf 7969822190145161576596) (lf 3490073) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 125358687682646) (lf 29140480991253) (lf 29140480991253)) (lf 13893198023) (lf 13208337187768711561254)) (node (node (lf 53330676293663) (lf 3211591) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977645) (lf 12617996333166656798742) (lf 62129722712165)) (node (node (lf 1324114368627269666) (lf 3178857) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 141300197630113) (lf 53332555816989) (lf 62129856946257))) (node (node (node (lf 10182836931263069331474) (lf 141303956250849) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228259887) (lf 128654940913716) (lf 4228259887) (lf 4228259887)) (lf 12175328513094859710530) (lf 123709890896033)) (node (node (lf 120407194820755) (lf 3309863) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 131956428636256) (lf 846777897163456660) (lf 846777897163456660)) (lf 132506252353743) (lf 66527500754985)) (node (node (lf 123708011454617) (lf 3277139) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 53332287332377) (lf 132507057873101)) (node (node (lf 57728185999397) (lf 3482023) (lf 57728185999397) (lf 57728185999397)) (lf 13356277955) (lf 123709890977997) (lf 141303419347153)))) (node (node (node (node (lf 1597603) (lf 1693419987324829752) (lf 1597603) (lf 1597603)) (node (lf 8560081976655523119240) (lf 3416479) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377247941) (lf 53332690034775)) (node (node (lf 10256777031044749778962) (lf 3514795) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 62125695688745) (lf 123157785346106) (lf 62125695688745) (lf 62125695688745)) (lf 7315628109) (lf 57731139264549)) (node (node (lf 14832378013) (lf 3506485) (lf 14832378013) (lf 14832378013)) (lf 136902151184553) (lf 51132995624981) (lf 16712016101)) (node (node (lf 29139809902627) (lf 3195229) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405471) (lf 123709622493337) (lf 62129856929895))) (node (node (node (lf 647215) (lf 138554170359994) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 126454038577176) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027382981) (lf 123710025162959)) (node (node (lf 48929945329673) (lf 3260687) (lf 48929945329673) (lf 48929945329673)) (node (lf 864788446912544936) (lf 138551351017536) (lf 864788446912544936) (lf 864788446912544936)) (lf 7449747535) (lf 129757943210180)) (node (node (lf 10805829783) (lf 3375425) (lf 10805829783) (lf 10805829783)) (lf 11584834534455803985946) (lf 118761551593620) (lf 58830516477995)) (node (node (lf 125905692598437) (lf 3342691) (lf 125905692598437) (lf 125905692598437)) (lf 106115691389105) (lf 12765570287955625001034) (lf 132507192090831))) (node (node (node (lf 10403094675) (lf 901214) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 131952670539816) (lf 12684992683) (lf 12684992683)) (lf 1044949476048404616) (lf 12986944728738600517712)) (node (node (lf 1269787) (lf 3277083) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782356) (lf 136353804124246) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040845519) (lf 131407143297191)) (node (node (lf 53330676293657) (lf 3195211) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 122060287959190) (lf 59930565189677)) (node (node (lf 127005338427555) (lf 3441003) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595480224) (lf 68725718605901) (lf 13577312605488510992432))) (node (node (node (lf 117108257235091) (lf 1157563659344281824) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 1523770) (lf 7449468971) (lf 7449468971)) (lf 129206375243971) (lf 9445746397716005191840)) (node (node (lf 1946378261) (lf 3522857) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023605) (lf 128658162139236) (lf 66524816023605) (lf 66524816023605)) (lf 16175079633) (lf 66528037642281)) (node (node (lf 1008911880453062808) (lf 3473749) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139101174472861) (lf 12691792317210438565912) (lf 130307900350637)) (node (node (lf 89464347826477860678582308) (lf 3424627) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1613893) (lf 139103053766869) (lf 141303419314353)))) (node (node (node (node (lf 11342651529) (lf 140754200363224) (lf 11342651529) (lf 11342651529)) (node (lf 1400875) (lf 3539325) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 6510338127)) (node (node (lf 118208171548823) (lf 3211529) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 131953878499386) (lf 62126769446953) (lf 62126769446953)) (lf 14832738507) (lf 59930430971973)) (node (node (lf 8117414157133615939732) (lf 3359035) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998273120764072) (lf 48933972254741) (lf 136905372803241)) (node (node (lf 55528357437477) (lf 3277151) (lf 55528357437477) (lf 55528357437477)) (lf 1581121) (lf 16711950553) (lf 62129856897071))) (node (node (node (lf 1695919) (lf 208915598770236) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 138548666662936) (lf 3288703019) (lf 3288703019)) (lf 14564335815) (lf 1008928926708973774)) (node (node (lf 88520954929301) (lf 3178773) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 125358553464916) (lf 3557187619) (lf 3557187619)) (lf 6375989319) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3547567) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 52232775721043) (lf 13355929156955920744490)) (node (node (lf 1026915284316102818) (lf 3457381) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115557171377) (lf 12765570287405265141786) (lf 131407411994831))) (node (node (node (lf 29138736029715) (lf 7382745150) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 102266661453876) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 12986944727638820388896)) (node (node (lf 10404224882845128286226) (lf 3277089) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 126458467762266) (lf 103916265447589) (lf 103916265447589)) (lf 62128917192783) (lf 127558852591782)) (node (node (lf 106113677910173) (lf 3457357) (lf 106113677910173) (lf 106113677910173)) (lf 95509714830349899919622172) (lf 1777753) (lf 62129722662989)) (node (node (lf 126455515504802) (lf 3342701) (lf 126455515504802) (lf 126455515504802)) (lf 5033730115) (lf 53332555767837) (lf 141303419363565))) (node (node (node (lf 99516339658901) (lf 1157561459784024256) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 1785946) (lf 11879702695) (lf 11879702695)) (lf 1053962173398221003) (lf 6913040483)) (node (node (lf 4093911069) (lf 3260715) (lf 4093911069) (lf 4093911069)) (node (lf 35737953443865) (lf 128658296356966) (lf 35737953443865) (lf 35737953443865)) (lf 5704933443) (lf 136904835916005)) (node (node (lf 3422855203) (lf 3408215) (lf 3422855203) (lf 3422855203)) (lf 9298023808194401697964) (lf 123709622509781) (lf 132507057823949)) (node (node (lf 89464347826477860678565896) (lf 3252619) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042086981) (lf 123709890928797) (lf 9445818464107209818288)))) (node (node (node (node (lf 630829) (lf 1153058409375531192) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 1245208) (lf 58827831861283) (lf 58827831861283)) (lf 14430036163) (lf 6376087631)) (node (node (lf 117658348617879) (lf 3195149) (lf 117658348617879) (lf 117658348617879)) (node (lf 11216124835161333661736) (lf 117660629778496) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 15906513101) (lf 13134568226422340206628)) (node (node (lf 4228128799) (lf 3522875) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 12544182333624451366932) (lf 1925227)) (node (node (lf 10773348923201055662114) (lf 3408225) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356228129) (lf 9150593986187843240088) (lf 61030076833871))) (node (node (node (lf 3422724115) (lf 17249050861) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 105564391079976) (lf 3288703013) (lf 3288703013)) (lf 14564335813) (lf 1004422578034032798)) (node (node (lf 119307817394325) (lf 3162391) (lf 119307817394325) (lf 119307817394325)) (node (lf 11289668610479358230546) (lf 136353669906516) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14027448523) (lf 61029808365639)) (node (node (lf 8191210140627843104918) (lf 3227973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 52232641372183) (lf 131407546245291)) (node (node (lf 56627600613411) (lf 3408231) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728433) (lf 1810525) (lf 1080995317913600174))) (node (node (node (lf 29139004497941) (lf 141304224751809) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 50033081278531) (lf 123710025113761)) (node (node (lf 120407194837147) (lf 3227941) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442524836) (lf 138553095848026) (lf 103366442524836) (lf 103366442524836)) (lf 14027448525) (lf 66527500755045)) (node (node (lf 123708011454623) (lf 3244369) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 66526963769431) (lf 68726792429613)) (node (node (lf 31339370061863) (lf 3375473) (lf 31339370061863) (lf 31339370061863)) (lf 5570617411) (lf 68725718556701) (lf 141303419363537))) (node (node (node (lf 810733705035423890) (lf 3219847) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226795) (lf 1917034) (lf 12819226795) (lf 12819226795)) (lf 5167996997) (lf 7181492323)) (node (node (lf 6241624093) (lf 3211569) (lf 6241624093) (lf 6241624093)) (node (lf 11511308769138242289688) (lf 131957099724906) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 5839151123) (lf 16175145191)) (node (node (lf 6644097059) (lf 3178841) (lf 6644097059) (lf 6644097059)) (lf 1564735) (lf 15101272279) (lf 139104127590605)) (node (node (lf 101716705222823) (lf 3449251) (lf 101716705222823) (lf 101716705222823)) (lf 13758931139) (lf 139103053717661) (lf 811059))))) (node (node (node (node (node (lf 141841429446674) (lf 206716307046456) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716705222793) (lf 3219847) (lf 101716705222793) (lf 101716705222793)) (lf 14295867589) (lf 9298154428528259072156)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 116560715481146) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315529805) (lf 106993846205060452603936802)) (node (node (lf 14832345243) (lf 3391797) (lf 14832345243) (lf 14832345243)) (node (lf 136901614280873) (lf 138555109113976) (lf 136901614280873) (lf 136901614280873)) (lf 48933972369477) (lf 136905372803301)) (node (node (lf 11476983971) (lf 3440987) (lf 11476983971) (lf 11476983971)) (lf 4228341791) (lf 136903762043033) (lf 9298240007368015970476))) (node (node (node (lf 13691617436) (lf 1925339) (lf 13691617436) (lf 13691617436)) (node (lf 102815948431523) (lf 119856968712216) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 123710025195735)) (node (node (lf 18143619751945) (lf 3162383) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 128655746220096) (lf 132503030833321) (lf 132503030833321)) (lf 5436465227) (lf 130307766132901)) (node (node (lf 4228112407) (lf 3277119) (lf 4228112407) (lf 4228112407)) (lf 34638576050203) (lf 121510330671253) (lf 59930565173291)) (node (node (lf 125905692565667) (lf 3228003) (lf 125905692565667) (lf 125905692565667)) (lf 11806208974138999439392) (lf 51133398278171) (lf 7449927727))) (node (node (node (lf 5570256915) (lf 141304224522429) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 125355600674856) (lf 7315365933) (lf 7315365933)) (lf 15638143185) (lf 53332690018385)) (node (node (lf 7969822186296669536392) (lf 3162395) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286613) (lf 126458199326806) (lf 33538930286613) (lf 33538930286613)) (lf 16040714443) (lf 13208364209916567142438)) (node (node (lf 35736342732825) (lf 3227975) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977629) (lf 12617996332616565440534) (lf 68727060930667)) (node (node (lf 96218610196643) (lf 3309929) (lf 96218610196643) (lf 96218610196643)) (lf 7121298999747529801888) (lf 51133398294605) (lf 62129856946225))) (node (node (node (lf 10182981046451145187346) (lf 141303956250817) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449485359) (lf 131953475846196) (lf 7449485359) (lf 7449485359)) (lf 12175328519692063703115) (lf 141302345474209)) (node (node (lf 837756402579759250) (lf 3326247) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 136354475212896) (lf 1515577) (lf 1515577)) (lf 15101206733) (lf 66528037642341)) (node (node (lf 864779649745649816) (lf 3375445) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557138589) (lf 66526426865689) (lf 132507057873069)) (node (node (lf 57727112224777) (lf 3506545) (lf 57727112224777) (lf 57727112224777)) (lf 13624713411) (lf 139103322218715) (lf 141303419347121)))) (node (node (node (node (lf 13020446866) (lf 141303956185305) (lf 13020446866) (lf 13020446866)) (node (lf 8560118005452542083208) (lf 3441021) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026937276964839618) (lf 6510338139)) (node (node (lf 1252047977422446610) (lf 3547567) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 35737416605737) (lf 125356808634426) (lf 35737416605737) (lf 35737416605737)) (lf 100344827939109294114947140) (lf 59930162520133)) (node (node (lf 12684861589) (lf 3522869) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 46734814781461) (lf 136904835899561)) (node (node (lf 55528088969251) (lf 3277149) (lf 55528088969251) (lf 55528088969251)) (lf 105565935583406) (lf 16711885013) (lf 7584211051))) (node (node (node (lf 148439304618014) (lf 2072701) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053937981860438178) (lf 128653061865496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14564253893) (lf 123710025162911)) (node (node (lf 84628054252200188107210772) (lf 3293455) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1080961229026328744) (lf 117661971955796) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 5302214727) (lf 129757943210148)) (node (node (lf 12819112095) (lf 3408193) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 120960574849172) (lf 13355938164705535475786)) (node (node (lf 125906229469349) (lf 3375461) (lf 125906229469349) (lf 125906229469349)) (lf 106115691389089) (lf 12765570287955625000986) (lf 132507192090799))) (node (node (node (lf 10403111059) (lf 901182) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 136350717116456) (lf 15906218155) (lf 15906218155)) (lf 1044953874094915720) (lf 12986944728738600517664)) (node (node (lf 50031738724379) (lf 3490077) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363446580124630417428) (lf 138552827412566) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8781650092566125297862) (lf 130857454854342)) (node (node (lf 10625612834976808796184) (lf 3260747) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570810925) (lf 118761685827734) (lf 68726792478797)) (node (node (lf 95668787273890) (lf 3457387) (lf 95668787273890) (lf 95668787273890)) (lf 9445602264933327044768) (lf 68725718605853) (lf 13577312605488510795824))) (node (node (node (lf 99516339626131) (lf 1157563659344281792) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 1572928) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 9445746397716005126304)) (node (node (lf 4093878299) (lf 3162411) (lf 4093878299) (lf 4093878299)) (node (lf 31339638497305) (lf 131956697071716) (lf 31339638497305) (lf 31339638497305)) (lf 1080987069898670284) (lf 13282196226605860044900)) (node (node (lf 1335331) (lf 3490133) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 12691900403601495457816) (lf 139104127639757)) (node (node (lf 89464347790445215167578120) (lf 3473779) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 46734412128323) (lf 121510733455517) (lf 9445818464107210014928)))) (node (node (node (node (lf 11275534473) (lf 140754200363192) (lf 11275534473) (lf 11275534473)) (node (lf 32438613270563) (lf 3383707) (lf 32438613270563) (lf 32438613270563)) (lf 1468220762757849154) (lf 6510338079)) (node (node (lf 118208171532435) (lf 3227913) (lf 118208171532435) (lf 118208171532435)) (node (lf 11215908654132681343016) (lf 136351925076026) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 15906480331) (lf 57731139018789)) (node (node (lf 1302559) (lf 3391803) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 51132995510293) (lf 16175145129)) (node (node (lf 55528894308389) (lf 3318163) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260921) (lf 15101272217) (lf 7584211023))) (node (node (node (lf 13825851550) (lf 208915598639164) (lf 13825851550) (lf 13825851550)) (node (lf 3020251173) (lf 98967321215016) (lf 3020251173) (lf 3020251173)) (lf 15638077639) (lf 1008928926708973726)) (node (node (lf 119307280507029) (lf 3195157) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187603) (lf 126458065109076) (lf 3557187603) (lf 3557187603)) (lf 7449731143) (lf 1892455)) (node (node (lf 12819095703) (lf 3457347) (lf 12819095703) (lf 12819095703)) (lf 35738222026805) (lf 52232775721031) (lf 13355938164155175485482)) (node (node (lf 1026919682631049378) (lf 3506533) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115557171361) (lf 14967087323) (lf 131407411994799))) (node (node (node (lf 46730922074131) (lf 7382745150) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 105565196386356) (lf 12684992677) (lf 12684992677)) (lf 50032947060803) (lf 141302345490653)) (node (node (lf 10404368998033204142098) (lf 3359011) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 128657491050586) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192781) (lf 130857387475110)) (node (node (lf 123705863954589) (lf 3457359) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187765) (lf 53332287348821) (lf 68727060930637)) (node (node (lf 1384489) (lf 3285391) (lf 1384489) (lf 1384489)) (lf 5570601027) (lf 68725987057741) (lf 132507192107217))) (node (node (node (lf 117108525703317) (lf 3162371) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 1835104) (lf 12819243183) (lf 12819243183)) (lf 1053962173398212802) (lf 7181475939)) (node (node (lf 6241394717) (lf 3309867) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023593) (lf 131956831289446) (lf 66524816023593) (lf 66524816023593)) (lf 5704933395) (lf 15638257893)) (node (node (lf 6644080675) (lf 3424599) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697948) (lf 14564384981) (lf 132507057823917)) (node (node (lf 97318121824421) (lf 3375481) (lf 97318121824421) (lf 97318121824421)) (lf 1459212463857246274) (lf 139103322218701) (lf 9445818464106941382832)))) (node (node (node (node (lf 147339658756124) (lf 1153058409375531192) (lf 147339658756124) (lf 147339658756124)) (node (lf 10994520702001000833058) (lf 102264782405656) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15503777987) (lf 6376087583)) (node (node (lf 117658348609682) (lf 3244301) (lf 117658348609682) (lf 117658348609682)) (node (lf 106114751783081) (lf 119859653066816) (lf 106114751783081) (lf 106114751783081)) (lf 14832738501) (lf 13134550210374361710628)) (node (node (lf 6375612447) (lf 3178813) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 12544200348022960848916) (lf 61030211084387)) (node (node (lf 95119098552483) (lf 3440993) (lf 95119098552483) (lf 95119098552483)) (lf 35738221944865) (lf 1794139) (lf 61030076833839))) (node (node (node (lf 5570207763) (lf 17249050845) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 116559507521576) (lf 4094042157) (lf 4094042157)) (lf 15638077637) (lf 1843297)) (node (node (lf 101715631349897) (lf 3227927) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 138552693194836) (lf 1482805) (lf 1482805)) (lf 14027448519) (lf 61029808365607)) (node (node (lf 1318945) (lf 3260741) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 12617996333166656897094) (lf 131407411765419)) (node (node (lf 56628003282983) (lf 3424615) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728417) (lf 53332555817045) (lf 1076488969238724782))) (node (node (node (lf 46731190542357) (lf 141304224686305) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 141302345490593)) (node (node (lf 102814874558611) (lf 3309861) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442524820) (lf 125359358771296) (lf 103366442524820) (lf 103366442524820)) (lf 132505178595533) (lf 57731273498665)) (node (node (lf 106113677893785) (lf 3342673) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 53332287348761) (lf 110016382146554406048989228)) (node (node (lf 31339370061861) (lf 3408241) (lf 31339370061861) (lf 31339370061861)) (lf 6644359235) (lf 105180088500219139439820828) (lf 141303419363505))) (node (node (node (lf 954848893111279762) (lf 3227907) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452267) (lf 1966192) (lf 16040452267) (lf 16040452267)) (lf 6241755211) (lf 6913024067)) (node (node (lf 85837127663781805736280084) (lf 3244337) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288703145) (lf 136355146301546) (lf 106115288703145) (lf 106115288703145)) (lf 6107586627) (lf 132506789404841)) (node (node (lf 6644129827) (lf 3227993) (lf 6644129827) (lf 6644129827)) (lf 4362592315) (lf 136904298930391) (lf 139104127590573)) (node (node (lf 101716168335497) (lf 3473785) (lf 101716168335497) (lf 101716168335497)) (lf 14295802051) (lf 9298167940976811344076) (lf 679987))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213a67ac78f109924ce1bf8bc8911f223c4994cf38f1e33c6309884c99df2d24594cb29136533b636e880499d71b644024ce98f161b0a673c6eb1009339627d887699c711842da4ce18ba620ca66fc85f1091337627a84f71671336e33b874b07ea1a6a66cc6fb10b2205a5a4c74910692d0e33b87450dce1a6a43dca0710f521f643e83f31691052e0a588f9968600ba442c8f908c622144a94cd78e6e1cc4240846299ab01741664bf180c22fc2669c79b0d85334617682b3066e0b2a667c4f10c2614fa666c7050d9d332e44d801e99930d241768cc7911220da595cb2b13f533162788cc380c2146a43cc2f3101121de43c887699830df419a83cc997f2cac4b54cbd9402223428d4889941e22244fd8808910f20cc4438a0a99770d2441b4cb980c20b3265bc69b196b2cac4d949d9805e1ea4457899713b132ce230845b167132c61bf8852929728144a5437787ce124c207437586ee00841ba4caf8bfa304a656c6750cee2be43d58afe987313ac61c4bb186da2ec2655c49d09321ab2654c7b3039a1b42653c1630bf219b2652c6e3084a2be263ec42918f9328e25180270bf21e2206ec0dd0b75328636a87b3039d327e2c185951585327624f840e99371ecc3fb4c99825a04dc1e649c9912227244f4872f0b52200264bc30b02ca032264ac5970ce1324e1b482de9923108c3674c8f8c16315a5b0c7b316c132364ff880698af1e2c426490f921e315c4034c8b85560f22644cb531009321e3fc82790fdd221e44389f9100932160d08c83838e083a640c3bf05b931fe604880498fb1ec43674c7b8e861ab263cc015019131de306864e98eb17cc639c40b0a6131c64068c6f975227e2636c309103125ce44889730a7d31ae2cd881a98d30dfc600497793fa25da633c59b103d2d1e5a3853e98cb285c4b94c6396e626ba493c02f071222b44eb892698c306bc38586ae98bf16242954c5d835e1c2c62dc7610d5d22f645e8a0511a130662558c1898b310942284bc585fe2f1262bc88f140531561ab82dc98a70bfc15583c698a32664458c02f110a22c2627c33f065531363098c2692d325a4506899c98971ffc28e4c498c16194a623c775004d23b644788ec91d327f44744c458e32206a621cc37106d31063b98c3f88161ab261ec7790ef604240134c3b8ef21fe261cc7750ff1304e3bc8c12986f2ca44844c35965225aa619c7910cea1b02618c6750d8930be33a87910db61b0a616c7a7109d30ae21286ce9853183c613c791109930961408036984722244cf4c218df6205260fc907125d307630a8c1b8ca63066256884c982f1e944264c1586062062483ca0d120d26c650689b098271dec01348c593462312608c7131029303e20586b0981b1e6c3644c0b880e14a2604c88913f5231e50288c6980f27ec4fe8930980b214425c884e980700bc06b88a91193281c4644c018c2621425ffc37d10a12ff63cb884c97f70aac1e74bf985b61aca5fbc61910a12fd63cc884e97e710340134bf189e21472475c339106d222e44588ea97df20044828a1713d12fb620185288eff1dfc0134beb8e062fa6186881697cf1e945f2c61510992f8e305884c97c320dc5efc9f917bb28345054bdb910e282c41b4bd98afe2f5e434881497ab15e440c4bd38606205a5e8c58310292f3e3e18832979b1c645d34bcb8e322e925e4c60f10a12f1e3058850978b0aac1e84bc38f16213a5e0c33706512efe42e8bbd8e32205a5ddc88f121d2ee62bf8b78976b2ed44b44bb7920e2ed64438bb393f220225d8c36b004d25be4fc8a0d120e0b3a446c88d12dd2ebe42e8818936b26d44f2896c975b0b3c5d5c96f134624325d4ca0d12d12e9e2c1881a974b0c1c40d4ba39696242a5d0c67d173f1e6c3604b9d8f22213a5cdc6c117332dcc4fb4b9793f627f44f04b958b8620da5c9c6750d3d2e462c5881491c727d44714b8f865224564488914971b14fc25b884c96f710945bd4b8b8e12102c2294b898dea20525c3c58f10292e161818b8390ce205a5c0c4250da92dfe455894793ea251a5bec67d10012dee2bb854e96a32d444834b7990ca20525bbc8cd11eb275c47a4b7585660cfc1654b73942e26ea5b8c6750d392dbe1b2802696db15e42a64b6b84c2087a5b4c3d508fa118c1fc894b140a24e25b3c6b10d5e12843bb802696cb132c5ac4b638cee1d143984b618f6200da5afc6770e921cba5aec6770e922ccc3978a0916b7285c4e44b59850a00da5abc6770e6d2d563c68ae096a726c45a8ca0d13f12d3e514806114bd27064f289c0965f2cbc0034b4d80a6146a5a5c88b13692d1e5a38972969321ec0034b479122259a5a2c497004d2d0e4548b41803e2cfe43e889c967b21e402d887790ee001a59dc0631673001c00f8877140a226a59bc02f09b21dc64538a0512b11dbe3b8876f004d2cd63a98b33869220d2598c4250a952cbe017887b140e22a2596c8a9005d2cae4198b299112283a593c9e9142e27da592c6e1100d2c8e3738806964301e42964b1f8dc2201258ec1af0d612c6e53186e114cd2c661768a6e962f29bc58ac2f714712c4e55b86e115752c462aa8b09161f102c2944b0d961a2bc457c86db16052c365868aeb0dc22bba586c6dd0dce2bda585cac50aba2b7a584cb0916162abc2ae8ab29617158c2ac8ac296132af4566855715cd) (q (ReplayFast.packedGroup 6 0x65c16549978b1e2636386881a931306545b8492b8dbe2e8a00fc92b003d001e495800691cf24ac473402f932e00ba4a8c99712a122664cb889891b3275c46c48a193ae2282441c9d7110522064eb8880929f275c4a7493f93ae24fa46bc9f511ad22be4fa88ae90ff27d443f497f93ea25fa488c9f5122123764fa88dc917f27d445f48b993ea22e244bc9f5112d1a1e5038686857b281c15e4985940e27424c1ca0713192536503894c91e3281c47848b7940e22da459ca051165248e502892291df2814477495593fa25524bdca0d1b2d25965068984922f283448b4937942e24da452ca17114924d650b8982915b24d4456491d926a247207fc9a301fd01264d1804892c7268c4c44961934625ea25dc9e50975123e4f2848e87c727941f1418193ca0602400c9f31001255e4f8880092ab27b4400493793d22002481c9ef10011a1e4d2868691b726b434348d993521a1a46bc9a70d0d233e4d586868a07259428148b392c2140a457c9630a0512ee4ab84ba891f255424743e3926e0f8a15ec9030579060646c8180915b236c0c048a591ae060207fc8cf01fd01264598048805f22bc01748a1915a00ba00fc8a5003d227e44f801e9107228400f40079106001a440c881000d21fe43f80069c5b1b8436c86e5149a38ae0d78c0e98671b6c6194c638cea318a65ec2f319792c464018b109b3b19d46ce4c0d8cfa3032633c31118cd38a637b83909c4f1c3c5f44dd586223752697c6df1a5d32963768ca4994f218c6534e258e1a2e9a6e1c2ff1b852dae11a8b6a9b13124c6c44e238e1e206a710c14d05d60e8a5bec78f109d27ae50689eb16f9387e0af83d09c3b133426087f69c371fc426187f8939f27944e74e199c16202270bc1fb089938562be854a9c2700540654e11835a009a6fec619109924264fe890893971e0c3f948a9941a272a44ece010f4200bc4548a07113a37f43a8874f003d383e3b58e0d88121ad2705ca0b13f1382627c8aae9c0f01540574e058eca1d9c0134e0381f620da453c8a7005d38062ec8dff86a220da6fec83510660d441a785d7003d37ee30b88509bf301741a882cc9bef03ec16648a3803e265c4514df58c3237ce27c853e81c7038c0074df18e8e20d26f7c5c3156137b63f8849d0fed37ae09883ce9bd3161c40c4de78c1e33d26f2c1630799378e33a8ab490f721ec0034de1852e2cfe00f8b3f11f9377e00f83f7113e24f64fa893c9bbb014c166493b940e24ea633c71918cd376e02681030101376600a80c09baf1e2c20886ce9bab00542cd80c89ba7170c4194dd18012013c1998829045d282e5068a0b1069373e273866a9b9b183c6e5c79b10991dc626d8771005d37266b38ab09b8f12742254dc588021ab26e1c1af18a93706305854a9b7f04ac080816893bb0fb4268844a937727744dd4dbd89f22ac26ddc86b09da1fda6dcc7cd106a2f744ef4c4788121ab23c1c777188d1e063c080250f0536de14b802f114e23ea4a1ca05128536d634e86a30cf20fda6d9c6e91a1136c64278daf86fe29ba6d6c02300421e121c8c4230da90e3e1c88031071d36ae507899f0bb220dc07a864e9b53188c4284da7866620a46d2c27f045d368e2fe85fb004d17e62fb85f9004d368630789fa9b3f155c6824d9d8dba201c5cc86c49b370b8416e810f00fd36665498339154d365e4f588009b2b068c3574d938e0e1ad26c8c25306e5363e1598a6c9b1b15e42954ba3832e2e8c6974d8b8cea19dc57a48a7940a229a5d1cba3059536261f3847298c71b04631869a9b0f043c6094c239002308c29f4d85805e022c45689d71181360e15982ca9b03028c67f4d7f8e9220ca6bec743106535ee14a87d29af330d428c496b93fa25aa6a1ccbf0a3126ce4fe89b2918727f44614d2b8cea1b7c6954c338ea630cc6a188329aef15dc5984d758afa19c2660ccc1109d35ce1be83cc9ae31d4c4194d69941a35a26b7c197059d25e629f86c1138225e26b6c701103535ae0e486d09ad3282c4194d678c1e21324f1c9e513c5359630c8cf49ac720146b0cc6f0a31357e37b86ac9abb1c2461f4d5b835e1be43584d5993f2202a6abc7451aa5355638487f89aa719dc34e48ab915600ba5cdcb9b1009354637986ac9343268c4d04d4f8e8e20ca6a6cbdf1075352e6a3864e9a930cfc41b4d4798ca266a6a2cb230ea62caa6a1cb73141135063fe86c29a7f28545dd82ca93bb285c4ee4d3d9656201a69dc64f1a7320dc69bcbdd133934d63c68d338cfa1b02066c0cd0b5d34c60298d3087370e6c32749fb8ad227ea18ac31500f20c62698c3ed0a5934be0cb8b709a5b315c3fa4d2b832e1a7a694c5631009349e3898bd096ff2dfc0174d25884a1c042c184509a47158c58f4d218aca347e0a6864e9a3b018416749bf93fa26fa68dc701102922465ff83cc8a2b20044f48891120a26bc16785150d3d34662b38d1780c22ed65da851a997b159c0308cbd101534561bf88509a27159c17c8808984725d450689ea93f70be40a688090c9e308c4fd4d11866a20da5a3cb4719fd343e0cb82d29727065c5c94d0d8822112a685cc6513ed342614a87cc9a0f1e2c3f94d0589e21462681c307102d3406309864c99ff13c428d4cfd8286194a644cc890d39226e00f84631296226a67dcb530d392c9e4008b27101533e63c78cf786fe) (ReplayFast.packedGroup 6 0x1a247248c4115ba2ba45358b07159e294427c82b305e2157440489f9120e259446b897a9883390452f8a5d104229946208de714cd31064108a6518823a0e6b3878f0f36299c3798a629c8339247208e7d909a20845648cf50f362b2c73e8ac69c83392474a8e411042292c33e8cf5149239f45264e419c923a547428965120e1a247418a7510a20e141c3884d0ff6141446b882115c61a0c34287290f4216d445580d310fd235e178885106fe0e141c3884d0ff6157440489f7140231944d0853f0a820f7c35e84b71cfe22ac0c68e4111ad3a561598e95148a293c521855d09f225ec4fc8e4b10113a561598e8512f613e453a4e8593f23a0c1788809100e26b42ae86d918822b92741c84d1d3a33d43cd8b0315f239f63b986f3187d04860908a78851b0a343e84e4190fe1ca473e4121863604842828e491d063a1456e8ae914d62c1c5678a5109f2157472081971a2a3a7a742ce491d0a2b345208a5b05e21bac7208197056627e44d8890710420b2c428884d15920cf419d8387070a19dc3d08e918d3a2cb43a58b409d0b39247428a3714be29a452e89e50dd613e474888051ace27e44fb896512f6319415c82bb0a7e150442884b7024e0e1419288ab0b6a0f6c43f4e859c920acc7428e9514862b6c0cb82f10dd639044fc88211362241c56b869d0596214442687a10e961d3419e8ea5870e3a8e1c288f89d2b28e415984f9126e27dc5408e4185e23902742ce951c9219dc7428ea190422b5a742c6771d0a3a2274fc9f913ee2804483896518ca268429f85411cfe2142742c6771d3a15747424e9d90422bfa742cd15032e19dc3fd85051042214457f82f11c8227e44fb8a01120e259463289a11d0a14fa74ac2b3148a2b4457384f905e2390441089f915c619dc4bd4e839c9229cc53a8e831506155474a8e998abe3a6274dcd1b15493a6618d8e2f1d2f22f450e4e9590422b8c4268cf50f362b946108ae09d0729dc7418a529d27213467a879b14ce1bec5314e918cee3a3e4108a649d1b31a452b4e8b81a62ce2741ce8314713a264108a4a9d073a0c60048bd8b2622f2743c821145d3a0e0cb82b309f21414741893712ae308c4cd890512c2258c4d18e858a8239fe0938385109a12dc45088a71176235474285af0c9e033c73f4e85856617142e08ccb06760b446c1803905de019a741ca830cee3a064108a7c9cff0c7c0a782ef1b0539f602085b49cf30e1442684b716fe1062735ca4315b6065c17888091cd627e2003c3f9000e250273ac3df0952146c28c805b090639d273bc2b312f52a2e7248850917b0c3c40c41219c9222f45468a87151e29545458a890b7e13cc2ab8e791752259428c8cff0b5e16b41f9806300b60484632899b10a22134327811d096609cc72bce5701a9048629f85411cee04844bd80d5056a39ee43f88ca9cf32a1c5468557151613cc2df8975133a14fc2a0864d0c9e214442684a9023609cc45888a11292257c4668e7b0b5e261c4b585191cf20fd43c884da9cf7046c02080eb01a939e65438a8b09e62a342df851907e6106245ec8bd14a539de33a867b1cdd22f653888bd14f139d61fc8939128621dc738c681083139b61c2837f1cb139761c28d84917b29d451c88bd14e6155c53b48bd9c9229cc53b84f3056616fc7388975133a14fc2a0864d0c9e12a408d8e5d05d20bbc45e85af130e25ac7368954917b046c06780d3029e22f40454e5d8952065c2798e750cf219ec736896712e224d45dd85af0b5a360c06780d308f63972736c67b0cf219d467f805b1cd939d60cb84f3056625544ab8801130e22345dd85af0b5a33fc4d18d83019e11ec030833b1ce7053c44188d49ce316fc27982b31752241c4b2897b0a3233fc4d185af0b5a19d433c867b0cee0fd4031806100b60344737853f18ca266c326864f094e253e0a78465129e2352737c4af1cdb106400389489cd70acc5d4890712f60b3c6c186790cf6018c02d833b10ee332c734c5d11ccf0fd428c4e65956218345574e6391a6053a72ac6791ca939862df8cfe9cbf28a472c8a269cbb0cec59c4e5b91a2053a72cc4f30b7e19343278c19114223540a780eb01e616bc28d896b130d395e4648b2c9cab19ec5974e53929a1192728c4f90a81393e3278c1d0ba223e2726ce4d05ee0bb451b4e4d947a0bc452b4e4b94720bc452949a3866e268a724ce4715a218645614e478c1e184c5604e4595ce170c56d4e43898213242284e419012201c58586eb148a1574520414395ce2c0c519864f0c9a05240a184d589ae135447c4e3f887a110c3f94e3d80f60d9c16f4e3b94720bec50e4e3994fa1d2453c4e37826205a271ac27f05060622719c1cd0dad38c637e86ce99a719f46694e2f94da365e6d78850974729fc67a8a7c96ab1e343974a179b161d2434d4a058cee1a6a4f7ca0515fa1d245774637806218ea31ac637006618d24f4c9ef13d128365aa8ae2940f1ba43768af085eb28e417a8a1c940b1d1c3a98aec93fb293c54b8a6913ae2bc24facadf0ad228aa4f9ca791356294a4f7c9ef1586158451449f18a5a044429449ef8aba15a451249ed80f203124d4c009135127a65738acd0abe28ca4f2ca5f14b6157453449d7867e1d4c4d589d1986e20d24d6c6ed100d26ae0cb8b74935301cc4d3c2e105be095c0da49a58b1e35b24d1c2b305d2))) (q (ReplayFast.packedGroup 6 0x397c5964ea389e620244fc8ba912ca14642d785ad10a22134068847d09663a8a735c7ab0d9d04860908a769cbf0e14661c7a3109d22ce14487d082430acc45981211472397c1788cc30c1e185c30a8ab115ba39ac2b18ad3101227e44ff8a011752241c454888b13423ba459688ab114e234447d8ebf12f63bc477a8a5d0a32146c1ec806300b62d0443f848302ee1954668814e9deb17542e88b409de30bc4759c2b31d653afe44b8ab10ac60bc415987fb09ea13dc43f818d19a20b3c6c1806300c2143419d814f16821954268847b09ae004456c829b0e1207ac4108ebf02f22b5c3c58736998728e41788a710ac6202450089a1109a3bc47358ad315ba1e2c4108ad719ea1e6c56c8cc315a939ae1788563101227e448389b110060acc0cb86eb1cd63bce167850f8ff6143c34f4ef190a20dfc1c283871dca3962777c183039d397e5418ed31cbd3bb61ec83f89dd7161c40a88190dea1c1c1878ad515b21e446d84ee9870a213c3d18ea09dcf06340c98cdc9cbf29d4540884d10a20dfc1c28387056629c427985bf1dca3b742aa85871cbe20844cf899d145e25544b287290b593b962df84f305660bbc0308a5d12ce25c449a8bbb0b5e0c7c1664ee385de2eb60308bad14b93b862c18e949dbf13d427b88769dbb20645378ed9861e287274ccaa30dea2a92747c6751d35330e3798c2a94bb159466148b3916629da46bc5771d6922ce74c8121116629845358a5d11ae3a3a671cd1514ad235e3078a3711ae29a43758ce31d27392c4034ce38dd619dc28289f9136221444268387070a1e84455893d19c600140c7869d0d3e1d2c1fb4ce392ca3a4c3ff82bb064a338c43f4e939d9a25ec744c50110fd235e3078e931dad22ce74c812111663a2446b8ed915e63b6e4108aec9db33b643078ea115b93b660cb82f105661bac40389f9120e0b2c428831f1db22b742bb8907059e014c4b2852b1d6a16f43fd85ae9db3065c17886eb0aee241c167805312ca14ac75a85bd0ff616bc75048d79da6235c76d8b071db22bea76dce9d1d0a3b662bc8d1a91af2a0c74e86b71dae1c4c46b4e8991663a2452848b3916628e276ac38710a122ce74c8121056622cc76a860b0c1e2b4c56d8677032e15e476b854b10321b6420882e71d6a26f45cf8d7715a93b5e2bc88149dab22cc67a884d0f3615dc76a8d1b1a4e2bda76acb031daa2be2459c2b30a0a14cc1788ed70c1e2b4c33b81970dd6201c4fc89b1120e25ec34e869f05960b3c01f874b0e9a0f5c19e88b319953b5e76b86d90dd61b9475e8aea9daf15dc17882b3100e27e44268cf50f363b5c33b81971d693b5e5778aeb1dab1bf475e4ed18b7a16c275ac9b1120e1a7c69882ce9d33048474c8eb50c163b545748a4515a22b9c52f882105e2187430f8ae31aee3b445704ed59d6a3b4e3078a749da31b944038ecf93f206044ff4ecd8d063b2e27f897a9d8b053c32a418193820acc33e897b0a0213fc75b86c30f3e22ac43f821d031a060275bc1bf037a2cba75ac1211d6a3adc57d884d0f221e6c5828b011d731d846ae4eb78dee3b1275aceb91d6e1adc428884d11ae0dfc3c5879b0ee61fbc3f88eb51d913ade75c86b71d6d3b264108aa69d73345475c4c0f8316303a763ccd103c60e82762c84d0f1630aa75ecd7716f630ac26681390c713ae675c884d0f1630ac75e4ec38d621ab4760c25903653afe3b987ee9d7b21343c58aa511ae1dcc3f787f11d6b0aa46d18cab1d693aee14a83a09d731bdc75bc70911ad3ad65d888489d670cec758c19305953abe0fa81f302e2071274cc1210af23a5638688149cff140427f80d1165d39f64aa85ad0b5e372c33f847b094e033c736c4651296332a46bc84d1d2a33d43cd8af68243048446b8a831cfa2c247248e7f155e2b345208ac114b62b0c27985bf05e220244fc8a01175225944d0851b0b5e214403080d11cd939fe7248e7d161239fc4108a751d3229da755c2f110113a6627c884d0f1629c42df8ba30ee61fbc35684d107da19344b4851892e725cc4fb4e839342193273fce7f14be29747418e8e9cff1b641598e9909f239fc573880513f227dc4bd8c650a7e213435e882115c22b8c3798cf515c93a6636c8ab115b613c440289f913ee25ec632853f109a1af44108ad515ae1bcc67a8ad89cff1b6427c88511d560e1c1c2837f0d6e372c4108e7f1d322bfa755c6d910a20e1c1c2837f10421bdc7554ead957233d455d4eab89f22be473f8e99900a16fc5008cbd1342396273eca7314a620847248e7d0aaa346c73f855715c6372c5704e7f956e372c55c4e7d94ea29dc4108e491cfa372c53e4e7d89f2392453d8d1b0b3639fc4ba8ba9143a39f45384e7f94f613e429f841118ae390273ec0611b2716fc28d48d78242235c5418a531c92364c4108ae31b9639fc5704d939c92364c74c8e7c9d530a5417483a09d4f0c3c40f4d939c9239f46c98a749d3f035c0338e819172232a6c9ca3918d23a046c98e7f8dea2e1a6c9cd930cfa2a9467a8af70ee61c1c356840d102a2ec429188489bcf1e2c3f74d9389f20acc2828c2312f624dc4ab841112ea267448289630a8221444268e7f0f16062c7208de71b263a56742879110422bf2742c82115e9364e3b9840b1b25379e67a879b1bce2bda720c6f50d9d379e3b98c418e0e1aba46bc5050242) (q (ReplayFast.packedGroup 6 0xdfc1c2838705663e5479f8b411d6608ec482832f18ca035c27e80410a8107ae6a485d70b7a38041bf8385070e0cfc0f58acd121e2b1458888af901227e44838eb316822cb430a8f3e9133101429441eb923235242eb833f106a38041c283870b3e0acc4578ddd0c82213444e81eb065e08ec5a088a3165a23dc4e9879704421d7c0bf8bef135507ae426837f070a0e1c159833f1f2e242c482888b126e3e640c9875d04823e6c06b800100063e7460b88cf11b6226447381c503d53e7601788ab119e225c35f81ea9f37232c466889711c6228460b81eb02fa07127cccb411146220c47088fd165a274c4668c170f2e035c14d875f0002065c34581c503d93e5e1598eb3059a220c01d88cd01ad37766a485bd05660cfc6ee48af9a9216f419f82b3115e37765408a71101215ec4fc89071bba14aa457c9191a92175c19f88351c020e141c382b30c82213444e88af065e08ec451888311ee0884281c001000a140a457c385070e011c06b88cb119a225c47188af1142220c0028c1703263acc12081c51216222c0f54f3f933e234c79f8b2c976f2edc7784f95933e233446388a111a2185479fcc19029e194a73ac1211cea3cfc53b4f938566283c504890912aa2454195832902fe1cac11080190326035c7c8c05b05a13e3e6028f8985660cfc45088a7119a3e246a488350bb617746658b8f9d6608ec5c789049f130acc5078a09121224547c4832a9f1b393c63e8c2b012a3e2e3d980369e7f167c159833f0ba635245078a09121224541958329109e2144600826d0c16185c30a8f3f1f1a15542b28f8b14822284466854b1f1210941738a49103a1e443898a4c9f17283c2cf833f1f1e0ba47c58a1c9f1f09b448482b31b063acc1668f89031a1424466895511ea1cac1104f8d8ba6352450488510c2a185c427833f05662454194826d0656283c484896b0b3e3de44508b2d119a035c03182d10a3605cc7ac4f8b9bd229ba7c3c06305a13cfe30a86170ba635245078c091e7e293c7258f329e7f167c79f8f869f130acc78982cd00b6035a7c3c5d31a92283c484896b05660cfc59688c91ef2035c03182d10a3606347ac4f7989ee016c28d4f738ba63524507896b1426268448482b3067e360c7898eb3059a063402d8f729ceb04847bc8e7514ed2e363108b8c9f0b12dc29f4f818c42305a73aca391b5e3e041778e750aae37a450e4e759f020bbc2e98d49067e28745048a1313423cd45078977121225ac1598e75032e0b4402d8de90c263e0e2788e5d0a8139d66f4861309e2193429f8e75126d3e062e98d4914262684507890912d60e141c382b3067e360c7898eb3059a063402d80611ee6155c7bfca1d1b5e37a66f48a729ef328e47bc8a769efb0bc4159833f13f227dc5ee8907122e352441a8ef11b063c4c166848d031a016c2868ccb113e21fc49b88c711de1a0c06b8f7b84420cba7bccf371ee93dde327884d0c9a04fc25683cb079e229c12988d106f603a40a74f758ba635245078c091e662a027b9c3ef1e6b185479a43ef914e0fbc5964f7189aa19327b7ca670f22298a7b6ca650f1e299a7b5c6fd18553da62b188a7165a3bd47b48f5917693da602f805707df332c1f7887a9ecf25345964f65884a154a43ecf63126e1a7c15c887c9ec719ec33c887a9ec3184c78b4f5f95c21e6c5714f5d99fe122428e4f5b9dea29747acc4f509ee21ea7abc041011d3d560c3822c9cbb0e1c72e4f53910233420f5c01103d53d162b1880913f2241c7598f13140226840c688811e8a0e1c1c2884b11253c6619b8f189ea3166c74a4f4f926e26bc34e4f3785e22a02727c585084a153a449c5631e6e053c72742718566158c40489f9120e0b3c030805b1d663c4c50089a113fe222c48b884f10a2185c30a82711e86229c596889311a223ec66588c91dea053c06b86550662135c0bc8011053607aa138c26704da09c40f5833101ae232c7a6c89700213d2e133827103d93d2613688f89e8f25ec28e83d9119d3d0e2b1880913f22ea47a148818ac6202442886150c2e213c4fc89071e26245c5d4818d0566220448b8ba9032606340cb82b30ba23bd477388a3165a25ec3d187a704da233c1ec832905921472440cf41110213d428c83d912f52206440887f119a22ac06b826d06613d162b1880913f2241c7898ba9109a213c30b8615070a3d0e45388ab165a332c77a83ef10fe3d0627b805b17690fbe27a83ef0a313cfe2b18a809e7b2eec5018f3b90122a0279cc3ed0d653cde46888d3114e3bd479acc190c993cce2b188089e630f7c73c4f2f959237a45174f2d8b06346a795c79115493ca606b8b7704413c9e5538cf515513c965518e990e0e1e445544f23954e1e3c5544f218cee2b226f4c30f1bd1078e3e581e30f9d3c7e2cd8d1a9e3b1c1c40b4f1b89ea1a0c4aa4f1980c2388460f82cc9e2f13c42a04f1589e22552789c2b3067a3c4603182cc9e1f04c41e64f0d859a03b41954f0b8e62120439b4ec18d621ab40c18ec09e1323244788221065e00ec06b4f0791e22cb2782c40b0a5d3c0e37986ae9e031d5426b87ca9dff19dc3a587309d2319dc3d18e909dfb053c328490f832e1bac4878d829df7065c351412182423be64118a829def09b46014ee99a2a2a6a74fc03b1d3d3afe2c7852a824304845294e5f8c3e1874766868510f6) (ReplayFast.packedGroup 6 0x13fc2d64faf821a032a7d6c8091f5715543778a789cdb0acc19f8e6d17922ac42e98d4914122454194884f10a2301413686171f1139b6538837f070a0e1c159833f0ba635245078a091426242449a89a11e263acc166806114ea183c279884d0b5a2554259872907c239b423d86511f53053c7d3c8a711a13dce7b98ab1157a170c3078d49141e30244048807109a2c2436c86e50f1630ac55b4f73870a0e1c159833f0ba63dcc6a48563141e282456d8909126a183c2798d83059a21342d68955031a016c7d2c4b307c22cba7d1c127023a02c27cec6750dbe1a7a7a4c1231f2d39d601d803f065e25ec1358b10814f029c53b4b8f85660cfc6a48835091a2e3c4c580f101f60cac1668bd5921224624c5c5df1106263a46cc48d05660cfc2ef898b1322263c463801f1d6608ec3a8890517760cbc50180d7100e000400180470dca236449b40a79cea167c09080a71f3a28fc7a4885105ce184c5208e4b17aa293a7a4c8511e1a0acc19f86170c2a3d245078a0912122454166832b0652213c01d8ef69e93184c52086150c2e182c786833f1a9220d42de85d70c823d244048a4f0af23b5c2948fa18862152a7a4c2b313f2241c48b8d830652213c1228f489f3b29c47ce82e705e20bbc4288f9f8c262a0470388189f3b3c347ca4f9b90a23cee79d8f0d85660cfc7864f958b3e0acc19f8f7f141e28244848915059a0cac428803b0c2e035c46588b91e7a019a7c6c56910f13dfe79d88509e1b38045078a09121224547864f579e7a214279fce01186e37e279ec6150c2e0acc19f8f3b141e28244848915059a0cac194884f00aa3bda79dc6150c2e0cfc6a488350bae2e3c5a088a3165a274c42782b3067e1e8c136879906521d7c48c890913552e3e1598b8e9e5f2af41788e971012201c2b48b090db21b943768a23156e3e3455d4e9785660cfc4fc8bdd120e245c6a48e01065621442eb86171f2d029e0538a38919f284c4d0864e814f39d409080a7119e29c41778e971b5d306e3898a7e938f2d046ee8b2c919f048473a8f37014d123e450848f1176000403346bf85521fe2269c79b15f10fee029852a83e7064c16840a78082029c0f9833f0566242416680530aaa29c4296840b13e507ce2aa859f1232283c1fd8d4912162414320888b109a167c35f8c170f2e07ae53f8c2114f5029e2cf88cf03d60cfc1598909059a01546fc8d83031a26ac75988e910060e141c38c1b1422282450989cf122a268422c884d014e3e5c665832f11de134c45340a7909a0dfc1c2838705660cfc2eb8f350c9e19340178b2d014e13544728901138e07cc7844459870a0e1c159833f0c2a212c4558b2d10fe2d0478484590e9e1a0c3974c1b867e0acc4848df913563acc1c283871a9220d42eb8ccb1146229c4e98615109a22743cb875e83d7242419f82b3059a200c2cf8c1b142626840f585d901e6193c3098f7e9c0f15e42c98a2483d7306c50989a1141224544848eb306fe0e141c381eb1bbb185479a8c190bae39cc32941eb867e24246c1818d13560acc1668eb311d2228401788ab165a22ec46a88e51202271c44b8b411e12019c0a785d7007e19544aa84d50cfa0a6c00881ea98370cfc4848d83031a0acc1668eb306fe0e141c38d491c0220d42eb8f9719962d0444188ef11a622ec0a78067007e229c4aa861516220cbc48d89a118352c463938220919f167c48c8a0f07f6242c482890d111623144678d490bae0cfc41a8e010b3e2c44426859f0d7e305c3cb8a7114fe29ec2c78c208d7f0e141c388a1165a233435f4b11870a0e1c15986150c2619144508b2d119a23045a0823b065e035c7ab8e06919f167c1fd890b111624145078d490bae0cfc41a8e0112320dfc1c283871f2a233c79f884d0d7f35242eb833f106a38041c2838705662d0444e819304761d74120832f01ae011c0008003126e1a1c35c86bf03d9233e1bf8385070e18543098b2d16821d444138f2f154d0fee5078b1080830cfc1598041141e242416680531b06062c4d58c090b3e3cec467880707f61bb40748c09100e1b646ee4e6388161ad26eeca7916ce29fa467c555157a2bc4377c40b0a590fee19f8a0f1212360c0c689ab05660b347598a131342282448a8a11070a0e1c1fd85d70c823e5c5a08ccb109a0cbc59688ef09a71e8411043fb8ad20dfc1c2838707f62d044698b2d029e185460c865087f715a41bf8385070e0acc19f83fb109a123c26987a10ca23c24731448f91422cb445d8f0900ce00fc01d89550e560cba1fdc569070a0e1c159833f0c2a191c45088b1165a22ec4a08f0900ce1d3c001803f00760fec4aa832f0e5a123a0f9c79b053607ae37781c503e501061c2838705660cfc6a48e010b7a175c02089091812360c75982cd13560634451888300a622ec6ee85550c82233c2b48067000600fc0f58954919f14ac55e41eb900e1b940f588ce9bbb0acc19f82cd00a626ac4048abd1e0a2bc2020c0411e7a37727ccc7090d5d3cf62b48a809bbb167c79e8b11923235242eb8e01070a0e1c159833f1b063acc7cb818d1682228c1978b2d11ee185411081eb913a2132020cd490bae16f4700833f008207ac5198a23121e28ac4578555161d22be1bf8385070e22ba020cd490bae0cfc41a8e010b3e01042ae8a8091cf360c75988db831a2ce2020c6131232)))) (q (q (ReplayFast.packedGroup 6 0x396e2bc8d8d0a523b9c03e83e50b76008c41384c508e501060208a8082871d84356404194ee392c51c81431ed2396c0208bc91e5d3da62e98f331d8f2f7c6a440419ee63dd40204e5b8286396c3078a750a0a0104786850500823e5272dc505067e243c1598851008229d42e18d49141e242460482cd00a63eb225dc5c51cb511765a08ccb165a21dc3cb845d097535be0298d6e9d430dfc19b8e209ce30cdc7634b938a522c3c1f68b9315e1050e0a18a769cb7033c2d74d178b5e11fc2da414382862a024cac4650b69050e0a18a828b831e844ca41439472050c68b8851109a029c1788ea11ce21bb43cb880713f2280448389a11de23da472d8fab067a0dfc1c283871d2e228446a85c114e93eae17882b3121e0b340298faa9dfb135477e4f6985e21bb440389f9120e3bc450089a1056617b472d85550a56014c1678197161e29e2738c0a71a2e39c2750ce7105e215a443c89f9120e335450089a1176e21344288cf50f2e208c7504f45810e21ec27d897b07be14fa77bc8211591170626a8b41029e17043284ea1870a0e1c26a8e970c9a2d042e08ea09dcf040c026807c9cb721343cb885106fe0e141c38e5a9ce339c44284e5b9cb622846fb88d51f613b96070800e9d8b29bc4308a7e9d23208c53a4e7194fe21846d74df7856637da68bc60f1df229d24cac1970dd63a420a1c14314ed22be37b8c2a91270acc166832b0652016c0928ef691033a5c7da8485168109c61c28387175239741f788ab114200144a389950c4a13c42a18e7112f5050e15980a7112609c4428884d070e0e141bf814314a2290c5278a3f147a13cc2df856310c2293467a87971d2e253445782f31a2d050e428837f070a0e1c426888105de050c55f8abd15622a6c2b4887910c22edc4fc8a011576241c4d0879719aa3a5c5a084d50b8219320a1c8511dca050c56d85d50ba23b9a440c88114e1396e4288385070e21343cb88a111aa0dfc1598fb11cb60cf4166488191022a02457c4f31cb2267c4ce896b12aa259428c85ad07b211f423248818ac63d12138c60f0c2e18545218add15622b6c2b18881176e3aac7bf827114020e141bf8e971342228454f8ef511aa21840a78ad909aa1952449c0a7115e3b1451c88931f6e21441bf85d50ba23b9c5838aab10c22c0c67a8f47904e2bfa773c0610aca0bbc4288385070e21341598879176e27e45d48907059e065c0c68f691146305c3d08ee71e8d224e4498a709bef0cf46fb4fb1829e135432948938baa2a04428837f070a0e1c2b18bb711253b1651c8ec51f623ede4118abe9f6b212c74b87cb1f6712345a04fb18b3e22047d2c823160d3b167628a709ee32cb4771c8f104413b162cf8a810c8218545db8ef51d2e09c2457c59f014e22bc5408a3914e2158c7718f44915f28e44578ec514e13d4e11083309d8b167c54088818c2a185c7b48385110122be538859f1502158c7bf88af04e30bc42b18eab13f2241c7a98270915f0bc47558a011342302430a8617070a0dfc6d78a8310c2229c4578a7f11a2135c7624ee390a20dfc1c2838705de050c55f8abd153615a443c8bb710c227e45008abb120e268466a8f7082870bbc428837f070a0e1c42682b31f4a2c1c555886116061e5c74b88c902860cec0c98eb31dc6241427b8f59122a085c197801901ad050e177856500c202840a1899f12d624247ad818d059d3e962b288791ed228044d08f3499ab0acc19e8cd49e330acc78c488180c2159417782b310f227e44838881059d3da6030856505de0acc43c8bb713f22ea448382cf031a3da27cfc1bb13fe27043634f4590a20dfc1c28387176e3dfc449ceab14022684449427185e23d141384f7f85e220245a88f12976f0bc45db4f7789aa3b127abc341106a08ec194428d8f320a3274bc387070a2cb272ac75d1311253e1bf894e814f029c5294e4590a20e141c388371066193479a8341090e23e2196c329065a0aec06b4325941e282449a85af0b5a034c19284b31caa25524a7c33908f705341d141eb8146193a090c4570b59029e51c80a7024229dc5e48a74824329dc0f582ef05d20bc417380a7024211ec7cf894f14ea170c7228e969dd719d453c4e979a92284c4d08385070e0df4417831b1eee36ba4a7cf3703d511ee23d8def1a92283c5048a13126a268453a860f109a29c4307896b070e0acc27989550b5a16bc259872907c2033c4a78e458aaa20624a7c5190c9e1934241894e9bdf174c6f7447b870a0e1c1598abd15b63914279860f1a92283c5048a1312aa24d44d085ad0b5e2134259872907c2033c45888a112a62354232814f08f619420f5c1eb147139f6279805b12aa16b40bb8fa483d707ac53b4e7593f2245c19585a310a139b648b8e7483d7029c0908e6d03d63c345e48e971cfa2b6c7758bbb142a3dfa775cbc91e1a26ac5698eeb1eae289a775cbc918023bac5604e7d9012201c2ae86d90dca2b0475e8ad483d707ac5dd8a151a92170c53a41eb9f660dfc1c2838705660cfc6c18eb3059a063453a85c30c1e35245078a09142624d44d08fb51e7e01547d885550156194460c84d5165a07ac43d84ff1cf93ed66a48a131342396c2aa8edc9cb73cd432788a701e6396a7d9ce6d05660cfc53a85c31a92283c4848c09059a26ac0298fad15013ec63078f350c9a2cb45a0887b08f6) (q (ReplayFast.packedGroup 6 0x20ca79ec7511069022e04585409e771a040de86c29e7324ec5a081951b693ca60088a529e1b1bdc61f4897912e227a77ac64d023e1952776c2cf0a42062c79c4ee387da3b6627985189cb7102c0464e5980a614ba046c5770a5100e601c808c9ca715ec2954e078bda14aa6eecfa702a12c460bf8b10986f24241664011802229da474c387070a229c4ac85db0bba3a943ac829109b21f3a46ac1971f223d8a3e4c2b3067e053c2ed85dd1d4a07cc289805b1f051ca62cd898c8adf228c47b833f0566381a284c67f1d6d13563ab87ca814f3014427818d024a09b4020cb2d0f1e3b8a008ca391e52010405384d500222f2419f88510c2e185453885d31a92213c22cc2b314122454194826d0656283c484802f11422cb447b88cd1f2613dc7ac80d7031a3e1a10bcc371a9100460088dae829f0bbc65c401190ce00440a784ad14e2183c53f82b3067e352450789091412245450889cf13c625ac4258615070a0e1c74b88ab119215bc394805b00c6035c19784590eb20a4410b87cf1eb221fc323895507b2146222cc2b31a92282448a833f070e018c30a8e971192183c02d80d7065e0e1445088d5141e284c4d08a11139e0dfc22c8f7702fe14244aa472985a207940ef818d1eb2146c32387d114fd15be159833f0c1e2dd41668eb31e26063402d845883df30dc166414f85660bbc79f860f067e053c6a48a0f1422282448489cf122a2dd41668eb31cb5053e15982ef1e7e212c30a85d70ba6190c7e28aba80230cfc79d8ed91e1a00442e18a09109a0acc5078a13134224d448a837f070a0e1c401814f1cb213cc2aa84bb064a25542d68ef51e920f84394801d1ca63a5a0a7c84d12120dfc1c2838705662aec67a87970add00467868a13134228244268915141e2424474837f070a0e1c19f82b3029e006400e819303e612b4538805b1bba3a5c45888ab1f5223244af889711c6194406b801109b60cbc3c882910f92085c0e281ee9bbb1e5c53f44ad8ba629c20a7cf0d1426268442682b3067e283c4848f3d14e2053c00d806305a206340cb84ad1d2e3cd42aa8f48895b25ac49d8f5912aa3bb428f414f909a0acc19f890906fe0e141c38ddd0aaa3bd40cb82d100b614244aa8f6311a63a5c0a784ad0ca137766ee8f9b9f52193a77acf491dea29fa79ec5d91e793d263cb898d15dd3cf62eb85d31d4a1e5c55d4f0d867e35247008f0c9e770cfc15982ef1e76283c48482cd00c229c279dc2b305de3cfc19f8d491e1b20d42eb85d315761d6474fcbfd1d49381e5ba8f491f811356794833f0566141426a8d970c1e185c6d78e071e763c347cd8a0f1412242448a82cd1d3e0caa79dc2e914dd381e15982ef1e7e183c79e48f589f614fa26ac0411e52029c26a886711ea3cec53f86150c2e183c1ca833f0566381c6a48a0f1412242448a832b0652213c3cc878f005e228447b88cd1f8e035c00c80ed044206341684fc7800200ec0f982209c0f184c70386150c2e16f42eb85d90c8214ac0298fc7109d3f260ef87d09f8f0cfc3cc8b2d1f8e20d45078a13121226840f989c69f8f1d645a04f3b8c26381c76c8a7f1e76352450789b31f8e1d4c4cb8a789f8f184c53989a51c4a29ec6978a789f7f0a443ac87cc9f771b6440d4f3b8c8617642eb884b0c2a3a5c7528fbb1f7d23d630b860f10ce0cfc15982ef1e7e29fc7e38f3b141e28244848915059a2dd4759832b065201540c680d7119a23d442787990f1e08827e3c2ef05663cfc19f8fc71a92283c5088a091212273c48a82cd16ea3acc02a818d0c1e11627e3c84b05660bbc79f86150bae190c7e2ce971d4a3eac7ddc2910eb2242c4f187ce9cb701540c68458981f2db46c6804b1cb513567dd884d0f22010479484d5014e303c76c8e828adf228474b898111e225342b78fc31f5115be328864f09ae15bc27c89550b5a0f842324e7990a20e1c73c8e5d0a8d3eee053804110ce29fa607c86705de29fc4eb8c0f05de0acc79f88511f7621327decd491a6e1932607c81114ea29e42e18d49141e24246078b7489ab010405384d51f793f0e00c82b301e603ac1688fc1865e06341104fbf8b7a175c295805303e62d027deced910ce29fc42687911d07269453d44d580823ca405388670b3e1354426878b14fe1e445398f7514f5135642688510abe29fc67a879709aa24247de44d585de2dd40c68eb3067e0acc1668385070e3cfc74b84d51f563c242eb8e8312353ef61c2838705660bbc79f833f141e352441a88a70bae1d646654fbb8b1e26944c68fbb13ae1e445754fbb867e0acc57b8aef182e24ac74b875b0eba2d02794cf2914713c661758f189e5301040538f2915053ee62c3881a9f6f0c3c6b64f9589e214fa7bac70118553ca6159885d10b23ca47ba8f9506fe0cdc1748295074224c44978909122e0b346c18eb3065621444278c0501da0634092860f0f323bf63c78f09165935b62cd8d6c9deb2cb44508ef511aa3bf2794c59f056629fc6cb860b0c2e184c7db837f066e0ba414a884f07421e643c78931125e242448b8eb3059a360c1958329007603b40c68f289f6f36c43c88a9d154a3ed62c18b309f6334545564fad926a266a7d5c2ef19aa3acc5a04ea986fe0cdc7544f9586362a7c3078e2e9eeb2b644998aa89ee70c4c4d241f385660cec0f94ebf80a63afa797c58f161d) (ReplayFast.packedGroup 6 0x3a5c45b88f10442034c1978919123625544b1868707c216d2069c0d3019e019a59ecb75031a3acc159833f059a2b6c59e89ad1bee3b1a65cc84d0f2e33d41c2838716ea063475982b3067e0b346fc8055167a13e465c8a09126a22ac752887f0b9a048265cc2b31bf21e5c7598d490b9a3a9259ec385070e2b6c4d68e9713f2245c78440a7814e28e23bfc88d12ad14260b2866c82fb0bac65c40a782fa0acc7948b3d0efe14245828aad06fe0cdc17480a68a13165453f885b0c160acc4118d571ade14244828907125e3aec54f8a9d1d2a2a8c7428a9b09e63a3c49b4e8590b617cc1fd8b6d1d0a02d43364ebb86fe3aea742c85b0be60fec5b6866d0096042403e4d6f85ce2062284c85b1d0a187430f8e951ade3d742798509134629e2284caa30dd214246994d6f856635bc19b82cd00a60fea6b7caa31ade0fea74ac85b1d293a6e1bf8b9c9d0b2a7c7a9837f17122e7456a4d578566188c3108619153e0dfc19b82e91d7624c44978909122e360c1668eb3065609c4427818d01da3bf23bfc77f150520764348165061e19c421b881c9a672cb474b8bf4994b178c295477f8efe29fa4e4c9af063a2d6c5b1477f85661dfc4e44b9f8dd22e7a628cc510c49272653c8e9110421ba453e878f0cee1d145cf89c9135d31d63cd884e967b05f47948b3d1f6216540c08d1510b621343c88e9a967b05f47948a7f167a2a0a5cfc1971aad2cf643485951a3620844c7c84d19ea1e4457a477f90d2165474a417d82fa28e23aac62f0c5a00da053c0a71d7514260cb82b31d663c4c1678b4100b61d547b18b4b120509c61c28bf483eb1df43bf41819a2a2aa20becc7505663ca477b860b03ea05f45838181159a09c45788a07032e208c56d8509157a13cc4108aff0cee1d147a745098afa17cc74e8fdf0cd21e3c3a289b109a2277c3e54271959a15f4131882110462af457f8adb0a9613cc2088ca5084a2be433e890313822e7a0c0c61910462b6a0beca8305e226b44fc8907056626c43768f2902fa06042848a79032e1d54167850f04e225ea440c36b0bf11426794860b05661bb417889ad13f227fc4f189071de2060478989c1131e13cc440857d12f6187c30e8a01104215342a580850822109421087b90092397c74287910a121b1a024c4f30566016c0698048910325ec30e896510422b243c78e5f109e034c4408ea508b616ca4c7c98f0afa20844118ad70f1e152c20884251a662b524c7c8231581060617889ad13fe27e448389b10dda0acc0c08197059e014c49f88211aae2ae249fc58907f717cc2954181927e0acc483860b156a2b146bb83fb1db62bac30e861f030124fe3058fcb0c3a187c1318aaf104215f455c854b084a060455b417d85e20acc4d689f9120e26c4376863f0c323f54278897b02fa065c3aa82718cf219ec59e417d85e226b44fc82b309e225ec4838f130ab218645d4893f05e226b44fc89071de227dc63289ff13c61bb41388b7d0c32188431182f1135a27e44838ef113ee31944ff888b13c6245c5d486ed04e2213c3cc817c927f13c40308cc50a3a0f6424483f90bc224fc4c74fd585e226b44fc890705663f2c69583fb8b1217cc41183fb15a53f2e1318d2b90462ac2131c5891fa907d63058b03160a0bc47e58acb0afa07d44fc88070dca2cc457b41f5856626c46958fd7157507c60fa81f104c60a6a7ebc57d10422bf4411854b15b2109427989eb15ed34ae2f98fd7011a35dc57783ed1a562bda7e5c6191f953bde53f8a831e523bdc5404fe389b23f8600f895e9f0f16d42d680d3019e171c59c4f3185660cf47c34b3d85663acc78982cf167a332a3aac3f50eaa3bea77bc2b305e21bb44d689f913ee26c44838c6510a2213467a878b0f221e5c7ed8a711e623a1453c8197059e143c02d887d1d2d3a1677b88af1d093cc6428838709e215644bd8f310a7d3f7e2f98fd7011a3a745788a0707da19dc7eec7450d353f6e15985890be62c3c76d83fb832e0fec1674fcb90462b62764c5c70a3131d67948ec91f9621bc63a8f4d85e20ba45554c7598ea36bc427878f1e9a280c4478ebb14dd3d364d68e9c82fb22ac7a6817c814f24c44978909122e3acc6c1832b014e0ca275dc3371d753f665528d7715393f5e2be8fd58be62c3a7aeca9b13462ad27a9ca9f1ce3268c5694c758c160acc31f8b0315520bc41bf833718ea28c4738880713f2280c4838917111e0b341958329180a213c1d180f3024a09b46ee4e718b2e2c0c1788aa9066e243c577837f0db21b947388af71d563d4c5658bc318553d4e30c855915b23f3c55d4c7596060bc45548337121e2bbc1598f53100e27e448382cd029e014c55d858918e93d4e5548b030dca2bdc7388eab1a26158455d8d77159539c658182f113f2280c483888f1ce105f659688f111923bc417882b309e23c4c2ac8893126e2d047ae82b30592016c0f880d702fa3d4a7e9c0610a3909c630c8621120e2ea41598f130ab222047bc82709fa316247e7c5e3161d3f362be8b309d933b244284e71960639c45544ec986fe3f2c5568aa919ea3b227e5c86315053f1e36087fb0a7d3f1637d881a9f833ddc7c98ccb1f4f175c3ab88329f2717647c8c343106d3e0e3ac82910fa53dde1a08f498eb220d26c0c97712d6360478b41eb92d625dc4d08cff03d63c5a79fc64d1a6e))) (q (ReplayFast.packedGroup 6 0x3fc0f2892d120a3aec0f141e59a92172446c41e381fe35244eb833f106a1d0c2e482b3029e2dd40c589fd0c46213c0588aa31e4a1aba090c02b005a18747c740ff867e0acc31f8c0501fe01065078a09121224545ba8eb306520cac138884f031a049402040ff967a2e3a047c59500b229fc047833f03ce283c4848a09122a28444f18a1303c60bbc1c288030c7e28740f487570eb21d1c09081e50c3a3a5c75288f100c63f0c06780fe83cb18fc40181e303ce283c50889e3141224540f487590eae2424177884b091e18841f781e4891f02c46d741218c1604820f4c96b05de212c1c2838703d2306447488a712b225f41f7861909e6136424184058ae214621f7c387070a22c44cc88ab05660cfc42588e91d2e25ac31284f112aa1f2424183ef0a3e3c6c342805b10fd0fbe00e872283c7212c1c28803067e0acc31f81e7141e2844504890913c624540a78f1316ea0b34759818d00b610141f781e30eae1d1c752861d0add0fbe4b58385070e306474b88a707de21ec4be8f1b0ae21864784440585660cfc48482cd00b63acc78985c90bb615bc78d88e683cf0cfc6a488350b921d1c0f0ca7503bf209c53e408f94fe016404782ef05ce212c305833f056628745388fbb03c2283c508890913c6079c30c8a75194a178c02982d103be1f442688daf064b21a433441e18c163524090c5bd1b5e21a4284408f80b2212c1bf8385070e29fc401833f056618fc4eb8a710242283c4848b75059a014c6528a750c3a186474b88a7114223444be88c103ce3eac6fc875702a6078404741e79b6202c650e88691bd1023e4618055011e15ac05841e183ce07846dc412186fe29c41c2860b067e0acc31f8d49106a3ddc2de87570e8e04840748df701f603dc0788905121a2454462832f064a188474b88f1044205bc0bf89370a6a14ec2958529015e287403683df1546101400743df90d222f2192ca731b1a2db42a5804b00fa20746d741219316187475240d392320f7a02cc59510a229fc73a8059109a1e5c159833f141e24244d98385070e2cb43e381970dd21d4c46a869c80b321343cb879119ea04841778385070e345419f87c30ea6283c4d986e9032e1a7433c87fb1df6242415982d1141224d448a8b2d00b222dc4a6832501a612244ca405993661ba40cb869d0cf23bec48482b305a22cb449d8f6300b2123c00e83f69cf319fc4aa4e75867e20d43a987c78242345461387c385de0b9c76e881b10d23a62090c385070e0cfc15987c3141e28244848915126a2dd41668eb3109a33d40c68797165a23c4110832f01da00ec5a08f0910f6173473f81208f870cfc41a87470eae35247bb8e9f070a0e1c1598df701e2242c482888b122a0cbc42687970f8e1f0c7b8818d02f207b222bc253055d06060538457030139b60a785729cbb15f45664cb98b122af259ec61f0c3a35247bb85cd0b9e2d0469949fd84e23e3a46cc33f056624541958271180a04947c4445794fe115c54041e59d4a3cc40f28fc88f930e141c38b368e472324159801b0906147c02d8f0901ae05fc19741e98f9607a43e7445d8ea61f2a22bc33f05660bc44d689f917ba241c48b8d49106a3ddc16582711bee1d5c3a3818d08ae0cac73a81251f2d115e6fb82b3067e332c2b788ef0b463dea1efc3290e46213a0f9c9f917ba352419f8835091a241c1788df7122e243c1c383851d4a18747be88d88303029c794818103e6155422e885107be115c17785738b2e28ca22bc3df1972162419f82b3157a115c0a78acd0b0228ca1efc2f119720f7a22ec33f16060bc44878eab176e27e45ee89071a9220d4428884d1bee123475288a30f42274c3af41819e9a060468a8cb915560f7e42883df10990f861c2838705e22edc7558f7f1efa172475141f3814e29fc0f988511e6e32e442687910f160c6c1ef89fd159a22bc57c43df8f2e3acc19f89ad13f22f746a488351bee1d5c75241f39e52029c53f845d05e20bbc519816510a2117417881f3177628544268cf51a923ddc3cb8aff12362cf20f9c45d05e20bbc1f081f31579022e278805b0a26022a0f9c4f10566213467a87910f2e07cc02d8e5d0ae6283c4bb89550a8e0f7c73c45739a923ddc2b941f39d2e0cfc15981f305a206340cb85731a92283c4b589550a3e0f6434345738bba176c75243e188ba0bc41778a3305ce0cfc159863f0a0a1f2456d84f9070a0e1c4268cf50f221e5c455897f07c2014c06280850ae615044ba8bdd1a923ddc48d43e19d2e0cfc15981f305a206340cb891b1a92283c5048955126a1a1c1f085ac923717342e78ea48f930bc4652805305a2065c7e78af088bb32e448d885108af1f2427c884d0f2e2dd40c68eb305660cfc16689d71d2e11744d68abd1e26016c2e48ea510f6352422b8d57941224d42d6445d909a1e5c74b88f10f2233d41c2838705660cfc16689f913fe2f744bd8d49106a1a1c1ef8df70b9a1f14736845c8f9321343cb8cf5070a0e1c5ba818d1d660acc19f82cd1d2e355c4ba89f9135a2af478987c91e12352448ec91d1429355e159833f059a2f7448b8d491bee3c2265cc33f177628545018851109a33d46a488351eee26b43cb8aff0eae3a942e78b3d904e2b6a48dc33f05660b340298ca510a20e145ba818d1d660acc19f82cd0a0a275c4268cf50f221e5c65c8b3d09f2) (q (ReplayFast.packedGroup 6 0xcd40f48b0705e2162455f81770b2e28d20f4c33506fe0acc0f48aab17621de42028abd0ae217045784661829e241433084f11cb9198649b8675195a2be42fbc6fd0fdd1706411882115b62bfc2798677126e24147364571957a1554411882115b62bfc2798573029e0184482890d126e223433e851d15f20fb46a844058ef20acc2ba858d1d3a208c5668a3315b613e417786191b962be41ef8af1032e19dc5f78d8287bf10346a841e9866a155415982f11d56243c4fc8907059a07a403083df0b2e28aa0f4c33505e20acc2aa8eab13f2241c165818d13ee319448783df156a15d42c68823158a28ac569840503d221321efc33505e20acc2aa8eab13f2241c165818b07bd15ae30e884c87df17cc2fb8bb115350f7e3b98f98846f2a0c54083df06fe15545db8f7f05e20acc75589f906fa08dc2de86610bce3d041f78a9f09e63a8c410897b1cbe2a9a1f7c85f0ad508de3e0838506fe2edc11b885f10921dcc53c43df90be0dfc1ef8a9b0b1a17cc4118a21104221243a1877307dd0f7e42f837d07be19842b5c3cd08b30aa42fc43df87be155475589f91362217c424882310421d0c1f78a7114f2163474381970dd6354a1f7c2f10566155475589f9120e27dc63283ef121e0b2c55a8ad3080a06342ba884d03d22b121f7c2f10aaa3aac4fc890719aa22a44d88bb705660c7c18e83ef080a065c37586a30ad60b3c1f68e58880b2ad456985750c322b121f7c2f10aaa3aac4fc890719aa0acc4fb8c6512ca26c45db8387109a0fbc0cb86eb0d460b3c1f680530b8214bc55c43ef956a2b4c2ba840515890f7e42f837d0ee621242f983df08b1078e0c08f2903c62a041f78a8305660bc419a8177121e0dfc2b8885f154628ac1b58bb102ca17e427586728ae321146d7885f0ee62ec427586690ce6182c287c3bb1a590fbe17883ef121e2a0c53c837d0f8636ba1f7c3ef1505079643581e50f050fbe3e0838506fe0cec11b83ee83cb058c0f2423785e20acc0cb86eb100e27e44ff89f71362241c44582cf00b6143c43e897b11c223f433d8675046d0fbe2b88a7905e20df41f789f9100e1b643d48dae87df217c3b988490b7a208418f833b067a0dfc1be82b312ca1a1c39184f30c3a16cc3e383ef154d1f1e1be87c38e121ea642f8773109217e415483cd0cca1fe2391c5e710be2a7c51385f902ca0aa41e64687920e2ea42b380611dd915c653c837d0ee611646d7456f89e616ba0f1c1e31501079e025807c83c70dfc0c08f2905e2078c30581e7157e2a6c42f8ca7182615bc4878ab507be21145d884eb0cd115be55f82f1066a0cf419d831d07be2ad4375880713f222a42b5c84b104620845588ab90c3a3bfc75243df90be0dfc54d82f1070e0df4410882315722ac4424861d0bf20aa41e686650ff21b6437988071d9e2ada0f3c60b05e2079c487856b15e615bc40386e507be2bec30c8d77159d15be17882b313f2241c16680530ddd15ae42f85f309da19a20f3c3350c162a0c42f85f307f619b461e884883c7060479481e303ce29c229dc4cd0f7d116642f88490bf20aa41e686651a59079e178818105663ca40f38a8310be17cc421852b00a6043c42682cd0f162eec50188070db21fc43f7825309d6009a0f3c2f1121e079c54185f308b1079e178890f0a763aac40385610db21b9462b81e68a770284178890f056627e448382cd00a60fec5798017091d144e15487f4891f13b45c541e98ac213e42a0853f1e8a12dc74b41e385e20cd40f18c091d56201c36c86e50dd629c462b81e70ac207a42f985f515f62bcc3c18f0c83d307a422cc85f10921dcc609852b00ee28aa1f7c45b1d49079e0f38afb15e622bc56741e790be17cc424877315d630ac56241e5879a1fa433941e3909a27344c3831d063e0cec19e833505e20e141c387c103ca201c37286eb03c629c40f38ea51162345c4ed87fb091d079e3d084b31da207a45878eda83c7079c0f183ee83cb21344e68987063a0c7c19d833d070a0e1c3e082b313f227dc48381e508b23a5c75288b113b6345c3fd850109fe21ec0c688a51d6e123e3d4845b0e6a12342d84459909a261c18f87a1096616c42de845900a614ac247445985e20acc167819708b2123e55f8821157111660f482f11fb510162b084f90a7e16d42d784b708fe3a920f2c1e703ca079c0f189f9120e0cd417882b3059e065c1f7c3df10be2124411877315a50f7e56e8fcf15e508de0e2829b03d907a65878af283cf34ac55f41e580a614ac0f1c5f30bc62b720c0c041147105fe1668513101105de2b3806110f204865a882cc81ff156478b40b182e608dc11040a78dce291a047c177033901662ac84f10a82342c4044041814e3ca40c0805914fe023c2ca804105ce0ba417780ff067e0acc05881970dd21d4c41a8a0f141226cc48489150d3a0cac1388c05024a235459640b180820b9c17482ef01fe200c19f82b30c7e02c45078a0912d62454194832b04e2213c60281250f1e1e4422c8b2d114e18642d184f312fa25540bf868707b21012058c04105d20b9c17780ff1a923ddc2ed85dd168202c431186211a6502c60588a6e81ff0cfc1598271109e301407f81970dd21d4c41a8a0f141226cc48489150d3a0b44194832b02fe19e4092803b165d03fe50e8a7107be3c9440d404181fe0cfc15981210082) (ReplayFast.packedGroup 6 0x3d264328c209d630d147584f45868a0b2c11e83a09e83174c6a44f398af614b279bc5d319753cc646e819c9e4b12d43604f1186920e8246dc19311b50d1e1a38f10980f202460383a29e37182c26886689e1b1c0c40d4f0990a230146284efd869201842e982cd1212283c65d4ef790ce1c4c40f4eed90d23b762ca881e9db73d645964ed18f1e2d8a767c1cf0dad3b1e3d088a69d771d6c77d8eb3891220ca755c03b01a93a8e1a78f489d3f342c2a1492189b6195234bc957100225ec4468bbb13f21474167869710150d561aa888312413a76211844c991721846454e958ab22022747c5db10650ea617083a905c53a1e1ea84628ae713cc2b94e85910624841a9457380c215ca73fc93713ed37ee1c38dfa9cfb0bcc0bb4e758ab233fa736c483090a3412079ce5f074603dc0798cfe9cbf03f407c8cfe9cbb1e5c5f24e59867e3862595cb2b101137a63058e2e9adf2f746b788329bcf145c1674db38f563daa6b7cba912f61a3c28c4d53859e1a642904d338dd6065c67dccfb100d30564348c149a5b19e433d88769a570c4440c4d178f2236e2662c86519731c4c62c480f8cde203c33549d193a20b32656c86918b3165440a416b8196031c096816a987b155c0a68cc512d325a43274c3387ea0fcc59c4c2f8ba620da5f7c93714112ede098816a9727184c7174b8f8eba0d2c41d4b8b8aea14aa5b6c1991aa52cf63b6876b004d27f618489db80f20b7a4ebc02300421e224ddc71308a526662098415165d0dc61b78371004d265627985bf14b924b6278855b1fa524665078834921f13b4228490d87ca10aa485c55b198923a63e58b97100d09a61348179043d239e0d786ae91b30a5437687d091ab0d2417481971039230637486770f1e1a6c43ecdb3108b26c44ef484389b23ce44ad481d9366242434e87e98ffa0b2a3f1c13102cd1f2623e83f68f8f043c01347c38cf60ad44aa47a9869e1c8e3ae88348db719ec15a897a8cc31d4c33a86db0f22213433086c118c630cc4de89bf091226c45ee89e116e220d43e580fd0486007c60c864312be1362330c791109e198442686db0cea1d4c39189e113be26cc5ee8b710d3620cc41a848901fa090c35347238f22213425a884f0cc204a436d86750ea61f2c45388b112b22524391869b1696284441984850c861362391c4b507a6120c20b861309b11a9e5a084048cc31e4436d875304de099461789bb0f9915ce19f85c9059a2eac28d448f82660262202c4b507c304a459643d980aa0adc16643758a5614b40898bf2864f1c440f9c015089d07a635386a909490796375880683c7101c046417f83c60cfc41781811e520c6c0bf837510d607940f481f30b2e1f0a0f9c1f315e20cfc15982ef0e4626ac5dd866083e7155431f8eab176e07cc1f08723064d07a618d882f06ea21ac0f48573067e0acc1ec8cb8864f165c2c48a2283d30cfc2aa8eab13f22f7441a8743176e18fc27687090fde1e2c0f9884c83cb078c19f81e514f22a040f481e302fe101417881811e520c6c417837510d613b43848327141e302440388090dca156424781650ce619c4089860b06f621343bb8de6891f005c5168c591449101617881e302fe0604794831b105e0dd419f82b3064e283c4848b75059a062c0298a710e12102c29886b50bea1e0a0f4c31b03c620bc0bf8375067e0acc0508017080a053c5dd8a1503d110160c08f290142005c202848f15791a1e30e8c16880b0c6c0f1882f02fe0dd40c08f290142005c17784ed0e12123c22881e9141e302440388090dca158455b8425155d07a619f8181080a3ca20bfc1e303d21a1c0bf4661942a13b441a87430cc11a1e5408555070a0e1c75589f917ba35242e48f7c87b301840a78905121a2eec4468a151a9220d42ed874306fe2aac43586890aaa13b42be8709159a1fbc278878b0a3a24dc42683d907f2188449d8e9682ff078c19f817f14f207963d48a8082ff07a45408daf05e2078c19f8385070e0df40c082b31e520c9c5078a091212302449a8b75059a05fc0c5886b0e1213b435781e50f0604342f486710c16213473e8a74864f3ca40c0886b09da0cfc6a488350b7a1d0c3398165002e0c9a0f4cf290d0e07a23e1ca3314561ea6178890e8e470cfc17785890f511a1e2c48a708b831eac36841e99b5e0604794886b03c60cfc1be81e90d0e29e42e0890f15011a1e794818103c60cfc05082ef002e1ea427686870e4616f45078d488f532af44878ab48e470bbc4848c0913562bc440388090db21b942b0845115d61094562468789da0bbc435833f0cd2182c343890b17762d2c50a8a03109a20d43c587430fde1b6437e880717262be2343c2ef13e507a60c08f2906fa07a453845c185ce0bc41e58165146507a638484ed10d6123c00b81e902ca1fe433982a90ae317d42f88026880b352441a85bd0e860c9a1f7c6e5100d0c9e43584ed0e12114433987f90fde132c0ae8237854600da0f4c7830bea07920f1c1811e52078c541832703d208dc1bf83ef1b5e21945d884eb0ce60edc40c41e983d20c9e2ca886518420acc53d8823104229d453e84f30cfa1e6c6e5893712aa18744828987139a3a5c6b78eb31e262d042e3845b1e160c9c2d941e983d208de2c58a7083d3219453883fb0be62124609881502121f8c33941e383020acc79481e3046e))))) (q (q (q (ReplayFast.packedGroup 6 0x447e435903ea23b0d2c14983a0a23705943384eab8b6616b40928eaaa2331c5c3fc4b278cee2c9a88bc2a907a13cfe04b800e921b1fdc3f884d10e863cfa103c90d040e005a88ac3111c25444e048800ea2233ca452a510f8cc2299a886c2490559442e32e81631c0a1fd2884c04501a9441e67b8a54a20b072410751038aae35a2880c4c9184943fe3cd8a648a8f188c42881270a8d43f649a8851109a16b413984b313b143ee38984ed0b2a3bdc334830f061a005c4dd845107ca327287cc5570c1a193287bc4f121eb2fbc41950f3951e065c51d49f393e628e2878c2e9147143be54a8753151d43b602780e69bdf37bc55985c915a143ae24d8608a1d312f424884eea1cf02542a650e58856438e22784510932103a870c0150425437e00a8210a1bb0a0c01b503d9dfa2892809cdef10652db61a4901282ff0afc0bf404183ae0102460c7451181285e1ca8b9280230afc00847bb8e3a285a3dcc74d16d9180e3dc80350f7517fe2ff80230c053e1e2798f86a0270d44809408b80c2022a0bfc1d702fd05de2b381769b03156c6c04181857e06022b9c2b30ae534ce1788d32a02b19dc81e4efd85d63bf2758c2e91d610f7e3ba83de93131b7c4c44e6f87b639ba72ac6df1ca91ece3d99014a1b715d41fd47c987aa1f22588c23b16213d5613d8f54a0030614800448f809e123a86cc3ed0891435e22784bf08a532466488036a1ab158c2e98be11019434e55f8f61159d434602982dea19f174c6cf50cd97861fca0a5c0530a4105160a2814aa197183c2e1864ca1930b2c16982b700cd422e5fa908a80fb002403e50c78b0a114a0f5ca0f03d6284a862c707170932fe2e98cbe9657158c2e98b2aa1870cfc4e850c18c162ffa85fc079060a0b8285ec33f106942ee0d782ff05b942e637a881aa16f219c75350b58aba3e3a48cc07905c523561a488d5123132365a58c8ca167002404050b1860a164403c8e12a15f0e8c1d38265053142b600481831b35312e3738677189542ae3d3884f04de4252391c3410e4542a64d8869aa14f002c03e50a58b263f126b4c61309e2174c6b4853e921b26ec4868450a1470fd46b150a18482091c1d3509f891a121c32a509d847e0a6284dc61721330e0c42850978cee322284ac6750d853e661758f989ec3155c7b050938e9219dc5a4869d066a062c16e5091830606d2847c2f703c942361098211030606da845c7990fa1422607b83a2a10f173c2e68b40a10b2144841c1270a81420619a82e71c3135a66b48974979f2ea44b589f9141e21345e78804a0ff13c46b1507d869a41ee2ee8836a0f30df45e1507786961d6470c507580c20b4a839c759106a08fc3e64f8589723e125c6cc65171941c60d482e2985b0e0461648878ea61b9c443506f986a3d3282cd05913f141b619c8834a0d712ac25c87caa0d323440a850678dda3422625c745191105de179817700c2312a6c9c4f31b25419612083a0a0c720145a9869ea0c31d2434e505f8eb620ca82ec5cd1065380e4838bdd06a2380c169505b8b5a1c844264fe19fc2136a65bc753196d350e3a38d42a0b32f7482bc5c9106541567bf83a2a0a7174c6a7505193be2f746a7504f87da31ec419504d8e861fca825c0c90196012c04f504980f214aa823c69f0ffa0b3a822c451121a114a821c02f11ca070a820c33914d940fe15587f0a07b1d14397503b801601fa819c2e105ba043c819503985ba40de1af8361004d40d617082dd0d5e1ac408784a12067096c01350318c26213429f84b7083140be373880497eb09945fa502d8e062e92815c833106e1d5c1a18cca9f8f2dcc6328fc6a0530c1c1848016a04f005c2265025850a0e4c01987bca047128c08980269d1313fc74450218b7620ac095810101cd407e37e84250afa1b3c2a587b30ea940764b285ad0ade21442598123007603b413988a111562cb4466887f1ec6035415c897aa037183c694856313f228046b38d6312ca26841fa856f10a23cd4326812304e61dc272bc5b50b5a048c0788e56a033212429786ab05c5405e27685890cd1405637f81cb0da1404e19f834f0712248c66550119aee2dec09c8098a01f218415587f88c93192441b8c078c8a19046034649941e2854604888f101219241d1500d909e301408e82671659402e276886b0ce5402600f89d50ebd3d6e5918b53168523d61e988f4912b01840a68fed068a02cc7ad88950025401e73f8804a00b124c2385003820a039a800c24b04593ffe24d844c9ffb0da41d7810905bd3fee08483cc9ff304340b443e189560f827fbc2df05c60c1c0da483b869220ea7fac4ed0dfa11327f9c1bf1e961b0a7f8c7a70d853fbe278851d032e3fb41f982cf05a61ff415b8e5f0d3a21fc123889e9fdb064415a82ce9fd7165468d4fe998de14727f3c715103d3f9638a8b78842f085c5ba4fdf8c3234527edc75d1faf0d2c41a4fd58dd620327e9c58f1e9d3f3e42d8c58868b0d140cc82d29f97187c428405d86a201741694fc987960f1c3f6886c9f870a243f94fbb89ca1fba7d5c13f1bb13e662e98efd0ffe29727cbc38311f13e3e27c860d0a813e262e98d04823f217440b411d823a047c4284db9852a0d246dc4f7f97ba24ba7bec129124d3dee2de88329ee305743354f5d8caa12ac26d4f538b9220da7a7c85918413d3627985c90a35) (q (ReplayFast.packedGroup 6 0x481c1929245a3f247f433091fe9fbb2bcc5808fdd160927be4f78834a4531c4c6e0c43105020a1436b8277087e0df41f686d9248a1c6c2218445249648a40c5820907620ebc339922f1b822142928caf90cc22c0a914c37d178e0df49048d8b0a9648a4831921b1611492e14082850dae208c1be8bc710de152c334922ea48b10c414082850dae09dc21f837d248a492c915924ca49f2afc6948ae8a49b1c5c90f524b8db20fb44118717248d492655f9159159d491e9048e4d100e27e44d88907109e48149078a9914d62ab44d18a50a48b43041c7843105020a1436b92418db20fb41be92092482362c13b82850862110c21f854b24560eb458482dd240e490e0c59062a48309dc1428b6f075612643fa523fa04219aa1bcc023004a0de291ecaa30692298291dc1a504b948d609d8135246a16ea91cc9ef24722bca115c22b031148e6580874516092dce8c1880689a748246c592290d3e418c4d78b4b16e627fc428923709a614dc55c8ba1156d48de520908f153948d64138d88a4673ca47498a96a4630df4917c851109e47f43c891fea45b293c54b804114d148ae43587f4a4532ad456284d389a615649045227827604d42dd520b80222a6451d8a8f24162a4a912d2211e522a3c54886611529488e08180e6a4433ca454c4c0f981e461290fcf29152231d4549521d95e648745824c4f8566313a90ecb431601486e33483b30cd53fa67f48804a43313c45395217957613c45655215806600d41c94a0d941a3ca4909ca8909e22a1a7d0c4431f4147c68f88ab4a4230ddc1be8bc70b75483e6c5920d8d3e1eec532819714950eb61d883ad0fe9276e18089daa4171d24699520995fe31d457c5207a40a213a269cd8b109e481483184d315fd4816576879b15d532f61cb8cbca4070c1c8435201959e184c57451f3a3e62b128ffcae10c262b1a8fecacb0c262b928fdcaf71b962bf242ac79b10a9362e6c58aed0cfa2baa6a1cd431605283650691f9960a2b3c58091e599e62ba2506cb0923ca47e44278c011419350e57f8abd1a862b9a8fccabb16062b942e98d62a3ef2b343098ae6a3eb198457051f38c262b7a8f8c5d315bd47be16e82e3060a01fa8f6c67720c547ae5828cf5160147a65668ac515962d0c56451e7a3ce47a4511855f156547a62ab855b1451479e5618aaf0aca28928f2cac3155e2b2c5648d438ba6350a8f1cb3310662a6c2e98aa0a3c3178c80b858909da21ac6529127a24e19aa8efc133009e027a8eecafb0b922b5288dc86b2235476e36e90951732201a8ecc1af05fe0b928ebc1bf0f3e1b0a8eac499093e19ca8e9c2ab0dfe08428e8c3fd089a473e24883ea8737009c5b7839aa39b068488251cb893e2dba64ac4ed1929472650e856114e5471e27c860d0aba14fa8e2c5892365470e15d8936a38315ec82451bf8af646e403c852b093e368c1b891bd83560b928ddc095006d46e603c8f389d17033c745519b884a466a8dbc281039d46d61bb844ca3671bdc8994b9f973e1d1443e51b1867e42f448e832aa35f231c06a51ad853e08228d5c34907453ad675a89f8a35309dc3fa51a78f6e1ed401b51a58fee1fbc12a82aca347237444f51a18dda29228cfc027081a14a26cdcd9b00fe00840da519d84a20aba8cdc7050da546662c685710a55465e5ef88ea83d30b8416f89a703d22dba8cac4210aa1464e3d7919185421fca611c4f11845463e13a82ae9d8f1e8c7634e9f8ab213c474f9158873701d416f43978aba184c2e9918f106e0e5c74a8a0113420e6c6004397872e30028c7c5d30c26283c5098c0913423a54600839d0c9d46362b38878a31717242d947e18fda1f8412e4b6f86ce2dba7d9c3491262283c78883a3166632ec120900d01ee3eca8c4c59b18d9307e1d08c1f0595461e4338d26a30b15e42a55183943a460617c8a6e8fc719cc3f18668823f1c0408f517f83461ac28bec5f51c0945ee5ee8b94a10f068416e491b93f22f741389087123645e63cb856a92370e1c7bb891b114e40aa843c27113f22f747bb8851180a187c4538b2d210e40aa8bbce491a29455e33e91568fd71fac336435986b60d6401351758dee324218ac2dd062a0b8a8b9ca410dd62b128b8c84f180a2762832c24720c945be17382e11c951eb63d687af006d45b68b68a470dca2baa8b6c6dd0dd629228b5caf30dd629428b4cae70b7e2b6a8b3c2471d0939fe2788e7f1d29459637e87b108461b4a8b1cbf715b9458633a86dd0d35457e2f785eb004d457617081a1001d456e1768b24a2b3156440251579cfe2c92830c67720c1455612b81b6a2a70bac1ec515184b20b8a8a7cda30f0d45360d788e70d621284819514b90ca349a8a4c257228f044c1bc5145929e3dfc836514380ea0c0416f48b7916e234a65ecd29140226844fc8bdd0c2613c42ae85d319e238043278cbd1e6a214408e82731f5145062e98d7ea27f1c0422684490b36005a89ec54b0aa6161404c513b94f629dc5408d2314fd44e60258098a26f0a0c0e75135801600242078025036d33ee3738cfaa267102c58786ad0d6227c4251913184b2009a7f3c30d10ce3f9a897c4c507d211c2896c7030da144ae3828b80a0371b746b385bf09e61e4480d50ed826643b2894c66d0fca19aa893c10902cd449637986d0a2471bdc36851218dba298a86fc71721bd) (ReplayFast.packedGroup 6 0x1c400752979b1e294a94ac6131b954a4e68a8aa4a5232b2457192871801491e5849246976f0c04064423190460fb436c82310c162edc31586270886111438b8a8107664a3c173904b02ca38ba927c165201548ce54083b32466163471d5233876638ec8248e4a976f08c4305832507da1b642db8443088a10c421f8717251e2a048ff9233100a201c8248b0905ce103c927854f0046143c05a8e2f1f920cd453c91e1169628445a48a7c8a1f201c173860b01960b7c5db83bf0a1d4a3e54091ff1c76201a946cae71466159455e52279632294a905d28d15010ece8ff8806846308c41f686d90766127c2218c9d0a4e4a0c21887170a961bf46c587ed16de49a44ed818b13d2489c54043b384620ecc43587db888610fc33443b387da1b643ed84430dfa1c5c7d08d8b1502482c1d99049251b27a490751e1a3c229e2923ca81241f20148ffc9f9136229e454191e194fa38e450247ed87663ca49058a968fb70fb436c82878dfa3e845848a81100a27e44d88a8314fa1eec53c4231864a47fc94183ed0db2110c218843f0dfa1c5c3358669150648243ed87ed03a247849238e4d1b5e4a1c940920f14a907462078377004a16ec81084cf0256002401b81d104620a1a92ac5bb0cd604ac92a5281951e0dfc55151e18a5601cc8249021250247828ffcfa10dfa29b47178daf23fe29cc6008c7515c54a2e54c837f15594a263cd8cf6a4132a5c555837f24114a1e549837f154d4a160cb8a6aa507178c64e528180663622907d20f0e922d2c4ff8a11100e42f454b527f961620dc6bf8d98a4fb49f43c8878f15e949f657b879b15f949ee18182de84fb09f413b825ca0ff2bc457f867720fd49e634d8b4b136228444ef87cd160a35fc57e4f219e422b12192c82b064949de2b38a1ca4eb04dc01b5273909e49c653e879b14f549be53e874714fd49b63c68db8a4c7488c931524391d62a6a860c5e9004d0c968608324a3b32afc2788ace8bcf189c1d58608875f0c0416e43ab8222044c17143258756102c19243a996de4762192c3ab0d520c941be8443086210fc37b87110e120ea42f3854b245d0ea624f838f0752044430483af23620ec65b782dc875f0ebc1d8867087530e3c1d491b0a4632a1c0c08a58a40f159c2ac8a248757209c1d551a9951233c45465097867e0ce452b4d1180a2003a585ca8f11d62a8a4f2c4430a95134e5b782de875743041d543ad850a46a21d5c32509a6457c2f685270bc6127c2de837d07da1b641d583ff0e321c041d6838f06062dbc4d487e18fc20b921d6cf2915262a3c54c87491a210eae1d583250862134c291854b22be149c2f1837d07fe0eb491792570e0a3ca41c78393026e04d41d480510fc3069400743ad89a610fc192849f0862148c2a586d90bda178c1d5852706fa1bf438b8d8b2412482c1c783b316de0e4c01987bf075a0b7a1d9c9e51e522a4c5478a99152e49643a4909687570c9426985e3087e10c4291854b22be17b42de83ed088a0eac389870124610eae13e8281050a00c41c7926d0db20df458586fd0a260eb4904920707560ecc82587e113d2490a936c6d71b152c2e91c907f24da27e44028b0b0d362d2c508883315d21574567526da47249b283fcaf1160e32dc58144d39046134a767cab520fe2bc24dbc9b7169622344ff8805157a341456644d386fa2f1c1f6832506ee10c421f8c9d088616f436c854b09a63b3c38987190e02180c93784cf15e62c048fc8b0514a200dc460812f155a21a43384ecf8a9616f436c9241001a0df436c927124723444382884f0f163b3a938c6d90dfa0df471c8d1089a70c9421883ed0b7a1b6414282810dae134c3898a8324df48e41be8d119b163442269c325088610c42a583ed0b7a1b642699241957e2b3c583922389e215646b144d3864a0a1421882810dae362c1f685bd06fa1b6426992391a2320cc50789b30d36481a269c325093e0a1421882810dae09dc13e84430a960fb421f837d0db21c5c3fa84d310d6490491144d3a41216f42698871031617a4013825d1a22283c4d98c09100e48d442782f7240a1eec525526d93622f744198fdca4c340dc1714325904e0c92928caf124a22c1a913d06314f1123e2048026864b20ac41183250816123a90fcd8d0af2012c2a740d398ea2a44159833f01a642f2247c3250e1a123a90bd21709e2498290dc8370ba62ae46f88abaa363294c506c18114d9154e15991b0891f0e3c192837d178e489c1c980351b121aa41be85bb1b820ea437b8709141a1c4421885530a96123c2c0921e941b1c441be83ed0db22834221843f243549ae5488791152949a65b782e2a4cf393440352659532060453552639512060452d52618e8e2b2292fcf19146949760378050a44f00cc6c49226a4b70acc19b832aa46b2a9c63a8aa4864b20ac91a8325072549668798a54a4af2a4c5448a8d19e62a5292ad2550b7543fe87f8a6290ab2c0442a8afaa4ab37042954325a1820c9291ac03324690c961928035006236242dd8dc1088614aa929cb010f362bea926ca93151e2a5c7ad8a94a4970c1416f52298c5200da908c7031d9d0c96415832496332c645404325864a484409a8392a4471bf49264dc1809a488a6a1cb09157a2c1c56684f11a850c96140828508620df441186d71b8248a41c78bc7087e10c4221854b10a2))) (q (ReplayFast.packedGroup 6 0x292a0e8c22b006d02be41180af0e0202bc38981d0856300d431b41d18562449c0578719244a2f8c0e88407015e1c64893830316de26a491d85270fc2457a91dcbe303a2101c5b780af0606110c295807b004e0b741258251247548fe3308a8e97c70ac4413927d235238bc3058fa0856302bc38082b08b73060453042b1815e1c4c057871923620744057858b182a02bc0e8858b194a449c9419049087e209c93e85b917c649520e8c1d1015e1c6438991b083a302bc89387010e26103c36c81d107da11e44139239150649f495789ef1066203407e83411746213c53b86151d49074605791270e021c643898443086210fc19281d1088630520e8c40f004a0ac4413860323d632740e8866aa24f1c3405745b99b1216e401984bd224d268e5758a49154a268c5315231875e2ada354d2b5159d179e58285d315c90ebe91f8afa815f208c05741b997523412057c1b90e122a0405781b9093e16f435483ed0db2102c38883af0bce46c2903cc271529179e2f38fa0875f4b0c91892c9232e498c5b7926900a64a741d79206a53b20144fc8ba90a4229c28cbd19725394b26543922315114a7640382f72539498e54d9223153948c69319230a58f20dc84b8a5519762a12962d09725722952961cabf24462b3a958c837106636643a38a9511d62aa294eca4122b228fa057c823015d483e68a8f2b10992ede67b8a56815f06e438480ae90df2b84546928915411f6e2c69048878703dc1d340dd90a24a1c3cd8248815f037441380af03710ede3a387cc815f02bc37b83b71f4102be3888a8108121aa443791b116de02bc1d7809c815f102420586f70e2246c45b7927d0d524aa48d88445088602bc0b28bb6815f46c493e843f08861b642ad8e3b100a21344ff8a010c16270446287db0cd604fc1e18a7f14f629f45398a1d05ca34d429e8053015d21be37b840b0e220fb436c886f253a0edc3ed4f89952a06045334f719526060453240dd83721c2406e480d95322a342e98a8684932a441bf8aa481bb209c0dc8325081603720e9c13903a5037638880dc83a704cc2dd40dd8066362401886a9088610fc37b840903a620347b8886d1f12483c2dd80dd01ca04ac013800f079a09240c452ab99e229da406c3ed0db221bc54092ab2562203294ec80d1a8546a694e8cf723514b060c08a52a57f009c95ec07723312036584880ca45f2a343098a889e573cac55450d584a60dea7c4c3350db2102c388840916de48c4794922d24ca28ec5468a5505e243527b8c62b1ee1203640289f917523e24406922f05ee0dfc51d480d901a27e45d4922f1f120dfc54c8a8d150e0e5c5444f8995362ab45508f8915394aee194812301ad09063e882410f95156e9038acd157a156c5195207a40e2abc2b08a2284430cbc195826b04414ae61a48a84a56f110c21f866a9ff7043c7fd52b59586174c55741b9904606e20cdd1a3033504860908806a4d721344288daf24d5495e18c89a68373209c0dc523f8ba62b82919c2ff05c118c655a8631157d48a61798a1ca41f182c905c84d23f729ec3c88a7e97e32b3c55f8a6b17e228d28b7ca770aba29ca118c753217906e6118916f037147d60d582dca2df1c14876ca7b21032a0c83fca791d5b198453f4e33954a4a045568c818cc22aa238dd0bd14bd18c655d8661156d0ede3058379931e47ea0f4cadf23ea2b920dcc23103720fb436c81e9250648ca0f4c1e9037210c4221871b1d5a3e8431986310c1616dc01b852b2542315c71941e98372101c21f84430e3607a49418ca500f601cc01383790d960ecc92a86290f7a09fc00781a503110ece2638d8886f310fc2188443001e0edc0d285b90fb619ac43783c3190107a60dc84430e360fb436c81e90b6e14ac82480732022482a0f4c1b908860fb436c8fa106f216f4293915f20fe07a495b89a883d341fc00781a503d10de61f686d92092482a0f4d16f076506e62078025193a0de43c581e9037243b47568be3210143b6218844307da1b647d0854f0c6618c401b8e35001e024c94741e986f21e2c1bb8c9d21da2f8c21f84430fb616ec335923f10de0f0c004804d03d143b61bc878b17c60fb436c90919f4247e21bcc3ed0db20de49168e4b0765420621f844307da1b643ed866b1f4221bc0b2922d21da48c2756cf2924ad0de620780250e3610c436b909106ee327421f844307da1b648408379076e0024026806b254216ec3058ead150243b6903920e876f003c719923f0c5648a21bcc2e105c60de41dc83b70ce54206218844307da1b6484090ed00124a848fc50ed881e008c1bb8c9d088a110c1f686d900fe4ad48768139026218cc95c50ed86ee111422183ed0db216ec8108fa121da4ae60648d43256f0b9c1d952b59b824ace2dd91eb8c162e8a840c71b0862103c0118377193a0fb436c91eb001242048fc92b18c663e828f5c02524720fb436c81b505c60cd48fc8fa10c1647ac41a92af941e26cc8f051f99612483c6a150818dae48e400780e71c6600dc0c185bb0c620b841718b091a8642048fc52ad9e5229b2118c82704614aae31587daa5532134953ca730c2629da952c15d201548ee03d807316de009c91d800ea5373ca454b8a8f1476496452a8a9105e24a6a951c33f065d4a862a7929f8096003a94eca9d19e22a8294dc80716a63e7294cc02700e3) (q (ReplayFast.packedGroup 6 0x4a6e17f81ab0411034e38b80d2858b0b147f4528f866e0bb41d0528195120acc52d5279951a0acc52f40f781ee42ba671cce314a9499e162851c96531ee459487a884531d9c114526386be47d2923c7a9199549164358bc4a4872a346a48a5ea4830c2c0b283d0a423490c543520d8222009a114c35f054e08a40d5825ca41304743285095941e3ecc202c381080933f600f8b4112be33f2849c7a5082a1b0267ecb2d09b633f2069c0d31501395672a8b291fb511be237897880db01b4007508986863a927c8c5dd1f2141ee7a5884f04ca09bc0f640d3904e034a82fc1bf0f4e42527cbc48d0d353c2e3a1869c9d67280c44789f917ba0d34844883696af2f744d8875b1d664582494c48b1065203e1a8907a8f77175c82f45398b12203a202d07d1f2d034e0698a7c8647177472f883684d30fd43ad869a81a7034c53d41d989623a1a069c0d307321b649048a391b1610144118dcb05ee1e6c6c5859f04d226f44fc8ba1100a31d40ec89af16962d6c1914269857e362c2cf89b117ba09a44028a830f7639546bf8b4909121904288853781fa262a191c4b50a6e0c8c1358b571e160f6c20b8463129a2512191c4b5025200bc4558929128e0e2429c841712060f6c191873683b3334c0ec9061150509a64ff89c104d2334a77fc9b117ba424a202c79b057e167c40391db109a27e44ff89c104d32e8463a8129096a22a40de81bf0f3610144558eff11e2251c67b853904d225ea77fc129096a22a40df802f115624a44a383890a7248344bd426984d2007410f8efe8a7312d429c83dd87ba105a906c2bb06463adc1ed8b5684d325344788268a4130e6453c4fa190d60af60b28c94820304ac0808166850f13b42be866881a7208c0694269857a000c231872f0e6e1d3413440d387321b64143839501a62bec5798b0114a2494c53582f1100e21348ed89ff037e27047d08ba081a71b6406951ff8bc6405a7d0cc75096a04a40bf892681a720ac0694885832e4182143c3990db2167c93389ff138227e44548bdd13620a1c6c58a7924e236bc53e8a7b15064834855906110961d246698ba11afe2d241e98489048605c45af8731096a221410f439987322a02352c41d001d0e667d087090e220e6436c882b1046209c35251e185ee0be450c519795221e6c5494fa18e22208c41588270e123e82893ca8719ee2a6a5dbcbb714a9430693e90919b6229b2801c613153931462ee85db19952c8633f86c08d4b167c5418a6d0d4a201440385551c762c841bc89e5070a0e1c53e8a7f14f649bc5388ff71a5215646284ff7a0d612d44f089bf17411a9693e89f913fe2f7445489e306f2279453e8a7f14f649bc33e8df120d61a927d0c6d901a6499279ec33f05660ca2749c2f105f6286a719c5e30fb51a961a08343063a3c2c75243998d4a0e62069ce9313f230245ee8a6d14a629f4069817f14713706900837893cb49f442749b791521cba4d4c83315050e2e1c6838b006d25e620e83ea87370c041cd48a58bca4302222c38b0889203e2f185288fdb0d3c79e47eb8362498231bc7a70d8118263cd89788887063415a81bd11490a1e7268807181248d442790ff050e31d47d98afa850f3ecc58040af87321c0405740e78606269a057c82307320a1c07385bd104e20ac05783e50dee27941ff83ed0db21bf491c9241101e20cc50789b3140a29e21ccc823050e039c80186091f421c64389844307da1b6441588270b7a0e641bc8dc1182a46c21ccd2391b1649f4427928b250238cc9439279073226a2304c7eb2006039c14385bd07da1b644138fa10c12494491c92c3255e20ca304c7eb01ce127c8018717104e362c1438fa110560fb436c89b70c121fb431b818b075526de36c83ed20061fac41380e70b7a0a1c7d092410e2e3fdc221843f2236156c4db4ff79056209c7fb9208936f26dc8f05003905610048934ff7a4824b248cb9262901f203c5644ecf94ca32ec553480f95fe488c55c47eb87fe3b3a192cbe110090a1e2db80e79d9e002c00683e7050e209c41183250b7620ac389880f08021c643808fa10c0648946e080e700621faa6e0d24523e5203e810843f101d039e0738dc1200600847fb4fc9895a29da677ccef15c51fae1f2800d24220de2192c827050e0c94305870106f1111615183cc864b1c4c143cecf07da1b64192882710460a1c222840107fe4242222c00b07ce408495b42879d9e0c94411882707da1b64222870907fe0a1a287cb01154e2b8c5178a651b324a1c71044459d9e002c1f383252042110c3f5866a864b208c192860b104e2e8a192c8271056182c76792d10dfa037436c83ed104e100437e871725360ffc1fe843f088a110c1f2832516de491c319854f1f924a6c9478a8123fe02d40af850ea5a33b3c41588270802182c1f686d908861bf438b80dd201605949474fc98db24b447e486fd0e2e4a6c180928ea5a321ac31482370799037606e884ca59f29640cb8a3ea59b0ff401352cb8c1649c295ac4c1099a1fd2938d27110994a766e58a4a844f089c0c4528594be296c87f8cf0a4ab4a1452845e78bce2aea91dc8a90e61423e1a48df09d9f20ac0574cef8ba62ae25f1c5630ba6221a4d4ccef0f751f865718cf1159118de31b8b090d3e418c4db8abd160e174c573463796122bcc56291f11d9d08ae57f8aa7211e) (ReplayFast.packedGroup 6 0x88205fc823017d16e66c5897a8a1f2a845538a9d0c26372c552414f859a4b0c48240bf829e02fc2bf931b102a21945ec8827218102fe05f850f06060c34956450f950602fc413850f06120b9c53d8a7114da2ddc43785d3129e16e25bbcdaf2469253e4758f7f129d143e05f88270a1e2a6455f8ae9155a29ac910928b16ed143e05f8a7b0b3e143c18892ac8a1f4a5c538850f1af22a345c18a289af315942dc8a1e817f053c71280be976f48fc0d78213041e0a7c0ea45b994424a24517450f8b72143c5468d791451143e2e992c7141e28445048a13142a25ac4e789a1111e3cd406e850f0c2e19f43cd8bb71dba2a147cc8a1e9dbb213c961838509ea2cb44a68f59043a335a0a7d31b1e32053c1818eed14e63b748fd4ce589fa339291fc1a9206943ce20890d89dbb4c6c78c8b85029d389e24f86ac986b48c45168d49186a242a0a7cf19017e43cc0a78a8290030c3476e414f904e29cc5368a7b14e24a5c52984f12636040c434833f143a29f433e88011776053c7138a38a1e729cc87991fb94ee47ec67851158b364452879cf19017e4c6c91290f314f548963b086ad255a219c7f382ab21f710f43fc50f3a1e62a345449295152543ce05f8f191e52219c71350978b32425a78ccf191d3729b45378a7b1d3629fa78cd34326363c6284bc311103d3a361bf8e8c9e33219462c4ead8622205a437c86f15c531a67568a86987b479c7568c69187a35e693c8b82987b174c78c8c3d0ec21fec35683ed1af12e0e84b8aa11706297a78cc5d3187a19f49484c69945228846348a249d5b4cfc5594ea786121ca26bccd79258d32561888728817f02fc541410390d2166475340bf8206325443480bf2636165440f8303061a46c264acc9515d602fc96d4c95992a29ea746c33905664bca64ac0bf1d59081e97a875314fd059e20884d1089102fe081886521f6040c432931b017e15fc40a40bf82063a3498d8f1902ce21942768c950cd202fc4dd845107ca4a0a0b3d31b10ca13b43388669021a22940b380330062081c3fc87f70ece1efa78cc59502053a36081886526363b725c1c37f25e516e65488ab715c22a945318e8d1459040e0818b8314f62a0c78c81e9247e43cc2dc831114fe198499950f385ce0c2498b8a7083d307a45744f1986060c349124b83970629ea5e8c2b321ed2e0e0818bd125be41fc081ca7b14ee040c5414b779e320c4451a41039706040c99c90f30ba62ddc529533985ce0c245388a6d262f174c53788eb142a223c4a78a1ca5e70bac0308c37986e3eca5c1cb8314ed43ce413931697074c6c5d38b8297a34c6c5d34b83a682040e98d886702062e0c173830d061e29dc5e893391506174c99d4b83a6362e0a081d31b17090136026810300fd161e2c38efd8622206a5a6c7ff169a0b7a746c2b31df930f674682b318793a367468a5a96ef0b9c2cf92f316ee2a6454292c70692283c4b589091f32287c188929721e60b2a5bbd2f305ce3ca418893330cea2dda979ca8726720c449a2525f986a3e6281ecaad2516497a61ed03d159e48045568c3d146940f69638a0f12aa13c481e8a9c96ef36bc5bb8a35155a3c645354b779b5e4a5c9639097141e28244848955122a13dc63a8dfb109e0ca41958a5325e61e9c0588f1316ed4d1655f8a23153629649638f7f1d414d0e53b934194da36bc6008a72a67f2abc6348a9aa67b128c24d87f8a6774a5c99c8f292426295492c8bad143d4ce67948a86a66f376c060531b90464c6a99aca610e8a2992999caa3151e298455a8adf14560dfc78c53319e522a423bfc77f0a314cbe38c8180a6374c6c53d532d85de2872932d2c114a916e67c49265247e19842dc532b85020752994c79116094c9e3c88aeea64b2a6455f8ae9146a2ab4535928b1e314c0e9818a34a647178c2c58528a637034c386931aa6434a7c4d3531f84a2094c171531ba6362a0a96fd2df16094c6e98d907ea47f48fc54a531d95de2bb456f8cf315894c6e38980d2a633060c007531795362a1c9898cf6a62b1e6c56453138f362ae2988c559157531c62ac8c711ce943de2e990f69e2b3c54566530f83621aca986cae3029a28ba5bbcb7701ad297653b8a7114a6297450e4f9789123e5a39fc73f03112d5633e8b54a61704bc09b80c896172c2c419883721de1d4c19c8aa8a6130bfc0d082e489a70bfc2694d7195ee2bac9188d70a60f0a941e35305952a41b45545303957e2b3c4858a6aa6030bc44d552ff957e15645675141955e2b0c8a08acea5fb33bc58052fba4fe20348f88cef0e9241b454d914115414be60b1866ea5ef0c2c1e752f5a12e20d2979cb7514a54bb632792eca5e32b3c35492ef953a23ac54452ed954223ac5464ef58f2a1f1477a8b2ca5d71ffc1a352e98ad2159c55952e7984e2c0a972c093001d224e6028892a5c7182c90740d39046034a970c597060a01d40b08e12a5bf480461351cba37241248e589daa35b2ad42b38a2a8bc3071c8d64399803e26442f040d381a60e6487652dd984e2c1296dcaef15463a6c54752d98212042c16f52d7943e28844758a34a5ab2b2c3308acea5a700fc03352d189ee0192964c86110920f440af8c12a093164482451c39dbe470c43b4f0f82763c3a961c2b3126d442e15187af22154ade2788a70a55f1dec1b588489de726c44838ef312f5)))) (q (q (ReplayFast.packedGroup 6 0x45fe388917ea6fb48a4529537b8dee20e263cc30b18f125be4b78806a43b48e44d88bdd10664872241c489090619329bccf5b14c14dde20f83eaa6eb0ee41df904aa6e71c141054ce599ca25ea9b8c8a71f8114262c68508a6df0a9c0d582129a0f1344683536d99da2d4c8b0536b854e084c12c87f2a6d30c148a650d5879643541e7536795e629ac6998a50a6cb460c4045363854a0f1c0fc825c8e371c6c5465361883e11229afc1cb0da5230e2c988c2996f1ba465b535d8b1e2f2a695c5931a55268e4d18a90a507163c9414b878e1a2e1a422c8450f954d6e42d88149b37366c4d353598e861ab491c5357861235b29aacac925fa2d1a9a9cca9006d4d4653992b70a7d4d3e26484cd0d9d48f641988370ea648f29a6c27904ea1b4232cc6590cb6205213fc27b04fe1b4262cc8650df631629a5c8691fd54d2636687f2a68f3f245414b658f5e30945b286d0a68b0a143de533f90ba2faa99dc6d50d9e0a0c3de509795761e3c55c4fa594fe29dc5398f1599e629f261ecab5158a47cc7ca47af8daa437436744c5898e1314367413190ca1c5484b40bf811604c4313882b017d04c60458803105604c43d78c3d10d20c0c7d28f14a64f4c9c51a53398cfa1cc299ac6e31a1136e63718db8a65f09640db4b4590722d1435652b7a56e29ca7a3cf47158d4c9e5168a310cc228aa640cc8115494c5e08e83a290731ac412c86ac8117022c41580bf0c1620e48c3920aa627018416852f3a6262ada976c1d5042120e64158838a5af174c96b814d25d94b9e38a8586a5c71fe43f782790559497e2e9925ea5bf174c529925f14394b6e41b883525fa1d248f852d58542084292fd25f197502ce03080b2a55f1e0c35652a388a2113c24c84ee9f730c247dc4d719ae22bea041c111010522562b28894a5374cd4533529394f229f43a28a7ea5071c6440a41ef83de20da5f4c8670e2a2fa265fc63103d2155c5758af715f648c43a98cbf19fd49969938cf0a0ff41fc53d4729861e1ca2912ca7b14ee4a5453e4b4789e22d1a90bc02300421e1a907c02103622d9a903c775188d475e38783072299443e81b903905be06c403a8026a09f1acc05786ae964332ac277498d88262c8241dcbdd1075230e188898c82930524327487d90fa34ba44ac96b1186242444a503d94c629848878a6a9f63166c77ec7191df9022e401882b011531ae3898c6a9f4b1654386881e9e2b3c5453d882321013d1e96a8ac4987b1ebc4348c3d0b2a38749324c3d8f5e02fc3148c3c8f5f02fc3d78a9114aa3c5430592069e2b02fc314871310ca1654276881f20524112775c595131932066408aa28117022c5404deb8ba62ea45ee904f219d2f660d7923f177b084c107827503a9022e045883914f62ef45398bd923f5321e21e86ac97b31c4c5c24bbd817e182c52a8deb184e299a41ccde9017d20061838bbc8f5f02fc364c60b1b2d022e8eb860b02622af457c8a97100218ac314803701a64a0c04586750cfa2bc457f92e703b721ac15187610f5e1fc2045c0d305662b3457c8f15139a283c411862b0c5200dc3058b0725ce0cfc2788e7712ea0acc49b8905137a097c43582a309da36ec3fc878b0f5e1d0c42b8aff10721cc41c385db0bba086410e88a3113e3a9447288bf082a424c04586c905a2076c0e1480182622be4400867d1e8d20060988a971f4a2af2098d1d70c1604c4315862910022f6454880370cea19f45478a93190e481a5ecc62917b221a42ca8c3d1dd3060470ec30d0e32207a5ecc60b2526182c314862b241e19f47758bd90ec234545534bd997b200da643c76117b120068eb81310c52182c4008a912526321c4118afa990f2adc56384f1187a2a4419f82b3126e282457b90bd109a20dc4078ea310a212343cb8ea49003475c09886290c56182c4009213006e321c61e9206990f208c9038a8515320afc5ec87431666283c61ad29712a9200641191d7026218ac314860b186a321c997886910020602643cc35187b3754389859509da3f9c00b9044986b3ba490b84f105660afc7d8893714124bd401b8743241e2f66432871309da321a098d1d717b2208c61e8ac7156e2a4415f8afb266204c461a4c3d8c160afc33a867d187a38745478a93109a1e4454a87072449387661e8e1d0c164a6c61e91fb1c3b0afc6f5c7131e52219c18682ab1c3a18ec09d8dea987b29b4971867510460afc6348f290e2a04c415f9333187a40f294dcc2715952f665ec8a6c9bab0c3c2cd8ef697b3208c5388a7314ee2a0c2788bd88263166c00a87191c8618ec09c81311ba94a261758a1ca50737a48eb503da07a2ba2756c8590e2a3ab2910c49d09dd485e68a8a9ca3af02fc54051bf854a06b45c14c3b89d230ea2eac0630baa146a8c5c0630a353e965738acd09e22f647d2501d89e6407244ec7a3113940ae7bb902aa29f18fc008514386ce450a885c305237d43e6279918a912b0bac44a50318aba40c2870c6dd2155010615f804083831a040e0465f8cbe442a82fc6df20bd430e2829216a04719f48eb50058b7e43e27bfc2b321853d66152929a88871a042214f1985664a8a776c4a3229d3b7643092ae9d0f17b429441d988fa076273ac47d1d0d0f9e1f390049af3096c8114bd98566174c5f78d4897070c2c870479580c6175473a41c18f2a07043614b778076) (q (ReplayFast.packedGroup 6 0x178401b863124a2134c43681e90796158c69483571fd2203463f89f70ff613cc27a8a0f15ba2b648e18fc089a718b48fc41d383a62afc5848ab5157a4eec55d4091809e024403c852d2092127c2694091817230bc38c80d30e2e1c4436c804f010a0c2c00a8091209604fc0b280b51612324c9e081d3155e2af45588f8f1a1620120e9cb092782074c56d8acd22d218346a58f8e83a720144fc89f717ba31949e393c903a62b3c3a9901283a7201450089a113ee31944fc8ba91d3e3e3c2088add1bde433c4ee8654812330bc38c87110e2e1b6405c804f010a0c2c00a8033012204dc0ac8e1300ea02dc01293cb082210c421b842b07d2074c41f85f90c62494474f8f46907f4c6c2ff8369107e0f2a0e9c137016e04e436c80850cd6074c25290b10ede4f367248ba2a79704dc05b805327964a7c1fe91cf08954f2e09b80b702721c6438887170db2021400690e523f22c249e5844b09a243a424d81d327824f3440289f913ee2ea463293c3155e3e3c55853c3a78a4f0c28d53cd957a2b6c5668f8f1a8e40129e5c00d026e02141bb8c9d03a61b6487290b0a78b13cc2788ac0a7832b9c5728ae915be4eee6f78886a3f3139c2258c9d0cd543960d0836923dd42c6584886d0c6207a492883cb1a520cd48fc4c2f8172013c1858015277600cc04a8159176e42c4617800d21c930be9dd804f06160564709929f002a02e403a8c2f089e0fa40198095208a2ef40d580270936074c09b82db09ce314c8588bb7010a2f2c9e293bd9c9220845d153bb8172013c042830b002a4f0470993bd21a605940af8bcb277600dc21084bf013e114c0048c93177a07540d58211004e0aac20393c4a777013c9de80b90616005414f8b83042206849dd80930d494f0605c804f0616005403c806b00ea02d4641929f185e113c20e809e990700340d0923f190600dc04f842121c530be94f83fd16de009c15293c08173013c18580150e0a4f3c05c803708464ef4228806b098630ac04f40b98e0a0c2c00a91cd009e024409b8159001e384c20f807508a2113c24c80b796de4c1c013404f861600546178705239a013c01993cb279a2dba027c015061630bc38293cf016e02e42c285910b2e166c01b8423009e2dbc9e8911505c94f465b78705279e00dc21183a9013e002c649840f07a21134271886c809f30bc3828015009e38fa9e7c1cb053e08429e6c091276e003a9e5c0b7185e1c141858015239a02e417293bf006e024409b800f078e107c88ac1f70da938fe21184dd0899013e05b8c2f07521c141858015239a02e42c285910b2e166c1fe84a1093e003c9dc804f19260b7c1bb87050aaa0cd41ab91150422072c1c983cf10da2d8471f5115810a0aac14f9115006e4d3c2dd43a9875210246ad5115a3f244545798b05205e2c1a88acdef222a283c4bb93c72792221c56d8acd1f1e2b9a9e4cad915ca3e3c56553c795a62b7c7c78ac4a3f327e44fb8bdd18ca44545678ae91f1e2b7288acdef106d30be00a830b016e434c2c285910b2e166c042911523f20b9419a8369185d434e3888bb6985f2c347a3863103d249448ac89f913ee2f746328c2f21a547e618580850b36165c05b85910b0a44540d78c932789445605c830b002a0aac38b90df1706060c9e08b6f035e16142c880b70b2e166c042830b002a324c9e2871709d244548fc53c5961a3d1c31881e924a245644fb8c651ec147e60d081af089a0fb42508c9323f20aac3f98211050607528fccb0d1e8e18c40f4925123f2488c41393c39bde16fc56e53c1a5da4efe01a8031053e084461283c6a77b0c2c00a8e1308a2113c0af8499237b2dbc8de8026a22b0c2c00a91150126108420e8095001e32166428036a22b0c2c00a911504222e0c0c193bb83aa00d401893baa22b104404293bf078a44549de53bf810a340c9dec2ab0616324c9b48b0d24a23d1c74f863113b60eec85851eba3d6133a9ddc42b0016027a9dcc09102b237629dbc41f23a14ed617982b700aa0b3a9d9c9b120c206443dc8bdd0cee35fc5a48f9705820d444bd889f1d12262a9d8c4c3099a19c29d7d34d0fe509e687d86ad04f210f43f750fba1f61ab29d6c85f202d4eae10f8734a7532a742ac8a9aa74f06c43574ddd8df2239a08cc11901d637729d2c74f0ea2227a9d1ca3d05f62882747c7571d1d4e8655c855915914bde0ac92f69d033a04032539f8de61b3a974d2e91446158c514480d952a2a3c54c880d110d40ae06b8173065d31467bb8c5120554e760c381cea2772e0c0c181d4847f2c2411f8a7f150629dc3e0913b13f22f748298a7ca73719dc3739006a733035c197537f95c233b456f423f956608fc55f521b835e0c1416e49b59cd226d466d4a07814e2c0c9bf8aee814f281c0538a4e97b300545ec4e1195c22bdc57d905315e9129e7088b66847f2ae455b8abb16262c7c3a3878d13f227fc5ee88a913c627046a7921b16aa1f343e5898d0bae176411f84a7113546d687491b4a72f1bd43d740a38ba627e44fb8a0118122ea463289a11b5633fc7ca80ff0c9a193c25480a2a72b41b454340a38236028c7d453938ba64b1a9c8ca852586295a9c7c34b11f14d7e382935ea71b3fe41e6538ba2da201a0f9c59103e54e260e59387802a08329c2c6fd01a54e0e7268808a7030054822537f8dd629328a8cd7922a1) (ReplayFast.packedGroup 6 0x193c3a991fc85b71b6438b80d327820b6c4028a0113420ec455f8acf15ba16fc63b43b19bde392432742dba7822c0c55e8adb160e2bc4566875322d218344678dd2847f19d464441d38172014c0dd81f7009e0c2c6ec8281237a005486983bf017a0a0c6f690ec8377013c1858dd905ca0eec5c140b986160054869804f002a0c2c05c813f018201ac04585910b3616142cb8555037610440e98b0d0c6249447a381e909e220144fc8ba90a36174c54141d385020c2c155871721be02445c1800d263106ee05c808b0b0a16442cb859b0aaa0c2c11f81bb03a60aac86f41d3961a18c49288f4703d213c440289f913ee2ea4632851b0c8a3e5205cc08b0b0a16442cb859b0aaa0c2c00a80b90822434c0e982ab21be06ec11fc23f159a2b1c16d8ac4847f08fc55e8b0706ef2b9c8fb85d3168d08fe11f8ab5156e0b6e36e8ced173230c211fc4f1047e0b6c9bf84f1199e25d45d4851b2462174c36e8af285b727e44fb8ba918ca146c61e86dd246108fe40289f913fe27dc5d489c118ca146c61e8c312461074e586863124a23d1c0f48d2909e227e44fb8ba918ca146c7ca85d3240102e6140823f017200d404585850b22165c2cd85550616005486981d28503013c185807502be376211fc30b002a434c00a8031011616142c885970b3615540e9c1d3017a074c14482ab161a18c49288f4703d234a42788cbf13f227fc7f48ba913c60fb428d844d0bce174c26893290fa102f618580152276084205cc08b0b0a16442cb859b0aaa0c2c00a80b900d600dc86991bd053e02f40e9c71701a6074a05ec21121ba02f427487f30942113205ec1d30b3e49447a38827047d02e6045859b017202f40698037009e005418580c1053e4efc16d8b82817b022c2c285910b2e166c2aa80bd0e221c5c0e940bd802a0c2c140808b0b0a16442cb859b0aaa02445db81d281230c2c00a936f0122009a05cc01506160a0404585850b22165c2cd8555017a434c8de80b903a61c5c04841d3a7822c341bb880513f20ec45d493c31cc902e62cb85850c7616442cd801501a602448da800f07fa3ffc8104091802a13a422683fd001d022e027830b002a031c64b883f18f2014c03c806b027e056404880b9078a0a0420d8469099e074c04580d30931133e1e2804f18f2056400a830b0e0a4f3c01b41d383a61266822844f254612649b7802683a71c4438b871903a511a602780150616031c03580b918f205641e282810836024409f807900a620fc64b800f083e0fa423484d30e32133a269c04f18f2005418580c700d6325c41f8079012202e41e281590502106c007841f07d211a401b829f0822014c8228bbd04222edc0d590dd04f6009c24e84e90e8239247a381e90c6232fc2ab8dcb26a911a604580d3204243ac822441b8d4a15421e2c0b9009e465426980b9002a0c2c02780c700d601e463c883f192e0f1404580d308360a9401384dd08d2114c24f90208837134c0278015192e0c2c06380790116034c035883f04222e0c0c1800f0356106c8e8802689a720fc00a87050846114426e8027087f06ac1528b82878b00d40278c7902b20c2c00a843f0e32319c9ba83c524064bb221fc091009e31e409f80150616031c035807900a6325c267843f176e074a21fc30b002a0aac2718211170611440c1841b001d074e58493c1161a0ddc21f81d2899f2c2436c87110e2e074c9e08377087f20144fc89f707622ea463293c3155e2ac429e91c686ef2c2455e8adb159a45a49e1860d12d102e6048804f002a0c2c063807900a6325c05c8e430992130436c87110e2e1c1438c80d308960fb41bb43b193f228045d489a12786193c6f78abe86ef494431881e90ac63fa42798add15aa2b4c3308ad88173013c63c8159002a0c2c063806b192e18ec14086a5002a013c63c8159192e02e2140c1a10bc200da0b7c06b001d02e62a7863a81230054185804f018e01ac03c883f21ca003c1b48c7902b2024420d8037053e208c05c90df0502322a05cc04f002a0c2c063806b00f220fc872800f083a325c9de4091802a0c2c02780c700d601e441f90e5001e0da464b8091004e06ac8f7409187fa113c225871721d20faa027c04f0122472c0498095107e05bc872800f083a44f402780b9185e1c640698091239620fc0b7809321ca003c20e8369012a00541bb80370c720a7c431924086ef00d426081d508963d64966416f82de0ddc04880950126013c41f830b002a0ec414f828104123d640d08027001e0ff4218c46d12f10ec6414839286ef05bc0278c2f0e3202e404887112396025404980d30e2e1b6418580150f02134c00783b103420fb421f843106ee178401b8d8b0c62494430184cf0c5a07a469489f9136248746f78fdc89a7013c41f8091017230bc38c80d3002a003420e84d308960ff45b7802703563d6413e81d4907f0c2c03a880d82be384a269c43f07d6124425e847482df024404a8093009e0c2c00a816f0762107422591cf009e0c2c2698e1302be46f2269c30b00ea02d405b43b1801e06842f080370842112c26e83b082df024404a809301720c2c00a816f016a057c2698037237a0ff400781a10bc1134e01a915d001a0ff40ea8f59004d05be04891cb185e1c4421883ed0e3202e404a80d30e2e1b64027830b002a384c0298075016e0ff494f816f0342))) (q (q (ReplayFast.packedGroup 6 0x1554467896910564f0c02982df26ae0cd469c853c92d32a7468a8a88919f160c7e2483f8b062b3a3eed35718b229dc37d8b8514de013462c84dd19b2269429992b7107e2872301c9a70096366a26ec4dd060e336462c8a8326ba3f2226ec4ad1fa62a0c30184dd0b8629d430184dd0fba1bec5c2882b26811f762de84ad0c063f1418487dc89bb1bec26e47dd9b1a01cc80846038b1e12b63ee80e10b063d3a070c7dd0d9a12b454186fb170a29bc37d8fb9143a1bec7dc82f518b20efc026894f029a29c42398a6d0aca193c4ce8bdd106620a407044ad8df62e1462c87dd1f7220ac2568a6f05ea180a256c6cd095a2a0a3eec7dd26ae2872423cab51afe2ae23eec7dd105601344128c59077e1bec5c285871c921b34537883f94e6053405091e70c9e266c4ce8bdd133e25ac53c8a7115062e347348b8f080a30023eecc590df62e149a146cd98b229da352c6191f29191653790411505161e2c393c5155d17163c590908a4b36bc53640e19c722a0a028cad315ba1d2456b404d8df601440d48f0301c24e7c3ea88150b2a03849cf86fb00a248fc00681a91e061f5469388150ec21e2c3ba824b16ce0c241d586b1170a29dc29285c5009a213430585bb1c8d149629285c5a4c24242070c4110b8a219407045c58df601440d486b1085e2052070c05103523c0c3b987430df648fc18482e716ce32a45c288130faa44940c388af0756038403d852a81c345d453b80e11056036c7248bff0b8903868f380e114de2a0c8a28a1c80a3014437d81048b0f4f146de41058802107c6ad81048a7b28945618d1f1539145e55685c91535014637d8051102a165437d800f23ae01440828817102a14f49078b85240e009c2178423086a1ac416a8471006e46943c58517026e37448d44471a69a326a082cca1273d03865448a871ad22a62028c8650a7a1bec00791d7241e2e14028803101c2036428b8137039e1b443c587ab045e17148d440e18df6483c23840518df6483c070810500a211c63c18c47004d041636883911f1503869cf87b1272d014637d800f00de008c42c853d23ae1b340828309039e027401a827f00a2037c0708471105a1d843a0410580de0b7c08280511d4e027229ec6fb18fa14f42c384250f5d180e53b8a6f150628744a78a6c8b8b0d841994587a3ae00c40e7453d8df62e0228bc0d924b9137640a886514ed134e38a8ba4899f3dfc95c89d081df20cc41b848101de459a24cce2f0c16106c96385bd181e11ce7698a76883711cc50a40978af24a0c42d87191036161c04b841a88e7223c234441ba506217420d8821104a4302234ca7714a628745378ea114d902be0578e86887f47d4013441b8e2a216476b4097a0222dec6bb804b012e381c31c8e43099a07fc8cd44198ee635721f4c1970dd21d4c40e43c590ce30420a4c5c502910efe6f78add15d216fc55f43b18c5a46521d4cd2d0d061d7a1c9c6db056a1d7c342897a86ef0d2461b42db93fa01e44238371080e14c2140c3e90497131423941d3916225242788f170a7e36140018418837746fc247408b802a0c2c9e781bb0aaa16442c28597011506ee98580368117013c0e9801506164f3c1258037026e05640608135027606ec633837d00d60b6c0458111083e1b3c8da878b05010b6e029813502760df4040800b05b61b3c208837710a2208c724437787262af4583837715990e4e428920123fa47cc53b88870c261aa216dc78b0d9a46d42268c9d050316ec72488568497084410782a5036d074e8df838b03a5022e01b808b001d074e00a80b900d60c2c9e7839302b204dc09d81350182003c03480270812357c5a28b3d094616ec9e641bb80d6005418593cf006e4c2c2cd85970b0a0b6c43640b9883e10042264091804e07d4623406b802a0c2c9e7804f0556474c5c1803702b201ac01082590496095c0d6936307a24c2c09b85910182020489a80910d9a10d49b54091889a1f74718406b802a013c155830b23a62e0c0e4806b02b2009c0db808b2632107c200844d01224bdc1e88137021e0302048c7e51abd022e1858069277101ae011802509d206dc204878326921132027c30b002a013c14080b90e0a4f3c8e683b1004e022c15591d3170606ec01b8159018201ac048841f263106ee2748e3f0f6212843f9408b8116164414083b1004e013c05c801506161c149e78597077e01ac9dc80370752376426e84231c7e46d425083c50422106c1ab8f5503761d048f541bb802a02e414083b1004e1c1418593cf077e01ac9dc80371c7e0fb40dd818b0752022c2cb859b03a616442c285550f161ed46a187e1263a312c53f441b86160efc03582de878b0eec16f43bf81720c2c00a8705239a003c14083b1004e005405c8705276d0ec605c8705087d02e605c81d383a6022c2c2859705b7208c9de41d386d20a0404585910b2e0c2c15587171046304c964900f0936180205cc08b0b3616142c885970aaa013c18580150172014c8698dd9027e0b6c1d882ab21be074c16f43b18172014c185804f011615542cd85970b22161400a90d31bb204fc16d81bb03162c341d88afb15e62c1c55f8ae9249219d450090632402268428b864e8763005418580b900a6434c045859b161a165c0278dd9027e16442c285550c6249447a381e91a52174c4fc8a0117ba26844198d7124ca) (ReplayFast.packedGroup 6 0x32fc2a550c58b061c346928425115e130c951411f8606047a102c7071e06357c610843d085e43ec3f786d5040a094436581b284f309e412882ac9b5f36bc3b990c510b21c1c40a920f21f609e4156406f80de003a620c76118810abe1e583d104ee0aba872c5291b1216ea264c4c9027200da869c58f22651b2e006800926321b2c3574d579aae20ca867cbf715950fc643d83f1168141d61a49074a16303d47d4506f861e2eba7bac84d24161e2c7ba505b8b163ee4295889900e1411630b9370a0834b7457d5029a0de415a810d2d902d11e9e3d38385109d40762e18d571ba5404e43592f8a023209c89787409d9719fc7654fff881645fa7f8c41f07fe112271aca310ac22b2a0e6c1cd1c6a1b427eec4271fb3152c3168fd38a9e27f42a54fb98ae2467a6e3c12d0cd52fce02585552365224635786ad03622fca32ec07b0bea14aa301c78f145d0f9e51885671575012e0e7855b1f7215542a7854b0272189c0258098839f4ba4946404b9fa61c142ad85551f72153c2a581390016012c6e386030012073c2a780170a9604e4005804b1b8e0024666860b26420b8c18c81b5004a0944207844b098213bc32d865d1121073e00b854b0a9e04e4666860b26420c6416a926906ae0d945d191a70dae073c7aa80350e8212441f3844a9fa715547dc855b13bb27742a54dc78dfa3f12301c55b0aaa3ee42a7854b0272180c666c6f71f89180e666855b0aaa3ee42a7854b0272180c3828fc48c07002418c8602999b00242ad85551f72153c2a58139199a005c7e286f71fa63f642508dc69fb3012c9344fd384b206d27e2d34f0f5d333617f807f199a1e047e0c6f9229933362ad85551f72153c2a58139234e33327dcc4250ab52b4e56f860f15a53e6e09c904a9eb307240c44205840a445203fc04f00fd1dbe10283d080ff0da417f883d00fe324c16e806f0ede304c41287051eb23e6c1e4829f03ee0e4636883910f793e6e097921516c93d661e883cb03ee4094368407f8e0a20f421d836905fe208416f914d00fe36b496c8bc49e9f29d42df8a769e5f29e48178a7e97a719dc53c443b85fe10fc250849709463d6421d83691e9e0b7239ec85d17a510ee21f84a109463d646ad82ff1e5e07240d081891f161e0439e85290e0a083c21d86d29f171bfc155820a9eb301cc2974f2f887e128424b8f2e9e9f0684797d377001d10fe17f8e3d16de10fa769c9f917ba20cc8b18ace8ecb1eac01287650fe612444148ed30e810e361ac838d07993b4e7aa85c09d4305942cb8c789d0f2af42e48ada9ce313b43374e6590c62ec41e54e47884638c26bdc4851af5390e9af80369c0f2ad43738aba9bdf14a429584071bdb01ec0134dd18b122c3a6e7caa50dca28f26dec9f912ca416a61bc597002a30da6d7c77318c10fee2c683fa9b3713cc87a4d8da2be4122049c41d012535fe38893688e4b1c942d64d71909a09cc4284bfb86162fea6b4c55d0c9d35363888c3e8c1318643044d4b9bfa29ca6a1c30310d2207a3eec6191aca1f7269cc70d132e102c5c3902908a6198c7974a9f8ac220222bfc57f26b5290e54f8e711485347e1818bae9a1712842944cd997ee29d2667c579084a1c046bb8cbf9c864a8a654c7531ba5329637588849943176c64fc74f10650d5616782cb01f2091c1aa4c9b89061462641c7fd056a0adc43f8eb71fe222aa3c6c78d266931fe37c86d498ef16cc240883298cf13e430c8e570a7e0f6c2324c4785da3eca61ecf351f3530de276871708a130be15587171b7530a62c783c4921f1654389890e982301dc0b080c2981f13b42254be18c32309a5dec4fb0d0625ea028c30700a12ede4398f2c973315f42128550971f17c46e74b81884a1b3c36a8fcd05061d5256ecc1300f6436a049c585002a0c1404a80931906003a56bc09501264d4c00749fd8a9204e43d749dda69e1ebc09c854e93ab0fcc80e884c934f10946928f7509864cea4cdce4112f344dc36a49699c9e3dac04a8b60919f300454448539a9a34a23cec45f0f3a1cba423c8690b2a387241fcbe1100d0ea6375880b16a641821c9c2ff24c500f65ee8ba909e63d4c4198519048e03e42458ccb1106007c45d894113aa00f403282c307260ea44bd403d800600f46b783f887272ea428c848b1ef20e4c43b46cd800600ec87c856f0962119231ccc2914f513762c58ca481c320bc028830709ba013437d8b8501c21b3441f863914f120fe18482e70d6e182c30786131aee3f645608a25129e20ac54446398d9a014418484dd0df62e1431c8a6f143a29cc0a6855f0c9e26745ee8d7f0fbb38bc390c82914f918e60288307105e0384814830918b234946bb842516f640442718139243e16dc31c4051919e316495380508a7b183c56e4051809a33644d286fb1f8a155426e8c59170a1f740288ab315362afc5578fb914460534327899d17ba23ac4238829150d01463ee8fc5193e1bec5c28c5909ba3f1466c89a50fba20fc2aa82bf0a7a2ea44b5899d141e36ac327864d106620dc243824700a24bc47dc92d71c8a3a12028c6fb170a013462c84dd1f8a33644d287dd107e25ac5078837048e259c49a882b12d23ee4414805112f213cc2d6845f1afe1c84551840510a525e69868aa692d325ac5078ac5228220a4564453d8df62e1462c84dd1f8a33644d287dd107e)) (q (ReplayFast.packedGroup 6 0x114c21184d297af162c5eb4d1b8b1e346a0d9c1830365180e380860297fb18845fe4bb9884a189c2a54b798e0e2de2269d221187d12662bc92e709a62fa438a8bb90931481e30685c903d632a2837c59b20dd480e2c9881aa3fb183c9354ef383223bcc36d50a39f2e428a651c559151112e625c8267114d2d662c18bcb002e1c042128b81197d00ae27985af0b5a1b3406a802b08c91d8e15584ed0e2e30bc3fc87630ee61dec6098ca32026058c2668f0f16b20f325ccc62f012a2e628fcc5dd23eb017c5da49299d2a27e45ee85db1252338a8f7d07d1942332c2028ec7109d47ae5ab90e111f136a61c18da8a3bb1e648ebc381109d473e1768b2317be2cd28dec617023a193a01ecba9007a3d328dac2b700b60b3a779c7fb0ffe3bca8d4cf630d3a1a6c0c883f0a33f29e43738a7ea3370ffc2945195967a224248ec91d1e7946162bb9132a2ff10049bb51698876239a44cc58d0a56226403648939e26224a8b1c82f25f5182633e8608820b00340825075900605fa429c5d310a51e76371926c895b0bac83a40df8cfa1e7206cc5f3275901ce02884ac801f01cc007409981be003a040c0d9001d01a6034800e8017002c04040098012026204dc0090135027e004809ea2bf288c5138f531469457621085850aa1451609f866aa2772c9440386e514990d9e17f836698e701dc2fa8c72a25b01dc2fa858d18e5434e0298fe8a083352c53a4ac195822894814806114b53c7e29e90409b73205c38790d2902f209c3b088170b2a160c78f48179b72205c386881510d2441e41492ac9b731d843b488170e8629fc5418a5314f629bc3c88db9147110ae006842aa0b717d482d42f585ea29ba87dca752416439630c8a72902719ac409866e902f20a43b4876121f61c34883887321ca205a883d0e51dd543ee41387610e1a0c0c40b88691c4a3c7a872c3031d35425e8ee8ab69e3f3924905427787a209dc1e5446f880211ba5c4cf0d08362e22308d22d0c223c7a822cb1f184e27e430a8bdd04e241127f2cae11f1a28b27dac08518f11f3e3e587cf0dc60a5a7ccd23f00de0b7a4b9c4f10ab225cc74a4f75823a3ea26b0c4f10ab22e32671c55909e2358474a4c9188024d82634c1652275316601b87b51921310e2c4852897d71ffc2b1851a8a171fec419850b0d352dae01081f5035a1c443574b2789460f2c1e4810d04aa009a4a8c6eb164d09de13b919c814715746b880a2919f03d407e8d688c233edc43945b798860b2a1b3c367078d137604b84dc897724e44a088ef114e21dc00f8b6b0c22140425d416b80f205aa267c4cf0b163f942db471b8b1e3f9a1d9cdcb07662e822dbc82303fe43b226ec5791dae206c20dc30d10e50ece3058411230907fe267858f01c905b650e8a5305d629ba072c0e51e1a0c340b689510f1620ac8d4416d81ca133c3818815205a2fac26e93230bc6219477383b3256503962678f0d061a208c8168703102a2fac62c81ff006e180c36886cf039207f420f800f01ca05b42f1862b21c905b640a8823150621cc0b6842d0fe61d0c415852508361c6c97a88ce82db003c07285290a5a27c494f816d105616dc1c7813c83ff108c36981ff08a21384271887298b3072c8964beb8b260c4478644cf817e133c1888d6c8c07254461544cf899e2fa441580bf1eea180c267870310462ee4992841b25f5180e4118f75099e02fc4158c590c052f4636881fd0fed180e999932525f6283c50492910cee1d243018c6917a22b0c54e925f14b52f464b584f112aa4e4493c8f990c26338a301ca23143e28a450d8bd11449133e7ba882b10462fac91c860315063fe494b8fb52122018479182eb099d180e3018a309ff32a6c543909719ed180e3018a1f19ee28827daca571eda441a756c6271f992fae1868beb10d23ab25f5cbeb017d34fe5998349251234fa7bac0bf205a165405f8051060e3ab65e68fa49b5f14946d74ea987a20f240978ff89b5f29fc5be92909b0f29fc68bcb7d14f932e642d8fea87d30ba459a834907d2283a5d6cc81155926564978ea8911b1d641a58d168aff22344ca870f0afe29da4cac097017e29d4102860f1ee9255e0e4912a911b10944a88e4090b32ab454d93931541081638982048b33361c1e8452395aa13cc55b420590b220542c78859102a205c41282050b320c2475692ac840b216440a8817104a160c65c820506064d0a102c859197220542c18821104a208c10285870a464a5c4ab888d14ea28745298a77132a29c2291cbd314f910f601980310f7d09e651d82b3146d08163838859102a10f42aa8fb50e0e1dcc357818b0d5a0fb442c8823104220946d7881705ce080413c830f076a4a5c42485bd0a46160c102858721f629c43bf8bad14ca19f45314bad975a29da87dca23145e28b433e877e887b3ed438387730d5e094435688590bf2212440b8201076a10f49714fb58ee61c1c42c90fb102909e687d82790d5d25462c18701084a3ed42668fd283b312c410f88f712a200bc30f81d8a287059443583d0a2831c24903513d8fe60ef43f7513b8b2e19aa1b5c36b0bf1445e2cb924e86d70dac88b513782ca2184180836907a2450c1548c130bf2445289ac1650b2e19ca892c68112f605ec3624cdf8be6337a4bcc9790d9d44561b490f990c62122875c61314b53ebe03a8fae997f) (ReplayFast.packedGroup 6 0x209c0298e49077e29c45a38a7287571c340e686c907560c0c712876b0fc21e342ca8d428fc307341d583031c4a1dac364890e8ed71c341d581cd060648fc7128d9f0d92388405f934b2172266c208842f26b21f843b58b0523ca2b3a3b5ca7314ee440c53843ab839a0eac6cf86c90c22005c0e6876b1026243e9a593cc8ed707343b588690d923884239884c902f2b643078ae48f1b39241bc476b9dc243ea1d5c0bf10560eac53646c9839a36c43868303247e1b2440b86af0d5a06c4204840116de3f4401346c98e1a0c0c91f90b91336107c217876b1abd0eae7948ed71fd507360e68a53030229b441588291b3e073475383130756165485c878c839b07347108ef7039a367c75380170d92204c3c6c90f0f1a2a0c5c48ad8921f2a0c4878aba8f1b2a0c2e4878d14fd204e38689a68d931b248728a748d9307345d143ab90e63b849e641cd9d4e005c74d81cd218a209c1d5842d905229b21d5ce491b2d07363868e9b105233640d486af039a2cf462c83ab02ae10b42e28e40885b1c340d486b114da3bac21686c91025336638688291d36209c4cd842514e6149466c4fcf89ce10242294e9b90523a6a753cea71b3e18446d8c8292361367e4128db082cf367c2ab83ed0c9a059c7ca4db19b6229b4794870d1f9d414671090909b631c3441288211c4229b439e8db0a02b0ab40129010834f069c013437580f20dd23b5c76b167a2dbc7e8c06f24f513ae27585f10fc53b5e4348f288c23184476b8e210e5229d477bca6f1056372667b8a6c971302fc4874611950618446e48a7114fa265c1888fd10b3634e453f870d0206388451c8a7514de294c3ce8b8914f5372625f8ab28c23388431f84bf0c22372276bca830b923b5c53f859b1dfa1ca43c64ed79c42166c38690b917133b5c6a546118b36200c05f882b26ae2e243084b87970e29da76bc425134e4cec05d934f22b92e1e7108d66897f2e1c25f872910e512fe5c3899710e60c3400b84be82d32174181836907920f440978ffd02d13a0e49d83f883733e540dc89749c9f163c8d94e219c4229fa0a0c383028246aa6c0c6131a02193c3e28d81141e3382710c78f14f9307e19b8c1e9c3b29fc53e8d3514f535661f9869e83a300d40e381d09a631e3c80a4d278dca27ac6ac4ccd86d231ae13b82dc93db0c044f64b778702330a2b5d099114e3b1c2b5437585c206c41ba82de89a7019c0008b76897f102c386858f08a6113c25f84d2984320a45d14bcd84fe44343f946b39b460dbc6d181b105c6368c0d885fd03ea149c3594b5da6ca2a02594ce4f0b0a0254666854a938b3ca44ddc82b14d92476853807d2541243e3c68a7511ab1724538478d94de28e453d8a7d24de41443c6481d8b9e227a3cec7470f391c6e14292748de31d4c836461b8b9223aa267d32d14a50ece0c08a56831f24746a440e58c3638e453c8a7d01ca063c7a4858b14f63f9c00b8a390dbe1e6c276890f137610441f68c62831f219c68d886714f6063c36f8a390b1e38720c7c18f04cb1c6c51c418f94ee29ec2c78ef70606294c1d989b11109039653c8a7d0cee186c71c80e50de20994189818f14ee038453d858f076626c45ee869b10660fb42de8528876726f41d988d4831f28e400b8a6f1e9229ec33b879b1caa33dc26789bd136222a4830869b0e5e4ce46e58c75031e09ac0ec44cf9742104448742658de20b9c0728a6f0c36287453e8a790f8238e40eb8715060e294c1328a7710ca3d242678ed714f629d43cd8d4a84cb0d2433b814d16522ccc5078a11142a26cc484881d139e223c34d91530322388485783a711f623f413288ef10ee46a41ea8cd52755235694a8a728de31c4c2c7881a81cb29e407286f114721b7c74146f181ca1b6453e858f134a2f3440f8a7b14e621943cd92aa81cb186c53c88d50b1e03946938c2114e649c43058619254e47fc53a40e59c720c1c5298a6f166628544478349143a29f43e0886514ee11a471080e51b9620ac23940e587020e0c0eb8a7d14f2200c53d86f101ca271453a8ec7114e117c5ae48d5862628e436f80e114f5186e71c859314f229f433b8dd514de186c46a82e706220c2451c8a5306922ccc0cb8a0f136624243508d3105a523568528a7b1f621b7c51c461b9baa29bc6358311061228e446a8a52811313e430d80890a8100f62e4803c990b1084228416b860a05aa3dfc34d0bb220fa049c41d084200542aa8093018e03240b7815b1909132e26587be92430e0c98b48cfa0aa20da0f9c41d07fe07ca190d0e117ce0c8430b91eb114e17644ac8920864336ac08dcfe10ca5010e30685c313f227dc5008bdd18ca268441b824712ca157427c8541119e35a44bd85af0236010c6658321235d446643582ab223149263a88dcb18ea1a9c5d0511989da44626ffc5cf1bfd48e62898570a10b21ac0b2860b17fe2fea284c5710a113eee27180369ecf3d9c2324f8b8fe2386c3df4ad790d62d847dd8b61006e0a8c3f8454f83423e2a214c54f0a9602547e24427884e10a456b4f2596c21fca60bc6232109182627c8608828b1934327848702891e9660b87a51e49054e08e8152a46320145ef880ea133187c84c521f82ca21ac5fd521d86923d4a6f3c6931bcd32fe2c18f2d084a21a465f8017061a3c327a4c58b1e9148563058d768deb1bd42c7840b089e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d4c03341fd97ba0cfc41b80fb217a123448b82b30f521b6c44188a3119a22ec47b84d3044217240fe44cf94fe12460818917120e2f7419f82b3217a20dc6f88ea30e8612343a984910a0a168c2e784cf1b060b4444188a3117623dc26982f305de2bc46a68a4e899f168c48b8bdd067e1f046f88ea3106e42f424685cf114623dc26785a711be0acc4bd8041011d168e248850517ba0cfc41b90bd091a3a8c48382bf0b461a440eb82f11e5237dc37dc63f13151a462d1869117ba42f43a9833f106e3a8c6f889170e0d168e18d82bf17ba040c3e090bd0e861d4c2488af11a9a48b2248cbdd02061ca43e08abd18a223bc463880f09220cfc41b90bd122e241c15980410df6168c168472989222f743e090bd0ea63a8c19f8df1106e245c34880410e0f1bec0788f19099e05cc79888f28df72f7485e8753067e20dc2468ea31be2245c1598883114605f446688df11ee25ec0ce84cf008e05cc95d41fd97ba203c19f8837217a245c159850d00b625ec06b812303f91a465ee833f106e42f42468ea31be2245c48382b31b060b4417980fb1106228c46688bb11ee134c2d1c50d00b625ec0fe8385070e2c449cc41fd9e7a313c0fe8b1089232f7419f81030f8220dc85e848d1d4637c448b89070566167c7a985cf1d0e220c451889f117623dc02082311b060b4417984d284632f7419f88370b9e42f42468917056608c424840b181623cf2267c33f05660cac78c826b016112460be897a840f2f7419f90bd106e173c9d2848d122e0cfc1598207046225ea103c6850ea2081a1d9c58121cd0ba62e48ab484eb1c2c81f42658e16398a103c9171d9a1c9c10342318b4e3a240b98f18840f3a2c197417d848a468c0474131861a388a081c17d026221a408182070b163ba2098c207020605f42c58131120e2f7455490bd0ea61d0c551823105ce388c0c04231857e2dd40c586af0e1e0eca103c13114de05f4081858b120e0afc7f38dd5040e27cc10ac58b16f1081e15f84cf147105f60be8bdd217a1d0c1038707042a062c3574215840e0cfc08189071b060b9c4cb420794f22f7419f88370b7a05f408189070566081c75f82d0840f040c098819704ca29ba0becbdd02fa08c453f41fd8052035a0beca79105e12fc081c90717ba0cfc15982bf02fa040c0fe8a71040e3d0456f90bd0e86413c0c582d10e522d3a103c17d17ba1a240fe833f105e209c96d41fd820605f49a580be820705f405f8131120e2f7419f882f05660afc18d8859153607f41188aa90df621942ca881f05ce0b344d58061147a040c51041fd817e1adc4838bdd067e2a8c74c90bd0e861abc0c58d8305ce3baa0beca7514e22f7419f8f528263245c5ee82b316660dfc65d87431e7a313c10a82e90b461a2471c813102fa07f455b80bf0cea081c55841fd97ba2ccc2d186891c72209c5ee8cbb16661d0c48b837f1e7a085417485a30d1238e40be8c4f072a07f4344890705660afc18d8a430d22268a0fec2e906361c5424c917710ca2e420bec395105e1bec3d585c11cd61d044139011004a1d9424882750fde0ab443281fd134a0efa098c395120e2f7419f82b30a0a3d040be8f53104e241c5ee833f105e290c568813122bd168e17487c117ba32ec48b837f189e03c4599848d0e860acc7ab8907105e168c5ba88a30316274c3af871d1c723c0c3c68505017e31d484b478d97ba2ccc17487c10566245c1bf8f571976123462780f1120e168c45189d30ebe2dd479e872711be05cc0ce81d7003e26445ee8cbb122e0dfc62780f116661234159801112f618fc2d385de8b4743c45ee8cbb05d2168c17582e70e2a28749018a708b470bac417850521e22874098934685d32f7465d891706fe313c0788b33091a3cf41598f57120e0cfc174803b1146227c66588df11ee22e44638a7f166a168c6c182eb00ce186c28680d700522c444bd45a382e6067465d80f1057e0c6c0eb8f89211e02c4014879901ae168c65842e9859a0b44174817314fe228c59a878c8d2319d4103c5a712f5040e38181310206081a047c691011d2b4e5698cba98b308742214c158b9e20fa1d6c2a310d605948a183cf1af20eb25fcc0250042181a5cbceab0a3d2e2619c883e85870b0c5f54ad98dfe034a4f6c59113d92b566bb8b7b0272002241cc805172e1f4a3c3c6ad10721e1a569c5bd0a61269e37b80d2921f212480c807b03e9205e0298bb49027102c359852f00f607d45fc8848895f105c25784b50b591f8633d87c7857224da3c6c8df03391cf6441889f119a21fc1ea8eaa8cc31d3c924459b84ae1f1a0b3c59b02cd05a64138e2081cf198471088270cc238840b4935716b2039c539873d14e91dae3a98a788e7b1864364c8291c5d19860b4935716b2039c29ecef72081148e3ad8cb504d105a61d590ec81cf039c2ca8c1481cf0eac0738701017e05a431881e9077e14f4364871d1e3e29fc2918c2715d5148e05f86610ea6148c5248ad51066355c504893508fb16bc3a98833141e25ac42688511ae21e5c0918b2d129a1cf423e83f308c91cf665b851f00763d8a364c3ab01ce1c0405f816906f214f60f48ad3102e183c29e866115a905a6181885d20de05a41b48ccd05ba4084018919c81cf0eac39e90ed06062e9c7d283ab0606206c2cd85550e7a2e9c954878b0d9e1b4420890ad01ce) (q (ReplayFast.packedGroup 6 0x19cc2f284a3092a213453a878b0f221e3c48d8a7b14fa20143a088971eaa109436b427d944e09dc15783cb04fa04ec01b84c10c522fe433942bd8b2e059402783010ce20af42738b6f18d5290e0278a38944f0f4412a82ae93e706c416e43ad89da446c1d68754865f0594027830110c60cbc66649d3a2f625d24d5cf0f0ce1268e8a0920f0735264638284250b0a10a2489c7011f6e32fa488c78b115d23ce17f85090e1606bc5b787751c19232e19a85089177398c0d68da2858f0b1c41b44c38dee1094615844909863f4a18fc31f10a1225e53888598ab229ca40fc53f168e25d42e389b11752241c7f7481da1d6297a3b1c717207d1c9e0ac911318f10ef61de87078422084c0e491548df74a9c9a846998ea62b7a348c5db1ccd004e44b80128ccb109459445a782c600422d1c9f917ba330441a450d8aee102c4f844938556124a284c1af05b9134e00a830b02ca3a848258139026e142415292f6899f44643b187791761124e18590de89231dcc88c448f8e1630e21dfc079217e06ac8cc432f86d6402a17ec60f06f10bbe5b088ae85a318bc89c426585e20792118c7610286081e3d588270e82124c8978e6a83fb2fd414b417d85e62a7a0bbcf3b037a30c425b841681e33d7432740d782ba19943d6922a81630bfc62a4055854a009a023c0270ae2302a020c6ad0d5e10340d181ad20b6009a01fc7830eee4af2014c3ed0a6100462c4900a800300043488bdd067e00a441b8907057e453c726801103fa123a000cbdd067e040c0148837120e075c0008b191bed00065ee90bd067e20dc2468055048a245c159888302fa233400040298922010401f8055122e2f7419f90bd106e0914246804701623cf40b9802903ae065c804872700aa2f7485e833f106e12341228ccb05660afc103897b1e523b7c37d402997ba42f419f8837091a0154122889f056605f4118802912f502c602a8bdd217a0cfc41b848d048a00fc02080471106244c45d810301420e5448382b302fe05f417e82cd12f614349694047820612445818917120e0cfc41782b3057e0c6c07485d901e237dc573832b05ce21ac0b2837d21a901061ca8917120e2f7419f82b3106e133c02085d901e237dc195837d0e0d01065ee90bd067e20dc2468055048a245c1598883119a010400881d702fa00064bd82d1005200040b98329065e0e1c06b402980aa2f7485e8245067e20dc24688a311ee227c46e8883119a245c159819d1692088402380d70052048c058404180aa2f7485e833f106e12341228ccb099e00fc48b82b3057e18fc435816503fa05f4177897b1c962fec1be8f3d189e05cc2d38edf131500fe02a84910206245c4838bdd067e0acc01f8b031462010485e883705a20bcc73e8df907b209142468883113e05dc4c5403f8b461a4400881d7007e0b445ee833f105e20dc1df85050022075c85e848d00aa091448b89070566289c56882f31bf20f64441889f02ef207446688dd16921a6201fc5a302061a440088bdd067e20dc85e874300aa062c5d4859f15b200fc34486b507da05dc132801103ae2f7485e833f106e123402a8245122e241c1598ab31446134c70082f307b24e9444188dd119a1a660ce8dfb205500fe2cf869117ba0cfc2d18837217a01545d48e390e3a00fc8f8869909a605de2e981771451134e483833f14460bcc1ec881c807f2f742d190bd1c721c742cf86910022075c19f8837091a01541228917120e0acc2829229059a37dc44188a302fa22ec47b897b09a600fc40ecbdd217a0cfc41b848d00aa09142488917120e0acc1798df91106228c4c59009119a23dc0c882211bf6035a2d1c1030b462a023c6c78b1b751ca63a191188b4718fc4838bdd067e20dc0fe9229091f37dc177c2b300aa2f7419f8837217a12340be897b048a18fc48382cd0a1a0b444c541fd80aa2f7485e8245067e20dc2468491122e241c159930120ea0bc462782cd1bee4024177850d03f90b4602a8bdd217a091419f8837091a08c440e423b891e1ad20fec5a71315015648382b3067e0b446c18491122e2f7485e8837091a03ec02a868903fa08ec4419009119a22ec34882f312f61c9c194832f024600ec2d180d68d23040c54042ef97ba42f40818917056625ec0bf87271e7908ee48382b3067e0b445ee883701f642f46c18103122e08ec7ab832f024600ec17785c92626035c46589110e520dfc3484729920e0acc19f8bdd106e245c7ab82ef0ba60df42678d8319a21c1e15f87071c950bbe48382b3067e0b4448b8bdd217a08ec197803b1eae048c1be883701f6133c6c182bf05de33441798e4b00ce22d446380d7172a1c1e53b8a6f243e48a2177c10305de2af2348c17f05f90bbe2678bdd217a1d0c6ae805483fb015448382b3067e0b445ee883701f642f43a184cf1b06040c48b850d007e07f411d8f57065e048c2d380d7119622e403382f305de2af456d8a4f15b230fa0fec03f0a1a03ec2de848d00a6220c45d806705e63c1455e4055920e0acc19f82d117ba20dc07d8d8302060154286803f03fa019c1798a8083fb2f7419f8837217a123448b82b3116a22ec463888304763d5c19783870b4e035a02ac90705660cfc1688bdd106e03ec85e848d1b06040c4bd81fd05e601545788d2d248d07f61598bdd217a38e438e8907067e0b440fe8a788b47) (ReplayFast.packedGroup 6 0x148e6f18ab68987489453944aba0062a8224ac407094912165f08a7e88fb29cc7c086190b9237f44288dcb1ae24264458895308fa2d1c7ca81b913aa25d223ec6750c32172435d84130a4611946ab85ad0eba258c509840488f3225c404446f8b2e409a236c5711bda317a22ac5710b1237ba1d6c57117150e6e4b98a7286cb05942c283ad20150cbe3728af686434c44565431f890a13620e9cd711b5630f2077c0ef148226b456540ef9d2a201c51f86ed1575034e069804f06020e5451c832f15060d9440389f718ca0c840e9883f066a276c077839b0c16189c42688511ae229cc95b8897063e3e141f5cc17124d0e6e0778321065e2a0c180836501a6074c41f833513b629c440389f917ba20cc5d4804f14720afc1ca8fa114fe11e43ab8a73112e0c7c72f9166863f20fc1a18a71100e27e45ee8833048e0cd44fb8c6513fe222c53992b7112e31c46b08929182e014c7528b4105ca213c596818b1e9503be53a839b065e2a0c1b280d303a620fc19a89db14e213cc40389f912ca2f7415f83950c1616b42d7831f01dd0e6e53a83210b2e0cbc541830106ca034c0e9883f066a276c538880713f22f7441981651752013c15f839507d62fe422a911b14fe35143ab891b14f2459c1cd80f9112e3d3222ac4ed0cc60aba1f5c1d30642165c0b2832f1506034c1808365100e402c6348a7f09ce351453c891b221e29b20e9c321065e2a0c0e98a750b921b5c53841d38642165c0b285bd2016034c1978a8306ca201c4ff89e3009e28e47198a710bba176c0e9862708f1074e2cb8165201629fc0508a7303a61884311860b18d213441468b2d1f062d02190c32f064216f4824934686430cbc54180d306ca20fc19a832086cb013c51c86d90dd60faa190ca7706020cbc541804f1472034c1ca880313b629c49a385631e6627e45008ba917ba26841908a7f20a6125453e8a7508fa04fc595864f0ea64a9c53c89a708dd0c8653b8a711e6627e405085630f8200f453a8a0113423cd45ee883716561d0c401938513fe27045d48c0905be014c1908bb4865f0da40698301104629d464989db00a629c413e8a770b2e0cba13ec4f30b7e158c5da42218ac629c2069c395044229dc06985910b0a29c42368a73254e115453a836501463be2069ca430442013c180839504fa276c069845514ea0d944fc89ff140230244e089a108fa208c4018a77270a2f745d48a710ac60284541934719c220dc79a874305be014c28d83218a424adc1f6848b0d5a091c3e08a791c7236cc53d905f06420474858447d8602200c411886d18d51156521822114ee276c5388563060216fc279847d14fe1bb440289f91752146c24a845488fb276c3e08a7109e6088453b85bf0ac60c04050836513f22ea401e851b08ab2a0c0298c9281a7088453b827d13b629c42b18301072a057c0698a831926014c22a8a7f1d8a304c411884914ea16f4279851b18de0d9222ac3011486034c5418c9300a6088453b827d13b629c42b186ed100a27e45d484551b2629d222acef901a7056409f822114ee09f44ed8a710ac60c0405088031f920d944fc8a0117522684327860b254e115453f849514ea11f459880d2892b43447a6447d93b6088453b836513f22f74538905314fa3f242b18301110e29e4237d23f08dd11562b1864f0caa12ac2688bdd1752200c3e0803d14ea4e1430b8ce1106e427c12384db12b2256c4538b4104be03e401b8521084243621b2ca43044229dc538856308a909f61108a77066a2dbc1b48365150611b48e58079080e363413e8a73254e14c453a813f0b7a2e5469b8d6888db290c1b48a8304420cd453b8a71268e158c41b8a0f181211566948ce70db20fae3768a79134629fa13ec36915060d9419a822114ee472c4f68d8d14e6021453a855d13a63e3a110c1650b2e11b411089db171e2dba110c46d148609f44358a7f0dda165c1978a83060205945388455044229d41f58b6f08f229cc44b91590c42188c4fc89ff17ba278c23e8c6909a20a344538c51137511f62de88a5110e27cc53c447982ca165c1f58b6f065e2ee41cd90ec87d7139c2f2866a84431154538846d04fa21ac2cb832f1506172430e86190c3e29cc1108fcd21d908862368a4304fa21ac53f86ed0b2e0cbc541863f072a0e6c19a8b6f06ae20dc23c840914da283c5088a09098626fc4f1891514f61e9c3c888b1005e2cb479d8fbf12be23dc4808b4109b21f3c06787d10e8e07746a082208737165c0b2830105ba0b7c0d881a902de0e6c1fe841d09ce0fac24a866a88ab290c538827d10d629fc3768597065e2a0c05081d308fa29d4279845488fb09f44358a7f0b2e2ee46138a7a88df0b7c237816e88ab115453f446d948609f44358a7f0dda165c1978a830142182c36b8a7103a6189c53a84f308ab172415e8a7908aa2dbc42684090f22130c53d445586020b7416f81b103520e6c0b78409083a0fac22a846d24de355a15ec5c909e61d4c6ab8833141224d467a847c83a729c453992b7112e456461389f718ca35846b88c1703a509f62cb832f15060c040b282bd0c161b5c13e8a7f09da402c1d688970e822ffc1e547418b7a0cd46bc884d106e1e2c507913d181233aa36bc07913b60d948cc427d94861bb43e082bd0c160c042cb832f15060594027827d16de0d5c1b284e714da))) (q (ReplayFast.packedGroup 6 0x29fc53c90e50b921d4c4198a0909e6033215ec82f0a0a01142ca80bb198a039c4158a750b920af453f923d141e25ac5298efd14ea29cc2e4890b14390af602280bb198a20ac53a8a7f14e629e430c82bd1471039e5e580e6817701148a5882f008a02ec8768719170102ee4178505008a155c2ff90ed0b2a1c04212934b174e3f7499d831321c602ec1d845ff905e1414022855720fe1c04212934b174e30ac36a83130f6a2e6486e45578b2a2f2c8a580e688fb24d42b74167882244fa066c93510a20334426414b8c1e24d44288d7117ce16bc0918926819b35c42d685af024612cc493407387da052a026c03b01da0352022ca770a0a01cc05f8a750c1e11f46cb80cd14ee013403981670f82141405f8a750c1e13cc2e98a6d0aae283c5048a13126a268442688511ae229e42d685af14f612cc0918675165a2554464804501aa006c07587710ca1155e53b80cd0ba60c1a23ec0cd0a0a01cc05f8a77009a059c3898a750ba62e146ea8f2914da0c1c28284f308f9033653b804d00e6059c3898505017e29d441785ff0aae04c443380cd16710f06030803c819b155430784f30ba621343c5890d05520f041da9141004e1a943a18dd3205228240298935019a0452352cc870fdd161e5298cbb14dd155e53b80730a0a02fc53a860f1c5e183c4149270860f20a43a041eb869229ba0b3c505075641fa039c82f02ce01cc8c3891280e701344178505254e01cc5d180e7220d01ce0f581670e02013453b85050ba601cc6ea8f2923ce29b44158587060e39ac3a0847d941e25ac52e430788220c1c186c8291c710c1e8818ac083d7059c380804d105e14141d5813100e6461c953884d0f161b3c368842f1d81059e380804d14ee14140b383ab03d64a9c5398e2f0aae37ac415897514ea21346eb86a483d71c047708425115e266c36a87d50d95059e30187010d6e013453b882f0a0a4a9c0f58e2f01ce20ac5398a7914fe29d42c3855719521d4c507901d14a6440c0b3902883d71adc28285d300e629cc53c8e2f0aae13c44158a7513aa1a942088e6b1c721d0480e8a532052283c0b3c05b0f8639ba026c04d03d629dc0b3882b14ea183c6108a7702ce20ac53a860f0e32174c7f382ab10ce155462b890c83d73ec4521416794ee20bc2828a6d02ce07ac3078a750c0602fa0f5c58303d63f9c71741eb9226482a0b3ca77009a3d04507896b0a0a040c4ce8975057e1c642e992a7256e29740b38a72809b01342828a771f620c1c05f8603254e479c0f5807314a507ae5398a1d0ba629fc0f58a78860f3ec4026871914ee141453a830717d20c345d391e7143a29fc53c920714e50c1e38c882f14a6340c4398a75009a1c642828073174a15542c18a6f14f613cc23e8a78809b29dc28285d3192a20045f48a4316b6013453a860f143a294c2b2814d060e232c69d404d817e01345294b5b97d229ba521c2bf16b629da400cc95105e29dc521887310022d6e96f8a6e9487325438c8a77105e04c42aa8583148629fa284c5091ab610245b74a438ba628745398deb148633c259cc8671e3927265ad89370e5e1cc415c846108b6086459c492b9506216c2ca881905ce4d6c38c870d197208146358d1f1042388453d8c71104a29b494b8a7f14fa4a4c5298a79147234bc4e4892a98e30814637c8211b0d31ae1028bb7904a2084828491392262eda4eac975175234144ea851a98bf42646b88b2c98ab3b1c665477198321dc2627cd2d0d3d19666678d771a4a1c0432c4c4587ee1a7a61ec8731029302e1868bff8b1e311225fcead017d0f163c18d5c82631c3465683c5026212fa13dc27b2739115e22b83ca97f72c5c0774bf98eea389a5dfc02716de044416f4b3b80b62cea5dcc06d25ca031a5cac07710192e466bb84250c663f125a7c8a51c6a3d6c5648561145d2d26131916e82670bc40994b319eb62b92594c71709d2114a406c30b101905ae00a83051f5e05aa58cceb5100d25be21184e308a104ce375819712dd04ae095813301912b4e1a482d30fd2014c34f83ed15a52c46107825104212b9e36e8ac495bb0d2c8508e18929f253c30a86170bae176447c4adb90e6346a56cc79716592b461868bbe95630c4490141eb8ea607ac4194a43933a3602513c15b2226030a118c6f3046101f603e852e93fb2ec487c49f39ed635dc5bd86fd0f6227f24f6cadd19bd277e2c7870d2265274e30585bb1c9104ee09d91009177164c184837485b7163c16d91888bfb1c442fe81f511752736007852a934f304c4248da305523aa23e5c36900fe21242fd843e85c301e418281af05c11ad620686b48d774b9406143b780f64c3c013431f8e12398a0eec5910a6105e637081790f223fdc42641798dc21e4435d8cf502f227344e788a9181228444ef880510661f2c323831e82f31b841db8b9d025222ac4718b2d0f222d5499c89a7141e28444df8c0913c6334c40387cd02f207740e149a7906a20cc07e823908fe2d0235dc6e1076e1e444ac884d114e04a463a43b78cfa1e445be8bf504d61aec1db49a38f2227fc4f18bf50f991ad63ba86b48417067c152820a92c70684058495f945a158456348a594561584562480399da29e23e7d16d1a791d0671c88328daf1d443a78cca8d7748ec4ef42af821201dc18b82ae8cc7392c54041d3933e074a25fc4bf0755) (q (ReplayFast.packedGroup 6 0x29cc1898d3914f21f7453a932307da23040ef409780a2010453780af002e29dc04b8a8301c229c432c830881c303840288097150629bc028882114fe010451c8a790dd229dc0578a1d104638842c392931e9e342452989e716b226849538d2081c3014402081cd008202bc00b86f4812f0114538882f15b5014602080af040a2a0c0228a7101c230a47b94041815e2874020809714ee040c9538a730abe0b6c53f820500a22fa45418a5314de01141a4814d14e234ec2e18a75172620a472781fe85b7025c53b804105b62a0c99f8a6f02060c265398825142d0b6e3e0804514e220bc04b8bff08364a0a081c041020629fc1028a83008a29c42bc91b3040a2a0c0228a71008236cc0724103812e010438187c109ba29c40228a8302064cfc537410380821f04057810316b2294a081c09700821c0c3e084dd057e0e545388045150615fc53c809714ee01040eb80af143a160c21288950a9624c44cf860b08d234844158f4e812f010430180410e0624ac0228a7117ae162c8168a53015e28745378f0d05ce3d2453f809714f22cd450a888f028229cc8ee8bfd165a24ac020804514e23d2453f858b205a294c3818bd714de025c53c8b3505b638840578a1d105238bc94b8a7317fa0d24507890922a63d8c081853512a90b6e3818bd72082424441481fe820724ac0208703008a29c45eb8a6f0b1640b45298349015e28747a48a7f012e29e459a8a0f1212454c7b1894d127628248ee8a731e1a0b9c50a888f126a28444e7897713661d4c0818d3f00ba1a845ba82b507da0fc43e48539003a44746988c6714e9040e49580410e0601145388bd714de162c8168a53069202bc50e8f4914fe025c53c8b35141e24248a98f6311e247745398a11139e06640c8887b09f6255494b82b3043e3b443904097808224ac0228a710b1646ca020c1031816040c04b935d0b1e294c16d804115050b6e5398a7b040a208c2428a74812f040c04b81030af22a0c9ae804114a5040e53880bf14ea0114495810314ee2a0c1028215904a47f2081ca71008a2b4454140af85b6294c0578a6f1f6e0c2416d8a53015e29bc10a8867020620442c98baf132e43b216dc103061222ec9ab871305b643b2057c215020620441848bff042a040c4088309132e28e40818a79015e2a0c1f48c1a82070c242c98103103502be10a8811147229e41028a7f10b629dc18485931ada29ec3c8887d0e8618e40578a74842b0c242c988bd1a5631b440a8a6f1472294c3898f5114fe29e41f48a83104a0c242c98f5114f231b45298d2b1472065c45e8a6f102a1c4c53f829510320b9c10a430994e20114541820514fe24ac53b8309017e0c3e31c8a74861335b4173830914a60c4451c8a71008a2a0c102830f1b3e29e40cb8a7f14de0a5410a8a53147229c40228a83040a367c53c88290b0d08565378a5314da149494b8c1e82070c4451c830f14de0c245298593102a14b4541821508e6219453f8103137508562968a830b260c4451c830f14de0c24529821514fe0fa453c85b7075618446398b3c8b6f0c3c29682150b2630f2296c8230a5a0c24529830f14de0c4451c820514f220842c3ca7f14fa38845cf452d8b26161c205852c8b0f085418883aa88e70c4418489c4875730fc1d54215840a2a0c0228a710e2a28e42c98a75216e480c40a8a6f05ce0c244328a5314ee11cc2e18587141e282448489350b6e08540cb8a78842b06340c58205150629bc6208a7d16ce03a468a884d0f4208522dbc3490b6e085c16987ff056a16bc2d6884d01da12cc10a47158e2a2ac23b8ca7b163e200c4798a7e8e33267c5078dab0c9a20cc41b8e45090e459a387cc0910124d9421f8e3a8e1b1e0c28946cf89e627aa352d1e1274519464c38a0f18ed0f0e1a683c28bff1d5c6bd41ad8e12102c2c484ed0b52114c0d680168a5b07d403b852c8b5316242b88b0e8b2b3e3417989f9140238646788bdd1c0626841a787a30f421e3c0b48cfc8aaf01d45b3453d88b6171c2d644bf8616387a24cca01134246f21d8c3c70fce0f2a149d29d1491085665d8a09126a21441c18d710692317c45588c91d1216bc02681ef056e0352020c04514e220bc0208719102a21cc10a92a71b2e29b44ef882901c9085641780410e322054439849910524614072416d835a398a0b4c5d7193d039e6b88926808329bc662907f01ce05a4020816d14f501063878db9008105b6073821514fe0d24073821502d2230c53e867d1c420afc0b68747211e33dc5078a11142a28745368909139e223c8a9814110562d545d191dd14ea118422f85a90b422cb487a82b510f5040e081899482d329ec0738215030229b453f8a390f3a1c82098d0990d0e229a073c04514e10336149888c8177002c9724045905e1414022859501762de409880cd14ea12fc0b4853c819b20bc0228595017604c45bc850501ce29fc2e480cd258e353c15ec8291d9d0336022859501762de428283ab1f6220bc09880e70e1a17245298a0f121225ac2798a6f143a0184256851f03160fb435840bb808a33144178505008a16540738a53105e1414022859501ce02ec06692c514da283477e8a1d14fe0acc0308e8d15461d4c0b689d0819b20bc28280450b2a039c05d8869108e28341d840bb808a0c6c41580bb198a0af41ca80cc87633fac81e40cd94ea) (ReplayFast.packedGroup 6 0x115e22b83ce8af33aa442442778ede09da10fcf07043d0cce55992f31acd09ee13d91b7066514fe2518d0a898f2f746e944a99ba620d452f8349154106360c6887a873f1a1c62f425d854e09720a2c64d0a7e12a40a242ed86920bb466488091c3217642eb8c090ea23ecc5a0909b0702131a187c999056e0c3a196c37f201a0e7c4648b41046a0cb22b2c37f180e34522afc3390c92214229cc5770ddd14d67418b2c8a5b1fec3498fe88a13108401b44dd80f2492a26bc48307ed135615b887e898f12f430a8b2c897b27e45ee889d109912c636186c70cfe105a247cd7102cd12161a7875910a511ce3c98ef486a7135c26a40f5848e247c4ac8353003603d407841b586ae0b8c16f82ff036911a62eb874f1a7910b63a883411c31106e39191ea87e304741d243e987da3fa207fc127025203fa1d5d0011e050dee2ba8fb883a7466c0e9416d8e2205b2194d19b13990c4e3f8865b0fe50c4627687090fed0c3e27e897a86130aac247430389da1c243f742f593820b8637290230cfa1e9463a8f7d1b950b6e60b8ec7165a2134427826b05a31cc4399868308fe12c444d405590c62ec473283c902c60152166c4e717610ac615582ff07910abe17f8508850335dc5bd82d1171509b65f689cc845f09c44538c50840319d43d291ea83f3013c0b5c59102d641220fac58d02ca00543828b95171e2c4401341b3860a1c445ec418581f23a1209ac7112265043619b82b3126224bc4848917059a0ca492d826d024a00ec0768c02821723ec14c40db8ab2176c1768ce31012122c41d89f8817f20244fb8b8d125223e204dc30b00d2030203ecabf157a332454d40718dee30fc8c291c500fa3ffc05f8b3d021a01c4782809b06fa042a04dc10d0dee30fc03e80bf167a026c3b08769081644cc2c791c5230a1ac443680da821b1bdc61f80bf0ec2102c9bb873b0269036e7ff80711e0a043408581851052149205fc07d1ffe102c6ad86f7226616448e2918526f630fc06d8eed1e0a3b9c05f8071168a06ca089c113066502fe05f86f722661644205807d1ab630fc9bd80db1dda3c147738fff26ee429c09a809b1b4a131c9a28332817f02fc1be807d0816356c7ff86f7187e4dec06d8eed1e0a44cc2c88ee7238a4614812813500e22d144e98850826b01f437b840b0d62107c16d81fb0da502fe03e86f7187e102c9bd80db1dda3c147ff81350046485c0388823017e4dda09ac6f722661644205807d1ab630fc9bd80db1dda3c14773858f0aaa47148c286b10e862d14048837b026906161e58201079904d60c5882d13a621b42dd8135056238dc68a839114de07e41e5410b8bde2a2a06dc6f7187e01f43c1809b08161dcc1ef8fff26f6044c3d980db0216061420f80711e0a17bc416418580fa1bdc20586b1187e4e7c63f87d71c2d042e41580bf26ee01c404c8d11026e0cca06dcb6122e902fe26284748137043c6bc8f0480fb1bdc89985910b1e15548e2918508161ac40c58c3f0e8601f43b987830ec207d40d481850306026c18b9165045e20ac05f93530c6a036c199810b027909fe4158e48845f3ca4917813483eb1bdc61f807d0f060f7c3b991330b22163c2aa874308163b0c03d852f0b7a2a043878a0f1351044e13f822e80fb1bdc8c291330b1e30fc03e81f508164dec6d1852f00f6198c3be86b103160a045298825252e044a140c07b0b3620f415741b393a62e8a03ec6f7226616442c791c508164dec3588c3f00fa06a40d9919510da01ec2978d79021a0b7c14091b7231e0f3418c42dba38a102c37b8c3f01724ddc25e922083671bdc20586b103524dec61f8eed242e14bc5a29377001d01f637b91330b22102c9bd86b1187e06cc76182811dda485c03e42818dee30fc39c86d0826b2a5c52a8a9915262a2450f85951519044e029922d059e2d245a89382817f38a437b8b65026a448c142837d0f161b542128c3f0e86471489987390aaa16443de877307be1e0c3ea87d9050202fc4e98856817f16f42f781131d523b4c05f421585fe4532102c1a30df244120ffc7ab0fe5077e09c8dc683a714a429584072531073600a820d2712072401b806d144d059e50089a109323cd4493411f981212640e94103a2d20b848c140e585561d9421f40e185560f245e2903f025e2d8205fc04116b902be4bd82bb1391025e4fc896517ba170c6e987250085014633a8c310c6e410a022c5cd0ca1010602880411506081453f892b14ee0c3c77c8041812e014453d882f2102331404b804500a229ec417908101ca29e40208a39015e287453b8c2914de0bd472a8c2d085a253c68a409793be011653880451506081453f8051017e29d453d809717c229ca04bc58300a229c40228a83040a24ac53b80bf14ea025c1ca8214812f29c40228a8300a202fc4958f4f14ee29d42798a7b008202bc5378d1f14ba259c794814a80a3025c0708a71008a2a0c42e8f2d01c229c40228a83012e014408f8a5280a329cc0708a71008a24ac95380af143a29dc2b28a8310463d3c53a805114fe010451c932d121625b44b88ba916962eec4ce900509a2040c6cf8a788207018427986e9032e411c40f83ed02cd038604b805114fe02bc020934b0e0232fc4d28a7714e60c0c5298a0d10523c5204bc051012e24ac0228a710b1629bc53f80af0082005c51c8659134a)))) (q (q (ReplayFast.packedGroup 6 0x4df431f877d018e05643318033002a134487484ef0936030409c8c79088e29fc2ae8c09100a1b9c3b48a78818329c49be855d0a66030404291df0b7640146a390b4818329c417380c10c76014c6ed899f0b7625ac73040c7818e130453884d10c7e43a453f87870cc64df42ae80150c76267c6048d23100a1b9c53c877714f518ee53882e7200a184c68086530b7a04fc99b85ba818f29c4268863f21d229fc3c3866326fa1df4173855d0a6613bc01b863b004a126c00a829f103a29e484686e7088e20140638a011bb6268480285ba903b18fc33184ef0e2232aa3bbc4d10cc64df400a877d05ce08143c3809b0eed1e1e2ae85330c7e02149538f1712ee267c802864d1d224d1a04dc0150802026c0dd4777802a0814388863f21d2207c9bb809b1956009a3b4c63f16411c4e27c855d1bfa35c460b90311f0a2dfa380c577011a46e42128d77002e112c24d84c109dd1b8e37186e10e251bd62f18dd08ca30afc17887b2892f359c53b427f80e2225424b826304fe1da41bc427f8ca2125c2fe8f0508161c44358818b163a014c03888950b06098c38a9285101227e448382cf05660de413f922e8ca301c444a8583092e1c442058b1d04c6194437a8a6314ce207461346f591360bcc5168a31189a28a2328c497112a098c37a449780e222542c1889d0ca23c147738dd10e22102c6a68787092e274c1bc46518e2244cc2de889d00e222542c185550b121bd4380865110111c064fc88a517ba0f141bc92010c2609fc9214651900a1ed444b86508deb1c043bb86f4914b27e45ee88331b8122763888e2a91371acc1798a24912f0bcc58f8a308b071c442c148958e22461223ec87f12b9033e2e580cf08fa14621b7c36f08a91f1e3e391c2804300940108606911b104470a45e58bca17a4013487d82ba2d8222cc86b09da1c248a087f908b227f2184c86b061121d6435862b02ba39c2439c4e50c5219ba438c4ed1aa921b6385886b0556057461c838c90cb16b47d6864e905b0b7c17181af0631206e1f68d5e8e3f24dc38f884c8137057c04d421f84d6087a3bbc76919e9136e26d864c8e9f183c38c447d88fa259a2d4c7a117c9105e4b2841708c216b220bc96512f615bc15c8e8a878b2b2c5648747159d0c7e56786c712e62afa11ace3920d9070620b8945129221ec0e088b0835b06b489683c4835b06b42d48777063d02be4fc80af13ed037e69a8c63137a26fc4d889651152278434e872f16c6037c78087cd08c21f240b982348df338fc01b46dfa6fa487c3314487a22600da04bc4f913f2025c3a784c6854313cc5f78f52839b2c542d9414f8566053a0dbc7cd090e1f4204fca9d0e1e15543f3916f0ac201c42768a21186e00540fc8453080e067c2b8802702c2206c33581390992027c15081b710c9067e61b8423002a13b47f882a7039a09640cf87f300da289c5b0429d82c217a433542618bc614a211ac261046907f60fe829c82ef1b7c0bb41258ffe0492070c6ff01c1028e30980a28c7b1ff46f341038df2040a0bcc74702f107e61df81f88b3f167c31e46058b3e1812415c59f1059181e2cf86068c03167c30044758b3e11d223bc59f08ed209e7728a748bd717ac53a45ef8bde29d22f6c5ed14e911ae2358a748c6718cc53a462b8c5629d2314c62914e9189e3138a748bd317a453a45e58bca29d22f1c5e314e9134e4158a748977209c53a402b8b9200aa11ac235097505de002817681270c1404940e185fe03821dec59109a50ee61dc83bc90d31bfc5e846cd8b921b32045c7050115039638b80e489d70d0484442eb97223af2011c02309d50506175814090cf159c8fc41058dfa041229ed3670d8d011e2c48046894f1c2c253446f89e614f211fc6dd047d112623784488ca33f94328436b90c60daa0ddc711037501ae382806a816f0bfc05b48658e0a4e2242ed2370d65216e2c88b9490a71bf44b741d180620742423cd79164d20f637b8c90899f218c267483b8f62391a411c589171d207e38891be81731bdc05c481b8b1a3042324c8a50c9120662fd81e2902b257c3284811912e16ca047c245011d1db63b693a6876718bc1d94803a33e16ca1f3c3e70de92006703867e8fcf4ea438747dda5fe1b1a3ebd16b0d8d1f0e4fa86488f7b2c4c33f47b59636196a3d9ce4b0e251e7620083268b7716ec53a47939aba102c2c889f10f051b0e37086c28ee32a0c7e4883280fb1dc49b24041808201f23bec041244d198e02086628edf01045034769808247da39dc04124ad012e020804a8e6701045f941cf8082073a053c041014d1c96020924c8ab701042ad422b808208aa18ac04106291c8602091e882ff01040bf4715808227a218cc04106311c4e0208a4e8e1f01045554703808221d22cec0410b391c060208afe862f010418b46f580822c0a374c04110d91b4e02088708d8f010458346b380822b32349c041161119fe0208abc8cb701045344659808228ca328c04115f119260208af08c6f01045864635936214a41f691608b67010454041258b5a16cc09291088c2315dc295460394f233b453d44dd89ba47022dbc7172701165602091831501164e71c84a88b1f362c9c589f911521cc45258aed1a6629922c5c3ed2151161e2b385190a36017c61944dda372127c26e90bf221640dc8a445838b2244ca2bfc6b3121d) (q (ReplayFast.packedGroup 6 0x4df4005808514f61e4495480c7010a030487680550b664df433180150efa0b9c2c28c790196060c05d808d1b464c1c1be81de817742cc05d41df818e31ba0c1c2e70b664df433180150b0a032c3be8c79018e021406090ed00aa29fc0c18027260e0df44108d168307101c1fe90b325c9030604280550b664df433180150efa0b9c38881bb277e02f42c28c7921ae46ea05ec5b3018e29fc53d937d0016022e9538c26810b015406385b326fa002c53b8663002a1df41738705132229cc034881f0376081403880271c7e024406086e901160f2a034c5b326fa002c3318991254e29cc8b780c714fe1df453c902f13ee319403484110df615142c88fb480d316cc9be866313221c14063800b002a0b9c0348591209600cc95140698b664df40058663132245bc0638a7f14ee29e481789f718ca200c5398705002a0b9c53892b7018202147b040558b66031c53f937d001629dc33180150efa0b9c42d8a710ac6015453c8803205e27dc63280690e0a264453992b70df603047b08411010b113404283ed21a63762034c5b326fa002c53b80c714fe43b431c8e9080ab16cc9be800b14ee1df4331885b14e2158c0638a7f002a0b9c38893bf00aa29ec05e86e10f222c7c14489ff13c61f44268806914e6161463c8451012a1422034c5b326fa002c53b877d0cc6216c53880c714fe294c3709295197a29f44108a8280ab16cc9be877d0cc6216c0638a7f001629dc00a82e71322081453980c1017201a402a8cf303c1031e2d9937d0016198c00a8a530efa0b9c15587170926084c0c180c703e61e0c355815f03be0ec425f932b0fca3a7403541df8b664df40058663018e1e4c52982e70efa07cc3b987430ee2283c4bb878302be29c438b8493002a0aac109818303be043c7098dd90b0a021490c8a73254e15020f9c793103e075438b8493002a0aac109818303be29dc13a87f310c2134427184e915064d1c03580272656057c1e3810f06b6384c5368585254e3ef2063c77d0cc616cc9be81d505ce002c38b8493002a0aac109818303be294c53c908d22aa4cbc06341d589261c5c1558283017a1ec403540c7818e005415587170426062c9b584e300d6075453d41df94ee00542d9855522de158c53881f3177107562d986dd150608fc4028e3913f220a40dcc00114d904ee38b82ab006a138c79280bc818f124c00a82ab0e2e084c0c187c1072a3b1464583d10ec64cac0ac8b6081374f3c37c4055801629dc2d98a530cc60b9c7098dd90aaa16442c2808514e229cc95385bf216a026c4ba8a8317522f741638cfe801716cc00584e1018e04ec33180150efa165c64b816505ce075402a8991012a29ec01b829f037101560ea85b3018e198c3be82e70276002c27380550b2e00540b280cb192e077c0fa90ed0e221e7410781a3253d07d638286d483bf198c00a859705ce1df40b2904b14e616cc0638a7f0016139c64b80850196104421b8b11041e009c03b8a711d3e200c37081a314f6107c39341d58cc61df417385b3018e04ec00584e700aa138400a8597192e05940ef8037012a09dc0fa842b03a909de33180150efa165c64b85b3001613841738165018e04ec273805503be00dc04a80cb00a609dc38281c9089e1c9c1f683ff080229c440892b710063fa213bc663002a1df42cb8c970b66002c27082e702ca031c09d84e700aa077c01b809514fe032c0298a7b03aa43b43708fff064e29c440892b707d1077e00a80310396071c82590ed04ee4b92005d37d018e04ec33180150efa165c64b816505ce077c0058031053e072c0e3904b079e29ec9728863210209de20e879c801700542cb8c9702ca002c09c87552095002e2cb801502ca032c0058c690ce2044443181f503aa43b47ff90b283eb165c0b280151322072420f87272095077e2cb801502ca032c64b827714f61c144c893cf16221144229904b041213240ef81f50222127c30385e484ef165c00a8165019606e4152820921021c447e78451041e114c01381a307ca01a2104c8630bf219ca0dcc211079e1c4443190808277165c1738663002a1df40b280cb192e04dc825899114f604ec10484510896002c388862d0eaa4204612829f10c647540dc42098cc61df417384e709c200dc14f8c250373084410487110b36420443182768017165c00a8c6908a2112c08885270e22002c64e413b8cc600542cb82e70efa059464b81372096264453d841d084215249728037184a0a7c2f08211034610dc84088630ce1031e9be86630efa1b7c7d08c370276124a04dc5b326fa29c433182e709e2026c36c880513f227dc5008ba918ca268428d8f171ad2014c0428faa813716cc9be86630efa0b9c04d80c10556124c27184e9170601ac5d881832656322a04dc09b07da16cc9be8a710cc61df417380c714fe005422684111f2a2d1c4bb896100a6267c5008d69100a348c09f880314f6376421193cf040a02e424340c790c20aac807877918262ec425f409b8b664df453886630efa0b9c9118d0503721b644b38ba9082231944ce8f171ad21934042813f09a200546ec844d013621841558599201d026e2d9937d0cc600543be82e714fe200c370809b040a29ea060ca710cc64df431f877d09a243a4063803302b213bc24d80150182182c09c8c79086a111c2ae899f200a12ec99d83788abb) (ReplayFast.packedGroup 6 0xf2e37e84ed0aaa156c00a8c3702b6114c20f8c9d0ce507de5db88250a4a07dc1e5884e879f2b9c53d43cb9d2229ec5fb931483ef13b442f86fd08e207dc5e191a483ef13b442f86fd178607da02ac5f900a907de43486d10fde1fdc3bc81f72065036606c8a52878f005435d43478afa1bdc1a343bd9d6e1b0a1ddce6d1fc50ec65578fdf150d0e964fc83b110a10d1e2128fd885fb0e9484e83a281e70d1c5d580f2836f06dc17e43b9884a4d7c3aa8fcc8763241c48b889319ed0de61f98b2e86e723a47ad8c1907ea2cda0eec9f913fe26c445486db13c61ee40ee43718dce312c9cd817503b90dbe6fe8aca86c7084473f432b8c5600da17ecfe30fa1095e27983f51d9109362e591f483bb33d45be878f20d604a40ee4211856a1352107c19120c501b6036820e83e7183c53b41899b66298a001c00307b6395a06cc619153a2a24790833706fe4b0c2d58210811b02345918649101102365338a311c6a21e2036c5f3011a0cac2c682fd10be209406c84ed0ce605840ad8c1319be07cc1b98d91049a095c1ff83fb256a1fd403690dd03110cae2f9858905fa217c27687e30ce6042429542fd852e20844128525174648544f24297904209761938e9084b34d945b986490dce38d20eec21f16c5023604683710bf6077404683630a4a0dc419a85b304b2097440c87151012280c4478a771c5e3004255847b144909761b7808c847f1bf4103408d904202320c3cc8d0d4502360468079127e061c2f68225875a20942924187a0920236046893f0656061c1bc8da2830f0234308808d030e24fc74888250a5614bc21782cd1c621e2c106cdfd109a183c5614187927e0cac38188491b5a14bc17184072261023604685270bda0ec414b818713e620941664187830e49f424b41878aee1094380870513b9023603d83b1052e023440c80270aee0ca40d283ed1d220cac2d9825915aa0c5411f8c130e2e0a9c12e8187044a083422084330fe614ec2a5423f85fa08fa1d8c297104a27b42f9828121810cae2bf84190e050a5e14b820e864f0c9c539420f904a29dc292820e852f2094748829706550eb65e48a7686f30b8c0d282e303561cea1aecd151e4d0cae1958aa7153a3594554432b86562b245658cf915110cae30c8bf71a2a4a1c6b28a94864f18645d142f397922fdc56142cd8a4a2f2443742c784da009a152c36f052f337c3bd877908d9077603c840703b909de235800e84b316540fc81cd839a2c5c38742418252420a11fcae316622b7a109c80713f227fc4d889c10d361b045754211a5020cac544420f97923a42104c6f7084a25e2102c7350e621e8423141f5a10e003a0acc5c91b3503260ac80c88273164442d89910e0a00540b281391d4107ce2c8852883bf218c0c18881059a44d20eace891cf221fa0e0c02d0c4906ee3cc8ad8818f05942cb80c6827701ac019813a8307218c9208849054a17e209cd04b027204dc4118027077a0ee4983415f83aa1d8a095c84d1a0e193208fc69b0d4619ec121819a821f172443940b58556304c43080b481bf005438b908d04b2084a065c799052d02f60b2878110c602f43c2849d0411031e00a8e1318f2081494f841f0f3902ee2c28015018e032406580370176043c9df40c9812a031e2c28c788183005438890c6817b0a9412d9240816b0db425f409b9f7201dc1d640858c2e185442587d104822fd46db40698c1e170c08f405581923e6c336400b8b664df4331877d05ce005402a808514f61c14005806907761c1a005c5b326fa002c331808514f626449538a7322de1c1402a8335018e29fc53b8a5305e61df41ca881f00e229c40458a83268e2f3c4268d3b0f2a1e643cb8f7481170db4048408580aa16cc0638a7f26fa002c53b877d0f22021453c8d6725524df433180150efa0b9c2c2808b0136043c406408b812a0564985812b0c6604f2042c6b714ee16cc344867521da2ec41ae9297010a29c440c808a810b1e4437085631a462e6c8038c2713fe13d427884f7096a185c4e081c080ab16cc0638a7f26fa002c53b8663002a1df402a813f02b2057c04289910b0a29ec3708791013629e48768675016a03041f680df14e2158c5cd8411017a112a06fc0c107da02d42d9937d0cc602144c88a7b001629dc0638a7f0efa01540ac815f0f22026c53c867521da1b842c280150a0a2084046881914fa4a4c2f684ef1a1a037a060c0c70b664df433180851322002c53b8a7f0efa01540ac815f14f61e4404d90ed14f21b8406040bda6fa161453f84d109de206453885631a4628044d08c490a9502d606385b326fa198c0428991001629dc53f877d00aa05640af8a7b0f22026c8768a790b0a00542108183089613042a880b51e7202f20c1c0c70b664df433180851322002c53b8a7f0efa01540ac815f14f61e4404d90ed14f21b841f680c1904229f49498ba316864db43238844817b29c480d8e9081371b849be85850cc600543be82e7103e1c440dd8327004e114c86b8411093600dc72d829f14e208447cf8d22810b1df42d9937d00aa057c0ac8663002a0b9c042881f0e2206ec013809b017902162d9937d00164a9c539916f0efa01540ac813f018e29fc53b8663002a0b9c53c902f14022684679864f0ca629f42688c2714f61c149e78037084620842288591268d01562d980c714fe))) (q (q (ReplayFast.packedGroup 6 0x4be11e8263104a04bc539823d02be002c2d9812f22de3a4453c9297104213e453e867712f62eca0afc06d10c20da417f8bc505623ff4609806d0556218438b8c3b02be2ec42bc412f80da08f4430812f052e1dcc41082dd02be0dbc14242dd892201b2097c06d10c20da417f82b1178a3ff40978c1310920b740d585f9009e408214bc23d052e02d6036886101690a5e036823d06663a444308821052e0dbc1558577050a32bc609852b1ff60df41d6433380da08f44308333016b02d40af433386663a42142c06d05561c5c4308c3b17621d8c7c58849087a0a149c6433390420a5c0e7836f0b660ccc1b783fd08bf29e420bc6dd14f50ff600584f31b16202c4fc897b104a4a5a1b7c23d0dfe01b41558861084a30ec5d8829f16c21fdc9af8fba853f32647878f64852f08f4131c4cf00d909761c583cc847b01542d9421394e2161c50e41f38b12114a0efc00b1011060e4888d6682cf0c745be40bb8b7e059a044c089124d024673e8a1c80ab20847488055170d022e0f9920a80ff1c14175405580da218c412805500fe05948d8821300d901fe11e807f04c6060202ac23d0aaa01fc131806d10c60ff404581650616015404886730cda130438880ba812301b4440884103050156036830b02ca15544318b6b002a0152045c07f00da08f42aa82631042218c2ad834716d61c444f2809101160df40b18ca7079a0a7c3aa40bd9d261eca03fc82100fe18dc11e855500da218c93e80bd03be002c53f880713fe278c0c0816514fa213422f860b110219b20efc1df017a08f4036886306de0602109c3011999077e11e855500da077c11e80bd030349dc53840bd80fe49f414b8637047a155441280bd14da29fc0c08a530be601b4431911523821d0c71d88e91e36213205ec23d0aaa0a5c2f9852907da436c03f927d1b1618dc036825d001620645d889fd017a1d0c6d6891d0822084a12ec5f300da44540eec53f087d01fe410807f047a097420b800b14fe209496081dc88bf1e3c67a8b7d0c160df433883cd09a222ca20bc06d10c6012c1b7c30102ca333212ec07f04ba08f42aa85f3104a14a41f6836f001629fc3928f7103024de21b7c5f32382121a03fc821047a01fc005841708be2094748836f252e29c440384f314fa27e45e9897a83bb2a3c52a8a930e4a2a1c3738b230a0e077205ec06d017a060a22fc55500da077c2ad441794fe3a4420b8373a42a2e8a1b8c99107cd01fe036886306d21f2c03f804a847b08f441083711d2220942368a7109e60a5c1b983fd00164a5c53f8a7d22ae29ea1fec06d06d242ea1b9ca7f06e62c7c53d437394fe27fc4e0898f1472182c376888d1c39031e18580c686e30a5c1a3823c86630acc30c8ba9120e245c4b28e77177a0ff4778846f0d0a3e1c5a08e8b08be1cb474b8330847b208453c846d047a29c42798e90847b29fc1b9823d252e4e6c53e423d86e629fc00588090dce27fc4f189f911520c6c11e81dd14f908f63738a651eda4a6c62587cd047a0dc224ec6271f990dce53c846d104a3a4453f902f13f229c42798e911746187c373837305ce127433b8a7c80ff01fc0c1449d975226c4036836912f62d3416e85bd03163c2c88a43738c7e29b413886e714fa4a4c3c7837286df1b645c041df817a077a093c80b0b7227e202ccacb0c322aec1b78bf712e6016413984b7024e276224dca5909e2296a0eec74503b9124e2798e08882f105c5d18619159111b613185f3052e15d429483ed1042124c005846d14fd124e2f982970aea14a41f6806d1042470488a87430a7e10fc71d847b88f611b62368a7c890f17cc140447b8ede2bbc57e8a4d0cee1a6c5a98fd488db3d6c53c443789f2254220bc78f1a95095e5d484371ef239ea076cb3b059e1a3429640d18a4625ea057c67713f227dc5d4896512f631943f082570a3616bc2d682bb1be6105c07680d11cde1d34057879f13310f562df839f8c1e13cc4fc89f7140212645d4896521fa268423685190b5a35c434383d51ecd0e7649985bf0c1e13cc84c8bc91ae221341cf839d13b212cc4324471901227dc5388a7914ee13cc80d85bf093243f2225c44b0cea1b7440489ff138227e44d887a51de611c44558f43042206646ac44718cea1b7440489f917ce3bcc76d900688db174464d439f8b7e183c5e4839f2132232421b899d13f2193c1ce8808886f13cc5d4846c844b10dc538406d9d2201b411244638cee1d34231446d92ca146c026856e88d728044d085bf0ac6136a231c1950d39112e97585d4888f2a6c2b18aa0888322a44d88b431cea34c221bc56314ed10d61248a9114c645c44278267251d10be66d87b91e263372215c2b71866499c34f43ff832e13cc33b880b12a227e415a82b713622ea43dc869f07fa30ca1f7c2f707dd0f3e2ac83ce87fb13cc2e5918a87f7296c87f8dfc87eb4bcc893406d8b66208403643e98f160c0a036c06d104a1494939406d904a01b45db909103ef1e2c7b541cda2422982036c821176e01b4412877310be171418140d985ce002c8a681cc80db01b474890e524e101b60fb88250a4a01b474880d907cb2fdc1e543d1957219dc55a43cb90ba2b12036c825176e07dc005806d0796202406c8e9087971bf4276885f0aaa156c1e58015186e2d84229841f0fde1de420740d993f227dc48b80d91c5d) (ReplayFast.packedGroup 6 0x104461b8a3883bf1df432890851f41057e4fc8ef302bd01b6529806b0016105c056880713f227fc6048bdd1de627043d4880f01a201b42b38a2d143219d43d28b5721c2228c84a88e51442070c6748c2e830315f427682870ce6197c3aa406d900a27e45ee87a9175248c4779815f0ff61ff433a86911ade01b4516415f900a27e45ee87a9136248c41348ccb1dbe401c15b8c33058a418a097c86b22320aac61787431c0a1e2c3d681550b45049e0978804821f16f408740af89e2308c879877e80d716cc53880af12d2204403540d18dd6065c13289f913622f744838ef30f52203c75d91b5199630cc62740cf901227dc6328c17017d01ae056806b015e028400587c1029212ea05dca731252358484a8a6e80d702bc0358969102101ae067800b015e02843e0806b017638e406888091cb227e4547803d09a5034605780cf001601ac05d858101421f0406886ff0852109c0938149901204be01e89f88177015458089910175049e313854c8177015457987d714a202ec1ff84d3153101ae0568e39019e02bc05087c100d62bb456284f11252202470c89f913ee0d3c1a88bdd115200f46328d611682332c16d874080d702b40678e39015e034461b842300d607ac70c40d19c72202470c89f9069226c45ee87410b7a445c5538ca51479033e05780cf0ab225a452d40cf815e077c4fc8bdd019e296c24d805514d6299453089f913ee2f746328d610e82305c2de911714ae3f6c8f740afa03e02ba067c05514d638e482b849c80db01b466540af815e16ca05ac35b04b902be5388a53015e02b450e80610ab6002c40489f917523d3425d40af94a629c42ad80ad1c72002c70c8809069e0d444fc8bdd0e82176c6658a79143a01b640489f9120e2ea40308fed1dbe147431e806c815b015454140879fb6020e6d48d6123dd01b60568867056a0adc6194055847a02d403680550ee6116202ac5b3016a021c02a82a514f201b405a808700aa44dc0418e3b1472209453680b5010e01540368821226e3a4405785bd0bf208cc0c080d11faa27dc3f08a7d1faa27e45d489510576084a057c0b5010e01540368e91222a304c0b180cf015e03462798a70819f155480540af816a01540578c1301d21d0c04180cf10423f544fc89f713621f84068901f024d02be04380b500aa01b489b8083025e38ec057412f810628e2057c0b5010e01b402a9137104a3a44410812f0b7a29b42ad8fd5092629cc5388a7d0c3202ba097c82514da015405a808700da44dc88a8c1301d21d0c2ad8fd513f226c44fb86eb1d22124c41087e101a2254453e40d18ffa0aec34e869b032a30cc5384087810e16ca067c6d9170245b2043c08700aa01b405a85f3019e01b42f98edd10c621241b68046819f169c6094087847a20842d980871d2102ee33b880b13f226c44838ef3085e39da056c56700c21a5a043c083147229e44128a7d016a01b4043816501760b9c05640bb94a629c494b815e815b0dac88b4087810602f40438a47149628dc51f8a190cee13cc2b380610d2e209413c4087810602f4412808715da2ae45328a93145e1bac2b381970566202c5a88d1c810f209404180bd010e288c50d8a2b143e0acc0af4087816a209404180bd002e02b45308ab5151e13cc2b380610566049c80f8ac50c320cc44ba8df51ca210440438ff507da1474067896712e224d49618bbb08de1a0c46d82ce815b020c05e80170f8202d403683950dd602ec2aa855b0ace407c52c8a87259e2adc15980d10a0213fc09789af137231644768bbb1d123bc416788ff015a07c2097c2b30cee1a7c34e83ed0e96303c1fb841112722e8443b89c3043a06f445640d1950e0acc55b867701a224dc4de89af17421a7c20883ed181d02ee52986eb1faa27e44d88463120e19dc0cb83ff0d3e1a74543874b056633547668dde816b208405a80bb00da04bc4098861047904be74885b3017601b405a836901060154412812f13b60b9c53b860f147229f453c8a6d143a079433b86eb0ad227e450085a9179226c44d0846302923a943a584830d3502ee2d98083147202ec03680b5020e01b402a886106d21dcc42485bd10423a440418a7714fa29c430782630db21b9490786af17f229ec0d48bbf12f2082417384110735098e2798d671ac61e6c1f68d5114f502ee02a88211d221f0404180bb1471041e06981ce817729dc53e822514f229c430786eb0b7e13cc6948d67136a12643d08ec712b211aa05ac5b300aa02d420c80ba816b020c05d8825016a155453b9111020e453c5474107904a4a5c410800b0106453c5498a3b24b219dc3758b18816b20947488821010629e408380b504c64442083c0bb104a29e404191110016209494b81071d222084131d2970016020c0368395105e183c8a78a7d101228ec92c867713f2280437591ed1912241c4d08262820f20840418adf148a297c5718fd50dd6041a05dc0bb1d21049e8b681268177089453b80831e52002c036839514e2183c4048d7101762f22131c48306a9057e27981970dd619dc28a83fe825f01b41b4886113b638f44d341078cee065c46b89f8816b45bc56f8a4515c62b0c52f927905e210da041c23d025e0b74036823d025e1dcc3858d9510c220841558e1b04ea3a440af8c3b016a2ec423a8849050a17f4300808316c245fc0838c991a21)) (q (ReplayFast.packedGroup 6 0x3dfc7f68299043e3c42120c0ad04ea02360cc88070db22024021806b011a04e6175916e811b01ac1208139011a0ee46478d76827304e4035424180d621ac1558c2f223200443c58b611af2213c0ae8d7283330154056804314a601ac4fc89f714022f744d0819914fe1bfc12086d30952164c3a187ab0fde13444f98279a2de432c53b424180d6064c5ee86ff0f5237fc6328285166620cc54e809f0b9a09e427c8dfd17ee090462a42858e9209e637f86b704ea2ccc54e809f045509d671c823da1ca1b220ccc0ad008629fc0cc806b13e60aac37f820d22de0bcc4258a77025728044d089f917ba374c2e18743025506664fc8bdd033229fa09cc30b027106660358199106616f4008422b98ca13e430c8dfd171a305c6b889d883331bfc3a18e390f56447a001c0030e25064e37f858909da3fc44ab823d077105f64fb84f90c3236f487e4043808629e2033c01903260a3c75882d3074e0adc0a888b700cd010e529806b0a0a010c05682750db21dbc37582850c7e162413c8a3d06922ccc70c8a0f141228544d98909181224d444790990456234447d8029215e03ac00d815102fa407c1e54029846606641a285710fd2014c01486a0845728f4132822b1b66290430c8d15028f20a451d40eb91f625f466590af0b9e051c075856d09f218642d74265a1320992142ca451ba6359c507878b181220247b5916e84f321ac07682630ae235e41548dbb0f162d846fe8c9916f6290213ac6b70a0a201c69e89f90b7a170c5ee8b33038a291451e80ed1499071669e85cf100e27e44d885cd17ba1ea444f893d114624044728b3313fe222c0e2404d913e24f46da404394a601ac2828043015a0134134c6eb147101363ad875d0d6e201c4fc8c0917ba241c4b280011bfe2d0466588c704d20d247d9909907022cb430e884d096628e40cb8d0f059601343ff85b484d31d743ad880713f22f746ff889f127a228c48088e513fe222c4d881c51479099676391d70ad5010e52986b700d614141ca8043015a28e40f6c75d100e27e45ee8dff0eb6228c480889f127a23944ff888b13620712021c0550e861f5c3b786eb0d1638e43ad8db304c645bc5208043148907160cb907b053607b40e280050cf63112131c86b0dfa03b427686bf0ae107ce37e84ed03e503ee07d80fd05a5067e2c484ed0dfe00540cf8453080e4afa12ec37d1bc908f65bd8f3f16c10046008887d185d02d60b180b48087010c404421d9a8a1d4c59189f917ba20d407e9179123632a42e6821d1d0a332c8ee9099114d087659189ff13c627e44d886e70522210c3e9421389da1bf45e640f581fa1a747cb8243131503b637e8589222e4a9400b8b6110a608dc6dd40d189da17da035c5b300aa01ac07a863100aa01ac07a863701a203b457991f115be29845778aeb0ac634a4242923113f22f74747805515de28044d08af313f22f744198b4108e625144ff89c124ca12645ce8e5d11f207a613784b081db01ac07a80d1043a002c02a82130c6e03b42b181e881eb29c453c800b01e907361e089f881eb087403580d1042603d40e786930ac626440e6421d8016015403580d115d2158c07a821380aa29ac52f8be314cd0346538806b01a2057a0f2c84d025224940c4c389005a2fd40db415f80aa43b2068c00b01a229e209dc80913fe278c4fc8ba913ee13c46b083bb051a033a068ca5300d604ec0af849d015a17246a2837101a229320afc0550276156403587dd06422c8c6a289f90b9214444d884bb0e4104ee52980f580d602b440180ec80d701ac2d940df81be04ea076c80913f22ea44838bdd0f52057c3fe80ec80d7002c5388a7900d608940358213101227e44838bdd175203d40c4821d0f520794076815f0dba2b8479b8aa4843b015440489f9120e2ea457d8ae9155a30b484d844a842701ac07a8213044a1f0402a8395101227e45008ba917ba241c4d080ad0f52203c0f280ed02be1b7457083af16561eec24c8f351aa63f840308e730ca9057e0af880883cb015440489f917ba203c3d48ba90ffa1ffc15a82b703ca30cc36e83af0a31084e02a806b01ea06240e786930ac6264457481cd81a229120c4c06b01ea20244fc8ba917ba241c0c480ad0f5203b40e68db3041f3f243a040ed8ff619ec07641cd80aa2f7473f897b0d5213cc25d874081db19e434880ec831301ac40489f917ba2ea407a87ff056a0adc05687a9101e30cc7e4851881eb01545358a5f14c22cac2e98f330ac6126471c875d13f227fc5008bdd1382268441b8f3501ea0d341cb91eb0312296a07ac05514d6174c50089a10ac63cd44fc8bdd106e27fc4e08a610eba38e424c87c10146296c6d981cd14c642ac8f588a71f2603d20f8d11901bf0aac18580de82b321ac88c874302b243d431385bd050d01ae03585b283d72e846698c7504de26620f2c9b117522f74779897b0f52203c215406b80d629c20efc6db21c22f743d48b570002259430c8dff17ee332c8f58e5710ee0f6c2a3405d89f613f402e406d86a220fc07d812080bb007c665894110ee0fdc10740518dba20144ff89c113ee43843d289f917ba1ea46328907200e1b6c60b82b7133247ac2a180511b0a065c178805c80d729e4035841714a601b405681df00d6201c4fc89ff17ba3bcc4e087a9101e034453d8b5721c2228c47281c31b3a) (ReplayFast.packedGroup 6 0xf5c43b40518022057c056805100ba037c36e880713f21f040eb80d7005e295c00084d3150900be36e880713fe270485589f916ae19d44d88bdd01da280c447802f023a0e0c7598b3f05f900be36e86750f4a42ac100802f069a240407b883e81af1b7440389ff138219d485589f916ae26c45ee80ed026229ba02ec05d0dba035c028810b015903b63ae883504861a72065c6dd100e27fc4e089f901960d0c60a40cb97ba1c8c36e86750f4a2d5c8f58ea51f95017606b805100ba032c4fc405d80d6017407640cb815a004453180d710d6014403580011522032c09780ec821704bc40340d7815a38e403580d70aea037c36e8d3d100e16f431a89f881bf004453d40d7815a38e40088d8b0c7e01ac28280d70dba34f440389f913fe27dc4d88bdd138231945b88f97106a090c29b86dd0f4a0fec0c993b31591035e02882ab015a0044035850514c62bd456380ed13f2037c30c8d7101ad03b6008880903e2205206fce390c7e2f7445493b30f521d0441a86d90a6e36ec23f878b16bd035e6c584f901ae27e44038dfd0db21e3206bce3917ba22a400086db12f61ea43a08dff056e1734076405d90d606048be911880a3004405680d714a6057c008938b13f245b4501888f13ee31944ff89c1000201ac06f8a7b00a2051c2ba8bdd120e26c40cb8ad314dd01465ab86750f4a42ac3e08bdd0f521414085819702ee15542c68e030402014454e81411449014633a805d00a1042e5ee87a9148228f46d48cbb23d6229c08583c282ef241c5ee89b1032e3e7456983ed153a064c13040dfa71627e48b689ff138221ac0bb81910cea1e9406f857517ba1ea408b815d0c5e47ac3368dff0bc5066643587ad0fde1fc42728236832305dc435938b13f200040658a9082ef45b49c589f913ee31944ff89c10002064433a87a502ee28ec520819309a505de9c589f922da27fc0c8867513821e940cf89b1032e3e741f68b5717ba1ea44b28505033237fc1008ccb113e187c4a1893d10a205dc3e481231d1216d20cfc9f91362065c7ce83ed13ee31944ff89c1032606662f18c42832719d427c897b056e077a0c8c3950f8200042828a491522134c0f681c4826304c46658101869a3052044c08917ed037e3d6886b01bd03ae3ff82bb182e26644588b2d1bea254c43d846707c5035e05680110c7e01ac28280eb01ad03b66658cb311de4eaa075ce391b1645b49c58d3313f24ecc52540d79c7200448b68a6314ca28dc87f880723b621342c789f9037e06f44d88bdd115245844c4883516be213c18e81d8819706042b885f10ece0aa406580d7071a1eb206fc18122fa032e2769239030100a62c486fd09da03b4131857104b609543fb8b6102ba26aa00dc2b3178100460088a5300d6006c05680df097614140658aed005233d2065cd451646032c2eb89f90bb22f747518e5d003e254c2208a7c81bf006c25d806b0a0a294c00880ad0c7e29e4065c6e7164627e49d98a7c8053182c6bb91f28037004452986b700d6141401480ad0036032c56f807f158a08348b787990f2e20244fc89f712362594632800281973514046c5c314ed006e053880713f22f746ff8ea30036201c50089a113f2013456f8b410b86183c6b384c703761f14904401b9952006a001cbc90c1e13e400191c6809b1d5c2e68d3c805301ac2828a53002218fc0568a7900371b9c40389f917ba3a8c6ff89ff13c626c48bc91cf0ea635142e688a31682227c480895b127a13646da845d0fa6065c065401194fe00a4008801b14a601ac056804d13e645bc40489f90002134c536404d89a601ac37f819f0b1213b42928bc70087178c33581010b7612ec2628d890a51007602a8aad15324a2c159833719ee3454602810d251e24841d18267097223ec14c8019003a3d145ea832c805329e400d8029002201ac00d8a530d6e141402180ad013e27cc02640438c7e294c0358505015a027c13488071a7a27e44d88bdd16661ea441a8a3d1d7614da008ca790086006c52980ad14fe01ac4f9801122de20244fc8bdd0f5202343dd916f101227e45ee809f106a0d4450088c503ae037c00992a7143a21446b88fa316d9023653b801194fe01ac2f18010808729e402a801b14a6010c3b78b05149a201c4fc89b1110a12ec57e4043808627cc03540438086006c52986b700d61414046809f009b45bc40489f917ba20d441980fd0f5228044d089f718ca26c402686eb1482291407587bb1996250c0c886a10ff619e4818419183221a341608ce4809b45bc40489f917ba20d441980fd0f5226c40c98a41032e3aec0264193901227e45ee883510661ea450089a113ee31944d880eb1df61a6c52287fb0f7630046788c1704e62db2075c0fd091214dc44f8613127a23d426b409f897638e2046c055008645bc40489f718ca27e44838f290036294c35b9255159e48044268d7110a2023429e87fb0cee305c5c689d8811b01541ca84bb16021d2c3d083550ffe0faa021c06b0036178c076801b0053134c7c4401b94f201ac0cc880710121b6409c8a7f008601ac0c9863f011a06644048555100e1b64056804303ae294c0358505013e0d241208b33141e26cc4848029003608f453e401b9666282484c8349141e242450a888f126a28444e7867704ca234447d80eb215e006c22d815116be1cd405587a30f42))))) (q (q (q (ReplayFast.packedGroup 6 0x5f64358627050e21c415485e482470064084c1ad00a903565638cd31591018e3c18109225101763b08198803316cc53b805d003201543e082030246183c0be8141028e04bc799856304fa16fc4fc8a010932018c02d8965134215bc4998f3501aa232462f417d8d6e060c2e1916f101212644fc816917ba131c65d817d14b5080e00c805d024602b40b6880913f2134c5ee92c70406174c0e2417782ee27e214bc6d720ba332a0e6c5c909e620240e68bb480bb29dc02e80ac83cf01c402a405d872a006435b80550f82048c02e81e703061a4a0f3c16910110176269805c82db1a4c4b481ce80bb017495641698b8628044d08c090c1e21346b884991e6a276425e871880bb00640918055029a202415586f300ba134c020414d8d2619940e7412380aa01c400c404190120a3c52940198b6629dc3e080550d1200640a6816900823ca40568563024629b2020ca59025e2acc55b8a9b008228fc1a483ef0dca27e4501883f17ba223c2ec85d70c82192c8f18dcb214240220b4ca77015a00640a68f2914e2158c4048c09072a015434487c10ba62cac0f381690e32183c269416993f22f742e98837048e158c5d486891c0205a453d89f917522f742e9883705860e540b686cf14f908861708a1883cf158c40489f917ba174c41b8b2b048e28044d08f3509322ea44ff89c111163ca451d933114aa1b941708e012012122c84f85190a421fec03082c91fe63ea20a6c14d0b6505a63e0871d2012122c28c84f309a5053653b87c100aa00640b481e70d12088402080ad0247202450089a113f22f745d480550d121f042e98b2b093220dc79a82470246298c52b907d185a47bc4539009116a122c84f85190a420534968412393f22f742e988371402268479a8499175222a418d8f3705862a944148ecf246a19f43cd8dcd024501064048a03111e27e44838bdd14b204bc55b8a9b0082478c7008be706920bb4616909b0bae229c80488b515ba09140a690c883cf29dc0eb8297053220244fc8bdd04060b340f381c48533158c1fa429783ae1c74110880913f22f7410181c507aa079e9c9801c838b04bc0008a8682ef2ea42e4890b007905a60b4801914e229dc02a870b0ac62024056856305560174269416d93f22f742e988370ac628044d08f3509322ea445482c314f629f433e879b18ea048e4f58123124e13d44a5826b19ad05a653b801914a629b40568f6914e1006600c85b2824738040b48296803307140b6850500aa1a243e081e722de20244fc89ff17ba27040bb8ae114be048c5618aa1148a30b46d480190dca19f43cd8ba11e760c3a0bbd16f1d72143c0bb82c508161c2414c42c594c60bb457a429985324a541768a5a8533299463d8b3283cf015475c840b0e1215dc29c829913e2079c965854c838b01542058709028605b47948395038a45bc40489ff13820ac453d41c5838a0152160c80705ea27fa158ca7d05c228e2146c60f0b86123c5e441c58e1246120b6c16d00aa1c2c2058143098505de09581c51b9606420b6c28d02ee05b402a420394ae297c0a08a55258a1594963416d8e16102c2bb8e5b0a1a1e0c0b68e63004e2ca4101933c851b0a3452942a5885a11a45a0428d851a02b214cc57b13e24aba146c055051a0a64385840b02860aac269916f101201747af820c85331c2c8c2428d85560a3214bc7ed19950a366c7828d22de0a46404828f837227e2146c7930e1615dc72d850d051a1e0c19f816d151a287c01385691f1a01742f5428d8dde2c3c02985bd03dd015602885b280430154010428580aa20aa13ac0550c0909be02a860684d3015418f426780aa0f12020c0550081098e02a932684c301545d6425b80aa145a12ac05523b1090602a8644847b01549a3423780aa3842111c0551e8d087e02a930283e301548a341ed80aa18c20efc0550fb9076602a92fc838b015490041c380aa179a0dfc05524a506f602a8854833f01545f8419780aa4a2a0c9c05513ad064602a8b0083030154374417780aa1b4a0a5c0550d8d051e02a8aac82830154535413380aa28d2097c055157d04ae02a8afa82470154574411d80aa2b3a08dc0550f11042e02a878081f7015452840f780aa2a6206fc89f04de251c25840d780aa2bcc6e98ade80332f7465d8b33091a00044b2890713ee280c6048c65111e311c7c08da9185a2cb4453894d13062614468875f0032428412285df02a24ed42b08c6681570ddc05591aa80d7201c4268d3d13f216844db405d8c1e04aa028ca790022057c0088a7b00ba014402a86dd100e27fc4e089f917ba26c433a806b14d6297c52b80ed21361efc100406b815a1f0403586dd100e27e44838bdd1c020d44550883f005e065c07d406b8dba201c4fc8bdd0cea26c407689ff13823024100806b15420e0c623406b8dba201c4fc8bdd0cea26c407689ff1382080484d8a6e80bb02b406f8a530dba201c4fc80010cea26c45ee80ed13ee27fc4e08965120e0144035850516ae1e948708a771c02080444f88a3003e220c6658617023a22e4471894711ee254c4288dcb0446048c06b853301ee0174085850303860f746ce410b89fe170c23285b080bb1ffc099805d25a503de02886dd100e27e433a800113ee29dc1ca897b01ee134c94b40f78b86052a06bca0113421f048b7811a80bb065c2218f9d276a) (q (ReplayFast.packedGroup 6 0x474055805d034d02ae07b82b3023a18640ef812f025604340c885970cfa02ba03bc01d003201540d6801b005a16f4344807714c6295452d8a590c3224a45fb8ce312e60e141c380919f02104c29a40778036006402a81ad0e1213b401685bd003a18fc03b821914da012408c4077835a1c2402e810d00ee3e84404860b0b3e4e842668c2f1b962144149817f1521006e00c857d00aa06b4384802d003a006c0a0812b01ee04bc15984f30122051c0cb833702a20e8c1d08e7d027e0a24099805b0dca03ec61b8015084210747e7803704de04441e381c703464e1a02dc4f30566201c09089f900b639dc765868110f64032048c1ad025e13cc159812b0e1201740c889eb13f2201c8c686e5029e04ca00dc01900aa06b401685bd003a006c5318a5514b213cc04892c514ae4b1c41f8cf7141e1ae461a409180aa06b452c84f314aa1c242de805d14ca19f404886e5146e4a5c0ac4091900e34f441f89ff068627043d38660803714cc02a81ad0c7e29b41598183067e352410b81ef107e283c5048a1303162454048818d01ba187c024861d00722adc57a8aa504920a8467b872b003500e63d38039115501260508567015500e64bf88bf067e0acc01c856d00920a8434081d4831b1c2462d409180aa06b453d833f05661b940a7809114e1053e1b2830b147101de1ca89f903322f746be9118805b006402a86890f8206b403b814f031a050452a8a57258a00b20c6c14f00ee006402a81ad003a06342ad8219023a069e0cb8bf6831b165c0508055035a1c24276863f0232063407b411980aa08640dc8a6d258a1f9c497811906fe3c443b087ad1f85053e03b801900aa06b4384801d00ba445c1fd810d8ab6124c08682b3030604ac08e8133025e06fc0c8861900c219f4611814f12aa215c20a833d0676261c2378ea4821b2a248cb8dfc80ef006402a81ad09da00742be80f3021a050452a8a5914ae4b142e4837f1a2a01dc46740ab800224bc1598a9b14460dfc055410d80aa0064079857d003a29b4086818d856606b438484ed0256051c0cb812f066e13cc0a8928f07460a2409f866b0c16372c0c887610f5a0c4a0a8c9311812255440386b919ed043600c801d00aa03cc53682b3035a4b1400089f9100e04343058d15109a2a9454d86b905410436079857d09da19ac09f8001125e14941d18a6e81e715f4276886b201619a40b187550f060a8c438401d803a16ca03bc60b22890076269801c807f072c96a401d8406006402a86890f8200740a08a55093a00fc52b92c500e200b61bf8a5b0282296449485591d2a38644fc89f714063acc5d48bdd111e00b48329008807f296c52a805503b6299401f8a1b0ac22a7c4fc89f717522f74038802d98ca05042168a5b14b2126c494802c807f079c02a402d9ac20c8c60b80bf1d4a330a00ec2030d6e006402a87c1005a08c403b8147023a03dc0cb801d066e345467b8da905663014086928f07460a2c25c900d22e2234401f81330ac220244fc8907177a360c1ec818c807f047431f80a1007e054409781df01e501de1188019040600b402a92c504660154038855b052100fe1ef85e30b1a00fc2958f03113201dc0d3423381421bcc31f84ed00e212ec08cc233000224bc4fc88090fce4e841bf928f074633dc3d18c05051204643c5904d0aa508ce5438a89150a0b04549423180321274101402d805a02b20f3c4ed10d63e8488b862b0bd217945b0870c805b127402a81e70532079c24e805503b61a245d48bdd115200040e2880f1526484c5448ca10fda156400f80cf128200b43d1884f109a09ac3058fa10466287a0edc6f304621d840ed83aa858324a42ac8e951c3227e44fb8c090ea22f746b08405188d09564038e950dca2902119c92d16d20fe434187368407134c101421f947e2ae437282c08407080c2d942199012280c44789f917ba2ea49628e19037229645318a5714aa296c24d8323185a0dfc11942038406048c00c805509da1c2410c821f0282051c097811d01ee065c74a83370749087e962821f14b2298c52b8a5514b6126c1bf85591d2a3acc70c8a03111e1e9c119d065019d087e962805514da000449789f9101215542ad87e706fe345467b83a10c161e2c144829d1395086631f805504660504095812f04aa03dc0ef82b304fa06fc0c8867d2586240c4b3890513ee273c789880b0dca03ec88c87430f061cc439785e90432445c10f847f073109f6435870909da1d8402e887102ba18ac154827c846721ac02a870909da0a645d48bdd037229645318a5514b6126c74a8559064627dc6328c170f4e02fc119842d0bca299402e815d0c5619ba14cc86b09da27e4404855b1f42445c30585e90bca21343c1878b0a2509f62f2866e840702b45298203258a006429981230c7e0b2413e82cb100e0b0c00082c5125e2bd4552824916ee0a62165c9f913fe06645ee81c50002282c4e0880f152228ec5498c2d0dca1982164c203258a1f0438e828f100e09f41618001125e0b14552892108690b163728a3885872a1454883ef147509f61018123051e015496280190afa189c299863f04fa149453d8001125e1e9c537829992423c2213ec4ed150e46348a08a1f053a129a101c01902fa01520ccc9f913fe00044e08a9114760b84549417d90d6189c143817d0bd21e0a0c1c0011765) (ReplayFast.packedGroup 6 0x27fc4268bdd13c6270430b86151d4638041a980968157202472e89ff1382278c3708791184e0d4c6788617012f2d04493894503d10216056808501420e547948a7714a6025453d879119e2198c00386e322761e445ce89f913fe28044268bdd13c627044d086170c2a38047518353012e037c4e340978c2a185c323908b124d0216056839500820c6c003800b00a2075c04b8f6f0f6a297c5318a6719e221344038091173a296c4fc89ff17522f744f18353010a134432180c11066331c2c2813507da459c07c852114b1025e53b83950016024440480970156028e53880a314e502ae005858300a1025e0058091101227e45ee8e011402268402880a1072a1c4400a8585026a032453885d3198e12641a780951d1e271c739825f0caa00dc2688c84812b001c53f409180a215542b1813514e10106056800b0082002c0288555026a0892003c00b000d019e5ee8f931bf60802030c5c31565016e38485770a72102c72d811108a613a413a40558f0608ea00eca6f1f92089466440198c1a025a003c5b3000e0c6c0918019003a02b453880550b92156c02d8cc914a5016e2d9855b09260184404861913ee31945c68c1701ce2fda02ac0a10f822044010c14914e1001e0918019000e1adc00e87c10042156c02d80550295016e2ad92970926202403089f913ee18641158bdd00b61c7c82b80ac8043007400c812301421f042d980ad102205240108a5880c3124c359811d14b6289455785c91a31016e0e28a5880ab29b432d86590ae619fa00cc007003201543178fcc80ab0bbc02a4021830620240108a86800f001c2d940398cfa27e45ee88a910661cbc2d08dca800f001c01c801d0032015434481ad00b605045318a5714b2296c2e4861912522fdc671897307020e0c048405b835a016c0958147023a04bc30c8bf71f0209a442683810706104c35e83631155016e3e081ad00b6019c2e488591991016e3f381cd1535008602d89f8800f001c01c801d003201540d6802114c60ecc0304021815a0084529404989160d2c8044021803201540d6870909da001c01c801d016a0d2401083b314e21724279883f1a3202ba010c1ad0e1213b401080ab14e100862be862f02b6025400a866b0042012205ac57d0c5e096c54d84f31a3228840ad80950cd615440108049002a10cc51e86ad0dca01de3a18d3c80933f3c90680c2803704c4596848b090223245cb400794a6006402a81ad0072006c00e804900c2001c056801900aa06b453885c909e601dc68c8807015f1b9450c406182562adc5528a2d0b92159c66440079052075c0d68689015e051c09781330322344c279856700c219f44fc89ff13ee346449b8ba91382171c15a82b70a3a30b43439099000e410c1e98c0c815f019c055c5c909e6346450e4067835a29c2024ca7b015a015400c801d0072012405081ad003618fc0338077058a201a03bc5c9063627e44ff8bdd138232ec51e82e10579019e54d8a3f06921b941f7883f13f2280c2e68907111e30b484c8067026101260d6870909da075c61b8411084200dc12f804914f602b453884f314de487453e8a0f0cfa26fc4aa8c0d056a1a1c84c904280931d848c940398036007400c80550092050453180770071016e5d483c11e99012600c886b00360c6c00e805509da1c240d68049025604bc019811d03be186402d876100ba4464181811701f61e2c372880b13f227fc4fb8ba913823f1c79d898d0822095c22485bd07da445c0cf405b80aa00cc08e8619035a077c09784f3025606fc0c8805b01f61b94693880b0c1227fc4fb8415082627046328c8301fe215a02dc86b0612446415583590f06058c1e6837d037900ce01680328093006402a81ad003600743e0805b005a012403bc019005a0154436886b063601dc12a89f917ba415c3a18303105210f203bc1ad10d60e54557821f0c321d8462b830280b706b43e080330072012655b8077158d00e6019870900ba06b44358395063629c401c825513f227fc5ee89c120ae1d0c1f48dfd15920b84520403990d60c2488c82ab185e0d643c1878b04ba213a019c70910d603cc0198049002e0d9401c8359076a4cf2024c0f30afa06b438484ed10d611447e7842104de00dc15180b4807321ac7d08165088a1d52019c0f30afa06b44358309055630bc1378163276202d200dc5b30072050453680ab028e0cdc15981970256006c019801d003201540d6812f09e639f406e8151026618bc2be83a10746056c04a805b0dca03ec00a838f0186376c09e403994da02ac00e8019258a00e452b837f00aa13b438481ad14b23d4c67b8a150f1643fc44787611f860e8201cca6d0156006c08b801d0032060c962863f00aa1f040d68049015e00e429986191a2a1f9a057c001125e0acc9628ab7154a092421a85c9054233dc395818e8073060c15987a70d0e22844c0856d0b923d4c0f78a0f0072284a055c01b003a0064055814114c629540848a59015e296c016c15d10d613b401640af8b9224a474a8bf71f0227e42758bda8157006c00c801d00aa02ac0d680af0159037608e84ed056639f45fb813302fe165c2db80fa815f060c0ae886b09da00b440840ab82ba21ac3e080f702122a1c276802d151201de2ac81771d2900b63178d74803716cc01685bd003a006402a84ed0e1206b400d80770282))) (q (ReplayFast.packedGroup 6 0x3ac02e8809100e034c40a8e2d0ab503ae25d808b01b729fc53d817914f9023e6f8822f1571022e0008051005a022c04780db10d6034c2ad880913f22f746a58a710f16415c3a1830281b706b4028408f872a023a065cc0901b5022e065808b0001032e000802d14da201c4fb80cb14e621ac4fc8bdd00a206b413e80d309da29c42ad8f9112523584075878b07d20c443a18783054634f40b185e92026043c19540eb909e3a942168a7c819700b453d916f14da12ec06540df894a09dc297402d805a037c53d86e114fd039e1978a4c81bf0004016808b80a223cc03bca390dca29ea016ca6d100e022c016805d923629fa016c001011601dc40389f917ba014447980df01ce005c5389057005a1d0c43587090afa13b4438830308a20a8c265402d8e1200b402e40e780020c041b240df800230241ca810701b5022e0458a7b14fe05e40f0408b811605f4028408b800201dc4038a6d0116041c53884bb13f22f7453b8237208a29fa06ec0d30001032e40387a713f22f7453b8f930195022e53d800100ee01445368107100e034c47980170e1227fc4e087a70192022c07484bb14ee032e6fd8be7165a0a9453e40c98e1210242748143089a10445d08a7c81170004907802680ef000402880cb011615d432e8fb9004a00042058e5b00ee14e2045c08b0002014406488f300b7005c02d40db94ee004600580108197031c02840c980020c042bd8374818f00042058e5b0a72019c03bc3b70b7a01da061cb9d100e2e244fc8a0301762f74447906d18ea02f6832848d201102ee1bf8eb280a30144056409f936225ec63287e10dba19d44e090930576305c85187a703d60de4075405194f229ec02880cb14d9023e005916f1012302410682f3109629dc2e1871880a329ec028863f0dba201c4fc8b5714da027c04740b380021624194405194da29ec36e80508157002c562861915be45bc2e1880918121c6204ac00b1ea606147a6408f8dba201c4fc89b10cea2f7407689f71a7a20d48b083430a6e0fcc665850b0f8d01b600081ab034215c416340678bd6078a028ca79100e27e45ee872313fe270453b806714f500760058adf0f8600462e1874e80170afc000c0010b65001e8ee80ce8003294c056800b002200043be800713f211e2003c00b002220440058011000e00045ee877d1d4620244fb8c09017629c2005c00b002200043be8051068e0072020d1dd0155001e036834900021df40038abb15960c8474a80db072e332470c89f913ee280c60485dd120e35844478fb3124242541c08040802300043be805100e2002e2d9800114de02540568a53001618fc53d834900021df43c886e122b603345ce8011109a20fc4fc89ff0702176c2ee8bdd120e278c4e0889f16821a9c59988dd07c21b0446c808f0fd100461a480010efa1b848ad80cd107e27e44ff8a0317ba270444780110eae2cca036c00114dd010656e8245114e12b48344011869224848ee87910dc204c4008898b052a0f0a008c131131601b43fe82b50d861e94821400b8b66000452980ad003a001c5298041002247ec0054041800e00043be8a5314fe02d44fc8bdd1d46482c53b8e010c2e0304009d1dd14dd0046000877d112a0142005c007159600043be916f101227e45ee8ea315862a7470091dd21360302000c5b3015a002c52980950002004c0208011017a001c31f807101de27e45ee8ea314e628e44088a710dda48c409d401394a6031c05e80410002004404a81d70c7e0e54038855b101227e45008bdd118a3a8c53880c31d1e203c469801302a602cc50e40c7808200440638000817b002c0208011068e000600080ac8013374c05e400180160004020839514ee45bc404801100e2028a000c00b019201040088001000e060437b88af084a1e2c36a884f109a0a0c1be860b062e082422b8f65025a0022064c0410cca004205ed057156500060058a530082004405e8001101201c40a640c19cba2cb47d38b40800327e4000839514ee29b450e8569051a134a05ec991008102ae8bc804d11f10106056800b14a629ec055831b012a010431f8395017a030404a8b25019202ac0288041173a1e444ff89c113f2241c5ee831b0d1218fc1ca86f501ba1e44426812913fe27044fc8bdd0dc2037c407806d155e1ff415b8f81131a0ef206fc791109a04a44fc8bdd1d4627fc4f180df01862d0455787571f02268c49340df8f22079206ecea30dc228fc520880f1d1e263406e40c1812a02ac02880c100810376451889f11be084473f86811676067416740c1964a2e743c8884d03ae27e45ee8ea313fe278c5d486e1063618fc1ca86f514e2030c47e80c103fa18842ac8323036d032653d80410156032418d80950c7e0e5405ecb2513f22f746ff8ea30dc2013459289ff13c602f2064ca7b012a01040558051164a27e45ee8533063618fc1ca8791173a213437a8a710186030205ecccb124602f2061cea31d1e203c5a040c1825224944c981c1071102ae0558a52817b1b843c88b9d109a187c0c440b5935a2c9452440ab812a29ec1478b24812f162409a40918c463b52042c555026a0f9a020c0ad14ee294c0208085072a0254794809714f501065298a77010a4df41ca80410636024440489f917ba380404a8ea314f602ac5ce40978f2233c405e80070dc644ec3c88b9d13f2) (q (ReplayFast.packedGroup 6 0x38e406e80350156022c2c485e30cba02cc294804702660fb45a7847a8267000417f87050392082a045d19f011502ae00080710aee2b540338329087e16f402cc76f1a79002600080dd006a00b435b871d097602ac0258809001201640008035005a017437b86af0352082202ec9f917ba017454390ef20ad04666048011151a246c5724009800200d440489f917ba30241ca802d0d6e0abc004811900b30164094c91b14d904663828b80815712ec01a802d00e202ac08ac76f100e017453640ab89760e5401680ab0002162438282ff087e38f42f8840709ce09b403684a503921cfc6b540ab805a01c401a807f011629fc37380aa81a329b4048ca73012229fc5fe822f14e102e6000802d009600d44048a01134227e45ee8a6d1f9229dc5388a7f09323cd411740a394fe29e42de8d448117201c4fc8bdd14fe1dac69e883501fa29b440389f917ba29cc7bb82710122030453b400980120044045404392362aea01ac00101a200d43a1802d008604a401a8743005a010c06889690146204440489f917ba043441940a38002028c27680d100860464016803512d2165c09a874302661e0c41e816100ea0a742f4860b0172386419a811520e2209a09ac7430a4a1d8409f810d026a20ca09fce051bd20a7205cc7e71a2a04ba01ac02d02320344051812b050a00d2043c10d010100d600080d1005a010c01a804b02320c6400b80a3025613b437e849d010e450406280b9247e38bc01385e5104e182c12585ba806b00b405180d1023204ac02185250dfa25a401a813f018b483c00040879c72021a01ac0010146165c016896901a20464095804309da1bf40a091411aa23c0c41e802707da06a40a18493006a16f44088081901227e45d48bdd0a32484201ac00102c205bc3358035055a1fcc5b091130102031416a8114806b00d4018859e82870a74315862916c24ebc01b41418a4a04fe099810d24fe04d65078c0907c904ce71c8811010f202470c89f91b322f740438832825f328c543412b89da1bf43d581ff1cd6084c9a690148233000402180d1014600b437e81190e8604ac094811b800213b42cb8d7f060a00549b784530942046a095c00102321d0c02180d1014600b470292e10253012c08ec2411c310466000804301a2028c0168ddd023238e4088804b101238644fc8d9917ba49fc08e825b0b924e5208ec00101a200b4021804b014612740434111800213b437e8597060a005461b91cd10a6107c088816f144d0466000804301a2028c01687c10d6e1c746d98119009620244fc89f717ba12ec115810d25dd046600086fd09da07fc15391930b2e0c1400a91cd08a608b411f4043805a028c0688119023a0a14021412389da1bf48668121800201e498f91988087000427686fd0b12178c32e80b30fb614a402381a50632010c2038315206618ac1298f24823b000427686fd023a07fc22a825304a20c5208ec0010b1219747024119800200b405184ed0dfa16247f880d121221e2c08b857103560a9c3f9824f22a23d6400741178dfa35ac059411196c2464401b410f800213b437e85891fe21eac6b580b3001e15c498f915103fd021e70c80fd101227e44fb88a917ba021c8368341153a2a6c04884f1017e35c43d1821b05a1021e5428a871512021c547410d84b617241d841098b1213b480b87e30ce6055c2cf40d1800200b405180d3203e21ac014804b09da20244fc8bdd01a20abc00b80b902121d0c41985bd11aa000437e920f2282009c0b1886b10ea21cc5b0803705460c42084c0010dfa483c8a0802716de3e640b1886b06062b5c781878b03520b6404081151a961792068c001005a028c069886b0052012c40489f917ba034480f83951c721d0470c85bd01fa0cd407f801702120d04086811710ea17242e68ab919963b1c6a5410d8dfa2d8456b8dbb03260a8c1548027006e128471f410980162a1c5448a9314762a3c49483a9032a3a1207fc001185e21f492240d190d600a43d584bb01a21d0c46a883280530004014843b223103ce40480a597be0022051c0a326860294051802d1b6603cc07dc5c5115d03ce0169163141e30240b68808814b028c9a1802d014637a46bb40a380020e54052810701e620240518a7681e70004052802d020e1bf42128db301d622bc1578c7d22821b543d7897916de1b2c3ea87d9053d03ae40480cd93f22f7410740a5800200b403889f301a645bc4048a0113ee31945368a73143a26844ff888b13f22f741ca87c10d6e29dc53c92a70e464aa43dd8f931ae233f45a087a1183a12dc47088fd14fa151414d80e5014a28e43758eae81872aec190803c817b201c5ef89ee8177201c40486d9230a45ba05ac00100f216443774097824e2aea045c69915c901460938a22803328bc00c8a24805b02b400080bb01e600b402880bd15222bdc045891b101202d46bf809701ed02f600080bb01e600b40288689017a033419c837f173a030c71686e50f7a29342e48d7f07ce331a066ca950dc22e7402680cd070204c205eca851552246c59240bb94f600b4292805114da03ac0008a6f0f821a2438e8c5d01760fbc51c40bb86fe27e450180bb17ba223c83680bd11d503de55b8567145903ce53d802d0a4a12ec075cc7514f9030e1bf80c281172a4455282490abe2b82016c0ad00020144536802d0116) (ReplayFast.packedGroup 6 0x1652027c26105f2098a004c0011afe0174004804f1006003440880ad001229fc53c87530482019a02ec1f90001013e4c88001001235fc0af40378dc2468201aca3f05f6288a006c00d000e037471d400d80020e5400481d7006e18fc01a800d009e02b45388a6d14fe012c02e8a791e5e1d4c44386e713fe019c2ee85db13c60d041388de116821f3441c895b0f2e1362006c001000e00dc07580ad001229fc01a810314f21d4c173807f001a283c60491c9205d00360008833106a16f419a80b3261200340fa407f800203ac14085f1087d019e7058804806f000401a82af015a00dc8b78009072a3cbc06584bb1f4900de000803500120e54056807f020e3cbc08c89f909762f7445480aa806b00240af80010e220852004c007006a002401b8b170b2a00fe00086ff25c20444702811a806f00d40048007162e16544c89342806b00040038087013e002401a800101fe44646178b6f09461e2c5b08d4b10e900d60008009006a027c00382e701a629dc068859d007e1eac01b403f800e29dc0568a710ba629e48b787c11c721d045078a1312d626845368a7d143a19dc04590f714e500de37f8037007e107c735403f80020aac37f876516de019c71885c1087207ec3f982e500de381201bc00105561bfc3b28b6f006a474c01f936f10a63d5401b802702aa2f1406f841f2022103c3f2845281bf113c22887e5040d0346000806705561bfc21d843f000213a420387f30f16359c2f580de813f0004003809f010d02de3d884df0fe5027e027800913e60004003842505ce019c15586ff01a220ec04f81371e7e04b41b3912b016e40ec8e881fb246503467b2860b03ee213204fcb611c85019e00081c90a9d0026000800700ce2c5c2ca8525001203440d988110c0629b453d8a7314f24adc53889f913fe27dc33a809e81a300042ca81f9162d002600080070b2a2c5c17380d10b0203bc38581af11ce483c2ab82e516ce07c40b0800910a103be00380d1162e165405680eb01de46043e08a6f0c0629b453889f917ba00f425d823481df165458b8093800230dc38b809281d70efc00040d1815a03440758001000e16540d98b1681d708941208a7b14f208f436e832481a30004003859502d62c5a067c2f7147d02e654d8567144102a651582f91545027626e800080cf02b4000800700ce021a048c22b158d019e00088f305560244033886b000e0b9c06e872909da1c5c04e80a90ab6180a054c0010b12077488c409d93f22f7441a83350139024600080070122021a04ec7f720f20f22048c067000e0b9c03ec86b185e44643c5884d109e182c1be8847050d019e0008007010e0004033916f00f9013e027800080cf000400380870002019c03eca6d11e6034c000807d13f227fc4e08a7717ba3e4c6fd8a7b14f22f9c20d408f8e123712045c7ff05760ae45f58e690a3202a41f9847d01e1019e000800700ce021e0698e3a80cf0004083855500020aac38b843f00ce13a429f87f30f16125a040c4f30ac6183c2df88091b7a0e7a014c86b0051001e00380ac80c3000403c9071113101761578000808713c4067403580021bcc10a403182d22aca016c5c900c100263059128800f00b402e8071006a00240218081011603bc4fc8bdd25620434016805d00e200d40048081011603bc4fb804313f22f749588ff90bba001c1ae803104ce20c48618559171a188c0478a7e80630204016805d00e200d4004808b01de27e40218bdd25623fe42ee80071b5e18fc41a9305006241b409986ed14790206016805d001203ea021c02d00ba01c401a800909760244249808701de27e45ee810d008620cc3a18d5f07da02043f3861b025d021e00084bb005a01740388091092600246ad8d7f07da1ccc0434091800212ec016805d0dee01c40048425115e1b543c587b7234e02441048eef206a1b2c18c8743173203cc6e484468123000445787391bb9001e016805d00e200d454a812f000d022e0008009005a01746ee8d7f0e861ccc08e405d80ba002401a905080bb022c02e8035013a0244045805d006a002404e89f917ba090441a409d9012201c1908801164615645624091806a43bc02e808b13f22f74048405d8002022c0168035084a12ec02e8809100e155402586d90851022e0008009006a12ec045809d00f216440fc876f100e27e45ee8b0b0b7a14aa04ec0090a4a00d412c8129219d022e0168009006a10942bb89dd0db229bc53c880713f22f7453f86f114d9001e0048a85150e2a249099077000d00c63f3906d025d00260008035005a00243a18031011601c406987330139022e000803100121d0c01a802d01a6022c025809d901227e45ee88330b92010a045c0010062002401a802d08760452018c001006200d401680d3009620244fc8bdd01a200b424e80b88063002401a802d00e212ec0854009800200d401680dd0012022c025880913f22ea45ee8031008613cc2e4874110361462021c043150d00c6000808b0012037401a802d01d61bdc1578d5f0d5e102420081b10352009c03788271a22082404e80311dde0e42075c001005a012c01a880913f22f740688001005a012c24e80ea82670d0407e880913f222a4099878f19ea2df418e82d082672ae4564813b149502ae3a089ef14da47c40e18cef02ce3b42045c009050a0004004802d00e2)))) (q (q (ReplayFast.packedGroup 6 0x2fec0108a3914e22c5c539855913fe278c03b803b20ee3cac7df4061956e05e455c4059811a01dc032800901ba001c03c858d00b22c5c69e85bd00c214c4206810680b300242c68079011a01dc03280dd00b22c5c2de938b0a6227e41f68bdd106a0cd40a4818b030e29e2046c141011a0024075801b0006088c0f680dd000601dc8ac89f917ba3a3c032855900ce2ea472f89f718ca13c46408d61182e02768ee938e812f05d408d408d801203ac03b8065003603740018aa915762bdc565832122b2019c4fc89ff066a0d2c1a689c1028a36a41008aee80cb006c0a7800301ba05445fd8b1700421d6401dc01b13f22ea45ee80dd0006482c5388a730ab20c8c31184f1002602fa010c00314fd006e01d86650076000c00d8141006d006e00380090076006c01080dd00ca2c5c69e88d509a5006e00d86650075006e0018065003600de01b80e68037001c06e80090076134c0108065162e235441f8a71048e006c06e8a6f069a010684c8040803700ec344801a80cb050401dc09d0116054c01d88d500b100ee4c880a28013037401d808b011a025c8b78065001203cc36c80d880cb00ec0458097092645bc046802d0182037400180a10e8604a458b8bfb13f22f744b280c3106e1d1c3ab875900ca29c204bc0c10cca02360018803000600ec045802d011a45bc0508097110e29e2046c03b011600b406081531322016606e8003162e016201dc0b50116037401d8b1700061dbc40389f917ba054c046883282a7001c0018829252503e62f585ef021a0294013406581422ed407c801f113e254c45c86cd00c903060a8814f01ba2c5c060807782a201da060c807044a27e45ee80dd000629bc53b8a7f14e208f424c907723ba41f406041518282028a0a7c0b50147000c0af409d81ba000c03c809d1ca62c5c051400b8016087208fc00b023d00066308000829b07d4000414b905a00020a4c9190001051e62e8000828b486c000414384da00020a0cd7f000103960728000827f0ca4000413d836a0002070c0e1000104ee7e08000826f258c00041359f320002058c0b1000104ce3b6800082634654000406f80de0002007c00f000104be32e8000825b2244000404b80960002095c43b000104a66ee800082471ccc0004121887e000208ec3930001041608280008237002c0cd411980163a1208aceff000104461148000821b4984000410b8016459a083d0370001040e81c800081ff38f400040fb9b860002078cd5b000103be629800080f701ec000407980f20002071c2d70001037e171800081a70b7c000406580160192068c35f0001033e1b0800081970d5c00040a58362000204dc1a5000102660d7800081270684000408185fe000203ac305000100ee00080dd02d5000e00180ac804300042c080792372026c20687ea8007000400380030042165c276803b00021c246bf80c5107a450481b802700ea41c404c827b22ca0204891871b1a21020600090371b4e448a01dcd7f00ee00ea022ca3f0dca2ada01dc0010116000c6bf80dd162e02d43e080a1100e27e401d8a71102200f201dc00101ba000c6bf8b17011602d434487c112d229c400dc00b100e27e44b28bdd1752302406e80a1000e0c6c27985c920ae3d4c1238a6f213241f400d8c0523de4024022848b0902147c755803b1d01006e40389f917ba41f484c90571ea6091c27985c917522594003831b070229ec343801a807f037453740218002001c06e800309a635fc58b80b50f82028401f916f004100fe00180b514e2000401f800701ba000c2698d7f162e02d43e08081044a03ca040c0011afe02043328087948a1b94570403f800602d400384d30f8202840658a708007000c056400d8002178c3ed400380060034045803f01ba2c5c052896911aa024c69e8833010e2222052c0dd162e45b49c5805d13f227fc3e789c114f2037458b883f048e29bc84c834d040229ea01fc001001a0374001859700f200fc0008079000613b42cb80070dfa04847f880a50ae217c48a892610fe61fe40d28b610cce195c09180e322260df409e40a58fb6000201fcb17000e4e2c4fc8bdd007e14aa02ed16d0b92096c2e68a3f156a017455b8e55185a04c2041ca7d010629ca049c743025638e2043c0690ab245ca034ca3f0dd62ad2001c0dd001a001c0458b170006089418680f28007037458b8007063601a435b896922de0bcc40489f913ee28044b28c651342083413c8273183229dc0018a7280d3037458b80a1000e4e2c4fc89f714022f7463289a1010e45bc179820d04e6212c53b8a731ba629e42e1806909f23f6c0a24087800201e4729803f8b7a0c1a006c00d015900561328296801b021c04580a500021c5c2768597002a114c1f6803f077e003404985c91db22ea44fc8602814b00041df87c10142029440289f9007a29c2043c08b000203740b587c1019e021c2798a790dba105c4c88a770c1e034471c84c7203a29f44ba84610e2629ca068c7c10e3a45bc3078471073a29ba067c00101ba05ac05080870197089409340ab956a0f4407a4093800200fc1df800d01260f3a052c001077e024c408409f90122f7c3a0408b89a6001a043c00101ba05ac538407f97522f7404a4009844a0022006cab70dba2ad2004c0a51009001e003800d00122c5a02ec0cf15350026003800d0012) (q (ReplayFast.packedGroup 6 0x2aea002c003002600bc025880513f222a45ee89b113ee075c021800b0e82001400d85c907a100160018013005e012c40289f917ba007400589ef0e82007c0218e3903ae22a44d880050c7e02ac02b8a6e803f000c009802f003d010e0eb8003002600bc025880513f22f74005874111aa000c009802f009620144fc8bdd0e8200744f789b111521274002402f8116002c00e8327003a002c1b98012803b004c001801d001638e4027804b100a019c4fc8bdd0e8203f401785cd04b617241a58ab900770994665402f80b2002c71c80030026013c025880513f226c45ee874100ce010c31f80ab0bb603f4003831b003a00ec02b802e80b3004c24e80438006002c009804f008500ee00580030026013c025880513f22f743a08e3900ce26c445481d7000a18fc055849d0076015e71c8067100a27e45ee834b010627da002c0fd1c7207648f890610cee090c7cb8ccb0236252c0028173040900be51e8aa3005e2a9a027c00b003a000c02786a5100e27e418c8a79022a29f2028c0df044e01ec023404f83ae002c00e8e3900062dcc4fc89b117ba165453e8a791a7a281433b848900f100ee537801d803a00ea021c04b019a201201dc0030026007e0258007072a29c403b84d2803b004c01480130016008471c83950006001c18d801f22de201403389f9181226c45ee874101fa0074045401f93e6004a00ecdd30b9a007c00e8ae3005f118c08c4021800e032c00186ff026e048408e82ab025602dc070838b10d60084089402b93e645ba009c00b1c72004c001808b005600bc1ca91e100ba1f3a017c02f00ae022a017c02b0116002c71c801300760e540279059005d00ae045800b1c72004c001805100b21a9403a804310161f3c70c89f913fe17342e7834b1382332c015826515e90166028808b072a015e0058d8b1c72001c18d880500ce27e44d88bdd11521d042e685cf00fd01462aa808b0016362c71c8013000638ec0328aed240a01aa027c003000e0c6c01a821f156d010e00980030d4a2a8c40589f913622f746c58e390026001c18d87cf00ce03b47cb80fd023100ee00980030d4a017441f87cf048e4e2c4fc89ff138202e41a6803b005600fe00180f68077000c8d6402f800638ec9c5402ba132080200fc0111489006e71c874100360ba2009c01303ae000c03e801f1c72362c01587c100c2013c02c8261100e02f469e8cfb069a0d2c4fc89f70bb6046c4d88bdd02ea142c49b402b803e362c71c807d0026075c001859516e634f44fc89b117522f7441a8a79005e010c07e850b0d2203b46448097200d007e0af807d0026023438e81d70f82010c04580030ab620144fc89ff138225945ee8ba913ee001c18d803b092617247a68f53007e014483e834b0a3220cc02b848b0e7a402400f8883000a44946b78953119a00ac25a8088811b057c299871d00fa004c0eb80030f82022c2ca8b7313f227fc5d48bdd12ca270402185c909e63d4c4198247005e00f403b8f4d1db241f402b848b2012161c44f8d6f0d1e0fcc0bd8947095e1b1453d402f8086000c05c8567145600bc51640438006288c54d8ab500862ada044c465024901f60098003072a29c403e855b0016362c71c80070636201403389f913622f7445487410bba176c03f4077900a27e45ee85c900ee20ca03ec00b1c72004c53880810006022c2e48833141e302440281cf0ace01f4131407f823203b411c8aeb15da481499c407789e61724003831b100a0c946b189f9048e122c03f401b8b9e173434e80ed023605d40b9893709f2169439a8ac8802701dc00d801303ae002c6c58505000616545b98d3d13f227fc4fb89b117ba270441a80fd14f23e5c076869d023605c40ba8937011218fc07a84f901a902260018b7313f226c45ee85951a7a362c53b85d714f201e669e883501fa1414076811f0d3a227c08d893d000a0fda03bc007010202c40c580ff023a006c009808b008e45bc40289f913622f746e980d716e22b8202ccaef15d605e4576401b82be004c001801b0016362c02c80750b2a34f403285c30aea29da03acd8b00062bb490280a900d5019669e88070b7a27e42c5852880b3362c00d8533002614140eb800316e616544fc8d3d14f22f7441a80fd13621a740768f970236220c281817512f5006e0098007026e0484058818b0036362c53c8c890d3a15545a5814314223dea021c2f9005d00ee0018a21153a158440289ff13ee2704632803a807f000c40a80908077000c003831b14422a8c54e8aa50d0e42ac2b08088804336fc077401b800e04440658081026e048409e814d080610c2009ce39001720a40034003800602b2004c00b147d000e004801b0006001c4148326801300ec0048021001b1bb451c4009800e002406e800300762c5c0098d3d001a006c5fd89f917ba20d4010863f13fe278c0218e8f01fa280c447805906962d0451c9067052a1e5c01f81ba80b30c6c51e81191f7e20a4791404381fa2a6c51f85ff0696262a009c0dd0006006c004800d00762c5c5fd802114e21d644fc8ba917ba01dc2ac83230026010a01fc40507e100ee001803b00ea04ec40180590042019403b855922b213c403389f913ee2ea45ee8c651ac2397c7478c17013a00fa03bc01b14e50196004800d14e1016601d807502761dac010403b8006006c02c80dd011a) (ReplayFast.packedGroup 5 0x9600d8099000a1b6400f86b10802102406f806f094d007e00286d9000e034406780548033000c00881cf0036026400980050db24d944fc8ba917ba29c400c8837066a037c03986b0803300447e4401380060044002801b000e03ec01b8019011600cc2ad80450b9213cc0058025072a0c6c4048bb513f2004c02f8ba917ba3b6441b801d803e20ca00cc01b0022001400380fb008a00941ca80030636021c0e788090ba627e45d48bdd106e20cc123808b1db2122c04a401180360014008802f003209fc01b4019802200bc00d80050db2000c00380010d4a373c8c2840b035a021c05d8039003a170c30789fb003100e603d8783025900be00d80050db2000c00380490261004600d80050db2000c003839501f600dc0d69185010e45bc2698e3b002202ea004c80913f22f745d48005000e1c7426985c9007a3b647a990570012122c34a82472011006e22f8005815a006c002802500061652012c007000603ec71d401b800a000c00d81230016022c0218025008200e2012c043005e022c0058003100e001400d812313f22f745d486890f820094080803b809a00ec55c4025804a2a6a020c101100e27e45ee804115fa013613282970dae3f5a017c08b00160e54021802f007300e4026880713fe278c4fc8bdd000e0c6c0278df11a9e1e3c07e805a807300e455d404f900e27e45ee8003000e0c6c57e8a2f157201347a9804f20ad00be021801b000a0e54045800302461f040178a7080b741cc08c404f8012042a020c10120ee0102024c0cf00f6052a021c01b00e2001200dc01b0016036a01dc5c91ea6415c0248ed88073000c1f3802e806b000c93b401b803600d400587c1000e134c40389f917ba2ea400286890b923d4c82b8247004a41f401c85671db2122c01d90088073000c5168039145d00962828003017200ba00dca71000a006c0218035011606b401240398f3600e2012c0030a1e083402780571ebd006e01a80050006001c538800100360c64012805b0aea04bc1bd4025804a0294081405b8006001c002805b0003026438580010d6a1e0c02cc07b021900e64ff89c1185a198401c40578b863682027ca2d145e37345144043806a201c4ff89c1000600140a380170ec2001c18c8eb9156e1c24064808f0266041c09a8026806b201c0058a7b000a001c07d839513fe270418d82b0805f201c4fc8bdd1752001c18d85c909e63d4c0938d3d1db2219c00fc48b0215007607c852e80233024008401b818e0012009c9ff1382000c003831b145a0884517400989e6159c1264005815a004c001801d005e012c40289f917ba001400587410116172401a8ab50012))) (q (q (ReplayFast.packedGroup 4 0x27c70c89f90b92096c2e7834b17ba005455c40098036004c3e080110006012c2ca800914e1006e00380110102004c53880cb0006012c045800b1c7240a402980d28033004435b880902d229da009c01b0116004c00880050db2000c00385950032027c2aa801f09da3fc401080230bea15c403680df001e0724113402380420044003813f012607240284021802600440018007020e03440678407004617c4036853103a6045c07181c90fbe4dca00fc011000a1b6409c40198026000c00c8a6f00ae287200dc08b0b8616f40098011000a1b64001800713e6006453b858909da02cc08b8ff1012607243d88477044e04243ea849500b2009a00cc011021e29da009c01101ca0082008c0ad003600140088013003200dc3de8099003e022c27985c901b6001436c8003000e383c8c188170219007e00280370036000c01f86e101090066009801100361a2400280030f82006435280451b9e022c2e4801f004a202466389f9069a2ea45ee803a804b00140228003007e159c057401f800a1b64001800702661d848a0808f020e009c18c81348033022c00d80990026000c00f859501be014c00c802509e600d45da4025802229c200cc01b000e026400f80df0032022c0a38011000a1b642de85c925e637f4557857d004a36540e8875500c5) (ReplayFast.packedGroup 3 0x27e40188d5117523b8a004c00900170004002800f00d2000c008804b0016001c71d809f0b92134a007c001000a1dbc001801700221b640038013063227cc00a858909da07cc7f88407020e040c069807b001e026c02340158116000400180130d4a002c002916f013e170c56f86eb1489004e0008005014e1dbc0018011000e0e540148e3b005600642694001800200240038099002204a407884a1021a014c001812301f64d944fc8ba909a63d34538400980e20042000c00110060012000c0070012004409487430006048c04c8775021a014c0008a712052022a004c0130036022c0048e3900060044025859526ca)) (q (ReplayFast.packedGroup 2 0x140068a7f0012001436c800b002203148a08027000e041c00080030632041409a4009800a1b640058011018a450401380e9072a022c007901f0012124c00180011c7600440058123000e0c6c40489f917522f7453885c90a3200747a9400f8006000471d87c10012004400581230d6e03cc01688090e86) (ReplayFast.packedGroup 0 0x2d980ad0002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  intro h27 h58 h59 h61 h63 h64 h91 h100 h122 h125 h127 h191
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z988,Z3863,Z988,Z988⟩,(R u100 Z1722 100),Z2377⟩,⟨⟨(R Z472 u66 66),Z3323,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1153 71),(R (R Z4074 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1915 6),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z661 70),Z3550,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1413,Z4160,Z1413,Z1413⟩,(R u57 Z2083 57),(R u100 Z2681 100)⟩,⟨⟨Z814,Z3729,Z814,Z814⟩,(R u63 Z1543 63),Z2256,Z2800⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 (R u121 Z3136 121) 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z4019,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1777 100),(R u63 Z2399 63)⟩,⟨⟨Z527,Z3376,Z527,Z527⟩,⟨Z1196,Z4094,Z1196,Z1196⟩,(R u70 Z1950 70),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3602,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1434,(R Z2143 u58 58),Z2703⟩,⟨⟨Z873,Z3762,Z873,Z873⟩,(R Z1609 u64 64),Z2278,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u125 Z3192 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4038,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1838 100),Z2436⟩,⟨⟨Z574,Z3427,Z574,Z574⟩,⟨Z1274,Z4123,Z1274,Z1274⟩,(R u71 Z1993 71),(R Z2615 u59 59)⟩,⟨⟨Z745,Z3641,Z745,Z745⟩,Z1490,(R Z2193 u59 59),(R Z2749 u113 113)⟩,⟨⟨Z911,Z3789,Z911,Z911⟩,Z1630,Z2331,Z2859⟩⟩,⟨⟨⟨Z437,Z3305,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4056,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,Z2474⟩,⟨⟨Z613,Z3500,Z613,Z613⟩,⟨(R (R Z1319 u89 89) u122 122),Z4141,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u100 Z2042 100),Z2652⟩,⟨⟨Z778,Z3697,Z778,Z778⟩,Z1513,Z2233,Z2780⟩,⟨⟨Z963,Z3828,Z963,Z963⟩,(R u1 Z1659 1),Z2353,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z3873,Z998,Z998⟩,(R u100 Z1731 100),Z2381⟩,⟨⟨Z481,Z3333,Z481,Z481⟩,⟨Z1163,Z4080,Z1163,Z1163⟩,(R u6 Z1923 6),Z2541⟩,⟨⟨(R u70 Z670 70),Z3566,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2121,(R u100 Z2685 100)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3739,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1555 u27 27),(R u100 Z2260 100),Z2804⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 (R u121 Z3149 121) 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4024,Z1039,Z1039⟩,Z1789,Z2410⟩,⟨⟨Z539,Z3384,Z539,Z539⟩,⟨Z1204,Z4098,Z1204,Z1204⟩,(R u7 Z1965 7),Z2583⟩,⟨⟨(R u7 Z706 7),Z3611,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),(R (R Z2164 u105 105) u122 122),Z2712⟩,⟨⟨Z880,Z3771,Z880,Z880⟩,Z1614,Z2287,Z2829⟩⟩,⟨⟨⟨Z391,(R Z3210 u122 122),Z391,Z391⟩,⟨(R u70 Z1086 70),Z4042,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1846 100),Z2442⟩,⟨⟨Z578,Z3443,Z578,Z578⟩,⟨Z1286,Z4127,Z1286,Z1286⟩,(R u71 Z2002 71),(R Z2620 u59 59)⟩,⟨⟨Z752,Z3651,Z752,Z752⟩,Z1494,Z2214,Z2758⟩,⟨⟨Z928,Z3801,Z928,Z928⟩,Z1635,Z2335,Z2865⟩⟩,⟨⟨⟨Z448,Z3309,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4060,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1880,Z2482⟩,⟨⟨Z633,Z3510,Z633,Z633⟩,⟨Z1386,Z4145,Z1386,Z1386⟩,(R u100 Z2049 100),Z2660⟩,⟨⟨(R Z787 u72 72),Z3708,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1520,Z2242,Z2784⟩,⟨⟨Z969,Z3833,Z969,Z969⟩,(R u65 Z1679 65),Z2359,Z2901⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3096,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z1002,Z3877,Z1002,Z1002⟩,Z1746,Z2386⟩,⟨⟨Z501,Z3341,Z501,Z501⟩,⟨Z1176,Z4084,Z1176,Z1176⟩,(R u70 Z1935 70),Z2548⟩,⟨⟨(R u70 Z677 70),Z3583,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,Z2128,(R u100 Z2689 100)⟩,⟨⟨Z854,Z3749,Z854,Z854⟩,(R (R Z1583 u91 91) u127 127),(R u100 Z2264 100),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3178,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z4028,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1828 100),Z2419⟩,⟨⟨Z552,Z3390,Z552,Z552⟩,⟨(R Z1215 u72 72),Z4114,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u7 Z1973 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3616,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u61 61),(R Z2169 u122 122),(R Z2722 u61 61)⟩,⟨⟨Z889,Z3776,Z889,Z889⟩,Z1620,(R Z2300 u61 61),Z2838⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4046,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1850 100),(R Z2459 u64 64)⟩,⟨⟨Z596,Z3469,Z596,Z596⟩,⟨(R Z1294 u58 58),Z4132,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z761 u8 8),Z3668,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1500,(R Z2221 u123 123),Z2762⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3811,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1639,Z2340,(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z454,(R Z3313 u127 127),Z454,Z454⟩,⟨(R u7 Z1129 7),(R (R Z4066 u27 27) u91 91),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),Z2486⟩,⟨⟨(R u6 Z642 6),Z3519,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1390,Z4150,Z1390,Z1390⟩,(R u57 Z2067 57),(R Z2672 u36 36)⟩,⟨⟨(R u1 Z795 1),Z3715,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,(R Z2248 u36 36),Z2788⟩,⟨⟨Z975,Z3840,Z975,Z975⟩,Z1699,Z2366,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z3101 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z4015,Z1013,Z1013⟩,(R (R Z1769 u3 3) u36 36),(R u63 Z2394 63)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3357,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R Z1186 u8 8),Z4088,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u70 Z1944 70),Z2560⟩,⟨⟨(R u7 Z688 7),Z3593,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1426 u91 91),(R Z2138 u58 58),(R u100 Z2693 100)⟩,⟨⟨Z863,Z3757,Z863,Z863⟩,Z1589,Z2268,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3183 u58 58) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),(R (R Z4033 u27 27) u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1832 100),(R Z2432 u127 127)⟩,⟨⟨Z560,Z3415,Z560,Z560⟩,⟨(R u57 Z1234 57),Z4118,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1978 7),Z2595⟩,⟨⟨(R u71 Z730 71),Z3632,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,Z2181,(R u125 Z2728 125)⟩,⟨⟨(R Z897 u66 66),Z3783,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1626,(R u125 Z2316 125),(R Z2853 u127 127)⟩⟩,⟨⟨⟨Z427,Z3301,Z427,Z427⟩,⟨(R u70 Z1102 70),Z4052,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1858,Z2466⟩,⟨⟨Z607,Z3483,Z607,Z607⟩,⟨Z1309,Z4136,Z1309,Z1309⟩,(R (R Z2033 u8 8) u36 36),Z2647⟩,⟨⟨Z771,Z3689,Z771,Z771⟩,Z1509,Z2226,Z2768⟩,⟨⟨Z953,Z3824,Z953,Z953⟩,(R u1 Z1650 1),Z2345,Z2889⟩⟩,⟨⟨⟨Z463,Z3318,Z463,Z463⟩,⟨(R u71 Z1146 71),(R (R Z4070 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1905,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z650 6),Z3525,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1394,Z4155,Z1394,Z1394⟩,(R u57 Z2076 57),Z2677⟩,⟨⟨(R u1 Z804 1),Z3721,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1531,Z2252,Z2793⟩,⟨⟨Z979,Z3859,Z979,Z979⟩,(R (R Z1716 u2 2) u36 36),Z2371,Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z3864,Z989,Z989⟩,Z1724,Z2378⟩,⟨⟨(R Z473 u66 66),Z3327,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1155 71),(R (R Z4075 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1918 6),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z664 70),Z3555,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1414,Z4162,Z1414,Z1414⟩,Z2086,Z2682⟩,⟨⟨(R u65 Z821 65),Z3733,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1544 63),(R u100 Z2257 100),Z2801⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 (R u121 Z3137 121) 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1028 u5 5),Z4021,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1778 100),(R u63 Z2401 63)⟩,⟨⟨Z528,Z3378,Z528,Z528⟩,⟨Z1198,Z4095,Z1198,Z1198⟩,(R u70 Z1951 70),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3606,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1439,Z2154,Z2704⟩,⟨⟨Z875,Z3763,Z875,Z875⟩,(R Z1610 u64 64),Z2280,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u125 Z3193 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4039,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1839 100),Z2437⟩,⟨⟨Z575,Z3434,Z575,Z575⟩,⟨Z1275,Z4124,Z1275,Z1275⟩,(R u71 Z1994 71),(R Z2616 u59 59)⟩,⟨⟨Z746,Z3642,Z746,Z746⟩,Z1491,(R Z2194 u59 59),Z2753⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3792,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1632,Z2332,Z2860⟩⟩,⟨⟨⟨Z440,Z3306,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4057,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),Z2475⟩,⟨⟨Z618,Z3501,Z618,Z618⟩,⟨(R (R Z1320 u89 89) u122 122),Z4142,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u100 Z2043 100),Z2654⟩,⟨⟨Z781,Z3701,Z781,Z781⟩,Z1514,Z2235,Z2781⟩,⟨⟨Z964,Z3829,Z964,Z964⟩,Z1661,Z2356,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3076 u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z3874,Z999,Z999⟩,(R u100 Z1733 100),Z2382⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3335,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1168,Z4081,Z1168,Z1168⟩,(R u6 Z1924 6),Z2542⟩,⟨⟨(R u70 Z673 70),Z3568,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,Z2122,Z2686⟩,⟨⟨Z845,Z3742,Z845,Z845⟩,Z1562,Z2261,Z2806⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 (R u121 Z3150 121) 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z4025,Z1041,Z1041⟩,(R Z1798 u67 67),Z2412⟩,⟨⟨Z540,Z3385,Z540,Z540⟩,⟨Z1207,Z4099,Z1207,Z1207⟩,(R u7 Z1967 7),Z2586⟩,⟨⟨(R u71 Z714 71),Z3613,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),(R (R Z2166 u105 105) u122 122),Z2713⟩,⟨⟨Z882,Z3773,Z882,Z882⟩,Z1617,Z2289,Z2833⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u63 Z3231 63),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4043,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1847 100),Z2448⟩,⟨⟨Z579,Z3445,Z579,Z579⟩,⟨(R Z1291 u58 58),Z4128,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2003 71),Z2627⟩,⟨⟨Z755,Z3661,Z755,Z755⟩,Z1496,(R (R Z2217 u105 105) u123 123),Z2759⟩,⟨⟨Z931,Z3803,Z931,Z931⟩,Z1636,Z2336,(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z450,Z3310,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4061,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1883,Z2483⟩,⟨⟨(R u6 Z635 6),Z3512,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1387,Z4147,Z1387,Z1387⟩,Z2051,Z2662⟩,⟨⟨(R Z789 u72 72),Z3710,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1522,(R Z2244 u36 36),Z2785⟩,⟨⟨Z972,Z3835,Z972,Z972⟩,(R (R Z1687 u105 105) u113 113),Z2360,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3097,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z1003,Z3878,Z1003,Z1003⟩,Z1760,(R u63 Z2388 63)⟩,⟨⟨Z504,Z3351,Z504,Z504⟩,⟨Z1178,Z4085,Z1178,Z1178⟩,(R u70 Z1938 70),Z2551⟩,⟨⟨(R u70 Z679 70),Z3585,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1422 u91 91),Z2130,(R u100 Z2690 100)⟩,⟨⟨Z856,Z3752,Z856,Z856⟩,(R (R Z1586 u91 91) u127 127),Z2265,Z2812⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4029,Z1057,Z1057⟩,(R u100 Z1829 100),Z2421⟩,⟨⟨Z553,Z3408,Z553,Z553⟩,⟨(R u57 Z1223 57),Z4115,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1974 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3619,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1475 u89 89),Z2170,(R Z2724 u61 61)⟩,⟨⟨(R Z892 u66 66),Z3778,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1623,(R Z2301 u61 61),Z2839⟩⟩,⟨⟨⟨Z421,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z421,Z421⟩,⟨(R u70 Z1097 70),(R (R Z4048 u27 27) u91 91),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1851 100),(R Z2460 u64 64)⟩,⟨⟨Z599,Z3470,Z599,Z599⟩,⟨(R Z1295 u58 58),Z4133,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2013,(R Z2643 u113 113)⟩,⟨⟨(R Z763 u8 8),Z3670,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1502,(R (R Z2222 u105 105) u123 123),Z2764⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3816,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u1 Z1644 1),Z2341,(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z457,(R Z3314 u127 127),Z457,Z457⟩,⟨(R u7 Z1130 7),(R (R Z4067 u27 27) u91 91),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),Z2487⟩,⟨⟨(R u6 Z644 6),Z3521,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1391,Z4151,Z1391,Z1391⟩,(R u57 Z2070 57),Z2674⟩,⟨⟨(R u1 Z798 1),Z3716,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1528,(R Z2249 u36 36),Z2790⟩,⟨⟨Z976,Z3841,Z976,Z976⟩,Z1701,Z2367,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z3102 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z4016,Z1019,Z1019⟩,(R u100 Z1773 100),Z2395⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3372,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R Z1187 u8 8),Z4091,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u70 Z1946 70),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3595,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R Z2140 u58 58),Z2695⟩,⟨⟨(R Z866 u2 2),Z3758,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1590,(R u100 Z2269 100),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z3184 u58 58) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4034,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1834 100),(R Z2433 u127 127)⟩,⟨⟨Z561,Z3417,Z561,Z561⟩,⟨(R u57 Z1235 57),Z4119,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1979,Z2600⟩,⟨⟨(R u71 Z732 71),Z3633,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2183,Z2729⟩,⟨⟨Z898,Z3784,Z898,Z898⟩,Z1627,(R Z2324 u105 105),(R Z2854 u127 127)⟩⟩,⟨⟨⟨Z431,Z3302,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4053,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,Z2469⟩,⟨⟨Z609,Z3486,Z609,Z609⟩,⟨Z1312,Z4137,Z1312,Z1312⟩,(R (R Z2034 u8 8) u36 36),Z2648⟩,⟨⟨Z772,Z3690,Z772,Z772⟩,Z1510,Z2227,Z2770⟩,⟨⟨Z955,Z3825,Z955,Z955⟩,(R u1 Z1653 1),Z2346,Z2890⟩⟩,⟨⟨⟨Z466,Z3319,Z466,Z466⟩,⟨(R u71 Z1148 71),(R (R Z4071 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1909 6),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z651 6),Z3545,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,Z4156,Z1395,Z1395⟩,(R u57 Z2078 57),Z2678⟩,⟨⟨(R u1 Z806 1),Z3722,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1532,Z2253,Z2794⟩,⟨⟨Z980,Z3860,Z980,Z980⟩,(R (R Z1717 u2 2) u36 36),Z2372,(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z990,Z3866,Z990,Z990⟩,Z1727,Z2379⟩,⟨⟨Z474,Z3328,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4077,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1920 6),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z667 70),Z3563,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1415,Z4163,Z1415,Z1415⟩,Z2117,(R u100 Z2683 100)⟩,⟨⟨(R u65 Z824 65),Z3735,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1549 63),(R u100 Z2258 100),Z2802⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 (R u121 Z3138 121) 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1031,Z4022,Z1031,Z1031⟩,(R u100 Z1780 100),Z2404⟩,⟨⟨Z532,Z3380,Z532,Z532⟩,⟨Z1200,Z4096,Z1200,Z1200⟩,Z1952,Z2579⟩,⟨⟨(R u7 Z701 7),Z3608,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1440,Z2158,Z2706⟩,⟨⟨Z876,Z3767,Z876,Z876⟩,(R Z1612 u64 64),Z2281,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u125 Z3194 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4040,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1841 100),Z2439⟩,⟨⟨Z576,Z3437,Z576,Z576⟩,⟨Z1277,Z4125,Z1277,Z1277⟩,(R u71 Z1997 71),(R Z2618 u59 59)⟩,⟨⟨Z749,Z3644,Z749,Z749⟩,Z1492,(R Z2195 u59 59),Z2754⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3793,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1633,Z2333,Z2862⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3307,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1118 7),Z4058,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1875 u5 5),Z2476⟩,⟨⟨Z619,Z3505,Z619,Z619⟩,⟨(R Z1321 u122 122),Z4143,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2045,Z2656⟩,⟨⟨Z784,Z3703,Z784,Z784⟩,Z1518,Z2236,Z2782⟩,⟨⟨Z966,Z3830,Z966,Z966⟩,(R u65 Z1670 65),Z2357,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3078 u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z3875,Z1000,Z1000⟩,Z1736,Z2383⟩,⟨⟨(R Z496 u3 3),Z3337,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1170,Z4082,Z1170,Z1170⟩,(R u6 Z1925 6),Z2545⟩,⟨⟨(R u70 Z674 70),Z3569,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1419,Z2124,(R u100 Z2687 100)⟩,⟨⟨Z847,Z3743,Z847,Z847⟩,Z1563,Z2262,Z2807⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R u125 Z3155 125) u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4026,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1826 100),Z2413⟩,⟨⟨Z542,Z3386,Z542,Z542⟩,⟨(R Z1210 u72 72),Z4100,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u7 Z1968 7),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3614,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1452 u61 61),(R (R Z2167 u105 105) u122 122),Z2719⟩,⟨⟨Z884,Z3774,Z884,Z884⟩,Z1618,(R Z2297 u61 61),Z2835⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4044,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1848 100),(R Z2456 u64 64)⟩,⟨⟨Z580,Z3446,Z580,Z580⟩,⟨(R Z1292 u58 58),Z4129,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2004 71),Z2639⟩,⟨⟨Z758,Z3663,Z758,Z758⟩,Z1497,(R (R Z2219 u105 105) u123 123),Z2760⟩,⟨⟨Z937,Z3805,Z937,Z937⟩,Z1637,Z2337,(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z451,(R Z3311 u127 127),Z451,Z451⟩,⟨(R u7 Z1126 7),(R (R Z4063 u27 27) u91 91),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1884,Z2484⟩,⟨⟨(R u6 Z638 6),Z3515,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1388,Z4148,Z1388,Z1388⟩,(R u100 Z2054 100),Z2665⟩,⟨⟨(R Z791 u72 72),Z3712,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1523,(R Z2245 u36 36),Z2786⟩,⟨⟨Z973,Z3837,Z973,Z973⟩,Z1693,Z2361,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R (R Z3099 u122 122) u123 123),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1004,Z3879,Z1004,Z1004⟩,Z1763,(R u63 Z2390 63)⟩,⟨⟨Z507,Z3352,Z507,Z507⟩,⟨Z1181,Z4086,Z1181,Z1181⟩,(R u70 Z1940 70),Z2553⟩,⟨⟨Z682,Z3589,Z682,Z682⟩,(R Z1423 u91 91),Z2132,Z2691⟩,⟨⟨Z858,Z3754,Z858,Z858⟩,Z1587,(R u100 Z2266 100),Z2813⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4030,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1830 100),(R Z2429 u127 127)⟩,⟨⟨Z554,Z3412,Z554,Z554⟩,⟨(R u57 Z1225 57),Z4116,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1976 7),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3620,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2171,(R Z2725 u61 61)⟩,⟨⟨(R Z894 u66 66),Z3780,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1624,(R Z2302 u61 61),Z2844⟩⟩,⟨⟨⟨Z424,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z424,Z424⟩,⟨(R u70 Z1099 70),Z4049,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,(R Z2461 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3472,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1306,Z4134,Z1306,Z1306⟩,Z2019,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z768,Z3675,Z768,Z768⟩,Z1505,Z2223,Z2765⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3817,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u1 Z1647 1),Z2342,Z2887⟩⟩,⟨⟨⟨Z459,(R Z3315 u127 127),Z459,Z459⟩,⟨(R u71 Z1142 71),(R (R Z4068 u27 27) u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1902 u69 69),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z647 6),Z3522,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1392,Z4153,Z1392,Z1392⟩,(R u57 Z2072 57),Z2675⟩,⟨⟨(R u1 Z800 1),Z3718,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1529,Z2250,Z2791⟩,⟨⟨Z977,Z3854,Z977,Z977⟩,Z1710,Z2368,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R Z3103 u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,(R (R Z4017 u27 27) u91 91),Z1022,Z1022⟩,(R u100 Z1774 100),(R u63 Z2396 63)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3373,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R Z1189 u8 8),Z4092,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u70 Z1947 70),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3596,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,(R Z2141 u58 58),Z2700⟩,⟨⟨(R Z868 u2 2),Z3759,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1593,Z2272,Z2818⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u125 Z3186 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4035,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1836 100),(R Z2434 u127 127)⟩,⟨⟨Z566,Z3422,Z566,Z566⟩,⟨(R Z1237 u27 27),Z4120,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u71 Z1988 71),Z2606⟩,⟨⟨Z735,Z3635,Z735,Z735⟩,Z1487,Z2188,Z2730⟩,⟨⟨Z902,Z3786,Z902,Z902⟩,Z1628,Z2329,(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z433,Z3303,Z433,Z433⟩,⟨Z1105,Z4054,Z1105,Z1105⟩,Z1863,Z2470⟩,⟨⟨Z610,Z3491,Z610,Z610⟩,⟨(R (R Z1317 u89 89) u122 122),Z4138,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u100 Z2038 100),Z2649⟩,⟨⟨Z775,Z3691,Z775,Z775⟩,Z1511,Z2229,Z2771⟩,⟨⟨Z956,Z3826,Z956,Z956⟩,(R u1 Z1655 1),Z2348,Z2893⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3320,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1150 71),(R (R Z4072 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1912 6),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z653 6),Z3546,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1400 u27 27),Z4158,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u57 Z2080 57),(R u100 Z2679 100)⟩,⟨⟨(R u1 Z808 1),Z3725,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1534,(R u100 Z2254 100),Z2796⟩,⟨⟨Z982,Z3861,Z982,Z982⟩,(R u100 Z1720 100),Z2374,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z994,Z3868,Z994,Z994⟩,(R u100 Z1730 100),Z2380⟩,⟨⟨Z478,Z3331,Z478,Z478⟩,⟨Z1158,Z4079,Z1158,Z1158⟩,(R u6 Z1921 6),Z2511⟩,⟨⟨(R u70 Z668 70),Z3564,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1416,Z4165,Z1416,Z1416⟩,Z2119,Z2684⟩,⟨⟨(R u65 Z830 65),Z3737,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1550 63),Z2259,Z2803⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u125 (R u121 Z3148 121) 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1035,Z4023,Z1035,Z1035⟩,Z1786,Z2409⟩,⟨⟨Z538,Z3382,Z538,Z538⟩,⟨Z1202,Z4097,Z1202,Z1202⟩,(R u7 Z1962 7),Z2580⟩,⟨⟨(R u7 Z703 7),Z3610,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1442,Z2161,Z2707⟩,⟨⟨Z878,Z3769,Z878,Z878⟩,(R Z1613 u64 64),Z2283,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3200,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4041,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1842 100),Z2440⟩,⟨⟨Z577,Z3441,Z577,Z577⟩,⟨Z1281,Z4126,Z1281,Z1281⟩,(R u71 Z2000 71),(R Z2619 u59 59)⟩,⟨⟨Z751,Z3645,Z751,Z751⟩,Z1493,(R Z2196 u59 59),Z2755⟩,⟨⟨Z925,Z3799,Z925,Z925⟩,Z1634,Z2334,Z2863⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3308,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1120 7),Z4059,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1876 u5 5),Z2477⟩,⟨⟨(R Z627 u69 69),Z3506,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4144,Z1375,Z1375⟩,(R u100 Z2048 100),Z2658⟩,⟨⟨(R Z786 u72 72),Z3707,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1519,Z2239,Z2783⟩,⟨⟨Z967,Z3831,Z967,Z967⟩,(R u65 Z1673 65),Z2358,Z2900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3095,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1001,Z3876,Z1001,Z1001⟩,(R Z1744 u66 66),(R u63 Z2385 63)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3339,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1174,Z4083,Z1174,Z1174⟩,Z1926,Z2547⟩,⟨⟨(R u70 Z676 70),Z3570,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,Z2126,Z2688⟩,⟨⟨Z849,Z3746,Z849,Z849⟩,(R (R Z1582 u91 91) u127 127),(R u100 Z2263 100),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3158,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1053 u69 69),Z4027,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1827 100),Z2415⟩,⟨⟨Z550,Z3388,Z550,Z550⟩,⟨(R Z1212 u72 72),Z4113,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u7 Z1971 7),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3615,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),(R (R Z2168 u105 105) u122 122),(R Z2721 u61 61)⟩,⟨⟨Z886,Z3775,Z886,Z886⟩,Z1619,(R Z2299 u61 61),Z2836⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4045,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1849 100),(R Z2458 u64 64)⟩,⟨⟨Z590,Z3456,Z590,Z590⟩,⟨(R Z1293 u58 58),Z4130,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2005,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z760 u8 8),Z3666,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1499,(R (R Z2220 u105 105) u123 123),Z2761⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3806,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1638,Z2339,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z453,(R Z3312 u127 127),Z453,Z453⟩,⟨(R u7 Z1127 7),(R (R Z4064 u27 27) u91 91),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,Z2485⟩,⟨⟨(R u6 Z641 6),Z3517,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1389,Z4149,Z1389,Z1389⟩,(R Z2061 u72 72),(R Z2668 u36 36)⟩,⟨⟨Z792,Z3713,Z792,Z792⟩,Z1525,(R Z2247 u36 36),Z2787⟩,⟨⟨Z974,Z3839,Z974,Z974⟩,Z1698,Z2362,Z2906⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3100 u122 122) u123 123),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1009,Z3881,Z1009,Z1009⟩,(R (R Z1768 u3 3) u36 36),(R u63 Z2392 63)⟩,⟨⟨Z513,Z3353,Z513,Z513⟩,⟨(R Z1184 u8 8),Z4087,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u70 Z1941 70),Z2557⟩,⟨⟨Z686,Z3591,Z686,Z686⟩,(R Z1425 u91 91),Z2135,(R u100 Z2692 100)⟩,⟨⟨Z860,Z3756,Z860,Z860⟩,Z1588,(R u100 Z2267 100),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1063 6),Z4032,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1831 100),(R Z2431 u127 127)⟩,⟨⟨Z557,Z3413,Z557,Z557⟩,⟨(R u57 Z1226 57),Z4117,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1977 7),Z2594⟩,⟨⟨(R u71 Z729 71),Z3627,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1482,Z2175,(R Z2726 u61 61)⟩,⟨⟨(R Z896 u66 66),Z3782,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1625,(R u125 Z2305 125),Z2845⟩⟩,⟨⟨⟨Z425,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z425,Z425⟩,⟨(R u70 Z1100 70),Z4050,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1857,Z2464⟩,⟨⟨(R Z602 u5 5),Z3477,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,Z4135,Z1307,Z1307⟩,Z2025,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z769,Z3684,Z769,Z769⟩,Z1508,Z2224,Z2767⟩,⟨⟨Z951,Z3823,Z951,Z951⟩,(R u1 Z1649 1),Z2343,Z2888⟩⟩,⟨⟨⟨Z460,Z3317,Z460,Z460⟩,⟨(R u71 Z1144 71),(R (R Z4069 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1904 u69 69),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z648 6),Z3524,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1393,Z4154,Z1393,Z1393⟩,(R u57 Z2074 57),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z802 1),Z3719,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1530,(R u100 Z2251 100),Z2792⟩,⟨⟨Z978,Z3858,Z978,Z978⟩,(R (R Z1715 u2 2) u36 36),Z2369,Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z3104 u122 122),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1025 u5 5),Z4018,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1775 100),(R u63 Z2398 63)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3375,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1194,Z4093,Z1194,Z1194⟩,(R u70 Z1949 70),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3598,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,(R Z2142 u58 58),Z2701⟩,⟨⟨Z872,Z3760,Z872,Z872⟩,Z1601,Z2276,Z2819⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u125 Z3187 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4037,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1837 100),Z2435⟩,⟨⟨Z570,Z3425,Z570,Z570⟩,⟨Z1269,Z4121,Z1269,Z1269⟩,(R u71 Z1991 71),Z2607⟩,⟨⟨Z739,Z3637,Z739,Z739⟩,Z1488,(R Z2191 u59 59),Z2742⟩,⟨⟨Z905,Z3787,Z905,Z905⟩,Z1629,Z2330,(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z434,Z3304,Z434,Z434⟩,⟨Z1110,Z4055,Z1110,Z1110⟩,Z1866,Z2471⟩,⟨⟨Z612,Z3495,Z612,Z612⟩,⟨(R (R Z1318 u89 89) u122 122),Z4140,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2040,Z2651⟩,⟨⟨Z777,Z3696,Z777,Z777⟩,Z1512,Z2230,Z2776⟩,⟨⟨Z962,Z3827,Z962,Z962⟩,(R u1 Z1656 1),Z2351,Z2894⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3321,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1152 71),(R (R Z4073 u27 27) u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1914 6),(R u57 Z2502 57)⟩,⟨⟨Z656,Z3547,Z656,Z656⟩,⟨Z1412,Z4159,Z1412,Z1412⟩,(R u57 Z2081 57),Z2680⟩,⟨⟨(R u1 Z811 1),Z3727,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1538 63),Z2255,Z2797⟩,⟨⟨Z985,Z3862,Z985,Z985⟩,(R u100 Z1721 100),Z2376,(R u57 Z2928 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
