import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2302540 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (lf 16040452267) (lf 1744981) (lf 130857723322538)) (node (node (lf 10330428900450345598984) (lf 3408255) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1548349) (lf 121510733373595) (lf 140754200232120)) (node (node (lf 12819095703) (lf 139652204838996) (lf 12819095703) (lf 12819095703)) (lf 55531042054213) (lf 140202833862875) (lf 1157563659344150720)) (node (lf 57727112224777) (lf 15772262603) (lf 129757943210148) (lf 3457321))) (node (node (node (lf 1679517) (lf 3228003) (lf 1679517) (lf 1679517)) (lf 105564995961004) (lf 52232641470535) (lf 130307900350669)) (node (node (lf 6107144219) (lf 136349643374616) (lf 6107144219) (lf 6107144219)) (lf 8389107741) (lf 68725987057749) (lf 68726792364093)) (node (node (lf 106113677910169) (lf 138553095848026) (lf 106113677910169) (lf 106113677910169)) (lf 47834058006599) (lf 9371954918371161194654) (lf 3178761)) (node (lf 8560118009301034107016) (lf 14027432139) (lf 128108608413863) (lf 3506485))) (node (node (node (lf 10109185061857406386195) (lf 3441003) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1368215) (lf 119311441764505) (lf 69826438291535)) (node (node (lf 6241361941) (lf 109964048269376) (lf 6241361941) (lf 6241361941)) (lf 12953575583) (lf 139103053766861) (lf 2089087)) (node (node (lf 10699552938607316860963) (lf 1884262) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 1035945575865450695) (lf 123710025179297) (lf 3490067)) (node (lf 7315267629) (lf 7449731147) (lf 57731139051561) (lf 3227973))) (node (node (node (lf 47830836371475) (lf 3424633) (lf 47830836371475) (lf 47830836371475)) (lf 12953526425) (lf 136903761928345) (lf 1007715)) (node (node (lf 2214846487) (lf 125357748158536) (lf 2214846487) (lf 2214846487)) (lf 141300197728433) (lf 53332690001999) (lf 1153061708313116862)) (node (lf 56627600613411) (lf 128107668906181) (lf 13060772241828668530722) (lf 3277083)) (node (lf 1433647) (lf 53331750412361) (lf 1117020816129196200) (lf 3211601)))) (node (node (node (node (lf 145138219417609) (lf 3178845) (lf 145138219417609) (lf 145138219417609)) (lf 8781505959783715651750) (lf 1531274456545771540) (lf 1941613)) (node (node (lf 119307817394327) (lf 3539327) (lf 119307817394327) (lf 119307817394327)) (lf 8389140541) (lf 120960977551514) (lf 8523849851)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 1459221260487196741) (lf 123710025162911) (lf 3219847)) (node (lf 89464347826477860678582280) (lf 129207314800843) (lf 1892455) (lf 3309867))) (node (node (node (lf 647215) (lf 3375461) (lf 647215) (lf 647215)) (lf 3825508373) (lf 1540282755446259734) (lf 139104127590605)) (node (node (lf 120407194837147) (lf 109962437656616) (lf 120407194837147) (lf 120407194837147)) (lf 138551351550124) (lf 68725718556749) (lf 14020088513050138345532)) (node (node (lf 123708011454621) (lf 128657893703776) (lf 123708011454621) (lf 123708011454621)) (lf 1468220762757857351) (lf 1843297) (lf 3178765)) (node (lf 7181000739) (lf 14832771277) (lf 127558852591782) (lf 3391803))) (node (node (node (lf 5704425491) (lf 3285391) (lf 5704425491) (lf 5704425491)) (lf 4362543145) (lf 136903762043081) (lf 140203773485287)) (node (node (lf 10537361557) (lf 123158187999296) (lf 10537361557) (lf 10537361557)) (lf 17114325167) (lf 139103322218701) (lf 1720444884832075870)) (node (node (lf 6778298403) (lf 1917034) (lf 6778298403) (lf 6778298403)) (lf 57729796874309) (lf 9445746397716005191888) (lf 3277077)) (node (lf 90673421238059478307651620) (lf 14027448523) (lf 128108608659657) (lf 3227975))) (node (node (node (lf 118208171548823) (lf 3539321) (lf 118208171548823) (lf 118208171548823)) (lf 16711622809) (lf 9150593986187843141784) (lf 2039929)) (node (node (lf 4228112411) (lf 136352864600136) (lf 4228112411) (lf 4228112411)) (lf 9445602264933595545776) (lf 69825498701855) (lf 141304359002305)) (node (lf 11745435815) (lf 8560262142083443769540) (lf 59930162520133) (lf 3211553)) (node (lf 7449485359) (lf 123709085573321) (lf 61030211084331) (lf 3375445)))) (node (node (node (node (lf 11275534473) (lf 3318163) (lf 11275534473) (lf 11275534473)) (lf 35737416605737) (lf 121510599237829) (lf 68726792478797)) (node (node (lf 119309428072601) (lf 116558433779736) (lf 119309428072601) (lf 119309428072601)) (lf 8389107757) (lf 53332555817037) (lf 8523833451)) (node (node (lf 35736342732825) (lf 138552827412566) (lf 35736342732825) (lf 35736342732825)) (lf 15369609413) (lf 140202699612375) (lf 3326211)) (node (lf 128105521160359) (lf 5167996997) (lf 61029808365639) (lf 3211569))) (node (node (node (lf 1695919) (lf 3506533) (lf 1695919) (lf 1695919)) (lf 169328817504276) (lf 122060287959238) (lf 1067481769849749676)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 4362592303) (lf 105181121517887267174711324) (lf 141304224522429)) (node (node (lf 1008911880453079196) (lf 139653010145376) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 15503794375) (lf 12986944728738600452128) (lf 3293453)) (node (lf 15704883371) (lf 15906611405) (lf 66527500755045) (lf 3350935))) (node (node (node (lf 5704491029) (lf 3391859) (lf 5704491029) (lf 5704491029)) (lf 8120639529) (lf 136904298930389) (lf 140203773485231)) (node (node (lf 12684894365) (lf 1572928) (lf 12684894365) (lf 12684894365)) (lf 11806208975238779568176) (lf 8265136760400524181660) (lf 14093884496544365527102)) (node (node (lf 6778363941) (lf 2031736) (lf 6778363941) (lf 6778363941)) (lf 12101532526851584983048) (lf 9445746397715736690848) (lf 3277079)) (node (lf 15906218155) (lf 13893198023) (lf 128108608430249) (lf 3457353))) (node (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 51133398278171) (lf 206716307046456)) (node (node (lf 6375858207) (lf 119860995244116) (lf 6375858207) (lf 6375858207)) (lf 9445602263833815416992) (lf 69825364451407) (lf 141304224751841)) (node (lf 126455515512999) (lf 8560262142083443769480) (lf 57731139018789) (lf 3227941)) (node (lf 7449468967) (lf 123159329734856) (lf 61030076801067) (lf 3490133)))) (node (node (node (node (lf 630813) (lf 3440993) (lf 630813) (lf 630813)) (lf 106114751783085) (lf 118761551593620) (lf 13429720636300764741676)) (node (node (lf 7969822186296669536392) (lf 125354526933016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389140541) (lf 68725718605909) (lf 1007723)) (node (node (lf 10625612834976808796184) (lf 126458467762266) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 125908377215173) (lf 140202699579599) (lf 3482023)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 13208337187768711561254) (lf 3375413))) (node (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (lf 12819308695) (lf 122060220711062) (lf 69826438324327)) (node (node (lf 2214830101) (lf 1376296) (lf 2214830101) (lf 2214830101)) (lf 69823350956063) (lf 123709890977949) (lf 140754468700348)) (node (node (lf 6644080675) (lf 136354743648356) (lf 6644080675) (lf 6644080675)) (lf 14430101703) (lf 1585320401323032608) (lf 3244303)) (node (lf 4094009387) (lf 5436465223) (lf 66527500754985) (lf 3522881))) (node (node (node (lf 14228357269) (lf 3539315) (lf 14228357269) (lf 14228357269)) (lf 66524816023577) (lf 136903762026649) (lf 1144045712696983726)) (node (node (lf 14832607389) (lf 116561655005256) (lf 14832607389) (lf 14832607389)) (lf 106115691389089) (lf 53332690034775) (lf 140203773386943)) (node (node (lf 15302197413) (lf 139654620758136) (lf 15302197413) (lf 15302197413)) (lf 128107132035271) (lf 6778806307) (lf 3490073)) (node (lf 12684992677) (lf 16040714439) (lf 136904835670185) (lf 3244363))) (node (node (node (lf 18143619751945) (lf 3506557) (lf 18143619751945) (lf 18143619751945)) (lf 1414197357364871210) (lf 104576584825608357357961242) (lf 141303956054201)) (node (node (lf 14966595743) (lf 128657088397396) (lf 14966595743) (lf 14966595743)) (lf 13557612740) (lf 105784551419033653416149022) (lf 1157564759124410592)) (node (lf 26940786647049) (lf 58829979639883) (lf 13134568226422339960868) (lf 3227943)) (node (lf 12819243183) (lf 6107619411) (lf 109412288167125515646877738) (lf 3424599))))) (node (node (node (node (node (lf 17314365458) (lf 3391835) (lf 17314365458) (lf 17314365458)) (lf 12819226791) (lf 51132995624981) (lf 1071986469458493610)) (node (node (lf 10330428900450345582600) (lf 3441023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 532541) (lf 122060556427466) (lf 136904768684216)) (node (node (lf 14966579351) (lf 119861129461846) (lf 14966579351) (lf 14966579351)) (lf 55531042086981) (lf 123710025195679) (lf 3162371)) (node (lf 89462576903014139050622984) (lf 129207314784459) (lf 127558718357668) (lf 3162411))) (node (node (node (lf 1679533) (lf 3260771) (lf 1679533) (lf 1679533)) (lf 105564995961000) (lf 1540282755446358086) (lf 130307900350637)) (node (node (lf 6107160603) (lf 138548666662936) (lf 6107160603) (lf 6107160603)) (lf 139101174472877) (lf 53332555767837) (lf 1711436586065690716)) (node (node (lf 123705863954585) (lf 139652607492186) (lf 123705863954585) (lf 123705863954585)) (lf 56630151028807) (lf 9371954918371161129118) (lf 3211529)) (node (lf 1400875) (lf 14832738507) (lf 131407143297191) (lf 3522869))) (node (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (lf 12819161239) (lf 123709622509769) (lf 69826438291503)) (node (node (lf 6241624093) (lf 116561118134336) (lf 6241624093) (lf 6241624093)) (lf 17114341567) (lf 139103053766813) (lf 69827243663455)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 141302345474265) (lf 3178773)) (node (lf 4094009381) (lf 6375989319) (lf 66527500509225) (lf 3342661))) (node (node (node (lf 1252017190694215698) (lf 3449251) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 16711688377) (lf 9150593986187843240136) (lf 1007699)) (node (node (lf 4228128799) (lf 126457259802696) (lf 4228128799) (lf 4228128799)) (lf 141300197728417) (lf 69825498701911) (lf 140203706269886)) (node (lf 56628003282983) (lf 119310502109321) (lf 1876069) (lf 3440925)) (node (lf 3288719403) (lf 53331750395977) (lf 1117020815994978472) (lf 3342673)))) (node (node (node (node (lf 145140366901257) (lf 3277149) (lf 145140366901257) (lf 145140366901257)) (lf 1450033) (lf 1531270608053633044) (lf 68726792478821)) (node (node (lf 119307280507017) (lf 92369177608216) (lf 119307280507017) (lf 119307280507017)) (lf 499757) (lf 122060489179290) (lf 8389615723)) (node (node (lf 35736342749209) (lf 128657222615126) (lf 35736342749209) (lf 35736342749209)) (lf 14295834821) (lf 140202833862863) (lf 3227907)) (node (lf 89464347826477860678565896) (lf 15772377291) (lf 61029942616163) (lf 3457325))) (node (node (node (lf 148439304618014) (lf 3391845) (lf 148439304618014) (lf 148439304618014)) (lf 169328817668132) (lf 12617996332616565440534) (lf 139104127590573)) (node (node (lf 10604478619) (lf 116559507521576) (lf 10604478619) (lf 10604478619)) (lf 138551351550108) (lf 68725718556701) (lf 1711436585126035516)) (node (node (lf 123708011454617) (lf 1835104) (lf 123708011454617) (lf 123708011454617)) (lf 1468229558850879559) (lf 53332690051105) (lf 3195149)) (node (lf 10994736874783114616866) (lf 15906513101) (lf 1071984270166769830) (lf 3440955))) (node (node (node (lf 1946361877) (lf 3309935) (lf 1946361877) (lf 1946361877)) (lf 4362543129) (lf 119311441666201) (lf 131407411994831)) (node (node (lf 12684861595) (lf 125357211287616) (lf 12684861595) (lf 12684861595)) (lf 17114325151) (lf 139103322218653) (lf 1720444884832075838)) (node (node (lf 3020234789) (lf 136355146301546) (lf 3020234789) (lf 3020234789)) (lf 44535120437257) (lf 8302034753247350751392) (lf 3162391)) (node (lf 11879686315) (lf 14027448519) (lf 128108608659625) (lf 3342663))) (node (node (node (lf 14429659287) (lf 3187075) (lf 14429659287) (lf 14429659287)) (lf 106115288604825) (lf 9150593986187708924056) (lf 25233924200)) (node (node (lf 6375596059) (lf 138551887888456) (lf 6375596059) (lf 6375596059)) (lf 9445602264933595545760) (lf 52232909938767) (lf 141304358969569)) (node (lf 127005338443943) (lf 7969930299079227113608) (lf 59930162520101) (lf 3277089)) (node (lf 4228243499) (lf 123709085556937) (lf 59930565173323) (lf 3391829)))) (node (node (node (node (lf 13423018121) (lf 3342687) (lf 13423018121) (lf 13423018121)) (lf 1369121227842879528) (lf 121510330671253) (lf 68726792478765)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107741) (lf 68725987057755) (lf 8523833435)) (node (node (lf 53328528777241) (lf 139652339056726) (lf 53328528777241) (lf 53328528777241)) (lf 15369674949) (lf 122610245099679) (lf 3350935)) (node (lf 128104447402121) (lf 7315497035) (lf 61029808365607) (lf 3244337))) (node (node (node (lf 13825851550) (lf 3539301) (lf 13825851550) (lf 13825851550)) (lf 1515687) (lf 122060287959190) (lf 1135037413930401964)) (node (node (lf 2214830107) (lf 125355600674856) (lf 2214830107) (lf 2214830107)) (lf 4362592287) (lf 123709890978005) (lf 139104127525053)) (node (node (lf 1008911880453079192) (lf 126459138850916) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 118211393167559) (lf 1585320401457348640) (lf 3326221)) (node (lf 15704899755) (lf 8707854109071898132676) (lf 57731273498697) (lf 3408193))) (node (node (node (lf 10182981046451145187346) (lf 3424627) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 8120639513) (lf 123709622493337) (lf 140203773452495)) (node (node (lf 14832378013) (lf 136352327729216) (lf 14832378013) (lf 14832378013)) (lf 11806208975238779568160) (lf 9298167940976811278492) (lf 141304358887647)) (node (node (lf 10773348923201055662114) (lf 2064508) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12101532530700077023240) (lf 9445746396616225063072) (lf 3326231)) (node (lf 11879686309) (lf 14966972619) (lf 136904835899593) (lf 3490121))) (node (node (node (lf 18143619768341) (lf 3416479) (lf 18143619768341) (lf 18143619768341)) (lf 4228358187) (lf 52232909905947) (lf 206716307046456)) (node (node (lf 86441664369572614550798358) (lf 123159530176596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1630405) (lf 69825364451359) (lf 141304224751809)) (node (lf 1384489) (lf 8560262142083443753096) (lf 13134568226422340206660) (lf 3309861)) (node (lf 7449600047) (lf 5839167571) (lf 61030076604459) (lf 3539285)))) (node (node (node (node (lf 630829) (lf 3490145) (lf 630829) (lf 630829)) (lf 106114751783081) (lf 120960574849172) (lf 13429788191944845393964)) (node (node (lf 7969822190145161576584) (lf 126454038577176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723839311917) (lf 51133398294557) (lf 1007707)) (node (node (lf 10625756950164884652056) (lf 128657491050586) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 125908377247941) (lf 140202699579551) (lf 3514795)) (node (lf 8560118009301034123428) (lf 6241755205) (lf 13208364209916567142438) (lf 3391797))) (node (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 12416508055) (lf 123709622509781) (lf 61030076833839)) (node (node (lf 4093911069) (lf 136350717116456) (lf 4093911069) (lf 4093911069)) (lf 8523341871) (lf 121510733455565) (lf 1153060608667254972)) (node (node (lf 2886000675) (lf 138553766936676) (lf 2886000675) (lf 2886000675)) (lf 15503843527) (lf 123710025212121) (lf 3260687)) (node (lf 7315234859) (lf 6376005711) (lf 57731273269289) (lf 3547567))) (node (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 136904298930377) (lf 1076488969238724782)) (node (node (lf 8117414157133615939732) (lf 117661166649416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197744825) (lf 53332690034767) (lf 140754603065566)) (node (node (lf 15302230181) (lf 139654889193596) (lf 15302230181) (lf 15302230181)) (lf 128107668906183) (lf 7181492323) (lf 3162395)) (node (lf 15906218149) (lf 16040845519) (lf 1117020816129425608) (lf 3260747))) (node (node (node (lf 10330320810210796666888) (lf 3539325) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1414197357364871194) (lf 104576584825608357357895706) (lf 136904835801273)) (node (node (lf 10671579287) (lf 1736788) (lf 10671579287) (lf 10671579287)) (lf 1613893) (lf 105785658228184424664121374) (lf 1157564759124410560)) (node (lf 57727649128485) (lf 1486237360290627659) (lf 130307766132933) (lf 3309863)) (node (lf 16040468655) (lf 5839151123) (lf 109412288176132714901618730) (lf 3473751))))) (node (node (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 46734814781461) (lf 129758144315562)) (node (node (lf 88520954929301) (lf 3473791) (lf 88520954929301) (lf 88520954929301)) (lf 4362575917) (lf 122060556427418) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 123159664394326) (lf 14966841503) (lf 14966841503)) (lf 1459212463857270853) (lf 123710025162959) (lf 3187075)) (node (lf 89464347826477860678582308) (lf 14698537163) (lf 129757741613220) (lf 3195179))) (node (node (node (lf 13691617436) (lf 3309923) (lf 13691617436) (lf 13691617436)) (lf 105564995944616) (lf 1540282755446358038) (lf 139104127639757)) (node (node (lf 6107127827) (lf 139648178307096) (lf 6107127827) (lf 6107127827)) (lf 139101174472861) (lf 68725987057741) (lf 1711436586065690684)) (node (node (lf 123708011454623) (lf 125359358771296) (lf 123708011454623) (lf 123708011454623)) (lf 56630687899719) (lf 9371954918370892693662) (lf 3227913)) (node (lf 7181017131) (lf 15906480331) (lf 130857454854342) (lf 3178809))) (node (node (node (lf 1677893651) (lf 3309933) (lf 1677893651) (lf 1677893651)) (lf 104465954029718) (lf 136904298930391) (lf 13503516619794991923246)) (node (node (lf 85837127663781805736280084) (lf 117660629778496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200686117039) (lf 139103322218709) (lf 69827243532351)) (node (node (lf 2751766563) (lf 138553901154406) (lf 2751766563) (lf 2751766563)) (lf 44535120453701) (lf 123709890961569) (lf 3195157)) (node (lf 7315234853) (lf 7449731143) (lf 13282196222757368004680) (lf 3162439))) (node (node (node (lf 1252047977422446610) (lf 3473785) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12416524441) (lf 8265118743802991411352) (lf 811091)) (node (node (lf 6375612447) (lf 128656283091016) (lf 6375612447) (lf 6375612447)) (lf 141300197695649) (lf 53332690001951) (lf 141304359002361)) (node (lf 1324083581899038754) (lf 128107668971721) (lf 59930430972003) (lf 3408159)) (node (lf 3288719399) (lf 1513254010252525640) (lf 1925227) (lf 3162451)))) (node (node (node (node (lf 145140367032329) (lf 3342685) (lf 145140367032329) (lf 145140367032329)) (lf 26941189365801) (lf 12544200348022960848916) (lf 59930565189709)) (node (node (lf 101715094446217) (lf 105563317338136) (lf 101715094446217) (lf 101715094446217)) (lf 499741) (lf 1810525) (lf 8389615707)) (node (node (lf 53328528793625) (lf 1753174) (lf 53328528793625) (lf 53328528793625)) (lf 15369576645) (lf 140202833862815) (lf 3252619)) (node (lf 128104447402149) (lf 1679437) (lf 57731273482311) (lf 3522861))) (node (node (node (lf 1433759) (lf 3424613) (lf 1433759) (lf 1433759)) (lf 169328817668116) (lf 122610110881943) (lf 1135037413930598604)) (node (node (lf 14631010459) (lf 117659019165736) (lf 14631010459) (lf 14631010459)) (lf 138551150084252) (lf 105180088500219139439820828) (lf 141304224653533)) (node (node (lf 864779649745649816) (lf 136354475212896) (lf 864779649745649816) (lf 864779649745649816)) (lf 13893181639) (lf 53332555735073) (lf 3244301)) (node (lf 129204361732267) (lf 14832738501) (lf 130857387475110) (lf 3506491))) (node (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (lf 8120705081) (lf 136903762043033) (lf 131407411994799)) (node (node (lf 14832345243) (lf 126456722931776) (lf 14832345243) (lf 14832345243)) (lf 1144019871287591070) (lf 139103053717709) (lf 1720444884831944766)) (node (node (lf 55528357437477) (lf 138554169589866) (lf 55528357437477) (lf 55528357437477)) (lf 12101532530700077023300) (lf 9445746397716005191840) (lf 3211543)) (node (lf 11611234469) (lf 14966989007) (lf 136904835915977) (lf 3408201))) (node (node (node (lf 14429708439) (lf 3219847) (lf 14429708439) (lf 14429708439)) (lf 136902151184553) (lf 1794139) (lf 206716307046456)) (node (node (lf 4228112407) (lf 139651399532616) (lf 4228112407) (lf 4228112407)) (lf 9445602264933595480224) (lf 69825364451415) (lf 141304358969537)) (node (lf 15503532199) (lf 8560226109437932765320) (lf 55531981545509) (lf 3457315)) (node (lf 7449468971) (lf 114912791199944) (lf 59930565173291) (lf 3424597)))) (node (node (node (node (lf 13423149193) (lf 3375457) (lf 13423149193) (lf 13423149193)) (lf 1369129474381430828) (lf 120960776315076) (lf 68726792429645)) (node (node (lf 7969714099905612644488) (lf 119856968712216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362575917) (lf 53332555816989) (lf 1040507)) (node (node (lf 53330676293661) (lf 123159932829786) (lf 53330676293661) (lf 53330676293661)) (lf 117111747322053) (lf 140202699612367) (lf 3416479)) (node (lf 128104984289445) (lf 5436448837) (lf 13208364209916567371846) (lf 3260721))) (node (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (lf 1515671) (lf 118761685827734) (lf 1135037413527748780)) (node (node (lf 1946378261) (lf 126455112319016) (lf 1946378261) (lf 1946378261)) (lf 8523358271) (lf 123709890977997) (lf 140754468831452)) (node (node (lf 2617548835) (lf 128658162139236) (lf 2617548835) (lf 2617548835)) (lf 127007486189767) (lf 12986944728738600452128) (lf 3162383)) (node (lf 1417261) (lf 1695823) (lf 57731273498665) (lf 3440961))) (node (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 35737953443865) (lf 136903762026697) (lf 140203773452463)) (node (node (lf 12684861589) (lf 138551351017536) (lf 12684861589) (lf 12684861589)) (lf 11806208975238511067168) (lf 9298167940976408625308) (lf 141304358887615)) (node (node (lf 125905692598437) (lf 2080894) (lf 125905692598437) (lf 125905692598437)) (lf 12101532530700077006856) (lf 6913040483) (lf 3408153)) (node (lf 12685025453) (lf 16040714443) (lf 136904835899561) (lf 3162443))) (node (node (node (lf 18143619768329) (lf 3441021) (lf 18143619768329) (lf 18143619768329)) (lf 4228358171) (lf 104576584825608357357961290) (lf 141303956185305)) (node (node (lf 10805829787) (lf 125358553464916) (lf 10805829787) (lf 10805829787)) (lf 1663173) (lf 69825364418639) (lf 141304224555201)) (node (lf 26940786663461) (lf 1663051) (lf 13134568226422340206628) (lf 3162407)) (node (lf 11879702699) (lf 6107603027) (lf 109412288176133265261609034) (lf 3359063)))) (node (node (node (node (lf 147339658756124) (lf 3514795) (lf 147339658756124) (lf 147339658756124)) (lf 106114751766697) (lf 990910679573102740) (lf 13429788191944442740780)) (node (node (lf 7969822190145161560200) (lf 128653061865496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311901) (lf 68725718605853) (lf 2072701)) (node (node (lf 10625756967207516225564) (lf 1785946) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1026937276964864197) (lf 9371954918371161194702) (lf 3547567)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 131407277777095) (lf 3424565))) (node (node (node (lf 5570224147) (lf 3309929) (lf 5570224147) (lf 5570224147)) (lf 1564839) (lf 119311441764553) (lf 69826438324303)) (node (node (lf 6241394717) (lf 138549740404776) (lf 6241394717) (lf 6241394717)) (lf 8523341855) (lf 139103053766869) (lf 139104060407996)) (node (node (lf 6644097059) (lf 139653278580836) (lf 6644097059) (lf 6644097059)) (lf 15503909063) (lf 141302345490653) (lf 3293455)) (node (lf 3288703013) (lf 7449747535) (lf 66527500738633) (lf 3178821))) (node (node (node (lf 47830433718291) (lf 3375481) (lf 47830433718291) (lf 47830433718291)) (lf 11511308769138242289688) (lf 123709622395033) (lf 1144045712696787118)) (node (node (lf 1302559) (lf 119860189937736) (lf 1302559) (lf 1302559)) (lf 141300197744817) (lf 69825498701915) (lf 140754603065534)) (node (lf 1368103) (lf 128106595147913) (lf 6913024035) (lf 3195163)) (node (lf 15906349229) (lf 8781650092566125297862) (lf 1117020816129425576) (lf 3342667))) (node (node (node (lf 10330428900450345598996) (lf 3359103) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1414197357230506010) (lf 104576584825607806998102042) (lf 140754200363224)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (lf 46734412161093) (lf 123710025195735) (lf 1157564759124213952)) (node (lf 31338833158153) (lf 1486246156383649867) (lf 128108474179749) (lf 3408169)) (node (lf 11745452199) (lf 6107586579) (lf 131407546245323) (lf 3490135))))) (node (node (node (node (node (lf 40134926082057) (lf 3490139) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 1531274456545771588) (lf 130857655943338)) (node (node (lf 119307280507029) (lf 3506559) (lf 119307280507029) (lf 119307280507029)) (lf 4362575901) (lf 999920078253801626) (lf 1153058409375531192)) (node (node (lf 8191210140627843104918) (lf 125358687682646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1459221259950293061) (lf 140202833862871) (lf 3195139)) (node (lf 89464347826474012186542088) (lf 15772278987) (lf 1062977070777794724) (lf 3244331))) (node (node (node (lf 647199) (lf 3342691) (lf 647199) (lf 647199)) (lf 4094107669) (lf 1540278906820018198) (lf 139104127639725)) (node (node (lf 10404368998033204142098) (lf 105564391079976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565801250972) (lf 68725987057693) (lf 1711436586065559612)) (node (node (lf 106113677893785) (lf 126458870415456) (lf 106113677893785) (lf 106113677893785)) (lf 56630687948871) (lf 9371950412022486253726) (lf 3326217)) (node (lf 7181033515) (lf 14027432133) (lf 130857454854310) (lf 3359035))) (node (node (node (lf 46730922074131) (lf 3342701) (lf 46730922074131) (lf 46730922074131)) (lf 1515577) (lf 123709622509721) (lf 13503584176538181550126)) (node (node (lf 10805813403) (lf 119859653066816) (lf 10805813403) (lf 10805813403)) (lf 140200686117023) (lf 123709890928797) (lf 69826438225983)) (node (node (lf 3020202019) (lf 139653412798566) (lf 3020202019) (lf 3020202019)) (lf 57729259987013) (lf 141302345441441) (lf 3227925)) (node (lf 7315365933) (lf 7449862223) (lf 136904835916005) (lf 3211591))) (node (node (node (lf 10671562903) (lf 3506553) (lf 10671562903) (lf 10671562903)) (lf 16711622825) (lf 9150593986187843240088) (lf 203417839222866)) (node (node (lf 2080595991) (lf 1638472) (lf 2080595991) (lf 2080595991)) (lf 7121298999747529801888) (lf 69825498701903) (lf 141304359002337)) (node (lf 1324114368627269666) (lf 128107668906121) (lf 57731139264549) (lf 3178785)) (node (lf 4228259887) (lf 1513262256791076940) (lf 61030211084363) (lf 3277139)))) (node (node (node (node (lf 110512261243017) (lf 3277151) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 1531274456545656852) (lf 59930565189677)) (node (node (lf 119309428007061) (lf 109961363914776) (lf 119309428007061) (lf 119309428007061)) (lf 1024061) (lf 53332555817045) (lf 1024123)) (node (node (lf 53330676293663) (lf 136353804124246) (lf 53330676293663) (lf 53330676293663)) (lf 14295867589) (lf 122610245099727) (lf 3260675)) (node (lf 97318121824393) (lf 5436448843) (lf 61029942616135) (lf 3178801))) (node (node (node (lf 1695903) (lf 3457381) (lf 1695903) (lf 1695903)) (lf 169328549068820) (lf 122609976533143) (lf 1135037413930598572)) (node (node (lf 14631026843) (lf 119858042454056) (lf 14631026843) (lf 14631026843)) (lf 1564735) (lf 105181121531399715726917660) (lf 141304224653501)) (node (node (lf 1008894837821505688) (lf 138553498501216) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 14430052551) (lf 1585320401457348688) (lf 3260685)) (node (lf 11678351531) (lf 15906480325) (lf 1908841) (lf 3522875))) (node (node (node (lf 5704458261) (lf 3359091) (lf 5704458261) (lf 5704458261)) (lf 3825541145) (lf 123709622493385) (lf 140203773485263)) (node (node (lf 10805813397) (lf 128655746220096) (lf 10805813397) (lf 10805813397)) (lf 1581121) (lf 139103053717661) (lf 1720444884026638398)) (node (node (lf 6778331173) (lf 139653681234026) (lf 6778331173) (lf 6778331173)) (lf 12101424440460528091144) (lf 9445746397716005126304) (lf 3227927)) (node (lf 12684992683) (lf 16040730831) (lf 136904835915945) (lf 3424585))) (node (node (node (lf 117658348617879) (lf 3375485) (lf 117658348617879) (lf 117658348617879)) (lf 136902151184537) (lf 52233044189211) (lf 25233924152)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (lf 9445602264933327044768) (lf 52232909938719) (lf 141304358772929)) (node (lf 15503581351) (lf 8560262138234951729288) (lf 59930430971973) (lf 3178789)) (node (lf 4228243495) (lf 123159329751244) (lf 61030076801099) (lf 3473749)))) (node (node (node (node (lf 368669) (lf 3408225) (lf 368669) (lf 368669)) (lf 97318524526761) (lf 120960776315028) (lf 68726792429613)) (node (node (lf 7969822190145161576596) (lf 123155503644696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362575901) (lf 51133398294605) (lf 8255266907)) (node (node (lf 53330676293657) (lf 125358956118106) (lf 53330676293657) (lf 53330676293657)) (lf 125907840344261) (lf 140202699612319) (lf 3449251)) (node (lf 128105521225897) (lf 6241787981) (lf 13208364209916567371814) (lf 3309873))) (node (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (lf 12819308711) (lf 999917878962077846) (lf 1957999)) (node (node (lf 6241361947) (lf 128654135607336) (lf 6241361947) (lf 6241361947)) (lf 69823350956079) (lf 139103322218715) (lf 140754468831420)) (node (node (lf 2885984291) (lf 1867876) (lf 2885984291) (lf 2885984291)) (lf 127008023060679) (lf 1585320401457250336) (lf 3211535)) (node (lf 3020251173) (lf 5436465227) (lf 66527500755017) (lf 3506497))) (node (node (node (lf 10470228117) (lf 3506547) (lf 10470228117) (lf 10470228117)) (lf 66524816023593) (lf 119311307448473) (lf 1144045712696983758)) (node (node (lf 14832345237) (lf 139650862661696) (lf 14832345237) (lf 14832345237)) (lf 11806208974138999439392) (lf 1826911) (lf 141304358756543)) (node (node (lf 11544101029) (lf 138555109113976) (lf 11544101029) (lf 11544101029)) (lf 128106595147973) (lf 7181475939) (lf 3424537)) (node (lf 15906250925) (lf 14966972615) (lf 128108474212521) (lf 3195211))) (node (node (node (lf 31338296188951) (lf 3473789) (lf 31338296188951) (lf 31338296188951)) (lf 4093992987) (lf 104575551798932480008470554) (lf 141303956185273)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 1663175) (lf 69825364418591) (lf 141303956119745)) (node (lf 31338833174565) (lf 58829979623499) (lf 13134550210374361710628) (lf 3211559)) (node (lf 11879702695) (lf 5704933395) (lf 109412288176133265261609002) (lf 3408215)))) (node (node (node (node (lf 1417373) (lf 3195235) (lf 1417373) (lf 1417373)) (lf 97318457409704) (lf 1761367) (lf 139104127639781)) (node (node (lf 1269787) (lf 1245208) (lf 1269787) (lf 1269787)) (lf 8389107757) (lf 53332555767885) (lf 68727732019261)) (node (node (lf 106113677910173) (lf 136354072559706) (lf 106113677910173) (lf 106113677910173)) (lf 1630279) (lf 8265145767599913156766) (lf 3383707)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 131407277777063) (lf 3473717))) (node (node (node (lf 5570256915) (lf 3391851) (lf 5570256915) (lf 5570256915)) (lf 1564823) (lf 136903762043093) (lf 69826438324271)) (node (node (lf 4093878293) (lf 139649252048936) (lf 4093878293) (lf 4093878293)) (lf 12953575599) (lf 121510733455517) (lf 1153060608667254972)) (node (node (lf 6644129827) (lf 128658296356966) (lf 6644129827) (lf 6644129827)) (lf 127008023109831) (lf 141302345490649) (lf 3326223)) (node (lf 4094042157) (lf 5302214727) (lf 66527500738601) (lf 3195205))) (node (node (node (lf 47830836387863) (lf 3408249) (lf 47830836387863) (lf 47830836387863)) (lf 12953526441) (lf 136904298930329) (lf 1144045712428351662)) (node (node (lf 2214846491) (lf 123158724870216) (lf 2214846491) (lf 2214846491)) (lf 106115557171361) (lf 53332690034719) (lf 140754602934462)) (node (lf 25841275035683) (lf 128107132035269) (lf 7181459491) (lf 3244315)) (node (lf 8707709976289488486564) (lf 1712209) (lf 1049465172316979368) (lf 3178833))) (node (node (node (lf 10330428896601853558792) (lf 3383707) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1414197357364723738) (lf 122610379350219) (lf 140754200363192)) (node (node (lf 14966579355) (lf 138552693194836) (lf 14966579355) (lf 14966579355)) (lf 55530505183301) (lf 123710025195727) (lf 1157564758855778496)) (node (lf 57728185999397) (lf 14698520779) (lf 129757943210180) (lf 3424553)) (node (lf 12819226795) (lf 12470404365078758055954) (lf 130857723322570) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p2302540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172c2bf47398e7200aa4b6c96d0cd527c64f8866a969f00ac39d8849169b1d44031487d939621f25a5c6e91549206e40e881a8d57288c3554b498afe167417c4b478cc610925a2cb3d0a652d0e3478b41851e1a9a59fc68f14612cf653b88149677197c2ff4b39950a1a9a59bc6a3166b2a143644b3385322cc629986a7165f288440b4b2d84d2026a595c55b0b292c9e0218b26965301ac5514b2785f61062592c14f13792c8e0a78576964318242b949d193a200aa58fc4490d052c7608b85329637013c1174b19910620e64318838962f053c11589f7137d2c56035826101352c4e0278ac90ce12c46035809a961f09643374a89863e2a22586c2c30db92c2e3fb887310a126661f983250602108c4cc840694a7096408b866f0a66294c430471b845e1e8438d87f1160529e653c8b02961329dc42e471f81361c7c02d87f508492c1e1f98406960b099c55b4a9f8b7a2a7c4df4b0387e61022580c85f0ce12bfe54f857495fb26b42ba49698cce25a43384afb896e1ae257cc5af06d92bde15a8a148f732224169871d8e3a1ee257ac6390b292bce27186c895e32994354496b92d620b2577c5b10cd52bb62d7866a95d718e42cb4ae985fe15ca573c4d709052b96345860b0d492b8e1fb898495c3155c30683030ae52b7e31b85a495bb000c3bb870790da1c1a56dc1151317262c0154779838606f416b470d80561ce4386877902c90dee2fd85f707260dea56cc04b045928ce0278a3295af1c7c42e866a95ab0934141822a8e531ca400e4ad384a619ba568c299049a2b1c353496d92da2182567c3f3159b013c20449898b7a0c042b947058e0a2622565c32508452b264338a0508112b1e43a87178e2e21843374ac585860bba561c04f04592b064b6882c957f0c042b9882f080d2af601586450e7a20444254abb834a06a423c8475014202941bb89848fab27dc2ba42ab90d61f52154c2ab003e0aa255cc25f156f05b40cf4a09854a2822558cab1156b132431486b4956328ac5584ab38252132c2a64ab18d6a1adc2658a08954f2a9c49b4aaf955618a43158995004a2ab615286b895571ad435b82a313292aa6127800701052a9e47385c1117126562618994954b0b0c36f4a7f84d604ac04d479b94fe1e6a551c441086926ae4d58670954309343374a9f935a19aa54ec85f0cd52a6e4418a99948a19aa3e8c84d0fa12a5e432866a952b18242bf4a9389b214ca548c4c506321072547c9f910bd2a360ec8024951709a43404a898e3e1fd42114a87848e19fa542c9f310dd2a0e226868295031c7c43e8a5c94ff21cc3be4a7d89c6297453dc9d508451fe643187f894f326642114a7790fe1fd253ac9c1105129ce192859494971d2c435876687770eec5254a7184360b9a39fc8130e2700ac389873e94df0a3c13d4a6d8fd621cc40b4a6b8c821b223bfc8630efd29a618c857e94cf25ac3ce4a6592d61fb2531c5550b2929862aa859894bf05b42d34a5d89c61b3252dc51914b3194c36d4a57866e169252ac2030065294e38b881894a329243d94a4f89ce293629b8a4b877a1b22524c8730f35291e27e8432905721cc4154759903a1d62522c71710c11d6e435875a9487218443187b494831b341e386ca947f141c36f4a3d8056029c39b875d90da1d7251dc4550d0528e64fa86cc946f108c1e286c8946b0c6c0124a3387e6102a518c2890d4d1e063cf81870e331c643c04a2f8cce1e6443f884e945b143c1c4848a945718ac0124a298b9e289e136867e944b1a9c511c85f144321cc4384a1f8dee19f250ec9f30f31286e21f8682943310fc3404a17889219f250ac4dd0d99284e28384329423144c21c4a0f8e2a08aa506c4b309091e8e38e87a28e2b1e6c38a8a0b90be19ba504c2a30049281e2058a058e361fc2501c6f30d012806205882f905e21343f749ff845e27f63f889fb903a1e824fcc8730fd527de4d2879e93eb21744f9c87f10f927c62ca89ef938221724f6c511087127ae24986a693d321f438f885d0cdd279e42d877893cb1bcc4f1c2630cfd278613c87a78e3e1e9a4efc6e90d6927761318680939b0cdc4e649db8b8e19f23e9c71b0fa5276630f86b693af115433e49d58ff2218c44149d3866e16a24e8c7390f93216c3e449cf8ab6199a275c3f909d60c9c21149cd887a10d24e5c71f10ba19c24e4c671138f26ac3cd49c5851e08aa4e1c799138321fc41a49bf860215da4dec5550ae926ee375845f0d0126be1d189ae937310fc21949b787b226c24dac65507b200ca4d9c5570c1617d24d8c207006526be1d286b4935b20ac4d5c87310bd20ee426883a92e325c400149a9808610224d3c22b028616124d2c719105d268e1808406933326643fa49a1864a237a4cfc517133b1454019499b8e2a1fac20449998e3e1fa24cbc5850afe17540ab4983800605444c14995898200924c9c3a50049264637286de931f19444c6c64f0065262e39b8709803a1c2439549898e06000a4c3c38b0c0926160018983803a1c0c435872893031cd443587de92ff189c312802492fb0e244bdc515090525e614c86a492ef0cdc2184975865a25ce1c282f892e300ac383886d0e6d25be39b802a92db1a8c4b5c71710e925a6427887f10b9259e17a85fe92cb099404d496380d610d24b0c16d0b51257e4a889370b6225024aec0c90049) (ReplayFast.packedGroup 6 0x30a64b787d706f93096337885f149221744f986cd05760af4433881b14ee219438c85bf029e08ac140828d05160bac1748109041606140ae824500b6309447888ef184f0fe42124c259846245448283f50849308e2998a4f093e262a60fcc1f1843093412888a6983f19bc42f885d149220044f986cd056a230c45388c91196231446383f3029e08ac2478c1d84ea11e2411c2831045306e60d8c1d122a13b44824c1d89ba138c4814c1b9262244c26c8922983306b43014c17925a124c48f4c158a32304e28d803298230f341eb837084b7096c003818a981f24f42df88be981b03e409743d380620f4c605c60703a206ba575c55b15d5302645b8929113a233c08b825505a53016602894f0c1624f2603c0ff015530164a78bff1279300e5c28c018c1615ca5ffc5570ae52ff64a4860b126d2fc64268872972714741ed8523005a040c32f859d08692dfe1ed865f0a4300b4292451d8a4200bc28e4ab1820601ba51dc30b06d525762d78a3b154d21fe055848890e70c4c1c5841b0bfe0744244862112b921b6347886290d7106406b8414909b12ec4264863851e1a9242dc21f03ae072c300485985ea0c3c42a4857804202aa42ac5ff03a218d2429c14f1389213e1348898909b11fc25f81d10049212641c87f90b760c9421184290cca016c2cc815d0489209e22a88258b9a1a0a411c249029e08aa410c38b05f1207e2e9868283a317fc0e88606903b045c12a82d6902307340ab48078b6a2dfa3d8c6f5156107d60fa8bf0803b1ec400e40038f62000a3a9c7b10ea51c9e3d8872680572044015476390921d8a397c8490e5d1c4642487108e1f212438747db90921f6a3cac8490f291d0642d87408e17216c385477190b61dc23a7c85b0e9d1d1e42d87468e4b216c392456190da15823ebc86d0fad1e1643687848e8b21b43a2473b90d61cea3c1c86b0f051dd643587748e9721ac3a5478d90c61e32401c8731725200643988028f5321cc3d4478b90fe1e2a3ddc87f100107263dd81c88f5f1eec3d74041903a01023fec81d100d1f9e40e87fc8e6721343994141909a0502333c8590ccd1f9642b86668f1b214c333478b909e199a3b6c8550ccd158640f85608ecb209c2b04763904615823a0c8210ac11cf6412856087ff1f9c1ff473b8fca0ffa0e4c78d03911cce3c581c882831db40a040f38eca03ca062c763018901063a0804080571cf4015472f8e7600aa00ec73300391cb6396801c8e231cbc00e40038e22000a387c70f00051c2e385800295771a6455d4b178b822c5a53ac55514e92afe2d98abe97f719bc4964b1384a62c4a4f7c55513dd2f261388bc8944f17545134bc184e22f02592c5b516492ace37a8ab297f31a244bc4bf78d121b2a4d9c68b13652fd62e98b1e97e707340ad476f8baa1a0a381c5550aba000c0a9870310d61dba5f8c1cb04412fbe08b824b05a52fb6007809a939f0cfc2d6485190e621444e74beb8712192c2ff43dd87120f72421c84d108521c6438866e97d3034c2684be7801e02725f2c15503411e76431879c97b70fe453d483f90e620fa39bc0c705d51cae3448bdd0c7a00ac39b886d0e562f6c3098611003921c6438885e97c70fe44774be1808a01f239ac73500552186192886096570c945954bdf86120d525eec4a705421a9a5edc6a50d460a8414f84a500392f6627486cc97af012c150822c97ab03041164731803a20443984bd389da0fe42114bd18cca15ca5e7c49311e12f3651087f697971a2435247078e0e000a3e0c85b0f811efe43687be979317642308686978f0c7c2144bc5819201625e1c00f01252f06007846101352efe34684930d4521c643988710d492ef623086828feb1fd43354bbb874a18ca5dcc5d908921a125dbc6390d9126061f2898100552d5e26e8b56976b135c3644bb38bb21a0a5d8c30d0afd2ebe28886e290c321842ca4bad8baa19fa1c3c38705f12d1e1fc88f090c3199421347f590ba21fc3fa886110c6220c5a386c897570c5c2bf462f80b60912316c62d004618ba3e2c86b0f892ea6010801f0c612e9e25e86b9174b121424181dd1747032c4d780249743040408289b8973f16dc192866b161210a25b4c8751032129c5b486a6973b13dc3664b9b899e133401244c98992132c0124a53891e13745294b9989c214dc1dc8422972f008401182a693df16c433689ef0b312e5614488ce957f155455f4b9390a2199a5c8c3450a5d237618088dc971f0b2436e4b8d87ea268a5c5c43f082d2dfe0a78b7f16492e2628d8b8785961b7a5c2c5550aae24fa5c1c0cb09111cd643587349703099c33f4b7f93ee08aa5bec91f08aa237253ac59514ea15ca585c6671616108a56bcad70fe920be203882f0aed2dee37286da96f31a2c30586a296ef1a245794b758d121a8a5b9c15d0b311fb643187ec96e3192436d482d90c620b25b7c7fd103a221c364475790c61d5a5b3cb6711092db63768680964715542da8b228f9f218c3e74b6b887a25da5b4c0bb0a652d9e41d859496cb1a443654b638d1225b25b0c6370c012d7e13582e696bb045c29c4b578d262d5a5adc3251397108c2ca883b0ff520d64e5883496b327d4364487d90fa1b325abca9b0d912c6658c86c896ab171c2d349fb8cd62a3c20347f18fe227ec11649ab856a1b2a3f5c9ab0fd52d4e2ab857496a3)) (q (ReplayFast.packedGroup 6 0xfcc62688bd16f6311c3f28a051889311e2aa8557116a192445b4c4587e61024203804f0602222c4548c2588c22a2a607c3f311bb24bc4588b7b0e66199c3d1882305862322399c5550aae30921c8cc1b150e0e4460786cd110622043f687f9148a1ccc46e8c45188e0fe42118425189222ac3e288fc98932004247840908ea101c01a83011895311e48787c51159311649c87c511652376457891f0f8b09443374733916224b41288bfa8723306c5438391120223d445588f111de23fc366814f143a0fe44418881118620b43fc878d100215542ac855711f23164246871b88f211d4052870b0fb231742114391950e306c1c88907122622b448189050d9a053c1fa848f188e22021dfc26f0d010e4654383f30722248c48a8917115e2484366814f143a220c4408c41118e1fb43c68247049e155c44a891b18b21a04246846111ba101a1c8c3f3077e249449e848f0d9a220c44088870fda1fe43c688011036101c581842308ea14bc1c8834500921f121dfc3bf0d9a24c462688be877f0fcc44188810fda1fe43c6880108461c6c2478475077e312238dc92f1162053c622438d8e361b7c1c642ab8142028c40b852f0a6604241c783b702321d9c3b482eb05de0aac39a87090502082c1be81a70c1e1cca62fc2690cfd0e36543838c9897200c2aa855918952a1e34a869b12450e3660d838d120223d445588ef11fe28740a788c311e20fe4543882b1002200c2aa85590aae23e462c848d08f211d405180a50e0e1c2c3ec8c5d08461f9c44386cd0d920aec1e0896e98bb0efc625837d0b820bfc1c9857898b31ad435c8be9854a25fa543c8f107f22fa21c6cc1b071a22cc492893d120e245c24783f9150e27e44008803080e2c0c23c8475009e0124051839118ba108c62c87c5877e1ef618387bd0f8a1c142ae832a98bb1f9c53b8887102a1b3462dc2bb056a307262cc423084a0efc1a2852f102a27cc3668c5785762d3a543c3f9091e1df43fb88171102109429986cd00b6042407082bb056a232c60e826305de093c03a867f048a082c2d7815d03110e3660d891d07ea0e3445888bf091e315c4fc8803080e1554180856d116a22a462085cd150d315e45888ad091e0fd43fb88171102109429986cd00b6042407082bb056a3074453826300e20bbc33f8681048a11940fb85cd02e131564018880871b053c1fa8c1b071a3134498892f143a23246228be98fee108c18f826318a2282435c8be905d531464d782f9075e0eb435a4c45905627e452488030aaa15644938c51048e19fc2d785cd11be0c046224c538c121ad2628c22f04560144024828105161c2c35c872d091a30e2626c3f5091e31343fb8817084610942978533077203846288249049e292c23c88050fda31243c64a4b81c2028405281191496018a628c3b9029e0fd4628855918921fa43f987bb0f4611e423a822b014202941c78c3a989315642aa840716060c040248c4898a3053c1fa878d0fca199c4028a050f4611e423a8b03104608ac050838f009e0a2c627c1190e221daa626c48f07ea27e452488011006101c581882308f211d42aa85590aae0c041818051009e01240518c4b084629dc40a852f0a660edc3edc11906fa1f6c3b54c4b877e312619580030f950e360a783f5122624444828a1d091e2314623881711021b3415e82bb04c63074127838c988f27e44018c41080e155412383011212236c2e6867e988b15e42038c438c12123435a4c4193f22924401822f04561564028804905161c143948c3f893e30e618184068e371b7c38d4c3391e623c426c88ee985b15542ab8c1f09b2309649386491251307e485864912111c6e60d8c0f0d2a307c47e892d117624e448f8957121e123c1fa8a1d0e36220c44088870fda1e34400881b18722c0a38dca1d11a6123c0a78c33048e0984450804f0e35307e60786951836307c1678c25048e0984337885f10ba219c53b89f310361b3415e82bb187e22c445988ab115a22bc1fc8c2c987f1b2452489f9187e23d447888ef1122053c1fc8423045e200c1e28045185530fe61e804f045e053c4928907122e123c5814c3d912e307444a4c0f9836256449e8931117e244c60789011246053c1fc866b0d36123c128885f13f627e4524880110060c0c204822b08f2156401b80b518770a2c4c24c258d2a309447e892d117624e448f8957121e123c1fa8a1d11a630cc4418881110e1fb43c688011036102461cc55908f214cc01b80b5009e30de38280a3186b1d9c08c4c33943a0fd4247814f0d9a1b2415e82bb071a093c60e8819102e1fb43fc878d10021024211855908f200dc1e28970983b0fd4247852f0a660eec397876b023202cc05c847908121fb4402438d8d9a0e3440c88170f3a200460e822a871b1b3415d82bd0a5e14cc1dd810912de0bac3eb8281141208ac1c687990f761e2c23a855706f9287615a8823143a1b32612c695184930c63ae896e984b3094617c251117130b6247885f10ce27e440088031036102423c84750ab214bc01b83b712e1309660f866f10be21744fc8a7713e61b3436482bd0576309445888b3115622b445783f90846123c2128803078a102401a8c2b8ab225c2612c66f10ba27cc36682bb057a1b24433881b14ee217c4008c2511ea2494483891707f2108c247880308ea0f1429785ef071e) (ReplayFast.packedGroup 6 0xe3612886cd056a0aec15e86c90cca19bc42e886714ee206c21184250b220f146168739028a0e343a04c5d950e317445d88af07f22c2c401831f10be220433586c90b5e163c31b85a5116931765438a811006307e1fc891c9503217c38dc7c512a105060a08936871b1c2c2f78c1e828314741c6840118362a1c0a0871b124224bc4ab8911117a256c1fc87c5029e2874637471b98362a1c38d890f122622b412885bf0f8a053c50e885f10ba23144158a4913e60e4411586cd0d92242c146828b057a0aec2ab863d0ffb15d44b7860d0e111c6e60d8a870e362a043fe8923115e247c0a78a1d04a216fc3e288c710be21741c8882b149227cc48d8c458aea08ac36686c90c7a1834307828d18770af415d898a8ffb0fe43c5885d0ffa25643e288be8ffb0fe440188810f16217436486370ffa22ec577866b161622d42d7831f0b491ff6200814f07f2200c44086cd056a1f943fe87e70f161e6440a8c3b16152a0638d8c1b150e155c6228a81115e246c1c88a1d118d31164ac88bf188a208c4e38aa09503155c62e88bb116e0e4461088a70cde0ad4540885c98bb1994200814f143a317446982510cde31be42f885d10ce29244008a7713e6206c2118425185a1b3262ec55718d6094433789f518b931ae1c8894a98bb28740a785570cca10041c886cd12960944337885f10ba219c524880114ee206c2118c3b985a109238dcc1b150e24c44588915125a28741fc8251119219bc1c8885f1252155c40141419836050448642ab80e614ca0a0c1411239057e340826304d222320a0c3f9150e24ac15582af028222f44ad814f143a297446a88830f3a1fe43c684250ab21c6c24a8491187631944514141855e0fe462e878b0fca200c3b68829102a1e643f387fd1102109436688bf029e208c6228c6b091a2e6c23a853308f22aec0da837906ee038405080a50e121cb4385896f02be0502635c82311ae053c63288a5049e08ac14082630d7e19fc30485af0ae931766358c5d117d31ae2ab8559055e31ac622882304920a0c3cc8a490f4e1ecc13d827905a2029410782110f0f1c2c3c381aa98d7053c2ac82af07f2287452e88830e361e743fc84950922109461d8c6b111a31b622c8a8a98d7155c632873298d302944c242ab855622e262ec4010ab2155c45b8391114e0ad41418a5d11062204444879d0f521c7413d8bef01420294445870508b21d0c3408053048e08b2155c3f9150e053c1558c5d18d2256c52e88830e361e32634c3f918d21e2c3f288030f1a20543cc87fd11021eac29988230d9a042446b8c45157609e4140826305d531a60a783f90aae31a4267871b0d9a31144a78b9b104625fc3cc86b70f76073c23a83750c091c6e2ab85590aaa0fe44418881105a1fe4400871a98bb0fe4635878b100620a43cc88810d9a3172635c491092a12340a783f90ab231a44ad8a5d143a220c46a8c650f3a1fe445184251877093c02e8c3b045531a64aa8559029e0fe452e888311021e743fc87a9084a1ae41408231045609ec01a824f0146319e383874d00c5319622c83be8e670e4444e42ab829e0fe42008a870e661e2c3f288030eda2c2c41488150f321f9c3fe88811046109461688d70556317662e895a8557208c0a783f908f211d42998275046208ac03982470555317641188d7029e123462e4c618e8e1cb262ec2630cfe16bc6298574985b03b415d86c9078a1cbc39a87490ed630cc23c8533014230b2619c49509221ca41458231045600d412780528e67254c2ac814f07f2100454387331492200461984790142029413a82310456093c625c0530e0a1d0a622c94f0722235a619c48d1046155c0a78c330d720a041158247049e1a0422c888c98670e444a44c2d84ea0464127822a983f00ec23e47338aae15642aa83f9150e1fdc40b88810846109407687330a5e0ee460f894f0722235c41182b10f3225bc3dd8707007611e260fc2bb157a1b22399c3f90fee108c5438732981f11544e8c5cd0cf9237615d86c9078a27441954733891a0c7c4aa8a1d11a21ae46288a088723316426784cd12fe282435b438d871a0abc1c88c0f186630b446e87330d3622bc48f814f183d1cce399891512060fcc630473387ea1ccc26c890f18ba22b246ecc4911b930b6492890709b2245a46ec8dd1222240c4828b7b07ea123c616878b0fd2312a46ec3f311ba13646224c0f981e312634d891c983f094450782831891303e6078c1f11ea24e44598925120e245c631c25107e6123c337885f10ba219c4fc880314ee313640d8423188f1ef42974c1f988e22ac47888ef11fa0fe4128866f10be200c60f86da988f311c48788ad12062414128814f07ea3132623c3f30e660fcc6238c61915e247c62ec14f04a231363378c4110bd311e1f9848f189a22ec623878b0fca205442e87e70ffa14cc5508ad3084a292e5258478988f313462386da8e6722c449682510cde217c40187330db5303e60789368f7b0ee4204840700920d141ca87bc981f303c45588f111de23fc1fc8b7b183e1e2c3cc88230586230a60fc5550aae23dc32488f8981f303c4888903120a2dec1fa848f18961fa43c585550aae307a625c409080e013c1808893184a236a607c3f3181e3116457892116f631143c587991046312616188c6988b15542ab89190c92246a607cc0f091e))) (q (q (ReplayFast.packedGroup 6 0x53c2df866d10be20ac52488030aea08ac11780390c1a183c146873b0e510ffe54383ff0bce16bc2df85b9193624ca2f3c43d04a219b442f89370aae053c59343ff87fe16fc2e188e087ff0944200841f0cda217c42e8a4913e61b3436482bd057618f42f389170aae053c397878b045e00e41ff45e784a219b442f8a49100220ac49b82510aae053c2ba822b0c12179c14082750d7e123423d4b27905629242bb8b27045d16862d0892a994b1104651c06b086516862d0895518d7137448e4bfb82c605844b845a18b4225525acc441082916862d0892a8e372d6433645a197f605044a98a870b421c6c4418881110e22243ce8839148a1ea440d871d194a22ec48f8c6b11a60ad41418ca304920b440bd822a98d731ac63d8cad195223a2656c319087a1054655c4cd1736282431586b699530ff42ad86390b762bac2ca816302c20c8c3858c470e0a1ce415e827b051a0a2c3948ca789223282652c66b0b7222e238dc5890e35328e14182b511763024124894b05a208ac0ba8aea99430f8c2974c9f95aa32760bd82d08b43168464cc883148a326264dcb6b139a295c1ed81030a4532664a88c2f0cdd16862d08a870d9218dc38d833d0b4932462c1857f03b6055a2d0ca870b5e168415a8c73991e1b325efcc73118116862d08c6e95132a2420b45a1923a32442d78a87128217245ef8c8f0d9a0abc468806b04c210d42d08244992316bc5438441087a324415a82830d9a220c4448a450e3a19ac5f788a0992316bc5438c6f123a2f7e45c8bdf191f220c5228c878cd625425efc56308021b343648951057a0aec31e82510cd6239c44f896f0e6a217c4328867000e1efc52487d10eb2206c5ef83e3186614cc089870918c70a2c62ec14b045530ce3a284950a5a1c24040814b1865316e0c58189026a059a5efc52f09222f7a5fdc14112a62fec4aa8c4d923a13744954c098c3e30245cd86b4988f0ff4051897097f7255421f867d0b8e2a1c38d88830f3a2fec5cd8c098c561adc0ec83130b092fee21f8681048e19f45c58a89882a010c2bd822d05021afa38dc6cd0d920ad462e4141950e306c0a085630e362a2447f8921125e244445e895b07e6123c56f86cd057a0aec15a88d517f6255c128866f10be219c4fc881b0812013c60e4bfb991e278a56fc3f31106221c3f687f9189a1e32544c56318362a1c6048a8912b224c445f89131202318c4914a899812306c5438a8911de243c4568903120a0fd424782510cde217c42e886713f220044f9881b081211e4366804f0146316a544ca871836302464c8c97188e0fe454488b1125a24a41288c7b17f62b7c4934c4791e222bc48f891b07e6094463d866f12322b7e42e8a7713e6108c364831f15bd2a262b18a8707f2311c3668a89057a0aec15a858918f6321c45b894b193a123c2dc8c90988f0fe444188870fda1fe4522878d1036108c64d866f04a2311c4554c9d916e1f144a54a8987f22a1c4a089510d9218dc45c82510cde1694544885c9933247449585af0ac632641fc8883110e1fb43fc8a450f1a206c211866b193723f4623c48f188d32661fc85af0d9a0af415d82b511f6123c4a8866b1923219c589881b1839322630f85ff0d6a1adc4d78c94981330244aa48058f56201455d82789813243460d8a8719223022643c8f111ee23e41fc8c7a9813325c60d8a87123a0fe460488f3125219fc1238c8711061fb43ce87f90f1a10942af8269112e013c02e8b03045a1c1424d849705161ca2643c6cd056a278c4644c09992e306c54383f9191231ec64388e513c619f44678461056a0a0c52e8c831811325e30f86b50d6e15fc1d68c9581b21342643c3f9064a321c2114c8987f2158c60d8a87192a32244e8846119321fdc3f389f9110e1b3415a89e3192d32662b18c890cfe091c1fc8423084a0c7c3a086370d92220c44487ed0f3a1e3438e89e3192e0ad414182d3045608b45f7810f027200d46334c97911a32344614c8987f2324c6448a7a992b19f433f826908c9322647b848f1912324e36682b513c62332648c91d1256323e1fc85d318e2321c6458422990f1fdc3f389f9110e1b3415a8c8711f63236027848f0811322e19288e69913220c44387ed0f1a206c6234c878fce29dc44388150d9a0af415d8c1d11f531c62e389408e37050438d8c7112a5321652e8bef19071c744444c7192aa31c44954c8184de1a1a638cc1b121a2a1c638891c98ff08b413d8bef05a602cc01b80df014e014c3a3875e98e30fe46388c7f114e0ad41418a5d1106220444487f90f1a1ea438e842504f209ec5f7813f014602946334c7f872222dc63d88b518fb171c4f14c7b8ab618e463cc80311021b22638c3f9080231c415a824905062974441888111121e743fc87a90e3a08ac116842504f62fbc0a280350142312a638cc6f18e2171c33f8c7784c62342638cc7118eb156c4a04c7387222392638c3f91616200c18f88810d9218dc3a08c5d98ba31be4a4839111a1317631c89408e83171c2d2471b880205042b18c1b150e1c6c490892f12ae244445e895b07f20944337885f10ba2924400880313e60e3238dc955121a22e460d8c5d0e82220c522871a95030c4c17c4741950e2a044008a490ac6254448e86cd056a0aec15e86c90cca10041c688c9072224a42af85ef0c7a11f439c80a50e15) (ReplayFast.packedGroup 6 0x130c5564cd7856a2342618c8830f3a32ec2368c3111a1332645c86c911062204444882d0f3a1c746318cc9057a32f466b822b045e0a0402786b90d6e123430488d1164e2b7c66ccaaf11320efc4834b27809e3344593857499af0af43648ccb199b222438e8cbd11a1332623688b90d92220c44087a919921e7465d8cd7199608ac11782810d721adc2468ccc99af11b43648cd5910622043d48cc911a1334e446844d02bd333666685af13c533462b185b5154e227c4a08ccf88c22742666c04f0c12221c40d8883105a32a42bc8303189e14ca665c14f195133263ce8cbb056a0a0c115822d04f60514663c049014e3316385875e9987013c5f78a51045933062268433086201a405581b785ee122a014c8890e3a22043d488830f3a0a0c15a846d045632f40db8028997f0fcc2124cbd8506043c16941b7851605440db88b304f22abc15a88a68053220c3ce8cbb11121c7444087a9056a0a0c61882d104f608b40148795806e029c3b08795042532ee1468051045930c6444871d11021ea4441879d056a0a0c13d8279045a0b4401b80a703c630c22fdc22d016a09ea1c9c5f7072617ea65cc75d0f0a06ac13e8037014d32de3118584996b001c1aa4bdf829e1554592864317bd1ff62ab863f0ff932c6128895099532abc49b49c9829e16fc4e4822a993b053c2bc4c45854a31145044c89828232244a94c7f91121c7444087a911061e7415a828318fd12c62998537072e007440684b099132e9c47d4a3d83da28f25d2c6b9174a1ad263bc97f0d6d30de17a841a974f12f435c86b503ba2e9c61b80d5004a31164d78c3d980e122261bc1dd097a106c1d7802505ea2e0a564cac90cdd0ede2af870712de096e15d863f0d950506495814112a9072617984388283096c0a08a871172072463583b69867128c24f8708983b094463143b79172094447d866f10ba219c4f9881b076e24724ffc22f134719942028576876f1b3415a82bb057a17ac60e41c992a62a1c0e48c6b076d245e0a2814b15c50ede48e8a870d9218dc36682b505760af415783b711fa234c1fa848f0bd622840358261048a213c2258c1d11d2206440b87ed0f1a20042038475060217bc49c8c891295213e21a8433067a0ce4291802d02e10ede54386c90c6e1b3415a82bb057a23ec1fa848f076e17ac0af844d113230f46448819102e22743c688010bde11d22f5c48f07ea093c0278acd0fd21fcc3dd87a308f209d411643b7829e0edc2268449041e30f4447881906021fb4203420f849e083a1dbc681048e057c107c04f13fe2b320e4c8871036220440088830fda083c47e891f07ea123c26e878d159a11e423a80a1014a028c1ba83b7127207244a58c890c3e1adc30281cf041b08040d741c9910220044448abb0abe0ddc1bc85eb0e0e1c14394896f0516052c10681c8876f28742ab85590e0e000c3b487dd023214d41c783b706f9083e635820f12391e1e1fb8704877f11341df420f91061fb448b884f041e23ec1fa848f159a057c226889e841f222438e88810f52220c3ce82b50506092413d822b04f20b4405281450296083c3c3484f91061fb442789a30892220c3f68881110e206c4008c3307ea123c3c68479159a14cc2af80a1014a30da619c8f5118623646228c7b18653116443881b11021ea44418839195230ce63e88f6934719f434089a307ea123c63d8acd186609bc44c85c7113530ce46585c71199268e13188c2909f222438e888110021ea444188390f3a0ad4141824917de09e4168822b02f605d4575884f089a22441fa848f1575213e33e868118e2213a48bc8830fda245c123824f0d0211342248891111e0fd424789a2922f053c441879d110208ac1408c331006245c1fa85af0b8219f422488d89867220447d8b278cca310248bc883105a32bc2ba487d80d6025a399c44d1515096e12d892a8b430ff438543ff856a095c43e42778bf209dc23d425b92aa16840a08a8707fe311463b825104b624ec48b893509ba0e4446582b505061b3444188890f3a291438e822b193a19b212dc2510b7e19b442f8a491046096c26e892112360e44463425b829e09442df866d10be2924115882310ce206c3ac885d13e6219438c86cd055e0af415d82750e66248446a825b164d2f7e2bb896f073a1c2212dc25104560a042008441087a228c475800704b6082c1768109149e14dc299896f0e6a0f8c6194b27949208bc0218801082e2c9c246866508f11cce0a78251149208ac140822f0b7e107c6588441087a2f7c65a8733000e096c022820b05da042452780810e721d3c0324cb5919e32ce35b86b9099e25fa658ca49045e010c415841905f615e4657c6090d6d32b61ce8c9b8c3600744234c77926e31dc26e8921123e246c21f86810722231c15a8823050629243d98bef04d2225263bc953150e28746374c4587fe25542d08141150e22f445988af116e13741c888a7056a0a0c36688831112291438e8bef1116110462288bb184219b42de85b10b5e22a464d88b4988b2a2c44543ff917225542d08141150e0ffc490893b09ba31142d785bf0e76255a622ca1d11aa31144ab843f13b931160a7855704a219b442f885d105629244f98c4487ff31ac1ff473b887e19f21ffc3ff126e2a1c50e89510bcf10fc63b868087ff100420f8a8704a20ffc26e89170aae)) (q (ReplayFast.packedGroup 6 0x33e635c86b5172e33de0ee863099eb01340414cf38d721adc3158994808f25bc619804719c22b22023c0470e0d33c63c58cef8ab21c1a676c4e3197d00a6014892a8167092414182b50d2a1e643d08a490f4e27cc50287b304f609e436586cd05a60b4407581ed078e02cc108873512de1c4c3b387290eba204c08d80a709f2013c1fd8b0319d30e6c20540298052254a670c3f70e0d337e01d80648a5b1e843ac8a050f3e1f444d2804f000e0c046638aa90a5a0d5266ec2fb0b05315e15e8c5699131134651457998622b520a0c66f10be29246318cbb10ce206c42e89f30d2a05146188579057a0aec3638b26805332240a0802919b71a544aa416182c2002c0c34cd9955a25fc5554cd7891a0bec4fd402980522552661c283198533561f9891299831fc45814029805222e2107c06b198100a6014820f196133466208439199b143c0194cc188960cdc21a4c41867e00ca611c301081500a6107846d00520b3c45c8cc112a219bc42f886510ba219c524871913e6206c65d8c63045e01240278c4119960af415d8b2709ce138c39a896f0e421d9c3c787291866046429c83e3001608540c1818b02ba2fec2d78aaf120e24cc4e988e0964f2c9c08c8c22999719bc42f8a49045e013c0248c631976219c40d885d13e6219438c87a90d961b3427484e71996060439a896f0e421d9c3c787290eba30cc08c80a70a7209fc1f1813b001608540c14ccb83d207b40f8818304fe061405385c30ebe1c940054cc980320f92663c3010b82101c33289be998311b40a7814502963304337885f10ba219c52489f3103632ec2bc8c310d8e0af415d8181077629ac31e852f093e245c398873d8e7a200a618c66f10ba27cc36684e709d21b2c42f8a4919761ea40a28c31029605140a7849f1866245c398896f100618fc321873c98631014387870b0ec21ce40538c3099832abc49c4c3183da09fa2bcc66f10ba27cc36486cb09d2139c15d81818e7225bc61984050e1500a6107846d005215e461884d709d2139c271818111a62314337885f19521b1c6208cd719813106524882b029e16fc4ff8c40998319bc42f8a4919761ea435b86b50502123413d8279080a28f2654c66f10be29246318cbb10ce206c36582bb0e6a1ce44b787670e5230cc202870b028a08bc027888d023201ac29c843307c6112c460440587ee01245644181841e00a461884d70506060466b89c912a10606141820f030232a4115418188da083c0148c3109d2139c27182b50af21b2c0a184d70d6a123415a8283198610143d188690cde06044504405856a0a0c661846d197608b40248181114219bc42f87a9080906060c08ca98f4621a4337895083030a0c15a846d197608b402481810f56101613d8a3d04f106060a787ed0f9e29143378939121e01ac21c8433063e112c4748181080e0bec2c24181922e10141f1834f03020d32618c46d0af23332593c7670ed21cd461987c3877614ba2bcc883148a15e433788d28af3220c3ce8cbb11121c7444087a9056a0a0c65e827b04f208ac1168137198d00a623688bb114e0ad414180290cde1b2c366885f09d2139c52487a9197608b413d8279009228f2107c8b9041e092412788d1155a15e426b84e3198115e645c87c3049e332c5558ca90af220a44188a7713e6281436682bd05762c9c1f984230f160f142c8855912de237438383010092102a593c90d077e227a3e1c24f048e2aac3e184d709c633640a78579105227cc36582af19bd1f0e1278aab0d92220c443882d10361f0c2bc8ca88f87093c124814f028a052c11487f90fda336458183f30846128c24f8c33084a102c394801d0ed21c143e18061060e04641a285368af318245568cd10af215d4180855712fe2e1447285cd13c5083e45c8c311992335459384d709c61b1c555820f0d720a0411587990f4e09ec04f8487135e2822107c48d1952158c3048aad1982013c107822f0cca1e7c4d28b250aea2a9c4868ce112812c9e6548aab0c122c9c35c828104561e7c4d28c5913c616bc2ba85790aae2e1418085cd11c92c9e45c8aab164e1b341578cdc964f18244418881105a1e74593822e99ab22e46188cc919d2135c27186c719b61eac3da8cd50d720a0413d8ceb813e121266ac4c311a20a0c66a4ce99172332466d88831999339e180857899c311244e84cdb8f3a08ac669c28311a133260a78ca91992053c66684d719a6335e49b862b132a2e92669c8d10d6e1ad426182810d8e138c26b8cd314921ecc66acbef1981334e35b86b509860a04116804f1983227c660890c999b335c3664cc9829e32a466482bd199933262368cd4986322e466484d709d2139c2718c3119b61b2c1578ce119a53376359826319b933960278ce38602103a669c6cb056a0aec462872f12de334c3a88ba5009e12344ca822f041e06d43d083f7140a1d64032840f00fa01fc08980070e12230418184491196174c33e4cdb91061e74115828311a232a4441879d04560a0435b86090d7220b4261822f009e33442ba855712fe2522618ccc909c6139c27484d71172053c0a2814b18621b2c1578cdb19c3098c5558cdf974a1acc66ec2e903ae265266dc6cb056a0aec46588c50e7225bc6198ba5132a18ac35b828119a6013c11687a1140a2b341fb870a986322e40a78cc909ce13a46548c30955b) (q (ReplayFast.packedGroup 6 0x23f22f3cca500d6144c28782450acb18040fe8032831322840b382b505760af4147887511062da453d8b430d4a1b2424684a50c6e1cac3848d191295059e26b84e3194a243a03ac56508da01d40b38079851e1e74116804517ae08ac0a2885318c61dfc33482bb057a179c43788790f4e27cc40d87250d9201e4684872904fa1e0c690873480f31b2415a82bb057a0a3c25287c30a6614bc015896f00f20f8c3bd8797107a062465c472585760af427389708bcf0a3c3ce822d008a2f5c5a18183894a34420b3c79d051e08b433482b508da060c43c881b02ce129c05c853309ae138c692859382be162e21f84591125059e0c18879103621bc4f987a70f3a318c15a82bb057a059c0c2c4e70f860eec2528c4f0a6d059e147879d04560514429822d18c61dfc397802b0e7225bc3a4876b0ef61e5c41e87250e1232e40298119094a00e429c878d07c6156c10a800b02cd060e147879d045605141168c63056a0aec15e8b4317ba1a942528d090e521c2438887830ed21d2408c805300721cd43c684e7027a09f43d687af10362224526413d8bda06aa03ac46d0f56206443a88830b8a1e7c3cc87a1134a1c643ac858b1686129414786a517ba11b42c986c914ee0a3c3528b43094a12345ee82bb057a11b43958561077629ac1e2853711f61b2431b82b505760af4147813d029607042f3890d085201d40c1818b02ba16bc2d38c92827b1ca4398872d0eb61dd43cb8845042a18640a7813d121a10a402e8075014e060c385813b04f904f621f873b082a16bc17d8185027a15da2b0c2bb057a1cbc4b787610ac1164e15d82bd09ce138c295872f12de1d843a88709037609f40538cdf17c1162e23685c50f3e1c643cc887516861294246828f0d4a2f7444187ab056a0aec15e8c571a2e29ec36485619686129414786a517ba0aec15e87090e56052c0dd8617038209f4053803f00021e2c2b0858b0b260612692c891191223ba2e2c8751a2915962b288750f3a21e440d886f13e61e9c52288390ff21dfc2e24d238632161a690c63d03551716147822d056a19bc46985c5094e2f5c05c88a10a6634761308cfe8b8b19bc47e828f04560514429822d18c611b42e2848d094a34722e2c2b505760af414787c30e5e00ac39c896f0ed61dec3cb883d0e1232e469085330a5e1b2408c807907c6062631c821502cf17140b381889a43135c271890f194a2284022870a8acb2d0c5ee848d094a15943ce87f9148a347268fc41711f9347663187110e920a3c11680430e120aec15e866f11fa25bc27384171a3601146884d1b91fa014c4508039006a1104212890e8acb11b468a87a310d21e7c38c879911061eac14786a5168612942468bdd05760af433788fd1a2e1b2431b872b1296159468cc61710e721cc49c456591061b2431b87ab0c120ad415d82bd08da1c443b08601034609f40538565007e1e2a68bc2bb057a0a3c26b84e712de1c240dd8ceb04f9345644187ab168612945ee82bb057a0a3c1158c631a120514384873104fa25bc3c484e703561cac3644d0b856a0aec15e8d0a9a270c6420a4d118456318c687c145130934361fd803b0849342e337885f1492318c384896f09ce29ea3bbc313082904f609e81668acb1c2439887110eee1e444b788450ec229ac05382150c3200040a7856502ce0612684cc63045a1c4401b8761014d29ee44188190ed229ec4b74d038e2a307262bc88310321d843ad872f0ece139c53dc3bb023214da03dc95500521a3c03d8a7b1255005e43a886f0f3a1e343d3827b04f204fc2f881ab002e052c053804904612fd6147872f0e6a1d845fa8b430d4a12a4255872913c3318c0dd89e10f312fd643a886f0f3a1e9c459827a94f712845a1886f13e61b3427384e90d960a3c3d3827903da09ec43a879d0fda11b4454872f12de1d8405380510462102409b8ce0946f014411848b3997608b402480a691530fdc024840880f700a43478d0300f624aa3d2c83b0ed91a162e686848ebb13d451b434b878a108a12ec4f514f629aa03dc2b505760af4236828f09422d0c43a886f10f21fb43ab879d0ff21e9c4f9881b18ae342445382630cd21f0c39a896f0e721e943ae874f04ba013c5668231081e2c0c1fb8ce1115a019409b814904fa22cc0538bf5022622a429c834b00f5342615a82bb057a08ac1168049009e222c4f98d09029233ea62bc2b511a233f412784a116860a3c44f886f13e621e440d87c310ea1fe43ce87ed105a0ad4684814f198e08c40248d0b09c60fcc62b84249a170efc0af846111b5342668484e307e614bc21187bd0f1534260af844d1219340e15a82bb057a0abc34e8d03116222ec45384a1168621d44378879148a27cc40d866f0cd62b4c123888b1a02135c27188ad00d610e4219844b11520cf42db88b49a07340c49682510cde341e128828f10be28845248b430d4a30741158cbb045a0e7c0a28d0580922612681c2b505760af4157869d09422d0c43a886f10f220e44f9881b19fa091c128824f11a6228467f8d018a661b242978109077a0bac177873503aa1d9c15680b1023133fe15784d709c61b1c487806b0866091421c844b02ba0c7c474833d128616ec2cd4cfd89422d0c43c881b10de27cc43a879d05760af4147822b045a05140248cfb92e21f0e27387c2988b12f435c8c451749) (ReplayFast.packedGroup 6 0x29241178145008d006e45c801b0f8323ec3e08950901301ac122816f19a21f6e19e8a108f831a5436682b505760af43ee87c102831f14433881b164d006e47d80290036050416786fe828311b44a880c584a21a540a08cca80370ad43ed80c500351f6e41c8a450f8a234c68e88a0818b138c3e088a1018a243a3e0c2510cde271c65d40c580a20a3426b806b0866112c00a80c5048e09843ed40c580d610e4058805901260424062809f036d006e40c87c1056a1f7446988a104c2006a3eec2511a05006e658801b0d2a342c63189c319fd1f0627187c112191f6e36382b509ce13a426b86951952234a3e0c2b50576139c27484d70e2e1cd43848767023214e41f1889f00d610cc22588e68e8b0a4435281bb04f11c5e15e82bb12dd1c561dd83c506a514d615a807882cf115c689415f90ea21bc3dd847908ea02941e08c2b0f1901e61448075822e0b4a014c95500ea00a4347869d00f2091c0af88b1115e124c26e8aa316860abc15e82bb056a21d44378879114e1fb43fc89f31036059c4558535117631b44458681087e14cc4568077184d14d645388b1115e137412382531a01059e26e824707ea2b34680415f80f201d4014868f04a2093c0af8715122a24b444b8c6d0a6a23cc366849902cd1c563478aa3123e225438a8535061220f20b3ca851685057e4958079049e0924128824700ea00a40af874502cd1c56636889482cf01e4123824904a2093c014807502be059c15d82bd055e1a3c34e8c1711a62d0c437887913e6206c680456f80d6213c122415f85760af4157868f0d3a057c1848b4310ea21bc43c87bb13e6206c2b784dd0d921c5468088c28e2b13743f682bd07ea1e3423a8479078217bc05084070a6614bc1ca87da8adf231c44a8d010a6b1ccc60d430989422f3a0afc2bb057a23f448f8c1707ea13745a1887510de21e43c687bb13e6206c23a84790d920f042f780a10e261cbc3ee876b06fa04641c7853480f301d4014828f0d1e01e445888af092613745518b43057a0aec15a887510de21e4453879d0ff229143dd89f3103608ac11686c90cde22ec131815f115631b4340888b087e14cc4568073184d057e1fa80490f1a11d409c856e80f324ac03a80290d1e01e4551891c80f3202420082bd05760ad438a866900f21e7c3d187d110f621b45a18bdd073e124c4638c6d04c6278c44a86810b5e10fc5be8903000e057c384872d0f820c2203cc8090e2a0ad415d82bd051e08ac116814500f2124c26e8b4310de21e44f9881b17322d0c43c881b10de27cc2e2c7c30a661cd405c8c3480f31714636807911291c5615a82bb057a0abc147869d0e2a124c5a1887510de21e43ce8a4513e6206c115822d028a19bc38b8b99808a33ea38bc8d309ba22841308d008e2b247c56387150e2e3452404c28f10122a8c47884a1168621bc3d389f304f21b2c3668a4103da13a45fa4aa38926137441ecb4310172a14366480999fa23ea2b7c3c112e10c865638b4280eb01d44aa430992de0f84190834f06a615bc184434f87c20c841a7479b81e213844b7407580ea24aa3b1c28f16861a941cf89e1095a02dc060827b0bf708b43ce87aa895b12b4388880a82bf052c63181c10f36062a03dc715045900fe1cf828f095a2024406880b0eb6007463181bb0c261e643d1827d10d2029c3368001007e16e43b1878a80eb01ec014807511720a3c34788fb0bf60944124824f02ce1b3444188810f3a1fe43d4827b04f22884147868f16862f74352848d094a06ec41e815f1732162a41ec8a10e5a1d1c0c48aa3121d1d7e2878593857e00ca0b3c4e30b26059c45045fb8ebe0a3c2fd475f88da0a3c41e887510de1e743d389f3045a09ec366803709d2029c3af874710e6014a41ec46d051e2d0c35284a513c220f436688831102221c3ab879d0f52206c116827b0e121c4401b8d090fc21d2401380e701be014c29b8081000e0f925ccc7110e5a1d24551cd0d00a608c40a2870a8bf72f7443a886f0f3a1e9c2fd4a4d97ba299c5eb487389ce13a4147883d10ea21bc3ce87a713e608b413d82790d96011451e483d89ce13a41478b430d4a12944f087090e6225bc422883d0d96220c440879d0f52342413d483d851e18fc0f682790c321eac3ce88528f073184029407580ea22e23bfc879103614ca3bac4a5194106262208774807b10a4211803d00c501d603d80290d1e01d40c488fb049e1d1615a815f08b2227a2f3c03507f610920c4c0290d1e01ec03a825111fa093c4508167056a234c12382bb057a0abc147869d03121e743e787f90bce21bc43c89f31036340424684a5094e1d1412888fd0efe053c1188043082d179e347824704a2093c47e81890ff21f3c3ce88a102ce0ad415d82bd051e2d0c5ee86a5091a12943c1881513e6179c3644783849e094445088fd0f061d1622b88e90ed21d143848d1b0f5b052c11847698ed225bc08c83e10a6d1e0e12888fd049e22843ba890f0efe053c30b82310e121c443b4896f0e92046402983fb17311dfe12888fd1272347c6898043082a23a411882fb02fe052c0be870906aa0f844b7477580d62a8c17984148bcf1a3c14786a50c122d0c252848d17ba23f40c487f90f3a22840b382bb057a0abc31b872b1296179c4878775029e185c11887090e2225bc3a483c500a600d4214477590e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0a4e1c3f3084522ce37988b30d2a23ec48e88d115ee13741fa848f056a0a0c4408a1d0f52200449b8279157611d40d1894906ea187c30248b388da270c6238883110222243d4871d116520962308824965b01ac2268b2c91671e7434a88fb11a20ad41418249197a08b4115827b006e051466288b2988f1a54468889f056a1b3452e84d7186b322448649c3849e270a616c5ff184f1ab42414a4f889225da4e1c8fb11a20ad4661458b8b16254c200801b00521bcc52789c311062204444879d0e3a1ea434a88d1056a0a0c12482d3045a08ac13d8115006e051462549c38052270c00d4af78d2a247457b88d0979f0ad43664a4f8052006c37989c311121c745eb88d0938730b434a8c6b0d99162e4a98c270052006c3798bcf08da100434a858b149e23422c5c4bd0d9a297426b858b138530c617a8414979f00a400d86f311a212f423684010d2a293c5e786cd0f5b027c26b848485170a2c3d64c278052309c00d4c2d856a1bcc4684c27856a309a615cb8b164e1212613c8d10de6254a13ac2750905006e00d80290d3a1be260bc7070e2d0c86250832097eb1614408860497c320442c04bdf9296155c49c4bd7856a2f561418bee94f70a0c64f401b9932006a527c695049231fa51ec883148a1f1200dc01b125501960038aa90102011403248b18c961934019401b92a200a400d86f88f83001c1a8451d8c7a1f021c6cb270911006e00d88b884eb03fc244401b803622c41c682750a3a247412886950d9a0ad415d82bd0f8a217c4338a451492206c5eb8d0b0922273629987c30ed704643a5c72f0ed5147634a86cd056a094415d82bd0f8a217c42e8867148a292453b881b17ae342c28e872f0ed604642f5c537072e14ca28ec6c9076a0f1452781190ece1d2c01e890d0a2628f213ac2510d2a1b3415d8ad30fba217c4328867149220043e8881b109e17ac48e851d0e2e1c24248852f071e11d423d8275188e0514115451d8a3a1b241da8a6b0a46040c32288e7139a2502322c5c3000e1c522f5c6950d9a2b4c433881b04a2217c524884f10ca1f4441587dd05760af436485eb0a26143c51e87170e12191447385c307c632d41cd852e8c8b12f421e8d130c8928f631b8a6b12820cf401985f982de16b22f5c4bd15a6219c40d885d14ee217c52482510d2a1b34364890d0bd60f1431e8a4f085201cc116822f0502053c4a4883d126d17ae48684bd15a6094442f8a49109e21943e887dd00e21c5c38485eb11ce11a42e183e3082a0bec65a45eb8e2e12f41288ad310be2924427885d14ee20fc41587dd00e20aec15e86950c8a0c6420d8043164e08b41178489050209cc0a283750d7a20f42f58609084a252433285f88bd70174383438d84a21a5445886cd056a006c2008a3d14f617ac48e866f07f2217c42e8867100629244008a7710360e342118425029e30b253dc2510d2a1b343648ad30fba217c432886714921f4440d884f123a29ec47385c3000e1c546538c3a94f70d0c53d890d087a2e66197843094f72b4c42e8a7710be1a5436682bd0d920fe446ec8030846164446e4a3d897a121453d8a3d0d2a1b340388b2708362b4c433881b04a2217c524884f10ba29dc43287d110561f7415d82bd0d922e64234890d063219141e28a4f085201cc117814f126d1916015884b17aa24dc0a78bdf0ffa19125eac5bf126d2e6634a843d11ce170c0038b990e2a30ea53dc2510d2a1b3415a82bb057a1b2444f866f0fba217c4328867148a29243e8881b147a115c47385c317ae342c53d8bd507c61d9c297873507360f141a64bd78d2a1b3415a82bb057a0a340dc85c504592f56384811907c614da458c8b112a12f3e1418bef04f61ea43d948b192a622e445882530cde217c43287d109ba006c34a87dd179e1b2c48e82531492213c3d484d70d2a12f451e8485013e09fc26b84bd090a138c48681ed087a239c27384e912de2e643844bcf8fba094c337885f149221943e884dd123a094c42784d7147a138c486843d09ae12f424284e711ce30ec5ccc0710b86001c1f1835505f62df620d8b278192015a51ec4bd1387105448fc2f50905245e4bf86bc91631cf400d47c1829e16fc3fe473d89c6135c2f5c89f194a243200dc01b12550506116827b04f201240758a3c808f0bf4195401b803631ac45c87c111f61a5436685eb1386247c251849f008d0316146822c8037006c06288b902821cf447d483d8c3e1af239ec4a3093e2544023c04f049e1a5436682bb057a1b2456987dd10be2924117814f028a011c3988a6b0c7a245c39e4141828223ea0dcc28d17a9050625189510d2a1b3415a82bb057a1f740a040c5891a1a5426b84e909ce031445d88ab0906121404f883d1116094c569804f10be29243d4822d051630cc38b81b90d9520f627188ad09ae22c20dcc27f04f606e40f68c3312dd031641e80c495b30e7c38440c5818a23ea3c2c785035522c60358578818b138c26b848d018a2284487806b090615e617b8438818b139c23687dd18661c5c12887c510be292434a85790189006e00d88b1117223ec4e1c6950d9a0aec15e89510d2a2b4c023886710361f0a458c83d117122be30f8584907b20f447d484f851a2b6241ec46d107a2544027824f0d2a2b4c42f8a49186208ba41ec2bb09ce13a44a88047809e093c56987dd10be) (ReplayFast.packedGroup 6 0x217c33685bf0f6224da10ac251059e0d0c4158a49183a25dc47d8a7b126e053c2df822f0cda013c4d1804910ca217467887190e461e44005818b030e079410a4a7b888628f655987b092ef13144bb830716d624dc17d8b2312811aee128869509da207c48e84b7188a2abc47d8937029e16fc4e487c50502217c35d882b1492200c3048559193a0c0c42d4125901204942b748dd803a1f8a42dcc6319763414117474b93b20a943d8451d85020baa092c69512a2254c0928a3d0d9904961578125113e04ac22e826105d60a8c50484c907d6154a092c51d1492049228ec85f0f8904961a18695105627e446e890d024a28f4364412584a2213c63182bd059e049438b8c3b0a3a23ec027822f028a33846748ac88a3b25dc637851d126d049631b82af04a20ed4320863d128225243a58337126e16b44e4816f0502216c019812505d9237615e86950f8a217453b89f30d92237440fc3f307f223ec622891c901315bc40f8809146b29ec51a480f8e5e25bc40784f907ea1c2417e8497080d29ee4f3869512a2234447382b50506170c336885f10ba29243d489f315aa299e116827b04f22904365814501d600dc526c1ed12e128de2d285e30c3e180440889670b0928d634a895111a2239c2e183fe903f15bc40f880902361bea4f3c2510492234a4bbc443098a344a08dc6950a5225444688251056a0a0c4f389770cda217c42e886914921ea44f9871d045a09ec13c8a410d960b4c05c80eb03da046a4bbc95111a20ad44bb49e792a209444688283139224dc4f3866d10be2924116815f008623ec2278a9093cf25444bbc7c512a2094442f88691492212638e884890e7110c4bb481f8d2a207c366888311121e74522871d12a61bd44a882510cda0944424c95114f6234240fc2b511a2202637a89528f7f0c943bfc5950cca108a3b4c7f90fda32fc0398b028ec31cd439c878f13ce316c10a81c105221a923a5c61f0b922f843004075856a01d239ec77f168505de22a81768bf7045c02945c58346027c13e458b822a0304299456f802e2552206c04308350c1e21e8414830b110420b4183897a105a08dc74b0235005e00b892a827b04fc09e4029891a11bc5c5827b008617ea00dc79d04590066230881e802f22e42c5801b0052006434a8aa3051e061427484e7030612845a1886f13e61b2c43787a704f207b413d88750f3a00ac397896f0f121d8400b83f719c2029c0a28a368307060c0c284e309ae34920c2c6950d9a2204510856e83071a540c181850d990a2e5338b42830b093c34a8a4d154621ca0c1c28f11061e7447d815f849e2b0a00cc01902be135c271817f986a227a0beca670459057e127828f02be2d0c43a879d138a060c11640198e7a1da42b7887910361a5443789f310ea1e7415a82bb057a00642e2828a803315bc43c881b0d2a21bc4f986c9051e21d43ce87cf0fda057c47d818500320144118817f02fa05140a78809060e1f0c38b43078fda1efc67083070819202634a87150812338438b41858d2a0ad415d82bd030a1dac29947698ade21e440d886f13e621d4147879d045a1a5415a82bb057a17160af85c48e7b0a3c127856f10ea1e741168725809e23ea2b7cb4302bf128447d40298b161a74014815f0df90c16320832316ce29aa0bbc3190831057e00d858b02be137448e81770e79060e02281450e4905de34a824f149a01c427184e709ba135c4868873087e10c438b831f04c61a0c61585af091a12ec25f8b4300ae009443a8419036a1f3c17d83570e12239c1f1834c82bf006c2c5817703061a5444f891d08b209bc2498aa316860abc15e82bb10ea21bc4f9856f0d921a0c48683f9060a057c4738937109231c22b0cb43165e14ba1a7c4931685060e34a824f051e24742498aa316860af415d887510de21e43ce89f3103608b44e28045028a33ea0bbc01b0b160a3c34a8183069e220c440879d107228845a18bdd0d4a1234252889f08b209bc20b8043051608b4118873102fe05dc0a78845126e18645758c710d050d3e13182cf0d2a1b2431b86cd055e227c1a7890d194a062440489410c7221344a4434f8d2a227c22c86830b5e1b3415d82bd055e0a3c182801511ce0d3c416879d0ff221244a085c7126e053c11880430132106402d82fb084a19942bb434f913e0a3c34a881910ea2da43b4877516861a94384848d036a185c20b8415126e015451a43058d2a116434185af0d9a0aec15e84010686209440f8941126e29ac0a785550e2e1cd43df834f10ea20b459285770c2a0c121a7c28f16862f7435284a50c2e1ca20c1c58b051e1a541278a4d069e220c440879d144208b45a1804503050d3e00d858b08da0d3c2b0495d8b8e1a0a2b0c6950d921b341278a4d051e2434131843f15ee1a0c47385af000e311c3ce87cf138a08b438a8145008a305a1a7c263049e1a5452686cd0d922bdc14788e7000e313c2b0879d0f9e2714429822d0286051449b80450b060bec1a78c168ac30a3c34a87ab10ea345462386a50f3e1e644ae86090e321f442b0857f05f60d3a627c6950d9a0abc36485af188e1e7442488531282312e2e38936988f1a543d588751a2a1e7c3cc87190fa21c542b04af788aa209c40f828f0d2a250449b8a6b100e1c5c30a86170e1122ce1258cc28b1722e400d80290b1622cc4a94abb84d2)) (q (ReplayFast.packedGroup 6 0x87a658c2b3197932a634a82bd17b1328637386da872f0e541cb8b06993f326416980bd01722c0a64cc0c3017e2c0a649c5010dbd32360b482bf048932260a88295045526ae34a89aa95fb16fc57e4c7f93f2200c2b4840698e3044c29c4c6f8d1228c257ec251029e155c57e4c6b8b7e053c57ecafd0cd93186084809298b71564382452d829e14b41174645860226fc11786650c89315e1388680989f19942054aa9864a001c2d7804f07e61e7c3cc87a10fa229dc502875906a62b2c2048aa907be135c2468109188f153c33a854a986b269464e4c2b94da14ca611c59f04892f8626b86de96cf22a40a8814900a22d4e1818984965f1e2c4374b23821214ca57bc55b13952b263258c0a958703e40984ab38876105a548c15116a52a36311862100492a26193897094cf1adc35a858101b22a32526c3f5191928f61f9804f0fe2102a51bc2990492053c40440b3898a1ad435c81dd016600941d585490aa60b7c07c812c8167034406a80b2842b08542b94a358ab21e324c1c149130528ae14f86170d49279e2ac880293c31c2442d49c9851e12644e3c22d13fa10224d1c6ed077d21f63778a3e90b70f0c078896e909305b4133819c903f0114116480f8532092c404c79d04551f762df866c89e313c453547af84a227223c2c2f308691d8e22889dc8ec313c436444f587ea11e21a3c029117104760278ad3007f271c116403b8272054a014c03b0ade00a401f407f816e12b2014c34700fe00a422f8451113e23ec127811c805300a43c2811d851e1a5427a887510de1e743d389f3138a08b413c827b0d9629040a28049023913d6147869516861a9425484ab13c21cc4384884509ea186442987990f4e27cc13c827b0d96290407581ed12dd13d627a879d0eaf08b40248d1089eb1a543d588830ead00a647d80290492093c468889f0dee31b2014c28f0d2a14a4014887510de1e743d389f314ce271208ec0eb149900a647d828f0d2a2d0c3b184ed0052243203fc347051e14a415e82bb056a1ebc22f8451088a116c44f88fb121a239c0af804f09ea01fc3d0873510ea1d643b38b43155212ac08e43478fba117c228844508b60a3c34a889f11f62434473824f02be013c1f9807f000e1e7c3cc87a10f1621d4441871914ee281436686c90846102c15e82bb056a16441e283470ec11f7614786950f5e1b34441888114421ea45a186a50e8a09ec3ee878584921e123eec0b7073e1cb43ce828f138a08b40a280370e151ebe15a87858bde23423a7c1d5043d00fe01d856f0e9e0a3c34a852912a209444e487c50fba217c42e8a2114921ea44f98b430d4a06e41cf8731108a186401f875784f217a4365403f90be28845a18695051e1a941cf8a4904a206e43d489c9057a30ec2788d07007d1d3e01d828f0d2a254412889c90f8a1f7442f885d144229244f98b430d4a1b3436481b9073e30ec398863d108a18621e6c12b07991cce5a186bb8f5e21ea1e6c26110f900ee01d88b884b728143f2417584962b0a059c6f1098a10742a9854d079a0e9c33e835f07d900ee01d856f02ea1aec4a9852911a20a0c12d845f08a2111444f88fb121a057c27680b284b723441248283056a1bc426b86950e9e247427884f309da243412d879914921e9c4f987b304f209ec36582d108e607b4108878b12de17c409f878484b71bc433e82490506208c49b825b11f6057c399889e8e9f12dc2a686b50d7203440ee82a68d771aec4a9474b85e6106239fc4b3082d1c961f9804f184513e639f84f88d771bdc1db89490bde117c228844508b6227c47d890d11ce093c276891d096e2abc35c89370502155c58b45ef8dee27720bac03b0ade17bc0ba895280ff001c1f9804f049e1fb43ab879d081601fc117884f18c60bf402e8d0e8997132c35c425b898a2a220bac6f10d2a234415a8283049228743668937110622243ce88390e3a08ac11682d102f605d435d845f08a2096a35dca8b0cfa227c2e3804f128223ec5758c09129117be01d85ef0add19164fe840a8bdf1bdc4a985ef121a18a622289dc8bdf1bdc1db894907fe239c34a881f0bde24dc553814f0aae1e2c41489bf04c623ec22886808bdf1bdc40f86950e96252463d8c7d12810ffe37b845b13b900ee01d88b8876f316426589a28237142428280328077046c51a811b101200ec2b74215934a1db2032c629145500ee4a8895311ce09442e1866d10be20ac4fc8a490076135c35d890d00ca24dc0a7822f042a111c21d825b8e4a227a10ac251029e08bc02185c314f6247409288fb198e26fc24b855910b50496262841680cb1aec486825111ce170c336885f1492307442e89f313f21a54294874b155e252448e84f109e60194223843b113e23ec427825b101d019626b8a3c8077254412888e70b8619b4433875910ba27cc53b88650fa2217c52482cf002a1a5429486cd0d920af415d803b121a049444f884f0c8a1cd439c87670e9e047403241258256111c58a403b8d2a1b2431b86cd057a2004473881f084a108c401831f064a0f144a08a37129216942f783b70bc600ec557847d1239046e2b7812512a6046c4a889e70d2a234415a83ff0d9a220c444879d10910496404856f042a049253dc4b71749268e62c8c7712ef0a8c2644791898a1ae210ac4d70d2a25444a982510d7624342218ab3042a) (q (ReplayFast.packedGroup 6 0x19ba71ac5b102a226f40e3822a866b0cd42d54e338aaa16c42b94b1184ca2c42718c4bf09760092717c0d3082d360e2ab8d829c5b092c40f4e2b8a2e00ca14ac2950e1128763058a1c9c5315342a883a907d9389e2508b789c4b1b7436d8a5b020a380a711c025132a0dfc2414e2187aa387e24589ed090638760668e0c942711145094e1b9c36256c34689229c371a2434989209c33254c3448954841b181410685fe9c2f07fc0d74e158de63362709c3191a2615fc2c1886b0762076c0124e118b9e169a4e9c5d113a5383e32a86e29adb16c424783f51ad9383607d80aa9c17033c0964e07820a381a704c5c90b4d381e07e84849c0b0b2c701c2c9006538062ab89689bff21d43f68b069bfb0fb42a44b378d122cda6fdc9ab150a364a6fcc445086137b61808dec9bef05bc2d34df58d162cd45bc4a758c7229d26f9c4ff006537c66c98def950a2f3a1e0c9f30f761b34364847503e60f0455e4c018aae30026f6c5b314e92afe1f98abe9bd713642974de987e6379e59786a29bcb122c2418de3819a02aa6f0c01f09a9372e36f8dcb0db5377e2d988e68b6b15542da491599a2227a2dac5950b6a22e2184c30911e6126448a4ddd925623ec56088e687930e842458483019a0ea426a43a187920e841f74ddb85ea122c24180cd075a1352615c11718562b3203ec04f049601f2099c1310266033c00780989bb30b246e94dd78a32375632786da9ba7194436e4dd1840e196a6e7ca2f1045373630485ff17f9372e08089b69b93003c0d04dc7840a00ca6bcc06d0865300e66888928f7b19943de4a1d8b662872014c17300512b062d98d788a5b093c296411d84a604721a3c6c1068d2a462f28c028cb3183c54846578cae00c432c4a1d8aaa2b02014c6c10051170634a8a1c8a5b170429647458d1e1d12551c68f1545005e360801698f71a4463d4cdf84b2337a635c25118d52f3e34a8bce900f0924403429584920a526e2c68f17b90f4e1ed83d295eb156c57a44f18d2613c26e1c6490b59323612f8c8c837710ec092413d837604f26e0c1fd035d36fe1b783cb06e536f6134801895b7043c56d4dbb8de61ad23c0c0070f022c6a6dcc05b19d936de347828f198d36d62738a6a9b6709c43414c658dda31926bcc5551af12f4617b8c0a85af115c20b421393f220ac5e841e785a60b5c0f3821297a32f4420341358ab204d42ba4add95ba05926d8c64317ee07bc6d64b7390722dca6d7c30313f506fe0df82129b5b15542cb4cd1849633426d5c2570fb936a61fc84ed1595216618988589b4f0fcc4fd4da5853a368e25586a69b4312a417e84069b3f09a43414d9d82e209126cdc30113f5366602180929b2f171c33f48139abe0b4a27dc713102613ea1a5c3c706951d7653b89f30eb92a5617d8a949b2b299462e4d938d1e25e26c8c38b0905363e3378a398d2a0ad451c4d8d8b9625826c5c10d0a6536260e082d09b0f1b9c35c4d858cd626b42bb4d838c1615d2584cb090cd5360605c8d7f91ba0f926bec8390b29221641d888516ed35ee26b8b5b87e62d6a6bcc4a115830c0455f85730cc62b0262ac3f918aa34926bbc2fb152a1a8a6bac6370b5527062e586348fab17040a787d510451dfe4e08a770efd35ce008836c9ae310fc20a4d6f8762036401240e990021a4c23a84f50d9a0f04074803703e625bc67788029adb1a4c26e866b10be21744338b5713f620044f9881b06060c0427a86cd0f8614bc07481f3130135ae0b585a695d3185457440bb8eea14bc29983e10176262a6b4c51b1acf0b1c36f4d658dd2358e32a82c50db935863768a288a572b1c353852b1485357e3658a4101c607a44b74d5d866216926adc56b045529b60288d5914da2c0a6acc115094614ca6abc0d500ad283e0a88a0e9aab106c632805696cf2d9c5814d538d2613b43644d5188ae015a6a7c1cf035d353606580aa9a9718dc2d64d498366077a6a3c1cd035d3516069812e9a871b9c35a49838606260a212c427078610921dbc6f5076d35060a4822e9a7f0b0c69ec25f048934ee22d89d0951f2a3c2054a01809e28023b1c6f70ec50a2e14589c49a73192436e4a0f853e283a500c3011402191269bc6f11a6b116c33e4d33864a34c61fc84d9084534be2898432900f0a0c4034d019a0205c243ec2c310f934061028d009a5b1be41754d2987f234a2695c63916c90f7e1ef836c9a5313b4212407d822e01f21ddc3bb07cd314e2468c529a4f0ae44c54d258d2613b43664d2187f213642124d1f8b5e2a6a68ec4a1160d346e379867e9093173c4244d198906345e1ed85fe81cb193c28a86e281c7038c07286cc9a2b01ac2238a46989f0c0462789889a1f1a2c4284d0b89321a343534c5d87ea12642044295852a3172684c295045606f60de82d09a0f12845a14d0588821062681c3c30b2934060fe860099ff1a2424c84ed101631ba67ec29905a133ee0a58d0e948719bc52182d296132c245654cf18b9e1a0a674c6cd148213e266fc2990239334614c804f094208b43d0879d140a21d420486631461332e3ac87b68fe3013c3f88ace98a7314c2b9452d809e14b2322c14f0b821912663c17d0d49331631e87348ccf2c2421345718fca199c4018a050f46217c205822f0ae219c2661c4bd083532f637686dc93930fd402789c899731e2c42e4cb583f6) (ReplayFast.packedGroup 6 0x232a11fc75f05e616bc11f84b3097a1b6478881051db614941ed830b05f608f47744edb9e463c44082875f0db208fc25e841109660bcc28784351db600ca791c75f047e3c8625e8ee7091a16bc7844f1f82da16b278cc4371c1a122a36cc75f047e12f42468f11020a1b6428a82f314aa3c6417d85af12a63af477386a31e3b21d44168f1b8ae624da78cc5ad17093c5e15481de9e132544777ca9d10173af4784423f8ebe0eb417a82f3063a0d84782880b096e122c0828e071dde08fc2928031059a3c5637989dc877f1bcc1df4eef9c0e3bba417c3f3105d3c4e47a8da712713c2e41889a5140a219433588fd160e243a405c75f05ea3c2c7888ee712a6135c24682af1d7a1a8c40589549e231d7c787c2f51e1b3c142454f0b9e0a381c2454f0994423c1e35189529e0b033407e80aa9e0704141e980329da71224055801f04191d7e3af82f51da63c0401983d309053c0610385fe9dff256c01488bc9dbb0d1c4ac4c7390ba27cc36589548ebf31cc17a875f0d7a380e6a684888ebf380c3af8edd1de7175476fc34712a910ae4868c8b08553b76701895305ea3bac15785af0912027c76e4e078a2a38126f9c28911a131ce17a8ed298030a0c13d475f9c0e1d7c35e8d4d1d251d7e6398e031dbe381c15f891f1be6247c26b8ee71c0e0abc17d85af0ebe3bcc1b08c010ade3bf62e78eb69de7381c7794c019d761b34441882d148a300276fce031c0e0abc16682070406247c26b82f31dce0bec2d789530b5a2e1476f4efb887e3bde13386809deb173c2b74ef3882e3b447494ee98b5a3ada701ce9301fa247c28a8e029dc72ff44a4893711a23b8c6c14dbb82b2077a639c2f51da63ba47798ef5059a120c26b8dbb1dd631ca77ac2f51da63bd2779c2f51da60abc17d85af1dce3bdc74988570066120c27f8ef31df317642b74ef785ea3bd64bd80329de7135c27f8ebb0d9a220c4408a45144219ac47e89391296255c713892c9dd30bd42448ee9005a3bc66a686bc9ddf3bac776c4d718e70abc2d78c729dd71a5434c894e98e731cc4aa4ee9857e0bd42448483059200b442b84d700620abc17d85af1dd217345c28ee71dbe254a774c2f50912215c1b084831dc21bec77485250aa6031c0554ee986c20bcc11fc23f08693b9e347869912993b965fe86a49db700b40188edb085a1492771c96b1b253016602895a90af215c18e4ee186be0e9c18e4edf97fa25543668883110220b451085730d4a0a644654edd92a219ac42f87a914dd3b6e15f82391db31bf43404ebd97fa254a756cead1d793b5e75986cc9dab081c0ff86009d7b3af44ad4ed3820a03f42434ed1819202aa767c5d50add2a3e547866a9d973b2c47d4ecd8132026c06780589d97234449588b3113d3b2647d8ec787e62432762c8f90ab623da519c8fb1466227a72ac2c31ca93b0e50486bc9d830d841ab84309d3f3a7c47a487f804221fa75fcb850aee2a440a788b6980319ac4a589391802255a75ec6890d22253275dc95912b619ac4d68c048ce730843394ea992b2256c4808ea912613ae633589429d6f254c53acbfd12aa25044a48937121a322c53a4eb592b62444271892e9d433a844834eb392aa2434271892a9d6324344aa89411292322c31c8af6963325544a08b1912913abe2118c8b991625025c2cb85126a156c4994ead8d121a2c4a74eab92a623ec4a8892b1d5312844fd4ea792a62ff457ec949117224dc57e89509d4b2a6c3664ea3894224aa750c4e312493a7e25089249d3b12fc5c54919928a126448c47d3864a0fcc1a687d30fc93a6e0108023055920d604e876f00291ec62d888351b59132e37a84cb0f61058e0b1863b0b2d3a661d383ad0aa53a5e10d82bf05dd3a5617482ed04c204ba749c2f5091101ee20d804300f53a46583840707ea240a747c00f08ba0272746c6490dc531a62e585a6814302846344e8b8b92384a712c92b09262472609cc410a33146471286d3182605bc7334e259c4a310432a8c1498833a2c62086e31c1e39ac19e8cfc98830b2416586d5188239c412185ac9d17296c70286de9d1301ac2238437147e1b6c16589b69d0f277c35c82a500c93a16035826104891e5e3cb81e69d070b2c0194e81883221ac02b4e7f80d632941328e7d982a39ee0b48244810f106c04384149ceb14fc73a4e798ba20cc44b04e7784ca39ba73ac53d082939ce2858ca09ce300cc19c8cfc866b194c19a4e6f859639b603382449cd701b472c4e6985320b4a733c33d0b5939962a9850507d9398e1ed8105136133d60888cf48b270b042c94e618ee21cb272fc38b0419390e068812c99d71c0436f47b3891a33aa03cc28900f2390c3d94e5d833e06740e982209cb7288c59f4e598ca6395e32a80329cab1c0436d4cfd982a10e2662c3f316152b6631f8cc48ccf0fcc333866a83830a6434487b510ea220c67e82d317f228c40e08d5f017a2b62729c26904ce0042728c43f0861361e2628d869c9f176422a8e4d84ce1a0a20ec0650af6035420e4e4b82da34fc0338961136a297a724c2c91c1d048e09182cb00ce041a723c3d50cbd2c6631c8b1915d5391637983909c8728844f54e41904615545174e3f8caa1b721bbc377131538f63658a41157936260e38d88837b070c0de4e3b8cda27d64fa89aa9c730f6c01949eb8d1e27aa71bc3f31972)))) (q (q (ReplayFast.packedGroup 6 0x3e4188820d003e073c0e584d51f2e1e8c18e85d10add1e8e17d85af13b21bfc17382470f463c0c4ac47a39ec62542188c19108fe3d9c68b80330a2e03e464e89670c6e261c26b848d047e16bc71884bd039e072c37c82ed0622255c4ad88d5049a3d8a188c68f168621d44378a4513e619ac364895883230bd44a5848305ea3b4c0c8823f05f616bc1888c931d26145428b8511180e3534019801f018e215c430830b0bb217344a78b851d7a24dc2b988330f463e2c75188b51156201c461494f8dda0bb465a86dc90c33a4c60380210a2e14542d7831d1e96116433a867b00261b7471f8ef11b8e07ec2ef89531dc6066242bce93180e031c64982f51e8e144417d830d0626215c41ac5af0b8e254c2ea8015146609a441a80930cea016c36e8637129e21d43fc883911ce2434430894088573b242154a3392a6253c5198874929f3e247be48578dda098c778431185ea3b4c0c8823f1dfa0c447678ef9063a00847c343119dfa29d417a82fb06223b8442b85d90b9a3b9c26b85af09123ea44a78bff1d51215e0168856862329d417a830d062200c41f685d50b5e171c7738fad09ae195c2448c07003e06c41128f5104113eb67d484889f5717541a34fa98dee301c77880c70cf6154a53ac2fb0b5e32747b78ecf12a615bc2ec85cf14e93dbe287851300653bf617a831306163bf2666c51319993d5e1ed865c9dfb0bec2d784891e8e301c74e8efd1dbd3b8e0a18ee2993b13fc281803297ff3af4441882d126e2ffc64e88b6987b008461e4ef18e6e301a42bc8570911064617a819109052fbe4a688cf125222745ca8f3d17dd064617a81911297122413a8ef0832f25544a88a9b1d51064617a823f0b5e09d476981970a2a1444280803303221c0471f894b0bb60c2c7ab494b85f6252a0c8c2f504ea145401985010a221224603801f0362031c6a685af03223dbc7ab830b0bc53dbe17d85af12970c4c71c41918322086c7b7419785ea12247698275047e252c0cb82fb09ae254c75e8ee70b5e25544a8866b10be21744158a2113e61a943668b9517fe3d020cbcc07018e353476f8fa90df2065a7d4c4ff0066086c7d4494f92b6253c14488d69f53097c173494b85ea1224603801f0362031c13a8d4d05f60c34189894b1f4f172c76f494b9dce135c2d786570bc2252c019819112aa3e9c4a8419184360b9c0c882089f4f2a6c7bdcf7b0d913e9632a85f89f473d642f14fa182de08227cfc3f315953b4e13a8ed29f3b3e24351494f927a253c548895a9d533ce4364494b89ae3ab428784ff12963aa27cdc3d707b616b2519c7ed14652cd679c8b349f3324ac25088f895232a444b58ae49f2f17fc7b3865e9f2b14042414521806214827c9cf47082d3e4610480329a330bd47a34b3b9ece346459d4aa995520a3c0af48b5926622d441188cc9f1f1bb44ee4f8b91f63e2c49d8945117a24442aa8f8d829e20ba7c5c68f168221d43f68b0712193db67b689109f1323ec751cea312a53da67b489449f0f122413a80aa99271bac6494e578dba145c28a8e569bdf37bc59f4f85863e2bd2542cb3f150a26aa512c68f1449396e72d866a9b4f230c6d388c49f0709846068aa49f03217c5108f7f92a63df659f88d09d7313f42414b5b856a23024a5cf7d1d7219ac4a588e911fa243c31c855b16b53df642f885d13f227cc3648f7d0c72251448488f71a3a249a7bec94d121624a468e88f89ef71b3479e86391eed3de6129889e9d5333547544f77856a2332696c0fb0871335666a890095e726ac57941979a5a065c1764f7580aa105a68cc3891a31345e1c48d169ee707541564f71837212b22c8c5910d9107ae6e38244835709f413d81eb03553d263478f488e6f032c39b4f6f8da60bb27b6c905094223ba7b5ca8f018227ea65cccb90cd500fe01f866c9ed312844934f678bfe08043024f65979e23427b1c6950e3530663288c189ec300b432f4f5f8d1e1a9a7aec651035a18027adc555128115967468beb1a72145c36985651b85218e75e8ee70cd6217c510886312a53d6632a816b0b593d5e75e82fb05ea120c28089510ebe19ac42f882b12a63a7c7aacbff12913d4e27e84309ea3057458c4f4f9d661c6a7a6cee71e113d2e48f8e93082e145c7684f49851e09f2579c8d7118a232434a8af29e8f120c2448f4581fe3b42602c93d129e256c602896b16f13d0e1b0835f0a913d0615a88ca9e7f0ad446a4f3d856a233a79dc6d90d4e2de45ca4f39928218e44a44ccd999a3942519ca3312193c4e24580cd09a93c2e75e8f0b121a15cc7894f0392021fac48943dd8a2a193c1ee4eab8a2210c271ccec91d551d7e4a88ec91c7108fe3af823f1daa3c0c7034f37868e244a788c47f0bfe0f6c32f4edb8d1e0a3c76d8b42944b28943354eed8c9e3a0a703c38b1e1908fe11f857d0ebe0eb478881051c0e3bb476784ff097212dc019802503fe07e40ef82bf05513cd63798aae9e6722fc0af88a49ddb381c7758eed1e213cc625c80249c0f381c7884f2f90be2884796cb4312a53cae47f83f312213ca647f8b0712213c9e47f89111b4e255a16dcf2312a10b6616c82db0aa13c961a389009e47254c3358f0190be28845a14ee98dd22aba3f5c7eb160d38e64fd88fa847f1d7c11f8f11020a11fc7808e3912cd2676082899c9db71aec13c46d9967e) (ReplayFast.packedGroup 6 0x68c2c2818d032a34f410480fb03911a864a98695068e16bc3358f390cae284442f885d18e628843d489f3055e2d0c754848d09ae120c242886d05ee027c30486a1087209f42c28385048201b40d181951f2126464c88e3116f929d642f8a2110da254a1f3c7130fc60f9a51fc7ab110609e436581a316c12896147827887cf0d441a9839507cd28462bd8170940b3ce4365496d891a25b24c8ce310909253e5e68a309297236425088de91570e2c17c85ff07b23e5a42bc32f05f120ce34f89528d770dd4241457d8836354420a45658a9e0d942a6442b90ba27cc432883b0d962fdc3308564847f12d479841cb896610520e4c3850065065e0118de0832306441d681710392065c21584bf05ea08fc2458e0d03961b7c3718677184514ee2ab8936839705c40e48191075a10ac2598ef48393065c0c883ad091a0bec2d7853b097a072c0e48197047e05c436f853b0dd2064435889951d1a383c2be85cb0446352229dc23f02e2065c0e486e305ea167c329859d0dbe383c0c8848d0d76387c019848b01f614ec259830b0e0234fc2f1453b8b5e0bec29d46bb847e05c40cb81c90dc60bd42ce86df0322123417d85af1c3e0c4c29dc94f1c7107260c881c9097a0bcc261819705ea122c70680ab1422252a0e5c2f3063a0d84218875e8393065c0c883ad091a08fc2d781c905e60bd424580cd1c1a02ac01280f5142214ec4b389870c6e073c0e588ab09661be41768955191e2bca29dc48d05f616bc41941c99f4e05c60cb823f02e21aec4c881710d7614ec0c883ad03920c742ec84b70add1aee29d81c905ea06441d6819702e2130c18e836105e6123417d85af1e321d7a0b8c53b03220eb40e4831d0d7617641b08ee105ea065c11f8ddb091612e470680ab005a03d40b885510cee091235dc53b039206441d6831d06c23b8417a82f3032e123411f82fb0b5e376c24584b910ae1aec05580f50aa2253e377894e90af06441d6853b0392065c6ed84b905ea122c18e836105e6123417d80ab1e3200bc7cb85af170a3c2a0e4c197047e072442b89910322215c25b8ecf0391215e0e482f50a76065c0c883ad047e215c6498f1290af06441d681970a7615f417a830d0392175411f848b019a02ac01284d5005e00b407a8f970366215c37b8e290cf60bac0ea82ee90af088c78b41c9832214ec24682fb0b5e1d7c0c882f510ae130c0cb848b1c1a072242bc2f305ea14ec0cb8191075a123411f848b019a02ac01284d5005e00b407a88571c3e28144c381cf0396289437782ec944b0bec2d7894f9e4e253c47e88d3121e37fc59f4a058cb61b8a42bc2f5032e122c0c880cd015600b401783ad004a14ec18682f30afa123417d85af0bc23e5c0d9885712aa25447938f39150a369c10e81df050228924a7ce5b1b4d215e0668e0d08711b663778aa48d7728fc2a18eaa8d3f37cc353453b832e0644246823f05f616bc20884bf082638c425e853b10ae1b7c37186770dda18dc18982f50616122c2ef809f1c1a02ac017802d01ea196c04b89870026068c0e581cd033205744a986bb128215546d68837105628842b98f5f0d3e2d0235dc6d90d763d2242bc53b032e064418982f31ca212f425f82fb0b5e0bd4185848b015600bc7cb8eb6906b15545394565922223ac53989448a770c4c18585da8857171c2e6831c8623073c3024197832e0c4427e85111df210ac188851109fa065c0c883ad1d9e0c72215c30b032212f47188413097e10440cb83110a2213f423f848d047e0c4c1798ccd086a3d9c21585cf0a7619dc37e8219002a1594171809d106322e44a98937113e053c127828a8acb0b9c0358c0c8a7708d4340442b92aa3ab426b853a8623065c0c884d7075a123411f82fb0b5e0c442158995097a1b9435b86dd039e18dc4c38e570aca0c745c285d9121a22e447d8f8d126d15962e985af121a25244a08ec919162bda215c3110a2e145411f81971926064423f83ad091a0bec2d7842b09aa007c06980d90aca0c742ec85cd0066253c7b38937170a3af42b98831134a281443b8f7d1e5115960c883ad047e065c1888c930856135406c80d301ae007c17d85d50ba6253c41a442b86220bcc11f8191091a0bec2d783130856159475e8ee7126e3d544d288771e0d10ae1888313032238c420881970a2e145423f848d05f616bc18580330bbe306475e8b8504ce2db478e8f7e8623065c0c883ad062212dc25e842b10ad28de3798aaa8857064418884b70a4212f4261819709ae171c2ea85d31e2200544aa8f391dd61b2444187f91e6a2b0c02c8a3304d2024c02d842a946723444aa8959856a3b2a42bcef906390c4642b81971dea215c0c8831109ae12345bf896712a625544a48f391bea24da42bc311032e064423f84d7075a123417d85af0966327418e8f670b9a3014756853b9d52202c4404311832e17542b781970b8e064423f84d7091a14ec27f853d1f2e25547568ea9110228844ee8f7e832f0c4442b85111ede0bcc2d789511dd6065c26b866b10ba27cc4aa86c90c6e17e20cbc4d7032d215e0c8885712971234455c2fb0b5e1d7a430c96d12a5215e18882f30322123417d85af06260c2c25e85db0bc620cc7ac899e90673af475d895316c625423d1ca3710e90c460c8847f09ae0eb4246823f12ce261c68b8f670c6e32747b780330a2e)) (q (ReplayFast.packedGroup 6 0x217c42e8c19105627e453b8c3f19da1af4304897f15fe38cc058815113061c24030896e8a731a5440140998c861904210892b04d6003c2d780990d7a25fc093809d0136015402d88fb0cd6217453b8ced1622243204cc3430b5e123425e899511f6189c335819110be217443389f914ee206c04c805b19da215c48640998132026c0218109081e14cc29c830309d22602210c26b096e1bd4095856509fe140c74b803285372544210818d170a176c1a185af053513e622b841485373ce44a088d11292093414d4421884225420eac1d903aa0662210c4f9084216bc468824d0cda217c42e87a913e61cba3d6c4d71ec91cbe46882810d2a0ad47b287ad04f513e621080bd09f21bfc35c44f9884202f42d7846d11a20934336885f10ba29243d489f3122e02c434a82b5050626ac7b28a4104f6050426b809f141a23ea210c0bd0b5e12f4210828109f11bee12688cc89f3250446888fb0aaa09343358695056a217c42e886913fe200c4f9871d0292338440987be884302f425b86ff098631da1e1c695056a0a0c51f429b8d22108438d40bd92aa063449b829b031a25442ed83430b5e02f44a989411c3224ac759890d0aaa19ac42f886510ba219c5228a210c2a20ec4f9881b16d21cbc6118db1164102f614d80bd031a25442ed85dd068616bc49586fb0786227c27c8ad28df7112c0078ca300d62c5407c850f196913e64a08e1912a6217c42e8a210c2a27cc5158bdd16c512be71884148787254c4a0892b113e155427384e915de217c432885d10ce288430a883b13e6206c3978db10e6a1f7c39483e5094e31c214dc18d126e250414d895286b3007414ec80d095d0a6e0c689510bb616bc14d866b0aaa347a14dc18d12a2176c2d7829b0cd61a242aa885f10ba20ac4f981711d52215c34485551d92200a14dc9510b5e19ac47d86890a5225442d7846d10be219442e89f914421ea430a883b13e636c414d86410d8e28ac27c80eb14dd0a6e42e89f310be28842aa8bf70e5e0f0a05ec18d12a202f449b894112a616bc34488d112560934336885f10ca2174522829d1442185441d89f3038229ac14d8bdd1b62349a05ec6fb031a25442ed85dd06b220cc26b8941126e100429481730b5e11b44a9868911a20934336871b10be21a452286410c86288430a871d03820a6c05e483389663d0c0e54359831a25442d7835909ae13f44a089370aaa23ec486866b10be219442e883b13e6308c70c8a210aaa1b2436688d10c86254c3978b5a86b325040c689370df606344a885db0b5e23ec419856502120d644868e190aaa19ac432883b1846217c434871d10ba27cc4a98555144218546d8872f11a22bdc1268e6886b316bc0c685db10661bec221854906b210c2419c48d12a219ac42f8a211c3220ca69fcad71f3d347e42f882b02e2072a666c7290f0e1e2a053c27904fa0acc0534bcb84be3a5a4ffc82b149227fc4014bb78d222eda5b0c09f18011efe141824d05a11d4646d84e311bd1cbe30b8aff03862f2a01ec325091a38c40da803d1106220444387f91072288440d87bf08523d7c299864301c202ea01ec3250d12155418286c90d9a32a43218b610e5e1fdc40b87510eea14cc01e811318752d864158a2115d22d8205ec689053202f23cbc169006502f651882b9095a00ac05e879696c333345b04d178cb225ac5154ae3881e101c0288ae2999b185c1488bca996b32340194c9984d604ac1784c8f8716074263acb3f119931ce344887503820adc57b4c238c820c9c2ca48578716215a14ec85f10ca21745108615107627cc14d8db10539306633588671036219441d885f13f212344fd852f072a306432083b90b2930662468995081214cc29781b51b012d8e5358c3b0d992d866e28c3a96b7288430a8af68537185c14d8bca853b1a2427384e912de1c24253829d0d4d2bce1cf85728c2b288441586151c660e6c5ba43c38aaa217c4158aeb10ba27cc432883b1b6228844fc86c701e216541e184f98d122bcc27c42a18542368a590c01d0e121f8c4b783e501c614da0e5c44f039505c62d782fb164205c257bcda51a4d2bce27b896f0e1212ac64c86a695d70c0c30a857288431a44336885f10ca217441d89f315ea34ac1e182b701e21ce43e488030786108419440c7818e04b2557caf515d619b442f885d105629244f9865915c234ac0f78cbb13c12a6e20d8457164d2a5e0a78d82950b21744f98ea890832504575894886472a6c4d5418d92aa2544508818d0646187c2c281430b5e0d1c0aa820d132a0e0c761865791a20934336885f14922b52191c951068e06341918eeb1a3e2abc79c85af1d52135c32b86090d5a120c1ba866b0d77217c350c83f129231d42fa46579422195c35e82a50546388a191cf391dd606342d78a991082220c7bd8a050646135c7bb8f3d0c1201942ad85f509861aea191c3471dd6281479e8f770ab6175c5ad8f7b1e72063450885af06461bfc35a8657932a165e0aa8584864711b42948a9701e220ec53985950b2e0c8c0f784f8831b06344aa442b89160334546418d831a25420cac43906b610ca0c6c5af0cd6254c508818d10be288443686091155063634a8657068e16bc350866b0bae3ce42d7885f10ba10ac51087a913e60abc15a89531d5223441478b4310da135c24686091422120c242809f04fa) (q (ReplayFast.packedGroup 6 0x120c57b8cdf0391165e4ca862b1422165a49fc4bd0319176e25b86e717490d86006832d00c216bc6a483610dd225b45d286e9188a12344ca875f054632bc2ed462787e6241a2edc66b10be27e4415885d170a189c49a893f11f2242c5b389bc86c300346a48c77065a0d84693848486c3176c006832d0b5e123425e8d510ebe19ac42f8a4913f221745c28627126a23e446783611215354625e85af032a01ac02d866b10ce1d6403ec92b11f6234403e889e9a93003419680611536121457b8d279a9a02ac68fcba90d792a6e0308a9b19bf0b243714a9b80c22a6c66cc03315ef0b2c3714a9b865a130c4c3c02f070a02ac24546279d920eca2e2c0cb00490036196800d0bba187c50885851022261a006c32d00c200345088b211dd2265441e82a701961212006c32d00c232dc0068d90812b2a6c20a400d95ee025419689950c4e16bc00685c51196155446645c58cd6217c3d482830716261c2e2848a812b2bdc330800d865a12f42d7866b10ce1d64432883b10be29244fc80610986194432786370bb605cc02c8033132a189c0c883430b5e0e2c410848b063e0d6c1ae80fb01ea165404a800d126533360368032996f1ba466c4af387362bca63cc24d11a12bde03086e31c0e25f47024a99897a36423d9ccdf113d195e51087a90f662d0a196c953065a01845088af70b5e1b6454c86090b0a050c32b4c77805e00b432d4a99953221d443647b38f6629ba63ac6ef1acd31c62ad83b298330f647104af78b5e2bdc4a9866b10be28845eecf8916852bde57b8bdd1832196c016832d142216bc0c68a3f947e254a60ccaf707aa305e0178de497ef36440cb842a97bb0cb45088b5b8856188c65b81cd839a261a215c38b1b2210ac72f4b2182aa32da57bc81300c12bb61c481d092db25b436f4ac18dbe081c7414a2587122152196c061065a1b7c36d82071d060f542458f05090525b610382e3136e3884019432d92a601844b686ef0b5e250451285af065a19ac42f8865105620ec49b86370b5e15540b88595063e2082531ca63126d0cb6030832d1c0a1b8a4b6c953158225b42d78ebd1dce19ac42f8a211f392b064a9896d15da36440cb848d10be288434786a30c12397a542c555126d25b62ed8a850c5a06440e58953150a0cb4560865b005a25b2560c70100c22b0416386e295832a144b6cebd0b5e0a34773896c950b2a144a94aaf843a0b9a542cd910b5e28fe335848d1e01215e16283dd858e00ca196c06107ba1bbc1968ebd0b5e215c4a94a259d7a215e335885f106728846c988d087bb01841ee802f0dc60f542458de312f50f7636a8e54865b01841c4883310ae260431a897d065a1bbc0cb432d80c2176c38083e9065a0f724c0c3b10905215e1c480610c9e17fa419c0610c9e25f425988139caa1b8a406c8f71ed231d23efc68f14491ee6242841b01fa3b42397ced50c02351c2c245799afa21d22b2cf0f123d10862aa868f09421a9c43a882d15d621bc3d387ed060226fc560840f0c2e09ec13c80b5026e33321d9c6990f150d96470893311ea3e7c483436196ce2b52183cd9311950b8e288810101fa15e4245429d9dce3cec74f8f990c16364c4618e2711910a6e141824d00f50a3648f818d890a3b4420d40bd87163b4a030c06112a9026e7a3841a80c3063449b806112a1020e3dc8d2a80c325042d7818d0bba176c1a180bd00c2020c14d828d053a16bc04d83651d260d845938416853b16bc0c685db017a01842ee834301060a6c146809b089e1cfc68c81ca851b0a740c685db0bba02f403080830c1215542d783430536227c569885f10ca217457f882b107627cc0a48171051a0c1c4868c230d2a14e476b83fb182d0a760c685db017a0184041860912fe02c429485550d3a16bc236889f04a619b442f882b13f205c44de8e330396054447d83031306007414e88a8853705cc25e89950c4e026c44d8ad310be219c4fc8a490eb20032041c061031a176c2d7819101060a6c4a082e306cb3ce444f89490136094c34883071e9d0b8e0e5809a8537020c03080bd0b5e12f44a0809b9e7223ec44f894904a62b4c34888650e3620ec557408381362502006c89b04a6123425e8995096e23dc0da8927009e2c4c6a0840f19c21e1c18187230e52003408980828137026c14d802107063e1a14dc5af017a026c761866b10be21743d489f30e5e1af2146c89f125623ec5698253009e1a5442f857113fe00fc4fc83f702920544146870b13061cb424f840e813702f425e848d0aaa01842d7866b10be27e447d88a9113e23ec1298ad3009e2c4c42f866313f229244ff840f109e260a030c06112a1026634a8c7880c325040c685dd0bb602f414d84210b5e01844a486910132112c3358eb3150902660c685dd0bb602f414d8061129210842d7866b10ba27cc5db84d719463aca030c26b00c228245f484c1070606441d983650d6a3d1c1718be680c315542d7806108ae112c3358ec90a72217a030c061084224ac2aa826b001e16bc04c862512fe049c04e809b00aa032402d88fb0cd6217c432885d105620ec53b81710b2a33b418f890d06d628b41f740998b5e064435e85550982265410e866b10ca20ec6d6859502ba0c7c0cc836b17e60e841f783cf0c050186210892b0aaa0d0c2d786410c86026422b844b0cd623ec759890d1d92) (ReplayFast.packedGroup 6 0x372a01ec03d038211140068a01007a0704222800d0cf9085637b845f190100f60e082150dee00f210ac93712821f4c0e085291bbe1a7c37582148d3f070429482150d3e1b6a3e9c7d31281006e144801a8fa7070422d800d0fa6280637586270d051f4e006868704ce1f4a46ec24f140112d615a801a80ff1d1403f827a838307046d884b48fe71bb433f44b5896a254a3b4c267106112d63b4800d1bb60f2425a89410fe623ec46e892a896b1da413884b491bb23742248a0d9ca60dca3f9c92b126e23ec3f982710fa51fce2aa84a10d1e1fca4d8c8f7124e2334668889a8ed31da40068b1f1afa113447d892b11bb23744658cd11131237625088dd122b21d45a148dd89421fb448a88dc8ed324ac4a0868f150a23ec2508b4110ea3b1c3c641c18382189e1338ede8383070449543bb84da15ba0e0c94112a600340e0841f0c4e0eea0e0c9551b5a2ef447d84a1121a138c44f8b430e7a1da443a401b8496013c00d81c0929714e44404751889a36ca210c751129616cc21048dd9182339444647f3968221d43c683f3180623123d2c555060208f20b8c4e31bdd00f64f1800d801a00f40b88ba7097a19d420b8d19082915ce3728ba482e305c4006803d0dca2e94006803d0dca1b7c1658b7b0ae637441ea8f0c8a8b15144a04657891a185e45c88d119a609246fd4573840e26320b8c00d1de605c22b2c8ed117e14b4452417f99062f5a0b8c00d007a3b7c2ec88fb126e05c43788a7a82e325042aa89550d2a239c180800d007a16bc4958535083e35f40bf8675009e2e942468ce30fde1fcc4d2871d0ae62f5c0b84535921a3acc1afcc8b198908f612d840682e3182451b88d0807b25044a9800d007a28440b8823d1b62174c2ea8b5b1dce185c006828f0b5e243445c88e711a22524124835f0cea12e620a8419091a010c0bec17d16810d7e36f86db055e18dc32b8837165505c6006803d0ba608f430b85d506be1bac6d1817112a50d7e4a9800d047a36c401e85d30c2e175448688fb1d9222e44738f8911a2334c5a1824910ea33043f6879d009201446d08d10847b0034779803c82e3243447d88b911ce2aa444f40f58f4a29ca01ec00d047a35444a98937001a00f42ec823d01ea15bc22a88b91b62053c4688249100e05c414540f58966072c1af8c47141a03d4146403d807a254a0b8c48d0c12064420a403d807a243449b85551916239c006823d0bbe05cc2d784b9106a20dc4158a2102e22d0c2468485082a106c22c8b2689730a3c2aa868f0b5e18dc36d86e30cea0abc2b28415083212340218b411db621d40f6879d10721e34118859907f6052456e403d92a624dc006823d0a6a1a3c01e84b88a6b12cc6f1828d05ea09d225cc95511a20ad437e892b1dae31b4444889f0e3a092c29a403d8b5e1d8c25c890d12aa239c759803d125512e6242828d04ea02a417a84150cea355225ac4b9126d08f611e800d0b5e36c430b84b50dd61b6c34f85d911ba24ec45e88d51582201c3278ebc91bb24dc3e9c5551d9222e4468868f1b9d1a7e4a989370c6e15544868ec911ce1a3c3d288348c4f11245cc46179362003225ac4b512a624dc2ec84b991723e24468814f04920a2a25ac953126e243447d868f0d3d08f625a800d1dbe17642d7823d170a3af425c84450bde254c436887510de20b44f986171a5624f230bc57311f60c0447344b99d7a255479c8937121a23ec4738c8b1bd908f625a800d1dbe17646c88dc5063a08f225ac00d1dbe17646ee8ddb047a36421ddc8fb126e239c7c4817f16860c0402788750fda103a10ac68f121a255447d8ec9126e239c2aa83010a72085425c87d31102185c1cc84ab11ba0eea11ec4b50479151648688fb126e2afc473423d891a388c75e8b851dce003476f85d91b0208f46a489531bce3884313423d84ce08fc37b821d1b462774009854505e20bbc11e81d49c47003477c8ddd9d7a254c6ee89369c4315547648de69c3f00bc7b048b391fe256c49788a311aa3cfc45944b98d1e2d0c43a8ec90f1912d600684b50bb238746c084b91bd138760cb8e5f1c1b0ec431a4dfb921a23ec3f8889e896b003425a848d1beb09a441844b58ade12d4703838b0b2e21541228df3840a36726f4c821130e0d026f1c4b308a210524d8cd7d0cea0b8e36f893f0db60b8c6eb89b09bc319447764dc5870612d4241469f91ce3e241808dff0d3d32be37686df195e1b6a6d8c6ed154936b649b86c1121a23ec75188e71d6626626d3c24f14792c5e1248b169b47117c545494b91963a846f747519182252c3a88dee8843368c14482b514fa10844774a7d864a29f26d1c8c3118a12846d14d7d9afa10ca6a8c9b91aa23942695c9351e8234aa6d1c4e31331352647f88c311f223d44808d490c1637ea6c0c445148e35f62188d5185ee165a6a4c8f90c722402693c61f0d6932be328864f07b925b625e8ba4927f1b6c36f8c191ba1165e2418e1d09150036006895086c312846f4432d8cd606565b3885c801b00344b68c7700c20cb42ed83610b2e1784508893f1dd216bc339885d10ce1d640ca8b6792823b246388948832b176c0ca86bb80b601ac03e4597865a00344b68c770c6e16bc2cb848509060dd43358d4d0d7a18244a486990d75165e030832d0bb6165c1b04a9b80ca1af42c289bd83b20a9a4b6ca9b00c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc4a441718ade198433289a10aaa135c37e817117823784210417192a605c429a84b4884324ec49e8e9f084224924d0c8c311de23cc480856f14f60ad45e08a7d11b1215e79a8e15170918be28b85150c5e1b942ad8033150a252430f86511daa1b72317c8fb09ae24344a98555125614d6332866109422d042b088750fda1fe43de8422818f250455480c7121a23ec1f9862f10ae268479a8e15146e3bac304876d134a14d449b8bc11395215e1f988571e6a385451b86f31dd618243b689a51b9e24dc4e5cb251171268626b856f1782268242bc953159e24aa317c5150a2e23ec26b862f121a09bc37688571e6a346c5b685af08c2310a42bc92b07e609bc3768c0d10ae1fcc5b686dd0b5e118431b89cb064a23aa606c3f304de1bb4147868f09421e2c585886f19161aa400c803317fa2c361628dd28c5f1bb428b851509ae18bc70a8aad181a372432d8b0c9b9328dc37682c50dba07ec176c2ed14122fbc1d28e028c5f243437683f30066215c36e8dc70ca23b9c40187f7197e098c3174acf87e61a3c3c587e909422b3c44f49a19342256c6e488ea9b4324dc6ef8c42818f2aa447d84d7018e2434629c3f30e5e25525e0c461001e17646088525020603e45e0472f92963d92063caa911f6368426b80c7121a0fcc6298dbd12a61b9462f85af1422322c4e58b0b0c6e1a6436e89490c3e1cba629c9530dca309462f85af188724dc47383011f3e266462987f6818f2aa46d085170a2a23ec4a986e5188633cc140890d0dca0fcc6f3888d0066373c6ec88a7119e031c0af4de798861b946e7889f0c2e05d424687990d6a187c5b34c4391a21b946e789371172185c62188069bc309c45d64dcf84ce2e042328680970317645c04c539056314a6e4c3250d2a33126e2c79914ee3e7a6d6c28302ea208c4454da191f63b24597892a9b3f0eac1f74d818d3a3db44898def1189268634783f3165e26845854a43843a0554521477183b2161a0a9c7290e5a1c143b88049045a08c412481529adf0acc6004c5580a2128c2044ab580a21022074c3f501d11cae31f872a94b71b0476b48358d263152059c6f10165146e2d988348997192469c8a5b0db6146c01981ff0c0e295417b85ac878f1bd42658ab5141105061e3814087831a4c1e047fd8c7a1ff2402c697100935563478f3a9a93158c75f4781849e1e02059c45101650976193825c812b12f404a42e585ca3e0a536c4a314d9345e3458d168d67104c68c441d8d6610720b1c55b02c528563498a14992f123c6f54c099812325a63ac50d18e934ae21d8f5299cb381c6c84a6f8d1e29ba091c50d024533762d88670879b111c1e64cc18a0e3a22623c4bd08292fbe0ee8d6e965f128434782e2948709ac6e4410f8566043c5214b1f80a2128c5814afb8c3e1602554c03d12a1256602884a31981139627286cf821e14ca2b9c2b70c861b3a0d5c03703550b8e5978b40807b003401e857315520b8c70a8d7d089a2562554ce150de212dc57d86b5172e25fc06580d10cfa121c2a7845b07120fb2171c03d0ae638545f782e312821a5462348778c3e15fc58f858085c70b8c006887715523b7a43bcbef007a15cc70a87d28ae70b8c01e800d0ae61bc443b8cdd150609c42b74cdd90ee00f42b986f10de60b8c00682690d0611844aa89411dd6311e4958ec9121a23444738c03856a29f21efc31f07bd2fbe171895493630e94318495985c628ca43bc2e3007a15cc37886f314651f4e4ac88d08caf05542c0457385c60034313867e8a5b24dc44f88e70a5a22e22b2c56512790b8e01e86e5001a19fc1338c5f16960b8c32b8572838308b4063c3b30f31020e14183b30f3205d201ec0c7001a00f422286830382189a01ec7d304c61f4c0638953007a19e46be403d90ee031c01e800d0cfa11343e9824708da2fdc041487785c6031a041cbef136221dc47988c3112223e414782b5022e020a5f7cc0312012eee2bf8bbb05f116ee47385bb11711f4e4a980c7007a0034341844d11f624ac2508b43051e21d43f6879d113e013c11887d3081d21de4d88877096a225a43bcc031dce12845a1887710de21e443d884313e6206c38e87c31ef62fbc274855b0c7227cc5b283b3057625bc3eb8ce103520dea601c8d712b624c466888a4977b0fec3824ba5875a15fa063c953018e243254ac28f1f12239c5a18bbd10e9031e063800d007a278c376868f0dee158c47d895517ee3ce454a4a65968629945674a9592563e247598adf16ed031e4a988d1051e031c006803d174a319c6018c4718ce2a541a382670d0619fc640c5431b212a564808a951149319e22f8d9e988f0a3c47d8ec9128225541a38f3904ce26ac34188831102117c3ce8d0f02ea2272063cba50dd6003433f82670cfa324c22f82cb0db637846e883cf07aa195c2a780c7090d300e47788c51226224c00dc2b500352e965d28952977b1fb45de87d3160d2e965d2892a977b0c941f9879d0ff21e341188f9f084e157402480ef18cd2a56027824b147a2a546db4ba5807a23ec5fb868f09422d045b3886e9733156c4a44b1f85ea2b067b38d470c092aa62308db2896b0a3c46484b5126105c644b888d11262294250817094f723cc47788c31202224415a8a0197ae320c52e47d38286337234fc6f713c500f601e8952838311142198df90dd6) (ReplayFast.packedGroup 6 0x2ef210bc0331b8e14b20d6c1ad042e0822103c4551c25080659e853682b305646ec82010dbe039471542019bb20b2c4ce898d0db5077e17a860682b3056428a896d0db60f54241848b013e123436f82af12a61ccc537415982b2196c71586da82b32e3c6368ba702b211544eb867d0c5a0644740415983d600b41038dc703f608045d386df0a222ac412282a9048e099c42b867b1d7a18b44a9815910da077c43a8db7126e38c441680431a920bec20d467b8626324433d8e80979b145452c49d78ba6275a5e0c62d032107ae5bf81eb0a2a0e161c28de483d731945bf86ed1b620b0c13185110dba2ac40f54bb98586098c6ce4bad8dda278a5bfc6ed0a2e359a5b1c64d1ad528963258a2496731bc433e4b358a820bdc4764acf8b9e05b41338e110b5226dc17b82450b2e19fc29f868295531934303433b8ca60cec2d24a9582de16aa542c68916721b2218ec3ad063929f61eb83db0b4929ee4868ec9084529e6292833d11d907de0fd81f70b4d07f60fe82010b4d237647d8ec9126e227c45c88dd11cd21561c58854939709bc412499791da29544db85a692e70cec4b949938de628a24bac5a90b4a081432e48ed8b52371c2d2430d86620c34410454187aa0f442d243658b4e0f642d4403d86ca150427e803c914b0c344ba487f88be315c2ef867c8fa7076c4c9857e83b7160c0ed857e877709c43b743658a820b34288803c859b150401e85130a1e0b341b288a50892265c4e5862d077623b434181910fa60044197836b07420fbc1d4887e93970b342a088a508923c52452c3650a8200f41668997114a1bcc289850f13ba278c2168cb50bbd265e1668541007a144c287856f04c61dbc2168cb48a07013c1184365859a38544cb838b0a060d947c38021003e18d24cbc2cd04c6150401e85130a1e265c5088033057e0e2c410842f1395265e4cb8541059a098c01e8683192210b417a8f6f057e272e12281fd1343081430349978a820b34131803d0ede10b46468f6e928f2cd45ba4913876218ca476c449176520364068944915711243cb437186e20dbc1d383ee8acb17643a842cd8ade159437e8541007a144c2878267117e22ac01988a502d20b3421686808acb15042b28a330fa711240358269150623b41ae84348acb15043e98565002a150451988ed80d609a476645658a8215943e9c44d1465159613385651dd6150401e84d70ede1a0c5c289550b5e3ce44a08ea9110620e42ca831f086a01ac519456592aa15042b287d3089201ac19784348f2f099c5d945658a8223b43cb85df15761f4c480856512611e5e2a0803d0a26143c1338913085a1e5c166c245059a07fc10383f69227150401e8f6f122628ca49ec81b0f41244e03580c7086a07fc10382f70c0d23b601e850f0c3e21dc7cb8a1108fe16144cb81d9107922fe1338bac9157099c5dc48a59bba250242bc5bb128114b60fd819e825f14b449540d181a204ba317c25b1599006613780188a8319a403f453587e629e2281c38b167622ac7b38f111bb513fe010801f0c6512d62c281910b0112ae133876e88430ffc4734113822614ca1ffc4610bb236ca1fbc38b0c0d0d960cb8e0c82e312844fc8a211aee3472063c2651cf501fe4a88aa9018e01fc0b8435f896e1bc4693407f89ae01fc4a0885711f60ffc54289530dee0a3c48688e71f3e1fdc52482df1172057c6d1889e85bf1bdc513413d84da1764343407f80fe12dc37886b51282156c542861f129101fe330850109fe140c29484d708da01fc16f8033128e23344a281e11eee37bc6f886cd095212ac4408a210f521d143ef87310f1204f216fc46d09ae14a4280807f0cc213fc2aa855b05be25547b2834706be220c2ea87f906ca24447cf88ea86cb3d944408a2110da18242bf82f51f2e25221afcf41120e238436689d51f3d0b7e23684d70a52140403f89551eca0d1c44188810bb21e745108a8505be235414181751b7a228a16fc86d0c122ec20b8c9411552031c28084ff09ae0fdc25b86f10d6a1ae40b88f3514120eac47d82df1b42243216fc45b0aa60b7c34041718de212dc35a86b903ba0a045cb82a701a223ec0b883ed0aa6117c486835f0d2a23b46e2836482e31bc4304845b08423b240b844218c121a5477588d70c3e24f440388bf0bb219f20b8c45b11f61e2c41487991702368c33e85d302e22c946d688a687ef2aa406389530d1e140c27f850109ae0fdc47d86f7084214d425a854106be241c2ea8f368a832f242e98347127912d6210868f096a17542ec835f120d14d637b8215096a09b4343854108b6004c019821b05de29540cf44b58d1e0a3c1a38cd5145e3cca210c68f1d921e2c401886f11022d0c1508a2b09522d8c4aa43f78a5211b403f8c531226231448886951bde0ad414184a909562f3c44188810f3a1e3451087a907ee100c3a2827904621cb409b870a86cb235c0ba88a482e3232c0ba889880ff230c48088ff05061a546f782b51be22f3c1cf888114421ea403f40c79552031c4a0817110ae2434330862f0aaa156c2b788fb16fe148426b842100e22f041b285d5152a254a210c42112520e2c605442192a61284532889e86cb24ec74f8365051e2f347af41718c5e14842ad855509ae2dfc2b781711b02241c48589110baa187c57d8d470c0105c6317856f0ab615540b889370baa)) (q (ReplayFast.packedGroup 6 0x104421944b9811e12e4288859d0fb512e6119808f133a14442a084bd097115065d78511090612143ea87b901fa00cc2bd8540870b14441c248bd927631ac45e4233811e08cc288833d0fb739ac21c428d8906121417a818d01f61f6a119c08f051a0cec2888233133a056401989b3097a1f524cec33d1a550a362d78159051a247e24684bd1e990a3604785110906121417a891f0b3a34b4146491f8a22275a0d0c4b30a023642047c1a1011e2184047864917e1068604781a110c3339474646b38c921b6c74681591c6212f457689b307ba1c020d0c5150a2e023c324884d133e05640d086b3071630f442a41a19f4623b2047c91f10c2023c0d0896d090638c418981da92db0bd42bf84ff0fa5247e43081a1097a3ba424182f515b9218604781a102b221842598a0d09060dd417a87b90dbe1b8c3778637060e217c59e8aa7190d21860478159123e123425e886105e616a44a8816d154e3c8a430c159123e12f4773848d011e06844b686530caa25440198ebd133a0b1c5728aa710c12b965728b3d85ee2582572c59705f2168c69e499d82b21c045c3496d923e12f40d084b8923f056404781a109060dd417a891f0f721b8c31b899d154e0684047815909060bd448f84850f721b7c380841b1c962c9a48fc48305ea05644b686e91986010c17b8961154e2bf430486bd05022544610803e811f05642d7891f011d12e60ac8812811f12e42bd81a102b212143dc818d0836105437180a90b3e023c2298056811f11a40478e6e8af715ec0c84add890a06340548a9a8973056479084b89367195470789738db60b1438044b982b216bc0d08483090a0dd417a84b9141a1f544b986ef13ae18dc183885f190d0c1e75e8ee7144220fc4a98ee5172a26cc1834a0d8dce25b225cc1a109060bd41ba81590b5e12e44ce863713af1ee4371499d9d7a3b9c643898d90be20fc4a4853b0be925ce5e686df01fa00ca25cc1590342120c17a8c4719861ee4234808f09721b8a3eac02d051906860ac87d5034225cc24684bd1dce3c24553899f12f719546b541a1862606824b9c7d502b2145c28a88ed133e2cd417989b51e8e169c661816b1d4d1f560ac85af0faa247e24684bd05b51f5628a8517006619543ea8313083617e417b8f468fab1f540ac85e30c5a3d640c882f701351f5632a85f90d670bcc17b8f47198512ee4b98032866b04845af41a18a2e14540ed858311da055c4cf89b502d631a20acc1590342209c2e686b30976194c19a82370dc512ee0d0815908aa173433e86eb104e0c2c25d46b38342056422a85cd0cfa1b94375851508aa17344138e8b09761acc20b848d1c9e37d225dc455082a12ec1f78a0c86d30c2c20a84bb07de0cc41b441a182b20684288867b867a394233cc16b0b5514b608a82d284671b8c07e848b03d70bdc2d241a182b20684324838b181607446ec8e310dca216404d41a1834205640f5823305e63e944cf423385ea0bcc60b8e050dbe08cc33b85a883d709a40ac8e810cf22f344048e2b02b220243ea41a182b214b400981eb0b8e19fc1898c910cf606820f5c15903d60bd4359898d0822120c13a897b123e0bcc476498d8d06060c5e041eb82b214b40098e8103d6145428b891f0cfe1b4c6fb8032923f145c28a8675006620261648e3e83d705640f58e49101219fc372862d116a088c15481b3132114b60ac845912ba14b20d9c1b31b7522d60b68e5c9013056433a87d5979a1cce74186de8a5b05640f5845918da33c434186e51d7a18b40c88415091a14b446a88eb117a253449d85570fa914b65a188750f3a234449b88231171072672484b90dc60b2c0e48de4897339240d6c6530b3e39bc019415982b214446a8415982b21b9437581ad08aa393c10384b9101209a433b8e530a5a22d4399897c916b0bcc1b8452d901209a4296480982b206b410384b908aa1a0c00686d30616213420a42078ba6081a25cc1ad097209a4185852c89730564372862d035a11540f586830322105400685150a2e11fc01984b912a514b60d684551d0112e675e84550d0616bc727862d032210542468ee71aaa21d441c879d105a07845c28937116a243417c82e3063e0fec2cc8135164a2b720d6c1590dca254c0d684b902b214b43698bf08a5b0c4c5ad41ad8972056437281ad0a5a099c33c838b0e663e4a296c4b902b21b9429685150da60d0442c88208e671234418452d82b212e40d6852d0d061ccc2088d908e6706b44c8801f1bd114b62ef867b001906b60ac845904d21a0c2ef800d0a2a145c36b86d3071600cc7c98169035a38c225cc52d02b21b94773873303d6202425c86750cf219ec3e0c313192112e646882990f820a643b78683142212e4125888b8492222a404c52d0e66003440481db132120260f581590a5a1ccc3728ee71012104448f41a1932205540d081d70b0d202600688d105321a0c3e0c24704ce12e417d86b3082e12345a188750f9e215c48688e71916227c3e088b88e671164134868314221054006851508fe0d04540452d82b21b94316852d08b209a43418191082a003428a847f06820be2296c15903d61b944688ebd12820a6444f824b0a5919ee28a85170dae00cc0b48ab1048904c609880cf1c5d14b65c2889f121a239c49b89491bbe1a2c68b8a9115ca331c17f8875009620243c687290292) (ReplayFast.packedGroup 6 0x254c4a082ed0fee205c42f8cbf138614cc297866f064e038403b87130ed61f8c66442ed87e6343a172c4d70362066c2bc8ee912be19ac42e8a77197e016c37482c50a2e14545c78dc703f609145558aad05ca0bb20d4c19b010e135c47d88e7128216dc69f419b8a2224344a885790362359432a82c503520fbc337866b048e15f42d78ebd15fa086c0b5819a87df06c432a84d710be21745108a7713860c7c1f78a951aca3b9c2e48ebd0efe3a8c35141a98af206c46b28655010e144426b81a90b4b19ac2d78df68353219c40d885d14ee217c4fc892b12a612841128d1c80e70384039876a814f0a2442f8a4514421ea45b48d930c26184439488030eb60fec5de81a9014d167642f885d1442203463889291a0e253214ec41111c616f449941b18a22021c0d8803d0b4a178c2ce8949126e155c34c88d11d9219cc45c88230f3a202443a86e5053a254a2cec59d154d178e0d885a5010e00f428888fb1d92252446889370aae178c4a48699126e155c33988b9029e208c3cf8809134a1b9475e85748ce7243432a84d707de0c7c58545e391ce167445c88d119a62c5a2d2c087007a19542e38df68b3b173c4bd4579810e23ea0d8c9510a2206c427fc0871d92252446889411542156c27f432d92be0cb20d8c9510caa06c404385110af215f60b78e088af33b244a488d1126e2a842ab84ff8766217227cc55707650fbe2e886788363021c28881b100fe0b6c19641b1810e144426b81b1091a13e41f7899509fe19546fb44ff8c5619542bd85cb0b0a076440881d319e61b5c7d044f992a213e42d7897b154d13e6335875f10ba219c53b881b125608964738b9114f5080e4738989126d06c61f785170caa08940d886d7040633e467985ad1a9a0bdc24442258caa25ec11285a505e63242112c5170caa05bc27c41b18caa13fc2bd85cb1536007c0d882251f4113fe28b86550bc605ac27cc5ad05ee12241a0cf871a9a347a16dc7d312810826335885d14ee29ea0d0c70905621e6a0cdc19b17e6082204ac24b1b6d021e04a81a1010d07263288cde82b316fc45c408782b20c2c0434159812a0d040e486b31c6200340ed81c9012a0d040ac86b3097a12344af82da8903257c240866b1272255c4a18b430aaa15e2240c8651076298c4a0447f92e61b8a1a0c1c9012a267c328884c8397008442a41c9812a106c1c58f46812b0254259850109060bd404a81cb010d0256043830b012a021c0e481571c620d0400681da877b29141d0cc790cdd0da60aa819a868317240ed41c982b225440ac81c912be0d0425e8a3e839302541de848b07420d0425e8ee7097e12340438987066239e4405885f08fe106451d8e8106d202340e4447f88ae19ac0088af8877b0d04240859d010d0d06043809502ad0a6e63b83bc843309ac5f6415789f20d0204ac15912a2055c71884bd091a021c04a83190a2e145414d847f1a8a00cc16282191e5e19ac33785af048e0b9c5f7877088ff055c25e848d010e025422b8e130b5e3c8a14dc15708fe38c4043809505360c64740831903b60d6c540429b82ae12f42468087012a115c70985af0bae3cbc3394157812a021c14d8156874b0a3c4a94157863215f400f84ff14d216142eb81568537025404383191dd20a6a04ac15912a2145c28a8033074a195404386d3012a05644af8862812b12f435a86b9012a33da1d2c3a5097a11fc0438159061612342ce895f1dce3bba3bfc77f11790e9628b8515074a00ca1cac39b072a14ba3bfc94d0aae24ea2cec33105f10fbe3808808874b021c1858515010e16741f7851102b2105420d857d08ae3d1c06a8ba915620bdc35e85f90efe0b2464683a48eff17746b9459d80420c542be43a58e021b7204ac315074a02542444087810e16721dec0fd0dc50d065be8484831b0c4c2bf408f977a200a043c08f031a021c4a087d30cd6217c51083410d1e2d041a6c48d1b210d064a9818d1532021a146c6e90721063628b851500660634043828d0ca22164043808f0a2214541a08820831b05644a88159031a140404385150a2e1c046ec8032831b021c25e818d0d6a1ae44bf80cb01aa122417a8cc2831b021c0ac808f09ae144428086d3071612f47c9846911ce250448685b70cd6217453b886510761f4442f87a900e212f47a38cc305f6122404f8325173e2b2c1a6877f0cc619941fd83bd0b3207c45a780ed0c0e068c13f4087810e063436c87b88fa716dc47347b982b22544043818d141a14a4047840108da25244738953128216dc335885f1f02292441986110c2623441268f70831b06342cec15912a11506380893e897308745f2418d82b2063425e808f010e003471884bf091a254c5a18875148a204c335866f18ee215c4af8247049a0554468821d0336261c6e344118b6216dc470418d810e120c17a808f010e063463b89d684672bbc4d68e32810f14440478515068208cc043847f1501021e11983130466106c28881590a0210542348055010e3d1c047899f0fa6178416480c68467023c0ac895f123e145c047815908220bec74984b912be2e1411944b99a9a347c603441182b2023c4af84111d7a254453a866a88230564146895105370a6c468428d8dd23112119cebd12a219ac42f882b1e35023e119808f0a222182119c233011e14441468e31097a12e44b681db0b2e))) (q (q (ReplayFast.packedGroup 6 0x1de023850100ee0b2436f407f8caa1b6a03bc07712a101f60238501090a06dc2a1843080ef01dc04380470dce1bbc68a895311f61ecc4684077810e011c377807709fe01fa03bc0470a023922023c08700ee051c023803d00fa02a4080810e8153011c03b8087007a01f40728147021e0e245f58981144901f603e804701520406043803d0b8e0cea054c1470066021c023803d01ca01f42e3896d00ee120c2458197122602a45d2802480fb065403b8b8703461b54023819516fe0394043803d028e01dc6ed807d091a121413a82f7020101f604380e500ee376c31b8047032a2dfc01e814703660404245848506ea0dfc18384d50eaa034c083805b00ce01f2080c62d01520aa417c837f004a04042e789608367011c0ca808701ca00f403b85a3036e03ec12282690ed1068e0ca807715ed068652c8032832b021c023803d028e039403b8ddb0975040611181b281cb01dc02386e50dbe0b2c0438047007a01dc3728a5903fd029e3d48c00808f25440238077014e039460c881281fb00bc1c240e5810e029c0238077005e2d2c60c8baf055e37941e889ed00d63b2a053c047028e01dc01980a701fa0394080806d13da0c7c1658baf0c6e0d342404101810e2fda07ec14700660b2c03b80a701ca003443b8047028e00cc03689ed065e01dc0a38047014e03945d7863712be00cc03689ed063e19ac42f87a90dbe040465b82f711a2122c302809f0346250407e8661050609f2080c5fd184d039603b8147021e029e03b8147008e00cc0538baf01ca196a07ec41113e103966098046814f040407e81b713d9025e19e89ec808f25440238077014e025c3278e5501c9025e04380a7008e051c03b810f032a0b0c48688fb12a624ac01984a107e62d0c5328875113e1fb44d4826100ce048404b8d9d1786118a0cac077028e029c7418cea814f011c053864f00ee0e2461686da814f24340238077028e043c0068877008e01dc0a3810f12be15e40ca86370342029c49541ff828e00ca053c66b10ba29dc172886510760fcc42f8a4913f22d2c6c88033014e12344ca80dd063e2c0c0da84270b2a166c01a855517f6232c3818ad4834301dc0a3810f1281065603b814719b1043e7418e8c814f364466b8820808f25440238087021e051c03b80a705861b8c32d890d11f60fcc4a081a1032a19ac45287d283433b9c5c2895f1971029e087857903423b9c4868ea312560c845328251014e227c19688b8814f252475e89370aae0d82023c951121a068402380a7064e19bc1f986fb154223240ff88ce864f029c1f98047021e021c2ce41a1821e254a053c10f1dce021c23688f311de23fc47c88c3064e3b1456884a5094e0934144866f10e2029c30981a10a550c9e0a380770e022964399410f80ee2d2c4a888d1021e021c5b3885d15410b9619382e4821f01dc5a58047810e23ec495890d12a22524764869911a21624669824d15422564087885f10ba38dc08e89f9149229dc2ab855f113e08b449b832d009222e43838d110e9a1f1c24f8063160e10940238426865b36340b682ed1cee26d2176c16d18d10b9627089c284130c04547415992a2056449b41e192a206c649b85bd11cd051e0438147036200f20a3c951028e19440f0414780ee00c40a38209121a3b9c01689b308fe00342a086371ba2371c0fd8e851bca0dd417a82e51d7a257c4c6866a85cb021c1e48145086211ac1b6801104be0da45dd420980ee07240168077041206c4006893f0dd237941ba82f511a2252434c8aa11282156c66f863710be20fc2fa86090afe219c3ac88651076250466f8637010e257c2ca831f0d7627b2104c90d028f01dc0e48087028e06c447d894107e6254c495894903ff156c5974147828e07fc77488d083ff06c420f808700fe051c4af866b11a232dc0ca4147883e06c4043802d006201dc006807f03fe051c4a081950cd619bc58787d30b72091c44f82091171065604381948413003c10b8cde83ff01dc0e48087083e06c4196807e83c301dc66f41cb850a1c220d8c0771c91066e34c85571615051617b8de480ef267c03b8145010e00f40cd8d390dca19440b785a70b8e0e2c64781cb1ece38347c341a98b9e2d8a0cdc65103fe0fda0a2c511121a05142bc8511010e066c03f82cf03c2135c1f9892b035212840d8866b12be158c5a18b2f0ac221d43f687f90f7a270a0d8c68f00e506a603b8145196e254a039c4a110be21744338a4513f229dc40d8b691606270c65f852f0a660ee4039416195ae270a0a2c077028a1c046ec414580ee066c0a2895f028f187c7ae8e5e828b15e403b8511010e066c03f81e109ae19ac42f885d149229dc16482091192231446683f3138632fc193831f00b606c40d4814512de2d3c5448b131636051c61941458cd6217453b8cbf00b6217c4fc8b1f1f3e219c40d88650e322924070805f0bd6223406388a7183a1c244c28723028a0582104c077010e135c288807f0412243418f82c90cd621a438e885d14ee078465f805b1256250419381a90362334c658811d169d06c61238e7b184106a61f9866b10ba29dc2f38a8f05f620820cdc95100ee19442d28077010e144432884d710ba29dc53d831f0bf101de04381b100ee00f43768d6280ef2544288890d0336021c0d882cf03c2135c0d483430af20b9449589491f12) (ReplayFast.packedGroup 6 0x1b72114c9bf0452102a3d0caa518ea1e82285c2c3169631d436e850b03f600ca3eac12b08ba154a2aec55d1005145e28b88908f73255448e87b3921a13b45e741978d72065c35b47a18a1600ca3b4cdd71bb22e24019410b82161da23cdc6b5192a1ada30ec8470c391e1635b86b90c561322286c50b0a19140602d85008f071b7c36e8c770eff0f6c0d147718de6289a10fc6eb0cf907e617582f103f2087a3b4c61f13b21ad406c802503b20c42312c5cf0ea1042e31286b5135e0eb4085450d8a1a00ca3adc2651cd91d5e124814f0e9b2924117473f8de2368a39bc6f10d691cce32589ce8e4709bc5014713971a1fa4381c8d113e62f3a380c4ed12391bee3f686e391ce2e3449b46d789ba2cda36ac4510eed1b4e7568ea88d77190c15d86ca842f397401682168d6710c428284a7886a129c21846ab94fa23b2345c64906ae370a33cc953123a23ec6248c5d09322bc2339c21d1931199e2d383650cb918e64aa86950d9118460198b351591181e0d8866a8bfb0ebc20d45e38256117410c40cd945a0e242878483019a192c5f581d112fe38322edc2eb05de1cdc7b945a5923a243444f892b12a6136408b84930d1a2cca2d1c44f1a2502ee2b080ba884b10942a4459d88a6049205fc1490002350411580bf0f0515f634a869b0af3235c02388c686af37043034133801e328c0358b1101f204ca11ec4ab117e1b042ea816d1b1a0bb41b2831f0c6e08f419e82f305ee23140ed8357118e354c2768bda86af0d5c356823f0df90d5e24182750a7e29e204dce31013508f645f86950baa16042bf815505f60bcc18982f5041a3634461803d119e233446386390ab60fd404c823d09ba0d5c37888c88ac31b240f986cc8aa317543f945438bae29a22a0c3f901e914ae019850b1ba9149630f86b50afe0eb4533451f888a2ce228bc301111d1456372895486e330441b845118dda13be5868dd71ad200ca1cac4dd179d0ace1ca840682231a5c428410b8c3e2fd2079c1490b42200a053c11103cd011634d80a302160acc277805f014e03ca020c3f9014a0174022881f00821e82280cd2909da2dba27fc26309c30b0c12244d59b0e13140ee8d4289a3114c3bb41f597e607d40cc44a7885e040c47644a5891e137461544819752065a074c69301d21b2223fc253045911ae19e8d8c88c715242a8842581a604b2210c6ab0cd504f637b845b02790c465f780d90b0a0eb417a831100491046023891c864328844fc868d07ea342c3518407038e02fc1ce8729003a211c4fc8407073a22a4190870487ef15ec6f143ef910a29ca1efc4510e7d072e14381ca87a3138c52e89d513850e3666a804702d70e340b588ee8793317420588eb060224ea1c6c16b168d0e164498905163a23121abc8d50932230a120cd7106ae2ca2110c43f1c9a064e77d86f10de61b9421f8677044201ac6528b2906fe0f5c4358c471586148c5968ba103260912110c43f1d020da421f85d50bb20bd41c285cf06fe01b477d86770de21bcc37284d71726148c0188221082e1ab44b38eeb12aa234444f8f7b11121c745eb892a8443004c02b801f0442056c1208198870b060c25e838c86ff10fc3c2436d82060da61798e5086c316f4335434d88a22ce219dc16d13a5044e24a8112865f0c24490892f091e23fa196c6d71cf90c9e2478c2a8643279c30c855f10050c1e2e7867e85f3250424784d913321082173c95318922d02172c46d08c2116447388fb0602123c74842c79b822682154c1030345090e38987cb07e60cac2114239801e09ac111816d033e067410e815a8447297c6c682c1136d07fe01280651755073637482c705d507262aa8afe836f0b0419a41b382a600ca0d1c51f008e14920cbc3b109a106560938be680c3011c030410182d60404204416b87ea0fcc481415382d6086c0cf4147923a24ac690890c821f174472541018612123c49040fd806200b410d819f14aa0b9a07dc95111f6199c48640a990be217443389f914ee206c5838d310a5e0bec1ef4087879e0f6c2a8407f9426372c6fc407d839a397a03bc6f51889011e04380470a0201dc01e86eb192601fc5e68e8280ef254403b80470a0201f46ea807700fa376407d407d80ee011c37786e700fa254c46880a910ea03965228aa081532cfc246897c80fb021c02386e70dde01dc28080e500fa24344a988fb1282234412682890d1e19bc4388e3710be15542ae8a2114922cfc254822b038a02a203ec0470a020724666807c81cb3a34164810e80fb011c2808c81148d01de4a880470a0201f403b80e518321b6a072c949121a011c28086d9008e140403e8077179a039434e8ee7010e1b6c4a0855b01fa12347be887511f60fcc3c640fd87aa3e54023407780ee01f407dc0470a021cca04bc6110c261cb203ec9490202011c37780e500ee2344345807d013e011c3778501012e003414d803318322ebc68a82af01f6110c2a180131d720f444f682390486397442b866b014e217a07dc0470a0235f204bc07d01fa00cc07d80968203252402386ef11a2039403b824d010e23ec1448ec90d3a3b9c337887110be3af43088a211492369408081471a1e25020a3c08711f6194c176814682030a2404388fb008e140474186e30cb604040a3c7571171040619687b281cb254c02385010bb502a61418cbb02a5)) (q (ReplayFast.packedGroup 6 0x31bc29980ed0ed5039e00c87ed05ca084437b86f112a6386417188fb11a221d4108895512f20a643048d0b123a09c41e18bfc80330b8c17280e70de6254c12d86f71256243447d8d1d003224dc18089cb11cd006617286f30dee3e2447d825b04223acc4958e1912a6243400c85c702e21fdc40b822481cf084412d80e7126e171c18e827118ce23ec468892b123a123c4aa890d09da1a4c56f87b884e3171c172821112aa0d1c138876f08be0a7c37e431d88b20c72073c21112aa039c47d84a7068d060e22c81eb097a060c02a891685c7129c17140e781ce0c04473834184d22092073c25b121a0fcc46882e504222554038840b00920d044a986f112563acc34a8cd3056a2f3c44188810ff228d43d48ced0e1e09ec0738b4c86830b9410889550d3a1bf422f8341068d0b9643082e39dbe0846171850312a608441378d651a3606b616181ad0db90846172860905c6140c4a986b7008e31b439f821085cb0b8c2818953199e218412d8569154e24dc47388b9008e24746368a8b10a223ec1728301186a1fba2b4c5c718bd140e1718da305c6011c48e825b1256124c28188d104de31946cb88fb126e0b0c69c894916f221d43f682e50d0a1b8a281c92b008e2474249868d05c609a463688fb0a0611846cb83ba8a070b8c63688fb04d2011c48e84930d1a276c34385cd07771bec518410191f624744a9892b092627e4190810085c7011c48e86e512a61bac495849304b6243426c86ed11a20b8c230845911f62cfc43a88790fda1fe440d8225160d0b8e1718937063b09a44ae42e3808e247437289530d1a1bb446886eb1256124c51888750f3a1fb412d890d07f2208c45c84a711f62e3458386750ad20b8a14fc87703d5096e226833d12c504360828996819b23ec4aa80cd113e04342e785d5128200f449b8555123a1a4c52683f504b503362b288fb019a24741fa848f12aa1a4c22683bb126e1b8c3f48625128215543c540cd889a0eec01e831d0a3603340d48032821b099c47d89550a52227c44a8d1b12a638647c488ab11ce004c086891d007a0e945a188750f3a140c0a18848821b137452687e913f21fb44f9881710ea14cc685810d053e02ea44ac52914651a86110888a8ceb011c48e88e7177e21d43f686750f2d0be617c890c8ceb118422a889f149a23ea2d4c5df0a3716a40a281eb0c5a146c2d785d90322011c0f58de312563af434c86a110c624346b8848d0d4621d4437883913e625544a48941176e19d457a4863970a255479c88e707de250228dc26703d605142d48047112a24ac445890d0d0611544aa886311ce220c41c89371e72146c4a04895828a1144341488b887e1cec341888584da1bf2438c04712a9218e27186d28d4307ac4a9467589ae0c7c72845a9828a161e25383d508aa12ee00983ff8b9e0ffa253c459068309c4678431d889a01a46974145828a0c74138803d0b9e07ac023830718ce1bf210ac4a714ad051618e803d0b9e085401e85cf008e05b41a0836514f2173c0b681450b510ffe1338849156e074c0ad431d807a0cc418e803d0b9e011c567834194be00bc016865c8663173c19e8960863b00f42e7896106620afe23283d483d70c740f584b7057e011c1a08a32863b0afc0f584c1096e265451b86f31412075c13180f785e20ba407b8d44857f07ac2608995068200f41ff86750b0e3cd451b86f314120c740eb82f105d2048415f84ba8b0f07ac25b83ff098626541a0803d008e161c35085c70c5615fc179897514fa261a350c94912aa234449b8eb31d922f3c2ab894a8ceb011c1388ede8b0f09a401e844d0c4a01ac290c0151d990ffe02383ff1dbd0f561338cf083d707ac7c38341007a0f540f585c7091209d424180cb0d5629f4679833d0de2068a1eac1eb07aa2ea45c186bc87ab3e1c0f5c047068200f40f58047068200f42e78ede83d707ac1ea865d005a2cd21a0c0470d3212f45d386f10682311c6b88cc308b219d47a383750b0e1af430488630c56264426b85211eae07ac4aa8f391d521a844404863897a0d046618c4708b2218a2c3c341188e11646618ba70cea1bcc35788710b0e12f4431487181aa26f21a0c313097a3a4c17a82750681218e02b8d571a3d1a6634c80471dd52186138830690ab14a419788e70f4a24da428c73f1255202e37b892a86130c246ca8a308a2f2b342038517113118a637b8628884b24744e4889e810f021c1e784248fc703dc71447e199ea126c4cd87548ee31dc4445888c8ee3093c12588a6825b38a4405812c8ea3247444f8cd3149a27f40ba4481890233e2173c87505cd1bee37d88748a9b33e424082948a2b123c371433f9cca153210bc22111f6175428f892b0442085c01e891d0baa1d4444f8771117e0fd4247851509ba30ac46842178ee236340b685d5067e2d543a883370026099c10b477d982a3d5a1bbc37906ed1c9e69c8b71020a0f4c0d140b388a202cc340408981120912160c03300ce0b046ce42958d6e08465cb879a801709243f087e30e121c9c108800b03161df45248294909b22441fa889490672e1434c8802903f293444948118dba041436d480d915a201c46246998d321a6c48d44a78892173419b8a4f07b6129a405ce290042034c6fe43dd87ba1b7a404c3f909b21a6c249873d168621d443787f90f76292c69047db8efe) (q (ReplayFast.packedGroup 6 0x406167807112a6040402388091239040629480e908ae3e240668953083e3b2447d83430016254416789551d6601cc335866f02021fa44378409044e1a9a080c9f314ee1d745bb86cd0ac2270c67680ed0b1e090a039c85d00e627cc2b040e981d2005e473800b12a222e42e18529083e01c408089411916005a080c26111ce002c4a888b90b8614a420f82cf00e219ac1a3885d12aa29dc023891d028e34c402d831f09c205bc40489530dd22d2c0d68c510d56282409081cc81d3002c294841f12a209ac00c802712aa3acc0b68695013a34f43ad805b011602d42e582ed06ca054c458865c816b239c4a8893703c20d843fa885d0c6e29dc5e38f1e813b0abc52e8883148a19ac2d7822303c1009e00c802712a6011c48e82cf00e22022013cd650dd209ac0d68e4a8033239c645800b12a225042db8529083e01c400bc66b10ba29dc699891d008e255475985b70a52107c56584290cc619941fd83050cd621744f98a5b0ac203b45a7400b80e200644a0800b11ce005c47d803d123a0fd404e844d08be243449583251a62123c26c87f70ff226644fc8819126e2c1c074826f020214bc3798349004e17542a88c091d61009e473803d123a136447d8941091e266449b802704220332013c8b9128216ec16788fb11ce00f448e848f064a34c43fb89f9160e0bf43fc88190ff620ec40084d90a6a0fd427a855d016a00dc3828767004e028c0c94027804e0f8408c853081d3005c47d800b11ce027422f892b089a243400c803d123a123c4a083251a621fdc26c8999126e1fe444188d101d225540c88de10b7622e447d892b121a247424783251a621fdc4fc8b0705fa13644cc89370ff220643fd883b0a6a040429784e507c2064c108c10b0d31064e40083f509ea11d42ae80370e162fec3ec87390b3618ec1be41918dca0402074c4d91ec9027600c8017007a247447d800b11ce03a40c8895510a209a424784dd140602742558713126d027607482690322255400c8017007a247442884dd11f6123c00588e7128200540c1890d064a36a429a87f900862064591809c832303a43728a8a81d303a400c8017007a247400588e7128206443fb8193121a0c946d48d3112aa087c495419381d22aea0c8c9f90032005c01e891d11f6254c24c817187ea0c8420440e981d205c43758a8a82e3005c00588e702e2243400c8941007a247449582111a6505c6074817111a2006400b803d123a23ec4a98499019a002c0c184ab0775060e03582690a4103a600c8017001603a42f7892b1d9e00f448e88fb019a0fd442a894081d323444aa82b512a623444aa801711f6006401e891d093231bc43789f3019a33fc366890d09ae328a073c055097e105a066c9530d1a104470c401781ce31b41348459001603a4486806b19460b8c435801716da0cb456180151659005e073845901d224344358c6d05c6328c13486830016005c56186fd165a064c00a401792aa039c22c80e9121a31b417182690d06280c66d80cd0baa005a074c45904d21a0c07489550306280c70c8fab04b9060e074895500160064073845904d21a0c63688d103061cfc7d582e4830723444aa894111ce24ac37e8c47123a0fe43498c0281d331b413484590016239c00c8941008e1b945b689bb123a254c468892b0d1a03a418140e788b209a43418c6d0016239c00c894105f224340738a11123a060c4a9868d03222db44dd80e911a20c0c495419188b209a43418ef301cd060e00c845904d21a0c0738a11123a250400582f9121a31b447386f310a21b944688d330ff2220c3dc40e780320be4486845904d21a0c6368941126e039c2aa86f30de21b947598955063a24740c186af03210c761fc872e81cf002c00c845904d20be44868c6d11ce25044a980e7008e2db44dd80e9123a2344495868d0607253c69940e78032116413486831c320974468895512a60bd449b82f901ce243217cc06b06fd039e17c84d709da039a17cc941056a37bc17c848d1f26247217cc55510690b96005801910fe1bac4aa895308b2378c48e82e3121a13b420a848d1bdd0b8e73a8ca284bb0974066826f04e31164341425d88b21c8a120c4930dad03364a9800b003231944aa82cf128224dc2aa88e70b661164038876312560334486886307de202431b891d10b2323c25740cd8ec6177c632845900d6328c4b1837f191a135c7b78b9305ee35c46e68c0b091a251a005c0190016033448e8047007a1d8c727856e844b0fd447d40cd80161184066817184de2db2066c0cd02e215ba108c1010fed05c6230800b04de1bdc34040cd9b7a24dc0058019179204f472786ed125623ec06682f8801711843cb800a81d3011c3758e24801722e41a389551b7a24dc1348047123a002c34788d1003225041248e41029e0fe41fa828b121a23ec24682411505039e006891c8017254c005890d0aca039c612400b92a6309400c8171007a247420f8ec911f623444a086e50de225544958eb30d260974536848f08c20d0c00c894100e209a43cb8dbd0d0622e449b85af029e1554417830300160f9464b8817102a1d5c4f980e882e31184636879701cf1b9476f401985c6096c10880e71d6624ac00c89f9102e1fa44f987ed05ca2554486807111f63b240b889530de63d920b8ca7719da21d44f9868916d2128452e85610eba) (ReplayFast.packedGroup 6 0x4a63758129063a2502094c45b11ce011c48e845111f604a44a48497088a1bac2c4855b097e24dc2d984cb12a63af424c854489970b8c36f86371af512fe09489490ab6125c22d8047123a11443608445071a1bac08888e70b121fdc41b8acb09ae1b8445f863710ae29ca25dc93317fa0c046ff86a8895f2ff424c8abe892f111448644618dd60c7671f831c888f116c2ec821e82c7001c41b816282e312640b842b985722f62217c5091af107c62cc81f10b2910ae21f82691d01103e21a843100d21aaa1ccc50d0dc10d563778ac4807300e42fd414f94d619046814009860216f43328d851312053c0a881490f0e1c84394839f0732103c1aa804f001101862e58060854319ac51182a0884313cc15c86cc88170a6468543ef8de234ea184c04f06110f96265872680fb026c03e858087b3173c73c8c6709750f4637880b28787114450f43899b220e2c53e82750345058e0b18388830711340c143bb9b3e29a21d8c493072f13645a28d3287130c941fc87cd0fee109c275805f07cd0d9e56084b486c71e8c4bc4161829205844f3435f8256098417743578cc619845798dae841b0e0410642e98586097c174434984d63a3a1a2cad90d950ade32182b70d950cfe26b842f1a961b22071c4e901c614ca190c4e91b1505c64fc817082670994225813282c3198c33289fe824f1b9c0b08126863b143436f430d99de15d40a48706860710f470942fd87da0f2c282843085f3111c65142e5868a101a171c6e50db9050665d8140809b01343f042d78d821b4a14dc047167503fe07f829a80b3192402c42cd8b520182163c6950d750a461af81ea84df38540f5425d82222522043c6e7010e3282121c48f0d9d08fe1fa849705fa27ea067c4c71566033c19f42398dde37643d04227801e2592108c24b03fb002c44f41e58016064a0e6c00b08c906b65d681938b4a23420c5c12902c33764165852a82531bac093c6df0dba1944286411f923223da04dc6230136049c023861f02523864304811f02c2062c4ab892d11fa228414784a1009e2994663890f049e11ac45d418b808e04a42b7861f0252011c09381610c46171c0c581a90066064c0d684650a2610aa0d6c30d024d064e678888513b5062e1c4864b06ae0d920b0c11f0016254208fc0470252187c33486f9024e38643118a8d0c4205844ad892f11fe3bfc4e08d8d14be2d8c1ec8033031622cc4518223023e097c28e811c8317363418f816d08d624441e882af0eb505860238129024e15bc31086230c3e270430480471c3204a44368875148a3e245698ad1113e2344111816d06ca2d8c3ad8032824f011c30f81291c32188c546860902c2062c4a98955125625041d288fb1f123b7c4368ad1084221d44378879023a23443e987ed0ff227cc40d889f024e040400788a90d7632a43e18b1503232d3c676890c831738c44a9894110da21d45228ad3113e015416b87d30cd5058602381290c46254404d82cc8253188c04d81910316011c0b0861f1c322a34304819312a625444a0890d1d923b7c436824d04a621d4468889f0ff229143c681290cd616343e9842708ba016c10c41938322062c02381610c3e386454680b10c12254c4aa88fb12a2250456386a516ea0a4425487290cde21744f986bb121a061c61d8b9d0e690646311823f07163ae20b0c62302c2026e1c5831301350586023818b0c4608fc6c8838b193a135c27e82c70c9a064418f82ed0b4e3b7479285af02c23cda0c8c8210af616aa0c5c623047e36441c58c9d0daa00f42e381fd1551061e1f9875c82031174225892b020224320a3c12b08ba152a074c3b105d60ba406981d70049038620f852909b2104475940a98b7e380202cc1d10d15008e074845711f6016442e8a77028e016c433881b13e6217c4008101083e3b2429480230152255475980e1138634f40b689410a721a542c840a9883e3b2447d82cf00e2011c5a5891d09ae123c6248a4b0a65008e130800b01d2115c47d805910ba29dc0a3805b13e6217c08080a90046061c0c58edf0dd235940d641478a52107c6768871028d062e49b841f1d9223ec0c38edf1aba011c324891d18922bf42478c7e830f061c37482c309c237cc36e4187928214a420f89551d662edc0708949048a25fc68040e1855e1a5452e40238152098402c88671036217453b885f13f20404074845711f6008c22b88fb001614a420f85c900c20d9c48e814709b2123c02d8b030a66010c63040a984c2016442e8a7710be27e4074845711f614a420f8127023202a448e814706ce123c02d8d99160502a6058819111720164433881b10ba29dc432871910be27e4074845711f6002c4a88529083e01c408c8251123a051c26c848f192e02a469888a90a660e5c00283b919f603840c5818703ca2d3a0c8c8b900b203a422b88fb001625442d785bf126e046448e84d9091e02a41b18c908233011c76f402380ca07fc2bf802305f62c1c2468ec280b303a400589510f8a22e4007841f0a52115c08080591d66255433782470cd616bc764811900ce06440b6815306ca00ca0c8c5af1282257c63d89490c3e2ec208cc9550b5e002c64681191282257c63d894915f6187c6a38ac11c8e180208cc16d0472091202cc00b12a219bc12386e905862d2c36e83db03460aa409087c5039a22e415280591785))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac24986c10c8e212c01580b5105221bc6c18ae90d5205341498730816b028c017892b09be124c3d387bb08f617cc7a4401982a602ec2e385cf01da16bc34c89370aae255431f863d03fa239c45c891d00322a5c4d287ef016a12643b188fa816b239c3b18b8d11f5006649b8ebd1256124c5df84dd003202d443c882d029a206c57483210226262a0a9c95311a202ec2e389370b9e3af434c8363117102ee4a98f3901da16bc00581fd129225544738941008e00bc48e892b0926054c49b80bb11a2287408b828911f60e5c548890d05f6056a05dc6370175054e79c89550c6e02ec07689530baa22e479c8955005e24ac023891d092607f4473894111a2045c1cb890d04aa002c212816311f503b62e68f3912aa254c2ec88b90ba624dc75e86370d3202ec1b188d081770b0c65e40b59d7a25244aa89531b0625ac5ba409d813a123425984bd1c62254c02389550716323c31b83a5150a135c7598597137102766c8838b1f0e0f4c13a8f471d3a0f7c0d140778b8e15fa013c7ed010d006640c887511061a9c35181c70642137405d401784ce0c1c0b686fd02a60e24333400580162544002890d1652329418f83d70b263a1419e815d12820bcc17b87d3002e22e42f08251192227bc49b4017965232941eb85931d0a057419e806b191a39fc7b7865f150e302c58c4005801625441308017123a011c4aa8027000a24ac011801902da1a5404e824500b602d408c80e70b960c4c032857e800b009c00b891d008e2554473800b12a20984294845300ee12cc066811900b629fc00281b10cd6219442e87d113e61b242b086cd0e2a0abc076824507ce05b464541b1801613440f04119819a239c4a88b9f1282046418f84290ff21f9c44188670d9219ac31b82ed03c104660b68d8d0362352c3fa4027802e046448e401791ce002c4a8826107f2009c45c8015002e170c495866b0256114c38f885c804f002c4a888e707f207d44a081d510ea220c013892b08a6082a013c46d0016254447383f903ea2504624826103aa220c0b6802712aa354c04e8637048a0bb402d80b48417082c24684c51e59082e095816d04c2105420b830f05e6015401285ad043a18dc1aa863883eb1f4c58441d58ff22914211866b063e322c2d789608357164c0198aaf02d207520bec5b902222c020bbc3430c0d052e210873515b21d8203cc627008e012e0fe88d10c4e00bc4958cd111f6045c14c869d019a002c123891d032627ac249807904ce21d443c887b051605f415888b9106210fc3e7881b0e3a052c021804b103a05dc20c817902f6239c17d8b5d06a21cf41f189e08317099c1a341638626056e21f8e80825b136427185788003014c00081aa82530c642e9845506e60dbc1e583ba823f174452f409589b20aac6904087923a29340fe407f8016111403f80870a7a131c72880570e95021e6b882f300162acc6b882f500fe1bc437b8445005e37e421a80570a0a1424010801f006618d40ad8087046a1a0a043c043002619dc04381690332227c0fa820b03f6180c75e811f12b6025446b411f91a20a0c15a824b045a2944168408780861dc42ef85f90c9a254c75e8db680ff01fc6fc85090a0a00cc6958445086a1cec2d78681001600bc31482670476177c043848d098e131470d805708320bec2fc864d17fe0cfc6024087801611146b88ab31c16154c74c82fc80ff1114340873b04ce0cf42ef402f801600ba020c49d0e5900be0208f8f0dd6062c03f8507005e010410f85d30dd610bc6fc812d0796118a03fc6eb008200bc4ed8941121a00bc020821f0ba6239c03f89490d3200bc020821f0baa174c37589db008e14a408f8047123a021c4a9411f923a0fe4687811e810f010410f85af0dd603bc31b854080ff1bac020802f13b62e644a0402f80fe04a402086eb010e195432984610a1a00cc01787e2810f1bac0208681043e01fc13385de80ff011c03f82d902d61bac22382cb0252021c28686510d32195449b8163098a33e216cc447059604a4043850d0ca2195434c81a1126d0b2e0208f8e810f04a402086eb010e32bc34089d10dbe0b641f48dd0810f04a416580410dd62744192818b00821bac6e88c771b46021a192c6eb0082111c4e8807f126e011c0c5869902c50b2e37586de82c70b2c0b1407f8dd6141c03f42cb983e068646888b91c8225020b1c90912162444305880c82531bac36d8b8f0a1903be7398811171e00ca020c04102521bac16482cb0a1a0682041c5550602013650387e48083111448681290d821114228838d08b6117c37580470586062c16486990a1a03bc36d8637008222fc133867f0b5e33e40b1848d009a2e1407a8940809b223c460828304961fc2020c1290592143437586db0c6e0b2c01983b503161a6416186c1088a11441c6845b08be011c42b81631282010444788c111ca156c04140418ee203d42ad891b113a22dc4678007050601140208da7009a1fc45fd839b19f61e020b1c8f711b223c4762854081df04a416482cb00661bac0c582c3088a114422d845f0a5203bc360838d008e047c4a0825d1239047e42b8941123a227c473894902c622e2077c3b50d321b041c68047117e20cc3fb8eaf008e1fdc41b88d112a60a2407788e311ee047c25d40ef8d82239c1c68b85064a109c07789370b6623ec0f884af09f5) (ReplayFast.packedGroup 6 0x4a402f801084ab0c4c21540d78bae133c03280d684a3026c1b342438d5a3dd44bf423781c224320fbcb0503ee22d211acbd7113d017e02f812884632b042c241f993be1adc2668a0883eb00644a841eb8c6e0bb479c41b98062097c2c98a7082632064098418b852e14b20b8cc090baa042a0a3c701121904b6464812d118904de45c87dd126d04c62b08b69139901ce344807282330bc40eb81f88203174419b844b081d03f622d8a1e81e7013c32240d79a4605545cd408d8de2023205ec8ef091e241204bc4a9187101f6095825f08ba175c2f1800f17ce290c033818b004a035406b80fd00660fa4608814680c311646528b2d01f204c2020c4dd1d5100ee1858414805300041288b008003025c4aa80290076247410580971dbe2884436868f051e1a9c24680010c1201042b180bc808324743048143126e01842c0403b8002288443681c50d1e0a3c353839f00760102000ca49051e08c4115820b0f522884347895110da1a9c129839f018201f45fe893702e2179438887310e521d243c480010806012411a407d851e2924115820b12a2094c44f8ad511a208c4510868f012e1a74353848d1dbe010c12381371f1223ec09583cd0806243403e810117cd01f61478a210416025c34e80f31dbe21b430480610afe25444aa88e705ea06e408c81f500b62504646816d00fa199a0dcca210d1e0a3c353848d15cd04de20b84570882114c091ceb3000900ee510868f051e1a9c24e886d073e1ea409b803a812f28841478047012e03ce48e8d0b11f5025e5248a2103d6048c11b8c790d1e0a3c35381b910da0e7c4e281c5003a211c3968529080212b4468809701e6186201dc03b100508de10589508247082c4a881eb0dde1e84091894903d61bbc6ec412383d61bbc34e8237048e094412988b9113e0b0c095835f0bb60bac5e5821d02460ab42868033073203641e7854e846f29244e28047123a025e510868f051e21b4353849d012e0e7c3d4868f051e08dc09b8802846f1a3c2af8613046d08ee18c841a846f1ea42f68236826f11c42d081371e9107ae02381ea846f028413e40f394921a3c147824d15aa356c079423598b6200a0b8ca2b126d00ee0e28e61007500de10f803714420a3c0b889231a1624020b8c21f14421a740178170843f011c01b8954821b29f408642118dba2ee432782a883d728840f5420b806e28844aa8047005e07ae495834f1239057e136876e806f057c0f58763006d07ae0af8a210d1e0a3c0f585631dca24ac4f5809d123907ae495893702be0a3c51089eb0d1e1a9c246886d0c12292448e81eb02eb0c4c20d40bd817a3b920afc15f14421a745ee415f91f600dc0ba803d1492098c37b828f0cfe173c0fe815f117100de01b88d082eb02dc48e4171865e2d0a05bc17111f500de524828f006e023e47d817503f900de5108bf918de0e7c3d482b514de02dc3a2828f0d1e29243ef820b0e5a1d1c39887730e5200dc021848d0d8210045c580530496271409b808f02e63b7a047c03b011e2432105c211045907ae0218231028612d201dc56b0075076e37a839083ab19ac42f89f9115227ec62a8b52838f0c2c02b8418836315fc0ed8632835b137c12141a18ab21e2a0cdc61f13b20c4435a4087810e24aa0c5c3eb062e0dca0bfc2f50c09058e2e98a1682bb174c69b415b822e09540404153898a1cda0a6cd350ba617340178a87123a24dc11281a0811b2e9c01e405f8ba60c6450d808d1a09017602f805d12e102d65bd82e30dca0b24082867f006608dc1eb85aa80f309a4138404b8dca19f200cc079003218dc0fe8955008e00bc49580b512a605345d688d119a223ec0258a1a829b18dc05a8047005e002c0d640b58dca19f417182af16f619fc408802f1256011c48e81fd001602d448681a307ae0b0c11b826711a216ac4a080ed08aa053447340ed91f6123c30b40b585c62dec372802f1256011c0058c150e760b1447d875111a101e60fe807912a607ac48e801913ca234405a834d125602ee0bf8394816b006403c895313ca234403c895303d6247447d83f503fa006405a851f094a24aa05ac07912a607ac48e88fb07ea07f400c890d09da02d4193892a816b1bc40c5867e80f301e447d81fd009e1a7479c8637068e0e941768ebd0a3619e203cc01900f223441e1892b129202d443a888319521caa05acf3900f2234405a890d04c6209c31b882d0ff202ec18f8bd3123a0d1c176851a8177252479c80190c6e16ac3a0816d126e2a9c54b88b8816b006403c88d104c6286a03cc2cf0d3a1b0400c80b508a21bf403c867e816b0b3c00c80790d05006600c80b51e7100664aa80190dca02ec45f8b810b9e24dc31b8b7b0dca2e3c60a84d703d6252448e890d19160fe40cd40bb803218dc1718b7b0dca2e3c60a82c3055e00bc0f580bb01da312c0fe88e71282247449588d1121a053669987ff0e3a2f52076c5d3126d02ee00c86370ac62dec3728b8f05c6305416182af09ae07ac67c848d129222e448e88d1121a334c41183f90f3a201200cc01910e202ec05ac5cf068d00664a489530176173c45c80bb0b8e14ec07688e7003202ec2e38ebd0d3207f42e385af000e00bc2c48937123a24ac0a680b5034e07cc54b87df0f4e20a20a6c49307c2136c1bc83c506a61f345108801107e09dc35440b5805e)) (q (ReplayFast.packedGroup 6 0x243403b88e703fa011c48e8d330ff620ec1fc869b022e0ec44a986e510ae22e4720893702e2252400c8b2a84ab10fc740837f00b6234403b892b117207f447380070eaa00044a986e504a9060e03b82470ee20a3c0c185df04e10a4603b829484ab286439d82550bbd01de03b800284db230c24788c8810f021c47d42698116254a10ac5cd0429094624788fa849f2e6c01d423d849a32220c5c297031608b4362858a8417198c3308c55187e262454f81c5193503062f585330e52030414b822c826b16c42aa824d1a82052409a8e350b1632b46c241f1849a38d20f1c6650ada2a3a0e9c3330065072635e828100f506ce6b28c1483531ba46b28a5907b9067e0b687330b2634f403688b11ccd05ee374861f13b228244d78317046105a63748cab0dd23a1a01ac0350e0d056e7cd82a882070b0c37484e10206048a053c5d7014d055e51c866c82a70fac3ea414d88ae01540b480df8242074a05cc283049a220c44088890f3a29143d4871d15aa08b4336827918020b4c68482d102f602e40f180df0f29051673c8144828f135c60d8e3102ad05162e483191921033e010843b019d04c652280e3026104f62aa8a6103e21c32091c7db1549038e433881b10ba27cc071410d8b6236240de81c8814f0554691408f94561ca203bc02f12aa0d1c04584510f2e022c017895500ee01fc04781471eca082c440408f8966378c68c83de80ef022c22884ab00ed022e00d88fa806f0a6443a879d1c5a092c4168b250aaa21ec38e85b3101e2ba40a881490e0a1e3c0538728804f3494486401b804e00bc4aa83470036002c01b8027005e100434e810d123a227c1fa8499009e0f243f68914806f009c0178ef3006e2474013869f03fa013c4688d95081500de013803700ef00bc76f40678b8e1a7a01bc401004e0b7c03b803d005e255400c8037110226ac11e4037880200da00dc067004e00bc4aa800b113e006c4684067804e04f445c81fd0802009c22d824f1392247450f85cd0079009e005802700ce022c28c8067004e3104045c067004e100409182631f1e11942e687f2804f019c045800b0802023c2328027027f1bb45c0815a811f023c0334123808e048a079c9c30f7a325a045c0670116023e7c7802791a2019c023891d12561284013868d1461022e005808b00ce011c48e83f51256128434e844908020b9c3f685168117019c04589a3051d022e0458067011e09b4468408f80ce011c44f8425049e22e2045c067008e247434684010612227a033c92b00ce100401e8d07004f009c43a406788023b7c34e826719e205b42e783070dfa03cc1228e7906ca023c033808b036503ce2e7816d06ca164a03bc0770079026e44187ed0a2901de04d825105ea01da047c331057d023644788911132213444b848f0f4901362ef83e519f1000e0268953005e255404685630522247413481fd04960a0c15a869511f6023c0a283f5009e1e644e389f30f4e300413c80a3014a11bc09f86d10e0e000c0f685f112de19043b2408d809a0a0c4a9808d00161bc449b81fd11ce092c1e888fb011e0c043cf8a3d134a243407984451dee22e20a2c8fb011e0fd4517404d91a218a44a988d104de247402680b387f22432026c953011a2344026802f04de0edc37889e3126e24342e385af123a25542768eb0809b002c37880b311f6002c44f88e7005e09bc48e83f50ac60edc4aa86950de20c040a28a29170a013c0264145801618a42b188dc811b254c22d8b390bb222e422d89531e2a2ce42ec85d30de20fbc0468937128223440a688070c12054a086c03d04ce05140b685cf060e0f640d4819f0c221bf4081810d1a79090e22a8bb2846718dc2808244802f098c10884b91c62005a108c3f70785056e0ad8211195d056e16186ed005e1e0a003c00702b506de21f8ebd036e193c328803304ea3a020dbcebd005e011c15581b7087e0eb474041b790b20a4a0dac74f05d5067e70e8d90831b0124028898482471a740f240e788222552058ce4503b6039c091819f0162254434a866b10be2174433882b149227cc40d88e71256227c4a08c4d123a28546da82530226329c61d81b51c6a2e6c0c689368163067c0918e4501ce076c25e81b7107a245c35e80b10c12254434a866b10be20ac42e89f31492239c495889f128224dc6548db504a60b1c1198e350e6a0bfc39441b787221ac45f48a0907060a6a0cfc28d12a9048e14681db010a048a0c6c61f107a282418d88af07022b02073ce450b5e06340f0408587220a3422082431dbe021435e8415061e2822042c26b01ce0a340ed839117361ac410e819f0826089c0db80330a463b547b38aaf05ee021421b422786720e1a0cfcd05032b0bcc4b1405580aa0652073c4bd01ce3e4c48b83831411063630f818c832b09ac0ca4169801e09940cf803302d20674012831506e60ea420a41d380ce089a0cfc00f061636fa0cec19d03a6067a158c26517cd0ab642989f7152d0aae42c8d70852710fc6b8886b09a50a3e6de844d09560054030818285170a2c5b842118a222c3401782c304210a2e0868d38840300bc1618b4b13ba0b8c3c18c15085a081427f41a784022b2a0d2c1a7034a0dda136c26d0aa109f611b892a84ef135c2438c1a84eb0db41bf4269898a1144378834d0f0a107439b415d8a460da202fc22102ba) (q (ReplayFast.packedGroup 6 0x381207dc48b123903b634a86cc818f01ac063400380060562073c00317bd038600181e081a7000c07d40bd8006204a05ac0030ebd027600188ba8137000c496408d8006234a045c0030dfd021e00184668107000c37c407f8006255a03cc00311d101de001846880cf000c4874061800623f202fc0031141013600185e0808f000c4a1403d800624e201bc0030bb900be001895e803316f46cd40178a1a1b62006c00312a1002e22b8e12800f0934569888c8007002c003808b0005001e00680370686002c0038017132600641df88fb025e171c4f24019800e005c01b83430016073478a401784d2002e00b800d0b0e006400b800d000e0d1c4aa802f0016098c01e400b868e2554017892b008e24740058953092620c2025c1b505dd00f600389e5058606a4171859f02050066003843f00323c544a9401b836606a200cc017006e0d0c003800d087e00642888d6116da2a9c12388b9126e0ab44a44019802e1a7401b8343001a01fc4aa83470b9e222a00bc00d000e171c03380190dda255400d890d001a001c01b834300321bcc3768955002e0d1a00cc00d18fa001a006c019001a027401e400d80320034495803d006e0d0c0038211059a0f0a006c007003209bc4a9804712aa00540068ea9043e2202006c019008e2554294803d09ae09f4006801b8d420d1a00cc01b11f6001c02589550dda006472282008097247402584dd0d82013401b8343000e006472289e50b5e0a6200cc04d12a6012c48e8941006e243400c8d32809b25040258007087e3c541318a1b0b5e14a4026895500163a0417d827502ba0ed402f815f068d017e4aa891d0096254c24984dd006e227c5a18aa3000221d440b8937105a044c3ba85550aee054461d404d887e017a025c92b0036012c47d401b923a001c00d89530de6013449b8a270216006c0018401123a0fd44a08087129231c43f4404d806e0fd400a894103fa013c041403791ce00dc00382630fe63e3c2e68449027d00de01b8079009a01842b7404d80ee013401e800704d23c541ad869d0006001c1318c5114121e6c0cb86b901a6046203cc0070bb2279413440778b9a018473c856e80c303f4003405f9f1e001a025c763000d00de003803700961d8c46f404b800e1154131804a809b001c37b86ed0add012e003880b0d0100de4738529000e115413182431f1e15ba00bc955000e098c20f8015094e173c183816d00262ae41ff801705ba0bb4119891c803300043fb40158d361a5407340078032005422487971dbe00540038401006e00f400d8953003201dc37281630ed2153200ac007080209c400c804b006e060c01e80148097002c003801b12a6006410b8267080200dc01e807701361b9402640458db62e3c60a40378032001c10a833104b601dc097801904b60cc43b8800704e2006c4a985c7053e005648e83f5091e07f4669804f138d001e003894111f602d476f80190a3219ea003c01904e201140038015008e247402588d103fa334c47d843f044212ac4a981b7126e00dc4f5404d85220a54240404b84ce01ac2268ca3065a1a0200ac00704ce00640b888fa800f0064022834300ee005402589551e4a10fc0308e8106fe016c13888d103fa22e45eb8ccb000d012e02283430b120064005825511f5011647d80451c9e239a022c0450b12012c4a9827100ee15bc023891d0926239c418801900ee01e4030835d1651012e00c843f00ee12ac1478011025209542b740458032011402f88e6808b0064110843f0b123b7c02585df003210fc3728c6d0ed233e426781c68033002c00c8077032600f448e869b02d609c402289551836069c7b2804d091e220c443878d1036155456f8384808b00640c980ed008a0a5c45f40458032064c01e891d0d3605ac03b8045119a2234461826d119615543174045803201dc0c9803d02d62474046889311de02f41258044811b006413880e111f600640c980ed007a247434d816b04e201dc00d848f12a630ac372889b17020232076c271007a03b20c9c00b0326006403b846507aa09c40f2804701db03b448e41e580ee28ca0c9c193123a011c73c8ede834f230c4778891050607da0c9c01904e209441a080190526254c03b81930dca28ca0c9c341003209c45c080ec808b224c462804f0506271a00cc1e5003202d4727826702e609c403b800b11a207f466988e7121a09f4645811703ee2554023891d0326312402283f91a661b940d387f70ff619fc45f83e1107616bc49b855d027907de34a82b51909079600c8941016b393c253801304ce173c0fb404d8d2a09c4466890911363ddc500401980162344138890d01c2013400c88b8809b09c44aa8f65190608d200cc90d009a011c48e80190d360fe410389411c8224da026cedf00ee011c02681e5181d013605a85c704e201dc14486e5009a123448680e1053502d60238077016a079637281e4816b0a2c14480b50ca638145f087c119f2123414dc8d104e224dc0fe88b9022e208c49e8532813705c404d4299921a0fe475842978dca09a214ac6810ed2119204dc271007a24744aa84dd11f6026c7b2429380ee006c4618b3f10f2206c1388891022e09f42994289808e24744a9807704fa09c4249868f11a20a24598811703f906962fb81a50be909c603b892a82e301dc110843f1db1006603b892b1282) (ReplayFast.packedGroup 6 0x243463c866f10ba007c208805d87f2011e27c8948807b045424a8a92803f2554023800700ba023401e809b0d2a0ad400f812509ba1b3444188890f3a1c744118bd7013a04cc02f4079836a096a02ec8d1000e011c02e815700f231e46c740798d2631e426b84dd16d6232449280af124e16c42aa866d10be1ea44018473180101760038c79008e0d0c337885f10ba27cc53b805d0d2608ec1318f41015e07cc03c88c5057a34c41fc834b10061ce42aa87c9065501e63638bce80bb001c63c866f10be21744f987a9036a3d9434a84d7025a073415a8b60808f255402e8007024a02240468079007a026c05282470492092c04e805f023211044b1806b1946011c18f83d703ca0e542d98555020a220c5b98244814b01e4003808d0136137415a86930802170405d83950ade017c4418887111211044b181190f3a20e440d871d063e011c6848ca7196216cc2aa8305017e04f2044c125000e0294064808904390326003812518f20294065866f10ba27cc1ca40a598f21a4c26e88c9124a02bc06482830cda217c42e88690f5227cc38e827b0f7e0b4c05284731abe33bc29c412580ba001c200869d036a075c26b812502ae017c046803d0136092c08b828317ae1ed43db879d1036213c11581510961055e63c805d0cde21744f981b50f5a075a092c1b5030a2d6417a8206819723240ab80c9924a16f446f40af84da232202ec955003f01740da801f00190176003808b19f232cc35a897f01aa032c20d82f504ee00344aa8c79011219ba003c4c5000e361c26a8d43024e2e5c012863101aa05d2003c4c5000e10ec20a8195000e131421d8777000e10ec262803b000e06ec21d842f1c16131420a81630a96135c00680e100ba2552044c70310b901767b28883148a31e43364007898a001c018c44f0075007e01f8242800f003400f84c509a200c44aa800710ba27cc12140318062007a01fc3bd110500c626283131536106c13a8b2704e21ae2003c0070cdd007e00f8453098a167420a82f504aa081a00fc05d01c219ac42e89f3098a032400f8b97007e106c09282f503be259c0e88dc11c2e06bc3578031005a0fb40fb8088807f355c00fc05d01920384335885d13e613146598917003e00fc021841b082e151c06d80af005a06bc0ef81258c6e255434a8d530d960ad4462403f80ba0324070866b10ba27cc4aa803f09da3d9201fc251007e2312064c4c5019209d4153897f039e1ad40bf841b1cea09ba064c4c51966049417a80c90511049610381130a7e105a02ec0e10cd6217453b89f310be093c02e8124849f093c12ac0e104aa19aa127c4c519f214fc145827080bb2554486869309da354c69483f90ac224dc1a589e700ba227a0f0c01f049d04962628415024a2c9c0f0403f850600fa145c113164e30da144ce75039909d606a80cb03c2106a138c1cd03c239d2137cb27039909b615a893084d3133412d4267856a2552132c84112a9009e013895484b7096c20b42639aa61b2426e890483c30bd40f0425b9862081a0b1c3a702c5095642e89f312aa090e3d988d0847728546928904843b02344658361118108665a8822306362e6c761420981da285426b827d03ff06d40ebc1cd02260bd420a8209083503260da8917019230da0a3c6b50d7207740898ba3039905160c186048223064c2ff4069824201a206bc6f501ae25dc3ea83eb1411035e37a8c990d7e087426440b3825618b437a80d70c620eac059406980d2112c10c40f782420cd403481dd0b8a041a06bc21d03ba3262066c2a503fd02ce37a84c90aa5029e006825b014e035c11d83190bae160c0a180430cde1d3442f40a7828a090c00580b3014e168c12a800d12aa0334337885d13e609f475440a78bae384c05981450486002c18c844f001a03dc05381111ef219ba088c95510ba27cc0a382d681ef123400680830c12244c5f781d7022219bc63c824701ed04464aa885f10ba28844f98b751d6a0b5a059c4110486098c059811084c705144a04111801a096c20889490222282a12dc00b04ab3de4006425180ce094c449400b8bae002a121c5d7060508d66c685cb05e615fa119c1a5022502462eb8bb08113153c2a48e430122022209fc16d1a7901163748b4b0586011409f8e848447172c32b4221836e088200ec01d0c39087e3488b650c7e087a110c1b30049087e15c8a4112dd085e4b787d70d22155c1bd41ab8d220ae41a241978356065c01942158d6e1ad40d98a088423164c74a420988822c9a103c1131e8a0782102c89f022e24aa101c8b90b86239a100c6e70639018e1dc83f906561f1c3e587d70ea6018c686847908ee1a5c1c7837c83fb16f4104411b82360be2079c4d901e501ce271807283f31ba40fc41f788da149a0f2c46d0a4502b623680ac815f11b405741e1891224720e6c485123906de261891c836b12f448e41b3898224720d5c5131239069e27e891c834b12dc48e41978a1e24720c9c38b1239060e1c1891c81e7123c07941718d2e06920a5c6910295034e01780d282470b0c091416b84be06aa0b1c2fd07e1057e13082c082bb080c00641598d26108203fc66b00fd015622b805481d32fbc074413f840a1df2097c6e70a1504a62e582228233099408c40ef8dce03ba08cc06b0215044e241891c821705b4122833d1cce398c21c40fd8ca6)))) (q (q (ReplayFast.packedGroup 6 0x27cc1e0881b007e11d42b084f11851014e2aa85b10cde21744f9885f1b6a058465c8ce112dd00fe24f82b2807b20ac01c855702c21e1c401403995c200f2013c00d0072009c045803f0c3e276435a80d9054e07640cd403f91a200fc01c85e5004e2554003869d18f20164495802f0cda217c41588690e3a219c40d885d13e6292447d8937128215543d88053083e019438d8d590ae604d41ab8e350e62326c3bd8c6b02c901962aa89f1149227e441584e700ca0d5c105818b1c6a1c243e3832880cb15544f88a4913f220ac0b086cb056e216c67081f118aa30fc4f040538aaa23ec336885d13e6219441d827d121a15cc611805280b3009c4aa803f000e23ec63c892b005e19b442f88690e3a21744f9893712823d94321864109d21b0c3638161021a0602029c66d10ce206c42e8a7710be29244fc882b04fa24347648acb1ab230fc71a8d7f00a500fe01c8027011600fc29285cb0add00fe01f88d080a72b6c29b403f811a25544d5803f000e23ec01c89550c6e019403a885f13f2014c28a88e700b21824088405380a6295c19b816f041e227c529819708723b0403682270065016602c89f9105624dc180898919ce313c1098559093e05440c64065804e255413e8bce80b316bc52f80028073003401c83a080831a4c020403f804e24aa01cc8d112aa00e479c89f48073234401c8699004e022c4aa892b04ce00fc02c8883148a2c3c337889f04ae046445c4059942a1b3426b8147036606dc0128065044615ba01fc027007e016201cc027000e2554468809d0d3224ac4a4893704ce00e4306807510be21743d489f31356087c2f481cb04f100e64aa809d0d3224ac4a4826700ea21744f982b90d9a1b2c0d584d70f1e00e203ac607161e083c44f40398c7e24dc2ab892b10be219c434882b0eb21c7401c8337086210e4225805b113e081412c807505aa026c0408287050a16fc0bc87fc813b0164046c883148a19ac046860680b3255413e8f64807b1964394402b87ea126c55a4027801a3b7c013803d0056001c02c861f01210166235895511a223ec1338058811323ec08e889e80b33ce434c86cb110223444a489410ab602e41fa8538804f009c63c800c804f00344aa805911a2099c01340598d2a00f402c861f000e022414088d111f6099c33780b910be03b44d58a490f52050202cc8d10d2a00f4133866f10ba27cc02c89aa80c3001c47d402793d2009a01ec03d0019014e19b85ac807b2344126893711a22554015806100a60274133803c813b110c2d7802f066e1aca01ec695000e107c294866d10ba27cc5e784d710e6250401e85550cda21744f986cb0c86217c47d8ce907ea200a04dc2d5037e0b4a029c955001a00ac02988d1013a026c4d54053926e2344029802f121a001c47d866b10be1a541f989410aaa200a029c90d0056014c04dc883148a19ac046ce790005014e31b802b00a6047c001405380c2014c2c486950bca099c3358e3d10d207a438e87be80cf0e741cf8b0680c300ac0038061001a255449b806711f600bc0018101113e334c08e406791a2019c63c8e3a80cf3ce40338883148a36ac73c88b880cf3ce47b284d710e5018600389550136023403081f501ce019c4d583f31295026e04d890c813f1a644a48ec90aae32e204ec02f0646234204dc94911f624dc348855718f238da015c00d12aa00ac468403594ee0fcc65f81fd034200d2029c4f7179d00ae029802b0c3e21dc2d7866b10be217452489f3135618dc2ff82f500f722bc0a18ad48057093434e80070a52014c2f282670d2a239c47d860710ba27cc52089ab10d21c74070893700f6107c04d802b007b05640c9803c813726ac0f487be80f71a5447388fb0c0e21744f98a41135621a438e885f0f5227e441589370602038475285e50d3a24347648027193e1fac27b81fd034a01ec0218555157a07a40f682d505a209fc0848281013e036c48b402b860219bc434871d10ba27cc42f882b00562af44228e33021a186c1ab823f19d101ee49b80e111ce2a7c0ae8af3037a326a029c94900f6014a044c1a50d7901ee00688d104ce255434c807b040607ac36580e5110501ee468826712aa003434c866b10ba27cc3658059940a18dc176834680a7038434c8529000e1a74006895511a2239c47d8267126e05dc75283010aae217c42e882b0f5227cc01c8ae11356183c31f805300b20fd40a58f6b0e51016620f86990a5233a40758c0080a723ec00682431d9202d47b58358807b069c119403982ba23ea003c00d11a200e40038c790cde217c52483130506269a01cc0070c562e6c63c8cd3062601ea00fc69b014635ba003c00d126e234401e800718f2007c208802f0cda217c495869b1eb60a0c3d7841108022924401823d15aa08b41fe81490b421c3c3a480390cde1e4c14188690e3a079a01cc115007100f649b801f007a19240038c790822304c337885f10ba29244008a7700a62314464812d0afa0fe469889e7063e016478f8375114e11f423a8c6309220282029cc13125619bc42f885d149229dc029405f97a23c7a029c411121a208c69888b9063e05b46e1403d803e304c0038c79003e1044200805f0cde217c52488690e3a219c40d885d14ee232c4928907126a136401e83f915aa0a0c1d9822d0272179c382874300a6045c3bc80c080bf) (ReplayFast.packedGroup 6 0x34e409b885d126e01744864017800e004c37482c30046005c097887d18ea32341af806e8047001c5a586e905861b741ed8023004e31dc32d877f018e086c5e580d105d1009e00386e904be0b0c5a586dd1bb2263c62c80f901d20bac6a7860507462822011c00704be2d2c00d816d02050076524840d0459004e4aa8013004600740038027005a24ac0188949068e00d473c803b128208dc7648c7a806b252449588fb03d600d444187f9148a19ac16d846b025204fc6dc890c806b1a444958b650d920abc13e80c700d604644a082db007900c61a3861f046a010401a402d804e004c011801d000e06d40b38189005709f40024027804600743498027125623ec26e83f5091e00ac4a48c7b12820d1c2b181eb08d61b2456f890c80570074495802711f6123c01185e50c3e00fc33587c51172024411a82da804f0d1c0038013003a24ac26e8023004e029c0024013868e00b447d802b003a24ac44f8ad310ba27cc42f883f1492094c0118013129207ac0448b1b0d222d9436481c304fa139c23589410ab6213c1398393187500b6015889f15a621744f98023005a1a6476f803103d62ed2015c01d1256227c569885d13e6217c4fc80230d26137452686c911f600b40f5856e8027187c003825f046a004c2eb8afb02aa088401540138c3e001c10a8013007220f4020c221036e2c8417a85ff1f2e387c1ed80ab01f500e60038a0905460b840a281831b822b040cc4035800e187c41e8a0905460832018c1b5039a2c9c0ba402d804e0d1a015c0cd1079009e30f80070a8608640584023868e001c0138937003a24ac0b98023005a00ac486892b046e25242ab869102da00c447d809f1d9233142d78099063e35d2018c0050ba20532016c173125604640154023800e009c49b801d125600b411b890d004600c401789410cd6155442f85391d920fe40588055036a00e2018c9371cf2038447380050d2a19ac47d8ea510ba061c01a8716805b05cc49b8007010a067c03588fb005e25046468d6d0cd6155434a819710ca21742198439107627cc225831f195236d4473813d02922a7a015c02f005a19aa013c347003a24ac44f8ad310ba24dc0b9802b12921a442ab878b005a009c4868ec907f206d412d8e7900ed00b64a4869110ba27cc432883b10be20fc49b802f1e7225041328041140a3aa46da81ef01e2085c09d870c804f00ac4a48691113e094c00e892b06760384013803111f500ae44f8ad310be24dc015890d005a25042aa85391d920fe40178941003a24ac5698865107624dc2aa8c2310be20ac129885d13e6001c0588209008e06d45048be9062a0722023c3fb07f206d435e87170c120c32016c01d1256227c569885f13f224dc73c802d11ce1c9447d402b803a24ac44f8ad310ba27cc1298937000e067c4a0802b11f61a541638ca900a500ae003819f005602c201ec66b16ae21940cb883b1f0a10e201dc06b007601a464681d28077112c4b1403984d2282448b402d9cf20384016403182da001c12f810b0cd621744f9833f1cce18dc5ab81fe805b0074003819f1cf219ac03b885d13e60824157813f00de00b402f863716ae01e2015c43d03c2071a013c9370cde217c4fc882b01c2239c01e81610cb22b8418084a315c5007e47d8949128222e41fa8c2f02f9007600383c70056255449b8027003a001c37a88fb12921a44018802f128200ec66e801f10be20ac524816115c219643c3818d018a00e201dc253185e227c0958bcb023500c64a488fb0a521a7401d801f07ea069c17c8873113e0384473804f0ce2217c41589f914922b8432c8ce3006211fa01dc253185e046444f403181860d62013c02b12aa009c00e8f39170a00bc00389371d9224344a089490d22007c6178253113e03d4473845d0166035a013c955000e0edc013801d000e1bd449b803b185e094c4bb84c90ce6227a013c02b126e00c400e8027003f23ec00f8948806300ac49b8031034a007401dc24711f63b244a48047185e094c2ab88290fd205b444f803b01c2239c18082288077001c37a85d102a6003c06b819d0c6100c649b801d11f63b2400f802b1291007e00386910aae007c070896880570edc003402787ea2f8a00fc6910152155c45c85710086013c44f812b0691007600383c7000e1bd4262801d037610ec01d843b082a033c0b185530256015a00ec01d098a24341fc8031000e076c34c8949126e155c0708cb8803b001c37a84c503b608541e3879103ba26c450482070bf9001e00688d1004e31e400e866f10be29244fc8007082201841fa848f080e0bec03d802718f219bc42f841100c20fd4015825d12810076468892b004e00ac63c80070ac6104434e86e70f0a03bc093869b050218dc03083f5128225242ad83b30eda1e340e087e90f32210c3d58051009e08ac00f889f02e233040e2890d00ce0072015c8d1004e304c2088c790cde217c4fc806107ea219c40d885d14ee20042c48065125601640134007801a234449b8061000e31e401384110cde217c4fc802b07ea2924495848f080a101c4c18ad480db0634117856703c5001e006802718f201640178671004e049c02c8b850d321044003885f044a200a032c1ad121a018e247840909b234c46908c97012a0b94031405981de03f4100403f89ba0fd4349885f10ba219c07189f91002)) (q (ReplayFast.packedGroup 5 0x24ac249856300160e3447d800116862cbc3fb881710ea1fb4079890c802700bc00b400385861044135806b1d0a031c7388c151cfe33f41798121020e03fc00182f7178a02b411880930042063c07b400f803600744aa8071005a009c005892b11f612840008d070fee205c4408875001e32a400987ed057622a40c8402d8076009e16d8016803b00bc00e4015802a04c2003c0070361009600380bc8033001c7c44013802a296a008c0071d35003e00a87c28013001c0414003801a23ec49b8027005e000c00d800918f2003c20883f509322a7400a802f1442279c51581d51255003e1298c2f049a00bc4958955113e0064335807300762432004c02f0025000e47d89370012000c017800f082231e4336885f1442006c20588d0801f00bc63c866d10be219442e8a45107627cc00d8015144228ac4688955128218542aa814f18e5000e004801b001e000c73c80e0801f31e40094009926e003c0138009005a30bc1298011113d003e013800f005a24da007c027005e30bc129889f08ba04ac01d80df0bc6003c158890d00b6010c1f980d3151e0c7c17d836b07d20fac019816b004a03540dc402d805e00b2013c02701c2007600e866a805b004c00d4027803e008e73c8c2e803f19bc00ec85f0002006e003895280330a7400bc66b0002217a009c66f10be27e45248a0f002e0054009866e802f19942ac809700d900460358c8d0235002614e801b002e155400a829d0cd60a8442f8865105627e43e8801113ce0fcc00488da802f005448488e307e619ac150801903fa217c25480491442005c62d808e8037001c79589450aaa005c42f807e802f0054401401390be0584008c0150cd6217c5108a2b10560a8457587290f0e32e2003c00d0026004400d8017003a001c1e386e90586048c36e8c770a4a05ec026401d8026005c00d8007002205a4374841109de007a00dc013000e00441e381690dd210443608d65003606a41c682c30046048c06e80f9009609844958c2f0b1219bc42f885d10ce27e44008a77103623ec031881e8023004c00386c1002e30bc0138011170a1a64016887d003a0e344018030803b004c00386e9005a005c61781f90f2213141408a09075e0074018c85f026d00b60088013004e005c208801f000e1ba416186dd18ee2d2c3bf804507b6196c0fd81f9175208445048bef075e015c20d4011802e009c01b800700262d2c37482c30dba0f6c31b8c2f0006104436082390ed20a346ec838d02be04dc008808710ca20ec018802d0b6a0c7c1b888dc805b249447a802d113100c649388f7113600b62478b12804f001c00986e90586005c61784110036) (q (ReplayFast.packedGroup 3 0x36343ad836505e622c40198007002206e2001c01b0016000400182c318260014617816d027e39dc72c815b00490016000800318260024208866f10be09f400280b68013000c000810f001d000e00f8f791256007c0008c2f02da008c123801500122554001866b0b5e038417681291b1a0d9431b875b05ee0bcc5a481a30c1203a412081128007000400f8023002a255403882cf0056000a00ac56f00020cec235801381c2005a000c01b001e000400f8253113e004c03e8026801f30bc00f40018002002e7bc801e8003006c0008941117216e4014400390ba27cc00c827d0029000600786c10822000c00d8013004e) (ReplayFast.packedGroup 1 0x6800118f2007a000c00d0036007c0018001004630bc7bc812b0026172c0b682ed0252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2302540 : (runProg 6 (evenMask 217) (s2302540,get4 s2302540 0) p2302540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h89 h91 h105 h120 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u89 Z1216 89)
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u90 := (R u121 (R u91 (R u89 Z1246 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1255 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1257 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1258 89) 91) 121)
  have u26 := (R (R (R Z4059 u56 56) u90 90) u120 120)
  have u29 := (R (R (R Z4086 u56 56) u93 93) u120 120)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2302540 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1152 71),Z2117,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z552 u44 44),Z3882,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1481,Z2311,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),Z4122,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1707,Z2411,(R Z3316 u120 120)⟩,⟨Z967,(R u97 Z1884 97),(R (R Z2589 u113 113) u122 122),Z3512⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3769,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1213 u72 72) u120 120),Z2181,Z2785⟩,⟨⟨(R u29 Z590 29),Z4029,(R u29 Z590 29),(R u29 Z590 29)⟩,(R u26 Z1500 26),Z2341,Z3178⟩,⟨⟨Z771,Z4138,Z771,Z771⟩,Z1751,Z2431,Z3351⟩,⟨Z1003,(R u70 Z1935 70),Z2630,Z3569⟩⟩,⟨⟨⟨(R Z391 u25 25),Z3805,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u91 (R u89 Z1362 89) 91),Z2253,Z2823⟩,⟨⟨(R u6 Z651 6),Z4090,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1566 91),Z2363,Z3211⟩,⟨⟨(R Z814 u25 25),(R (R Z4154 u56 56) u120 120),(R Z814 u25 25),(R Z814 u25 25)⟩,(R Z1797 u67 67),Z2468,Z3408⟩,⟨(R u6 Z1073 6),(R u7 Z1974 7),Z2663,Z3635⟩⟩,⟨⟨⟨Z487,Z3860,Z487,Z487⟩,(R u91 Z1407 91),Z2269,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z691 7),Z4106,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1628,Z2387,(R Z3261 u125 125)⟩,⟨Z902,Z1839,(R Z2511 u33 33),Z3446⟩,⟨Z1110,Z2016,(R Z2698 u120 120),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3742,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1158,(R (R Z2140 u44 44) u58 58),Z2753⟩,⟨⟨Z560,Z3886,Z560,Z560⟩,(R u29 Z1485 29),(R (R Z2327 u105 105) u125 125),(R u57 Z3106 57)⟩,⟨⟨Z739,Z4126,Z739,Z739⟩,(R (R Z1718 u2 2) u33 33),Z2415,Z3320⟩,⟨Z976,Z1892,Z2594,Z3524⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3775,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u26 Z1283 26),(R (R Z2195 u44 44) u59 59),Z2796⟩,⟨⟨Z610,Z4036,Z610,Z610⟩,(R (R Z1529 u90 90) u93 93),Z2346,(R Z3183 u58 58)⟩,⟨⟨Z781,Z4142,Z781,Z781⟩,(R (R Z1768 u3 3) u33 33),Z2435,Z3372⟩,⟨(R u29 Z1022 29),(R u70 Z1946 70),(R (R Z2644 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3823,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u26 Z1386 26),Z2257,Z2843⟩,⟨⟨(R u70 Z664 70),Z4094,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1578 91),Z2369,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u26 Z854 26),(R (R Z4158 u56 56) u120 120),(R u26 Z854 26),(R u26 Z854 26)⟩,Z1811,Z2482,Z3417⟩,⟨Z1079,(R u71 Z1988 71),Z2676,Z3645⟩⟩,⟨⟨⟨Z507,Z3864,Z507,Z507⟩,(R u91 Z1411 91),Z2274,Z3052⟩,⟨⟨(R u7 Z700 7),Z4110,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1635,Z2392,Z3294⟩,⟨(R u91 Z929 91),Z1846,Z2547,Z3470⟩,⟨(R u7 Z1120 7),Z2042,Z2704,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3756,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1174,Z2154,Z2761⟩,⟨⟨Z572,Z4021,Z572,Z572⟩,(R u29 Z1490 29),Z2331,(R u57 Z3116 57)⟩,⟨⟨Z751,Z4130,Z751,Z751⟩,(R u97 Z1725 97),Z2420,Z3327⟩,⟨Z986,(R u6 Z1912 6),Z2606,Z3546⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3782,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R Z2217 u105 105) u123 123),(R Z2802 u120 120)⟩,⟨⟨Z633,Z4040,Z633,Z633⟩,(R u29 Z1536 29),Z2354,Z3200⟩,⟨⟨(R Z789 u72 72),Z4146,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u97 Z1775 97),(R Z2457 u44 44),Z3378⟩,⟨(R (R (R Z1055 u69 69) u81 81) u93 93),(R u70 Z1951 70),Z2649,Z3613⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3835,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u26 Z1390 26),Z2261,Z2847⟩,⟨⟨(R u70 Z673 70),(R (R Z4098 u56 56) u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1609 u64 64),Z2377,(R Z3237 u59 59)⟩,⟨⟨(R u26 Z863 26),(R (R Z4162 u56 56) u120 120),(R u26 Z863 26),(R u26 Z863 26)⟩,(R Z1823 u44 44),Z2486,Z3427⟩,⟨(R u70 Z1093 70),(R u71 Z1997 71),Z2683,Z3656⟩⟩,⟨⟨⟨Z527,Z3874,Z527,Z527⟩,Z1421,Z2283,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u7 Z706 7),Z4114,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1639,Z2396,Z3302⟩,⟨(R (R Z947 u67 67) u81 81),Z1850,Z2557,Z3491⟩,⟨(R u7 Z1129 7),(R (R Z2063 u72 72) u120 120),Z2713,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3760,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1191,(R (R Z2167 u105 105) u122 122),(R Z2776 u56 56)⟩,⟨⟨Z577,Z4025,Z577,Z577⟩,(R u26 Z1494 26),Z2335,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R Z760 u8 8),Z4134,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1733,Z2425,Z3335⟩,⟨Z998,(R u6 Z1921 6),(R Z2618 u59 59),Z3563⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3787,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u91 Z1354 91),(R (R Z2222 u105 105) u123 123),Z2817⟩,⟨⟨(R u6 Z644 6),(R (R Z4044 u56 56) u120 120),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1544,Z2359,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z802 1),Z4150,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u97 Z1783 97),(R (R Z2461 u44 44) u64 64),Z3385⟩,⟨(R u6 Z1065 6),(R u7 Z1965 7),Z2656,Z3619⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3841,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,Z1394,Z2265,(R Z2854 u120 120)⟩,⟨⟨(R u70 Z679 70),Z4102,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1619,Z2383,Z3257⟩,⟨⟨(R (R (R Z895 u66 66) u81 81) u90 90),Z4166,(R (R (R Z895 u66 66) u81 81) u90 90),(R (R (R Z895 u66 66) u81 81) u90 90)⟩,Z1831,(R u57 Z2497 57),Z3437⟩,⟨(R u70 Z1100 70),(R u71 Z2003 71),Z2693,Z3665⟩⟩,⟨⟨⟨Z538,Z3878,Z538,Z538⟩,(R u29 (R Z1450 u25 25) 29),Z2299,Z3097⟩,⟨⟨(R u71 Z721 71),Z4118,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R (R u97 Z1687 97) u105 105) u113 113),Z2404,(R Z3311 u120 120)⟩,⟨Z963,Z1866,(R Z2567 u58 58),Z3501⟩,⟨(R u71 Z1144 71),(R u57 Z2076 57),Z2725,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z3735,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,(R u71 Z1153 71),Z2124,(R Z2750 u125 125)⟩,⟨⟨(R Z553 u44 44),Z3883,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u29 (R u26 Z1482 26) 29),(R (R Z2323 u105 105) u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),Z4123,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1710,Z2412,Z3317⟩,⟨Z972,Z1886,(R (R Z2591 u113 113) u122 122),Z3517⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3771,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1214 u72 72) u120 120),(R (R Z2191 u44 44) u59 59),Z2786⟩,⟨⟨(R u29 Z596 29),Z4030,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1522,Z2342,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z772,Z4139,Z772,Z772⟩,Z1752,Z2432,Z3352⟩,⟨Z1004,(R u70 Z1940 70),Z2639,Z3570⟩⟩,⟨⟨⟨Z421,Z3806,Z421,Z421⟩,(R u91 Z1365 91),Z2254,Z2824⟩,⟨⟨(R u6 Z653 6),Z4091,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1567 91),Z2365,Z3225⟩,⟨⟨Z845,Z4155,Z845,Z845⟩,Z1799,Z2473,Z3412⟩,⟨(R u6 Z1074 6),(R u7 Z1976 7),Z2667,Z3641⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z3861,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u91 Z1408 91),Z2270,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z694 7),Z4107,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1629,Z2388,(R (R Z3263 u123 123) u125 125)⟩,⟨Z905,Z1840,Z2541,Z3454⟩,⟨(R u7 Z1113 7),Z2022,(R Z2699 u120 120),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3746,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1163,(R (R Z2141 u44 44) u58 58),Z2758⟩,⟨⟨Z562,Z4015,Z562,Z562⟩,(R u29 (R u26 Z1486 26) 29),(R (R Z2328 u105 105) u125 125),(R u57 Z3110 57)⟩,⟨⟨Z745,Z4127,Z745,Z745⟩,(R u97 Z1721 97),Z2416,Z3321⟩,⟨Z977,(R u97 Z1895 97),Z2595,Z3531⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3776,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R Z2196 u59 59),Z2797⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z4037,(R (R (R Z627 u69 69) u73 73) u93 93),(R (R (R Z627 u69 69) u73 73) u93 93)⟩,(R (R Z1530 u90 90) u93 93),Z2348,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z784,(R (R Z4143 u56 56) u120 120),Z784,Z784⟩,(R (R Z1769 u3 3) u33 33),Z2439,Z3373⟩,⟨(R Z1027 u5 5),(R u70 Z1947 70),(R Z2645 u123 123),Z3593⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3824,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u26 Z1387 26),Z2258,Z2844⟩,⟨⟨(R u70 Z667 70),Z4095,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1579 91),Z2371,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u26 Z856 26),Z4159,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1812,Z2483,Z3422⟩,⟨(R u70 Z1086 70),(R u71 Z1991 71),Z2677,Z3651⟩⟩,⟨⟨⟨(R u91 Z510 91),Z3866,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1418,Z2275,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4111,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1636,Z2393,Z3296⟩,⟨Z931,Z1847,Z2548,Z3472⟩,⟨(R u7 Z1124 7),Z2048,Z2706,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3757,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R (R Z1186 u8 8) u56 56),Z2161,Z2762⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,(R u29 Z1491 29),Z2332,(R u57 Z3117 57)⟩,⟨⟨Z752,Z4131,Z752,Z752⟩,(R u97 Z1727 97),Z2421,Z3328⟩,⟨Z987,(R u6 Z1915 6),Z2607,Z3547⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3783,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u91 (R u89 Z1350 89) 91),(R (R Z2219 u105 105) u123 123),(R Z2803 u120 120)⟩,⟨⟨(R u6 Z635 6),Z4041,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u29 Z1537 29),Z2356,Z3204⟩,⟨⟨(R Z790 u72 72),Z4147,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1777,(R (R Z2458 u44 44) u64 64),Z3380⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),Z1952,Z2650,Z3615⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3837,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u26 Z1391 26),Z2262,Z2849⟩,⟨⟨(R u70 Z674 70),Z4099,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1610 u64 64),Z2379,Z3245⟩,⟨⟨(R Z868 u2 2),(R (R Z4163 u56 56) u120 120),(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1824 u44 44),Z2487,Z3430⟩,⟨(R u70 Z1095 70),(R u71 Z1999 71),Z2687,Z3658⟩⟩,⟨⟨⟨Z528,Z3875,Z528,Z528⟩,(R u29 Z1430 29),Z2289,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z709,Z4115,Z709,Z709⟩,(R u97 (R u65 Z1670 65) 97),Z2398,Z3303⟩,⟨Z951,Z1851,(R Z2562 u58 58),Z3495⟩,⟨(R u7 Z1130 7),(R u57 Z2067 57),Z2716,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3762,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1194,(R (R Z2168 u105 105) u122 122),(R Z2777 u56 56)⟩,⟨⟨Z578,Z4026,Z578,Z578⟩,Z1496,Z2336,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R Z761 u8 8),Z4135,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1736,Z2427,Z3337⟩,⟨Z999,(R u6 Z1923 6),(R Z2619 u59 59),Z3564⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3789,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u91 Z1356 91),Z2250,Z2819⟩,⟨⟨(R u6 Z647 6),Z4045,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u29 Z1549 29),Z2360,(R Z3208 u125 125)⟩,⟨⟨(R u1 Z804 1),Z4151,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u97 Z1784 97),Z2462,Z3386⟩,⟨(R u6 Z1067 6),(R u7 Z1967 7),Z2657,Z3620⟩⟩,⟨⟨⟨Z474,Z3854,Z474,Z474⟩,Z1395,Z2266,(R Z2855 u120 120)⟩,⟨⟨Z682,Z4103,Z682,Z682⟩,Z1620,Z2384,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R (R Z896 u66 66) u81 81) u90 90),Z4167,(R (R (R Z896 u66 66) u81 81) u90 90),(R (R (R Z896 u66 66) u81 81) u90 90)⟩,Z1833,(R u57 Z2499 57),Z3441⟩,⟨(R u70 Z1102 70),(R u71 Z2004 71),(R Z2694 u120 120),Z3666⟩⟩,⟨⟨⟨(R Z549 u44 44),Z3879,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u29 (R Z1451 u25 25) 29),Z2300,Z3098⟩,⟨⟨(R u71 Z723 71),(R (R Z4119 u56 56) u120 120),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1693,Z2406,(R Z3312 u120 120)⟩,⟨Z964,(R (R Z1874 u5 5) u33 33),Z2579,Z3505⟩,⟨(R u71 Z1146 71),(R u57 Z2080 57),Z2726,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3737,Z141,Z141⟩,(R u71 Z1155 71),Z2126,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z554,Z3884,Z554,Z554⟩,(R u29 Z1483 29),(R (R Z2325 u105 105) u125 125),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z732 71),Z4124,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1715 u2 2) u33 33),Z2413,Z3318⟩,⟨Z973,(R u97 Z1889 97),(R (R Z2592 u113 113) u122 122),Z3519⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3773,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1215 u72 72) u120 120),(R (R Z2193 u44 44) u59 59),Z2787⟩,⟨⟨(R u29 Z599 29),Z4031,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1523,Z2343,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z775,Z4140,Z775,Z775⟩,Z1754,Z2433,Z3353⟩,⟨(R u29 Z1013 29),(R u70 Z1941 70),(R (R Z2641 u113 113) u123 123),Z3581⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3816,(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R u91 Z1373 91) u123 123),Z2255,(R Z2829 u56 56)⟩,⟨⟨Z656,Z4092,Z656,Z656⟩,Z1569,Z2367,Z3227⟩,⟨⟨(R u26 Z847 26),Z4156,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1800,Z2474,Z3413⟩,⟨(R u6 Z1076 6),(R u7 Z1977 7),(R Z2668 u56 56),Z3642⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z3862,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u91 Z1409 91),Z2271,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z695 7),Z4108,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1632,Z2389,Z3291⟩,⟨(R (R Z919 u3 3) u27 27),Z1842,Z2542,Z3462⟩,⟨(R u7 Z1116 7),(R (R Z2034 u8 8) u56 56),Z2700,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3749,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1164,(R Z2142 u58 58),Z2759⟩,⟨⟨Z567,Z4019,Z567,Z567⟩,(R u29 (R u26 Z1487 26) 29),Z2329,(R u57 Z3111 57)⟩,⟨⟨Z746,(R (R Z4128 u56 56) u120 120),Z746,Z746⟩,(R u97 Z1722 97),Z2418,Z3322⟩,⟨Z981,Z1905,Z2597,Z3534⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3778,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2203,(R Z2800 u120 120)⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u93 93),Z4038,(R (R (R Z631 u69 69) u73 73) u93 93),(R (R (R Z631 u69 69) u73 73) u93 93)⟩,(R (R Z1532 u90 90) u93 93),Z2351,Z3198⟩,⟨⟨(R Z786 u72 72),Z4144,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u97 Z1773 97),Z2450,Z3375⟩,⟨Z1034,(R u70 Z1949 70),(R (R Z2646 u113 113) u123 123),Z3595⟩⟩,⟨⟨⟨Z434,Z3830,Z434,Z434⟩,(R u26 Z1388 26),Z2259,Z2845⟩,⟨⟨(R u70 Z668 70),Z4096,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1584 u93 93),Z2372,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z858,Z4160,Z858,Z858⟩,(R Z1820 u44 44),Z2484,Z3424⟩,⟨(R u70 Z1089 70),(R u71 Z1993 71),Z2681,Z3653⟩⟩,⟨⟨⟨(R u91 Z519 91),Z3868,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1419,Z2276,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4112,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1637,Z2394,Z3297⟩,⟨(R u91 Z933 91),Z1848,Z2551,Z3483⟩,⟨(R u7 Z1126 7),(R (R Z2060 u72 72) u120 120),Z2707,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3758,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R (R Z1187 u8 8) u56 56),(R (R Z2164 u105 105) u122 122),Z2770⟩,⟨⟨Z575,Z4023,Z575,Z575⟩,(R u26 Z1492 26),Z2333,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z755,Z4132,Z755,Z755⟩,Z1730,Z2422,Z3331⟩,⟨Z990,(R u6 Z1918 6),(R Z2615 u59 59),Z3548⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3784,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u91 (R u89 Z1351 89) 91),(R (R Z2220 u105 105) u123 123),(R Z2805 u120 120)⟩,⟨⟨(R u6 Z638 6),Z4042,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u29 Z1538 29),Z2357,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4148,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1778,(R Z2459 u64 64),Z3382⟩,⟨Z1057,Z1958,Z2651,Z3616⟩⟩,⟨⟨⟨Z460,Z3839,Z460,Z460⟩,Z1392,Z2263,Z2850⟩,⟨⟨(R u70 Z676 70),Z4100,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1612 u64 64),Z2381,Z3246⟩,⟨⟨Z884,(R (R Z4164 u56 56) u120 120),Z884,Z884⟩,(R Z1825 u44 44),(R u57 Z2490 57),Z3433⟩,⟨(R u70 Z1097 70),(R u71 Z2000 71),Z2688,Z3661⟩⟩,⟨⟨⟨Z532,Z3876,Z532,Z532⟩,(R u29 Z1431 29),Z2297,Z3095⟩,⟨⟨(R u71 Z714 71),Z4116,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u97 (R u65 Z1673 65) 97),Z2399,Z3306⟩,⟨Z952,Z1852,(R Z2563 u58 58),Z3498⟩,⟨(R u71 Z1139 71),(R u57 Z2070 57),Z2721,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3763,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1200,(R Z2169 u122 122),(R Z2779 u56 56)⟩,⟨⟨Z579,Z4027,Z579,Z579⟩,Z1497,Z2339,Z3158⟩,⟨⟨(R Z763 u8 8),(R (R Z4136 u56 56) u120 120),(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1745 u66 66),Z2429,Z3339⟩,⟨Z1001,(R u6 Z1924 6),Z2626,Z3566⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3799,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u91 (R u89 Z1359 89) 91),Z2251,Z2820⟩,⟨⟨(R u6 Z648 6),Z4046,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u29 Z1550 29),Z2361,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z808 1),Z4152,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u97 Z1786 97),Z2464,Z3388⟩,⟨(R u6 Z1069 6),(R u7 Z1968 7),Z2661,Z3632⟩⟩,⟨⟨⟨Z478,Z3858,Z478,Z478⟩,(R Z1400 u27 27),Z2267,(R Z2856 u120 120)⟩,⟨⟨Z686,Z4104,Z686,Z686⟩,Z1622,Z2385,(R (R Z3259 u123 123) u125 125)⟩,⟨Z898,Z1835,(R u57 Z2503 57),Z3443⟩,⟨(R u70 Z1103 70),Z2005,(R Z2695 u120 120),Z3670⟩⟩,⟨⟨⟨(R Z550 u44 44),Z3880,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u29 (R Z1453 u25 25) 29),Z2302,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4120,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1704,Z2409,(R Z3314 u120 120)⟩,⟨Z965,(R (R Z1875 u5 5) u33 33),Z2583,Z3509⟩,⟨(R u71 Z1148 71),(R u57 Z2083 57),Z2729,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3739,Z161,Z161⟩,(R u71 Z1156 71),(R (R Z2138 u44 44) u58 58),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z557,Z3885,Z557,Z557⟩,(R u29 Z1484 29),(R Z2326 u125 125),(R Z3104 u122 122)⟩,⟨⟨Z735,Z4125,Z735,Z735⟩,(R (R Z1716 u2 2) u33 33),Z2414,Z3319⟩,⟨Z975,(R u97 Z1890 97),(R Z2593 u122 122),Z3521⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3774,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u26 Z1281 26),(R (R Z2194 u44 44) u59 59),Z2788⟩,⟨⟨(R Z602 u5 5),Z4035,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1528 u90 90) u93 93),Z2345,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z777,Z4141,Z777,Z777⟩,Z1763,Z2434,Z3359⟩,⟨(R u29 Z1019 29),(R u70 Z1944 70),(R (R Z2642 u113 113) u123 123),Z3589⟩⟩,⟨⟨⟨Z425,Z3817,Z425,Z425⟩,Z1375,Z2256,(R Z2831 u56 56)⟩,⟨⟨(R u70 Z661 70),Z4093,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1570,Z2368,Z3231⟩,⟨⟨(R u26 Z850 26),Z4157,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1802,Z2480,Z3415⟩,⟨(R u6 Z1077 6),(R u7 Z1978 7),Z2675,Z3644⟩⟩,⟨⟨⟨(R u91 Z506 91),Z3863,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1410 91),Z2272,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z697 7),(R (R Z4109 u56 56) u120 120),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1634,Z2390,Z3293⟩,⟨(R (R Z924 u3 3) u27 27),Z1845,Z2545,Z3469⟩,⟨(R u7 Z1118 7),(R (R Z2035 u8 8) u56 56),Z2703,Z3703⟩⟩⟩,⟨⟨⟨⟨Z187,Z3754,Z187,Z187⟩,Z1168,(R (R Z2143 u44 44) u58 58),Z2760⟩,⟨⟨Z569,Z4020,Z569,Z569⟩,(R u29 (R u26 Z1488 26) 29),Z2330,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z749,Z4129,Z749,Z749⟩,(R u97 Z1724 97),Z2419,Z3323⟩,⟨Z983,(R u6 Z1909 6),Z2600,Z3545⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3780,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2214,(R Z2801 u120 120)⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u93 93),Z4039,(R (R (R Z632 u69 69) u73 73) u93 93),(R (R (R Z632 u69 69) u73 73) u93 93)⟩,Z1534,Z2353,Z3199⟩,⟨⟨(R Z787 u72 72),Z4145,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u97 Z1774 97),(R (R Z2456 u44 44) u64 64),Z3376⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R u70 Z1950 70),Z2647,Z3596⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3833,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u26 Z1389 26),Z2260,Z2846⟩,⟨⟨(R u70 Z670 70),Z4097,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1587,Z2374,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u26 Z860 26),Z4161,(R u26 Z860 26),(R u26 Z860 26)⟩,(R Z1821 u44 44),Z2485,Z3425⟩,⟨(R u70 Z1091 70),(R u71 Z1994 71),Z2682,Z3654⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u73 73),Z3873,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1420,Z2280,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4113,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1638,Z2395,Z3300⟩,⟨(R u91 Z942 91),Z1849,Z2553,Z3488⟩,⟨(R u7 Z1127 7),(R (R Z2061 u72 72) u120 120),Z2712,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3759,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1190,(R (R Z2166 u105 105) u122 122),Z2771⟩,⟨⟨Z576,Z4024,Z576,Z576⟩,(R u26 Z1493 26),Z2334,(R u57 Z3122 57)⟩,⟨⟨Z758,Z4133,Z758,Z758⟩,Z1731,Z2424,Z3333⟩,⟨Z995,(R u6 Z1920 6),(R Z2616 u59 59),Z3550⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3786,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u91 Z1353 91),(R Z2221 u123 123),Z2806⟩,⟨⟨(R u6 Z642 6),Z4043,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1543,Z2358,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),(R (R Z4149 u56 56) u120 120),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1780,(R (R Z2460 u44 44) u64 64),Z3384⟩,⟨(R u6 Z1063 6),(R u7 Z1962 7),Z2655,Z3618⟩⟩,⟨⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3840,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1393,Z2264,(R Z2853 u120 120)⟩,⟨⟨(R u70 Z677 70),Z4101,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1613 u64 64),Z2382,Z3247⟩,⟨⟨(R (R (R Z892 u66 66) u81 81) u90 90),Z4165,(R (R (R Z892 u66 66) u81 81) u90 90),(R (R (R Z892 u66 66) u81 81) u90 90)⟩,Z1828,(R u57 Z2493 57),Z3434⟩,⟨(R u70 Z1099 70),(R u71 Z2002 71),Z2689,Z3663⟩⟩,⟨⟨⟨Z533,Z3877,Z533,Z533⟩,(R u29 Z1436 29),Z2298,Z3096⟩,⟨⟨(R u71 Z720 71),Z4117,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u97 (R u65 Z1679 65) 97),Z2401,Z3309⟩,⟨Z953,Z1860,(R Z2565 u58 58),Z3500⟩,⟨(R u71 Z1142 71),(R u57 Z2074 57),Z2722,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3767,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1212 u72 72) u120 120),Z2170,Z2784⟩,⟨⟨Z580,(R (R Z4028 u56 56) u120 120),Z580,Z580⟩,(R u26 Z1499 26),Z2340,Z3167⟩,⟨⟨Z768,Z4137,Z768,Z768⟩,Z1746,Z2430,Z3341⟩,⟨Z1002,(R u6 Z1925 6),Z2627,Z3568⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3803,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u91 (R u89 Z1360 89) 91),Z2252,Z2821⟩,⟨⟨(R u6 Z650 6),Z4047,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1565 91),Z2362,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z811 1),Z4153,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1789,Z2467,Z3390⟩,⟨(R u6 Z1071 6),(R u7 Z1971 7),Z2662,Z3633⟩⟩,⟨⟨⟨Z481,Z3859,Z481,Z481⟩,(R u91 Z1406 91),Z2268,(R Z2857 u120 120)⟩,⟨⟨(R u7 Z688 7),Z4105,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1625,Z2386,(R (R Z3260 u123 123) u125 125)⟩,⟨Z899,Z1837,(R u57 Z2506 57),Z3445⟩,⟨Z1105,Z2011,(R Z2696 u120 120),Z3689⟩⟩,⟨⟨⟨(R Z551 u44 44),Z3881,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u29 (R Z1454 u25 25) 29),Z2304,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z4121,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1705,Z2410,(R Z3315 u120 120)⟩,⟨Z966,(R u97 Z1883 97),(R (R Z2588 u113 113) u122 122),Z3510⟩,⟨(R u71 Z1150 71),(R Z2086 u33 33),(R (R Z2747 u113 113) u125 125),Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2302540 ok2302540)
