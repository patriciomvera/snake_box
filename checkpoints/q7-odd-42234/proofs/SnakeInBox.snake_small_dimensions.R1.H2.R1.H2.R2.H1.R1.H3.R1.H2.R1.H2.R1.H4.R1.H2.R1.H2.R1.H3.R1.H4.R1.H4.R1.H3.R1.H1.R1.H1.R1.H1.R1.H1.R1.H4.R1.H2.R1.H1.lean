import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2464817 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 68726792478797) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 3490121) (lf 2885984291) (lf 2885984291)) (node (lf 104466155389082) (lf 128656283091016) (lf 104466155389082) (lf 104466155389082)) (lf 5839151171)) (node (node (lf 385055) (lf 132507192107217) (lf 385055) (lf 385055)) (node (lf 128104984289417) (lf 3309933) (lf 128104984289417) (lf 128104984289417)) (lf 106115691389089) (lf 9150593986187708924056)) (node (node (lf 47830433718291) (lf 7382745150) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 1187847) (lf 11745452199) (lf 11745452199)) (lf 5839069255) (lf 1843297)) (node (node (lf 2214830107) (lf 3244321) (lf 2214830107) (lf 2214830107)) (node (lf 4228325415) (lf 98966247473176) (lf 4228325415) (lf 4228325415)) (lf 5436448837) (lf 1612349146315407398))) (node (node (node (lf 1597603) (lf 130307900350637) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3277139) (lf 55528357437477) (lf 55528357437477)) (node (lf 95507501207548606221221916) (lf 131955757547606) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 14497259716)) (node (node (lf 401425) (lf 9445818464107210014896) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 3449251) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 14899962058)) (node (node (lf 18143619768341) (lf 3162371) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 14228185172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 57729796874311) (lf 141302345375905)) (node (node (lf 846764701413228692) (lf 3522857) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8120639541) (lf 109962437656616) (lf 8120639541) (lf 8120639541)) (lf 6376005711) (lf 66527500738601))) (node (node (node (lf 1122439) (lf 1957999) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 3440987) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905971885) (lf 136354743648356) (lf 139100905971885) (lf 139100905971885)) (lf 14967054551)) (node (node (lf 10134659219) (lf 8121024568) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 1187973) (lf 3288703013) (lf 3288703013)) (lf 46734143692867) (lf 68725987057749)) (node (node (lf 119307817394325) (lf 3227913) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497287824) (lf 16912539772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119311039013001) (lf 1876069)) (node (node (lf 10671579287) (lf 3408183) (lf 10671579287) (lf 10671579287)) (node (lf 66524279021593) (lf 123157382692916) (lf 66524279021593) (lf 66524279021593)) (lf 16040714439) (lf 1117024664621449416))) (node (node (node (lf 368669) (lf 132507192090799) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 3424613) (lf 26940786663461) (lf 26940786663461)) (lf 516143) (lf 136903762043033)) (node (node (lf 99516071190675) (lf 208915598639164) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 14362386518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 6376087639)) (node (node (lf 50031738707987) (lf 3227925) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286613) (lf 14362484822) (lf 33538930286613) (lf 33538930286613)) (lf 120410416455883) (lf 129757943210180)) (node (node (lf 87046200935750735069642768) (lf 3473729) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (lf 123709085573321) (lf 131407546245323)))) (node (node (node (node (lf 286739) (lf 62129722662957) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 3244363) (lf 3422904355) (lf 3422904355)) (node (lf 33539064504365) (lf 117661971955796) (lf 33539064504365) (lf 33539064504365)) (lf 102157552558725185994768402)) (node (node (lf 1433745) (lf 141303419363537) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 3408241) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 52233044189211)) (node (node (lf 5838659603) (lf 141304224686305) (lf 5838659603) (lf 5838659603)) (node (lf 16040452263) (lf 10201653272) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 1585320401457348688)) (node (node (lf 2214830101) (lf 3391779) (lf 2214830101) (lf 2214830101)) (node (lf 4228276247) (lf 116558433779736) (lf 4228276247) (lf 4228276247)) (lf 7315497029) (lf 7047258185))) (node (node (node (lf 172037) (lf 132507057823949) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 3424597) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187741) (lf 125358956118106) (lf 106115557187741) (lf 106115557187741)) (lf 14295793812)) (node (node (lf 1450129) (lf 9445818463007429755056) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 3391869) (lf 129205167038635) (lf 129205167038635)) (lf 6644342851) (lf 14698496154)) (node (node (lf 18143619751945) (lf 3227907) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 14630838362) (lf 106114751783085) (lf 106114751783085)) (lf 99135754491495030974873608) (lf 1153045214564843680)) (node (node (lf 4228128799) (lf 3260715) (lf 4228128799) (lf 4228128799)) (node (lf 3825541145) (lf 123156577386536) (lf 3825541145) (lf 3825541145)) (lf 6375989319) (lf 62129453998121))) (node (node (node (lf 1122313) (lf 7584211023) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 3277149) (lf 1368103) (lf 1368103)) (node (lf 9298010295745849426076) (lf 138554169589866) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14967038103)) (node (node (lf 1220629) (lf 16712016089) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 11275378728) (lf 7315234853) (lf 7315234853)) (lf 55531042021443) (lf 68725718556749)) (node (node (lf 119307817394313) (lf 3260685) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187619) (lf 11275477032) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 59930430971941)) (node (node (lf 14966579351) (lf 3522871) (lf 14966579351) (lf 14966579351)) (node (lf 101716973658265) (lf 136351522422836) (lf 101716973658265) (lf 101716973658265)) (lf 53331750412361) (lf 1117024664621220008))) (node (node (node (lf 1417361) (lf 131407344681134) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 3359079) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105565935485086) (lf 136903762026697)) (node (node (lf 117110136283283) (lf 17181941996) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 15033475168) (lf 4228259887) (lf 4228259887)) (lf 125908377215173) (lf 6376054815)) (node (node (lf 102815008792731) (lf 3375385) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363446580124630417428) (lf 15033573472) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314784459) (lf 129757741613220)) (node (node (lf 106113677910169) (lf 3457347) (lf 106113677910169) (lf 106113677910169)) (node (lf 11584834534455804051482) (lf 119859653066816) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132505178579145) (lf 130857723322570)))) (node (node (node (node (lf 1204357) (lf 68726792429613) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 3359055) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860061) (lf 128657088397396) (lf 68723570860061) (lf 68723570860061)) (lf 46734814781461)) (node (node (lf 1695879) (lf 141303419347153) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 3506545) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 52232909905995)) (node (node (lf 118207768879251) (lf 141303956250817) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416622121) (lf 12080701492) (lf 35737416622121) (lf 35737416622121)) (lf 927851487757353094) (lf 1585320401323032608)) (node (node (lf 6241361941) (lf 3195173) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973103820822) (lf 125354526933016) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 15906480331) (lf 7584161833))) (node (node (node (lf 1220741) (lf 139104127590605) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 3359063) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021045) (lf 138553095848026) (lf 139100906021045) (lf 139100906021045)) (lf 52232641470487)) (node (node (lf 1812111379) (lf 203416228479026) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 3506557) (lf 129205167022243) (lf 129205167022243)) (lf 6644392003) (lf 68725987057755)) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132504104607919) (lf 15301927012) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147973) (lf 7181475939)) (node (node (lf 6375596059) (lf 3309873) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542169) (lf 136350717116456) (lf 35737953542169) (lf 35737953542169)) (lf 14027448523) (lf 132506789388457))) (node (node (node (lf 79791760605864921497911300) (lf 909419) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 335911) (lf 3375457) (lf 335911) (lf 335911)) (lf 4362592315) (lf 119311441764553)) (node (node (lf 46732801122323) (lf 141303956185273) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 12483338298) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 1826911)) (node (node (lf 7969822186296669536392) (lf 3211535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417811) (lf 12483436602) (lf 417811) (lf 417811)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 35736342749209) (lf 3522875) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184553) (lf 116560715481146) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192781) (lf 61030211084331))) (node (node (node (lf 1679517) (lf 62129856913489) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 3506535) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356162593) (lf 123709622395033)) (node (node (lf 117110136348821) (lf 16980476092) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 15704563818) (lf 7449468971) (lf 7449468971)) (lf 8412670170696942895236) (lf 123710025195679)) (node (node (lf 120409073885339) (lf 3490073) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 15704662122) (lf 101716973625493) (lf 101716973625493)) (lf 129207314768067) (lf 7449894951)) (node (node (lf 123705863938201) (lf 3342661) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559979) (lf 131954281152576) (lf 105016045559979) (lf 105016045559979)) (lf 8855378520966094717072) (lf 130857655943338)))) (node (node (node (node (lf 1335431) (lf 132507057873101) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 3260753) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311917) (lf 119861129461846) (lf 68723839311917) (lf 68723839311917)) (lf 1531270608053633044)) (node (node (lf 927837191354318982) (lf 141303419314353) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 3473779) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 12765570287955624935450)) (node (node (lf 963853893275631750) (lf 1157563659344281792) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 62125695672361) (lf 12886007872) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 141302345490641)) (node (node (lf 12684861595) (lf 3408169) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 138548666662936) (lf 1515577) (lf 1515577)) (lf 1062963875027697860) (lf 66528037642341))) (node (node (node (lf 73735) (lf 8855504637150434525356) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 3490135) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138589) (lf 136354475212896) (lf 106115557138589) (lf 106115557138589)) (lf 1540282755446358038)) (node (node (lf 5570224147) (lf 991336) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 1105925) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 51133398294557)) (node (node (lf 119307280507029) (lf 3547567) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607913) (lf 16107233392) (lf 132504104607913) (lf 132504104607913)) (lf 114912455598217) (lf 811075)) (node (node (lf 10805829787) (lf 3473717) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119897) (lf 109963242962996) (lf 66524279119897) (lf 66524279119897)) (lf 13893198023) (lf 136905372803273))) (node (node (node (lf 7379454313395251101828) (lf 7449960495) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92370185240710) (lf 3490145) (lf 92370185240710) (lf 92370185240710)) (lf 4362592287) (lf 136904298930391)) (node (node (lf 46732801187861) (lf 2072701) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 13422862408) (lf 15906250925) (lf 15906250925)) (lf 112713432342723) (lf 6510338135)) (node (node (lf 32437673631771) (lf 3326223) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661834789) (lf 13422960712) (lf 33538661834789) (lf 33538661834789)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 53328528777241) (lf 3350935) (lf 53328528777241) (lf 53328528777241)) (node (lf 1116998273120764072) (lf 125356808634426) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 101553901350691461298487312) (lf 13355938164705535475786))) (node (node (node (lf 385041) (lf 13577312605488242360368) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 3441003) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238779502624) (lf 8265118743802991411352)) (node (node (lf 7822230220957683957892) (lf 901182) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 16644087928) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 120409073868947) (lf 3244315) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167217803412) (lf 16644186232) (lf 101167217803412) (lf 101167217803412)) (lf 1679437) (lf 1612349146718289958)) (node (node (lf 8264866511433774596240) (lf 3375433) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 104466222637226) (lf 117661166649416) (lf 104466222637226) (lf 104466222637226)) (lf 6107603027) (lf 62129722712141))))) (node (node (node (node (node (lf 155655) (lf 68726792478765) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 3539273) (lf 6644080675) (lf 6644080675)) (node (lf 1548349) (lf 131954818023496) (lf 1548349) (lf 1548349)) (lf 5839151123)) (node (node (lf 647199) (lf 141303419363561) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 3342701) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 1794139)) (node (node (lf 2080579607) (lf 141304224751857) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 1105937) (lf 12819226795) (lf 12819226795)) (lf 5839052867) (lf 53332690051153)) (node (node (lf 1946378261) (lf 3277089) (lf 1946378261) (lf 1946378261)) (node (lf 4228325399) (lf 102264782405656) (lf 4228325399) (lf 4228325399)) (lf 6241787981) (lf 1908841))) (node (node (node (lf 873787397950718084) (lf 139104127639757) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3342675) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714830349899919622172) (lf 136353804124246) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 118761551593620)) (node (node (lf 663569) (lf 8892402629997261095088) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 3187075) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 122060489179290)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494649641645491191824) (lf 14362001415) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 57729796874309) (lf 1153045214564909264)) (node (node (lf 1302559) (lf 3162411) (lf 1302559) (lf 1302559)) (node (lf 4362543145) (lf 116559507521576) (lf 4362543145) (lf 4362543145)) (lf 7449747535) (lf 57731139051561))) (node (node (node (lf 1237127) (lf 7584211051) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 3490139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905971869) (lf 138553766936676) (lf 139100905971869) (lf 139100905971869)) (lf 14564384919)) (node (node (lf 10403094675) (lf 17249018089) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 10200743941) (lf 4094042157) (lf 4094042157)) (lf 55530236715075) (lf 53332555767837)) (node (node (lf 101715094446217) (lf 3178765) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827363070096) (lf 10200743953) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107132035209) (lf 59930162520133)) (node (node (lf 12819095707) (lf 3424567) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703145) (lf 125356405981236) (lf 106115288703145) (lf 106115288703145)) (lf 16040845519) (lf 1117024664621449384))) (node (node (node (lf 630813) (lf 131957436268750) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 3457381) (lf 31338833174565) (lf 31338833174565)) (lf 516127) (lf 123709622493385)) (node (node (lf 117108257235091) (lf 1711436585126035516) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 14630469637) (lf 1433647) (lf 1433647)) (lf 125908377182403) (lf 6376087631)) (node (node (lf 10404224882845128286226) (lf 3277077) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638464533) (lf 14630469649) (lf 31339638464533) (lf 31339638464533)) (lf 129206509478091) (lf 129757943210148)) (node (node (lf 87046201075363972919820304) (lf 3522881) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 34638710399019) (lf 109964048269376) (lf 34638710399019) (lf 34638710399019)) (lf 132505178595529) (lf 131407546245291)))) (node (node (node (node (lf 548883) (lf 68727060930637) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 3260747) (lf 6644129827) (lf 6644129827)) (node (lf 33539064504349) (lf 119860995244116) (lf 33539064504349) (lf 33539064504349)) (lf 1744981)) (node (node (lf 1695889) (lf 132507191877809) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 3441009) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 51133398278219)) (node (node (lf 5838725143) (lf 141304224686273) (lf 5838725143) (lf 5838725143)) (node (lf 16040583343) (lf 11274616839) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 1585320401457348640)) (node (node (lf 4093911069) (lf 3424547) (lf 4093911069) (lf 4093911069)) (node (lf 3422871575) (lf 117657945423896) (lf 3422871575) (lf 3422871575)) (lf 7315628109) (lf 7047258153))) (node (node (node (lf 303109) (lf 132507057823917) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 3473749) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472891) (lf 128657491050586) (lf 139101174472891) (lf 139101174472891)) (lf 118761551593620)) (node (node (lf 1712273) (lf 811091) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 3416479) (lf 102816082649251) (lf 102816082649251)) (lf 5033746499) (lf 122060489179290)) (node (node (lf 84626873552489231146975240) (lf 3260675) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030849709) (lf 15033171975) (lf 132503030849709) (lf 132503030849709)) (lf 12101532526851584983048) (lf 9445746397715736690848)) (node (node (lf 6375612447) (lf 3309867) (lf 6375612447) (lf 6375612447)) (node (lf 8120639529) (lf 125355600674856) (lf 8120639529) (lf 8120639529)) (lf 7449731143) (lf 66527500509225))) (node (node (node (lf 40134926082057) (lf 7584210991) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782947) (lf 3342685) (lf 2751782947) (lf 2751782947)) (node (lf 9298023808193998979228) (lf 136355548954736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14430036119)) (node (node (lf 29138736029715) (lf 16712016057) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 12080021509) (lf 7315365933) (lf 7315365933)) (lf 46734412161093) (lf 68725718556701)) (node (node (lf 6789122479188201341064) (lf 3293453) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 12080021521) (lf 3557187603) (lf 3557187603)) (lf 8560262138234951729288) (lf 57731139018789)) (node (node (lf 14966841503) (lf 3359035) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280873) (lf 138550545711156) (lf 136901614280873) (lf 136901614280873)) (lf 62127843434569) (lf 1925227))) (node (node (node (lf 1679505) (lf 1974385) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 3408231) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015844126878) (lf 119311307448473)) (node (node (lf 99516339658901) (lf 140754468831420) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 15301640197) (lf 7449485359) (lf 7449485359)) (lf 125908377247941) (lf 105784551419033653416149022)) (node (node (lf 120407194837147) (lf 3408153) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 15301640209) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416439491) (lf 7449944135)) (node (node (lf 123705863954585) (lf 3178821) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584834534455803985946) (lf 123158187999296) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353741) (lf 130857723322538)))) (node (node (node (node (lf 1335429) (lf 110016382146554406048989228) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3178833) (lf 11476983971) (lf 11476983971)) (node (lf 35738221977645) (lf 131955623329876) (lf 35738221977645) (lf 35738221977645)) (lf 51132995510293)) (node (node (lf 1433759) (lf 141303419347121) (lf 1433759) (lf 1433759)) (node (lf 58827026554915) (lf 3359091) (lf 58827026554915) (lf 58827026554915)) (lf 141300197630113) (lf 52232909905947)) (node (node (lf 118208171548823) (lf 141303956119745) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 12482723847) (lf 62125695688745) (lf 62125695688745)) (lf 963880284776317062) (lf 123710025179345)) (node (node (lf 6241624093) (lf 3227941) (lf 6241624093) (lf 6241624093)) (node (lf 1396146674166186006) (lf 128653061865496) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 14027432133) (lf 8121032777))) (node (node (node (lf 1351813) (lf 139104127590573) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 3408215) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021037) (lf 125359358771296) (lf 139100906021037) (lf 139100906021037)) (lf 47834326425623)) (node (node (lf 3422724115) (lf 2040023) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 3539325) (lf 837765199746654370) (lf 837765199746654370)) (lf 97322144410151951708749891) (lf 53332555816989)) (node (node (lf 10330428900450345598984) (lf 3449251) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766697) (lf 15704342535) (lf 106114751766697) (lf 106114751766697)) (lf 110514274869385) (lf 6778806339)) (node (node (lf 4228112407) (lf 3375413) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023605) (lf 138549740404776) (lf 66524816023605) (lf 66524816023605)) (lf 14027448519) (lf 136904835899593))) (node (node (node (lf 110512261243017) (lf 7449960527) (lf 110512261243017) (lf 110512261243017)) (node (lf 319523) (lf 3408225) (lf 319523) (lf 319523)) (lf 4362592303) (lf 136903762043093)) (node (node (lf 29139004497941) (lf 141303956054201) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 12885426181) (lf 15906218155) (lf 15906218155)) (lf 97926090784102505085681668) (lf 53332690034775)) (node (node (lf 7969822190145161576584) (lf 3244303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840803) (lf 12885426193) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 13134550210374361710628)) (node (node (lf 53328528793625) (lf 3178813) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184537) (lf 117660227125306) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192777) (lf 59930565173323))) (node (node (node (lf 1679533) (lf 13577312605488510992464) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 3539303) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96716463925156082222497824) (lf 136904298930329)) (node (node (lf 6641530511650192507012) (lf 140754468831420) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 16107044869) (lf 4228243495) (lf 4228243495)) (lf 8412670172895966150788) (lf 123710025162959)) (node (node (lf 102815008776339) (lf 3522841) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 16107044881) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 6644359207)) (node (node (lf 123708011454621) (lf 3211591) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559963) (lf 136352327729216) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906966672) (lf 1941613)))) (node (node (node (node (lf 1597575) (lf 132507057873069) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 3342673) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311901) (lf 123159664394326) (lf 68723839311901) (lf 68723839311901)) (lf 12544200348022960848916)) (node (node (lf 1187857) (lf 132506789224625) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 3506547) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 12765561280206010400794)) (node (node (lf 963857191877664902) (lf 1157563659344150720) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62126769446957) (lf 13422362631) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 10805813397) (lf 3424553) (lf 10805813397) (lf 10805813397)) (node (lf 4362543157) (lf 98967321215016) (lf 4362543157) (lf 4362543157)) (lf 1695823) (lf 62129454227529))) (node (node (node (lf 188423) (lf 9298240007368015970476) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 3539287) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472885) (lf 138553498501216) (lf 139101174472885) (lf 139101174472885)) (lf 1540278906820018198)) (node (node (lf 3422773267) (lf 8121024568) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 1089543) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 68725718605901)) (node (node (lf 119307817394327) (lf 3383707) (lf 119307817394327) (lf 119307817394327)) (node (lf 7084346957107568115856) (lf 16643981319) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906181) (lf 811043)) (node (node (lf 10805829783) (lf 3506485) (lf 10805829783) (lf 10805829783)) (node (lf 35737953443865) (lf 116560312827956) (lf 35737953443865) (lf 35737953443865)) (lf 14966972619) (lf 136905372803241))) (node (node (node (lf 237585) (lf 909391) (lf 237585) (lf 237585)) (node (lf 95668787273862) (lf 3514795) (lf 95668787273862) (lf 95668787273862)) (lf 516155) (lf 123709622509721)) (node (node (lf 83417800140907063963435012) (lf 68726792364093) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 14227767301) (lf 12684992677) (lf 12684992677)) (lf 117111478853827) (lf 53332690001951)) (node (node (lf 50031738724379) (lf 3490067) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 14227767313) (lf 33538661834773) (lf 33538661834773)) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 53330676293661) (lf 3375425) (lf 53330676293661) (lf 53330676293661)) (node (lf 1116998273120764056) (lf 128655343566906) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 114912858317001) (lf 13355938164705535475754))) (node (node (node (lf 647185) (lf 13577312604388730732592) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 3457387) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238511067168) (lf 9150593986187843240088)) (node (node (lf 7822230220957885309060) (lf 770110) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 16912449541) (lf 11879702695) (lf 11879702695)) (lf 4899528771) (lf 1008928926708908190)) (node (node (lf 837756402579759250) (lf 3277083) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 16912449553) (lf 103366241058964) (lf 103366241058964)) (lf 5436448843) (lf 13208364209916231598118)) (node (node (lf 8265006124671624773776) (lf 3408201) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 104466222637210) (lf 119860189937736) (lf 104466222637210) (lf 104466222637210)) (lf 5704933443) (lf 68726792478821))))) (node (node (node (node (node (lf 286727) (lf 68727060930661) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 3162443) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026805) (lf 136352864600136) (lf 35738222026805) (lf 35738222026805)) (lf 6107586627)) (node (node (lf 9961593105864873607174) (lf 132507192074449) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 3285391) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 52233044189267)) (node (node (lf 47830836387863) (lf 141304224751841) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 1187975) (lf 16040452267) (lf 16040452267)) (lf 5839118407) (lf 53332689952801)) (node (node (lf 4093878299) (lf 3326241) (lf 4093878299) (lf 4093878299)) (node (lf 3825524759) (lf 105563317338136) (lf 3825524759) (lf 3825524759)) (lf 7315529805) (lf 7584161893))) (node (node (node (lf 1089541) (lf 139104127639725) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 3375445) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187765) (lf 138552827412566) (lf 106115557187765) (lf 106115557187765)) (lf 14497259668)) (node (node (lf 1187977) (lf 9445818464107209818288) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 3219847) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 14899962010)) (node (node (lf 31337759301653) (lf 3195139) (lf 31337759301653) (lf 31337759301653)) (node (lf 91882494649641645356941328) (lf 14362402902) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 12101532530700077023300) (lf 1013431976446263456)) (node (node (lf 2214846491) (lf 3195179) (lf 2214846491) (lf 2214846491)) (node (lf 4362543129) (lf 117659019165736) (lf 4362543129) (lf 4362543129)) (lf 6375989323) (lf 66528037642313))) (node (node (node (lf 1368199) (lf 7584211051) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 3178845) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7084401006900703232156) (lf 131957099724906) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14967038151)) (node (node (lf 10403111059) (lf 17249018073) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 10201636888) (lf 7315267629) (lf 7315267629)) (lf 46734412128323) (lf 68725987057741)) (node (node (lf 119309428007061) (lf 3195149) (lf 119309428007061) (lf 119309428007061)) (node (lf 434227) (lf 10201735192) (lf 434227) (lf 434227)) (lf 8560262142083443769540) (lf 59930162520101)) (node (node (lf 14966579355) (lf 3473719) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703129) (lf 128654940913716) (lf 106115288703129) (lf 106115288703129)) (lf 8781650092566125297862) (lf 1080992018976014504))) (node (node (node (lf 9887797121271134814212) (lf 131957436268718) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174537) (lf 3506533) (lf 31338833174537) (lf 31338833174537)) (lf 106115691405487) (lf 136904298930389)) (node (node (lf 99516339626131) (lf 1711436585126035516) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 14630821978) (lf 3288719403) (lf 3288719403)) (lf 117111747322053) (lf 6376087583)) (node (node (lf 10404368998033204142098) (lf 3211543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 14630920282) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 106113677910173) (lf 3547567) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576115755) (lf 116561118134336) (lf 34638576115755) (lf 34638576115755)) (lf 132506252353743) (lf 130307900137643)))) (node (node (node (node (lf 548899) (lf 68727060930605) (lf 548899) (lf 548899)) (node (lf 87650737709102135901454371) (lf 3293515) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570860085) (lf 123159530176596) (lf 68723570860085) (lf 68723570860085)) (lf 51132995625029)) (node (node (lf 1302663) (lf 141303419347177) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 3457393) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 51133398278171)) (node (node (lf 84023517438318590189256710) (lf 141304224555201) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 11275395112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 12986944728738600452128)) (node (node (lf 6241394717) (lf 3457315) (lf 6241394717) (lf 6241394717)) (node (lf 4228177943) (lf 119856968712216) (lf 4228177943) (lf 4228177943)) (lf 14027432139) (lf 8121098345))) (node (node (node (lf 565253) (lf 139104396091597) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 3490133) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 131956025983066) (lf 103916399665325) (lf 103916399665325)) (lf 1761367)) (node (node (lf 1204243) (lf 811059) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 3441021) (lf 129204361715875) (lf 129204361715875)) (lf 5570617411) (lf 53332555817045)) (node (node (lf 10330320810210796666888) (lf 3326211) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751783081) (lf 15033491552) (lf 106114751783081) (lf 106114751783081)) (lf 12101532530700077023240) (lf 1153045214162190496)) (node (node (lf 2080595991) (lf 3178801) (lf 2080595991) (lf 2080595991)) (node (lf 8120639513) (lf 128654135607336) (lf 8120639513) (lf 8120639513)) (lf 7449862223) (lf 136905372803301))) (node (node (node (lf 79790579942186610048679940) (lf 7584211023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 3318163) (lf 3154452519) (lf 3154452519)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (lf 999917878962077846)) (node (node (lf 46730922074131) (lf 16711884985) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 12080685108) (lf 11879686315) (lf 11879686315)) (lf 55530505183301) (lf 105180088500219139439820828)) (node (node (lf 7969714099905612644488) (lf 3326221) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 483379) (lf 12080783412) (lf 483379) (lf 483379)) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 3391803) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280857) (lf 105565599039546) (lf 136901614280857) (lf 136901614280857)) (lf 53331750395977) (lf 61030211084387))) (node (node (node (lf 1286277) (lf 62129856946281) (lf 1286277) (lf 1286277)) (node (lf 89464347790445215167578120) (lf 3424615) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1581121) (lf 136903762026649)) (node (node (lf 117108525703317) (lf 17181941948) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 15301910628) (lf 3154468903) (lf 3154468903)) (lf 7822338331541218279556) (lf 123710025195735)) (node (node (lf 102814874558611) (lf 3424537) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 15302008932) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509461699) (lf 7449944103)) (node (node (lf 123708011454623) (lf 3195205) (lf 123708011454623) (lf 123708011454623)) (node (lf 11584825526706189451290) (lf 125357211287616) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 132506252353737) (lf 1071986469458493610)))) (node (node (node (node (lf 1597573) (lf 132507057873125) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 3211601) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738221977629) (lf 136353669906516) (lf 35738221977629) (lf 35738221977629)) (lf 1531274456545771588)) (node (node (lf 1695903) (lf 132507057660081) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 3391859) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 12765570287955625001034)) (node (node (lf 118208171532435) (lf 141303419248833) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446959) (lf 12483354682) (lf 62126769446959) (lf 62126769446959)) (lf 963883583378350214) (lf 141302345490649)) (node (node (lf 10805813403) (lf 3309861) (lf 10805813403) (lf 10805813403)) (node (lf 1396149973103722518) (lf 131951596797976) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15906513101) (lf 8121032745))) (node (node (node (lf 1613957) (lf 9298240007368016167116) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 3424599) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021021) (lf 128657893703776) (lf 139100906021021) (lf 139100906021021)) (lf 52232641372183)) (node (node (lf 5570207763) (lf 2031830) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 3383707) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 51133398294605)) (node (node (lf 10330428900450345582600) (lf 3482023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030833321) (lf 15704580202) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013061) (lf 6778806307)) (node (node (lf 6375596055) (lf 3391797) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 102266661453876) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 136904835899561))) (node (node (node (lf 6198790635083801870468) (lf 7449960495) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 385063) (lf 3440993) (lf 385063) (lf 385063)) (lf 532543) (lf 119311441764505)) (node (node (lf 46731190542357) (lf 136904835801273) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 12885991488) (lf 11879686309) (lf 11879686309)) (lf 97926681079912863791333380) (lf 6510338139)) (node (node (lf 7969822190145161560200) (lf 3260687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 12886089792) (lf 3959840787) (lf 3959840787)) (lf 58829979639883) (lf 13134568224772871192612)) (node (node (lf 53330676293663) (lf 3277117) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614182553) (lf 119859250413626) (lf 136901614182553) (lf 136901614182553)) (lf 101553310987325458780586000) (lf 59930565173291))) (node (node (node (lf 918828892453732484) (lf 13577312605488510992432) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 3359083) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568176) (lf 136903761928345)) (node (node (lf 7822122132367603810436) (lf 7449862207) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 16107217008) (lf 7449468967) (lf 7449468967)) (lf 8412670172896167501956) (lf 123710025162911)) (node (node (lf 120407194820755) (lf 3162395) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 16107315312) (lf 103366442524836) (lf 103366442524836)) (lf 1053955576194228418) (lf 7449665575)) (node (node (lf 123708011454617) (lf 3227975) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399583387) (lf 138551351017536) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609772716176) (lf 62129722712165)))) (node (node (node (node (lf 1335443) (lf 139104127639781) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3195219) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810925) (lf 125358687682646) (lf 68723570810925) (lf 68723570810925)) (lf 1531274456545656852)) (node (node (lf 139273) (lf 141303419117745) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 3539315) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933327044768) (lf 12765570287405265141786)) (node (node (lf 963857191810515078) (lf 1157563658807279808) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62126769446953) (lf 13422878792) (lf 62126769446953) (lf 62126769446953)) (lf 57729259987013) (lf 141302345490593)) (node (node (lf 12684894365) (lf 3457321) (lf 12684894365) (lf 12684894365)) (node (lf 3825639465) (lf 102265856147496) (lf 3825639465) (lf 3825639465)) (lf 5436465227) (lf 62129454227497))) (node (node (node (lf 319495) (lf 9298226494919463764140) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 3359067) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472877) (lf 128658162139236) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446259734)) (node (node (lf 5570256915) (lf 991288) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 1187845) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 68725718605853)) (node (node (lf 88520954912905) (lf 3178761) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 16644104312) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595131529) (lf 7181459523)) (node (node (lf 12819112095) (lf 3522869) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023593) (lf 117659824472116) (lf 66524816023593) (lf 66524816023593)) (lf 16040714443) (lf 132506789159081))) (node (node (node (lf 368657) (lf 909359) (lf 368657) (lf 368657)) (node (lf 95668720124038) (lf 3375461) (lf 95668720124038) (lf 95668720124038)) (lf 4228341807) (lf 136903762043081)) (node (node (lf 83418980732527781374738436) (lf 208915598770268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 14228168788) (lf 15906218149) (lf 15906218149)) (lf 125907571876035) (lf 6510338127)) (node (node (lf 32437673615379) (lf 3522835) (lf 32437673615379) (lf 32437673615379)) (node (lf 29140480991253) (lf 14228267092) (lf 29140480991253) (lf 29140480991253)) (lf 12175328519692063703115) (lf 128108474179749)) (node (node (lf 53330676293657) (lf 3408193) (lf 53330676293657) (lf 53330676293657)) (node (lf 1116994424494424216) (lf 131953878499386) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 123709085573325) (lf 13355938164705535279146))) (node (node (node (lf 253959) (lf 132507192107241) (lf 253959) (lf 253959)) (node (lf 101716705222793) (lf 3539307) (lf 101716705222793) (lf 101716705222793)) (lf 11806208974138999439392) (lf 9150562459341049888920)) (node (node (lf 1237015) (lf 7382745150) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 16912523388) (lf 12819243183) (lf 12819243183)) (lf 47834058006599) (lf 1008928926440472734)) (node (node (lf 981871590655615122) (lf 3178785) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 16912621692) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 1612345847780524070)) (node (node (lf 1335331) (lf 3424585) (lf 1335331) (lf 1335331)) (node (lf 855787295844155546) (lf 123158724870216) (lf 855787295844155546) (lf 855787295844155546)) (lf 5704933395) (lf 59930565189709))))) (node (node (node (node (node (lf 548871) (lf 62129722662989) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 3195211) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311931) (lf 138551887888456) (lf 68723839311931) (lf 68723839311931)) (lf 6107586579)) (node (node (lf 1302673) (lf 132507192074417) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 3375473) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171361) (lf 52233044189259)) (node (node (lf 5838675991) (lf 141304224751809) (lf 5838675991) (lf 5838675991)) (node (lf 12819226791) (lf 10200743943) (lf 12819226791) (lf 12819226791)) (lf 98530627489893313900199942) (lf 53332555735073)) (node (node (lf 6241361947) (lf 3359011) (lf 6241361947) (lf 6241361947)) (node (lf 4228276263) (lf 109961363914776) (lf 4228276263) (lf 4228276263)) (lf 6241755205) (lf 8121032805))) (node (node (node (lf 73733) (lf 139104396091621) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 3391829) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187757) (lf 123159932829786) (lf 106115557187757) (lf 106115557187757)) (lf 118761551593620)) (node (node (lf 1319057) (lf 9445818464106941382832) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 3375485) (lf 129204227498147) (lf 129204227498147)) (lf 5570601027) (lf 122060489179290)) (node (node (lf 31338296188951) (lf 3219847) (lf 31338296188951) (lf 31338296188951)) (node (lf 97318524526761) (lf 14630469639) (lf 97318524526761) (lf 97318524526761)) (lf 12101424440460528091144) (lf 1153045214564909216)) (node (node (lf 2214846487) (lf 3244331) (lf 2214846487) (lf 2214846487)) (node (lf 8120705081) (lf 119858042454056) (lf 8120705081) (lf 8120705081)) (lf 7449731147) (lf 66528037642281))) (node (node (node (lf 1630343) (lf 925807) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 3195229) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401632412) (lf 136355146301546) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122609976533143)) (node (node (lf 84672462880915) (lf 17249018041) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 11274616837) (lf 4094009381) (lf 4094009381)) (lf 55530505150531) (lf 68725987057693)) (node (node (lf 101715631349897) (lf 3244301) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857203) (lf 11274616849) (lf 3959857203) (lf 3959857203)) (lf 7969930299079227113608) (lf 55531981545509)) (node (node (lf 12819095703) (lf 3506487) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184565) (lf 131953475846196) (lf 136902151184565) (lf 136902151184565)) (lf 1712209) (lf 1117020815994978472))) (node (node (node (lf 1286289) (lf 131957436039342) (lf 1286289) (lf 1286289)) (node (lf 31338833158153) (lf 3539301) (lf 31338833158153) (lf 31338833158153)) (lf 106115691405471) (lf 123709622493337)) (node (node (lf 117108525670547) (lf 141304224653501) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 15033171973) (lf 3288719399) (lf 3288719399)) (lf 125907840344261) (lf 6376054863)) (node (node (lf 10404369013426501156891) (lf 3227927) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608782356) (lf 15033171985) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206375243971) (lf 127558718357668)) (node (node (lf 123705863954589) (lf 3391811) (lf 123705863954589) (lf 123705863954589)) (node (lf 11584834534455804051498) (lf 117660629778496) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123709085556937) (lf 131407411765419)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792429645) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 3342667) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 125358553464916) (lf 68723570860077) (lf 68723570860077)) (lf 51132995624981)) (node (node (lf 1433735) (lf 132507057856721) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 3482023) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 51133398212635)) (node (node (lf 87421443301523) (lf 141303956250849) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 12080021511) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 1585320401457250336)) (node (node (lf 4093878293) (lf 3178789) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973103820838) (lf 123155503644696) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 13758980293) (lf 7584161865))) (node (node (node (lf 1122437) (lf 139104396091565) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 3539285) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399665309) (lf 136354072559706) (lf 103916399665309) (lf 103916399665309)) (lf 52232641470535)) (node (node (lf 1543675923) (lf 679987) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 3473789) (lf 129205167055019) (lf 129205167055019)) (lf 6644359235) (lf 53332555817037)) (node (node (lf 10330428900450345598996) (lf 3350935) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849705) (lf 15301640199) (lf 132503030849705) (lf 132503030849705)) (lf 12101532530700077006856) (lf 827491)) (node (node (lf 4228112411) (lf 3211569) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542185) (lf 131952670539816) (lf 35737953542185) (lf 35737953542185)) (lf 100949364644900102929465414) (lf 132506789388489))) (node (node (node (lf 79791760533807327459983364) (lf 7584210991) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154452519) (lf 3342687) (lf 3154452519) (lf 3154452519)) (node (lf 4362592315) (lf 138555109113976) (lf 4362592315) (lf 4362592315)) (lf 123709622509781)) (node (node (lf 29139004465171) (lf 141303956185305) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 12482723845) (lf 11611234469) (lf 11611234469)) (lf 55531042054213) (lf 105181121531399715726917660)) (node (node (lf 7969822190145161576596) (lf 3162383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 417827) (lf 12482723857) (lf 417827) (lf 417827)) (lf 8560262142083443753096) (lf 13134568226422340206660)) (node (node (lf 1318945) (lf 3440955) (lf 1318945) (lf 1318945)) (node (lf 106115288604825) (lf 109963645616186) (lf 106115288604825) (lf 106115288604825)) (lf 62127843418185) (lf 61030211084363))) (node (node (node (lf 1417373) (lf 62129856946225) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 3457383) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260913) (lf 136904298930377)) (node (node (lf 117110136316053) (lf 140754468831420) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 15704342533) (lf 4228243499) (lf 4228243499)) (lf 8412634141899923931268) (lf 123710025195727)) (node (node (lf 120407060603027) (lf 3473689) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 15704342545) (lf 103916265447573) (lf 103916265447573)) (lf 129207314800843) (lf 7449894983)) (node (node (lf 106113677893785) (lf 3227973) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584834533905444192282) (lf 128655746220096) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8265082710607389065360) (lf 129758144315562)))) (node (node (node (node (lf 1204359) (lf 139104396091627) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3244369) (lf 1351717) (lf 1351717)) (node (lf 68723839311925) (lf 138552693194836) (lf 68723839311925) (lf 68723839311925)) (lf 1531274456545771540)) (node (node (lf 1695919) (lf 141303419314385) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 3424627) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 12765570287955625000986)) (node (node (lf 711652314142883974) (lf 1157563659344281824) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416605737) (lf 12885426183) (lf 35737416605737) (lf 35737416605737)) (lf 963883583311200390) (lf 123710025179297)) (node (node (lf 10537361557) (lf 3375401) (lf 10537361557) (lf 10537361557)) (node (lf 1396149972701069334) (lf 136349643374616) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 15906480325) (lf 7047028777))) (node (node (node (lf 1105927) (lf 9298240007368016167084) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 3473751) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557138605) (lf 131956428636256) (lf 106115557138605) (lf 106115557138605)) (lf 1540282755446358086)) (node (node (lf 1812127763) (lf 2039929) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 57349) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 68725718605909)) (node (node (lf 88520954929301) (lf 3514795) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 16107044871) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035269) (lf 876643)) (node (node (lf 6375858207) (lf 3424565) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 105565196386356) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 7449960527) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 3473761) (lf 96218610196643) (lf 96218610196643)) (lf 4362592303) (lf 123709622509769)) (node (node (lf 46732801155093) (lf 1153058409375531192) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 13422362629) (lf 12685025453) (lf 12685025453)) (lf 97926681115943859833552900) (lf 53332690001999)) (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 13422362641) (lf 1482805) (lf 1482805)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 35736342732825) (lf 3309885) (lf 35736342732825) (lf 35736342732825)) (node (lf 864792845361676440) (lf 123157785346106) (lf 864792845361676440) (lf 864792845361676440)) (lf 101553901283135817486237712) (lf 61030076801067))) (node (node (node (lf 253969) (lf 13577312605488510795824) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 3391851) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779568160) (lf 9150593986187843240136)) (node (node (lf 7822230218758660702340) (lf 901214) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449600047) (lf 16643981317) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 122610245099727)) (node (node (lf 120409073901723) (lf 3195163) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442524820) (lf 16643981329) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173398221003) (lf 1612349146718289990)) (node (node (lf 7084274890716363292816) (lf 3342663) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 116561655005256) (lf 105015911211163) (lf 105015911211163)) (lf 5839167571) (lf 68727060930667)))) (node (node (node (node (lf 1597587) (lf 130307900350669) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3227987) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810909) (lf 128657222615126) (lf 68723570810909) (lf 68723570810909)) (lf 119311307415701)) (node (node (lf 270353) (lf 9445818464107210014928) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 3252619) (lf 96218878664867) (lf 96218878664867)) (lf 9445602263833815416992) (lf 122610245001371)) (node (node (lf 1253401) (lf 1157561459784024256) (lf 1253401) (lf 1253401)) (node (lf 91880723694654925561987088) (lf 14227767303) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 40136939708425) (lf 123709622460577)) (node (node (lf 12684861589) (lf 3506473) (lf 12684861589) (lf 12684861589)) (node (lf 3825639449) (lf 105564391079976) (lf 3825639449) (lf 3825639449)) (lf 5436465223) (lf 66527500738633))) (node (node (node (lf 581639) (lf 9298240007367613317292) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 3391835) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472861) (lf 131956697071716) (lf 139101174472861) (lf 139101174472861)) (lf 12617996332616565440534)) (node (node (lf 82814444134824463330082835) (lf 8121024568) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234859) (lf 1089553) (lf 7315234859) (lf 7315234859)) (lf 42336097181763) (lf 53332555767885)) (node (node (lf 101715631349909) (lf 3211529) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 16912449543) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668971721) (lf 7181459491)) (node (node (lf 14966595743) (lf 3359031) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023577) (lf 119858847760436) (lf 66524816023577) (lf 66524816023577)) (lf 14966972615) (lf 136904835670185))) (node (node (node (lf 630801) (lf 132507192090831) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 3391845) (lf 1384489) (lf 1384489)) (lf 4228341791) (lf 119311441666201)) (node (node (lf 86321931657363) (lf 208915598770236) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 14362001413) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 6510338079)) (node (node (lf 50031738740763) (lf 3178773) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286629) (lf 14362001425) (lf 33538930286629) (lf 33538930286629)) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 87045020344130017658339344) (lf 3440961) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1116998273120665752) (lf 136351925076026) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 132505178595533) (lf 13355938164155175485482))) (node (node (node (lf 647175) (lf 141303419363565) (lf 647175) (lf 647175)) (node (lf 128105521225897) (lf 3195245) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 9150593986187843141784)) (node (node (lf 1677910035) (lf 7382745150) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 139271) (lf 16040468655) (lf 16040468655)) (lf 5302198343) (lf 1004422578034032798)) (node (node (lf 1286173) (lf 3211553) (lf 1286173) (lf 1286173)) (node (lf 3825623063) (lf 92369177608216) (lf 3825623063) (lf 3825623063)) (lf 7315497035) (lf 1612349146718060582)) (node (node (lf 2617548835) (lf 3457353) (lf 2617548835) (lf 2617548835)) (node (lf 103366643761306) (lf 125357748158536) (lf 103366643761306) (lf 103366643761306)) (lf 6107619411) (lf 59930565189677))))))
set_option maxRecDepth 524288 in
private def p2464817 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x18da69dcaf711662b7c69d8de315a534ee69d8ade9b1f2b5c39785011a0a375c3be4d4b8f061ecc6e9443d95ee352c21e4d37927629a43be443d887a2b2c6de8ac3005600a44598adf1a6e0d141b489b5137226ec4988935126e26645318a2d1aaa235c3c18d0515d61ecc3da8ad71bb62b1a6bfca27145624c449a89fb14c635fc2974d3787a60f545698ac704a2115469b4d558cda363a6a5caf7087a2b2c6a58de115ce244c482890f15a62bec57984551aa937866f58ad3122237826f7c7b515d537b655589989bd71b646f24d7f9baa35fa6f2c45511f5376e015802704a21e5c1374d67954228d26a1c23b051110f66a18dbd15860f3401580271bb62b4c6f28deb0f0610f46ec8adb1aae289c5158931126a26645318d0515d61ed4563825104dd10f66de8ac3079a37ac33686750ce62b6c56b8ae71ace10f26f5c8d70cda19d43398adb15ae2b9c28085f7087a1b646f4cca30c6d379e55a8a309bcb376c5698d431bc7244c4888ae71bc32bcc6efc6d91bbb211c47b4ddb9a86377469c4d67944e24c46b34d399b7a2b0c1e68ddb08aa363457386731bb22b6c6ab8a2b126a298c6ea8d389bb7235c22a8dda9bbb350c69dc4551a75376e3398d8d15cd376607786249baf33b452e4dd58f061eb46e9cd0515d5374611d87b10ec5373e28087769b9b0ee445e4dcb84761ec46e4c8150ec5168e2d085a29b8f0f0c6af4d2d878634b26d8c02d004e1e946d84db5805a00a46da4dc5884a0dd26e1c3c3067212526decdbd15ee37061d688bc9b7f293c4acc085125e25626dec1071a8536ee20683e89b7329a455a89f89adf289c5558a52887b2af4016802b0052009430e86c115f623b44748403087610fc21e87f3159601d41b688310c3226e457588ab126a298c3aa4d6793f62664016802b004e1e0c6b7826f0a5e2b1c2e98d669b6f12d42884db58d8218726d9c85b11ed36c62e9852e9b5f10c44784dad82f210026d5c42b11d936a64148074934324e44d04da7902a228a4cdcaa1133536966cd88e09b47347c6754d05805a00ac6824da189d21d826cfc82d1151367641488a89af320b46bc4d9b98de26da6cccc6f1451365e4238d958e5e1dda6c9c5011b231cbc3be4d8f9aae2b6a69dc8fb1a761b645734d8d8db223ea6c5cd7b133136266c0896a9b0f0c1c04c4d8589ee1dda6c1cd8113b9168e2d188f693a7274c2114d81955626d26b7c02d004e1e0c6b7852f1aff174c5794d7d93f635ee5558a5e9af320bc03a4d779912265a4b8ca5b12e135d642388f89ae721443c04d7189ca18824edc9bf156a276a4bacaa312e935be3dd8251158d35b60e584689ad723ec2d688f89ad302140b2895112ef2a944bb4d678f762bca6b2c43b11d9358e31b85ab11ed358642688f69abf0ce424e4d5d88620fea6adc4eb0c5235661b987689aab00ac014841706da26d46aa89b69aaf00b40148d529aab24c449989dd155a23e423a886f11bd354e2fb86189aa3101c4704d4f937209bc4cec9351339353645889b3156a2a4a6a5cd4315ed352637b856f0d55351e26f86209a8b20cc03a4d4391662b7a6a0c977154a259269fc339093534f65558aa89a77243c69cc8f9108e2bca69bc02b00520d141b4838f1a6b32244d94d33926229aa698c6d511f534be3ca88be9a5b0ce424f4d2b87860dd2694c95110ba02124dec9391379349e1e88d2586720a2a691c43d00e9348649b8a2c9a3f186468eca63151e28aa68dc3691a3328b468bca5b137534564fd8d139556289a688ccb31371343e27486209a1b08ec1ba4d0b95422a2a684c6b111c1341e27f87769a0b1cbc3a94d0387ce272e49d89ca9a0313a42a74a01926e280267fc81d11d533f641388e899f7141431b85ad0eed27d654f89f499f324244744cf78876127a67ac97b13532a144d44cf3868e10341b24cf1868a0e7412883690efa33be4d98ced956a29a2675c4cf0ea533a6397875099cf202c406806499cb17e44584ce3940a2a8c4f54ce18ece1d8c2cb882b00e9337e3b387630b2e13b266ec2b10fe1336e39887f50fb5336639887fb0fb1335e39887fb18f21f6466acaa719a72ad453a4cd18b220b4c03a4ccf8b221aa2666cab5132d332e3508cc98b2223a2663c10b021232fa662c38f0ef2330e4e28cc1951e29ba65fc25304aa31ce639800e997b032430b4cbb82d20fea65cc0c906d132de1fd81cb0d4932d60bc86a4996724d45314cb1820e0e42657c4cf0c2932b6128838e9947328c5184cab8a022ff2654c3a71175329e49889b506cd32964988a270c2d328e49d8a2499431da43b087b5047d322e00782251915327e21a8c80993b1fac3f882df0b2201d264dc307042932664a88c9780ca249e4938944992b210c3bc4c939242003a648c5710fdd323e06c8c8d801e322e03289211546250a644cab5137d321e4a78aa31425321616983f8990729a43bb4c81904a208c03a4c7f884a0fea63ec45b11f131ee4028c79882e237a63bc50918eb15ac25d4c73810a2494552895098e325440424c6f92662ab2636c4b70fd131ae3c688ba98d31e6445d4c6781de189a632cc6318c22fc2631c3a7117931863c688b898bf03bc1bc4c5d89d208ec3b34c5b8f1a2f1a62cc78d1825315e1d083a7176d31566298c410f0a312a629c7870f1a30fa628c0310186065c0bd808700e9) (ReplayFast.packedGroup 6 0x2dc233dc92f16f2398c3bd8b490f42088c5a6821b04422aa454a8a5f144e085c5b88b5d0ffa19ec5b488e31cc2133c5ac86711247397c5a248e38ef62d244978e6a8cf71cc45ae85f70c5a085c380867b1246185430b874d01920de41bd8e590806238c5be49238e6217dc5808abd01361b043618b7d00ca250c49189211cb239842648e549cb3051472c837a9cdb24244794e63925e2de43bd8b490f422d847208e629cd72de43d08e409cd3197c32a8b591c522d72731c77b169224bc5bc87a104462d3410d822114be289c10b8b7116022af404d8e63168a197c32a865b16b22d745b484cf0ffa0de4064861d0c321b0c732c5fb0bfa3232731c77b169224bc7318b788ffb1cc43fe84d10e9d398e3d08e5f87822302497c77b1692088c5a68aa9152a297c513821716e21cc44978e5f1cca2d8432e8b590f46398a732ce6116ba19a45ac87a31cc9399e09989bf937e2ad44b44e6596e21cc4731c74f0fe61fec3fa8b7d1ca62dd2730c5f70c3203241bc4e5f96e21cc446988d51c3e1d3c3d18b590cd219745ae8b610bee397a70fc0ab01521fcc3fa8e1e9cbf2dc4398861901920dec2018e5716a210c472ecb7d1a171fec46f492f8ef62d2410d8221152a289c5b8873116022af404d8e5116c224bc5ac86690cde19d45ae8b69168a134426485f71a16185c36180651286248c4908e55801e0d444584d0b96022af404d80cd01aa3232497ce5116c21d3425e877b1692088c5a6821b04422aa454a8a77042e2dc43988b01157a02ac05484cf099a130c5ae86650cda2da45a2804b1a162dd472a839911a623541e388a716aa210408381dd026625a449d89bf1462396c45783510fb218e400785a50da624bc4964e5b88aa0e4272ac66516d22d843a0808b010e01ac03480671caa17fc72d8b65107a240c4768629086203a40bd86fd0d4939563a08b710e6201ac0348e55107a39641ba4e5b96022af404d8603001e2484491894300ca396c7298b7c9cb71b1c46e4e5586ea100c72988df16f9394e48188e89a171dec5a484cf16ba19b45a2804b0cca2da426184cd1ca22d843a6874b04462d3410d822115522a5410b8b710e62174c7298d0b1caa0dd45be8e5988622d4472bc34d1161342e1e38d0b03ba2d5272ac8df08060dd2729c66d168a19945b48b6116022af404d88af0c06003c4908923128601940ec8b4516c20ea4083813312d225b449d8933137e2a2c1c9826110f5342e1cc83c716aa041c18e813310f6342c4b64e518cba194c5ac84cf16b9393e1468e4d873222f2725c0ab01521fcc3fd88a912162df2722c63b0a3e04c2492caa51249326664c80849c6f041c31d492f8ab224bc5074c83820e0e4a3bdcb710e621dec5ba87f510861e1452f82170e9e38f425e87851c6e2d642678b5d0ca619945b08b690a02174c4398a87156a320a71bc0ab015202940458089160a19743df82871c6e152271cc34507211dee51382171c721dec72288d31c7939263ef87db0afe1562723c851158d391605480a5051a233c71e4e4387960a323bdca27015602a471c877b0fe622a43dd8e3c9c830e6445f4e3f81a60d9a71cc217015202943c187870f121d2c1468b7916b20f2c334865d0cea2d345ae8b61168a354e06b8d528ef7297c10b8b710e621d3c25e8e3916b2133c5ae877b1c7b22e45bc4e3b880a11da3bdc0ab01520294329866d0f762d845a288a7050e0a34280884104920e641e5877b169a29bc1a28107126a27141c94e39815602a4052808b01122c143de82870a920a341cc88bf16f2197471bc25d0042145a71ac6d10d4938ce4a180649c631b443944e2f8da22402716c5f71c57035c30b4e298f3e389e267874e9c4b11341fc4e239a3e1d3a649c9231925388628086369c3f22a45ba4e1d882e238270dc0d706cd3866267874f1a3a185270bc291052e1a5c34a815b02c2155c2a98c8c91fb114447e4a059546281270ac4b70b1e13ca6ffc90b1bfd36762f58d9c9a4710fc6914e138b2a164c3b04e0f9c1e384641888e89c1f35144744e0d83e61c9a705cc330cb23072704ce0917fa19645fc4e098cba19bc60d4e078f2e1e443c58c3f0bda2ffa6fbcdf71c0e2e843ce8bfe9c0f1ea43cd8baa9c0b029c0558b6116d219643954df79bee30fa6fec8e9106220cc6fe4e038f0600cc01a8ad90f4638063b38aec9bff23a4417882d1bfb01d46fdc43f11d937e61da804b026937de60187a3175d37d63c4878b174137ce36a8c2e9be316f42d888a694eb2394553893b14ea2a4c3ec8691116137be1e781f502a537b6338872a9bc710ec1bb4de18da223ea4dacded1369376e37987229ba70c241454dbd9152363e17f889e9aff095c14449ff951e27fa6aac7f30ec1352e274862a9a77116c6c64d3995de1fec5754ac788aa23e221eca2d0eaa24dc532437f95ee10f469d83991aaa1e0c4598adf070a0e0c1bf8d3915960e7456387b50f7e363c5754d3991662b7c6de8ac31afe1e0c07e8abd157200b401480251bb22b6c2fb8dd315ce186469c8a2b15a624d40fa8a6302a6352c6828def00b1374e2fb802d00521b6430c8a25127628c4549863711621dbc4804d7f8f0600b4013866d0cea19cc3308adb15ae2b9c56f8d7f1aad35561cc8dbd158622cc46b8adf0cda19d43398d5515b62b5c5738a250bee140436c893b1462)) (q (ReplayFast.packedGroup 6 0x1b846f24f0f9d562de2680c0ab014a3402786c8471e113c2e27b86369e131b5447b4f07951e2a32782c6e10ff93c0e3c78dce9e031ff45ba4eff8a02174c2924ecf8a023a8c76786369dfb1ebc6d04efb904e02ac05489031df31eb44544d17876e2302516ca2d1a2e0d9a77bc45111f13bd61d688be9de71fd47754ef1820e0e9474484551ddf3a5c1c84cf78152029c1e38cf69ddb1ebc4544eeb8e621d42774c391198e0e3a4a9c95301093b9e3c988b89dcb29545508a351d113b8e7558b749dc321044524edf98ae22fa52cca5b14b13b763fb88dc9db7151c5ac4cd599aa1f6a76cc0a7014a0f343368ec29daf3b3c3854ed58fe61d8a769c40d11c13b466318b789d9f379c5284ccd916209bc6668a929d9b1e0c45d4ecb99da2a9a764cab5150d3b1e43387e89d8b029c052839907420eb45a68b450caa3b0e07781549d83113447d4ebf9a7a294a75ec8431d771cdc3bb4eb9868a0d9252fc4f714bd3ad60648eb49d6f03a41bd43d987b203bc1ef4eb5897a189a759c22319d13ac63c188b91d413abe42088f69d5b1fcc3a74eab8f4a22e2754c0d706d13a9e3978ea584a21de2751c5d30e113a864598b789a67094445887791a662a524e1caa113853a7e5508a6c9d3b088c1b28d1119d53a6e6318b549d330e8445e4e979472296c4e34e9594662aac54a4e938bee14042678637194618526e0cdc116893a4620188e09d1710942354de99bd239f273fc5f71cd3035c7258e7c926f24dc51c86389ca31eac45f4e4b9d16289249dc93b146218e2498c93106cd38a618e88749c3f21044514a638bee185252fc8410eed24d669a83909263379c4d947fd908a23da21ec67b16e21cc406487fd168a10f45be893116ba24cc330867516c22d642fb84cf0c3228ac49a8a630eaa33ac3fa878316ea240c70f49339cd62de221ec7310ff610f45ae89318cda19ac5bc8b59125f1e7c45c443d887a2de44978b690cb619c45b08b590bee38a2497c6c111ba2ab44998a2914c239f47348b60887b24bc728867516d22d845ac86c1099e10f473e47fd81921d0403580691c961ff45be883d1b822de452f8b710e6219ec7288b610f0624bc5b480ab015224c43608b5d0cd239fc5ac49319ca22d844978b6911ba2aa455689311266294c5148a610eaa39f45ae866916b2148c36c87089cfb17dc30b4e51925e2da43298e5116ba1d543608e9294bf2dc4398867b125e2da45be806b00d21d0441e80ab01521d4452e8a5f14c224ec498893314d22a2455688dd0d822d74334865316b22d8474888cf1d2a39f2748cb711d222dd474ac5d3108621ca748c06b00d21d0441e8b710e6202ac05488a51082373a3fec7fd1d2223b2749cd1d0c3924be32c892f16c13a463fe874100d601a46e08b79120620e44784e8f8aea1a82725cb710ff61fd45be8b751c96240c4858b7916aa3a361df88bc9ce715d43554e4f88a234c2725c7fd0fe62dc43fd88eb16f91ff65b88e7316f21ff43fd8b7d1c960dcc1b78e8d1d1d392e3fe8e7316f2047c3a0806900ce2b045a680f30772007412288bf16e21fd45ba87831c96393c5aa47fd9ce62de433d87fd1b9a2d323fec40316e21cc41b9836f1d1a1d445308933155a1ff4747c43b16aa0efc45f4e8d815202943c187a1051a2d22714ce29099e347a739ce731d0f22cc5b04e7388062dc405580a91ce63a1c3f987f516ea240c46488a893c711dc49cc93913c53a2e49d8a311d13041c31c4e87823e23243168741015602940458b0500d6019c5608e8716b219a407a801f09e6145c2a44e878cf62dc439887890ea2297449d8a690a023a0642887769ce7032433d8b710e621d0405580a900d601a45be883d0ff624bc5b48e7316ba19a45ac8d0b155a24cc53087510f0639fe3cd8e7d96ea228c73dc8411cf31b6447b4e738bee1b047418616925f19bc3328b5916ba17dc2678d1f0ea919ee5b88731042e19ec498896b14d624bc5bc8e7916aa39f47398b4904462d3473f837906ea032420184311d022df45b087fb1d0e39ec5a24e878cda19cc33a8b5d16d22d642fb84cf0d821864741cd9911c939fe39882171ce62d241118b4d16aa2d4473f80c91d022d847418b450cda19d45ae8b590bee133c30c8a251d0b24ec5498e569d072d545a48e7f01923a045b08e7b8776041c73d4e818cb219743308b6916b22d140ee804b077604d273fc21706f139f649788cd16f139ee098812f009607745ac866f16d139e64978b791cf20f441e38b4904462d3273cc92f16f219ec4988a6b042e2dc43988e731692088c5a68dc51cf21e7473d8e769cf32dc410b87310cf624c4535892f16f239cc5a48223169a37145448e7712262da473c8e7b92222dd273cc7f5108a21cc47b85d30db22d6432e8b609cef02a40538089010e11ac24e4e75820e0d341c84e7381520294141828d04921e0c3dd8c9516e931be6378a609ce3174c4394e6f8ba621ea735c7871171393e65480a9014a1e0c3d08e4f1691398e226845b093610ac5a84e618f0622e272ec8510ef124be10b80a9014a1dec5a488b90f06393a3bdc7a1117119ee4978b790ef62d243d08e410cf53966266874e9cab180464949238da21a8233dc67b125e2de43bd89231691317e3fd88e492471e8410b8223169a317c4914a27820e250e227839091c70ef445f47fd9cba) (ReplayFast.packedGroup 6 0x254419c9008a04f065424c500f8db2401a4a8c94f12a221043c1900f08522d7456e842700ea28d4804500f92a236a624b83d11c9a30524a8c84718260ce44888c1512a2123c6d488bc9fa722f460a4951908e304c4888c151c9a3f4a4a2d01310ae02144a88aa5128a409c8074fd3929e211c6098911182a3f4c3cf9029981e3eac74c8bbaa04f200c40080649fa72fdc7e9902590a230427fec2a106193f4e4238c131222305448a83391082253c3c18b2116ba2b747fe901d1c9a12540f78fd2a047137425d5021838a0fea80fc5eb0e51407640c881b00e9406e64088eaa0330aa41fc4f719ee2021280bc5630fd1405616982b49d77140475d44d78a5a14bc25184d6a0271b1c808c41f11c1403e46f88dd083e10743628064a01b0bdc17a838e9fdf118c7e6c6df11f53bd6069841f06cd339e2308c98955306441b3494b80ca29344a5494f929e3eea537c7f711bd29b63588c0a929f2d7456e83d111663fbc554894f18260ce424b849d0852109c03a833918120f4446b8a35108223dc73c86d10dc23034605871f0d4216444544a698e3e22a251ac8a10b2a229a4a7cb5b1166302456e8b5d07a23fbc6d58c17108e2aa446b8ef517ee140473c8c0d0ce62e240838a35154223dc3738b1f11f211847c68085129e2a8c4d68951154a25143708c0b0da22ab45458b2100ae11b412f8adb14d2303c7d58bbb14da1fcc3fb8ce70ec630440bf82391fae01d2536c87511be107418f4a35946a29b47d94a69908e20143978d9714de29a45478ab5155e3f32805c1bf09392aa61e88fef1b56305c4598c091dea2fdc3da87bb181e304c2808d9714d629a45558ab515523f365438fcc9fdf22cc7f78c08a013211c6095007868a041c1cf83931d2e18f2802cd3d146527f655089fd0a593e9e7d38872a00307cc24d4925924a003a77acef507a2390460a4ffd8fd60aa445182af0bd2178c03a8cbb01313f8618f892780ca249c4d749ef953e27ba7e4c2af07f13bd67e48fe11dea1edc7d58bbb1ffa2e241cf90010672304c80188bf1829400e46b866f1fd9400677a8fab17763ff45c4839f0f6e3f845ae8add092e1274214842700ea139c45f8c1511ae19bc3b087671f8607e440f822f0802024c15a4fc788060fe277acffd17123f1c77a4fff942a27b655289ec9f8f3ff47f08fc916422d7456e87bf11ae19bc6068fc70672377c6094fdb9fb612627e3c497093a109421484271f8607e420080931fe63f1c1424ffd9fc23fe47dd4ffb885623aa7fcc7bf1fef19d446b4ff58186065c07c4ff3842209127f8c05302953fbe488891318263fb66ef8c0c9fd7084c1fc4fe980a619d40a94fe78d6223727f2c10717113f8e16783f89fc33f8460989111f753f867e48fbb108e244c73c8c0c9fbf094c39d87789fbb139c3b24ef59dea30527edcfc307f53f6642888f69faf15a43504c87990e02127eac2b107f13f4e1fd8fc309293f4636888f69f9f0e8445d4a8d89ba1d82537ca8d14de21d43bc830f04920a2a7e6c847100a21d446f830f0806125a7e5c42509313f267e28fba9f8f084c12e4fc5916630227e1c1b9032a07e27e0c1ed02ee07327dfcdcd17113ef60ca83fa9f673ecc3bb4fbb917230527dcc8731d933b245344fb78ada12ea7dac5ff18153ece455863a9f6324542f688a69f5f20dc4544fad97763eae11d8dc49f5321d47d3c8df1f4b34f45444fa389ce1d827d0c40107f2066464e4da987320e845dd8425092920de4158da8906b20d403988369f3f1cbc7cec8470ef13e6e3ce8e289f330d3422d83e89f2f01c403788389f2b23b47c9c6a50d420b7c0cc8cc900e93e460838eef9dde38da7c7caad14aa1b1c470818b0e153e362318f8b8dd223ea7c4cba9186e2f5c18e845108e93e1e18282b49f0b01c403984449f07174c421878f0fee21ca7c0c37906ea067c07a4f7f8e6e22c266fccdf1efb00d43b34f7b8b2a17ba70cc72f1c313de61d1834d089e0e3a54aca951161331639b8cc49eef08bc3b14d7d9afa14aa6c3c0451b0d3dd601880350c4d32be2fc8cae9ee7194c3124ce5899e33943a78cb315313dbe1118f6f1d653a560cc86a89caf395c74a8e889b17362c1374f719546253a7b7cd1106c93db625b85749ed71ddc6eb874e9ed300c40cf8d789ecf22c474a86369ecb00c401a86289ec70d1c1b24f618c2a34743a94f5f9e4e18da7aeccc3071d34563c284cf0a4a345430a4f5b88aa23fa7acc8431cf13d5e0908e7c9eab214473c4f258f723c927a9c7fb11b93d4618e887a9db702ac05284f70a023b6a7a7c7850e9d3d3645488a7102a21a2518cab5146218ea680c6691a013d2e40284cf1e9323747a3cd990c2928a65508a289e8b31bc3a84a61954229824b6caa112d93d0e1118cf09e8311541a28e1d07363cda79fc8051b2e3b2c46e4f3d955a3cee55089fc9e731cdc4288ea49b4f369c5b64f37955a3cd64e18390939327944e44f3384760a0a798c72f100a389a797c8410fd53cb64218b709d37243474d8b789e571404794c6370eee3c9e6608a369e4b02ac0528b05011615342a784db0a2d3c8e2808e869e4302ac0548841114a205c78fc85116e1398e05480a71cc53c7636a8de49e3737ac5aa4f198f3222e278bc915121e2d541d38b789e2b23745568aa1146a18da789c84111f134063d98d009e23))) (q (q (ReplayFast.packedGroup 6 0x22343f45049908630d27f9c79d0f4e310202cc0a500b13dbe1d183a516fd383e3fb88051879365e07686249683041c5c64b3d867a0b6416687ea967312dc26f8b30964300745904b3580e205ea319c63307252cc63f48b09107d2cb63b48b0584222c12594c7a711752c961118cf2964303a458ec37906ee0b6c1204b198ae215a42778620962b0d1c1d7822306c92c4622783a308e92c362b884ba96131fa416987f0960b0b3c11f4b03869a113c1d18251071e276c23a4afd98da13ac2b987e8957308846744ab58f163dba555c90d1c1d2a963c28d9680472bd40114aa195c22a8254fcadd153d2a7656a8a9c95372bf454d4a9995d22a6254bcaf9152d2a565788a9495272b645494a8f959a2a3a542cac5150929fe5768a7e94b72b2452d4a4d95a22932523cae5148d290e5608a42947f2afc51f4041805e010201bcabb006d276601289d8954700cc7f9409985f2412202cc02f00b10156017805480af00bc02b404f813a013a026c09d0099014604e8050809f00e4027404d80720132028c03900a1006e00d80988033006404c4017802e0262011cb3900452a865928022953f2c840114a9d9632008a54dcb4100452a665968022952f2cf40114a95966a008a549cb1d00452a3e5888022950b2c240114a7f9662008a52dcb0d0045293658a8022948f2ca40114a43960a008a51fcb030045023e0478022811b02340114047808e008a022c045004501060208022806f00dc01149d99572008a048c0910045010e021802280cb2764032400f93b2003a4c2c9d9130902165268084941b29345064949950a2522496ca85125924ae542892a94332a1450c4a0b950a282a4c3ca9f130d24a654f892893272a7c4c94967953e259a4b0ca9f12c1250654f894093172a944c54a3d954a29fa51ccaa5148d281e5528a06934b2a944d24991954a26424d1caa3134527a655089e892af2a844ab4a2395562a524aecaab12b9256e555895a94432aac51f49cd955627324f3cab513cd16be55a85ae92ab2ad44aa49e5956a28f205fc9e5017d27464f289d092e727944b9494d94b6253250fca5b1485287652d8a3889672a3c259420d951e0832458ca9d1161284654d88b093d32a5c45849e7952622c24c6ca99116118265108608931728743044989944618224c3ca1f0c1116be50885ae896727a4259495d93ce12ca106c98d0419256e4c4820c92af262c1064955930e083205fc95d017d25364ad80be810b255c042494992aa0212032c94d00c9251e4a38064925b2524032400f925a003a495c92b001d24a6494800ea0ab17dc7444f3f8f0a3cfa829c73119c93a763d18e9c9ed71cbc7b54e198f123862663c03b198d32fe01e8cbea0a322f461c4f318f1e3cc2827c3b9117d248601589209e4b19a47924d738e6e35ca7fcc3d51ff13e7e3c28f9e9fd30f547f44eb38f163aca706c90d1c19043601d810c86470284191432181420c82192c0a10649077e04f81de83c7027c0f141e1813e078206ec02901b90c7e050831e844f00ac1134229805608a2283c03f0a0d135601684d489a700b426945d581461752027c027009d0136013804c8bb3028c2ec45d78146175a028c02700a1036e01480da9fe70b3c7f9504d878e3712824c0a920913eae1e18faa99ef241c67b4f7b81563dea6dbc0471b6d145e02385168a27011c2894515808e1452288c0470a2113c601a84f080b3010402c45f5815617d22f7c0ab0bdd17ce05585f28be302ac2f840f3806203ca07bc03101ed03d601880f481f300c407c433d81520cf219dc0a906750d060548340868702a41a141f7814e07da02ac04100a9015e020805683f3029c0fc41178086045a08dc04302350466021811884b7011412d411d80860472276c03509d903ee01880fa867f02a419f42478066091a0fdc0a703f50966022825884bb011412e44f3806a13ca277c03509dd13d601a84f4848b00cc122424180660902121c033048508fe019823e9f87029c7e14ff580623fd27b6c58f1ed9385601a8e14a09708b411b82b492431cbc39c873b001e08a44908aa3131d4126166833ea08f07741d88476a06b242c6d54fad80a6054a4a7c94f182a40d47d650459b9a3052821c56f0d4141062ed8546929f253c5908b5d08ca113456e83d111663024820833912221eec46b8d8d181a19cc337805705160a34107825ca083253c609903f908e40f622688f8a0771b6447f50398e521c8c0fa867ca06f07bc24f50359cd63052819c5c30b6a229a814c8a10b6e22a2801c0530a993ebe2b785c492a30e7c658494f92a22fdc4a7878316ba2b743c787930f12304c60a8c0f06720f4448884970852109c03a88371c2622a253dca8f14f53dfe0b886a49b5316443534c5980a605524a8c951129e1e0c5ae8add205236a42018425085610a42138bbb182e01d47bf8c1518b21e1c19c85e91f5e303a7bfc3450f060f444598c092006304c19c85e9115220a42c88819181e30446858aad15422a5c7bf85ff181640c67e886a0a00722cc604878320053f6e40f87649b5340a46d48339129e1e0c5ae8c59182a0f447fc88d70cde3f6a6d4d0291b5140be3f286a89f5b303c45e839907423eb2816c365136f2a844db502b8dc2302a814d02b182a39344a78787205129de5558a76a057244c6068951201322cc73c8c0892a3) (ReplayFast.packedGroup 6 0x270485a50ad85d60bd41354611a3522ddc59d8af71af6184485651ab844622f48d4caf916f237f46204611915618443aa87f311d146967b88c711c664524268861ca2cf3cb48d29166898b17ec2628614a34b1a0c79691a50dbe1b7436c845111f20d1c2029179117a469e1a38b3b16ee469c4d98c8913960e4485a80b707d1469e1a390db06ce034459d8b77216a469c4e050b58722403485a810ca34f27341f4916107cd469647d845122cd468e2d18708a34345fc14d5159917a2ec2796d159073a3cb28cfc76915d9467628d870e9e5b31f479690610db223a474391851bf637fc6409191108a46564598c1e9e5b456463e8f2d068e463c36888f5232a273c476840323370fa48ccc1570d49465e2678756a32b26dc7b19193880623b2796c22323263cb4474519384460f848c786d1232a464c474519580ce01a422288eca327462c7c94cf582ca33d414d5191916630828c7c3e120dd46365f687ad2313211c5f84f2da31646245b68f21103a3cb45ba518b95da20744138af1108a2bd28c4cdfb1bfa37fc6408c3f108a30f28c3c4cf0c3946164598ae0a30722cc60e518191662f9a8bfc5fb0e7a27a28acd15922fb1b648bdc8b3174945e606b904722ef360c1b35175854e1faa8acc8f722b245ce8528b9ea2b32b245a48dff175e21148ac51718bee18e28b7c5f713d1456685c8baca1b70d1c20580d906cd3146857915918a2436a8b6c01b002e01128b5c36703060fa28b1c977134a0a6c1f691318162059283bc8210ed13c06025852e98a331447808c149f2b088c3978eb310ba44c2780d09b174531467b2916318a20edc1d78b7917e6435c7c98dff0da245a2628d16311da23a416f8f6507c23c043688f950d4a1a84035808b16f2314483b862916da20747b64f01a2c623a47b288fb08a2459c8b5907722da37f440e88271e022dc28b6cf6516da42e46ff8c3d0ffa30fa8b5cf6516f2435c6ff91698ffa312a8b3c8bd17e545961118756a2c723b44748f6507c22d245d88f93117a42848abc43f1a4633242cb86a922ae18a28acd0af22b2457683086d9116630928acd15922b945861788d68a2bb45748afc6d91f893e4e4768f9311d143b605890eca2bb2b745ae90a517ca37fc60987fd217230428acc3e11d2a22cc8ac4e9591da23a416f8f651f2a3a5440e883100ea06640cf86a90c52456e2dd8f6ca2b323b447482df07c2019c5b084451cc6363274ac8ed11d20b7c7b28f951d2a067c03a8cc90d52455e061906a9d2b0b7c7b286250c5219a42cb84ef00ea12dc74a5155899e2ee28a9c7390e7631ca8a8c84518f9453e3d6914d908e30da8a5c4bd0c3142b611190aca2931b0c35f8c96a2270d1c889514786d2451645586110ea5450e4238c7ca283086410f8e6492df27fc4b74d119a220da289fcd190c3944f61da8d1b81ae346c715513b8bf617f46495139a26630e289bc7a111c544d63038928a2670edc83b51318ea631c42c48c96a25f22cc5d8512384463ad285ec51b0e113ad66bd8d810ea63ad41b450afa15e448c83090af0daa2e9c85e8bbea25b1cf4895c605144544a6127824b18e5449e25e91258caa1882891cba91872426c5e051218f06447e84e88ba8b9b1734384511d842e1d8a88dc7670ec20b7411f51199c2617ba878cbb121e2312a88bc31d08e9445631088f309d6348a889c4092223087c1b250af916642ba887c6070c0a057c639510d805200ac1b4510b97362f24884c3ab1179441e45c8c2ea20b3f6460f51039bba3082880c4bd042e1d9a87fc81d11d143f66ee8c2ca1f7377461b50f981ae1ab430b50f79fb22f1287ac7371e5543ce22d8caca1e30c741d78474a1df0f4c46b50ed82ca03744b08978a1d7116c1c850e987360d9a873cfd9175943963d68762a1c71e9c45c50e181da18aa86fd09f1761437639b8c3ca1b7313c84d8bb2a1b3117c22e8c98a1af2be45bc90d5a172311a869cba921a3426c61c4927924e0c8a867cbb7219b11446c650cb82c23232864c961128d431e2e9852ca18b028c04f870ea18730cc60e86d318512d965b2801b002e006452350c1a136305285fcba7217b426c6174b03863a2c0a85bc4d5001e27c2257c4af0c2e1854068851b0b0242da85dc347144542e647488ed087e320285bc4d513d61cec64950b592ce254a859c1df216324b44c150afa1324182856c3471a26360451183691ec61ccc39a80d901a210246498e330d7e42ae2688614a1531cbc51150a792fa077a852c45111f5428e45e90a1a1420ef41d98b9aa1432e7c1db8bb6a13f22f484ec3ab07422e6a84dc3b711792c562028b14a133425c61386e11835425e36a86d9183142561a6838ea12730e43588c2ea12316d42df854ca11f0ac47d0508d983e308442187daa11703c421c8376a113041c31e5087875a0eac5bf5085837e07e2841c83700ea13ac3b45081860a0c2410a507fa0c22f7a83ec2b1203a1faa83dd01d0fd141e604b85bb0fe22c2415950778f42230283ac5bf0b7612ea839c1c90235397639b8e5ca0e330d43588c2aa0df4184832506d90861f62835c1c502f541a604580870df910f621e8b6ca0cf1cbc3fd874ea0cb37945e650638e621d3a707ce0f188a1fec61f4f7d80663df2830c45b11f5417e2e1886720bb024c37e505b806600c41bc50598122023437e50579106)) (q (ReplayFast.packedGroup 6 0x38fa918d16723572fcc48591aaa2cf0d1c8b3522fa4560f9a916ccc10efd48ae14787eaa453103c46f82bf07cd488e22f845d18e1184630891792445489e4088ab8a1d70d34875522588a248628bcd17920c1488e308910aa4430f0445e521f91f6117422f88e111ba1c2489c840f0b0a326290ec66b1a1d486e2c685eea433101c90bc1dd08ed48565a68017003600645475179a2f22f02828c5c110cd18463089215073a4142536c6c114d948565d48ba72423116c69850518c22484422d905111f6484e4599098a423184422d8d31117a30bc6988d8d241f22cc60c50a7a18a44e43858f710312429a906d1fd01961b5489c870918e2325c492857b0c0a1a528dcc8bd185d37ce45e8df311f52bfe2ad8a0f00ca2bfc0074fd3a3723f4a258c5a7096231ca0d6c1ad016e05927c5c5c909fa149a3ebc72f0f161d4a308cf8b0d0618443eb8ba908b60e746b4cb6715ce2cac1a3840d24162ab455389b713960d9c1f488f911f635ac0c180b110ba06c46b4520b868e103476988df0b16340c897818703220fa4902c367136e273a4dac347081a3b4c46f858b136a44bc0c681911dea362409a512f8d9a24b452449b5843e444c16289b504e51f5e7c5861108b61f5c902912f11f548261cf8b7ea40f006452d512f8db22e9484e912ea40b23ec36c8ba5117a44ba3ebc39d0fad480e00c8a968faf1a0c1a3840d22d647b49008aad154e26dc4e5910d1ec6444c1b383e907ce363447c88fb043202c417886df02ca25e44bd89611352037414d87d713d2261c00391ff22c1480647d91fb916e0d1c36c893523fe47ea49ac37f126a44328fdc6df081a237c6818ed30d8a45ac1a391fb125a000c01d897b072205944e089cd07d147fe4598b5ea2d70d1c206916aa3db1a0c1a3840d23da2ab455389b7139644347b1911306ce0fa41f38d8d11f223ec10c80b105e21b7c0b2897912f625844d480dd05361f5c4f48987000e45846e68b76a3db47b447d91ff1d322bda8ffd1e923f545ae8098aad154e26dc4e5916aa2bf457c47d51fda026366c77a51618dba1b7c1a3840d23f62ab455389b713960d9c1f483e711f2032c8b051fb8dba1b7c2068ed311be1b146818c97129631c454088f9068e103442c82f1109e0f9c40989cf136e2c92681c3471a05432686480dca3f32ac452c870a8b9b1b142e651f3992e47cc63851f7819218928fac97f18e2077c2e4870ea3e71b7489c85a30d8a42cc38751f18faa0a6a8f7c625182947b645e8b76a3d726ec4b88130a3d322f459d51e79ec6444c8f2c2191919478e2718620a3bf25ec0b251c5801200343044f8b8c22116c8e290d323be22cc7c58c1aa3bf477c8f0c85d11f1477e5d4868316562b9c5b3839d23b147761a38aad154e26dc4f489cb07d20f9c10587d70536018410f816523b703441b551d99ad6474e1a3840d12923dc44bd91d31da6237c36486cb1c66340e88982bf1a0626ca8e9c347155a2a9c4db89cb23a60fa28e2c347081a1b047698aa713960fa41f388f911f60bc48d186c11da62a9c47d86dd0dbe23e4206834713960f9c17883e91562296455689b714521a0c6da91cf238a2d1c585894918e225ec0b280d906d6185c10091b4a38b0e748e251d781b20daa8eac8b31645471651491cf11f61b7c47c82f11b1a26dc7b190db222608648e251a38dba1b7c86f86832345474e1a390db06ce47460688164a3471b047698aad136e28a41a3840d1b6a468c1db8b3b16ee31c44bb91cf02ca03641b58617043246d28e7c5fd01a2185a8d1c6c11da62ab45148db5156229644db8347081a22f47b190db22260d9c59d8b77043203448d151cd998226328e5c72f1d39358e3738d62a3931b9c6d951c79022203c64651c591662c8c5af91a2a3731b047698ab114b22ab44db8a2908ba117c1a3840d1ec6436c889910d06ce086406888bd16762ddc8d1c4c522731b748d144c59ee2131463846118c2244e28abc8e911da455c7c95139978244e45e4845b2371470e42288f8a3831cc45e251bf908e2f1a8dec0d5026946e647d91798db222cc5de513997962e6c3bd8b4d159a2f0c6fe90a2898b38cc2628924a1a31cd43998924a15f1b648b84611a15e0f843088c3b16d22ea489c8c0d1d2a434289ccba916ce2b9c595868322722fac2288405075e46e45278b151ec630cc10b88f9229e1d8c40e882722f146ee4288c34949f0ebc2028451068e26cc4dd8d81139634844ee83e907ce23e447d847708ea06c417885ad03020c5c7b88c7112b225f47198977149e07840b286eb01ae180c73e85870c3146e65d4913917d60ebc828513996d22ba41a38dfd1866088c89c8dff11d242e461b87f3186a1e74398875114ba279c2fb88b3183544e65b48ae91bfa44e46195179a09230da308c61122f146de8a48e2b236b17ec2fe89248e0f26ec4b88d21137227fc65980d70096133c8d68df90e0e14ba8d9c213056545e65d9839d117a45746274c51933209aa308cc510c2242ba8b3c40522f13cb64f38a5d0ea11846796861122ce42745d85167873a18428acc4cf0c311846796916722b222f430851b1813a0284139461188b618428d7cb7915f237fc8d5c847189518468d588fb11f2363436e86df235218444dc8cb311d21fcc75951ad899e1e8c30a88ab19d518465bb8b3b068e0da406880d70c22) (q (ReplayFast.packedGroup 6 0x1b8461791572352305411185f711de19c45cb83b501ae0da44d989e70e624352477c22316f22be470687270e4607d42f38b971a460ed406b88ef06d232044d98c470e62279a572ce0d00222b9494286a503da05ea947c03f007618ea946cf71127a013a945c27304de0b9c19152898e6e288a943d09b07c246ac83f52858dda1c9a941c06514354a0634e869502c2056c35a8c8ca3af0d1c20591d6a4f31344403916499ff33fc21f8aaaa4eb49e46b490d718823fcc25e873121e31fd43a74b29a4ea4a045948b3b16ee2fcc22890f0a50349f46258e51180549d693e9281214a49d2940cc4b17e2300c93fc7ab11c549ce885927324f549f61db83af17e549ee84d927b11f2211c84d527b88a246ac5f950f1a1e21014860c9df13ba26dc4e691131ec60fa486083e6a22f101488b52798cae343a93bcb15185149d65948bf2a137426c6255273921a49ba938c6631a1d43c65f9840521e149be62791ab189949b63bb88ab0c6d45e61dd9224a217442c3089178a4d7213c47c52698d8e499e20888e0a4cb103c931c80d11bd3d5e6b38a291eae45c2930c4bd14c5442e308910aa4bf0b2446f525d84e209bc1608322a4b7211c43c52598776077423d525784a2425292ac73b04961de2929c62124a312dc927c58f09dd4936352924ba17e18a290bc451242d48fe75f870ca46347e476952139282251a8b3d1670a4947c62fc86149f1313e48fd4df383b606443854d698ca2188265cc217197133d632a86248c230d1c3088df319ea2cac5738b6717523e2461d840d242624445f58451075e35a460688fb1ad623e442e91f1247e2ab45538ab3136e272c49c90db07d211dc0d8923103c148fe5738b67075e10345958ed311be1adc3f98a4f162a33cc619821721c935a61d784510c1635a4852521399ea18446f98f89187610345d48b6716560d1c61b845b2496303447d8d6b11f248fc55389cb07d206c490991dca47f211461a8841081a237c3f9880518661fac8a7923ea3e310341a383b522c226cc4de89cb15660fa476981b10d6e474a105c20b23e1492e1ce88fb0c1635a66b492138d06484a902c3470d123dcc1f480c92409491e4db8366a48b036426590d8a433117c22e8f7114261b2436590d92492203418c87a90baa21da8edc22323b64342900c80b10e545ee22e845f244643643fc91629f132ea45b38b2b068e0f84483890317d630dc2288405075e3e244ef89dd136e27348898f6307d20f9c47d90c19ad623e410c81b105e235066388845218133d667a8df308b635028afc58f0d5135066c6917a99eb33d46f98d4108b634c4206834711f61b7c36e86d922be1b047698aad138623e490091ff23b9480601d803d072d47761a38aa713960f9c17883e9155a26dc9238085129231c44d5897b23ba17f48da81650432475a8fec7630ed21ecc276516b9b363b4a8b0c3b51c3543b66cd83669a8333d42068df3068e182c6a090610daa1b7c22d9161073a45ac9008aad154e26dc4e5836721da0fa28b0c6d5076a48041a383b523fa1b542068aad156626dc49c924724322d4c58b9160a3f7180431b4d419be633d430890610db21b7c36a840d068e491422d839d23f645ac5568aa7136e270c4e5836707220fa4058810d1a8206b2924c319101a21d2923c02900560daa922c6df0daa24442068347076a47f4922845b23f62ab455389b713960d9c679911307d20f9c065821902ca25ec4d488f9109e211414d52458db246428bed1f706cd459e6f389f8a2bb0ec48b34cf59be633d48be8cf50c2237cc5d9890722e533d66f9861119ea4572906c5f70c6d468e423887299eb0d1c483890319ea468c9068451080a0ebc18e847513be27744db89cd06ce3d8c88983e911f623e46b58183043206c436a884f108a2c9c5b1916318e146064f9850699eb1a0c1a39245231e1b7c36c918108a210141d7831d11f211d4427884513be27744db89cd22260d9c7b183e907ce02c40c1821919e949165f884511b1a4642921c9e514a148de1da8e3f2226325a906c3e117d247b636a906ea34730b47278bf0a08b48dc3504df38c22411446c891b1d322ec41ce8df29fa720543b04df398722ec4206834723da3f4c60a8df30d823b4c55389cb07d20f9c47c91a311f547b65bb8b3b15ee30e45d8846d081a0d1c8f68c2f21261b546988ed308be11745568aa7156226dc4f28a5919e60d9c8898219241a429a8d1c2f1234547b622d916b0c16116c8f65241960a1fba91fcb050ec548f662387311881411e2029046a477174c751818d0e1d434e22d8cb0a08b411486947f98b9e1fe44395239809614aa822d04520c148de0e286a8a46b077c918c949130546ae1db8b28a17f065c06180f2a08b41141a3861107c21b4436a909f1762313c61786a502ae116c47c90bf23560d1c202904707d227344ee50bf8daa30bc36c8c230da22e5c1ce8655217e26cc6448caca18f00fc01c90c7163542fe7b286210c4a1a9435080c9032e030c0bd84b70b1e0d9c04a8087080615d464088f095530d1c5545045a1a6411483086d5217d46be40e88f09553102c5545149a29231c28d3c58b192d43064d2829aa08b184483090df218241141da8dcd189e116c9188c7ca183430436c86dd0dbe1a0c84d8c4f08b60e7463e91a7080a46bc5f95233903a1da271fc3470816) (ReplayFast.packedGroup 6 0x26dc8bf836701a2479a3e8c9cf0fa136261ce8c13081a0d1c3808d89155a26dc8be4d8998262dcc579840d1da6482c370920518413506014802706fe44348f58ac2936b1ce44f4493585ae0cf225fc4a9081a442c830909b23562bdc59d8b771a8224d44da84bf076a2e5c32d86671846305437486e71b12477447c4d899da6499436586c9235126d68d58b7716762bdc20683470dc246c46118aad0cb6193c4db8b9722c2305225fd1ab126a2ddc59d8af7081a0d1c4da8aad154e26dc4e5915919e60d9c1f492951ad6305410c81b1097e31c24dad1ab126a2ddc59d8af7081a0d1c380920b22b226cc8b09173172e1ba432d8c22926b2ddc59d8af70e0223d449a89b5076a2e5c338865b0cce30146118c150f521b9c6fb8aad155e28a478392492432298c9228e7c926b114422e845f16ee2cec57b87010dc61b849118f71184625f432b865b0c9e30145cb8c15126a366c6fb49b591ea2ddc59d8af7081a0d1c4da8aad155e2a9c4db8f07139633cc1b391130432362460a916121b62e5c338865b180a308c3d486e722f536263278f3d0dce308a4dac45108be2ddc59d8af7081a0d1c3808ed311be499440589b51bee1b2c373892d1846260c32b865b03c630145cb80d722c236246fc49b596ee2bdc3808c150cc6199c6028b970f52012c4da4d41873a116c84d91ab16ee2cec57b840d068e3cd437186e523622ab455389b7139633cc88983e7252a23e410c8d40a3631b943718ed324ca1aec35e91a9992e46a279ad09b23562ddc59d8af7081a0d1c79a8aad154e26dc8ac836723ee305279ad09b23562ddc59d8af7081a0d1c380920b22e606c40da83e91e6a273a8b9d29523b14566206834713960fa494a8d6b0362474a3e8c3e70fa223e279ec45d08be2ddc59d9223097f254c5bb8b3b15ee10343318667180a2e5c3d480cb246e24a440585cf097e237c79e8f009bef3b4c93286cb0d92436251ccaa713ca1a52477c9d1156512a61a3910b07c223bc2548bb316922b245d789051bee1b4451c86730cca19643378b7f17462e945d080d70bee1b845d391591bfa42e45d58bad099e1cc48b1c619222b34845084a398da224141f08a39120a2b245a490b91ca345445d64e1b83ea1c9a6fbcdf722e538161d88e1a9bef24145648b492172439a527c5f7174512a64778347221641842548a4f167e2dec6268bf508a210141d78e50949f1b441a383e1120a293c6fb86730cca196433791591c0a2f9c6048b8b080a0ebc88a8d8322c1456647488ed1f0a0b7c2228199033a1a9c39491178b6217c288ac451222d437e2288d749c0b0d1c37486e70dc22fa45938b6308a210141d7911713be27744db89cd1ec60d9c88983e9252a23e410c818318e221148b14a4f868e1c0459b8af316e62fc42028df70ce6199432c8b95182630848b086e1149d37de48286d107c228e639388e911da06744b7c2df088912a62549143189924d63d480d7076a436c91b81e30b9e132c6fc896f1e0112a648986d1068e1c0486f89350ce6199432c866f222a37dc2548e051c162e2c6048ae104460ed406b90b906d2307c4dc8cb31de512a688a89350cde199433989130da21ba437386e124f60e743809159108a12a44dc89bb19663c1c4ce8d2112e23bcc94b929b252a2e446078bff18e2035c71687f9147237e40c686ce89530d1c8868845252a23e425482231de63d8c52e83e319a6336a254cb2f16d62e446078bff18e248dc2548a8b0ff14566939929d137634848ac8b93158a42e28acd1b121722b748ac8ad8a363304460091598bee035c8ac511592261b4493d9114926b0e7449a4dbf8f3a3bca49ac913116e49bc49a8c7d108a244c86a9195230a42e2375cdbf0dd524d686a834708b624d48d8529da4e623b411184031ec546c622d86e70dd20d1c94a8c7d108a49cc111879d11da100c7b189b91366267464491b125360e446388631021243444f3527395da42e461e526f9226435488ad15115e1437e4898af516ea42e462290c188b640e642888f88953012c2fb80d7076a0d1c514896d136e27a430c813106d238fc88984cb095204048f24f7d8e4e1cb42da85f09de7088c7794dfb9a32186267fc91321fd2aae489866f21aa1ecc7be8dfb155523be47790de9653032430c48ef91de33fc93e834716513946860911699ff23bc9398e5124de0d1c88583e120c21b448d58af916f230143d4903918460e7488a8c1519fe3104111929d188e21143988ceb1d3a29746698cdb253f0f8c47c529d96f22be485c51a998e2488c93551579966263267fcb7915f233fc8a88c46a22b193c88a8e0d0e4e1c8c312862103ea03cc2c9801f09dd40e65bc8af90da218b43708c2f2352455c60a85f72072171c85c8c47108a1cc43fa898d1e0e21ca94dc039007a2cbc94cc22304dd4a5e05180a110f14a5622e926aa22b193c88a8e0d1a8b20c46a2527b814e02ac3944af1a4f62bc46fe529383361cb2943c4cb0a4949ee67f881d006600d43b45275806200d43158adca1ab029c055872c9ca3312c60183b71ca123be93d9273068e442c1f092870da2426c8d58af916f2313c4778c2321aa31047f982231f2630bc93a8c150bf242e462387310fea3cb293ac65721ae49d439188450fea35ec2e39291951221ca86acc230cae38345bc8af9155523be5bc8af90da2))))) (q (q (q (ReplayFast.packedGroup 6 0x35c95b52f192264d2c1ab845b069a0054009801126020f4452d84a9002a004c00883d107a62a149a5834d25e20054009801114b64d2c1ab834d006a22cc570810722360e4457689c11b022c92978c40d006a00c400a801300224bc2980c40d006a00c400a80130022235c98092f1a5e24c82980c357002a004c0089301004546ae018802f23554d2e018802f07320e7c1d08ac515f24d2633991aaa68f2b4422d8015002600445748d8d15424cd44598af8a66700c400a8013002200cc99983791c9a2a5a9a2c4a50ab14d0e4e48392a48b17e4922448189021c9a9a0c10b0c71108649689d5084138060bb86a4917f22fc01a80330f061e1c7004ef38f3a3bca99fc031005e0f4c0a5524581ae4912999c03100664cca99eca97266b4cd445e533b88560fe299cc031006610ec1bd533587320e8499a5337917e2a5a99ad05b15994cce1e38378a66310941fc532f90861cdc699532d85fe0cf2995c45f1f994ca62c0858314c54c9e9928477031a062473e53258326063c73e4d618dce358288bc1f50e4e1ca43389116a6472434476519f806a00cc8cf5317957e2aec01288f505ee3e3c98b870aa643189c54f531f855e1faa98ec015002600443608f659eca2a7a98dc455071d1d0e69e874311b94c664558abf1576009436486cb0c1a1d3c3a98811043639923a1cd1314461d0c30a531783523262988c02f00664c4298ac5ed0a9d4c4e0e581c507f94c4619c828c931f44ec4c782269dc31cbc1289095138227146bd899d13fe33043a782710a5e1de43f9830f0b8e3b82987c7330e6a324a383c2230e0e0da26fdc4cf19d60da44558dfaa61b28b430e530b908e3ea2984c50100961e0c06b85f7137226cc4dd89ff1bce25c42968e211bf2171c36881cf260f1ca44678724a5e31eb49788aeca6034c0484d4b11863a2c42982ca112607287471b53018f6a275c57652ff8a023af2498c5f701ae24c474452fd879a2b12767c5f71d9d4bee0ee8e2d25f335bc38552f7899e088c7b052f58efa041489452f39a321852978c015002600443dd87b914b6472c56c52ef89a21324646519f8fe620148cf52ed93ce2a9a975c1cf0e154ba639b8f28a5cf16ec35452e5958200540098011020e0e444e38a1d1d1245c42ff8a9f1d2a291a971c6d920dd4b8632786249dd7089477552df9042207c03a52dd84a21ce41c9810912514b6e0778376a5b301c4037883ca5af18ec96acf270ef936e66dc852c88e3094408385010f2e012c71b8a37147626744b989c904e204cc2388394a5a71ee42a752d18a06141463952cf8882110c03a52cd939222c2965ce9511da4b264748433086a165c03a50f98bf243e2963c1710d514b162fb80d7145a1862961c5ed0a994b0625a8516a57f17b439652bd9082228295dca6b0ef14ae616983fea56f0e44653cca713814ad61fd840105a2112a959c3fb05a210027cec7850e5e3acc1288a5d19da3e72958c40716054abe0dc8724a55b0bb41028298a5570fec1ff830320294aa611d8762a54f105c1d7822325493cde22a83451e6e31e28abcd7b15113bce39891571de54a9653089b70ea24a8e45683649633189485f8b190d514a860df81f6a53b15f42694f3fa2ae1d3a764cb690032005c54c4d038e6a0d244f44c8b843a322a4f9c41d1022237a4f6c7350692288a4ebc8050e5e1e1442388f91d9227b43bb8f6b1e7e29ac74f802d0b0e35ec69e8a8b19d2237c94b887503260b1c4a5846f1362275c18f8eb308b610824f6c84711f223dc3c2872f100a00fc68185a9253a2a2c5448a611d3e34f4674874f1a0a3e7c46e84a313da27cc283862f254127b62c381ff13da249426985fd25430e1c4f4529b807e4a6a94ec84711ee16a4681803f11f23b240db87850e5e201494b88731ee2256450989f7253a1d3c6598aaf11ba160c38185d4a53b16a425185810a0e1b642ea4d03908e23dc28087851a062d7c45c927391662dda681c6d10a02211c3c28805253a21cc43a92730b8e174c6828ae715be32cc55788f91172237c2378af715a61964681529d807e211c3c2872f100a2a2c5448a611a7a33a43a78d0511ba237c47c82c7099a064c764929b992e47aa93dc64f0c4149ce01f88470f0a1cbc402887310ea173c28d874f19662abc47c88dd11be3b248f581930586325a764c8470f0a201417982e91f3e3b2443a526f9912279c1c8838f0e7203fc0818cbea48b103435b921986ce346430b520b878a3712902c1c1022d47ae2d491e7836e31c28eec39105e60e4a27cc60109f218ea8edc0cb06960d9a8ecc0530a95325639b8c94a3a71d6c3ae8598a3a313946b451b18032006c02151ab83ea05528d4c6e31b65376e2f28ddaa3431b8460e517b93ce26cc1b451738bd61cb28acc5f90d2d436e19b88a4a13712a48a18bae9e7b080415d829a9e6b0dac8e883ec8fa31e645d544bf840608a2254c4a9221612fc8a187d09bef476c6384d9b830e44ba6c4c0d70261340e48987228fa3418459b8af316e6116c68186730cca2e5460983b50fa1340e5b98af3166e36241ce87d1881a0d1c3e88aad154e26dc4e58cf306ce444c1f383e911f235ac10c80d103620bc44a98085125226ac8d047d1881a0d1c76988df0d921b2c681894b192e2a043e88813164a26cc4e583e707d223e46b581b105e231c23e8c3470fa2) (ReplayFast.packedGroup 6 0x22cc978486f9eea2a7a017c4b115aa004400a8013005e2a841cd88b30c5722fc54b424d861611a2017c24d002a004c008862b158a4adc3168673005e0f5452d931915ba17dc1a284b115aa0e6c22a8e03153623e46b58f8d10de45941c7486f957e2aec6388a3d082e00944e089c31a7a360451189df18f223841b287cd1bee4c8443782c90d92204a8b2c015002600443158ac50c5a00bc1ea934c84c326dc4e1893906ca0e3c13093209c531b8447d4e03a56e12c456a8455002a004c008862b158a18b4339802f07aa296c1a2839b195a241447487f3230a00540098011138227146c08f0706ca088c576918b104e45940118e031c51093600a8013002218ac56292b70c5a19cc01783d514b60d142588ad50736114c188824d071e270c4ef918508e94cce42e8900a643105c23a51e5843e479298ec6e709fa18da95bc0150026004495b4e3b8736113c71d53198c562b143338f74805f00c4017801102a2055498bc1bb02394b162648928a57723ec6b586eaa56f3a6454b462b802a004c008862b1b9a2a5a93ac6d31d113d9620b80d70d820d9c4db8aad1c3918ae00a8013002218ac9904e5b860a1002315c62b15d2005400980111eca041c2588ad503ba0d141cd8abf004a035c2fb812f12d625a46898d811912379c7168367072247748b8863b0d7e1b0c209929a8c570d142588ad507360054009801111662b84083862b120a49d406b8e5b12620d9c72286d113762a4c4b8866f025e073c3934e5b8962461456a462b91662b84083834509622b541cd80150026004454d84170c5619943378add15b2391606b85f7258a0d9c4d989bb1bce25c4722462b8022004c00a862b153528b606b8a2d1c5918ae2588ad5082e22cc5708107068a0e6c01a80310c562b7406b83671366322472d5185802a004c0088403082e2a6c7a5c90511d912c600a8013002212c48c28af91e962a6c931c42b2695392e2fc8e2d0dc2392a383c0d70e0d3d2e0098011002a3d2c7b250a791c2100c4ea4f4b8026004400a80330962461457c904d151e0d147a58aed214e2a141cf80d722ca2b6493187b514b6012c1289333137f04c44df8392a4c7459430580150066337a8e3c251257546ae12891938a02401a8b2c03500661ecc3b350a7a30a2be42368abb023e46ac57486c122ca19d43308ad915c217dc36c8fef1b1a11849a38a2514a2429c30b5165a30a464c57c4f4b8026004400a80330962461457c904d151e0d147a58a6514ce34844de916514b60e74111836901ae2b1498b8ad9099e46ac57486c114c64c828b2c015002600441e892b726293d2e0098011002a00cc258918515f241345479263158a0f4c98b8ad9099e459456492b7004620143cd874f11563d2c3608ae9235719cc8d55165899e0d1455f8abb004a0e7411187a319d637ec8b287350e66036406891c6a62f0f4c00a8013002219d4988931593ae008a988c9110f72235a931c0130022005401984b1230a2be48269263151d37ee11187a31bf54b9687688dea4c7275c57a926315920f4495bc7bb2621498e4eb8af50e5e035c1cf8345006a00bc00a80130022088c128878b1d6633c467583691022203c27b8a93137226cc4dd89b70f72330464489e714b2152c3bc838f263217dc704885b262d4616258803100663a64566842506f5215e42b8f70a01b242c47541b588c60e440da88fa99ff203c8b2858711b92b9620e92628207118c081839095834c7457449d58daa23ec34b844d02ae0fea211c423125a2752258d2b7096200540098011152e2b0454d4ad1806a00bc3c193151c052b060098011002a4ce474c8a8e896300440098015256e2a6c568890726722a3c5728ae9158233fc1cf92e5154212c454f86531ee912c61cf86d508b60d3455f8abb004a1ab42fc8e2b1a36289464489e513ce24041c886950406403408180ff096133fe0088013002a4adc54d8ae515d22b0436a8ad1069a2b148c291930bfe19d49a84ac18022004c00a92b715362b945749339151e241c568834d1582291c74a8add19fe0e7c1ce8ac5230a2b248c986d90bee3fe49a84cff8022004c00a92b71536241c5728ae91582291c74a8add26722a3c568834d267e33fc06b8ac5230a19d436c85f726a32b6401a803311921d9c5768501269f1cbc7b3533f8026004400a92b71536241c5728ae923262a1499092e595a2116c1a686d925c9464e018802f00220f4c459815502a207a408e4cff920e004c008801526722a3c1a68cff158a4cfc4e08d8123254cfe1e980130022005422d834d005e00cc1c8838f01fa092499f934b09160a0c9a6c25114b54d2e48388eca68f379c7104cff920e004c008801526722a3c1a68cff2327464c1b34cff8026004400a845b069a26cc644934695cb004c008801526722a3c4838ad108b60d349a5927515ca33fc32c867315c22a1408380d711da0e442018ca699ff004c008801526722a3c9a591ab150a33fc51189c1268f0e44999c107264322cc5504cff8026004400a8737152a33fc3978aeca3570f4c8d54ae5a4ea241c00a8013002217dc2fc8aa1148e19643768ae4a4eb00540098011153e199493a52b795a24d1c95b933315994c0636488dca56f0054009801126964adc978c8bd152d4ade9a5840d08b60d3400a801300224bc432c86650ce62b8456e8a85020e)) (q (ReplayFast.packedGroup 6 0x4eba9dbc4bd0ec14ed625e8d5511b94ece31693b1917a029c052808707320eb45a293af82a60554060811ca75b1a845b253ab8ea622b41b453a98a9a4b042a753a796fa275c5ba53a5903e13843f485c109754e8e19c88a0a74310fc640539f88620fe29cec7f50fb118ce4578632a49f31b4927539b9e722f6a9ccc01f01e94e5e15887eea71f0de41ba819f271d4e561ba9393885a10bc03a539186f20dd43b18767033e165c9c7c2df00e9326e3f082dd19363e829c6c2af07f20c2c3f5526b85d249aa9c5c8dd11c2202c2088e32a5eb33b46f3926d0c6e18f442d88ab0c02180c97a526d99da379c936538987960f3402a4e278fea389a9c3c6530c4144d630291348b4f288434a915911f6169c0d780b103060bdc4a4895318e225ec49490d102c60d4c511538591da23a421a8d78a707320422188eca70318a43af837aa6ff29844db937da5461d4a9bdc5ed0cc61c8a72cc80f1cb14de62e687090e1617240c58c98a6ef23e46b581ab05d631c29bac5ed122a1cb29b9c02d00561d5a9b8c02f069e24a29b7c0651506204a9b6c0e901e205f2973d2e70d494dae2ad8a0b12f54da65a280190036005c542534f868a4d3a9b3c34507360e3a9b2c1db0d861c2a9b1c19f01e54d865cd8bc7176e2c0c5da535fa4ae2f4a965c31b193147ee25191fa8023004496552c980224b22967c011259d46c600891b09a8b00446a252df80224b7a80dc01120353e4e0088f92a2db00448b650838022420a85cc011217141f6008907ca11f0044847408f8022023a82cc01120b141ee008907a811b004404640438022010a048c011012101160088044808f00440234837802220da7d0c0111f414076008901c9f0300447c04d79802235e26fec0111bf9348e0088d229bff00446ff4cd180223342670c01119c132860088ca080eb004403a4c9d80223272640c0111901327e0088c9ea6bb165c277535b8dc223da9acc58f0ae54d5e16b833ea6ab06640bd5351900a33a29a3cd65120e4d1c9a88022a6a70eac460535198c22a5a9a6c2cf056527864f08a7ea68f242c6b252598336126a799c3c31e65479e2d091e693c33c6401143bf8022290c640844313c22a5c40e881700464d1c54e83bf18d229fa1dfc399077e0ddc0758a849cdf0e9c63449e18022290c6408443102e008c4118825103a1fcc046808f268e11a454e845513c20ddc0cb8d5d228629324f0c0110886008c53f8047008202441e683cb150a296c120831d0f3a0dec07884f311da24144698a990be6151c92c8a9313c23c1c737534b8bee3bc29a3c443268e4d2c54b53479e3229fa99ec0112679322e26884c919154cfe0fb872895731cbc1108ab9025e4cfa99cc63b0b5218e255ccce915724ce299fd12918e209ac1628c96825f093c8568778806b18e401a812ea67b243485c422184424ce610d8c8ca66b08741a48368a5fb041c09752398bee2ba606b8ae8a33f19bc988516b8f76235a82dd16b19e53dd60258f01004a14aa440c8810e512ba63d184cf1a3e2ba2209c413044a0db2718c5011c0f17fc36986369bf71e2c28084cf24712b060258ac095f3107c069836c95eb126424a8899122d2b562ff8ad495d3088c6fd88ad19d52b7626187330ea52b66286854895ab1b8431c4ad183ba04ba566c5a30bb12b2649e804c958313ec2954abf8d823d944578e2a9577116464c4a3d8bfe1b4c31c48bf8d82298a258c5f70c750c5e35083118b861fa20d5c1a9035623ea019c31d082e3ea2018cd3d13b900be1a885fd144500962cf85d8802b1c442d085d6802713046464011802a004c008933d004a00bc5668031006601b64668378806b073c71840258022004c00a802f159a0c441a68a4d15a22a6c18b84b115aa00c40198455004a2ba41bc837b1582100c4708ab3127222fc23b8af903ba4bf2012c011002600540178acd06220d345268ad1153600c4019837906f6100c0128023006a467c46f403589622b5422a8317005e2b345598939117e11d457c831d07962b22012c02f159a00c4019837b08060de42588ad508aa0044009801506220d345268ad115360d3c1a888ad062e2afc55d802500da23845568ab31d3e24e445f8d6b11f223ec23b847515f20bac36881ab039e0f2c4878035147a31c43958a5b124a381c2f6877d09f62b62036c02f159a00c4019837909622b540088013002a0c441a68a4d15a22a6c7ba8add0d6e291c99a8af9079a243c0368aed8da23792036c0150022004c1a68a4d096201b43938e0103ed2b46018803310df10c41bd462b89921852188c3110962115456a431186220c5e0178acd0732416a188c02f159a12c456a8031002a004c00880330c5627044e289c31af6344c66089df117e2be41bc837b07960f342018a5b150a11dc23a8311063a0c5c0e881dd03ae2bd45748a3d15a200d4576872f10de2afc55d80250efa1de42d58c71192e13443eb874f0436162c8da8614806b00d401987ad0ecd18ae00a8013002218ac51e838ea6331adc4704ae18bf21adc30b4a3d805e2b34018801500260044019837907964d32017ca3d15c200bc57484b11bd62b52978c5d310f144462099110a56f0b0423a40bf81a202fa8c5c6c11da5461632a8626947b0044009801509622b541cd8a3ca2cb191c2a34e03a42601326fbc99304512b162d48776947b) (ReplayFast.packedGroup 6 0x1cbc9e5541f8cc204729d3c211048136166c285469ebb0ac43f54e8b8cd6189273bc01d01f1398e1e4866b01de31626bbc01d041e3e02521c345072524ce52186a490db21b44994cef878a4b6a65cc0a9014e0224043849d1d16127a5a6c3931aee09ba436c86d16b233bc5ae8cb916aa10f45b48e6311662d8436c8501169a19b45a280a9014e0224043808b119a127424f8e77211211342128a3b242a27244a8c34512a12d364368b590e8232e45aa8cef16ba398c4598b610a0210f45b486d90116021c37e872f0152029c044806b0c4213bc25b86a116ca17fc9a78f67169a0d341e38b51084a127a792c4ef1e43007c0794e6399722d544838911274d21b66778b5d19722d547908b7513ae211c5be89071cc622cc21e886d16d13c864598f2499df32e45aa8089010e022c790941f16fa33dc90a8f5d16ea1e14a10839907a20f4c5a48b4504a20d141118ceea84332e45aa941f16fa241c05480a727793d760458089010e32e45aa941f16fa33dc90a89071cc63c8405480a71eba4ef624f842b1ced3d761cc83d116924ef41a2878b1eba506aa0fcf2119722d5404480870116275c5ba8911283e0e641e383d107a648545a48b45068a088c9de878b19df3aa4677941aa83f02a4053903d09393c863978cb916aa10f45b480ab015221044238f2116ea2df448888a5114e1fcc3c187b927962d62a0ec6c111b93afe75f88dc9e2b1b642fb86c11e29506e3978778957f0ec455f54198ff61cc468587510806085c1ba4f21908e2dd44818f20a82f205c4784cb999722d241d194159b4e43d2a07c8c90c41369e21e8b691bd63a1a65cc0ab015202940448da716ea2b1c4208c6316f21eec45388a312061fcc5be8cb9169a0f2c9d8c28b2762097265cc45519722ab463c53b181520294146820f05153b16146828b041e0912521c08700ce290c00e82b102f5290e0448069148605e41594e6f897214426e0c81711d132e64e189b7015202941cd834526ce3704737824916ba2d841438cb91ee539be05480a507360d149b38cb104922d141ea828a9b83270c4db80a9014a0e6c1a2936704920a1c145821707aa3aa45a24da788aa10f45b488471cde2de4459886da0762d82322c6d919623a5c844443d887a2df44368b5d1b82369c5ac864516f2243c6808b7513ae2db2322c0a7015621b45ae8da716b2198c392808701164ec437f8ec510da2d746d38b590cc6029c05587250116021c9d886ff0c8a21b45ae8da716b2198c05580a51d9a1532a06c0c906ce03bc5a64da7814e02ac4368b5d281a2de433287250da2369c47b540d98c6503278fc4171e2f0d141b34da79e3e3704a078f171082503c6e0890f16f222ec05580a90f061e7c6d3541385ea31c2a08c5ff0dc23882a07c84716e950366e08b5512262de448a8ee29673138c59c50d5803a05ea6e0c86d16ba43543328663281921b64368dc10156029c0448087011617dc2fc8b6116ca196c376872490db370443686730ce250365bc93ff16b1502e0d98638a8132b9464c53ff815202940448087011622e445e87830f3e1eac1cc8b6d16920a3411d83a1242921b69ff8b551b8210f45be80ab014e0294044808701164354489891516f22dd439293b10da22d9435b886d0c2e03240aa83cf1c821e9c5a4486d94522ab447b88b910da2372a03c41b280b1b2c47054038d92132c30a53ff9da2370405580a70ce62bb439253b991664ee2965c0a7014a019c0aa8153018203e218ac31525954fb634a88dd1d1b15443f987e88e871d0c26a4dc19b82435405580a9014e4ffc5ba87290da223dc42088a71d1a1e0c9f68b451602026c55e866f0f5a1eec5ac8b6d169237ec28092f513f13a363058dc121aa4fb4316867d16f24ffc5ba8b450152029c74688bd11722d541cc8783093a3ec4a00c44d1e254ffe6e080ab014e1ca43688ddc9b8337045bc8913121e2d549fd8b74a7fb231c1bb53fb88aa35d29fcc3a501ae105c1a28ca70ead4fde42793f588c223e29f9c1050dd218e26b1cde71ac54fc611a837aa7df20549db53ed96c237047504d55897a35529f5cb49117208ec3c1828ca7d3101c46f4efb81ea0dea74dcb4507320ee41e08b4d1a1a2d2249dc5a10b5a21ca21ec43d120a3a6a3abc455196119ee2b886a0887b02ac05380a521aa1ca436888e90fe63bec5bc93e907320eb45a2865b0ce2199c5b08b5916ba17dc7558b75104e205c5b6867b087a133c3cf814b0eae03f449d8a5ca7d33bec87ac8bd16f13bee86a866516ba19645b085f70ce62d143378b5911d21fcc05580a70e521b4477d8b6d099e4fa440b8b750f3643d4397874ea7d32db426787f316e219ec398875521eb29746f390549df72d645b08efb103a2dd45b888450f1e43d29f3c5510d414ec605580a70e4a1bb49d853e583a61c2a9f1c17907fd4f863fd87509e6702a4052808904ba0eac1d383a116922d547998b4ca7bf051407d53dd849624a29edd2830bad4f6650a85d6a78f20149e34f498fee3d229ebc5f71e554f560188476a7a71b0476e4e278f36389a9e8c1790d514f3e7c186c1151234f476e53cd8ba6133c43991570e9d4f2e36093c9899e4f1e3a793c599662abc46e53c39af628ca9e0c34d23994efe51189c119614ef605480a5049209445a483d10f760a2a9ddca331d114ee605380a5010e))) (q (q (ReplayFast.packedGroup 6 0x16ce2dc8e6e887b08449a640ab818a4812054c54b0b66153a053c0670032005c00d8a9c814b038c063408980ce361a034c01922d9019e034846d0156019c5ac886d16da02243d987b70f5e2de48508c6b16e9022e11f8768811350347688068810f25cc51740698116022404380ab242a01a4052839f16890296034839900ce2d645a48b790cea4ee2034c08b0112021c055921510da2db40338b5916922de46808b5d0f662d5421e8b6900d20f4c5a2834501ae02945be8cb90d821fcc3b18761042e12f489f8ea8814b2d245bc8b55014a241c6d58b51015610f48854069814a2d245bc8b550152029c0348b7d120e4ef2034c08b0112021c0559215068a21b45b6806716b222cc5b08d0116ba1ecc0348cb916e21fcc5178763137a085c11f8ea9003a39345a240a596922de45aa83d10149390e20191ae99ef085c25e8764814b21b45b6806716b21edc05480a501124ec25a4c08b0112021c76c80ab81562de474d93eb1d360e640338b5910da2db405480a504761edc14640ab90da2db40338b59087a2da43d988b316c22d245aa8cf716fa2dc45128de70db202aa5a4ce4316920e8c74d40ab90da2db40338b591a022d744598b610bee1ecc05580a50c6e13dc75c4e9b90da2db40338b5921ea50545aa88b316c233dc5be87b316e228946f38d0116ba3a6c65c87f30ec217dc05580a501164b0475cc54d0cea3a245a24e9b9db643d26d3c45b21292dc665c87f300ce2d644368b6d0ec22dc42748b5c96e321b45b6843d16d232e436087f3276e298a499c01d046a3e02035c39b1d71019e9ff8b7900d63a6c05480ab10da2db43d688a31082019c5638b5481371b64280852524da27e2035cb75108e3b8c5bc8edb11ed019e78780671d36369c5b888b31e2a2d82033cf0f10da2db405580a900ce1eb448888a880cf3c3c5ba806716e201ac7438b7c80d71fdc65c406781363c3c033806b0a3213b4045808910ce21b45b6843d011622cc3f58afd20d224ca743c90711d1019e033843d16d21fcc74d8da716ea2dc42e9878f1d0d019e04d8f0f0112022c0338911120e2dd45be8cb90fee3c8c5b840679e1e026c044808b1df2019c791c86718d9019e21e8b691e1e3be45ba85d3013612f4033878f1e461492033cb71087a2da45ba8f3b1516019c7c18b7c9df321b45b680ab01523be28a4c6d50d621c227dccd1314c53c3e9ff8b7896033db4350409b90da2db404d87611d362dd45808f0e9d0f1cdc5ba8843087a2da40448087011621cc5448a770fb21ff42a886d10daa4eb2580cb011d0d3c565ba843d1eb22da2758cb0507f12c0604d886d16da10f45b487610fe63a6c6d38b7516e22af62e9878f10863ee497f409b90da2db43c18eb116c239845bc87ad0f6a2dd45a48501087a2da42e98b0101362af436c884724da294454389f924761c3c43c88730a5a1494189831d063216240258c9723ea06a447f4da790da2db43f9881d1b4d3a8600e80f29d3721b45b687f3104e369a6a7c04b1a9e3aa271ec84b2291369e65c8b7c80cf10f45b48089010e019c045806b16e21ff436a86d116ca1a9435088f10aea10ac00f817a997332e45bc8da718c22dd26d3c43d16d232e45bc8e3d16ba3a6c5b086c110da2db405580a511ba3c549d98aad09ee19dc51487af24c2152265ccda725960f1c7508b75122232e2750ce9b16c210f46ef8b689d373a849658e3d16ba10f45b486c110da2db405580a5284a2ab451488bd2852032430e84bd27fe22e45ac87830a9e1d9c32f83731d3550a61cc886d16da0de411d93eb87562d226d3d3eb1b4e43d2a12c43d16d238f4a0e8b5ca7d74b2c1cc8b5510da2db405480a5284a2de41de93eaa84b2d5472183a316914b2ea128e3d16ba10f45b486c111ba2ac452c8aad145250a41cc808b0112021c90a8e3d16ba10f45b486c1073e2d1496586750cc22d645b08a630db242f478a542981160224043921507422de2a12ce3d16ba10f45b486c1284a2ab446e54258116022404392151c7a2d7421e8b69284a2d842fb83451e2a27a4a13c76f1cf1509645e8ea0a8431034972541f81ae0e7c1b34b11880e2c42726c06701f2029c05280872596507c0a54e3d90da2db47268b791c7a02243da80a9014a4ec41e88da79b4e2d52721c86d16da1ed405480a51c853cce36e8db29c9b21b45b68e3d1c9a08bc79988bc9c9b393471e80a9014a39841464e438476390a8d1c40d11bd3c6e11d8d2a9db33a6490a4e3d96923b6471e4edb887a2da436c8e869db321b45b687950f2e2de46808b589c7b38f45a48ed91db518ce3198e889db3194c5b0843d16d221b45b68d0116b23b645a2804b0a023c6c5ba85d313fa468a7a6d34314e53c6e4368b6d0f5a02ac0548089011623147a64edb887a2da44368b6d1692508476d8b750f5a22cc46b8b6112223c6a76dc43d16d221b45b68d0116b23b645a2804b0ba6468c79d8f010a5a12f476d938716c1468e21e8b690ba62a2c8d1542191965036a068b75087a2da44598ddf16c150364368b6d015602a4044808b1b4e2d544888f4c9db321b45b68089010e022c76c866d242a50845ba87ad28462d5463c8417075e2ab44db8625068a5032a11c91121dd50860458089010e3b6490a866d10da2db46808b59087a2da42e9942116aa0f4c9dc54219ea22a2469e8c78a797) (ReplayFast.packedGroup 6 0x227c16c833aa97b264c4a354bb8ae2510a9b0d36107f152e600d801700322a82a5bc93d00a1009629580250a5d52d602a854c867f0a2c14482d5067d52ce03a84eb0c4152c6038819b295f17c439254ad9f0203d40378240a95734f47f354a985aa0cf2a53c6670c4952961bc8377163a474ca4b54a3847a4e3c3b454a18a1a1932a19c6f128652b46430832f1145108e73f81071d5224c436086c30d7e2b441128422a93f17dc7b3532985f60cf242bc85910ad4a1e9949286a93b03ac1bb549b8d6e1a6aa4cc899111a0b82a4bc439086e01d29c3cf73270e067c2cb8074a6ef1a9435081710ad201d28d3c4550ee223e20c6c41713be2ab4990847718f238741629377031a469aa4ac9c313d21ce4774549388ea360c1b2549188664062a47c3ad074e2e12950c72d25421c8aa46c3ef07d60d4c1aa8411081e3232a45c22f0ecd52261168374a90f23b4474882d259d521658a872f1a99520e02a8546a9030ab400c4897912e1c9aa3fc3ff038605f2a3ec6b113a951ee214842700e951e61a29288a8ef10d4a3ac43300e951ce47688e9086a3512a38c55319310f661ba83d906f551be4849384a8db1cc468587fb19a951ae28086e117f54ade16392b6a8d30a941fc546787320de484e546590be218400b54638f0e1e545d553a198721ab4617406780ce4e8264dc06719354e260339388a71f019c9c7539580ce4e529c2c06727094e460339390a67b019c99e401180ce0042964c06725914b3e03392ce9a8b019c6a24af180ce2bc296fc06725bd406e033901a9f27019c7c94e9580ce3a52841c067210542e603390b8a0fb019c83e508f80ce423a83dc06720f500660338018802f019c00b401b80ce006a41bc067106d3e860338fa0a03b019c80e4f6980ce3da26bcc0671af137f60338dfc9a47019c6914dff80ce37fa668c06719a133860338ce080ab019c02a405780ce015a03ac06700e932760338c9c9903019c6404c9f80ce327aa30c2cb0841517e2fd85fd197d51761658364a8b7067496d4159928e05644a953e18e624f82a2cc2db0489515e1d891daa407019c00d9202a8ab249464b834916d9514e033823b25521d9c2cb938ea8a311545f8544f99da3224a1c88ad07254e4e0339392a89b489401893e8a7b703ac1e283769be71c246f993daa8971b047a9488180ce32043f5487f90fe2202903c0670036481aa24cfa510e5408606081169b17072c81049d388aa116c5fa904d17c116ae6c587d688df0e74128878b0e5e088c3a98a5d14ce33b464489a1137a506c3be838f072604bc135836506d216ac0d982c308de063c7b889d2a2cf459c31d54478c4a18a433184ee877f019c00b801b077d511662a88b8a8871fbc3f48305056551060338019002e006c526543f86060aca9c1c067270623a2a1ec067120e42e2a1dca550db239e43608fef239221743848f8f11c2237463893290596325aa1cc2510f2e1df28b5c3d1122245aaa1bc50116b23c9c31e5435804215b415a543380ce15a403a943182d61a92a17c7270e52195c2f851e78382479a448c72711221c92a16c1cb285150ae35b88dca853070c352542582e20ffaa0ac2a90fd550364288bc4a7ff1ef478753eb922a4e8a9e6c40726314f2e0fa872a9d373a6c51153c98f7a22a208ac11501194ef63f985c7113d3afe45388a10b8e1fcc75f8708a773019c13e8054a7670f5462c521b8b62486a9d8c45b069a0e5a9d6c5f10e454e968858bb4a73b275c5e3537180ce1c6c0f9901d114915ee2bd85d6817702ec0b15361851e1f6a922c4cf24894d4622d8900a69b16fc044532f85b60fe2104c20905354bfe37488fb036618fa968c8511ed54b2e03385710ad205c40bc80751936023a94ec5010ff63daa940c5ed0cde1c8a93cc4cf24c31404922c7891ed548ee3dc866f0a8948d61a68bb4a44f1b4c38449438736250a902d2ed11b93bae5ee8bd91dd62e728facbd904462e728f5cbb7176a101c9b051e7818a05ea8d9cbb717022ed48d8c3a5244945b63c4878518053cc65e38bbb1e622ee28a0cbd101ae2e0a89fc067002e46c27a7c72f1e9d29b65368c0d0d6e309a894c11101f20552888c5fb043a323a87ac5b10b1a17ca84dce150d413af68e68ebca0f3077497c8e2a95a3035c1d88ad0a0d317dc7b388b10a0a140c4e48ee89f3b17dc3c28501099e174c8b38e20806b0d142fb810701ae0e7c65889c712e2287401a4ca7994e32c27c1c0670032006c00b8a9a9ecb145c79bc54b0a9a164c2794f23897a152a78ac05305193c3e029828a9df30c240344b7196e22e2a034c06700d112be45584ae9dd720147ce4e818f123a02771c791265d12a612f84a89db71e249e54707876a1c1a76cc46d25c518461ab86108eaf0e943ab4931868a24c2768c78526a11ffe3ff8eea90cb019c0cb807490c7218c04b88649d7317e49404e9b915a4dc2740c72f279139be3cd93cc8e0f1e8c383422180560882645c02b191511c61d184709c9b00fc9684e2786ae426a6c3c02b2281340601e91288abf157c9d24cb9868e49125bec39b1e6d24c61cf893096f3027c91a4b758e624e725b8c3b11ec92db61d791108f3b1e7493c4b698b8641e25b0c7371d012d763c5922696b31e3c97f4b558e62389a5a8c0a323cd2d2601f91ea968b129494e420b857e082a436c3012365)) (q (ReplayFast.packedGroup 6 0x2f2275bd4971d6d57b6af695b1177957b61a28e2717b654245ce8ee317b956c65e38bb5178a2eecad88b9aabd70d1ca6755dd9172305462395dd189d4e6e9cd8b9caaf72f7cabd8bb08903120c24055e98b1e12dc27655e797c22ecc2548bca9e9322e47a4535fa6be2e92af2d49706f5578e5ef8bc9068e0fa2af0cbd31c4e2ef2aefd15d173157766028c39279e312aaedd509179a2f4c5e78b9d08e22e0aa1bcc1118122fdc5c4943718255766a848bd31d122e0aaebcbe717c62d645f855d5868e10141f45517a0722fba580cb01022e53940bc95d12a2d574e48d88a50f8157467b684b701212c06a16844d08d6378458051f5a3ea2ed2ae7d537189136ee1a389cb1b7557362808f6aab97494435055c98e261c5445255c797b242945f64b01812e2c02ae2c8511891570e5ff8c3d183a50dc5c855c18a6e164c2f755bf802e008aadec251192956ee62b839b17e538e64e18e38ab731404a4f55b78332479aab8c0c32ae156d66dd95b393a222c2ad8c34d2b5f17dc77155ad8e9e3cfc6599509155e4fa27a4cc15189e308c2fb8f48ab570314055957102a943c66218c4921e23132ad4ce0f11bd569e4eb8c4a966b13c427a801f1669569629b859309e9568e2c988a4ab4301c40398446ab3f14c425a84f0822f045ca1680192afe045c7b69516ab3b29843a7559b84620b82accc7b9114a164c277559798ae22f2acacc07189230946269437173146ae5d78c03172a46ac6105437820e50daac9c7f723455636707958d18855646183958f85560852ac6cc490fea3132ac5d48f1175561eac4958720723122ac4d0391879561e4eb9039188956166088be5182621145635583a216447c5ef558191f623e44239526aaff0c2cabec3030fd555ee2548bc8aaf3245445255778396070c3515575aaea442c5f05575a21655ce5ec89d717b955c60cb817a822f025408b956f812e11aaab6c7ad0f6a55ae885956997a6559e5eb95659bbe2f72ab1cbbd2ac32f046ef8bc6aabf3f64624555d8a761892aadc3471b7555665de8bc516b22ee2aabc15102a6066c07c55558e6e1de2aa9cc130bee3082aa8cc4f189a438c5d9554f84a22ea2aa6cd2311e154265e985f717a109dea848c0e822f025c13b92e707ee045c3ae87b12a35045e13b8021089a045c3dc84ef0b1e3784350554b94c23a7caa39549a1ba542aaa3cc3d183a2ffcaa2c50116c1542e3a99067178a088c5d64117aa16045a23fc48308fe2292a86d0871181045e13b950d00421e0c35085610b7215bc277853b0f7a22d404a801d089a1934312811701de550e88f9541a072311aa9fc851188d54964288c3caa1b09dc010950d0f721eb4278550daa165432850d0a11181543613b950d00421ebc276858f0f621d7404b95250d4d54f67ec8c4686830cec48d88a484ef025c13b92e707ee0d043ae95398f6a546a1a0c44d1bc20d02a98c3cb29115476a988c4ca5a30f2c1ba51179c1e311461f8c212a524b421a0c2772a3a4b9c1f988f102e20fdc04b80950042007422686a10ac215bc2778075116614ec29e87bf0c4a0d0411880f3118611a488b95331bba54e2a9dcc43167e2dec5d98bcb08df0d142375539988a54de42888feaa67549ca999535984a1b6461d553393ae543ea878c1caa4f308436c8c368683025c04a82e1068211fc242904d275e03caa8ec277012e0084a8e87b30eba1ed4276858f2a4d54c66128ddf187554be610952d988a54a4974c85125d154ae7ec8c44aa53140460155278d5254961fb951aaa3b00842798e1509e2164c29895152a39437639790dcaa47025ca8d552193ae2f0aa8dc25b042909de04a82770eba546c97384e909d60fdc1f98171042a01d4a7982e106661f22a8dd50b2a353d267a48c4aaa37546c13b551f9172313a7a4cc47182a3d2461c551da72e218c2e2551b8eba025c01086a10d4a15841fb84ed042a1edc12d4277a5ce0fdc1f995170ac205c413b8074aa33308c36c8c38aa2f5454350427784ee1f0aa8ac6d11d81544e45c8c40aa1b3854a86551191e223a4215891eaa1f1b64619550d8d42542e37b88b4aa131b04619550786ea0dec1e480f49e931b047a45505a8ee23c213bc22b05c209dc10a4c6997922f1c5e18c5718d1540e21a8074aa0314d42c984eca4df05c40cf83fea2a749bc4f3846122a553fe65f838ea9fb05c445986a50da21be43248641002e480ca7e8ec107f553f600b8041272606740cf9215029a37349b454fba62a29faa7cc0750ad241eaa7bc7eb10324074a12d393284953d60e381c1080153ce1838468a9e30704062811ca9df14042fb852514022842a76c07100e61122a75c223075e09ba9e5c915279553a63ed8a7714d545ce48a9172a9cf164c3964ebd8e6e3af2888cceb239e187488886148c6728cc4e08632a9cb4b9c7b686a8a9c74b9c3548f6d0c515386452889f05f20b343d8833aa49f41ec80e924ea9bf13642a4858d0975537603a9497293937b62f68deca9b71ec4a2954d986aa279aa6bc22f19bd355678389ff10e6355429254d58caa3762701c23706f907760ed81dd1c0506260c48b78a197056c86554d381de4612a68ce150a91533e20691a3299b23bc1f454cb8e2a1882a64c32d0505531e2b887e8a98b035c9724eb989823ae2a61c5f10e59530617e88a4a37b075c8de54bf914e) (q (ReplayFast.packedGroup 6 0x2e4ab67cee316fd0b1643c82c510e55b366068c1b1782354c5c756cb87da0fa4177829aad93105c5e64ca9a40632a405356c7a21a2b2aa2ad45518e1409e0cc9026ad8b3304a1c56c38a0250e2b60cbd317ce113c9af56bf869a3d9ab5ecc091c422fda92cc19f24b15aee07295e4ad7301bc0b7808f05655a8e8628b66accb2f7c5d88c4b25622fcab30cc1b0d823022b25c49709360f3c7e152af9386273a899d4bd044d14f62278bf082f75a8c899817b012a41147b6856924a223c4691853b0a6e23a448f86f1255e1a920bdd6a322661e0cb25966502f623c44749603267a1c5436886ef0c4a599c0cf856924a201d429e82d705b60b443e188811df20a0c1cc88bb2bfd05eeb2584f31c2a01c403986a92cc205ea778c34d1de15996b2596a322661f04b3284e511d2553448f40c18182010ab5bc44f17c9592eb2591332d6b1b44b59d63511ed5ac63789686ad5f0f0c1bc56ad82f652042e186a6ad57303cb1cd639182d5aa6b5385692cf21fac151966cad4f1fa418287eead4b31f45ec56a3a2665a863c19692ad3f211cb4ed06117b953ee00b8f83003253eab4dc25704295a665e3969787420d9ab4acc25182e2f2c6a98b98ad2722e4ad356918126219cb2e565f8d4215bc31296032cbe5a3e0498866ad1b0a8c3f5568b82ea0232b44c80523455a1e3538725037205eab42cc6f23455a0e11b8374ad03246439481b903ed59fe4eb8bf0acfb22e483f4c69ab7631a2b3dc6ed116958e64eb8c12ac2b58e4a7296570c49566e37886ef00314d4e22a8bcca26744cc98b878326a641142b48e1524a2588c29d9615110e1f9cb3d95832b361892b3dc1ed26e9566e07880e9292e01d4acd808cac2b4c5c9a9904524a214ec2b496231c2a1e0cb2e86a50c4a1bc4ac180f101d25852b31cb9d1a2e2ed29a9d3172cc64d4ab39c40d07d94d4e98b87832ce62184a32885f0032296c9a98a96ace74c5c3e385370a7644ccb3984e50fd634be31296670ade59e4b3682a3059a005ca20957914b62a5c8858dd9210e34bab3cd4810fd559de0e480c6a2674c5c8999663ac461ef403880730b1e598cae5565d82d605d4b0ad65d00e944ce3e385310a7644cc8228e150c4a5854b3ac6f911695856352819723ce5852b39ce150fd159c65f3966f9cf22faab35d10b21422f7a899d3170f8e14ecb3286252cce15bc272878322662184a3292072406238c05351338fd659aca40966d054644cab36c0750566039c047566b81e203a403a91752cd32a7452d88e3152d599e35096570d5159962798e1500e201cc35096638d5241acb30c01d288544ce00b9207240648548998a7eacbf1a94b018865018659768ba808cacb730947108c06a46b0d1491a5659983e30d4b218d8cacaf0714ab8565591fe594e22d8be0ac9b116cb2653178f06594a590c15516424c5c0a8565391725902b28c53b0a6e1c8ab27cbe121823122b26cbd920ce2f6ab25c6a12c723852b24c78311725912b23cbe108a22fd2b22cbdf17e61144aa0564397b611445f7564197be116caa0563f84462f2ab1ec331114958ee00b817aa9fb313c5d983ab29f958e63509603012a3db28d9d1b3178158de47c9635908e21446225633878e0ddab18c6ef0b8958263d687b909dd31b618182fd05c10fde25b87ef2afe31b41fb86ab03965822b17c3a1178558b66ff962b8f0658a645c9627988e391c5f956259bae3ce2b11c7b10f7a13bab10c0ab0c99587e6128bcb12a22e62b0ed57f05521fac3f7856f10cd586e0e3913eaa871134aa15551aaa2447c6238bb118962fcc5e480338fee210c0195619a216464e5eb8b9d176a2f3c5e98b8304a21b648c956179cf22f4ab0ac64d116947ae8f58bcaac272f7c7698bc89bfb241c6fe556f812a55bab08cbd3020e2e0aaacd559178d583ea4b8374ac1b08540475467a8ce22eab05c34d1dc558262e1801aac0f2f645e68bdf226e2e724f0c9e1152d58162068407176d4f1e39793c6a9fb313c6978bb2a4af270c45d8bdf24ae2ec2a60c30b298150a6a4b8376a2bf244486d4b11ab1a23745808aad13ba29843a78bd917da30fc5888baa9603563458050f18bee3d82580cd7b1a7a237487841178f06045c580960922be1d74abf942909c650b427484eb2c0a57c404895f50f5a17c443387eb055201d446194fd11921bf4949d2930c495816abf8cb526ee1a9404882a907e61fac170888710cd58062c787eea8532c048af957f2c12045c3c19429039657c4b0087b309ba57cab00d42903962c048af957f022e1e0caf487e90b86006cb0395f4a8532c048af957f0eba582408b87830cf632d43509429012215a48fe9604a62b4e4c1bd515fac12457cb07942d2c12582cb0095f11602045c3c1960d09b629fc54d95f30f724c52b06d2512c19582ea1696091602045c33d8cb526ee1a8415492510fd6023c04887832c165812b07d60916023854b06c7ef07ee1aa2b05c7b910cd5826a168b012afe11aab03c7ad10cd410e8218016abf757a4afd84ecac0b22e490156038d421a9492895712ab95806abf8b00abff2f7c8528bf2ab4f3104ad38c4eabfb0eb45c855fb80e6510a8afc8f107e610cc21a915f00e957e681c8a94abef006cafac0172be722e454b55f1802e16ec9e855ef996a5744350556d91661994ab6559397be311c6278c4b2b26) (ReplayFast.packedGroup 6 0x18940788dd90a6e14c646192a0806703cc06284f10f721efc58895751622031407984f10f7e1ee470a80330a625c0caf64eebabce583c77540339622031407984f10f7e1ee470a97030f0600ca588c0c501e613c43df87b909e61e0ca5284bd1c2a2c441e3939b2cce0ddaac3c45b2b114e6e20197032b1a593cb1a88df155a3a7c63e939a962301ccad096fd048208443f790dd2c9e561c588845b1a5d529606280f309e21efc3dc853b09e601c470a95a5022e5a1c3df83c712265944b3386a9294a007483556879c2a13cc03980712b420d0cb7e82410422083c00e87ef2d625a1c43186ef061a53ea079c0f3018a5aa646188e8acc758d463e4ecb9d963b72b0cc4612535583e713956da2862f1a8f5c8cb06f103ceb3184eb018a1ecc3da87ad2c1e47ac079956d2e0a1892079c0f30cda194cb6f40f38c4a22cc18b96e70d4a016407986fd037e0724b0c83d302a503ce18b96e70d4a1b442f889132dc21cb40f981f501e6005c75796a8a3d7583cb3184eb018a1ecc3da87ad0eba1e0c8f58033ac9e00cc7139605178e2e6c5818bb6ae0b599ca728f6d2dff0254ab84033973a2f745da8bcd00662f6a8f5c8b323d619b4b6fc6652c3147ae18b86252dce1a942f880591186232cb6f91eb0dfa06fc0e481531c4e464ab6fc3172dc21cb40cd81f701c65bacb6f8a4cac1f598c27580c50eba5bfc1e3960eae030ea432256ffacc603143d696ff2e064114b805703ad4e0c5c76356ff818a1d743d687b32cc613acb7f8f6d012a5c06a72957111921892b7fc56f0be2232445988c3119618946ec837501e25b9c22392a10d4a0b4482f87eaacc703143d987ad0eba47f4b3196fea6134c242069160adff1eccaf487b50f5a1d74b8096ff0f6657a43ae83c72cce0de2b80c7b50f5a5684b7e96ff916657b2b7ed66706f53bae7758bb4adf731bc3a751aba3562f1ab7cca8910e95986b308c24adef31343608c36adeb0dec1ba83cd01e95bce6a88aad2dcb270c7bc56c998965ab642396e89ef309447bc55ff91c258145da8e1d17993bfe6128c4d18763bfc603417bac0a5b245da40c5abfe05ec06288f12d5a39845ef8c4710a25b942758d232dd95b96623885117be57a4b728dff2ddb3bdc5f956e598961a84b6dc6d10ff957fe0bd80c511e25ab43c195ff0f62598c2758d232db55aee85296b9a31223daaffc8e911e25ab43ae87830f9237fc44190570fd6163caf482d1259e420c0cc86a50da24284aff56ad8f061edc27387af259e348cb5656919c4e3bdc5db567191361272b36c6671bb1248e49196659172311c6028c151846214439b93d6ac77312460f8c35117e3042afdc8fb10a2590a062c0c5262d57d637686a0ab931fdc43a4d2ba92e34aa298c5370a6214ec37687250c9a07cc8f386a4ab072f747138bc6a4ff2f6c7138bc49a5f2f845eb86c117a1221e0e481c10d450c9eb4f88f6818b05ec3ae8117018a1ec419384eb062e221c93f95830fd659e4b1d86a52b92570418b86fd2b061fac3208d2eab932454ae4558390c2519400c920722122a5a93fc88702f60c9c18b80c50f621ebc3ae87832bea570493f488782f60c9c18b84eb018a1ec43ae811719525704afd88872cba59b2443cca90126096c8228783110e220c3f396650d4a06fc24d94972b0557ee3d8809304b632a4822891b2bf61f9cb32966dacea1a92b32c175042a023293fd27f123657eaae4d5c921b60b4419b871b09355726159966d0662572431255f5862e49fc3f596792c761a94b3286252d5257d2b32c7150e2657eab1dd6b921060a8cb1d561782de1a9293fc86128ca029c00c9207240649fc54955fba9c21faaadbd6711dee53f6b0b8bd699531bc4352965d0372220c4428728864f05ec06287af2bd257ec3f487ef10be4114a4040c5ab6e05ec3ae81170f0603143e4966309d60c5c19394fd1952245cb3288b52d221a943208625033601d48428333079e125ab48d57119ea3f0ab32caf504fe126a654d4fd195259ec3524ca9aae24b8445a4327a9fa599419386fd1952190400b86252d4e039cb5480750fce0bfc1704327a9fa1a94654801702de0c9a654d6eb19515996b6e85f12cf65992b40c0ed294d599648c96810cce1c8aa7ed6e51169031606283178ade0c5a062c11702f61d74adb87b729fa599448b84e72d22031437e86492dda005cb53869f018e5bc403a96bb01be066c1ee8af4ade30a8cb77c32905c15bb6b758a972212296ab48c09501265a444338b3d093606fc3525665acf65b74062c17b018a22d2a7ec17b0f061edca7e88b92cc9031627396e50a6214ec3ae86a50c9a031402196eba9025832188c56f06215b9eb489570864f01d4151832705c15a0648c86a50e520654b4056ada14255eab3ec2d7089156deb73817b0f0656dcb3184eb2d5a1b44b3e56ada92e1a940cc844905a21fac42088b92dd1598eaf484ed2bf61fa43f796a700e20074b56809510cd56deb73817b0a7614c4b3188b50dda56dab74cc7d17bd32a60478ca8adcf1e0cb6d55b78d4a56dc32656e5812a5a4437c86a4adc7417c35056638f061edc27394972216598cabd56e1adba1bc4b4886a4adbf389c54756dd8ade1bbc350560d8fd63be4b068866adb722e45ef8c4b2db3437c5f956d787ce06bc0b256d59b9e2ff2b69c05707b60a0ab68cc1f1d12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ad43c195c3054a0fe421984272b4e31a445d5467988e313c89b8c40951f2a5c7e78a8e962300cc062878316221ec4a3388f10866570c368911f2a79519e3ae958b16221ec401980c5022e1e0caa8915b0d524114a3382a507f2109c45a95f50dee570448d96e6a8cf05c484186d128ce54f2aeec6d12c55519e7fa9466aaa31a84ae18f6d054a548a588c0332b16031408b8b112a2223c4219967b2b852c463ae87832aa21edc58895c30da2456c354904502e201d427595dd124658ae37b9664abbb095c45a86f700d1570e35086a50b1e567e0b8807496231e0c152905907f209242018b10ab3311545f755518eba1e0c3e484e72b32456c354817100ea0a941fc84272aa1566635086a51eda05c404b807504b64162588c4271dbe311c6258b11189d4f769ee8946ab1700ccaf7915b27a22a5c0628a8f07423b32ac4cc471f9e2f12a89c39d0096041c5a65085886623c282cc2a504293f8e6228ddf186933563fb8cd514dd3e6eb1f8bb28cef29dc3ed4531882e29ba13fc2b1080103ce9c98fe32629031607988c9018a18940748531006603cc13f8daf022e19dcae588b320b203cc01980c51b5e09fc2988dd9022e189433b95cb0da249449cb96b301e242142778073208a1bf404b85c31f353f2e5f684552b113e6e3dd88c3119656647e5833a93a7570c61f467781d203c413f86768a63031407986650c4a03a407881172cda00cc13f8daf0cee494427795cb208a01cc2c986ef0a6257b43dd890f04824134950453180320aac1fc84250a6119de27287b913a509fe3ae84eb11964e52079c033018a03cc29d861f04fe49449e88676950b109467746778f061f1cb7e8677045a57ca33bc7c70f060de4b5783991176589a1a1cbed0ff62fba13fc75d09d64c52079c0c50c4a03a40788033022e03cc13f8a971cd629fa13fc033018a1e0c08b8daf1bb2189407880e9068603cc33b858f0d421aa47e184e500ae1f1c8228593150a08b499b93970b863e6c6e1837504fe574a7cdc783084a562cb134a858f0603cc3e084e50cef57cc9c9946900e90d0e06280331b5e045c312867701d237647cd8a8524a21f1c02b95cb208a1bbc1a19337845a00641558257065e0fe41b78282950b18947cd80e901e237643c184e50f7a4e4c03a83f9054a2a5c5428e5f14b53e6e33b80e901e21f0427289d3a72601d41fc82a52bd919de07480f101e71e0c3ae84eb272a4e4c03a839907f20a9499b40c58066045c06280f30a762c044e988c90ced2c0632086a093a703cc29d84f10eba00cc08b80c527a2577446a86731f0105161bd814506e90d0e54b8ee7152503ce0198117018a4f446d784bd0f0603cc27984f12b4a567c038807313a61ee43df83432bda4e5ca898403084a4374ac68b010e9e32cc6bd8aaf151256a45d98c4d18922fd44218f9aaa270fe410896f4a1371b046084b01a1ba56346218c3f17562fb461e827710860c7458096f886874f446d796e12bda4e5c86e88632c6253ec15583f9080610941a19635061a09243bc964f14d634f4ad449d381e600ccad284f1022e03143c1951313a61ef484d5137a0ce31bc68548e398822eac4718beca1374f4427995f3272e01cc03891371df636bc9cb962b12365b9c04b83410b86426ab73c0191246420417d88a4ac5702540498f4990d20d024e9d51301e600cc6d78117018a4f4425e87830f8657cc9cb822d1e921a8482286f713a5544e07984f300e600cc2788117018a4f443c196e70f7a5bf4b159137848208441fc84252a261a8436888f710a2311c5f79137175958ae3c18033022e03149e880f309e65b9c27895a52dfa01c4b159375122a10940fa965107f203d4377837d092255e41828868ae0f2f9c7238c1eae032f947238c10adfb4e5caf956e78066045c06296e101e636bcacf95a527a21f0caf69397045a218cb1889d2adc305dc37886a293a7248c12b94fa81e700cc08b80c527a21d7407987ad23fa01c4b7a8403209a4f446d796870d520fd44e98249042a59a654e95d188aa57e24e9c7832c6a538447c94511622274aac7ce9f1cb953865638bee9247563c00c40f38eba00cc08b80c527a236bc3c180f30f5e1ec4276807100e6164c77d95dd2cd2248c35086f729c221a4840808ea9c3246ca708341114a57440475669a7a24e5cb3455dd8066045c06295f511693bee212920b1df5574617d821481e700cc6d78117018a4f443c180f30f9213b47d585932ba25774b43d3970122438aae8c9190e461b4437796b321c71fa4b538866962329bc5568e9f192903ce3ae87b709ce4e4c98a83f907f621941528a9714b6438c01140c58b1e38549c9875d07f20fec98a817910ca0aa415295d080670314b5480c5006603ccb438b10a0bb025c82e56878f725a1ab6fc34d2e015ac6adb88512cb12c46062803301e62c44b43d2511192597eb338624abdb023c048808d29f52c4606287bf162203ccaf69574ac9f31349fd8bf4a3d7232c8f582db06ed57b629d80330c4a5c1401984e5018a14ec31280f100ea03a458880f32cbe22cc82c905f22e92c4606280330cca18940798b110f725292588c0c50066199431280f31622529692896669623031407987bf16223baa9cdc6d120dd2c4601984e5018a1994312811701e201d458883c7292e244c24b82d506e92c4606280330cca) (ReplayFast.packedGroup 6 0x5baea3d83fcadcf2f3c5eb8ecf17a15abe24d88d109295aa65e78ba11ef22f8aa33cc6f27c14a9e5e48c4f17be1034a334117a54e2ab2019c033096e045c350563b97c2301c6128c3b182e140436c834d293d58563368dd8abaf199444b550b8dde1bc400d5355abae2fba84dd09b186948e66098c2112622e52873c425078e2cd208bc033096e13c408b96b4a0d70b5c1fc4b3587f20be424b489998022eb460f8bc5182248e45c944f58662126a08bc033096e045c44c87b90f5a007c27a88991192226401984b709e2045c3d6961489eb13d4038906b0d51045e44c8e53022d0e267e18498822f22643d687b9022e13d40398033096e41141c48b3511661eec37e80971186439a59ac38911321ee43d68033096e13c408b87bb004213d40398241097a1e0c82688b307c21b44a9d90dd11ee5494a858a651a422144b1d4117806612dc354817109be22642788117166a3ff63688fe391ee214494e4b3580ea2444a3d83371196125a1c4c899121e23a40198899071212dc37887b90f5a3f8c59a86a89fc71994b2f453b97fe303cadc8c1c871300cc37886ef0036226448784b70d5205c47f181172d4e1eb486e86ed0f761ee43688021097a3ff438d935509ea01cc29d81f72d520f3458e80c92e025c1c2fb8619144a379c4f388fb071245c2b54c44b07f114ee48783310a754d5648784df00ea0cac29d4ffd896e1aa40b886f10dde006c48787ad1ffa5694464872c9ffb243c3dd80210cca137c396807504b2226c4428ffc913300cc25b88990d412bd66c08364912f225c3924899806612dc00f889915ea1aa4822935511e159ee06495e4accb30542fb8c229907320c5c44af5806612dc2788af52c931b443c188b922d12bd608b8033113212dc82284f10d52007c9aa906b032a5924368967b15ea1e0cb32567b922a1bbc24d8331003559961cc88bb20fd57eeafd88f6ac9730549eb8c22ac572eec1118ba2a8eb23c426f9474913300cc25b88991b5e13c436887832c5610ac76f953cac5723c444c5609a8f60fe2aeec4171d3945a68b48c4691c7109c47155c191f64a743fe945091c70a84b774899913200cc25b84f12d69226601984b709e24114354889911c5526622a8bf298d341545c2489982e2045c25e87832932100c1fa8c691132220c010878309ba138c3d895dd003609641865499822e0fe4147949921ba12f43c18e61189e311c62090670ff6214452e8cd30fb555462fb8e20a9331e0c3ae84dd09c61384aee807500360a84a4c5523917651a61d383ab173d439e00d833b2a713f8e17c90e696230be41fc48e3806612dc354904509e22c440b8811711c63f8c26c807527260fe415082cd2a72006a7f1c117097a1e0c3e395c128d2006a471c033096e1aa482284f1162205c408b84bd0f063f8c26c87bd00ea238c01082432a46006c150832b05c1548ea9c82cd07f13f8ea918033096e1aa482284f1162212f43c195511fc55706aee953909be0cd403a4fe38f062c443e38171022e570403a84df2bba006c197964b1fc5570619a95390036568e15083f8aa7316d42e188a4aa4700cc25b86a9208a13c45888171004212f43c186ef0036548c26c87bd00ea090c150832b05c2238e201947b11c5548e01984b709e21aa40b88117097a1e0c3e39469865e439caa883f8a53b37945f750e785420c14ad180749fc73b7cb134b1182e21b443c184dd09c6138403a95dd00360cacb3d95c10a773abc45244f1a08a0c5cb53801a818b0cb4ac44033962200cc29d84f1018a1a8435295ef2b863db41fa82db012e54e4ae587bf2a35031658896a9018933c67f18c1e818b14ec36880c52d65091e60f89311725031629d8033018a2c442788cf122b61aa41fa8171208a1eb43dd960900e6164c22582472a462444b7344f18a762c4401980c5022e23c427895ef28d2570a278c6d109e25aca678d15b27a21b44ac544f1a2b6411436883e1097a1e0c3d687b90f7613c4b1583f90556006437b953b119218940648cf117862ee45e28bbd281a4a72678d0e721ba23dca9288510446300460f850119e158ae9e8958b9fb22a5229dcb110066562c29d8cb50d421a949bb817707ea0b6c2c796090ade5bac2c796090ade023c43387ea8a772c44b54958b00665834b328117006603142c7869f1c2a4944a3d853b2c5559de0cf92b4accb045c0198b11018a1eccb0695e90b1e1a7ca3d88c92c574ad40cf8624ab1700cc08b958b20324ddaac5d58b022e00ccb159702ab172c443d687b92b961b44b04807300e259da588cb110066031408b87832b16599408b80331622562cb5787832df24f44af956f9822e00ccb15958aad5f4e5c34f827eacef3abca7c5665ac1a163c547d60d0d3e09fc20082a9055e01d40cf8a8f2cee57c2b1fd0e32c571a7c1fd5623833e031ab06c6a907ea1fbaac5cb110066045c35086a526ee163c2b782a92b16588c1fc82a902ee32d416d960cab170314588803326ee0aa435281770d4215bc08b878307f232d421382db2b16423c8408018ab17428454b558984ae0c32aa8c40318d322e4a334b11818a2c443c18c6891c7238c8508c47226e313a634c6d11fb25622588cc690066562c58880c5022e1e0cae586a12b861ef42a882a507f210cc21390a11792311c6278bf31882214466b4c69822e00cc0628b112b16)) (q (ReplayFast.packedGroup 6 0x38ca580ce6124ae312c4238b012dd15d963ad881f271d5d8e075837c927724ec2d48a8b1d3e2d82bb0c7f32eb55d7e1d08bb8aea30e845dd5257aea220543d787b116023bec3c192570ed2085c11e8235288615a42b880751cc22ec46028bdf152e05bc07280c701fa22d41a6825102222e5c02583a916995d760788628a4af2c04ba888150f621e0c7309257189d5d564ac8a1b2ea9495e5e48bdf068e103422d975b17620e7492b575b939e0f9c47c8f2f851e3cbabacc40d068e0f9ababc45b26bd4b7639d92dcaeab14ac29685810bb15d4e3748900aea32c0498b57458af201d2b14ca07244557e61d58b9c9df71d640194edfa7263b7a580c4a716024b7c410881f2e8a3bea989d47b1dbd3bee0b88e611896211cb89947b26ee1aa43f2856f2dd64c4c23297369dbf1aa43f283fe9c8323ec47b884728a12c0676f9745094e1d6c3ac87832c521edc5808e412c4d2c06afc883b00e216449e88b011df557e621282d32c924f8c226846708ca096c82c95f918ee006a720ce4110761644350974f8da25702720c0731c82528ab14cedf2e8a1e0c3e48fab2c512c063108b0111695d3622688c12a815d2eb5a86a0ac93109c6424edfae8a592476f57498da245a276fd745094e3b7c41d95f78b221a8276fcedf094e109c1698e612bed5d1e9aa8c792ab13b7eba287832c6a23e476f9498ae8b129c40a88371efe1b44673c78319cd5cfeb9f8c06ae831404710877d0bee5c42b9fcbf70d822ff2af8d5f11969592e1a28bb92d862e6ab1fc0190569474e2fb8470a143301c2808c24951f1cdca1c44a78066129c54787691b5e23a4850973f23a646bc21a80750ad24f44b4351d385b646ba850c7b111062c143f54a8f951e58d425380330f061da47308c470e6e42843db822f04723014474951111e210d403a91d3152e32d4a6586d10dda592a850ce61188e129c54787832a222ec46d78bc911d224348508bf2a3a75cec2b2871923a52a3e2538daf1bfe1ec43c18a8f188e2ec45f98bc9214349f466ac2511e720d14661931a951f1ec42538daf1bfe1e0c85044a780661e0c2538cd52e823984b1f831121c615a434f9743151e4e4c1fd5743aafe072cb9b5741a72e0ac4b9e85690ade1fac119807510ce05c4abf827eac7f5cfc65a8a96951f0c4487185710ad22a3cb1f573f8ae212ec3f485c121c55cf69cb82b1042a15bc3f5830910cd335625396b519aa00cc3b48235047a3984b9e55438a1612ea66ac4a72d6a33540198e612a861da4117973d996a2a5cb9dc6a50d4205c42b28074aa87335401982390ed133563c195432e721e0c253973b047e07f4582963507c20fe42018e6116ee2ec46258c4f188e29bc3fb8737155a3ea466a8e9f06320c4c14c97292d6623e44d28b48ae772c1416d911f2bef57dc1fc4c7798ee0242b9cc0330ed159d62138feb20b157de2269540965b1c8c24787248a7f1ca429f8726894f129c98f8f492e722cb4b3a9736965b5ce425387b100661e0c5968769046a59d498f8f492bed53761e294dc965b4c7c7a48b2d19221fbc34f973b03961002b9dc019002e485468b8a5aae73129c7308f49263e3804b9bc01724054c7e430931ea797196c9e5550d889a0ff27a4c56f10be1fa227ac46509e9129e3c184a70da2339a794c41d11c1339e45c953c894f3d242538e61188e308c7aa8c38930f21747b844a799ce00cc2538cb50d4a1a8431489871e51448611e8768930f339c01984a729a61e0c3d8950c894f1ebc673862d1e92182c3d887830d06448459d8b77176230146238bc918721cdc1ce834504a23ce47ec8a6b14e229cc36e86df144628044e48a43071e02e4230895312ce261c08684a7158144863d8912086473dc44d683229e93339c01986a5196a1a8431086290cce42fc7308f298ed208f411a88650aca2a5a72fc8511e51339e7a48e5f0f621e0c673842506ae11b41f0868311722bdc59d8b77182a2ec46278c4718721b0439b88511e723f6453586dd0dbe344c69e8a77283a238481c8801089a1184a3083f918e2063c1478a070c3a4d143ef4ce79cbe1ec43c18e6115ee2cec5bb8c151762313c6238bc918720e741a282511e723f645358a730dba1b7c69e89c9202650741c788011006339a2b5c56b00355cd65d48f3918695cc636c8a989e93397c3d880330f0632d435086a502e25cc43b4823d046a01d42b085650b1a023c7a455f387f60ffc18182b49cbf22d4af98cb50f5e1ec401987832bea1a940b881772e6a397c3b48217223e30545d88c0517922e5c1ce834504a2353ab9ac65b03ea225ab97d0db00e957ce3d880330f0632d43b486a10d4a05c4b97823d046a01d42b295f2ae672dbc5998aef031a312272fc769047a08d403a85610aca023c54b96f914b6196c72f9368ae631da4b97cb052e5a0fe42268edf2a815cb616d844aae5705e463f572996c2311ab93c3c716395c9600d81770d5511be59d8b77176211bc6205723846e541ab90cbf3082e2f22b6cd6d917bd5c7e5d28c1f2e3b0944aaa551f91c2547ab8dd6ed17bd56be6068ba92b5e30d2b8cd52723555c5e9c996f4ae2b58d45635713a93223e2b88c25117455c3e2f29630aa6754ccb59570d9bbe008ab85c72f1b9d5c265fa8e4718915bf63fd8becadf3011c021864c848751ec1548fd504865bbe19b947b05c1) (ReplayFast.packedGroup 6 0x1b7c36e86d917622ddc59d85190f062fcca9e8bdf0e5e09447bc8ac7069a27044e2885d144633044a985fb1b2227d4283553da6ee10cc15493e3152e3f548ba83ff02ee0932121ce611762129c6208783189e090ca8fd53d0da2311c42893e7240729ac79c5145ad0a3aca1a0cc6f18f1090e73084a7176231043e383411792088c1219203228a547c5ef977b2215547e8a284a70f8e39841a08bb118822f24111824324065e7a8a2c4a71cc20d048a254c7a11e531c54b5203af362f24627803317621b4409e910b2a322f7cb1e839d240651ecbd58fd52f75480e5e497212405090e73083411792313c253803318821cbc5d88b7716762bdc3e3851910d61e0c60a82432a3e5ec461c910b0d825ebc14d8bdf2f6a5edc5148d671d3e093ca2a97bb184617dc8578637239e340c47d81b31c995eeebd18a972f7305e465a8d4908021be41578016af6f295455690131b6623dc0328c9710ba286cbd9cc710bae06ac38657b18682129c3e38e610486547cbbdc8fb2ef6116c5ef577b8bda5e14a3d977b11f5547e2538e61228b2ec4bd88c40991f3054627872f16ee2cec57b8c230bee547c3978c8f1b665eb2647c9b726fe340c4f4836d09920d2c6474243982a313c0198c410e5e2ec43c186d1048630e488595192f5e0a6c36e86df17be5e8cb1e91452f5632d454b9455a72e3f542b4947aa28b2f241118b7716762bdc5f9972124fa5eb4a2a8a61136e45141b642438da22ec462085ed2f0a5ec448a90db2efe210442f96e92f56090abd8cbc90446313cb90927d2405547e364976d18de547aa2ad7a504461cbcbd689b71d3e4dfc4f4836d049e13241a580d928a95eb6556818d2e63115c55d520397e62ddc59d8af7293201ac1f5c9b703190d0673084a700661f1c1a083eb17be480c830571390b614143bb5203aede35a4a8c43ebaf365e2422688fb2ede5cc4bd988412e250d067308c4f094e31045d887c70f0630541a092032f622f7c1f5851910d636cc61c829b0e5e30e4bd786c116ee2cec57b88f711f62174bc78aad1562298452c979287d739842538c411762313c60a87c70e5e0d049018c3905365ec45ef87832f5e2ddc59d8af70a321b4436c86dd0dbe116c125c72f23c231c44a989f504950a6e5ae88112f59092e4d287cb192e49a42088aad154e1a9474f89cb02ae092c14d83eaaf631094bda978918fe0fe42b497b102ee0abc7a4801aaf6b3d24bd557b38da25464bd1963d2f565e2463f85692f615eae23284672e6d58f642f85e30a1a3eba901c5ed240624545ef97ab0de21bbcb9b88612c795eae2f6978521b65e564208c7c86832ec45f9979506825d0e8528bde8683480c760978900e615a42f48eaf12360d02901c5ed2f0a5e2490186ef2e855e5601997952f555ec69cb8179152d5eae62797ab18295ebe407976d2f5b31bca0e57ab8da2480c5ef96f30d965ea6364840708a21f2c5bb8b3b15ee35ac47c885d04125e9e4e08f78af4b2d746378418841335ec4e68b5d1296325c4d58c7103620fac10483e8ade75bcc5ef5203a72632d433d86a1152e15bc158931f07fe05dc90157a38ae2550a989c17126255576bae80f12ab95e7e47d844d2f3d5e86bae8074af3f5e6cbced47b2f0d5e6e40c85690bd213942cc447b813e028423d577b889a5e1ab98c6d10cf632d49bb8d6922ea5cc4bbd413d8cc61a949bd88972dba19ec4468883122a06540dc8033027a07dcb3c862301c6011abccd477282d481e00b92068b3f167c3bb5797902e5e562b485e90b315e4e385870903563dc450985d709a216143a75503af0e5244a815791a59e23c2bc7d26921b15e3650985d69f9351ec7e443418682229417c87ecae5f4074b97578b90c20cc4232937109355e269c9978787f60fe40b8977caf0b206401997788833204420c88deaf071b7436f8c71192e1b1c20d88e0849f093c42e941aaf03162c3a750db8bda2454bbf881b21b55dfe03a81f30a7d5df61548074aef70aa48ba8c9115415de640c9772aeef00fc01e877caeeb24246e057738ad216620b3c9751926059c05f5405883e5012bb8c6c5101e2372bb7c6630c413ab63c184bd1d5a00ca9d3c2cf274d2aeea038abaa64b1b2c99288e08497003412585070ef95db6268880f0e9d5dae2d29344a83335ec69e9418895b16a431784ad0a0d5d3648a8ded83ea37b2b76c1b9032a07dab35c5ed0cae1c8ab22c34514453e5642d8f94a7cf29dc9f38cd8827b1a942f6866326f6225c44681b9032a00cc0fb8547027a188aa51c50b008d4c5e03994a2a23f21445ed4b018ad255323add11f235d129e5808efb2c8a129c3ad881d0ed239846258bdf108e4c5c1178239288615a4aa696eca62f2f7cb8d933d262e442a71ace3511ed4c5e21d91aea23f0b6c40e8235259e15a4a21475ba62e129e5808783094e20746a288310eb605c488f93951aba0e64ba6550d8de21a9288fcb01094e351421a81712c8a20743f98783223e1edcb1a88b91896301462387372c4e4c8c61c85d310e62a2453b87db11f20a3ca86511f9602129c6a2843502e220743c1911f188e0fec2269038ac8b2c0477d8827094e59acb228769047a08d4a2191af0ad24b3ab22ce612c895da636c8be6ac8b2c0441384a71bfe5912b35cb012ece209c2538dff0f621e0cb355767904e33e292bc6cb0d92))) (q (q (ReplayFast.packedGroup 6 0x1ef46028681146623dc47d8841089a5e2440c94c72aa25ee461146818f061ef4602872f1b66133c6bd8d3d19d65db43a782c90fe62ddc59d8af711ee23ec420885d089a2aeca63972b17e50d0610e96ca83ff0d7430c41d986720f0c48a9497092d05d62f59784828b129c09e87bd0f061a0c7308b3b16ee31046028c4f0e5e051462387fb10a205d460a81d9179207fc5ef92a7234613342618aad155e3a7c53d97290fb223e42d496290ab107fe62382ad10a21cbc6028b7716762bdc1f096f314d65ca472e88f90b520bcc0db80851ee226ac0ff42ad8ffe31bc4f941ff8ff64ab4a3687db083e29e47198a611cb1076642896e910a2313c60286d12de629ac75d88f91846113465a81d90d4a5cecae186a10c5205dc54b94d310ca015c2b0933683b301cc11b8d2b293105d662388511882313c3fd8b771676133c76d92452a82419cae685a9036e29743758ced05e639720a2ce61189e129c620872f0da204f40a28175179207645ef834703fe1a9433d86a102ae15a42b7807502d605bcb9b8a9710c20cbc15695892c7a11343f994ce83ff2f7c5e484a70da20adc40d8ca9187207fc55389cb08b631f4797975883ff2f7c5bb8b3b15ee584c362943083b32f246278b7716762bdc36887bd26ee206c19a803321b65094201842705b60d145f994992b76063471c89b7138627a4318836726ce308c0648249230a5b4a0bac1450da204f43de84a702ea1a84ae585692f4105d6730813d0da20514b0b8bdf189e129c620872f0f7a30145bb8b3b15ee1e0c15b806f10360cd46548237006630e4a8c86dd0dbe534c5cb8175155a2ac45308e9f14b2396452f81ff03b231f436387111082171c03984a722ea574c75b8a9683ff38cc86c898682eb5dc45bb8b3b15ee50c20a2ce61189e129c620872f027a1ef46028783182a133c8888145179205d44f988112df505d657b8b3b16ee2f7c1a3872f02ea2ab45308a2913d2396467585fd0bf6087449489470d9603648c3417597be0d1c20684cf0e5e238436481750ea6297453389e7137a183c1b5417596ee501457b8e3313460d1c20687cb0e5e2cec368821d227627a44e791992d950516730911117be3054627813d0f7a30142538c4116ee2cec57b86d104be1e0c341835703fe30e4b428e610d061e0c09e825f094e2bdc59d8b7718821ef46028c4f182a44445ef835703fe30e43688145297605d20ffc4cf0e5e5ebc3608edb102250c45568aa714c228a474f89cb19d607fc30a417580660d020a2ce6122222f7c368813d0f7a01bc11b81752a321a9435091e70b661934340814505a25e5464e4175827a1b440ba41ff931e17ec0ff8201283623d42d6948d0362477a0bacbdf0cf6410c5f98175152e45d4bbcc8411ded44467308c15189e04f43de8c05094e31045bb8b3b15ee1b443c197791792444461c977b2d0b2234447968520395deebbd9376a223133c39786dd0dbe5ebc3608edb2f1e20445568a6114524442bc7c72f13e650147198f7110ba5e3c5359797a8360bcc47c578f899e35ec6899110aef7436c5e4813d0f7a30142538c41099e1cbc5bb8b3b15ee1e0c15b8335284a109c5f9977b1c3a2ab45308a291cb24442732c61d0c2a0364732577ba1b61b0465a8c39152e45d4b1e8883110a05dc39481bd25655de609e86d12c2f4ddc125c81b049550c636e86df24d25e3c7198987930e23e2a12c2a927c6509454b4341868201d4a189617152d5d0e2169682881f204420788deade71b4442893e6ade3494431456858e52065435251df915e17f44c781ff0402506c47a885d07de0f9c4a4818523bd59064f98e32a86350c4b1ecf492c7a0062a5dc021297558f64309678aabb24546964a5f8ae212ec52f907aa8cb2f5c7698bc0995301cc352867b195255c4a23542584560a9c1705043846e0cd4037807307862454a4b94252a3e5bc41be904301e905d635296dd02ea005ca32968caa7b0134297551f879e07d424f5425922a07b46965313833a1ca293ec569272d436e2b88f49263e5c9276fc1710d5537ce64785690fdd323ea128074868317acbbc424b885a0cd4154823705c1090e96788ec827b04f412188172c5904f673083412c8239841a084a7048621f462087c7203a206483f817f17be2ec4368824b2aba04f4885424b8da22f7c627872f16ee2cec57b85190f0630546478c390db21b7436f97af053643641254c8f8da22f7c86d8bf32f525bca1a0ce61189e129c5d88c410f06547c7308c4f04861fcc5d884a718821f1c435881b203a2064647955d17924c4c759834117e5323e25387c718822ec46278df302fe1fcc3978b7716762bdc28c8783182a323c61c941d0d825ebc14d8aad1562325c74f8a59142a093c6d997b2835306a43864c8f894e31045d88df302e21e0c9bb86ed1dbe4c4c5e48223189e2fccbd2972124fa323a6f9c6d126ed11be6ff8bf28487090c6ff8e612c4e090c0198e61094e1f1cbcb953d08de37fc4788bf30c52067c852807508662f7a237c2431bfe398425387c7048654f45f997431cc2090c25387c700665e5cbc88bc907c254f446c851910d65dd461c8bb124fa31041118bf3182a2ddc57b949908de09441a28ac726ce134442d89c1138e360452c836916da184c6f9553d80665dd4a8c8d69188230546ff86d12eea546401997a31872) (ReplayFast.packedGroup 6 0x3e5c6258c470fea211c5bb8b3b15ee23643e087830d062fcc1738bf30e065bca20ac0a51cc2312c2098c470f862e5c1df8bc929b2129c3e087830066105453eca7d182a2a5cb744a7d9fb230e43fa884716ee2cec57b86d10d4215445ba8a7914ee29845148e9f151233a43ff8f9f11f221cc10e82f3236e2d4220acc470fea211c3978b3b15ee5dbc60a8415121a23cc691842b0bce16645ef8551068e2dd453c8a7714c227a48bf8a8919d217f494a88f711f221cc10e892516a110564238bf32de62fcc6238847082a1bb47bf8702882b2e5cbb78c150e02311c3fa8b7716762bdc46c868305cf308c1738415126210542fb83b1188e211c5bb8af70da21ba4350855116ea29e453e8a29136e3a7c6818939264e515cb94977b1f3d1c0e3fa95f50dda195c2a886a516ea05dc53b81f71512532439244139cc2029462588470f862e5c1df8bc929b2129c3e08783082630e47118c81104a1c0c60a8e0d152f211c3288625217e38d2381c7f3108e1cbcb6c8bdf0e0617ec2fe88f70da219ec54b565d8e5e597254bcb7716762bdc36886dd0dbe1a84352856f02d605bcb9b8a9705c607f46394703868e23dc85d89e71512289443987031c555b667e89376993f327c476565d99d2322c3a74e239c465364052972b2ee6348a711c413014a536448f88e89c1b546447b44139cc202946258847077e2f243e194d9094e1f04b2e8c81104a383420986630c4a5dbc99e90bf01ce136c5f986a5152e1b4477b88ff17be113413f4413984632040bf87f30e022e5c5bb8b3b15ee23643c18683182a0b9c99e8bf285cf035c39785f71c4613444238413146629ac54493f31f3e21d4173831b1c665c4c7b844138762035c6898d811c5a104c3674e0d8dda195c9bb8e0d2db15976a6c8e61014a312c25387c100665974478933d28ee5b62bc7c6630c4a5dbcbc2d0bf29c95dee1798e4caee715a4b8156278d7e1872942c2a927c536165e38d499b9a2e523e1d4d9094e02943e087c300a6589c9428e611896211c6a48c472d661b44a8c865f0d42154487a8b7514f2298474f8d84a3cf0c04109825c9a93589c7308d4923cd5cbe0e486fca3cf129c05287c30f825364942951922cb37746254d49894e02943e187c129b2589c94283cf00a6197c6a484a7014a1f0432f87c329b2589c1e7805322c935264118c8103de05540a980ed032e35228b2c8f10856348c21f85690d52599c8f381509a9335242f986a90d4a38548b25285879e014c48681f50ce214fc94286f1275d5ba6a8c9168ac4f3984b1394d9094e02943e08e6118962fccb9796e9123e5d2c64f88e8ae97211cb7956e9908e5d2c64f96e8ae97211c019965d28ee5bcab97c0a51cc22fcca6c972f123e23b2b97c0a51896211ca6c972b19022094b79817126ee1bbc3789737055e0ffab95c8f129b13d6e36c8f5a9b0b1e0c39788471d5a3612b42cc8111e1540e2288405068e5d6a1dfd4d9094e02943e183bf08760f0c478972b078610eca818374877f3984b138e6117e60294625884729b2129c3e09383123e5a141df96f2ae573e5c1ba823700ea1644ba556f39dee2f7aa81c3c3045a378c21d88f110463204412902f01ca599c2b89346a05f05c48178c8e877f01c4bc8806f2a06323c9bb830305621bbc37883beada715842b28516ad0b3204019968511e15a3633883c901d607c462c5685a7064b3c473965d8bce5dcab1ec23700e90d761ae8752ac5b5a0c03a562993ae30daa64c5c710e5292e12b94c88d9f019452586ceac2f2a8c14155d385620852ac4cc4d17ea437c5f054e3833606741bb54d9894e1e0c0529692a99f179c39154c79842275c612548d9ed223a2a41c0b501b950963358dd8a09f1e0c82753719c6644eca6c8c92a66f206493e4df3848208446f9531385520ffa963c88f262635e2953c3450e5e088c1ce8f3919ce29aa8efc30307f5461e1a389e690fb158443e8598a30b0cc4430937090fb21f42e2514794e644464e48394a1b721843f5504391da37044748d791ed20664a714ec98e2e07d4a414ebb99a6297275bc1990d4938e600d8ec89a5751ec232849a99cf35ec6c091471445281600e80f491070f0c11b828288df1b447ec40a5814a58b405288831cc228145ef90a508dd281640b80332f3201c40399773110a53e2441ce61014a1b4440b867b0d4a1a842b4856f1b82220cb2e963d2e6e2a5c0b7968d00e9263e5e9834717791a065eb8347178105165fc86d917f902960a280a519cd04f67ec8c00814b39840528bdf028a4182052c98f1cc21a040a2813d0f7a129c47b88fb108211346958179196a5ee482e95f1140a0724052867f0c4134ae84794c7152e40742b892c6931f39840a2907f027a1ef473084a70d0205d40a28a05131d32a66b38e9f1b223e24663863c931f23dc47d8841089a18844c7949895773b9c5ff4a5f814602745af85010a5928160199251258e40724c7c339122a51ec24d871f03e65cba340c7cb028a129c09e87bd0f061a0c7308af716762ddc6208c05189e30546d986811792261c51988f711f6210483f844d182a313c602898f18723b6caa887f318465ee4a63498f889a3054602955118465ee43769685298d261e267872f1af634f4675976d13e6501410e8e33128e281489d855d14460d2c49484fb12b91a0660a907f189e)) (q (ReplayFast.packedGroup 6 0x2ef41d783471d390fae56d8b5b163e2e8c5dd8be5162a0ebc22883ea844356dc05290f10c261cbc3dc88b30f7601643c1822117a62e745e89509179e2f3412884710a02133c96b877d170603f453583cd0ce605446898b28844302943dd95b721e21ee445986130e5e1e0c1108bf717f25aa42fb9457138108863978987174a2d7c5918c0917ce133c1a696671ef256b427d89c1101e35ec69e802f19d6501c110498788b61cbc48785012f7e5f4c47c8841130e5f6c5bf834d26095f6e26785010e5e3b84527d6671709261e1e68673149e111c0f887268c271cbc05287b9116605d43e587bb0f061a0c3098acf169e2f4c5ce8bd12a122c4c5e785012392544c5da89872ce329aca1c5513878e525c6d146138e5e02943dc88b302ea1f2c3dd87832fba544c5d08bf71c1a2ee452e8aa713660d1c20682231da6184c1b55513921e1eec3c192351baa5f6c104c72f0f761e0c6fd84cf0bee4724bf089e7041228946a98b9a9bf72e8cb888bbb2c56544c5c44dd5921e1ee43dd805907a607d433981530e564ebc0e39670841317dc267872f0f0637ec4fd89f91af6344c85d8ced1bce375472c874f14c62c3c5a5970b049e388436588db11ea0822bf0cb8116fe0d1c11197df93ce297467557dd8e5e243c02c83c7292e5ee4bee8b8717422fdc5fc81070bee0d3412892cd27615f7652797db974a30245c597c7899e3b82bdcc1f50ce6054c9d781c70931293e39785012f72293c2fb97cd287229cc66089c92f8e4182bdcc72f1b465ee45d14da3899e0ddc1ba80c9042e368abecc20f00895f465f6950f214943c605287b92fa2580ca18872f0f761e0c87897572e825ddabe9c5f72f7d5d5e5f1814521495d06ba0840708a2363456f8b5f16464dc4604574197ca2f9c36097caa1e302943dc97d12c0650c423690f0a8632f4c5e88bcf17ae34bcbe550f18f7243c40a29060a1e31cbc3dd87832eee50c4be990f1155a270c6b39741174a0ea4bab50f18f761cbcbbb87832fb228cc87857d98f761cbcbbb9269081e1e0c6bd8dd51cb25f5abe9c7bb0e5e5ddc3dc878314d629c46bd8d3d28ae280450e8a591baa396452791b700965f4cb3085012fab1b6484457d3a4d2103cbea803f2fa55dde5d48c1b181a14042fb97b8a8631ee439787bb0f0650c45568ab114c23cec6b38e9f14b2375472c91b72eee4cacba08ba51812093c5ae845b23e610449b854318e5e1eec3c19431146629ac878d0f12cc25d0636c9740a1e349a4207872f11ba203cbeb802d00562b7c8788adaa8631ee439787bb0f0635ec6ea8e59286234ecb305431a4d2103ca1897d6949f293c5d257d7a6565f5c69d8ba4afaf1cbcbbb824f2872140427f8b5f193150c69348a71140229648db932b125a260c0ef870b0db22c8ca1857d5a4d2103c296852b0146133c58f97d3a862487abe8c0a50f5a1ee45758b2f17fe2dac5ec8c3304ee580ca878e231466359c69e8a551f1e487ab01c8b3014956deb0180a52b6e571445995352ca956de0529603116656dc5ed8c1f1a7630d2adbc0a50f72580c45997d310a25f44adb57d3828a04f2be8c8510f0602943d687bb2c065f4445994fd10a2442c1e3941914d65c2cb8f57d1ab0e2f62be7d44b18de418a770c04b08b60ea477057cb8db23a4abe4cc0d18125f168128e78af7b344cbde8a62ac9b2ab446f5549899e55228a2cbd11822303c5d18bbb0ff64512b01c0a50f761eb43dc87831166575c9e0d3c117f2309460f8c09183a5f0c267906714ba33b4b8f55d78d4a1994aeb96030c494f0686e97cb2f8a4f04b298dcf14d633046bd964d2f9a17dc26797c913195f3622d8bd0af7b5ef430c57cba1ba5f1447c53c1974230045fb8bcf0bee4f0479c57c9869a2f62be3cbd12e220d341cb863113195f1681297c1223e21442fb85012f722eb2be1c851183d5f064288c00adb32f846038bb32db22fd2bdfcbe517ee5b645d157bd83221b3abddc39d17915ee61a697b7a39a50e2bdac10707520e4abd9c23905c15ec674f877ea99b0d3420393e9089e53328b7d16f184535666ac88f0af572fc47bc8baeaf53210c6104ee9963e2d6c7748c08af4746bc352979f85b65e6e0cc8074af333adc22257818b0e5e02bcac72f178536ee6dd8aa6af1f1544836c73720d95dee2b78b30888f32741688446ae5706f40e38152a8530f0ca145729aaa6515ab79c33309293a165f08c171d0a3092b74c7372db31404b33cf79198650e2b01c1b92ae1320eb888c82a9b31fac21e8768a99340747a44e858bee3a129b8c72f0d8223845568a612eda2a9c4e58a29099e33ac76d86150c3a204445785fb07d20f9c0c1820126e148ae2038d3d139a4fa41f387f32455515e1a68a22a64f0edc59251b794be2d5a84dc019003629fa745ce2317fd38d684d8c489c47303caa88c1c9c1b2fdc5fc8bb90bee461a54bcbd3179e542471046138c261d4a53ec1f30e511f0e1e7849c8e07581446f44f1ac061a94ab88628894f15c427844158222010a209c0ed1d150efe47688e908624b3c2cb859105cf599c31440a5894e02947308c40814b1e0c25380a50f82398462583bf17921f0c5cb841305ce29f462342e788261f0c1df84a7014a1f04bc780a51cc2104c8b494d905ce24343688f9285cf1f0c7308b97077e2f2460a94d90e0202942538413082a) (q (ReplayFast.packedGroup 6 0x304c5d78c030c262e5229bd1cd1b9d13c688595832bc22f5c69786d92dcd06e605288b304122d640528aa50f7e2b34aba976f0a6e4c1c35281b909e12a960528acd04122ca46268c43180e30943978501154a29ac6ef8d7b18763ab4a6c4b29841255cc56680a523ae2ca4ad651d7a9b213c49289044a28f34d458a4acd814a5a443df8acc9f37531c4eb9639180654a4922479d97c22bec59f8b7b189a310c60b8bb3184a3e6cadf83470e5e17dc85d88b113ce29ac4de8a5d049e5c4c8eb879d21b238cc48086e91ee12b365ac8209014a1e0c34188b3228e1c04a968701246a1e0ca249283159951264eb95aca5071e0c6108c13187e300c39784cf25fe53bc0fa85c7260d2b3656689d728912b36ab98c2115e62dcc6099553187e300c5f88bc70e5e133c22883471e7e53f4a7788110b0a1b2c9418accad232d641048eeaad1f211cb48560b95f62dec6268c43180e3094adf8806abaf0c1c12e55bf908e3132adbc847187d561e04a968eaa5b2bec5bd8c4d1886305c6038c25108e201aa7ed5732bfe2ab45308f31068e27a46ba95529e633cc45e15147a28e310c68a8c1696b353f477d952d16b153f6a7e8b59014a1efcae5952da81e0292a7ecb5904121f1405294fd0066139441f82dd11964e3aa7ec209014a1f143348620a9b31994310529f8a0217dc8f5c251044145e65d492b117d538f600c95be96b302944598b589b73525ca718498990f36e43bb4b59814a321c1048b591e4e54725acce3d014a321c3da87b304121e0c5ac8f278f66230c46486a119e31c8c2d8858d0be12d66793963519e21cdc3fb814529fa5ddc5ac93cf18112d6639b8b5914d634f453b8a6f253e1f6a793cc212aa6549ca964e3d814a321c10488b31c7939ce5e99509173a2e0c28082511c6e3c9c3bf4e3d814a1ed43d980591df6232c464867b262e5d943b48235288615bc2b48e3d00ea024c04794e301ca05bc9d7811b018d05160a288f69c7b219ca6c46458c8a2f72643c0a5116645e46438c17184a17dc6218209189a2dec57d8be10e0202943c18683108e201c60387bf176638f4b058c48900f17dc267970b2b9a29ac40488072f7938f610480a50f8a38f4b274c878412321cab99587190e082405287831ce61efc4eb96391806133c88b4e73841255cc64390dd22f202943e28eff0cde244c1e394cf2efe525c03791eb06ea0b5424b849f2ade07d40f680f52ae2007c7394c87990e0824ad6cc3f108e5a92a24c84726ff2f6477b8beca5ff2f7461095532a522e5471b97291465321e052937f0f7e1cbc8bc870104121e0cab989d718422cdc5b98c132aa6300ca9484cf23925ca41a68a3314d63cfca77970b25fe203c2ec885d190d4f76a2488dca6ff02948bc82090f8a38f4ab98f9d8e5e3bfe4eb93089c7b19bc48983c7299e5dfca4b837504620b3c16e82d519221fac3f78497093e57b4185856f03da005a68acc3b184a17dc3978c4d16f62cfc57d8c07099e14042e98f9d1dfe345436b86db13f627e46bd8ced19d61d3cb8582c91c7945e68bc82092a39471e5d79729238d426e00b909aa6132ebcb9497a717e14b8e0bf8074a2f30824888d1112ae5451e8a38bff187e303c61982772a1e3b3c60e5147a98e58e44eb96f71806549c7495111965243c6a8790609653275c322d52720c109ce79f89e92ec1082605287bb0f5a1ee43c1820917c22bec59f8b7b180e310c5d9872f04e6575c4598c3b2a6a3094280864517963e6c1a38f670c02180c5948b990cda4442594c50100960ed497a8a5d132e26cc4fc8eb304de444c71f852d0b0a4f72322cbb317c25854b2996df173109ce05287ad0412310c39787b9180e2f84adb87bb0f06305c1398175116630942fb86452a265b62322cbcb1f360d1cbef4273814a1ee4459963a841302943d682092bae22cc13986452a1e571a322c7bb0f5a1ee43228a4f97a6276e9718bd68c8b01648858b2113b61914bab49db98362e945f38b8b22f2276c7bc464588b614045278b9f16fe2ea41a68f6f0c89293e280845b0e5e293c1a69667075219145f54b2181de0f343368b2084e702943dc82091166575c3dd87ad04e62ffc5ec8bab18663074280910b2c2a2e4422d96de84e702943dc82091166575c1398bfd179e34ec5fc42738e5e029423682092bae1eec3d6886b0f062ca45678b4f17a62e745898bd729fa140436c885d21e22ed48fa8273170619b491a9111873a50e4493ceb514d509ce36c85010e5e012c1da92f514ba2a9c4cb8e5916ba404c4938272a1e314045ce9615170650e479390889653029448882092bae1eec3c1910b2c2a2ca460d8ba515be2e2c22d8ee1075213349af89c1138a35ec69e8cc116ba49a4beb4b29965234ec5d44b298a021cbc594845b04a250e408383a9228d2ca669d8b8e8c270d1c9844209814a56dc87888b30f5a08245ec87ad181e30742fb87b917fe14043dd8bab08b60d341288221172237545f68f7911f22704420922a844338dc08383a9222228ea104c0a50f7256dc87888b30f5a1eec3c1872f0c2608841048acf169e2f4c5ce8bd12a122c4c5e78bcd176a47d426797a5075e105c7b091c926fe1b24bd642098e5e1eec3dc820917422f8c7068bb913662c52104c7bb07d65814397890f0f961e0c2678987246a0824a7786730b8e1c8a4c3cba517ce) (ReplayFast.packedGroup 6 0x17dc4588a111392287422d810718fa0e5c3ba863aac8f0d348e6563b80ae2b6c5ad8b8917ee3024be6834d0a021e240839639072e09246929710ac731cbc4e089c51446330430086032e2636447c68cbeac5311449de51cd8e5e2e1c5c585f71ddf47347434e0d92fe06e448788d70ce6196433787010d06366c7068bed1c162e445ff844f074a17dc083834d0a023bba706c68312fe1c040dc890f11ae19bc32c86731b36243c46b86731c1a475e8eb86a49c1b1cbc48788d70ce6196433788b7246a38345db8b81177a57de2fb92309c1b3834ad9c39b073e2e12706d6050e5e3504ad980d706ce26e44d989b7198238347438b5f16462f9c22d818cab672e145838b43170e2e2c22d818d1d3e3a1a6cdcadb16b6303c5f28b892d6e2fdc604872f080e0d341d28789196227046bd8d3d139a39646a892291b360fa2ad0c21719d555d65598939236145e68bc8c36a8cb0d349668f78a22330ecb148c3292ff25fc45991112a395006adf88f6a22325fc88853f393d206324bfc8b312fd250e0c689c312854ef61d880d716b3491c0c6497f96b22f5c61d8c330e5e25fc5f58407181a306c2fb86a502ae0d34ad98f98a4630d3451189c10ead2d664598b58a3af03d41bb83792b425e7a8aec2db00e92d664bf8b591d672f84a9a90a517e92d664bf8eb316b25982759c97f0d4a055c8ae927f1b77101c6a888ef1f312d663608a879bd62f924bfd5df12fe0e641e883d3150e30ec6198bd717822ea4aa78b2508b634d484a4a8791662a1c5ac86c11d6525feaef891108da06e446b88b31b7630ec5738b2b16ce30cc6068bd71782306c340840d0e5e17dc85d89e913ce25ac5198a6b155a28944d994650d961b24743973f0cea2e3cb6680d727e645841b58ba9042e08946458339051a325c080804912fe078c0964e878bee1cbc4c68cb3099e1e24b8594ef0e9e21049de4dbb916606e448888d72bbe1a9435092351b76598474386751f8658e457d8b3f16f6305c621953517962e64b29872f073e41a2743d5f723ad36ee0ab891111ae36ec743867506723f0c6f8849f093a06640e1844901120b6c1424dbba3ae48c4a0090f108b636ec7695401977a55d45e1523197a230245dd94010db2073c91856398d822a1c19c849d2c0711346c655f78d822a1cbe483390ad215bc2f788a90fc2229aa00cc1718122a1c36c83391d7e500424e55df922206e41e388b311ae1a9435096032bbe525c2b485910b1a57dab01c67901ea0ddca4b85690b2217a4afbc561113e22a417f886881eb030c0cb80f4abbf0ddc0a0957103861262ae6c78b27c14b1e4578cbd06ed433e726863696e3433c1a38b71258d433e8678bbcaaeb5f2c5dc5431aeae5f443c49740a5f72fd4b2395dea58f3094a9a8bf525f62e625b8d5ff155a27a42fb8b7117cd49fe69d8be6a4db1cbc26795aca3af310c397963aa38f2fac7238c34a2bb2f4c8a3cdeb179944f660490cd17c943c6a188bd89fdb5b94bad4eb78f164a9a74ec40d1d393ace91a8a87221654245da91f51a362e0a5accb5918493a1e46b8675246a2a1c8859509173a2ed48fa913d17052d66b29923515f62cfc5bd8c43176654d45e5872f073a41a2543d10b17a1233e6fa8bff0f2e2eaa353d5352cb506e605281b901363a5446786250d4a18840cb803319025c1229fcbaf17ba30fc5e38bf1228e5eaa04dc0a50372026c29f890511da23a475b8d448a7f06e4052809b116637f43d687b50f661e0c29f9583108e442c5e98b9d179e2f5c5e685010db2174c18e926d150e21e229fc8c311da3844967409b814a06e45ac809b120a23b447492c705be332c7c28445107206640ce86a70e5215bc29f85f0999723b46658d22813702944598b59037202943c18eb30f7e1eec91a8fed013643c45ec409b91b21a0c743809a9fdb304c61f872f2bed3ace5ac81b9014a55d43dc8eb324fe50f48eb414597da2f645e18c0f18662e44228915c8137211c8e38fed2c06051426785d301363bdc5e94e8790d63a1c48390b90fe658d4ae68fecac072b9c5b38bfd100e306aae6c72f028a133c73795cd18353fb67f68c08a4ff21ac885927f17a63d645eb55f79842549ca94949eab5b445430a4eb396b206e405295750f722f7461f8bc7175e554c397834713ce29744d98eb3162a1fcc7438bf0aaeb02940dc87c51f27240c7c954fd899e3d825acc1b9014a55ac5ac96032a592d6605281b90c261e0c5ee8c3f16b21cbc3df960329fa300aab5c90511da23a4afb92ceaa5b450c5e98ddf17ad53f6309834d18265ca4aa98c21146614dcaa896352a4e24149c15309920a3e4a8e3cbe71bbe2faa5acc0a50372184c3c187c516b2471c98393091166475a984c9050cde23b4a6792cea60f241c6b251c7a1ba2f74b1a88b3238d4a0e5e98bd71eb22f6a5acc0a50372184cb019383287a24145ac91d7a3ae4fec5e651d7a3ae4fec5f551d7a1be2f9c8c4845b20752d665ee8c3f0e5e4c22309c903290d13c618e949284131ed471341b9ac0602940dc87b51df62d6410484f129b255aa278c0a503721ed45ac82092bce2d6405281b90f6a1ecc10484f10c262ca4552d583108e2a947138e73958e2f32309c7830c26475c7138bcf108e39ca8ebd60f17692ca648986731c352b3639b85368c27184c5e34aa5ad1e2ed2309cbdd1842))))) (q (q (q (ReplayFast.packedGroup 6 0x270c339935f10db0f5446b43eba46a21b43528ff529e23a1c1f58bcd17ca2e145f18bb72c0a041c1cf8e449d0f243c33988d707aa01640a681f116e320dc3b095e90d410fae3ce83ea92ff1144743486d902a0c6c7eb87610ec613b45828c908f3b56cc1d28b8087d748d41f58bd1176a4fe45c143ebac0a0fac22785f70dae289c4e08d81251238145e246d797022b0c5838b4317261e740c643eb95b62d6c58f8bbb2d6e2e2408383ea83bb3acc4368ed903ba2f445eb8d2f17a62f3c5ee86d91d9d07760dc86d71db209cc0ee917912870f2ca2941dd84e621b436b8ed912862dc44bf83cd03b93b660dc827310da1b5cb588e85902a1d843b195e9047a08d4a214b0381c20dda36bcb0310da1b5c91a89431d0a2b9c5958b6718362fac5e08c370bee11441cd8d61292a0632742d27f1db2331e8a18c20960721b413981b90a591b5e5eb8d2f17a657fc36c8aad1ace2a5a296ca4f22165ac418dc8150ec21d8caf48239045e510a0eec1b903ba30845f384071606514c5d241dd8d8207745f88ad316a62c5c5f185011d9e174c3c7834d0dae1b6c18d8a55155a1c4446e926924ca077c40590b0863717dc5148d671d3e27a473e863b0e721cec0578cc7124a1dfc4258c7083bb17dc3608d51155a2abc5588a2913863cec7838a591b6a22fc25e87670ec208ec3f996a92f5614042e9878f280614b47a8887b0e2246dc18d81dc9c1757a46ddd6a7087a1fba436ca4f037209cc43689871c160f34a2986a502ae36ec5f58ba9080e3e649578f789b7749fc3608dba9c17261c4bf8b7118362fac2fb840708b60d3451392311382270c39b8d3d186a5d849f44b718d8249fcaba8d50930f250c5e8486d949e442c436891d1ff2250c4bf92351c161b04aff8b71155a2acc4558a29127238ac8d9486d84e606e488586810cea0f540298ff92d62205433d8f490ec6145c11c854d111222743f5886d27fd1e7639b89e88d03250c4bf879d0d02382a3cec6c1130e2dc440a88ab0ec212f43ce4e0bac0a2b9c5958b6717d658a45e049878d822dc439b965892ff2e3c5c290cd1715250e89e8c0c8f3b3d1caff4273916609cc6218c1717c225fc38081b90d0630944c389130f3a301c3c489432c151e764898c430e5e2f84940866f189a235c3c28399078e0f447428bcb0f3a2ecc4d99112930f09cc60b8be112fe06e4ac48c251886243c7c88c0712870d34381c5f70e5e3bba139c8b304e50fae1a6839b128509ce1f58273289230fa29ec9130ce643ba139c72f12fe09cc48983eb037214f438188d707a6512497f47038e5e19cc77f453d92fe09cc48983eb037219bc46b83c707a23baa139c27307d656dc9bf427387d655cc3978703130e0fac4eb8e0b17e214f46018407069a133c3c48273222d3bfe4eb92fe8e071c0c4bf83eb03723bfc7ce91cd8d421a9470a94f10cde014c7f487210a9d3bfe381897f0cde0fac0dc88d707aa0f347754e9d9386289a743c407068e4ef2513c34d074a289a705c9d72aa51c0e1f594c70e5e382c397898707d61c0c1e58efe9c17261c1f591d70e05366e70a8545097216e428b47038bee48d44f48aad0e0620145f88b9527f22f1a4c3c3eb2d55196627b85c70a890fae4bf81b9121e382c1cc83eb130e4a041e383d107a622cc91a865917b230745e18b9117fe041c2068e448cb348d432c9509176a2e745c18ae9179d1966397865917f22ef474e8ba48cb31cbc6fa85f713ce288c8e68a5d136627e45198a6b0cb25db468291b7251e33ec7439223174248dc5dc4987916625fc70583eb0732261c5ec9509179a1cbc6cd8673079a0f548f58bb5246a2e74aee8bce9b372f345e98b831b362f3c7c8c66f23d5366e267850108e238dc5ce8a330796344c6a98bb4930f25fc70583eb0732261c5758b2f16d62fb4227834d1b360f341ea8bc317563de4704c9c30319366e1cc8c1d0bee366c5c881071962271c50e863b0a0247ac5ff4d9b8cde19cc5ff8b910a023e424c3c97f1c160fac3978e091b362f9c20393c1079a0f548f5898717f14f061a68be7089e101c5918b5f15be243c5c591eb17f2133c3c493bd1dc22ef41e58ba49b371cbc1f5890f037217dc6cd83cd07aa48d451189c114d647ac74396a89b370e6448781b923d6366cb2351eb921e47aa704c97f1c160fac4878701037219bc339964727822b7c5af8b2317ce38242038789069a113cb4793bd07962ef29e0c90f0cde19ccb2383991b37116c1a686598bee1cbc9df43eb921e303c1f59281078e0f441e9923517ee37d46fd8fc487d722cc5e88659121e1c041f58d9b23d717b439143eb981e2f441e683d507d51966380866f0cb219cc6cdc6831b35382e4bf890f0372235c33786590ce6015c7058bd117b22e0c5e99509179e1cbc280878923d62f3438f8b9d020e094496b51eb921e235c3378bcf0cb22f4c3398b8300ae1e24280872f020e38dc23892d714662e741248d7b2b420a22706c5f715d30ed45744e0b9c163832534c33905160a341079459048a127c16e8a689c1706e44bf890f11ae19cc33780570e3e1c049e08c0f1c162e445ff8bab0bee116c28091eaa78306e44bf890f11ae19cc33780570e3e19643808df5278258ecb23968f2cb648d47eb97dcad1f3824be38ba48e3f0ce4145828d041e09741848307114e1c7c24e565b8e5e) (ReplayFast.packedGroup 6 0x4e2e932938a994f0d1465353db88724f6aad0c7892e1555d63c895bca93717e4a4d40bf869602faab6c86b2c6953fe48494869c2324349918e111a45487e1c8810b021253fa55cc78b15714316862921e8b4f00a42d34423873e108a382c09f0e094de68629378900f1e6c403543b9b6a50ea6fdc7891bf53ba656d8ee894d32454534502fa05e01d2257c03f095d55ae456964aa9f701bc9bb4d4f876a353a2d5c78b0b553b2638d8ec89bab375429e432381420c8a66ac3af19a92cd62328b34a96f0704ad554b5803653ea965c7e525954a064889280a89f0944a274c9b8562326a560c797158112a61ab84a8a30b1c748c250e788ca439a127c78b049d512603996ee81e701cc07952278d5a489aa10c347284102fe2fe80be91070ccc4415435868e59ca9c3c2df270d48ee2f6923a95e32434578479d88da1e72a09c57d2ed54f061ab95baa767025ca1a53458afa4d129acc4b726b14dfe1a386c125da3b4a082ccfb16ee2cec57b8217043a088c1128bb1192e38cc19c8c931e2a140c5cb877d0eee18ec08294129e2b0f3c78a535f8bee38ac38487110db6077a999c09f014211f2867c81d0ec51c160ea8705219d4c2636d92ff83aa1c2a95ec84918e14abe0d28164a53f115c999528397e65464852485590aa0954aaa4479864211e27a4c8151e91490605896caa3672ab491a89e89f2737345c741b983724c244598f929c1720743b08e0b0ec53e4e0dc91b3287a3e4c7add24122862f5c5e98bcd108e3d6a93fd52721491d6e40e875b0ec5490661b8bdd184243345f84d9b8cea1a8487a8d9aa46f2f045c08107215d48aeaa98c21172a549c7444a2798122f945138b88a44b164441c51d7847a1d8a2dcc5b90a9946ce8eb81b91f2622cc48291b2a3af06e48eb956b11da23a416f8ccb2f31475e7c988b32367598c9418bdca22f1fd4737511392063702858c8a9205217ba7c9cf9303713f961b391871365330e7f28c08837322cc0dc444f99861dfa018cd5100624892204c4090f2e1e3c5d7440998061e445d042739c8a08ec1468289065a09720eec2971c9106e613981b903ba10241e3844f122614f446b866f2162525c35095e90b221d82858c37701ea1a927d9cbd118122e24be68bf717465c440838501276208844e288ab2d89113e2278fb3089e1b3a72ac6031ca9391611a93908d9f42c4ab3444f83ba577c204c1dd04e606e43419235089e1c0429e8e4517c22bec5bd8c17184a2f2c5cc839f020e594c8758ca7138210242058d131c5a5a542c386ce9c8b444c7228fb3998e2f4a722d113037214f448992350d0644f42fb9117159e2d3c5898bb517ba2e0c423839f020e059c5e7866f11ae0f445ce879104a2290c4e089c5138e344c69e8cc1143a38b457294051f663a2447c86c92c31059e083839f108e17dc3c78ddd0a02391429b86e91c6e107420f87390e7628cc51d81671a26500c7195117aada06e429e913d246a10348a19116a27b304cbe68d74a22f44f45ca5113837214f491a9179222e30245e98bbd1716116c20680d7073e0d9c4d989cb222545e629e881506363d243b0866f0bda4b047a894b4a22f06e429e9235222e2d3c5e88b132a122ed45ed8b832512035c1cf810712d62704519813102064774521863b26723dc41288501296d44f622d8ca6a22f06e429e891321de17dc91a9117178a2e0422d9289020e270451983910c760e6428088d70cde2ee288bc40d0bee06e429e845b194e2e4c39b88b113a2444e8cc955a994f035c1cf8ca6a1df48d456d8b5b163e2eecbe68c11204a2e242068951073e27046c089cd2512476c67997590c02240410082950dce1ba4639444f889e55a42278cc7089e42c67eb9143186d3f5e36c969f1cf13e7633a93b2889f077413981b9089e346e91a88150ec21d8c10b831b1dd63d448858b8317a234bca848bb5073e346a7a8c91122d60ce429a88a89dd719d4a11444f889e2f5c5e98f5517b5113e0dc827303ba244422783d3284619d4759833922153ace35086a52bd237c43b09119106e229c813830b10d1113e88583eb92220ce41e886a10d4a37c47e18f6d093e1d840cc883683bb09cc0dc81dd07d62f8460b8c2517ea17dc2278eb32b7e3bda759cbf5184a243c7c88ed9180e2e644a184711765113e1f5958903ba243c1f58bcb184a305c13981b91f22113c18dc31b1d0d113e5fa839b17c210142fb8c49089e1cdc5cc96d91d3b19cc43643eb84e607741f58e9d1d663b3e5e693fb17b93ace13981dd07d63a7476781b904e607741f58e9d1d66250c1a6845b1dee2104423922b13825eaa74ec1b9121e3e447428ed91286576c4a1845b1d3a2f945f38b8517c64a7c5cf4e9d92863dbc7a389c32d823dbc7758e9d1e8f114420389df155a11d49f488f9061e1fcc95e4eeb97262e1cb748b7e9db319cc1e688d687d70fac91a8ed9159e2d3c5899509179a2ed422a8eea9db33b3c76c90df18413bfe3b1821700d53b6676c90df178d3b6676c85f7246a114486f8af3166e2dcc7754eef95862c1c5a18eeb873606344e189e9234e4d9a76cd14318253b3e8c48c7c9d6758d477b43eb83ba0fac1394e87902a1d843b195e92481113e1a38e05136626dc4f387372c865cca1f5c1b91f22243c1f5923518122f4c56f8b5f16462f9c5de9605089e4ef41cd818d1716)) (q (ReplayFast.packedGroup 6 0x235a915c1f50ce64eba7a3c6d11e8e2414474922b0e6e4afc40e8ddd18894afe3978ddd187d48ae2e491a79b8243727a3c6d106ae1cbc39b8f472d764516ae387ad0636590c47d4f478da21bbc37896bb0cde1cdc1ab890f0f72235c7a38279102a42945f742798cde243c3dc88d70bda1b3c454876300320b5413c823e9e8f0e6439788ad18862fb47a389c321df469c98d4f03902a1b3a436c7bb10d9257604d81450dde1bc436890ef17a65424a20895d17a22f4c1ab8f03179e140491a949e9e0740148d9495d97a20d5c341895d120a23a447682df088a06748a28bcf2aa228dc660922b17ba211c781522b8fe62f442e4881717b2447c93c5145920a444c8d9495d979a0b8c5a78acf16262f848a28bcf0a025544a4f91c914660d241a58d13280623ec7ec845912b231c450789250aba13044ae5145a28a46ce6ee8bdca28b2f345f083570d9e1fcc8d98c7887af0f5c46b51138cde4afa877ccf70135402eadf9654a00b36f43dc8fd6a00717dc5088f67143a14048b88fe9820e2e1a7ebc66f0bda45ac7bdc055275136f629e81f507a619cc67d8f7a930f274460b913d1812261c60787ad22f214f487749878e82261c6de853d03ea0f4c3398f7b8f7601649d74dbd8e82015c7d98d1b8f7629a61e88a6922d5261e19887b90cde3ec48b5886122891b3e48787b90bda36f2257cbed1c0a2e420aec32f02b9051604d84af0da20d5c3978737028a37b43678bd917b623dc4238bdd0f5a346a367c72f028a261c3689103028a1cbc4c386ce949f3f5c87d498786ae261c3dc8a4e930f37fc3688357130e1eb4527c4c52215261e62182771d16103480288e090133a5c4a846819892103412344c592220f4419c90330dfa072c8054145949e1b440a284c48a5b10f43f54145828a1b4422d8d8d21f5051639781450b92444c86e414586ae261c88587bb028a32ac2968c43286230ca0a2c357028a1a044044ded9bfa50f486e4ccb914e3dec45044af81361b444bb8ded220637b4ab38fe91bda1b4466584af287a5ad2257c6d106ae442c65584ae99970d1c2fb8ccb287a288c519922b2ada23da665d51d199643ea7f4cded0da23cd66ee8c129bdb37fc3688cf717a654245e88d2f1cfe2e0c67d8a972c8a28ca257c347095e56e46034cfb87a619d49884cf78da24182665c5f726fd274600b801b13a12c5658a8d351ef132ae33a80530f7e424437e81c9037e3fa2578c0170036006454949d180322a7a4bbd39b0135202697d8c3a8b93240c67e45398b2a17ca262d0a517cd12be1a385f726fe32ac7b3415d8f762282080c6010a063d9a04dc1b9013612bc26281012d921cbc6208737188e30541ab8915102a05744dd8d211012308c5cb93b71aa505766238c41102a24545ef8af1189e10341a38c1506ae20245cb80d722c20d9c1b58bb10732085c19c8765051a22a429c80568203131425781b90202310470881b917be0d1c6118c150bee313c20689e7116227a455389b313a205744bb88df0fe617224f5c33304723c524bbc3572b2505760dc8c1517be0d1c61185f713ce26cc512840d0202310426284af01360d5c48a815d102a25dc06b8d5319ee0daa4bbcb97101337b418d45c997be10341a38b3b16ee2bdc1ab868311be584ca0291c92eb61b2486c922308be0b2415f89771e6905760dc8c1517be0d1c61185f713ce2a9c59d8b7715ee311c20688df280a40e48e4880310024362080c4c5095e06e45ef809b02022434665410594f62632080c741068e308c60a85f716762ddc57b8c4f081a279c458898d1446297455389c913a23304519810118963154402976d101223943658c972cba33ec9118109072e0954aad815d18e1040660a8c230bee288c519898d1982279c4b489b3144a24543818c051bda17b45cb80d722c2354c716836706d62ec426886cb0732085c3a5810506721ca4080828d039e012409644c58372026c1ab84c50b921cbc39b8c41188e433c8d78f852f45172625784c503722fcc5ef85c918825d9c4f545c9895e13140dc8bdf17e6308c60a809b0b925d2c62545c9880a0d1c2fb89090e06279c60289b30bda38143918671172d13160dc85c9189e13145f94b6d89ce01d2262c1b90e6e311c39d87390e5e2f7c26289eba1be312a2d0c5ad0b4221da262c1b918822f7c6118c150bee2cec5bb8af7102a4724a818a29136e2db426280d90d96185a262c405068e27ac3648ef7239e429442e86e909892db640a81b917be026c2579503136e30545bb8af7167625fc5cb8f49068e0d5c15b8b6d29762ec428b831b0ce217b480149eb9c66251c649899301a20d9c1b583af045117260dc8bf30372313c0dc8bdf080a305461185f7068e279c55388df0fe627a4228975b2a8112be0dc8c1517be308c04d86832b7a1cbc39b8c41188e4ef423681ad11b22074ad5876109ce55320d6cc3916762ddc57b8c4f0d82103439d87390e5e17dc4708aad154e2ac45148d671396296445f95bb239e324c494892512fa27ac4bc935f0b0212bc26a863b0b9206b4911955aab7b06e460a8bdf19d24ef26cfc5e91b3d56ee06c86c30c2d33a6add95191bb92026404822519d156ee61c8c230bee4dfc6278dff189556ae6278e0b18814ef60dc9283a5062f7a2d3c5f90b4d4dc63c493709f2b1e2c7ca4945882e4ef242cc8591289) (ReplayFast.packedGroup 6 0x10bcae38c9c9be722dc04d80b927e60c44158822d046237cc647859119ba571e82f9376ab7b0ac400e8431273e54c41ff817119025bd4b0e8df2862322dc04d80b9205e56f4188837506f60f3407a83ff07f60abcaddd42d08d10c469c9842d0ad256ecaf68179199e1aac18890e2ab7b22dc04d95bd04824e9c16e82db2c3a0fe2adec8b7013608dcadd95ed02f2333c9bb83110dfa438c6c585692725333e667883eab7715c4add883f0b2e19ec82290750df956ee2b89702a05f10c49c1902f118e0dd2817d02f04820b74b0e9490a05f08dc6d78823205d55de4148fa2aad301c4037883a957b2af45f15567846a574a9f9c8b7013602e4ab393f30f5a56c4ab48021046a3384038842f02e2323c1fd82ab08d202542ba9576aad356c4ab495aaab6301bc11e8ce0ab574e4c03a81712be555a641487610b1e55a29f9d5672b564fcc5f555ab8db25702ab6d6351cf1559e45b809b0172559c3d694bb102a4c7c3b182352ada5e249c983f708d2362c65a808caadb15a4ab4c4e127a22a746f58a98aacf02e445b809b25e3453cbc4927d889a56028c6c3cd2009453e40f9772a00b4e4c9ca8377047a03ac03a4ff78f663fda77fc81d1b5d1dbe3b480330ec502e63b78bbd17ce02e48029661184a387420b8aad136e2b1cbe1884718421eb477f50058ede02e45f388b7013611548029039183d401640e91af094e49f4a3b4a878f1e4bc23b7c0b9116e026cab4876f1082211c8a78851186e30d440a8f490ec64c7c3f487eb1c720b3c0bb900529f238046c581c92c451dbe45b809b017255a4ab38a871bd62fd45db8b5315a621042fb87410db221744289189231a2fbc40a8f4929764c7c3f487eb1d36029c25e8a330346401445f8637015a28943b78e4d0692279aab3c8410b9258d440e95670fd21facaf482a905623282ab4cac72cdd559e40e87b30ec2139ca825541a5660ad2a84c8ad263552ee3d68fd2a86305c420050ef868a0e6c8778d029dff205477f40b9a8622f9c05c8beb231239e293ec56924fa52ea6cdc7bf1b3552ee9e88aa0a86302e49f9c4552b014f0e9e18ceaa77b0d1422a839b243d4ed601f803b007a4b5a9cecbc3273a2f2a83cd5b71cf141a62b89724817322dc04d80b91d0b240c9c24abf9bca2f9a05cc0b90e0b2ef45e08deb176d02e605c8c430e5e41a205cce850e0a2b7c5af8b232cc2306c5f38c1d1c3a1cbc5568a2913862afc1a284550736340c7f7839111f235ac05c90b48e0b3a142fb870517da30cca87827720f238745c88aad156228a46b38a59117e3a2c31b8709097a1ee433a86588e0b17dc435872f0e0a2b9c5958b671a062faa9cdc8fb11ee11349bfc841211d340e1a2845507364fca382c6c10e0a2c5c5a9876b9cf2363436c8e930bee47243978345269e27a44f3876b08c2295452e97928e0b1b6436085f71c3a2ab45588a291ace340c52c8db5239e4a7c38487050e154d7ebe28c0c9dbf15bc76f94c8a0d3309460b8bf515f62cfc5bd953508aa0e6c1a29068a57f029c71c92839bd652e2802c57105620232742cc09150f2a1c6064db98cde1ecc46b471783721bc437783c712261eb48d988d71d0a1c5c3898db90662127418588a69b7321a42358db8a007531c60e4f03866221848c2849f292e05d451a4d1b82160424639480783721b444038f031bda2eec5de81b90dde1bc43688dbd200a346c91a8bc50e6e400a403c1b917762ef45a58acb1bda244c37886d10e021a0c5e19283178e46fc4eb880717962ee4a1e866f25f656c2941d79517762ef42fb8dbd1cae2e0291cd73111f546ce3dc9179921e19bc2f688d727124ea28b2c3cb0f6a514a878d67f17d9026e04d8bdf2a32418274dc6c11a2634f49da88be9d230f0ca294cc78f6e514a527c23b1c8a0bee146828905f6097204dc09b228a55a2281d49706ea08f4a6e409b813637b42818e910e5e06e4368914517a62f5c74d8bd88a073a4428195690a06331c0dc85030da2293a281d30703721b448a28bd317ae140c74dc911078e1eb446b8f551cf223ec5ed8841089a20547428db90a6a1d82281cbd317a22f5ca8491c9169e2b3c58986d117b243c43dc8cfb1cf23e342628b8310ba254c5ce81071d1209443c592d71466140c74d4db98f5a24441e3889f105236e441b514599ee06e285dccfb1731402ebe688fa9e8f3a7cb8f4e9183721b445da8e911e0737745e34e91a2161eec2624deda73606e2674cde517d52c06aba8b9e92ef1b44720495d9a2634f45118e91258d0c6e3f988a0835b1b44852409b8136051460a8bdf035a1bc43779737014a25dc18d872f0e6e310462386812286312a340c9150662205443088a08637029461186f10dde5cdc36891650bee42ec5199551180a0cc47d8884126a106b60a28bdf1846305404d86830d021cbc39b8c41188e0c6c23681ad103a37fc1888b0121c51a060a28bdf182a33a418dd283028b026c3688357028a1bc4377895d06365104397873717b22f6c34091b31a371eb48bc468197b22f6c1ab86812365261e48290fe8d033c0c8a2431b8dde1bc43688f471bda22b41ab872f0e6e261c9af831b257e402c2068e270f6a14f46ee923886370d5c6de8d1b0f5a0c6c3404d1b80ae0d5c6218c1d17fe2e442069551146636048b08d1b17554d7e489866f200a389c97dc3d10f7e))) (q (q (ReplayFast.packedGroup 6 0xddc1fb891121ce41346ff813d084630cc61d872f0d4e345461a83ff10a21fec07a9279153333ec5fe46a7827a30cc45b809b0bee02e418d904d07ee4afc54c86a7048237d45fe80732a25108e18d80b9116e026c21283f71222439c826813d08462bec68ad04b274d108e212904d084632ae9d38afbac060fe2353c3c7084a0ddc8268cfb01ea0ffc26293a68a771cbc23cc7891b450c6e35380b907ee37fc09e88b701360f849af90dd0bee0c6c5e08ae716ce30cc61a8c3b10a21fec1a292792512263445889e717fa27045198a7b137a289467d8cd92d9a2e3c2be839f020e3a24a0f8cb11dea477431d841d25350c6e18d84790d8221ac36c8e930a7633ec57d8e7910a23bfa262c91106721eec1e884c51dbe4ddc352807300de206c2138177263e22a424f80690bde4ffc0fc44798d82244423c86d906721eec73d8ebe8d4f0fdc09e80b91bfe22dc04d86a715b62d6c58f894f181a2eec6078c1717461cbc3c5839d0db20d146558cfb190627044e289c31af633047c78b5d1d4a3fbc7ca4cab868a303436c839d0f161cbc58f8b5b15b62fdc08085011b6658e4a1c8ee914d63a7c2318d7b1f1e2d747ca8e788d4f0fdc09e80b91bfe21ac23688b7013617dc3538bc1165630cc61d872f068a288c4f38999138229ac52e8a991752553c111878b073a093c5ae826b071e5c4c231832295331eec2628cb50cf62a649bb82b10456206ca2446a787ee04f405c8dff116e026c1f0831b084611e436c86c11d262444435853b0f721a9a57dcb4b161e48dc3b5ca331ace344c69e943a8d4f1b0473c88411d7e0cdca7c80712c065e7229dc6c116362ee45ab876a88f31b045758b2f16d62f0c5d583450db20e748e48e7f1cf23e345c8885d12a633ec745853b1476272496e442392220ce43dd84c526ee01cc40d84272f0e2284226884120750c6e2fb89111796310c57d95350e5e108c67d8c070d4e133c3c48a332a764f5c6bd83390f76210418d874e87ef04f405c8479260e5aac88883c7116e026c21283770192413410b835708da0f841fb86c11cfa28945158d131452379c6598a53155a41e476888dd101e549c55686c111c223748b896a306fe3e3ca3043f7817211e4983813d2d560f1c45b809b084a0ddc8268c432a6a3134adf87851a2a366c1fb93a719560fe26cdc0f518fe32ae226890088472dec2118b9888f304f423c8cab2ada4442655c0b9116e498c04d4479827a02e4a1e91112d5654743608ddf187e2f1c5b98b370ed5108e1a285f71d1228cc51d8d8112e6108a1fbccab1b3504f605c88b7013604f48268425078e08d411e84790f5a244487383f72be656ac0bc88291c261d8444f84e1012221a21fbc7ad11ae08f411a8f49297620541fb9501113e210473c8a9920e638e223cc0b91bfa22dc04d813d1f56413411a823d078e10941bb84792be605e4759956d15ce2cac5b38c37209230d45d48a990fee1e44ad784a11fb20d441a789290dd224ec9fa89529d6754d4aaf4479884a453cbc38865089a119c23284791b1a38e223cc56f0d5104f605c84791bfa22dc04d927d07d64d7c3d685f7027a2f0461a8ba92a9e0d14944839d138229ac5219735020e1e5c5c78eeb17f904f685d87ad027a33ec2fb8e9b14661b647aa96d0827b17dc74d8a330db2388409e43eb817224443d6833907a213141f58eeb1d6542ee2fb8bcb2a6a31241a28737142228743538e89217549f63d68f492976205498f87631ea23a1c582957709ba51ec9f1929d1c7249f454c529d902a1d8c5828e7b0fd549f623394549ea324443d683391ea244644544eff9cfe2e4a23cc47926be02e46fe84792ada2f045738b2b16ce30dc61a8c3b0fee1cdc2fb834520723f644f4920508c611843738aad0d921b2ca0449e3a29e51ec93e978688f302e4ac0844d116e026c1cbd14f2f390c460b892de81730c44b83831117ce306c6048b2316be2b7c05c88b701363bfcb308c25253a30743978397174a1e2cbd28ac707465ebc42d885d08aa3fbc6f28c712f06325c55981db0836278a1cbc455183a1cbc6048c1b16462d7c56f825f08f250746f28aad0dbe1b744e188f910ba254c4b392c508aa22bc2fe945f072e4c6c1d2810ca58b28a44f4861506a20d3c962447993ae203c408845511f235ac7f78de510ba5e0c63880851566325c4d8893903b6106c23c529d862222dc04d80b917ce1154ac087ad1e9252ec40a92bf2b8e56c43b1902fa9720fdc8398aa087ef13841fb97889dff184c77f902f1dfe184cade43118622471c36c8f5525394fce36c929ca66f37ac5fa52d186a224a26f9d1110db23902188c8b7013602e41888df3257f0ac4ae394f710be00640bb83ff266e4e4a6f9c0b906224fcc45b809b2b8e4b4495f81792be23274a6495db1be632daaedd3950ad24f426f4c5f71bd1574e5638bf4a5a322dc04d80b90622571c1e5824b257e57c483992d1272a20642b4960ca0e705e4a64907306e6362c9bb507382f2031c8398cb4a993038408780c6a57f22dc04d80b90622571ca6492beab8f218415794f6a99315c405c8311116e026c822801b08d253240389788a57f023c048808d257d37ce0bc939306de15a406390730d5532769d3824105b64f8a188d3f3116e026c05c8311056237cc10a8c9d04b60c1c1848fa0993b22dc04d92d1085a) (ReplayFast.packedGroup 6 0x43da36bd1d30dae37945f246d78dae2ef4a628b8a8daf1b5c5c28931176d1b5e2fb845526961b5a8e9cbf508aa573a72dc90f1cb60572835c815263d412e166906a9f671ca4b7686a4953b2a740624f31996a0aac1508b71ae76023a217d393085e17ac99f4b3d814e52e457889d126d2474c9034a9d8f5a1a940b88b7093a70cbc3d6883700ea057411c8ef9050d201e0538f83297227449b493f924290ca64e8801b002e0064a5c8af1240e2a542fb85010f2e4ba2062c0b9116e03140a28ded05020ca48a293070e8f2f645ee89d717c10ca605c88b7028a37b414083c7122606e437886ef0da248ac02b8933149e10247d983290e8e30843fe8c1e8e8f17dc6ee952e86530ca43a3880705fa55fc24f81f325bd201e24c849703e60bfc17c92df0fd51d1e2358867167a125a194d497086e15a440f94428503201c5da413d865234aa062c0b9018a1bbc3788a9d1226145436887010d0636ac09e94b52d561194873904b200617dc14091151d1228cc6bd8d131b023cc46a9834501ae24c41cf84bd14460da4201874713a60abc5868fd527c629fa140c9130a7a0f4c0fa8673275e1f14140849c827b0314368813d2d6548ae29e83d303ea19cc9d787b500b146ae6ee91aa99430f4c915413d81722a74489914f28f604f482683c71f56439c11e94a906ee01d40cd849e827b2a74062914f28f602e437886ef027a5e74af4869f08ca0ffc00c82a9194142ee48983d32f713e6e2018ee899e30aa496f87ee993724141f54a9d92ee03120b3c90528e5031634180b90e0240ec67896ab2096326c54e83e1196a1a94350817702e22ca407a80c50812059c2129632818b1a0c05c87012d56412c48983d1018a10941bb40c580ae5aac43183e10d06059c3c180c528f601d459a83330ad60a3411595ec818b01cc2b08d15296a119415580c482cf400c88a85f72c6a4374ac68f9b21764ed45ff8aeb16d630fc1a2816699e302e454e891319e148de2269636a3bf015c1464cf18d4a1a840b895e923ba232467851dda0e61d842c88074a31f0f4c0fa8673029d42eeaac8bb917022ef453885012605326e05c903b21761a940bb8c9aa2e30d14a0f5115972a275c5c850bb81722a74489914f0cf613b4188856f0be21ca439181f3119241cc03a43118cf632d4b4383110d452a7605c903b0e021a0c7008a9d2d56412c64d8f27a11a58da64dccb50d425b749bb90bb0032326c9c682db2e792a7665a80b92076380454e86a1222a45c401082351e4e337a8b8c5512e1258dcb1a94512b321cdc3fb87d914f229ec74f8aaf2e8d445605c903b1c022a74b3495ef2e763c9c8394a9d953a11a4abf90ed90424dda54ed14f196a5e1cbc4867b153a09fc0b892df2e5a47f254ec02327f62a72846d45108aa423285dc67b2bd942364eb8beca0f306ac23b4ca18fca3282839c76705ba1d82834c1772a19412e621916d2c1541268248177196a09fc046504981260254834503b920a23b44748dab086a51dc2ca8cc90e521c8cb70867303ed40be0bc8017018e3ba40cf93de9f2b2bbc5998b6f19313d465758b2f16d632627a4c0531e2a0a2c551820f28b20fe27a3cbcb068a2f2c5cc8ea9873e3aa277fc25d051502e645980b89b0f310c3978d869dd705c4774d1df07fd3b7e454889f05fe0cea768d7c1158d39f63cb8f388e0f0d143834dfd982e310c60384cf2a75366e3fd8bc49b0f1e246754d15848a0bea655cc43180e31243c48ceb193f375c72e4945868a25122f9c54d0a96164c2f94c9daf562f7247fd18f26a623fa527c7b50796293a353cbb7173e4a9c5f744c587360e8c5cd40fb833e03ea211cfd917dd0fde16f844a87d7327c474413dae060c4435440b9827a306c60480b9116e026c1f58c1d07ee24446ff8c2508462ef48268425078e439c1bb84c5183e34543fd83ff1db603d467d8bf8898b413495f84c5193a2a849d3824110363242211c13d183602e41fb8dff184a59841f58c1d0e5e30245918b5f15be108c60f97c30ff6512c47b8edb155a2abc36f86dd17f228a44db8a7b19f61f6c47c8b8b05de035c1cf8e2b18e24cd48da4423827a306c05c83f71bfe309443583eb183a1cbc6048b2308da22dc04d8345098a2e94111878b05360e741288ce7133229ac135941b049e3fbc42d832287ef04f41f58c1d017222dc04d9263298d0fae09e80b9116e026c1f5904d084a08d411e83f70f5a244487384232be656ac0bc8829154213843b04423847a08d47a494bb102a40ba1fbc13d017222dc04d83eb1f562e946fe8c252cc23084423879125e2307c76e8f4715590fae09e8c1b017237f46128c092cc211b445b809b177a0fdc43587ad068a108cbe183eb174a0e74353879717f233ec5c580d715f6100c47c844d07f20fec582817119c12bee87688e093c7445471546a7974a09441ce8c1f0e6e5f0c1a28b2316be5c7c7ec8a6b14e61b7c36e8d3d144626844e4941d20260e3c40088031b0e1184191826a88471eb47a494bb102a3d4498f87631d0e52e4582957708ce05dcb7543f7983637f46128b2316be2b7c61089e3183e1cdc3fb93cf1dba2ab45578aa71d3e29ec84687fd2b020bbc36f86dd12a627d41a289e728be12b46b9431ba5d6126209ec31b017222dc04d8425209a04f41fb894f195630321fbc31b01720f1c45b809b084a)) (q (ReplayFast.packedGroup 6 0x1ca428981f310fa01d238fcdd50de232820bac1752f390fce05c80f703ce51bc487853d065632d41f981191f822dc42f288a7113e0cdc41e8515ae76158470643f3865641245b885e51c02227a195c6ef0de22dc20f3c90f0f7629a474e805681ef02e448787ad0a7a015c0ae80f70bd651ec0f38eb121c9079e2f5947b106e22540f9817124b2068207bc89f105220dca3d81f302e20684394872d0932543407b90210dde40ba0aec90f07a21c7c8b540f3818a02e448781e7065603cc430830506160fe49c985eb1ffa3b42079c0b9018a243c079815d0656079c171946f0a2a113417e8303161a1e0cae383f30bd6223c9c98c8f056e31b410b8cab21ba3f2c59e970119d629745328cb31bce34845008aaf11f65c1ca8b8d6b0bee1ba4a03928f1aae46dca018c989957437460b8bb304a232aa1f9c0c50172079c19580f302ba243c28a95c729823ff41f98ee90e461ca433996ec87e74e4c1f98da8961b28d44509393191e4f8c0378fb28a2b02e435393930bd6412c36885148d4f0fec1fc817102f24e9cb7a432b83ce057406280b928de03cc1f0832b108221846fe8b3d2e023f2c47c97071f0249e2195c32b2a2a1a9a577c2af1f411a9e19586d103ce031428acfe3085f0abc21787ea898b4b647cd442fa8624072195c1e702ba031405c946f01e60f84487832b0f06145422683031bfa2c3444787eb167a5c047e59167085e1a9c4ef88110ff6203c262847b1ad62bbc59997ad17892c3622694c10fe6380459e970121ee3f2a28ac32b03ce025c28a815d018a02e40798cb52096226c2f595a5161a025c798830d04b20084747516794c23a7caa495468657079c0ae80c5017251bc07983e1121e37f4195844d05fa22843f98e01167a5c04217d0dd085e37d487bc4cf2a961a9c5568c7920d7503447c432b8172412c2f5946f121e3cc4352817100ea0cac450830d07ee3fac12c4b0da11e2c3404749d382e20fda0f3c0b9018a03cc0ae81e728de274c82585eb0bca41a42348017014e006c00c97892ba1412e4878ed09f670b74b8b41e78172079c777d06908d110be60e8bed15d62cbc5b58bc30bee340a0f3c0b9018a51bc079815d13a610bc48781e7110a3b420f3c0b9018a51bc079815d13a610bc3c181e7153a3bba7c0d59908aa5bf2777c0b91dde171c2f2909b29722bc44e892150e5e133c1a294ee9ddf02e44e9890f114a380496c83f719a20fe2768cfb30ce61c8a197d207014e006c1974cd1a02a334401080191c1b144cb874e01a9f640720f3c15d01e6031405c946f13a632d4217817703ce02e433981eb112d2cf67688be293a71b4437786f12a16005c7c19207014e006484d94b915e22744bd289d9006e28fc74995511b661b245198d3d247110beadd80b9018a243c2178ed902ba03cca378cb5153a274c23c906b1679274e51a88a127265e2441e92d905ba5bd2217c15d01e6031405c890f13a62a8465a8a9d085e210423c906b0e25363e6128c171886301c5e58bb31c1a2e625b8d369240e426ca5c8af113a2383490a49d382ba031405c80f3121e19cc4e98aa19c0211a24e9c9d3153b412c19d49d3996a10bc42084790e2617943914713958e029a23cc095209221a2217d4bf11421794352817702e2481c053801b0032426c90a901d0f160cbe66a8a9482bb031405c890f0f763a7402b842f0da21bbc3788aa1065e05741e588d705161c4c18488a682bb031405c946f121e1eec74e842f0da21bbc3788aa1065e015c0798479089a0934a79830302ba229c51a82870fe6171c16e807502e20ffc20189d317ca305c5dd8cc316f9274e36b8a9d0bee274c5b88be30e062fb25b8c5f726963bbc5c04479a8de243c23c4a9385ba091223cc32f0f7611e40ae8a3515264ad420082af25b12a866f280a6885f02e4062890f0f763a7402b842f065e2a841e5828b051a095c11b8cb516e12a86062842f065e024c05c890f0f763a7402b80f328de2a8412694f302ba28d414382dd26ee20f2550c0c5085e02e448787bb1d3a015ca37832f0f7611e40ae8a350d4a2a4e0b8807507ee568a23cc093012e0c1477c840107f20a1c0b8972c885f02e4062890f0f763a740798d8f0796380465a8f81046e08b4b9d8a7f15422a7c549842f0e5e17dc23c4d8f8172031448787bb1d3a51bc6c7880720d717947d94f9b87ee0fe26c7d06901712a7656f8b5f16462f9c5de89451715274e1a28b8117722f0c0838501099e1e248b346d7984a305c5e58ca717310ca665a81e7823207340f392b481e702e4062890f0f5a2a7437786f10dae0ca459e89d301e6093417e83031b3a22844158c8e81e73e6c0b880f5106e03cc03a85eb1b1e36727cdc3fb08024e4c17c8d9c93a71bc43d6890f07ae1c4c4e9824d1cb70bf445343298dae02e454e86f10dde1b4406287ad121e3b64743832913a6093417e8d9d114220dc0b886a92bd215d4010911a93a751bc4e9817119c25cb475849d388020aac35495e922351b5e05c8a9d0de21bbc06287ad28de243c74e8057149e201c1978d9d13a605c47cd80c5017251bc54e86f10dde243c3d68e9d00ae293c403906b065e1b4472d824d29e6057414587f30dad396e06280b928de2a74368890f0f5a3a7402b8a4f0de21bbc403906b065e36744e981711cb61fcc200830105161b5e1cc86d7068a) (q (ReplayFast.packedGroup 6 0x201c45388a9060a131213cc90f1f221bbc3788279106e05c4889819d07f503ee05c80c501e61ee448785ed01f63e443788311849a396c23440fb8172031433780f30f72243c46b946f0bda03dc7c886ef275203ec155c3d7028e444a07dc7b91ff209f44038861114d03ce07980fb246e02e464d831105560cbc9c9883f00de4a147d9432f8ad25b84126846906061fc2188d14f0556208464782af0fca5b8423440fb81f603cc18886a708624e4c216964f1e4e593c2b493d1211a046c368973b2bda4dfc47c431181f603cc05c80c50cde1ecc0b38311067e0fdc2f384e70a9e0cbc02a43f7a726321441d433f8ec61d8411a823d09ce56aa197d6350f66463403884e723ba40c2194c7370fb50c468a7978881f703cc05c80c50cde1efc1e588d722ca241407d844d2c6e0aac777830b05fa0c1c18182850fe208dc2b4883e855755fcb0e84690de24dda07dc0f30172031407d82ab22ca3c9a155c0b922ca03ecbc4807326ee05d6368811ba11a23ea07dc66f0f7e0f2c46b890517ea1154b1b978900e625dc9bb40f381e61134b1b80b901e603ec2268c9b2d56046480185f71c82046c0ba88f9237e462463c8345155a270c4f4872f062105d63f9957e82371b445504119ab7e23e207dc0f3089a58dc079844d01f655fc96f81711bc21a9207dc0b91dde03ce07980b9018a046407d811b1e4e0576b8a8bf4823702e4062811901f6046c15780f31f8e400cb5582ab222a42346539521178d046608d8093012e03cc06280b902ba05d4b27908d1c821b4408c963686232fb45758b2f16d643bc5e14119855e0fe465a867b011e0464840908e82eb19bc3df80531d3a0f549d48721275d057605c890520760facba7411b8172031408d80fb01e619bc0ae8175296a1bbc2f0831107f65bb43924311880658d4155908d11f10aae5fa84550dad091e2f085090ad658c20bac0fb048d057605c80c5023603ec07980f7296a1bbc2b78cb502ba57b47ea827f13a64e5a0aec0b90dde19ea08dc0f3018a02e408d815d04b6593c846963701ee52d43778cb502ea3f541588119042905d62f086ef2bda14247898fae82bb02e43df80531d3a0f5419f91cd2b36097208dc90520760fac7fc86ef0de2485400c80172136481c3c5832e81f719bc48288ed086a51dc2f392a081e702e4062866f0f66059c07980fb00aa0f5c08d809727521c6465a82aa823703ec07980b902ce03143d9811b04b60c4440386ef196a057208dc0f30172059c0ba40fb81e603143d983290126046c1fb8179018e03ec77443f78126025c1fb808f04ae08bc49143f789ba41cc4bb973a87eb31a45f34329818a02e407981670f6605d418888070dde32d419483f7045e55a41fa87671fd6139c82c807487ef3ddc19443f5aad20fda194cc7709ba0242188c167048f1bc40bb832882eb03dc40386ef02e903de378904881e702e40b380c50f6603cc83480f7012e091c155801f02f23ba49598401089601c42ba83f485570c4415583f9080204640b883f70ec5091e04b82af15de0c241238dad0621091e1238fd48623446c26e808e848f046449140f78f66059c834825b01ee1bbc65a815d2dba03da0bac56f062105760ba824706561374273875f02ba0242195ceb10ecd091e758876282eb05d43b387612ad25cb20bac4dd09ce024408c876302bb416441d4119960a50c4b9640f78036006400b80a727f6008a079c7b3017219bc0298e9d07aa03cc04993af0e3a32d408e955681e70cfc12e822f1fd64d5c14640c5817222dc062890f01e605140dc8ded05021b4437786f1078e1c5c8a28bd317a22f3ca208bd90f121cbc781911f27ad03ce05c80c501e603dc8268425078e0ddc08c817500ae03d41ff93a70f7605720bac53d21761eec02c4119921e0f1c08c8467084a41349158235047a03d4af986a92bd252ea08cc42518fe12640fa80f481ef03cc06280b928de0f8448780f7089a119c232811903ce01646fe871f16e20cac43e85e502ea217c7008513048d05d6467842f281a214460f80351725046605c890f0f5a48ac02b815d02321bbc0ba8246823304644e842478bca1bbc45384850e5104669b494b915e24854903810701ae0e7c025834504a226fa07bc0c5017251bc0798119012636f407b81e71b1e21f4123884110c2233c217d0dd0a2a11e4aa48a5d19da373cb8f4247818a03cc08c80f70172079c0498dbd28de21f46c78331121e2cf43c1842f161a1fcc1238497073220f44288c6d14d20924147830c848f1fcc201947b0b220fd418682490d421b446368247281931b628a90dd18da11e464f9548848f21441234c6d983e49e461e43f587ea1aa2586c3312af217ac5864b3d8662243c51a88a7161b51ec695871b1e620fe207bc3310172243c3d680f71b3a0c14b04487d97760d1443e4a69a1ba29a428a8a790fb643743fd8479983a2f0c2fb83f3868a14da08cc0c50172046407983f303ce016438f832b08f205d45b84a69a1ba3a7c44c8df522ce145244ccc1d17fe5b0c5d5483d913230f228ac83d17710fce05c87ad0a7a015c0ae8e8710d21bbc0bac5bd0d41046606280b928de03cc07b81e700b20fcc0ba871f065632d408c8fc116e2144c96c8cd10a2a582243ecc0917ee37ec607483d98022ffc9538ba08a2b01cc28a45138bca243c8af80332e76) (ReplayFast.packedGroup 6 0x3ac0648e630226014c1398095275207040e380c106fa0bec2a5823706e613dc25c80751b86179c2ca888707f636ec47890dd21325aac80185f71bd25afc6975239827604e41e7805301de038407581371c0603041be854b0a160472701c021045a39146bf8019023a143479b437d81821364a4b80750666380a09cc053079e04e4932867524ae48e41be843b0a2d49963db8272a4af0ce43de8f15247308ec09c8675079e378c28b87bd027548ae53686ad1861380e77f864b812e024c196828b01121252321d4971c0601d209dc3cf00a60ddc09d828b091a122c7fc864b18b104ee32183cf06f209d411683772852014c0fa81e9091e3fe409d81510c97197c45a4517a88a569a09dc0530276097404b8309146a17cc32585171f3b007c08e4643879e014c7ce814b18b2190c45a4f539af64f8410e87ff1a7a1cc47a98d0b2f020d6420f8a23128e44d489751fd8b6e170c39551eb8166063c64651d9aeba03c40388011259e234c1bb51d3878e422a8e6c6691a1d46ce07883cd0cda516c0aa4535a2321d8404b82ff0a6a227a88cc761205222a429ac5352231466e48288e8a31f22bc1a8834f0c761b6c726516986ee4e5407882dd00e9459e645861884c3105c22a8e1d031a0984559515f876211547048756a29f17fc93a514597be50845e44f27ae92451463088b9117a1e0c1cc83a107563c9a8a2c6d1288a45a288fc3c9198d3e467c88c14a0972fb45c2834d20950e961d28b969c7b006c71e511782ca5b2a88acb8322e22ed287bc8011006251a54ac01b002e006454a50bb90164c02846c6710e4542166318bf0a0ef1cc45f647c383d21f0a825cbe717de32c439892cca077287431d503182ca08041f6502fa4ca495c9c5502190965e5a7f9c25104e13f5e78a8fc7841e09727e0c3a1178d3ece0b283ec9f5f39ac6194fad859e0ad23e8c2170edd12c601f803b09622c8a3d2c7a50f4e2e823d0c7d118961e8461f47d19fe61f445d84f9b8f36312c491cc3f0f3e300a3cdc9230f3630127c8cc05099e31027bdc4072335248e3cc89229e9b318c5e64f31a8a62eba793cbaf28a62f1a787c8b90f0e3c0e6318bec9ddf3384775c23900e91b6e36d93409da343d4a684ec9903a5ce48674eb1892e1274a3d949705be06742244e8f9cd63072743ce6b181d396e72b8b9698ef31dc45c496f91da25bc4744e55981a2ff4aa88c1a827f126c09f84969c6b39ac6e68b909c3719ac8ec47a18f422eba706c3dd0929315e9e08c57179138063db948a9bfb0e841d68b809bf70f3c7d64ded846a1da26eacc4d178e10345ee4dcf917222f41d08c5a9b7b59dc1fd4ce3968a338c9a24dad8b0e16043844da9978e1e645e14d9380aa1522244c489091e4eba6c7cc07184a364c6214cef86224dda668c23d20ed32ae72a8a22993f209484241018e720402647d25109de1fb42c982f9114532163338e1a98ef1e343c98c0298db49443114335866a08dc1464c698b8e387a59ec057050d2c761198762961b525c6774abd9a8a01d447882db0ec52aee7358aba9547307c60096c317592a861e4945294d31264b3e849c92df3e5c4b749d3a59223b24e8d47b07f5249ea4788bc92471e945ff479b8f363102471cc4718821fec62741fb83f64eba43ec3af16fd07ee0fd819b0c4920f639783452872088c493480790863e9a390c72f0e311c7e07186268e3b2ab469e8d670c66422238dd2510fe11a9e5f886a717dd1c6626288af08e11c5e5c28be717c613145cf46d7802218821dfc3bf11da00449b186288d4f2fac55e8be68ad7032409845159af6174c9484513898a14044558e36898b140412883a9020e3d34a1c44af99be446c11f807309d91206a568b1c87eb0fd45f2432b86562f0a23ccc1f1c6a37a2217c731222d0fde66493d0872f11545fa433faa821002197c53d122619bc2a692fb00a90cae6078279095d0c46154881b0fd50a067158bbc84f30d145e141b989ce51da0a2c7bf07aa3c3a07dc501269d03de48787bb1d3903ce45980c5817222dc06280f3028a06e46f682810dde244c1e39307236636e48a2874681e702e406280f301ee33ec3dc8fd70dde4a0207bc0b901e6244c062866f25f603dc8268425078e439ca548db9093e0ddc9d381f501ea0ffa07bc0b901e6244c6d580c50cde03dc233846501f652d4123c6ef0bc21c8a07dc46508ce1134489866f1b721204377950b0032005c6ba802281ef02e40798913018a19bc97d926301f603dc41a82470dde1bc4a5a8279055600cc4658b3528f6166439696d31d910aae489866f25f614f47bd42798bce1c6ca3d813d1dd601d2123c0f30172244c062866f24c603ec07b883510c632d4a67947b0d4a0fe40bb8171154601d4b3a88e32bda091ca5a40f781e602e493180fb273a5aac07b82790da21bbca5a82af1b5a04741fc840108063fd48c79003126209f688a8b9884f302e406280f30cde244ca67979c81f702e40798913018a19bc97d87b30a7a01541cb80fb0dde1bc49d485e70e3651ec24d83f905f20b34b1f40fb8cde244c3d992fb299e51ec352832b07f205c426e8b0500ea59248fe40f38172031433780f3121e1ee42f6827901f645e437791ea84f30c4437881bd0e5503ee07d80b9018a19bc07987b9121e235ca3785ed04f23e4437786f127520aac3dc8ff904fa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x45e46dc8097078e4e24a5f87438b82153219ac55510a61f62180c9130cde4bea06dc3c32e85002e69e8d130bf24c6446e86150596063c2c48e33125a01944b189f115061f4c00580db06b60c0419a8a228017002c05987428fa7344c2fc86150b12288426784c110260c0406d80b30162288c3e9949a8603344c30a8589239e0c04649500f801602c4a4d91590b4a156a7f8c5971a453f5e77d94d89f7707240a94fb58f5a508a7d7d2a52c993cde33286248bdf17bc039833a9e470a541f34eff8daa30c2768ca41155a1a5434b90c50aed3a1e7438bf49d1f306c61286b118313a1ea9a8de49cc71b849064e3bab32115483b4def87fe0fe40e1824c910f11341fc8d428e3f1c7c4438c089a87116c9a94cc7a12a58441ca4b59985230c43fd8c2a95432d0460c4a4b980e133c62149e188aa2fa238fc8871f6917ce5fa86b717c9021e04381348ac30d1420285608bb72ab4520906115a62d4c35885ff0d2e1a542bbc8dd11c215fc0c294608ac345dc71d4539a8ee0fea28bcc7d1ce51366336871e89730944521449393f2379c7184489904e3bf223cc4fb09fe31ca091c34514ba299c64489a1137a290c137812306d10df65368c3118761ab460b4335a61e1cf4409430193da0d24409827b8e7e288a139c41716b1091627b8f2283832f4c5eb8bb5201e2e0a0a2c9eb16d904ee145828906660912087c0751a8a3e8a022c0c10cbe19d445a4043818219d432f866b0ce2010c1e78053008a03249328ff1039e04ec3c187bd014a22e41be8c4b182a30bc6278c41184620149d086d323f23f9a022c3cf198e010c02983cf021e073c0a580e1018219d40a284f70a2e09cc1e783390f7a4ffc0228f1500425f620a2c0c10cbe19ac33886750289043e060865f0cd619c433a83cf00a6043c27b9265028b05147478c22828b051460a8c4f187254643608de8828b3a1c45c8faf0bee05145198d130c2e1b043c38c42828b1b64906410fa23e030413981c1021e025c0a2427380860f3c07581ef1fe107061e78cc7012603040a2c65f0cd619c433a8145027e0ce428b413f879e014c7eb828a821f030432f866b0ce219d41e78053027e038400b92650c860cb408781458f7a02940a2410f8dfa0a2c77c810f0bd2228c2cb8548821f043c0a2413f80a60f3c09f80c10cea09ec0e080a5008a09cc0348d43296909ce0218053079e052c196864b06e63c520e0c0c10cbe19ac33886750382014c1e7813f0182197c33586710cea01141398144808b0f3c0298335008a01d213dc053079e04fc060865f0cd619c433a814124ca190c13d81450f7a011213dc6710cbe1bf4335867500a60294022810f9da21a82022c3cf00a60ce42f493ff0a92136402240c180860f3c02981511bde3eec6fd80c901de03840e781e90182043c13d813f09120c0423c80b9014a124a23cc47909274ea42a585f30b260cd403a43018086014c1e7815101c2043c6fd81e904f604fc24480c1039e03bc0648def008e12e4350830108f31efc0e04301808637ec02983cf02a203846f78fbb01de0304087827b03d204fc244804709721a8400d832d09ee03249d482fb051609cc11b8ef9060201d42ca85e90fda4264b558fd908f11226326850b2df109ee08780432942043c7dd827b09120ccc03a85610d41122602180531bde0f3c0a880ef017202940708fbb05163c541078045046e1424a6f807484f7025c0218dfb03d20f3c029827b0f7e3fe424484932a623bfa13dc0c1008637ec0e78053079e054407080ef019237bc0e0827b1542051213dc3cf00a60ce42f1828b1e2a15341078509008905161be8c55028907063c187b70f7a0df40a2c8b9182a30bc61193a11a5e1b4c97c410f8182010c02983cf02a203bc6f7810f212216fc2da87830f6e1ef43df80a50a8e12f445c8c4b182a313c62093a1278d04e64eb8c2c821f010c6fd81e900a60f3c0a880e11bde1bf409f94a300a60f3c0218dfb03d204fc6f78fbb021e04e209fc22d1496006209cc053079e010c0a880e101de04e43db87bd0f7e278209cc2731e6d043e37e802111661bec05282fb29be58f2060c0c10086014c1e7815101c203bc7dd81c1268e37ec0f4850900360cb4285810f0112051445a410f808637ec02983cf02a203840778fbb03824d1c0f4850900360cb4285843b027e241c45a40c180a60f3c021815101c203bc7dd81c1268e10ec6f780c12e4601d2060c4d90a96151c3de85db0a7223c2021c3cf00a604e406087b70f7e0294087942502223eec731843b0382010c2858de306ea04dc11b827b00ea125426c90410aee151a820c10f0226044406087bf014a04e47dd817d079e014c820832d060e0a0c441822d00ea010c26c85672a85410689f846b0a1a10941ff82a9056201d402184d920813eee1e780eb0b1b07bc62c4577ab4a12ec2c685b10aed32566258c95188d3d9644180749cc703043db87bf0f7a5a82087d42501821efc05287bd0f6e1e0c09c80fd079e014c08793af039e07d47dd837d117230bc61193a10da63b5c51e410f81821efc3db87bd02720f3c08781e918b203ac0e387832d2610ec24a827b2a0d34be443922b0c2d221e2fc85f718310df661c8c371e3230ca0e0c22d0876541a060c139079e014c91c8095022607a41398e63018200847b240c182720f3c91c81e918b2) (ReplayFast.packedGroup 6 0xce43de8fb08037005c6929736802f006400b801b006e008c42380410e2501ae1a39484808f3d7c3bf4041890201ac71c8913116652e400c8017003600dc0118047008207ec29e88d726d20e641e883c7240e4854083851304a22bc4521854b1382271425e8d131982354c7cf8a9f24e2426a0fdc8b300d638e44898019002e006c0208ca100d638e445994b90032005c00d8037004607ec0538a47077e3f5caf641fb916652e400c8017003607ea240c8b32972006400d801700d638e433281fb806e008c0798b65014f1b846ee406b916652e400c8017003600dcb864069945243e201bc0190036005c0238041006e2bc48e58e3900d2029c4599282806f01a400d8019002e010403588b30cba4da4336803714b603dc0fd403780d619749b4866d002e006400d88b32972120484d85010f5a01a4053845504a200dcb339439149a29cc4e49367242a319c275918c806f09443cb83a30a02006c00c8017147e276401b88ab115a1cec39b873926362a544e289c7102a26746608a1d0ec61dfc31d931d042e42b468d465d916652e403480a70cba481c238c719115611c2240c8b3297201a4053848126d2197439092068cbb01ac03480a70036006400b89431536240c8218b650bfe1b847788a4d28de19724a1c7bb00d601a4053801b0032005c51f89d9006e37ac71c890f0cca235c1e592150bdf0d148af448180d2029c45994b90902243c6f58e3883f70f540fd4481802e006400d806b0cda22cca5c874100d2029c02087890a0221b49038b21074620f490a406b8032006c00b8a9f090203cc5b285f900d629fc39787bb240e01a405385ef1536240c9c29465149917be2fc80a707461cbc267801b0032005c51f89d9006e1adc5638e190c2a49b442d880f144a28ac514835119da32cc4ce8aad1bca50e4a0386e509f62ae2240c0190036005c03480a70902243c71c8f1d0bdd120600d8019002e01ac53f8a9f090203cc5b2872f0f1201044a19215079622cc17d94b9042e4f0ca0849438036006400b806b14fe2a7c1a287031c79120600d8019002e12042f7c0f3148d120603480a70cba006400d8017240e120454d946f149a17bca7f92148bdf0d3403480a70746006c00c801700d629fc8bc8a9e8903006400d8017153e17e40358a7f240e1e8c03480a70746133c35b8615145628bc65989bd09024854111841726f9120651589ff144a33b400d8019002e01ac53f92070f462a7c26780691db24da4128941b1e0221042e394be80d7006400d8017153e146403480a70f5a03cc5b285f900d648544a1920709023e0c35b8afd29762a5439b8b710bde3b649b487191c7917be39b92070f2e1464053801b0032005c51f89d9006e17bc4208ea514d6344c69e802f14461854a0388dd069e130449490f696e3006c00c8017121e38e436a958a95fb006c0798b6500d201ac90a87ad1286029c27685930b2e01cc76f890f0cbb3c7471c44818f5a240c413876109da164c0398ede80d7006400d801701e62d9454f806b0d6e172454d406b8032006c00b8a9f01e62d942fc87ad00d62a6c481882709020d149db95ac89031cdc6e08a9480d7006400d8017153e03cc5b285f90f5a01a4053841709021cdc66f8a95042e52ec03584bd25e5120603480a70036006400b8a3f13b200dc681406980d2006c00c801700821bec903865d242a12043dc87ad15e229fc71e872f0f06094400d8019002e14046c88a71143a504452380f32c2a4da426288af1c6d1206034801b0032005c02086fb0cba48541e392071222235c45994b909022bc45b8833715fa03cc332908b1c721bf403a86d90d4215a4ac54afd95e214043cb825116ca504451b8cc11b223ce43bf909b152a210440a94bb0fd22bf4af4448180d2006c00c801700821bec32e9215116652e41e3891111ae4d1c7c18047239633ec3348e3926d22a7c24080f30e3e425c7448d279d3628ca5b8c0690036006400b80410df6197490a88b329720f1c48888d7240e1e5c2808b7114e22874a088a4701e619b433293692faa38e25b8c2511b223ce43bf909b152a210440a88a08df71eec693465d86ae006400d925701e62d9432e913f29721b845b886fb21352dc6a5c8af10032006c00b8a9f06ae01043a08b71194238e43568e92a27f197457880190036005c92b8a9f01e62d942fc920706ae010489f926514fe2ba49b483d30cc2555a932c01900361bee3d684ae8cbb495c0798b650032006c00b8a9f008e01048e58cfb1c721bec9b486ad1c9652e432e96f8a4af481c1ce80190036005c0238041116652e4128925715e21ee467d86690a9647349b484bd14fe088c3c581230fad495e1ce89110f2e1404289936907a619b446b883d0f5a426a289c251073a0d14083851324733a5c52151cb8cde472a915c45507360d1413951f9a9ce530a8e5c7b9258545e620291ca9c7b22cca5c4d25917a349463180a69a4b22e43c183990036006400b804100d231843ca8e3d1a4a296a8bbc53d122642fc1e388d69d1b3f9c7468694a0ef2084a0a50418f7e227633680531ff20f540fd809501264ea444e93ff1f8f3f1c146500d8b261ca2701c66723c5044632f80530792044c0888e03008d17be66585ef297d169e2d388f69b73100c98c4a838876209c8064853a752424439147d3916619bc3d985ed121e)) (q (ReplayFast.packedGroup 6 0x88ca75851f0fad3da668a80b70f721eec2e48e85246a3da45ff8bf917f65aa42ff872f25993da674280b70f7617244818f6917562f6460e8bed0a02469cb334f699d0a02dc3dd8f6917a62ef45f38b1517493da62e480b70f7634547428f690a021cbca1c8ba71736410e2ff80fa9ed329ac6c08f690bfe2efc54d8bd49ed329c450e8e209d3b30745e98bbd17ce01ac5d24e5397fe2ee45e78ba100d62f8a68ac903208603ca59ec8ed291a1892513ca33229d226689a8946905f025404988688e632fa42288bd488e72ea46c68ba486572eb45d09545174902de05b8e531af2240c476819d1ed210fca439385102e1fcc2e48d430656410c312866528910cae91a90dd1a8622cc06294530e3e22c4511898d139229ac65994492226233cb5488990ea21c0cb1540b79ca635e448188ed033a3da421f9487270a20bc40b85c91166350c19580c5016e444ca2440b79ca6205c4819385290e172441788ed1ed20cac45980c51af210fc6a180b71d3a512205bce53102e240c9c29487246a172441788ed1ed20cac86e88b3018a1c7c45889c9137a35e421f8d43033a100c0bf9115144e512438f80b728521e748b88b84865718943348629119a19b402b935d00423452063c0c7011902de6a1904b246a1fccb63832b222a1cc44f488b1142226344e789c9143a32cc1f38a270962455410b8201057627a44e783e9116227244ef87f3268e0e4412480b7167a0c3c44a84730e52027c36892ef12021db479f4731a3820cac3988bef1726381460851558eaa3d8c8aa5115a22a2f42825d04b1799514e5de8c09174a307475b8c1ea38347045e1544991664264480885117de30d478e8c2aa88b33ec837544188b654daa1fcdbb06f146868d08c28967b03dc59e5431a1322402a14cb81176e2efc5da8bbd1de31b84778433ba2320cec3b14a0d8b4a0a644d58a0d010a1b94a0953ad80e24eb2a10c1f5122a127aa0fc7af2aed506e451848d113d50565d687fb17555026271876896232c4419e53fd86c618629f0c1f50ce21cb29efc3c92ec523ce48688f2a7a316f49ac52dd88864b729e7c6d917794e2e08383a91d123a5c8754e9d920a3a729bfc76109c201d2087c7b32716043c221937ea78f072c37e53c3920a466c47684431a890cee29a82d506754ed619d88a2a7430394046538b9066475a9c4c6e112014dfe1e6949ca1cb2054872537d8932127c17e833ca6f30f2c1bb536b9c62303281dd03b14214da69ac85bd0fd54d8e0cc827ea6bf217c430801a947350cc822410f8f66043a424ca3911b9167e3c288490b3e21ca9abce291841291e04a8a46a6a72efc5db8f1117792d065a08b7d17d14d2e49284c7192d4d1e1a692cd21294cfe3f585bd0fdd4c260e5801aa60719b41e680ef02a14c0664097030b1e2af492852f9868a2f1a979cc03180e275c5ff446987fe0fe40e18468a5e3302c7888c08a5d721049ad52e9a6121c240b1859d26d54b767cb88ea9cd32f0460d8e69171d4b6652c8ea29d531994a59862523c6039e073808c996b0d14754467b8cf632d404652c393ae54a46c852b59fea36f2953cd6714521c7c72a8d2f2d794a76a1592919b322b82942d4e303f1004e2fc8ae10c2a500c06a80cd00254a0e15883fea4fb1ac451c8fe6a4ef41845eb4a7d922a29f2895c739225549d63b18761047a13ac03a52658ac6006a92bc6d517f948569b98aea9d072b8435b8e82a40f119c1fc4303a87e0c0c8ecc467003545e604788bd1e320eb45ca408fabfa22f2046c08d011d1e6e3cd88b8924725f40f1479b8f36248a048c3c32116525cb16408f8122023c00d51698b2e18a28afd47b08ce126a7e3c7bb0cda015c7e3828aa27f305435b8c2ea1931ca439385ed0cf942b63708c30a137488cba98c709f07243469184989ebf2e2c5d28bf918122ba460e4e5f859a0cf271ec34d17a538e607880749b831b547f782f726f100de3388053006d35be2fc92048223142c0884d5f843a002499a8365031e4322692c03b007a290a17bc8f705ee23ea68dc3cf1abd2dc63db8da096cb17fc29b4afd8bf21b847954af18dc2397a55cc3c71226235a54fcc03172a3fe45d74a9b97d249dc5d34a7f91661c7a523c09708d1108e3908903120a291c53f842301e622cc54d8c1b1e3a306254dd0991bd643ea54acc0b014e304a53fca7f1b5e20cc40e8431148e1c8435380f52be6231c4994a7f88624ff43904a5b8b2e1882526c8d11901291e3908daf0862231c8b48597147f231431049438c4218942cb88648d4f10c44768431079a0ddc07592db01e60384353837504220b3c4838a3f01260ad4640894300ea025448185671d8d28fe0be8ee908d20fea4a1c091011e023400b46a788621a9a211c9070846250c5f448d181e21892353d47f273d108e2188907120a2fac4818bf111a236bc3f988b317ce1b6421191d90cd2320435344239b5e241c31280f11902108a4a1c907120a2fac36a890712065ae2468cbed01e62f945f486ad0daa17e44a18be3147e1c242e388d1144a234e4f289d491a3185430b84bd01920ddc9c488d111a6153a51fc5f90d5a294c4ecca2113a9250e3568ea31ade32ba390c43111d91c66401841d11bd1c4e40088dc8cbb36b430a454b80965d52240cdb310b616a43bf41fba27201065bc870a806f17b43de854c8047) (ReplayFast.packedGroup 6 0x9ac0da824f09020c8a581c72f0e82112c4838c4d122630dc35883d301821b541a283570f7e22cc61085ff1c5227a4830844d148255cc7a4848d13a929b6128839d0f164a62087c4251b8a439ca54849e8183112c4598c210dc217fc5e3868308da047c59b80c10f66043c8e6853d189a304c5368e09186e062674d80410216294c8e48d2f0e160bdc0c440c188960f4c33a88b318421b845e380c12a5650f462690612ae610949ed8683215e4e9c581842507fe481c0be50afa4165a72704cc371842304c85791a7146532660af8c988897112c616853f91663084a288e288897112c7fc853f11b22fc433a8b73166e2bcc079891d2cda18945e380c92455112e5f8844b1166473461080f31e2230b2353ce0926cd112ea28853f11b22ebc5f88b73166e2bcc61f91bd178e1a9c6168e29089546f61d183452379323634b86950306129464646a7a84a03ca29fd191189a2fc428c811f0c5a1a9c5e3853f2aa6495c54f839b24ff09445e383452636270451192890e5e311487f8c3ea4af18b448295271c811a9e3168bf10d4e495c5ee890524fd495e0878c3f0e5e1a9c5ee86751ff232744e08dd92e5114fe8e68c3f06ae2fc428c811f24ae3fe454f853f0f160fac66a8c44a4af18b433a890528a2549c7148c2d0c42495c27294772d762f7292bc66d077e18940769684a37b088c81640418db228946898a291ac6294c7c78f8d05ee0102796c34504463cb28d3cc13185a313461b86b116e62cdc5798d13001634ba6d2cda506c940b60c684172059455e45987012a4e37928a0c1750f8943c6310862529ca13944324f6b91665f0c079884102ea332c42893f28b7305d43dd80f30cca243c46b80f307aa0f2c2dc4ccb8f760f448b58911067219a47e38097199535fe5738b671656306cb6a8bc11ea629aa0bac0f3077e20d40ba8033077e5364878444b9166400a0bac0f302ea0f541e5844b0b733cdcbc294d888970efc0ba83cb273a0f5413e83d12b1a22cc7439003020e2df454b417582ea4502115c22b051905d622580f30cca3cdca6c88d72e0a539406181752d0654c4ad584df011905d607988b329b253941df8913200612f479b8665273a42fc1a28d7f0b7205d435045b9a4a23db42d880530b7135feac690dd1892310c62695c50f0a1ff47b5862f1e7d112e1df80f3228253644599003097a563486e844b1892310c62695c50f0a35fc9ce87fd1ed618bc1a28f3e9aff03cc8a083bf29b222cc79b966d07965c14ba193932b861394368959488970efc41a80f3228253640198f372e0a53940bb80c3089659b41e583732e864e4cae184e509be1bbc02b808d1afe006a225c0f3228219941df883529b200cc79b958d08060324a7291771166067c9ce90bf2e5a112c46f834507aa0b5c55692e5051a3a7c1cd805326a945061df90f1a22222ccab690029f8b0e7c5c74f6988aa2eda1dfc3bf01e528fe8e1965887ef067c16d837308890efe1df8e9507ee5c14462862487ef0efc51f8e94877f498c1fb8bef077e24145f5806b17e222cc7ac8be687ef01acb8a43bf81e61b5c476866d28ee0fdc1df4ee59dca1c3a74ecb9b1dc62f12729cbb7068a394a183c30704b53a16380910b2b063c345ea4e53973e3b8c5f74d15976e46fc5634261875e0982666d1570ea132be3da94d6994b48d49d2910b22822bea243d4ed090e530a54bd0f117e9240e8de86b9194a25aa43ec903170a21f45c0490392060ed41d88b9e92072edc1dd8b9a907b389c5c1482d971a2e1c6728b908f3b5b3c5c9461398262e8c7718c108b931e74ad98bb68aab1b547ec451f8aaa51c205bc50125aa3882035c83d016e1ee43dd80590b9201ac6ff86131d0a22cc5908e531bfe184c05b87bb0b921ee402c806b11662c847b48e851a2a1e0c48191a70dc2147a398c6e1174d184e6ff87311a2a02dc3dc87bb0b92303c5fb8c0b17462f943978fc50a0250e4b338a7117a22874a37936a80d7184c74280b70f7222cc416872f246a20f43dd806b17422e945bf8501260901ae05b87b9116620b43979235107a09440358bf917722e1c083839d259a0e4a035c8b3105a1cbc91a806b17021c5e2628bbc80d702dc3dc88b3105a1cbc91a883d0f761e0c111839d152e2e0c0358dff0e2d2a5e128804b199920b605b87b90f7617245e18bab17fe2e44459851318391cc6398890311d220b469188ec8e6302dc3dc8731107a1eec2e48a9728de53fc7294a97816e1ee468a873117f6495c7428be3214a2f3a398cd151d3a108c54b8731116653fc60c8d8d184d2a5e74e9385084620f468a80b70f721e0c48188b3289253fc84c8a97195d51265f38bcd069a1cbc37095b8995f306c397850115e24e0c61a4a978c161ab46578a251bce393c54b53859a2a17246148bed1e3a53fc6194e9d907a345405b87bb0f0617247b4851f11664264a3786e11d39147e6148ba717d22efc1a282510746147c98d483d9a2a20f453f51c1985217e4607483d9d0a345405b87b90f7601643c185c9120637fc8e0866d1166469c59085ff1ed230a45fd8ba7177e18bc1ce883ca38337fc7428d15016e1ee43dd87830b92240c8aa88b3234f2f9c60e8bf9174a2f4c7bc851f290e2ef28aac8af115617fc5fd8ba7098a2e32825d0dd14453da64598f688a3f2714660899d138235ec39782512872))) (q (q (ReplayFast.packedGroup 6 0x2f1c5ca894597e225146094e07902a030496f8aa50f66446c3b382111aea37562269363110d373e5f485f917c933fe3c88ba4861b0abc1864c458b764d625b2c6391c423fa20a5c1a129e2052a590cf6f170a0ea45cf4b03984a2f4c5d292b117cd24ce11a821481830304036881511660c0c4f08e410be31b8425dc45517cd0c0e6ba838a81cb426472040c18be2459440f918d27262074036882125be20543f991d3078e4134a71893306ee1d7c06080c901ca2194489808d07fe0fec1be87e5060622cc25d90990a124a9c5568af191ba500254fd653023127661e38d432b12276489e86b7185a450c5ea49d991ba23e455689c3108e327244ccd75107917c603692df103e20542f8938f29c645944598899292e03044898919a1320c9a060c49f0182126244ccd43017220f6459838a8be322cc0368815078e350c05c838ba6ae30b205cc8470a2d01b696f80190be20e2c05c975d01e21d7c03686248783113424c438b902a0e2c2f896c9014a208440f88bd11721e341e046458d8238aa2f8c8151b9e205400c838b0be2312c45986448be300641c596ad116654b229fc45b2bd5112e6ef8bd28033006422543c187323cc41de83c117e253745ca4019a5be57d437680190d4a15c40b7c16f0119136672293a106ed112e20988b48033104c410838b25be207c40e88152bea1bb4b6e94330fca1a9400c886503320654a17891909b214fc2f88235089517c610a95e5060e4ca4706453f845e5a6a26cd42f1232537432d87250be2112c1e78c58899720f45c044c18ae2138c1734481a8d222f2225d09f2af5104e2098821103e219479b80f288271a94368838b102a0c9a1c5d0ed25be05c435486d10fca3b0420042fd83ea19c439240fb89ba0232060c2fd2951004608f80c11806004460980f3185a17e407d86610ce6308461b85011c0e1ab43698a331ace3a4c6898a55187e298c1c591a70e12241c29190ff2a5d0e2e0088c130182300c07d8673186e198461080f3185a1ab42808e071466344c53184cb09821b4c6b38a55144237a45f886d30d5a17e48ac869526ca3f64b5d80b125d103ee07d801101e630b41c589070a7d0e2e07d8011182603cc61685f90716235c1cc83d5079a0f4c5d7927f17e10e2e00880f3185a03ec60985f901821e0c4598c210dc254bc85c8e40837722b428085f9146629ac31d838b0ef903ee00880f3185a304c62680c11806047c8c886b716e62cdc57985010dc2398c6f4800b146500460608b73166e2bcc3369615178e06ec0088bf1073603ec6168d9728a2104c0198efb187e45043978ead190229840c68c4c882719b4b0a8bc700222fc407d8c2d03fa51441cd8b73166e2bcc2098c4d123a1a9c46b825107aa2eba209c66d01f630b46cb81bb01824c041df41fd96e62cdc5798625019248ac62689050dad03ee29f8011802231340dd80c1180622cc61081fd0a7a30dc07d84eb082630b42ff86b11c624844519844b17b9104e0dd866d03fa03ec27184eb116614f4a9396151b2e01d420992df2d65104e3b78b1d05b608e4167808d27c6560a0fec8b3184200440dd84bd0182300c2098c2d00663bec3f98c3f106a07f44209260882722cc6109615178e004462681bb068a19b40608c030bfe104c3978c3f0f6a016413a84eb186e1ac471895831466112ea3d89d884eb22cc1e9827488271e0c60188b31842140429b8a23108258d4535813b28721ed45d7401187a606ecb0a8bc7068a19b40608c03120e22cc85c801111ae30846229635185a1e0c2ff8acc871b14042ff83798e6e2bc213ac1f519423eec59441bb8cda18820bac0ef079a01648d9817511662c8427592db22ba0de20bad303079a19b476181bb09b2534c08e40fb82ea03ec0ba80c10cda14f44598c37184239e4ab688410c4204ee928813a82eb30fc39780c118061e243368907116642e436b8c212c6a359461692f916c903ee3368dd9189a30fc39780c118061e243368bc7068a22cc4618c210a0203ec61b81f502ea30b437085ff1c52288c5198a6b0c7e0e349614175a2825364b6e91f881f730fc0608c030cda05d436c8e7901f621042ff8c2d0c4207f60198b3926b905d68a096351e1230b209dcb3926ba1fa2060c44b018230b4079841307a6473461f9425178e1cbc30586750a32047c5b98b3715e60d140ba8d3d1b02288c0c48baf153e0c043df88b3120e30dc6108c4d2026180430189f3090204ecbb889468277014c5e3811f166e2bcc4b0892901ba07f41b5813b05f6575c6ea82751e91120610b821d1e2a24a41999745128d06261a2872f073a1e2c8914175818230b40799425178e0d1422583d3018230b407991cd187e146408f8b73166e0d5c0c48baf0602014c3df88b302ea30dca939581184239e4193844d10824e6c577825d0275062653589c1133209441ce878b14da093c24081b52519030622583d308da19d428c811f166e03041a28189153e3fdc46b88b3073a30fc3c18c210e5e088c2ff88b114463cb44de945d1d350626225811f0d0611b459b89071226313461b86d50d62226461f87b3239a22cc6098e091842554c0c448998896241c6268913186e1ac4060811f068a11b45b98b3715e61cbc5818baf073a1e2c1118da5083a107c74d8d7b1a7a36045118ce719fe357c44c4e9b8f1609444cc89c114d6) (ReplayFast.packedGroup 6 0x1e144238be1120e35947fc92351a662e7250cc6e10e5e1e2474993d70d6e211c6528be081371c0445b8a1900d61eb467d8be1284622cc5e7866d17a6026c84c8bd11a4e554250ccbdd0ee722cc22545d7ac2a03ca2cec8ad0ee60e4a08bc11718f1156e10e8caf13d914be0cf8c8085d716b41758f7089ab173c297416389aa3ffc2eb40838bf21a5c34a900f02c6020c2ad40c197a21adc2fc886b155a2a9c5588a291ace279452c8ae10c2a12f426784d1179e383434b86950162060c7318bd701821c240b1859d0bae28644bd4e63916648ec7858bd29c5711b435b85f906ae2b3c5a788e111ba203ca30818f030a185c51289e522b238363708e0991662f4a6eacce108724f7a6e7c6d126f536b622b88f89aab06ac0ef4d2f8dbe4f92005cd1300162b82657c8ab115e339a652c06b17b9323e86887510e9e08749a54c8d836206dcaf14b41a34623be477975896230d34494892512a6488c7914af18cce189454fd1e301c52a5639780b6810f021c30b4985805232324a2c7891dc1176e36c85da8d4f0e6c353489d99f62272481c0d5120524de3058d2e82470ea4091459f8e5e167a46ac02923d5231e07b904091332184647479b916e1e6a2b0c39b0ac121f60108cae90e30d3486943358e6e0cd20bcc785204103a6a1e83be811b03a4046416d82da02320b9c1730119037e06f808c81c7038c04640e181c2023207cc1790119030e061808c815b02b4046401f803e03e20bec01f02f9007600e817c823b007408e45f397122e3498c8b988a372e9c35b8ba2834f17cc5f440c18d5a4bfa01ac06d25be05fc40f881d102a1fcc06080170a3622cc0d381e50f6a00d4008853d090f211c19ecac71b9e2fa201ac03506020cf201ac0fb006a244c19ec945067a121a07dca95181100d63da803501f630645c5929d01ae2ef207dc44d067a0f440f98499080651ec46f8aad136e116c88a4035871603ec01a8b8b099738a45c6403581ae4a7460c8bfb108e00d41a2839f19621e3c28085c71aaa27120d3c1a701c90a066188c3b0da630920d3c37d0e8211b484c887111ba440c0d3894f2015069e84c90fb156229645568d6714520df438f8a630c6e18e414084cb23f636b485e81a709aa077c4c289f090e34264a004281a1320df438f940111ba3cd484c8aad099628a47ab82808fe33bfca0047e39e8e305a28dc8b325be146c3368d968a374734060806d25be207c40e88150fe61f8c6ea851b03c91f8e03688150fc630dc61380a718351f8e40a881d00da079484c87f30bea1ac47f38aad1562359c52c8709239a01b440a87f32b0223dc3f18c03282230823f1c87110f917d66168ddf1831146e19e84af9842121e9fd8be6867b39043708b41177d07966268c31014e30920cac19d032a4a0a0a5c0111729046638f8c312c3e2e6461289c7020e1b8449b4017802e01b440a889881f746fc47c40178232207403680c110424b7c40f8815089a146c07d848702963824a3d8fd51622446c25795e9096a005c19e88c70929005e2fa837d0fe6073c0ca81e52dd60abc3f180170b8a1b4457884cb9562296438590fa8297121c0a580fb0a36113408c80c100da4b7c40e8815122622cc0f984cb067b208440f881528f63f5424d911b067a4cb417c95e90fe1121e0a580fb0a36113408c80c100da208496f881f103a20543f9848728f62c447de96ae890f113470684871c1207cc9be96af11aa0cf404b93ad12331b4419344879c1a100c0ce8919093a0e6446a848706fa329454f4487890e1cb42da872692331024187958326162a7a0a5c81501f610242268119018201b441092df103e20743f9801103de0f4c0a589191c1a3ac424c830f08064c2caf34e0d922638268858e8517ad24661e9947b11864df20a5c11907a64b7c0f780fb00b2146c226806d0182208440f88150a7a22cc84c832728f6052c24a8ff5067a0be4b7540fb889a0464060806d102a1ecc07d8e090a7a22cc48c4e098f66146c2268119018201b440e8815116603ec265d7cd2ca6583c26595e1176a2f54703c6b71c9503ee96f881f28f63f541fd911b02da03ea28dd1cd102a207c96f81191baa0304036817f103a1fcc28d4dd592261994552c1f31ef9146e28d8c312b7e3c2461d451b8a362efc8df8f091781146e2048aa517522ebc28d8ba0954b1024552801111665c62552c87d184e2cac5738b6717fa211c2308463154a1aec6ea8c97235231c26eac319083a4c2a552c46111ba4f7447b8aaf0b9e2d447839249192d21f628d8f0d17f5146e28d86b11bbe483a28dc5d311ba4f7455888f525b1046640e87f3102a01b40608aa50a3604646a19451089a278442384551e122fac43e8dcfa6b62f9a43ec821270e3f5475441198232186c6ba8af3166e2dcc0088bc7175e21f412886a68a3710244a2851b108e2b1c30dd18911f1146e30d839713c2211c22a8be5173e2f8c2f9942b04a24f74556851b2f612a9640a881d018201b43f991cd154a12f44a28dd50c370e5c7b4884713c211545f28b1715a62e7c6e785f328561e44230834504a20e7447b920527ba2ab439d873916a228a44e189250c3602bc5214dd5902a207406091cd1aea25165798b3716e631340088bc7172a51444a24aa5902a207406092df239a2a943d9911b0ece08446ea81191c0e2bcc59b8b730022)) (q (ReplayFast.packedGroup 6 0x28cc1a78d13002509de1038b1321ba383c332916b282a094413b88b3078e2ae4567919f0f0619860838267098a140445792d684ef081c707866522d60154a0a8b1312221fcc5c188b3159e144c13387b90bda472c15585c1113d09960258086840f22dc70788d9040e32bc8b580f717da2f745f080f31e3a2d62103d0dd187a20044018b6b165e236433986610cda19d45ee8277159e2f4c07982670db217dc2808b5904ca2f5c6f48a33146e02cc6898a21198222fc34a89850f9e081c3c04caf91b2238c5f080f316b243745e98e0f2a4a32bc67d8267119e2bf48c14caf987a3e0481c4be19c1e2f845ec8fca97c322cc56795251cf22f7213dc34f04f50a4e1498e4897bb2f74619426384c630f44088f9484c7200c3fd8f508377098ca0a81bb0756238a5eec7fb18692f563389374979b1ba49a04acf983e1fec60e41bb97aa098c5e68acf0732563467d88b300b2099c86e88cf02ea2f4c0798b590d6e06ec5edc67304e906ee079871f17ae0d3404d84251b464b1c60e8d1303752f5e38f95ad1422133c50e826497ab098ca0a839d17052f4e60887fb181d099e60087fb17fd09968618e8a84c72ecc131839d1795098e5d98bcd159e56341d588e319f605d44678c171166301c61285011886292c1338d8f04c609946be8d8684cf29ac5388d7b14021f5c133852a979b2f345d983a317e92f36a0a8bcd07462fb25e8c95d14652f3e73c8c1c979b50543fd83a317dd2e0e6cd8bc2959f2b3ca0a83a916272e4c3fd8b90959f2ecc1d48b98958b026cb034a8f9b66216c5624a19976a026c7e78bde93b7216c68347d38dca116447d477383ea245468d476b81362f7c1d3876b1799083614e820c8ed7026c5ef83a1075a57e45da8045170502fe3b1823d046a3aa205cc791195a22b4752409b8172026c0798a1917a9026e04d80b901e62f545ee8e0d288a22cc05c8bd1170602fc5eb80f317aa01ac5f08e0d169e2c4c5e9876b2bb102fe05c80f317aa2f440358be10d6e02fc04d87b30cde243c45988d717a6392c5da83cb0fa5026e04d80b901e62f544598bd31a8638a204dcbcf01722f440798bd50bf202fc3b98bdd00d61eb45f086b7013622cc29e8bd32c222e0c02b85010c7628cc51b8d131982298c71684bd176a52ec5278bdb151e2e7204dc0bf01722f5c04d89db116619e24edc0bf17ae026c3b98bdd12221eb48b588d711660f1c8c94773817e276c5eb809b0ee5276e05f87730a7a19cc3da85cc8ee72f3c4598bd30a0202e45e880f317aa17e405f8b8300ae38dc3b98a330f6a21f41e88a4f1b020bec5da821719691dce5e78b83173a2f4c280878f04a2070671b8a37108e48b205cc0b9173a07045e68acf017e47345e78175170611c470441c1959e02e45ce81c117ba1e4412880bf13b647345e787730cca2ae44598fd717a6211c5ea91550a021b84023477383822f743b98bd6959f02e45ce81c117ba2ed49fd8bcd13b62e0c05f91cd179e144c70449db817202fc336809b239a17345eb41c183822ed405f87ad01722e7412888b3239a2f4c5e781750f2e14045c196110752012ca27899713f209bc880852a838301ac5f080bf0f5a02e45ce8251038222cc5e9844b1706144c8e68bce889719b4a1141c1959e2d3c5898bcd1a861a9a05cce0901720f2c5da83d507a23b3c5c18bcd159e2d3c589806b0bde2f8205cc1c111662f4c05c8911121e276a05cc8b317a607045ee956517ae244c05c41c1817e47345e787b511ae22cc8b286650cda2f4c5eb80570a0237ac0e08bcd0492112c37d8bdc99531ac4652c6d31dae38c25ecc66522d633ec2e6c05904e90cbe521824f8312270205fc8b317a632940358be1017e2b3c5a78b13049e2f5c332890f065e1eec8b580f711ae2f345c183cb0bde2ed2197c24f17ae2e741978bd9017e19944598bd30e5e2f3c280943914e22874a088bd50c4a5294a6c432f994a093c5eb890f017e19944598bd9065e373c837432f921e1ee446b83990bda09443c58bd3159e2d3c67d832f1572584427b8bb5246a58e4521424f91662f6465280bf0b9a2f3c6548b9d049e02fc65288b30b9a2f3c6548b9d0cd22f4c36c806b17c221ac5ec8b13155a37ac837931107320f1c5da923523ea06244f98e9a849f2f4c36c89c31ace3a7c127944504a22f4c5678b4f170658441d4918f072532a63348bd322d6451a2e6c8b317a61b645ec8acf169e1e242808db3195232940358be117b222cc5e9872f1cf2217442086d91b66140438080bf159e2d3c5898a551f1e17348378fef199631c45ce8c972872375c5ae4ca597ba55cc5f08ca517aa211c0748e72994b2f7450cc84711664d6c5e94419920a1994060c62111da3fc447440bf81e62f546528bd917a22e0c6938acf169e2c4c05f8caf00d628645f08bcd0d6e030446e94070832203c64b91a920de145c3728d28995f2f74ab9884717c224146b28516817f17e43978b4f16262ed491a8caf01ae279c45886b70d7228944d98be1196a01ac8b3832701fe1a2405f4a1991660f1c5e9919f14322f3a657ccaf1769349e5eb86ad0daa41bc23685f90e5e2b3c5a78b131fde46a417b832712a601ac9628be114aa2ab47c78e2b1da232be91a89e2994b22cc5e98bd101e62f54370906517aa17e45ec8ca5179e28647044ca597b21cbc67d8bdd2ae6) (q (ReplayFast.packedGroup 6 0x25da0a3c66f11664ea20a1c7b9121e17b4739814300e6165c76f41439ce6050c429866f0f72243c46b85ed22261c8c0a381eb03e242448e5801b096a1b3c41b84f29ce7243c2f6866f0f72235c42992d3028e1cb20a1c8530cde1ee448788d70bda39cc313814325a539ce48787b91166214c33788d70bda39cc8e58143294d39ce96080970b8252fa429c5ed121e1ee433780551166214a715cc0915be30645af8b23174a1adc1304cff9c5633fc739860b0f6614f407988b3184e425cb594e739c56182c67f96351ce53a160798bce9ce703cc731cac717d138ae3d98e2b1cc614f48e695849cc747346064e2bac6a47348044cff99fe17e40088e2b1cc639cc35b8edd154e3c144598bbd0e6e39d61a289e69ce758d43d98c3b0a7a574a731ce2b00221ecc1e691651fee398c61d853d02b9398e35b8edd16022ab44898e9f2aea2ea2715d6350f6630d429e94e099ff58d478449d399fe5c7a4b7c905083253644e9896e9c472414a6c88ed2336165c9674e1b87fe026a707d20d1f7228ca706ca251bce2b52704cd3d263120260a58c2d186e20246104dd784462e7a404c809229d368e74b8cb0816f300c61680b71841366e064972697eb2fa43588bf4816f17fc05b4d8f881a45c265bccb71dd21a9435485bb003532de0bb8cb696eb21145ba4d59883a497c95141fd97e203cc0fe8bf122ae30da0fec66503f9353606e8009248134e6280908898cf5e2495f856910321aa425380f898c7318c6a280f108864e02631cc6718c63562633c62918c713acbc84bdd8d623ca2045c0731062022a5e7d63516022b1c0d34b01ac6e1154acc8ecb16012e0e35e894696b3307c5d287372f521fdca7495749097212c95e459380ea1c8c2c986209627100c20683f901352b3e185961a863b101c5568ab3138624e464e8475063a39d45bf471797722e0438b8b9a931f07b400d468f983e2c8c56f8b5f177a263c06b84051c0a26cc4dd89cb13ca3484aea83e70c2e1864344868f05220a5c75c48ef873a0ea45c040138d6e004a42cce27176d1f3e4778ed286872ab47f7885884cf54945e78c32840f243c33288d6837723643e788e3159e2f7458982070ff62dbc59981bb04ce010c1a18d391c1e11545ac8b83237a505445988c696b32b3c5ee8b13037650941334acf80860d0c46c87cf11c603cc5ac8455116638a45674bdd91b21f3c47188b311b21f3c4718e0f18c6243c5ee8043068637ac5674c6391b21f3c4718e0f0376099c08f804306861fcc4598c63159e37ac5ee4c638f7217b433788a911ae30f69dc885297c31adc005447d88fa0c3c4524ae988b23f323e7c04318c50bd63be82f50eed198622c90788377146446c81bb1576238a329d3d511c109dead68615069e0d445158c9313fe2b020ddc1bb0f9d098e01994d88377146402188d903762d647c08043068603cc6f588fb17ba1b44ae594d88377010c7c08e28808706ec13388d90086238c13b8ae90ca62b3c280866d00ae2c4c1318b830cc2383c2899007282a2f4e12486fa95d3236402188e30f9e236402188e304ee383c8b594150376099c1318b8321ba14042899439162629ac0c482068377098c5c188d90086238c13b86611c1e33ec33488b3162645ac56794150376041c1288a431382062461e426384ee236402188e31c1e0f1c13182670b9b19a498842639c1e236402188e304ee22cc56783c70cc224445f085cd146e359c6608ae911ae19947c691c905ee2f747c7826295d3383c46c804311c622cc567850121ba1e0c3dd877d04a250520bac44b0f7605d22e6ce0f11b2010c471827711662b3c33087f31c4217342ff8b1316b2112c336803318cd173646c804311c622cc56785010cc2422213bc8d90086238c4598ae904ce17345e988d90086238c13b83c701e62d642fc86b70cc243745e88e2295d3236402188e304ee0f1c5e980f316b217e435b86611c1e437467d88b316262b3c4ae93ba8b9b1fec46c804311c62f4c0798b590d6e1984749919484ef2e0c5e988d90086238c0798b590bf21adc33090dd1c1e1fcc13b8bdd0b9a505457487830f72099c97b8c3d9fb230f2574c8d90086238c0798b5917a6198470789111a7221ac3f988f71082214444f8b3316de171c35b914914aa294c51490f90015173648887bb1d5e4e8a13bcb8311b2010c4718e0f0b9a09dc18081e68b9b236402188e30b9a383a13bd41511b2010c471827717a603cc5ac85f91c1e24443f98b1300aa2ba413387b90bda1b3c3379281113e4244434466191b2010c471866101e62d6437087ce8cc32364707804311c611b486e886b1a9a2f7413b86650ff620445ec916b16662c4ca0a81bb0f1609443308d7d868a088c0c48e9a9a9b236402188e30db21f3a021cabb11721e1ca3188d9008622f2047c50b09b6386a021c08f008658ba694c915067217b49e44d278d7a4042330cb83078e22cc8cf8661159d173667d867301ee1732683c3451a9a45c2631cc630685222e0f68915111617ac8af4caf88ce05dc1fd4be1901e200461e4bd781e616e46654985914240a443447cf91662b3a13bc8d921ba081c589827717a603cc5ac91c10f9e2e0c06b827913ce289457047cf84ee03cc8e088d916b22f4c1038b1321ba383c61e880316d62bac59788b3078e2b3c8cf82670a021adc0838e372076) (ReplayFast.packedGroup 6 0x204a1d7cd3d1c3a2734228955b030e31e42c583470c22288c380868d0d9902c669e8e1d139a1144aad818718f2162cbac8347245208246c0840d075e00a4058894b128e38cc4ca89ab12c225d42b0858918f614c47b183b101ba4f3430781650102082c5114531840214c41144589982638140a545319c3a061c1ab83e104be560c2988f3d0102213c0b2868911f9158669e8c791c3a162c4e684512ab6061c1a39229041210346c09759075e00a44a389611296265471980b10192182c7b980dd076233cc10084a9045212fc4028b37195630821d7c36706d60ebc1d8802b0402052c4a58c7b1cc508261048b530b122d6c74c8b77013e114473380c90ac1399e7b98b5f1b1a3cdc5b342098b122d6c74c8b77013a027c6c082091d9633cc10b8ecf168e088c5b587ad1166112c5af8b43020e399c4384ecfa2d61eec1e883390cda19a48ef42099d9e03245b9858916b63a645bb8d811a7a468c3f9880516d63b44679821704121d8a768c39f168619b43124ecf8b122d6c74c8b771b0234f4206834706ce0dac10b8ecb16e60e745a389d716d6468c3da8ed49d973b3c308916b0cda3b2a767cbd91d970e7c5a14c878d1a288a3e8c0c90fa20daa4d4c50110a2321a2c4cd3d1da6182c35b8b630b1203cc5bb45899b0210341a385890c1e5a5a2c4c589068e103435b8d3d23461fcc45b8b631b02344c51189a901a20dac10b874516d602948a5876493530d1c5118d3d234601e403b805b139a26a44bc89a702ca082ca1a49a9868e288c02e8d81081a264c25f83a11ec512fe3a284be8b1334f435b91a300f201dc02d89cd1b0210341a383b708b60d9cbac955b01a2183c0b28a2312f626a410544e989d2198c31345838b12161c472402580963c0401285850b062392763ce6714853b0e9db86149d7303e41ff4e8babde456c3544e859efe3512739c21d0ea5102e20596ca9cd31194b5385692f3936b66d6876e8dfb411437e86a08e6b1cd41a989e69cc726541144e2b8ad2208cb064e0985b6067c03a4dad845e08e403a816f0d490fd643087eb054653e21b7cbe706de0fd230dd1a11722415460e44f3821e186c6ee88b301e613ca30dc11b2d56043c54b80f30c362cdc5798b73175e30fc0a58c2d189a1e2cbd2872f07761b9437186b713b2366c7b88e3328a224da6cdc85d1b59276640793c52ed924de0eb841b0ca5186e08d80f31166400c8d086e113ae30c2087c11b0c3622cc48980f31aca043c801809b20c204e68d086e1027230c230dc11b260e22cc30d80f32d561c7c49b814b2132377249bd099200644447448a331a2624dc193939b1b35186e0798e0882371ecc30d89d9023622cc0798b011c134264b594b018cde2ae208dc0f302362764b1a88b3160238245df935b177938265e7871f2c6a0d147048ba51dc6307a704c34526b62e9c7718c2a979f052c6098c2d1c0e30824ecc0f30c362f3c3d983c71c8a005c3b18761047a139c26e949713b201d25e7c7b307152c066188c4d184a3c14624461b8c361ecc0798b01071700d41c54b01823658d45e78b011c11186e07988b30c3538260ae8e8518592f3e0ae8bcf18252c060ae86b7160233fea2888f88c37186cb1a8cff11f217c62f889e099ff186cae04c9d8bce139c2a7475ba056302230dc0170f661d8c3b0823d046a1d6c273807509ba291c30d939302da0fea30dc11b0c353146bbc87ea8eb703cc9ac90e28c37026c07995891a86186c20390df193a304c6168e0913810e2e3b18761160a139c26e8242823722cc079811b21321ecc1c58c510eb65702628d0cf103a2c143b093690fdd196653184bd0e1219649064aaba13223da3add2630eb528fe7348c0c8eb7046c1c5843da216026a08dc7b3120a2aac08d438b8f66108c1c5875b077d0e2e98393c30f66108c21e88b31a8628fc1c5443da19e20746dd876126b2139c26e8097087a090a5bec6250c4203b46409474960709441ce8223031231424ecd3a12c6525de3b484e30119214e07186248daf50e4367c95d14d512d60f6915e821f19bc1e3904d21ce109408793a72c660ffc90381f501ea4db4123801a85af14f41e981f5093a1264a7682d700ea067c39693490a860162121c7eb0fde16f42b9411b823623a4121436f8dc22fa2121c66f023612d42f085e711ae050c12180f3239a536479b84db01922a5cb27836f07ae345400889d716d62cbc575922a86df23441b78371011a01d431891752e0a41641838fea8c6342044334243828622cc12184f3a8a20e2a121c8471cc622cc121935b1849090e0a188b3023612d42f085e704863454279935b20062c0c3b09393179e4d649c68ec689e7050c2794243828622cc12184f3a39a4d6c801430393ae2eaa121d35b17ce0d14715411b8286090c008866f11ae3b643f984b50bce0e6445b88b3060613ccb27939d20062a5c63c8345023611545be89d7155a1b9c01d837f0c622daca4a44f389e6326ca3b883905a6221cb1b431d8dae03ca181c143002e33fc68a81671c4e026a121c7f3096a179c33788d70732050c1eb88b3048605f48e6801701e620ec4ec830305a60b7c712417d8fe620d441f900300de0b7416982df06f6221c18e83f91bde11a41ff95911612024c06192cb02f90c7604d9589152e0c749f444b58cde12d439144f38136389c68a44b58286))))) (q (q (q (ReplayFast.packedGroup 6 0x12a41dc80cb16763104987964089530d1c69e91a303761f2c6c0840d06d63d8c0198357095258bc62044a99a7a103447081912346162c0148209139a0d1c4f989ed125a252c4bd896313563534b6586b70a59082e0198209139a360469e840d068e468c4708a6f15ca162c105860b0fa21a0c35e84a91ec60dac01480c9192e24b44a58963135635341dc8b3b21262a6c6118d61244638a2254c7d1139a34f4206886b14de2b9447091a30b16082435e802b129626ac609868d132a0d1c51184a9097d1f46105860b1a7a103447091a30b162b941048d8106ae1f44639802b1622097c1db910b155231ee380912e96231f446398d3d2346201420688e115ca29bc4e68c868fa30f841ab88d91a7a00cc43591a30fe6201420688e10416182c2c58ae514de08244e68d81068e2bdc6179593188255ec2538b71014a1d8c3b087d1042e13ac8f7836b1b5a0644496894b225e258c4d587011a9a047c320867e841734f4104803319322bdc4358c15205e268c4ba94051622103447091a3139a36041a384a918f6082c1b54c99962234f443591a3100a2b942068a6f11c2273463984a9190f31ec0c39435182608046fb89a698f700ac69e91a3100a1034470858b15ca29bc10489cd068e24b44a5844f12f626544d58a230452304c05e82012dad14b669e9405081a23848d189cd068e183c0688a2302ca06bc2964c739a7a103447091a30b162b945378209139a36041a38f6306d60ee40148191125a252c4bd896313563534105c60f01a2288c296845d08be082c7d9452daeb2556c296820a962334f4206803310d623848d1858b15ca29bc10489cd1b020d1c34193190d7a44fc56d8b1f125a252c4a38963135612a42c48f6306d60ee46a645899a7a103447086bd2346162c10489cd068e16245884c379e7a5d62609c40d068e0fa4a1a82ef1e792c462278a2295374b8489f4531841234f420691a311c21af487b858b0412273420683470a62162451145318e7e200c2984a7f981e1adc61448fd8e5e307244ccb3b15ee31ca42cca77139a2cec57b8c2f225a057c0b090cb1622200419a471b8f624e8a344c03315ee2cec10489cd2eb2556c14a815b193114c64e6912d0faa14c22c4c68d226a0804a1a44d78ba6135a298d0cb07d9113e16494bd097d06b627590b0816332b4128844e806736042068347035a00cc332917d006602c448981ad0a6219944e68d3d081a0e6446b858908b65d6414791a32b521fcc3f787eb29b2098c9e845898cca244c1cc88d7239a1ed402c8275076102c629881ad006619940588d811a7a0d5c5f891a3100a1fcc5f691e30b12389c3da87630b9208bc429458986ae33cc10b87630f6a2162298c1ad006619940588d81081a0d1c48785890d122fb43d688d7073214c2344c033035a02c42c48d81081a0d1c3448b9f073a2c92344c66506ae03dc2e4917c8b1300cc0d6840d068e3604332916b17b20ec4298c36701923cda1d8c35711de4822019c1ad0162360420683b100662fac2988c330ac23d8c1ce8ba90f76112c7e24561842e088c7678ba88a630ec4058803317d62b9c59581ad139a360420687ad239a112c4598bfd171e306c7cc845b020e0e7cbac895119e638fc8ed8201138e085c4b88a1d1d9e2b5427c8ba91252012c4bc92af026500ce1d88d3d23461fcc01987ad223a0ec40198d3d081a468c3f981ad1b020d1c7b1836b019247341ab86290c4a13ac33685c90f5a244485883390c2100ce69e840d11c2468c2c59013076221ac10489cd068e06ec3e5803315d64dbc159c45b245100ce69e91a303761f2c20688e10b16404c68483b1035a02c410489f300662b8c5f4894b125a26ac4b182b3042e088c7678ba68567182c4e68d81081a0d1c7b1836b073e3532019cd3d234606ec20687f3076206b46c0834707c2129c298836b019218a47b98625006619a427792511132572c03880730dfa1aa482285c321aa0acc38d45319a7a468c20688e113e61f2c2c59013041227341a3802b043a252c4d596cb02ae33dc35243b1841227346c08d3d081a468c470858b07625a244f98d0b186e052c5798d090d8e252c49689ab12f63e6422d839f2eb233cc8ed8f3d0a5b02040b243b19a7a103447091a30b161fcc0d6860b041236041a383b115ce30cc61b8ae50c221ed445987631836085c1b58191014e44ba1d8cd3d081a468c3f981ad1b020d1c1f08d09076218443da88b30bea1f4431484eb09c614c46d6876320be41742964531835a34f42068d09116617d41a38d8123461fcc3e88629139a3e640ab94e4876356dc1f096a4835b03cc0588d811a7a06b41d88c0b18522fa429885611b1e2e322b0c53d0f5a450c616453191b20df476943b1835a02c46c0834707622f9460785310f5a4844606853d11662e2438f839f251233cc608821721c914c645980fa876334f42069318835b0d1c3978a7f144502c64e68d3d068e114470e955b01620ec43a08531035a03cc3978c87181506b622889cd0ac20d1c0d68f7a8ac30d1c69e8c790fe627342289759051e02c41d887410376360420687eb0fde217c9ac8629019243a2298c46d1b0234f420683470c16462c702931901e6360469e840d11b22a6c61380f70be50ec6058886b1a7a38744e684512ab6061c63c858b068e48a41048d81073644344a58a812072) (ReplayFast.packedGroup 6 0xcc01288e11b02097c05a93c1155102d669e802523461034470858b016a0b240158209139a0d1c496844f12f6288c105845f08a22c5c10f80bd001240c2105cd3d081a238405a89cd2eb2556c100868d017904ce69e8033004a468c20688e10b1602d4164802b041608244e6834716762fcc22897592ab608040c3894b125a38cc5408a490266288c346913b017a097c1d7413385921d143ea881280fb199c32d9664804b00cc105807d1676009405a802b0412273469e840d23462384164858b0266116cbac82010452097c111936f0faa02d40158d3d23461034470858b05920824719834706ae14c4511910b227631ea114cd3d23461034470858b016a0b240158209128e00cc59d8347089e162405e8a22826700cc1058c4b139a360420688d9068e0d5c1f0817f0d8e061c5548c3907d20e6448a81f5089a29a203ecd811a7a1034470807d07422aa203ecd3d23461034470858b016a0b240158209139a0d1c4968947129625ec4c989ab0266184412f844f144601f410f80bd001208041f383ed08be059205ec0b51a7a468c164840d11c2162c104802b129626ac4a38993125a25ec4e683470452342cb6580bd02ca02040d78c3680fb000c03e8005165608a46848d0b222d04ce05a802b1a7a468c20688e10b160b24104892d12f638cc0998025139a0d1c1ab8701122a07d4159844f117a288c84e8d1b089a5d64aad8201017a1a34897816500fa44ea099c40d016a082c6c0834706ae22f41b19698804b082c01980251a92312a012cd3d081a0094099861104be0afc1728d091656087a172cdcd17190afe0198d3d23461fcc05a8217014a1d8c0998d3d081a009447082bf1f7e1b047c942bf9a7a468c0dd87cb02661034470858b016a0b240158209139a36041a3860b07420d9c554892d1296258c4d58dcd1a9904ce69e8033004a468c20688e10b1602d40158209068e424c61c8683202604cc2278a23016a00ac69e91a3081a23842c582c9041224b44bd8033139a0d5c1f08f99017a0594646906082670d5c12f910a804b11b40198e99172e04cc01242198f2e1cdc4d441338066103405a8223188236041a39161182a0ed41b380c909d2301402591db1dea086401589cd1f32305459d870125c2308c4388107138e25c450e813309f206946498922804b00cc74c8b97073e3a640198b971b0210341a3836701ae476c77a8b3b004a0afc38080b5005608244e68d3d1f32116cbac820105760b9447284a9128e44bc4c989290d1a08a43998a22895334f42068347041200cc05a82bf004a3a646c08b971dea476c1b380d7182a27347cc845b2eb2080415d82e511ca03241ab83e10af21aec2548979134e05940408c8d28823cf2254cb3b0056264c494822909421d04a2342e597620ce459d8915042e1fcc9d18d2900ae0a1c77c81a305ca203c3b18c4085cb00ac4968947089e25ec4948a230c0a0592159c0b51a7a468c164840d11c2162c015820b041227346c08347264e116c1db955b06ce2aa49b784bf0c1e0aca012c783004a345c019904f160e087c0528b8c843f02d469e91a305921034470858b005608242c48b82804b1e0c05a802b006608244e68d3d1af610341a38b3b172e0294617802517621ec43de8c41180a089410e912b0e5e288c72c91352196269c4a396cb0d7a317a012c033016a029461787830412360469e840d068e088c1da8c411dea476c3d784a9180a160c35d804b11ca16142bf802509fe1b8c42d85af13f214a2012c033016a02946c08347081a088c6208d3d185e08241da8ef523b612a435d88e51002087c0158b3b043244ac49489a7139a5b2c0af8c93142624943d78c050096160c3c187010416488c68088992eb20b94138899f14020092254cb3b005644ac8f242bf922a179415f84a900662cec2cd8095016a00ac10582091a7a10348d188e10fe6162c16480a5185e1af486c8689188e4dbc9af8223114a0ce45d844a9816a00ac1058033041234f420691a311c2162c16480a5209e2c1c5c685310d7a4dbc4a382230b110afe2f28915016a085c69e84a923461fcc44f885f0b8606ec15f876f1a7a103446c8dcd0be512a60198d81172e12a46c78c14895300cc5cb85e5122a02d410b8209139a360420683471f32116c1cf81572eb2080415d84a9057e31045928bb1067237c4453885f188e1a8c42c44a9972e245436886ef0de640cc6178c23067217fc9c58bb0857f179448a82bf20521d9419b84eb14fa01d215fca7d106d06460fa819085671a3489741918bca40a4453903310fd02d6104820b1a7a103447091a30b1636041a3836b005212a43a0819105664dbc05a89cd057d12fe69e91a3139a0d1c15fca2308b61f54bac42b3868e273469e82b2816b12a46c08347081a0dac69e88e10322468c2c587f301923d8c0198209139a0f8430780b5097e200c15f922907da06bc0ab868d02ca25e44ba8961148a0374366811f07720ed43808c47182a30bc5d884c1014a47bc3b78da10d4a08bc33f8649018d12fe05a860f0322162c014892d12c614b2254cd81068e10341b58d3d11c206440148f630952183c05a84bf0a5b0e7c06e44bf9a7a103447091a30b1608244e6834712be258c4ba892d057e48a41f6845f0d1a0592254cd81068e10341b58d3d11c206448d1858b00523d8c01982091446)) (q (ReplayFast.packedGroup 6 0x318459d40f38b5e00f401c803f01e6175c33294d9097a1b4c59b88470e8a1dfc5388a01063a2cfc4eb8b2f1a1e14ac58d431d81e61994482831c8e8b1e143c78b2f1a1e2c6a369c0f31e6e03240358207167e0e64369966d0a7a2c3c58b8d251a6a3c7a369c0f3040e0e6479b80c9007a00e401d803f160e26fc09888af146225a2123c90f01e63cdc33285ed2226091c0cd82ab2541175e07985af007a00fc59586d90bae28dc51d8cc1139235cc5998ddd166e1b4c5838d8d089a00f401d803f200e4ec45878c6701351b4e33694231bd62c5a2ebcb2b0db200ec01f863c8b5f00f401d803f0f06398459d86d3165e1cbc6c88a6b14e235ec50e85af163e175c5938ead29b22cac36c863c8baf00fc01e87830da62cbc6c88a71143a00ec2eb46d39cc22cec3c1803d007e1eb43d98b370da62cac86389f919da379c3be88ab251d1b4e7308b3b0f5a2cdc3c1803d007600fc423877f14e228742d78b1f1fae2c9c2ebc5ff0dc218fa2d7c62d096116261a792d08b073a745e3452782de031a1ead3cf17810a0615882a902e605a42b3807484db024c2344245921623a2096c90b2171028e3de93a28143473c0848e0c813f30b40358c2e813b31f404d407ba15a309203cc0f3067901de1be8c250502305c5258e0e80bf1b4c803405d8d9242aa013c05b004e484c028405b80ba016c02f807700f201ec0508b4704da2ddc2c48b7b07aa2d8c07985af0cca02745ab87bf24e2160c3a2409d87aa2d8c1368b7701e616bca6c84bd1e6e032412287d116be027404f80a30a02149c5018973020e04b22d7c26d16ee0f545b180f30fa22d7c0508b4716ce39e4420884716e6332c42c43d5848a1f445af809f014617fc4038245023e16245bd87d116be09b45bb80a1168e1b841ea86650cde2d6c5ab80570d6e14047498de916d6035c5278b4a87ab16bc2c48b7b0fa22d7c1ea86b716b6160c0538b728b0709b45bb80a10b062d1a1eac26d16ee16bc0508b4707aa2d6c3ea8b730b0745ac1038b530796160a2d7c26d16ee02845a387bb10250f5612287d116be09b45bb8e4b1c522d2c22a8ab916a509161368b7701422d1c5a183d501e62d8c1228b6701ee204a122c7d116be09b45bb8b4307aa03cc5b186e116b616245bd86b701422d1c04f80a3244e329452a8b571452359c3df867500a622fc122920c87ab0f541368b770cda02845a387d516e645ac5a98dd90b0716bc5a543d584da2ddc33680a1168e0f542c48b7b00ee01e402e807b00b6017c2c188d710da1ed43a2458384da2ddc33680a1168e1f445af85d722d6244c2c18b728baf09b45bb8b630bae2d2c3368b530b5f47dc2c48b7b082e0e6c9998d831e3d16263e88b5f04da2ddc2c48b630b5e0efc099890516ce03a442ccdeb16a51626136858916ed16be1368b7701e616ba409c7d516e5201e5b386d91dc91f563e880a716bd1f4613692728e8b3d444eb8b728e67209c6918e6c8d9b18a427592cf06f51a2619c86888d471edc62e468d8f623a42344c3cf27fd19263288d0e8be705b403a452d8cce529c07694b2892724346d5426d917a09b41d38b5284db124c0508b4704da2dcc78c8b6b04760e6445c8783272109b6136849387422d2a136c0a1168e0eb45a1804516ae124ca4b88b90f3e09b45b5823b27bd124e0508b47008a2d5c03888b904db02845a387830f3e2dac41b92a884d31fdc40342198f623672050c52d01422dec0358b7304322d4c24980f316c6211c1348b6b1dee23dc5a786d502ce2d9a10cc07700f2017403d805b00be124c0798b6304da2d5c0508b7b00d62dcc04e80a31e1a2d9c99e88b31f2a08645af449381422dec2498b67120a199418e85af96c616260358b73108e4d6c8ff449381422dec0358b7309262d8c07483bf108e09a45a98ef716d62d3c8d78e2b28ed124e1368b5701422dec0358b730f2222cc5af8493236d09b60508b7b00d6097c1348b6b239a046a134c0a116f601ac5b988470f224a5c5458e9f1d4d028612f88d904d22dcc0508b4b04da13cc4eb91cd16d509b64598b5f04d22dcc3c88b5704da160e6ef8b6684db140404e80a3108e4a5c9ad8a8b16c63cec07994d9097a14a2050c26916e61e4405080a304da2a2c92d426d84d22dcc3c8826c88f7035c6fc426d93361622134c26916a611ec5a5858304d91626050809d073a3fca2c1c09d013e33ec4598b43073a2d7c08382511d8d11ee1348b530b0609b65ab825108f61e5c050809d014622cc5af8a5f0432280c5b789a121ca085c1364583878e027c05187b9160233ec459931116ce2d0c5af86690db203cc38f8ee488f701dc03c805d00f6016c02f8f510e5e1e2c1288b5711662d7c52f85011a6e27e2134c3a304d2115423d4269814202744ef899b0b061e2c5b58589042e0944134458980ee01e402e807b00b6017c8728e471f29160e4cd80a1013a3fca298c4db0c4114b68848b7689d3433c40e87611b76163cbc844c1964e4d6c59144bf8dce1b8c60c44a9a4d60c7a227d68b2a19005600a870a87db0f14a1043b598a622e21d7c06d2626333a172c3c31b890afe19980748567198c6b8422b9ae201d2114c171196d087e3b1820b845e08e475442098f7e0f546cb805301c608ac03a413387d63a5205ed0bf196d02d6b408836804b02d4099802506ae428a05acd3d081a) (ReplayFast.packedGroup 6 0x8e403688b3018a0b3477d94e509c6030c07c86250136231488c960e837f01b409988b3018a0b6c0df876f059a3beca7284eb09c601d4432816f02e205ac312822f01362314466960f0a6a0cec2359026837f04cc03682db116603141df87f3037e5394275894300ea23144668171062e0cfe7b686fc862f026c22d8157116655bc8138e872bd641aa0dfc13300da0b6c45980c50c52188446288c9119a19b43b3924d217e1b4482e86a925ce006c2c88575039606fc7048021067e1264afd42db9166031416d83170d5253942c897a0862f22cc06289431192233472283172eba18a48ee80c30dfa41d4350431789d61d7c9c742db916603143b78235059a3beca7284e302de49d2166d40f0ec101b609988b3018a01b43b782cd094e0c5c37e856900ea0b6c07882350a4e05bcb9786a485b722cc062813300da0b3418b86fd0ad2129c3b7869f00ea08fc21e937702e24f1c13f42cd826601b43b78239047a0b3c11982db19223ae421e41339166267c09982cd10be1bf44cf8133059a4d7c42087e7114a05dc81e8400914b0b3425dc84101390b9e830809a859b04cc4cf88b3018a099c16686fd0d421fa417388ff16d10b36099899f059a53e445980c504ce026c22d925112465d740768de124990b3640d8b090fd6486c16688a51186228a133c8b3018a0c44a7c81710d5232dc0cf8922826704cc45980c50c16437425d826718762ff461991bb186a1e24ad090391afe29ac22a9419078e2faa25dc99f026622cc0628c1f183a30945fc97c30f1227b436893e714d65c7c47c89a9097527b6459910484cf04cc36c955f0db2267c45980c504ce27b446742678db2267c45980c504ce27b67f189a98f7645ac5eb83d10672112c7e380571ba5099e45982671a76026c36c8fe303761b6486e88b311f623dc22689ed155a237c20183f9274e4134a068a0114ba33b44d44a0180b6000c0dd8751242a088c1a18bac93db3a7c4d4cf551545267e09988b320064444ab68133222222cc8018deb152e1d1e4ca8d3b0e8d265645980c5132a01cc2b486a926ee5c0c37e905f0b7e165c66e862918ea030a4cac8b32f3a1194233801b2ef615bcb7141339166031403583bf0266231431092512e061aa44128942845310d41144979993e01d24b1cccb22d60f4419c88610cd23f1a491c6290c4a19a492848ff80424d7234fcdad047208bcb97869f00ea039c06347d58ec213ac271844f0ec6243c33288b3105e2364a59862524de066c3ea48d985b60b546f783f908ca2612227c2430fd64d7c2278b1d147107ae0f5935e917f493ca6c487f8f5a20dc93a486d811a5c14234c4692b220fe242cc0f719f6050a1e0c9110f720f1ca0f95b1292e01d447d963303360f02403d6330ec220a4a4b4279976609e460347d5a3fa1bfc3934279a1421e5c05841eb8ce6016448788b300d621040f587d5100e1c9a130c05b00062f0c13c8aeb17da2eac1308c4290271cbc5db8f43173d201e45a867300b209d40f586d1039607240e2814d1b7a23fa3eac1eb121e19cc1e68ed902a622140e4872a8fa3109490347b38ce2364a3a2c5ff1de11b4e71c94468baf0d345ef45af9896211c9a8452b83ea197c9ba44c183d2044c0a7443981c20eae20a814e86c3109459a42f981c20dda0fdc2f91cbd061602d88e12176108203fc00305ee3e3c0fd4019917a0eac00c403f83961bfa01ec6f30dea006a01dcad5070638a200cc045003239ac5d54019808a00641e28375047a5374a0f8c61175d006600c9497008a10945ce8439007620dc96f8e51175d00ee45c87831f4500660228018807307d45ea4019a8c622e2003ceb513310016a0f95b129b9000e0018b3b117200140038b0f00062cec3c1878d0f261e543c38b3716362c2c597823b07863434a4b88291fb900160018005162e0e9c59d400780062cec1d08005a3d2000e8ea803900322c9c2ff85af007a00ec01f86e10c7e28cc51b8d131a7a33046b98b3300062cec3c687930f2a1e1c59b8b1b16162cbc40a92a91dfa2c3c58f8005167e33f448588bd07662c5a002c6b7117a2b841b088e0800700fc01e8019164e17fc01d86e10c7e28dc6608d731466288469e807f000e00140018ab709822cac6ee8b3700d62cfc35886950d2e14ac7f388e11022203c0c28afe8a57006459385ff007600fc370863f146e33042608b2b1bba2cdc0358b3f007a35cc5198a211a7a2adc16544c1803218b4260803f007a006459385ff00761b8431f8a37198235cc59980390b5e18b44208847166e243c2588b2f0f121e2c58d8b0b0cde17b407b852991ae30f445344b1921e00d4a5d889f0bca4d643f4403980322c9c2ff85af007a00e401d8ab7007e22e459d84b1167e1b8431f8a33146e34f451089ff198236443be877f165e1cdc4208b33006a1d8425e8847166e0b2c595890f113e171c2f6852916350b2e02d86b11fce238434a8697059615fc0c2936e896322e459d806b166e00640538b2681e74fbc531401981e62cec45c80f316760064595803f00761b6431e8e6b165e00f451b8cc11ae62ccc03685af0f2a2c2c9548e99161d00660798b3b0b5e18b401e803f0a562cdc7738b1b0da62c7c45c84b1117a1e543c38a3716162cbc6608d731666006469492a90bad1b4e0798b3b24e239ac59745d7962e0ecc587452b81e6))) (q (q (ReplayFast.packedGroup 6 0x2a47fc00300b6283246ac05b1abd23360018dc09187016c001909a914b016c00191e488f3000c02d84788027000c02d8012913b000c02d88d48b4f000c02d85a690db000c02d92ee90cf000c02d922a84e7000c02d82728aef016c2bb485780b6000c7a9454b8006016c2a545ef80b6000c2f7483f80b644ca3f3c05b205d1f8602d921e8f7f000c85b474780b63f823a1c05b27791c1600192c48dfb016c0018d028dd7000c02d90ee862b000c02d83148db3000c02d897e8843016c210469f80b6000c9b8432380060c8a2f1c00300b65eb22dcc05b00061baa2bac00300b65cc229fc05b00065d5229ac05b00063992293c00300b6432a0c6c05b00060632284c00300b6215a25dc00300b6454a0acc05b00060562253c05b28c111ce02d945e88d7000c02d943a88d3000c89a444f80b6000c97a443d8006016c645441380062d421fac05b16910efe02d8e4c875f016c94d433f800646d219dc00322750c7600190d0862f016c00191a485b7000c02d922285b3016c00190d885a7016c89742cd8006016c8f942a580062de2133c0032189098e001805b2169003e001800e848f000c495423980062492118c00300b6443a114c003125108560018c928413000c02d8c7083fb000c02d8952837f016c0018f70832f000c02d895882fb000c02d8948810b000c02d808482bb016c496413d80b6252a032c05b00c904ee02d89468267016c64b40e980b638ca062c05b1a0102fe0018920817b000c02d8e16813b016c65f406d916603140368f3729b2199404e94e52e0a05dc05e894305be0b7416983f9017e3f5c8f19177018653cc10a40bfa9b216e4183905901f257bca8586d108ca3f8a05ec8b3018a01b4a6c809d29ca199479b826322ee02fc2dc80bd028649447fe86a0817f065c8f194b3163a030a05ec09d2c6a22cc062806d29b212f418e90032b1a05747e581fd273a275c930813d1805027645980c500da3cdc06494d9063a027405e80e902664e741a2813b2e0602fc928809b06022a5c1cd9503080a491a09dc0bd00da027445996dd018a1994a6c831d0b2e20fc16f813b10ce1f8418597872cbd04ee036809d063a02f445980c529b2165c41f82d905be03a40998f370cca04ec59c8209217e1a9465b8918826722cc062866529b223441e581330b2e58f49c74133879622cc062866511a20274b6e8f37063a098c2539703157202342b4822d2a624e54318844681d302f4036809d11665b74062866529b23cdc18e80e911a259b409984a72e0602342b48075046218c48ba41339166165c03a82df05ba0dd41cc83c702f903a605e806d013a22ccb6e80c529b23cdc18e939d1c4e026c834801b055e49bc05f859700ea0b7c1d7978725960c2c59840bf91665b74062906900360abc04e8f37063a129cb81957f271a39a43f585691b7a382431880c2817b01b404e88b32dba0314a6c8f3708263f5c275821f0ede02fc5828e090fd6219c9c6960f0135027645980c50cca536404e84131fae478c27590e5043e02fc582844e813b22cc0628665013a03dc3dd8207048e0f2c58c409d9166031433294d9013a365c42c81eb249d027645980c529b25b74960866500aa472c58c925111a241149af907a80db22cc062806d239a19a404e8d71017a03a40df82290266188431284db01e2023403a901d054e08c41fa951a845322cc062806d0cd21efc07483cb11ae02f404e8d71037e2474310862509b603c40468075203a4afc25d9174837f2934bc840e9817a22cc062806d0cd235c404e80e900d606fa074c0bd1166031403691cd026622cc062806d239a02f407487050f7e027444e8e8704522fac5f382cd20c2026c73d82668453000c02d88b304522b9c60d85ef171d08a602d80030cd222cc6f58adf23ee48aa0fec9d703f907e681e904881d302f445980c500da19a46b8809d239a03a409981bf9eb608a44bc41339be6400a074c8b3018a01b43348625017a02748e6806b2216026c133935f02ee50b46de40bd9166031403686691ae202748e680e9017a04cc885809b28f618944ca8cb7217e1ee4225413381d222cc062806d239a02744b190030e8e444205ec8b3018a01b43348d71012203a445980c500da473433483c72622400c888809d0db222ccac083271cf211348268841274e3e8204ec8b3018a01b4334809d017a04cc4598fe3059a471c6f59706827b22cc062866921e201cc310862529ca136cb8280c327260a941188468817b22cc062806d239a02743dc866921e202f444e8cfb22162b1409e833f0c4104f63dc88b3018a19a404b85e3148e096c54e92b3027a151426d80f9054a4cbc82c413d8bc614242e080f911460b7482c40bd80da02743dc88b3018a19a4878806f00e602f419b891122d60154885809b28f632bc0fc813d0036178c3a188a6817b22cc062806d239a06fc0dd90dd0cd202f45568a611fc61b44a8782390c4e12f43a7878b059a115447c84731ed646ea166d76917d508e685f86a4817b237c201817b017a18920dfc3bf11663aca099c3c72621027645983bf018a01b48e6953280db22cc062813300da0efc0df82390fe620ac16f82d305ba547404e837506f6232c1e3907309c621b204ed635059a0ffc04e42cd9166558c0ab82cd0a7e026a166d635207a0fe211cc1bf02661dbc11982d5047a) (ReplayFast.packedGroup 6 0x16765d2873117362dfc5d089511d2e34e2245c59d1765121e459806d024647341bc80b717b219948b5845b0136005c2458487147629cc25c859317f230048aa87371161164e2388ba51cfa307a25ccbbd177e50445dc448b915a22bc1a28bbd177e2ee45cd940d0dc21e5c79544878cca02dc8b5845b0136005c5ec8379024647344598487178a1cdc38b44879392268433280b722d62f6409187ad040e0e648e688b3090e2fe45c38ba1020e12e2243c665016e45ac22d809b002e11344878bd902461eb41038399239a01b4459847117162e9402582510f2e09bc1388217061e3cdc92c8ce088e3455428084710a265edc39b8b9288e314045bf8bad020e1cdc81d401786f202dc09187ad00da12c400b90e5160a1f521bcc123016e1994468887e824702dc0918487121e59b40368665116611c455c83c70f061ee41bc8251091658cc1ba8217274e164c5fc8bff170e455439783a90b5609ac1878497093e11340de934726da386a2d5c8b317f226644cb94571912026c71288128b2702dc091848708e20f1c2458375042e0de4128866515721ee43c1966d1166162460e8b8b00960ea42d584bd29b1122e33288d1016e243c03688b3292e10dc8b98593067a07b424595390dfd1626128806d22aa14bc5c68b910dc22a52297c50104a2041c1d48e3725ae28ec456934286f302dc0918665090e11c455c87b90f0659b4468806d11662e945d3873117562e848aa872f0a023cac1bc8841117e2eb2243c7bb0796081a238c06d116611c420ccb9f08322e92238c0b70286048cb3688b3090e30745f68b9108e22ffa243c0b70286048cb36806d0a5e121c5f18f1117f514be05b81430246199446888b317ce2b1cb838841117d121e39791550a0250e45388a1d1c6e113e5c28f11171910663988de4882f1cbc0c49670865f0d141d8832f170e2e445bf83958a021cbcbdb432f868a041c197872f1162288c4e48a33072634e41288ba0865f2eac2898bfe828f1ee42f691cb1f6217040a342b39c522efa090c06b116630746128bbd17160e7c1598be708aa09d47a084170242194a159c39f116621ac236916b12462e92091c0b700da199445986210c4a12f406482b3065e30745f38bbd17b245ac5c58ba504a2088c3c581230fad0cbe459806d016e199431280c905660cbc07b8bd910b22fb4467858917c50cbe459806d016e199431280c905660cbc2ff90bf072a2edc5f685c9170a0d143978107089e22c21cac6650c4a42fc459806d016e188406482b3065e17fc487841922d601542438acb2f2a2f0c5c08b9b020e0ea4128878b0a5e27241c98395069e0d4423184610c4f0efc96b452f947629cc458863f2ad613dc8e544878bfe0ec41a28055090e041c5bf8b9104461cbc8bd4487868a113c51d88b10c7e1cbc27b850123962ffa227c345137a27241b3839121d6100c22683fb01350cbe05b866500da22cc6148be9177e2f648b583b115422e9c128832e88331b44370937b0e4e1c8c5f481f503e617ac79242b380d609d46f2807b0dc22b8c4338bbe84eb2b7c6128867177902de03688b3016e09d415981391c810cf652d8074856709d43328625120a388c47488ed0a5e25ba13ac0b700da22cc13a87b5043e00d4b1a833c84eb02dc03688b304ea121c6104275816e01b433288b304ea4734204806d11660e1c2278251038109d62438010816f106405b839911960f1c1e883d304ea22cc03691cd070e0acc42391bf1842052c2898c028b3b30946038b990a262f2a159c8b300da47341c382510812079447b81c117f22e2caf08bbd00960d1447c844d0566085c582826f16262bd44cc42b38ece1d8c27580352c9220ea13ac0b707a2106413a8bab175e275c5d94275816e10641e3939d0cca0e64459900307a609f4083834500da09441c989c1031230a40538c3e816f22cc036841904ea04e405b96b284eb199448988d700da22cc3da8387116601b420c86651226235c3c191cd0f6a02dc02c827505660944227859d038255a43ac8c2116b252cc313828f262e0b7c85f83ff2bc10ace03d9594816f02dc12f86651226235c20c806d116622643e282b3128e2cc4036825f0f8a244c3328942928f04e475749438c423114b284899816e097c4898665239a00d402c82750b3b473412f88d70f0601b44598251089e070456f8c1918422fe45c586e5108e0ea4025894311321de47ef88ad11f21134230845b08f2026c07f859d169a271410b899d0ed209c4275830f28f6125a4a1c2510efe226647c8a73089a116c4d0809b04de09c410b830f0ed2125c2b5c4eb28f507068aa86e128d630b40e08b8c889f473445988f7108e2bcc610814b180654a408383a90096113c31289690ad502de03688b3016e0e1e5d78ba5014e2e9a05bc6651226235c036841911661ed405b81398272400a05bc66512264bec20c88d70f6a4bcc45990030a021e0c03688f7108e56dc616814b0e5e17fc0838e29016e0e1c81d4813820e0ea41ca45898a02204a001c0030b11016e02d8898925b016c9b7492b80b642ca494c00300b62f82492c00300b64aea491c0031af909de00182769097000c02d884a8687000c02d83428a3f016c001851e9243016c0018c8e85d7016c00182ea923b000c74d46a78006016c353491980b6000c816404180060102005c00300b6)) (q (ReplayFast.packedGroup 6 0x3a7c13782711fbe0b040094087802e004403c811900b2059c05b835700da11b4459871f08120e1c0d3807b04a2070456f8c1917f230845c586b7108e0ea402580871452266c4e18e9f15c2500c13880b90efe035418c8313075d021e1d48a8b155a49244708c7d030a062c06a8086834f04640088913078e23ec193844d209a109487394a9092d059e5ed80108287290455686970d2a41842bb4119a2ca02dc00b801100f20f1c03688b30e3e04648b5900325e604e42809551146635ec689814301364134212821702ce361a0a1c45b2d7e240439795b68233459405b8017002201e41e3806d11661c7c464867300ae046480192f3027209f45b28107146628ec6bd8d131392050c14482171b0e059c212809b08b6395c9d887711201059e8b2806d26f214ec0648ae11851050e00883c71226005c1248d77276209741b0809a82330f1c48983390df60a3410795d704ba07641848a34816f005c008807900da22cc38f8c090eb62fdc280809f22ca253c607809b0e5e5afa04fc017002222cc036871f00b22f6c05a4079878e0c048cf84f28023005c036801117ca22cc9784011802e01b445988b7016e004404f884700f1004603689e117d22b8c00888b3002e1c7c6188123177e046461684f313ae45946144123873606344e186ea816f004400b806d116602dc22a85f11a862f9c09184550e3e01ac48284231936059c5f88bb71c76394c1a28a231ff228cc1b74123834e048c5db8e4b170a216472041238022005c08c8a9722ca13ca08cc66f121e1ee40a183cb11ad02de008866f00da22cc47c8841108e20f448787b90bda2164294403f842a03a2008c011116601b400b871f007e046412880b717f22f8c5fd8b8708aa1b844098e9716c90466459806d083102de459801700da1c7c008803f016a2c843cb80b715be30645c58be70096240c9fd8c2100d6309435b8119183a1cbc26797a504ee27640744119916601b45f384550f5a23e442084b12f8502de058844e816b2e8c5c48c0917ee02c63cb852e807f0044459806d002e097c01f80b1016e115405a8e29181502d622a806d09961154459806d002e02d41ab93f9194e04642018f4a816b041c12f88b300da1c7c7888ae318522fec5df872f0f1214041e5853b246238dc96b809b1466094c21193931af6344c69e8c310af24c942678ceb016a1d3a05bc71f06de2b4c5f48be317ca2fb45198a370dc21404267872f0f122a546bd8d1313fe3a4c9a7874f0ea6094c94386b9016b0b2441f40b1807e0044459806d002e1c7c8b280b106de2fa45c28be5176e28cc3708e4b068a4a2449881a71c862fba058d165007e004400b806d116611540588119016a132c22a93f9056502d656d8b890bde2eea058d165007e0044459806d002e1c7c035890502ce23b44c3840301621d6ca1b40b188aa50a465384ca807f097c00888b300da005c38f8c1918122e2c5f38bf908aa00fc60e9165177a035c13a8167130e1a3c04d403f98322f9c6048adf0e3e133c3978789095e01ac61286b70dfa3a0430a89d924da3d844088a29069e2ab4a03883e802300fc07b801100da22cc09180f71aea004201fc673002e01b4459803f079a02c448788d70f5a01ac03688b3016a11542f88be717c62f940d38e9317d902d6459806d00d602d405b8be71c522fa205bc8b300da02dc12887ad0f061c7c47c885d10b6072456f8c1918122fe460e86b70e5e5e944ec81eb1b2213ec3e981fd0412000c09989e9155a501a0f5ca6b1a7a501c3e9817a839322cc03680b70f061eb447c885b10ba094438f8e2915c630a45fd8c0b0e5e5e9428092d70dae042c36586c902f706fc07440b18022102442393fb0e3e2f9c5f48b9f17c61b841288501008d00fe03688b3007e00442048d15068a211c09193fb17ce2e7c5f18501073a02c2091c45513c2029c5f340b7974a38a45d3403f916601b400b871f00d600fc46780b5016e05ec397812317c62ee456b86fc8247048c1598bbc82f729fc1304123868a1c7c39789e714ba23ec682875b0dfa375c67540b788aa3da45f38bed173e2f8c1a28394816b30941cb8e29186100fe487806b00b219cc00b806d11661eb446b8399016a337c67090e50ec612843f9803f1a86048c91a80b6807f07c40358673002e01b4459817b029a4ad44488a47007d05ee01088b31f3a024c80a94f482474d4c1a2809b02f600cc4e08d6b25ca5b04a8b80290e8502d6339890f0f5a235c1cc806d00d6005c4598b05016a1fcc01a8829024638240648ff5110e0ffc91a80b702f64b949a940b58f5a243c00b8761016a0b5476f823f0bd6008427641238ce6243c02c88b3106e20ac0f8823f029a04740e48726816f571413c40b5921e1eb46ce8b05002e1d8445084ed108207ac010823f11b2145a00bc665016e048c3d68017016a14b43b08b1d09c6214a00bc01706f202dc09187ad040e0e648e6890f00d6199403688b300ae0f5c10f8035106e1894105819f03361cb444885e5112a1b4437f82871b16092404d8d43198e573c4e089c70066287425c401786f2048c8e680b70cca01b44598bd922d6121c2ce8251002e2ef45c08bb922aa14041104017916601b409191cd06f202dc5ec866522d601ac24584870b3a1eb41038399068a32b44e089c50066330404d80170b262fe45fd97c12711) (q (ReplayFast.packedGroup 6 0x453c7148a332ca6288421289d48087004403688b32132010c21282e68087021c4208079078e4c4433489112c660dd4064804300f64a743f980a3274e1faa03dc079078e4c443348cfb0bfe00446068b8900f6289a021c043253a4092043c079078e1ee4488941f2b62525c03a94e30932020e2268e2880f301b44598011213201e447b8911078e01b44598011213221048dd927711f61094188939b089a58cc1fd849903362194061856720f501e603688b30022426447b8911078e17fc03680171166004484c884100f2301cbe086b100f6294c69d8d8d01361134212831a80f71ac403688b30022426469e8a211d1901e648883c70bfe01b44598011213238846c68a33089a116c510809b18fe0d846e2842502ae409c1fc869d04220b3c15a855120f501ae2ff806d002e22cc008909917962f04358806b00f22ee47108d8d1466116c510809b0d2a155473c89d50aa22f14420842920f501e643586b10bfe146467d8b81229e28cc6b3935b1c5247245108a5510ba118c0cb86952292286c2bd406b8022558200bc06b116601b40089099002e3902023ce2117f500ce459806d0022039200bc03300d6004403688b3002e011c21191bf108e2022023c011116601b484c82e68067241c22d8dab0135005e459806d2862004603688b3002e1c7c008803300d64cf4708963521ba011c180810f00f6263430980791982052c3ce89d30a7a1e0c04189011d4a1cc2041c0330022116c249809a80f700cc03580170022011c180810f092648d203cc11f21ba28444588583143a26f430d8cb504462e943989054808f00440198e11267a43740359635122622cc03680170e3e4c8c8cd92631aca100c3f9809b246a412c22d88b1120229ac4de86d10eb64684aac8b2922da45c44164033916601b400b871f00f200cc12f807b010601640b3848b010e0d1404f8797008e1adc0e48c18813f2fe45fd8e07170d021e5de8bb901622e02023c8b300da01e4019808304be01640b3801700f6122c477809f010e094438f80b717162e1c197850108e21eb40238841096102de128825f116601b438f80d7016e2fe47af8d4f0c2e085c51290e519da164a05bce4b01622fea04fc25104be1c7c25f81eb15be30645fc8bbd17161adc372834501ae012c4df861701fe12ec512408784be46aa041c0111226020c29e80870a864f82043c011010633ec0fa83d30cde00cc12f80791226005c4598ca126925cac7fa82d7093a07ec200408380f600cc128825f00f2004400b806d116601544778083023604e49ce900304fa041c91c9054810719bc48987b90bda467c8e58147055616fc248872a80f700cc12f807900da004448988b3002e1c7c604875b1776027c1a2839d00f6330c02a8c831382271c5118a1d0e5e18fc60784f72396046a03dc3d319f63fdcb55403380f20044459806d002e1c7c03d8c090eb6305c5dd8ba30602253c5fb809b0a0200cc519863680f701e400888b300da005c38f807b183230c45d38bbf07a20c045fd8501010621f43da853d00ae2e3417d8e37042e28cc6c08cb481070c045df8c2903ce275c5e7407b80f20044489801700da22cc03d830117362e945d9851b1c962dfc1e98cfb1fee0c0c5e7407b80f201b4008846d1166005c38f807b177a2f2c5dc8acb0dc21adcaa88d67028501ee03c8011002e22cc03d8c25174a0f44041887d0f6a14f402b8b8b05f6035c10b8ae11a3232d2041c1e7200501ee008807b180e2e8435b8e4b170e14f407b87b525e501ee370834500f201b400888b3002e1c7c2809551269e527c0808a330e6e1cec6c0807b188631245d980350f6a1d8c29e82170fc501ee6898d5714421b8435b802515c2500c05080d9001e091c507897b010501e600b801100f2046402c8167016e02e4459806d0e3e01ec5b28a331a26355c51d89c9144206146fa80870f2e09445fd8c07170e1adc5708695020e0ea430a80cd072612942be834f0f7d021e00b801100f20464467878300b2059c05b80b9116601b438f807b16ca28cc6898087174e2ecc28d8ae10c2a032425e8806830b005c0088079023201640b380b7017222cc036871f00f62d9451b8cc11466344c043818517422ecc28d832b1d2618540d38baa830b005c0088079023201640b380b7017222cc036871f00f62d945198d131aae28ec4e48a371982021c79c8185171a2e1c5cc8b930d6e162430a81a7897a52ea0c2c251020e0ea4409839308c61184456834f06a2189a05cc07b010e005c0088079023201640b380b700da22cc38f8adf18322fe45c58c25174a1adc1d4804b0f2e094405c97c30382085c13789991af6344c30a91ad097a069a05cc7970d6e0044459806d002e1c7c05c8a410d2e24040ab844d08b631fc04d407b810e005c0088079023201640b380b700da22cc38f807b03d62fe45d28797030907ae370873117f607260588b8c830b22cc03684bf00b2059c60c8ba50dca06120e0c011116601b400b871f21ca413460e8e3d24d9061612888b317f22e2c02583a900da306456f886b00220f1c2368017030a210442e97c303822ab44cd826f04e20b0419141c1916601b460c86b717f21c7c46e88e10fe6100c3f4853b2bd2069ea5d8c1c830b1adc008801701722ab447088f918fa100c226809b2c6603d463f40b984a2012c1d48a291336) (ReplayFast.packedGroup 6 0x4264305866d00862edc1a2806b00662f8c43591cd118e2fb45cf8223073a1e2c5818189123a0b0c6d240479bd6002a021d615006b004400388b3002e3a1c005806d213222dc02380350086017c5738bc10bde2faa02fcdeb0d6201fc5db40478022001c0058b851bd62e3a021c35700160044003806d020e00d40218deb147a359c2ed40439e222faa01acc271bd62fa2005c011000e01b44599099157d001e00383d3023e22cc00b800b184a00440368e8f1832426483088fb1fb223dc04d844d183e2104423814b122233ec01a840328f610a4470881920f62a9c2a8921b0b1e2794a0d86951192188438f40359f420aa457783fb0932409c0f4907b24ca01d2003c8b3001600440369099000e2ef41e380351222418447d809b089a10941c483fa806b22cc008806d2132440a003c00b11662e2c00b8c250022306c0368e8f18320d5c1cf8007006a344c69e90f917ba30248e686690242400a01ac8b300da002c60c80111836484404d909911f63f6447b844d183e2104423939b15de308412e89110f7200d48b586fb067215044534035801622cc0368017184a004460d909911ee211c6108c192422026c42088fb089a3f6460f8fa1068a0d5c747846d174a2c148728c1d0446369420e891c800f22cc036800b1832004460d921101362e2c1cf834506ae42645fc8ddd18423f6447b8c1f10824e6c188803522d608fc5d290e500961e5c47e8c1d0e0e088c5368007181100d6459806d001630640088c1b002e3094908809b21322b7c7478b8b17f223dc42088fb089a3f6460f8fa1051e3774610831127363fbc17b8db303fa0e7c1a28357118a232433c89631d7e08fc5d2830f21ca0944025879704e223f460e89991446088c4ad8468801701b400b88b3002242640218357068a011c0058c3b006a01dc5cc80792142015c245805f04921bec0f240778cda19d41be8c1721423774707949f00ee313425e87372976312201ac011002e002c61d8047008601b44598035180e01e45cc8cfb0fe101e60088017187617fc1a2914f1466344c87c8c17239a42a46214035987617fc1ab90990a3214049a78c43006a122c8b587f0806b30ec7da87f08017011c021846d00da22cc00890990016027c01a860b0cd219b45c38b8f158601aa01ac06d008e17fc8e48043068a22cc008909902023f6404f846d116e00d4050837f0216042417b80a703fa052c114873b1ece01e42808a99171d028602188b300da004484c80471fb200d400580a1073a02d461a8ba912c643ea05ac5ff068a484404d80b5142227a450f8aad214d02d62ff88b300da004484c80b51466509c31f40b58bfe02da050c043116601b40089099068a011c2ff8fd9006a0284908809b016a02de69e8a21214d02d64e08a33072618fc3ba8e788143010c459806d002242641a280470bfe3f6401a800b002e02843a0872f2222288c8b589c12a9e0e4a050c01115ce22cc0369099068a17fc7ec8c33239a2ff4280863f146634f46c08a21144623744708d590d2a029c2bf841f125900d604f800b0086011c2ff834500da005c00890710d6218943108b8f01da12f40508c33006a478c275824301c60a9c03a40a18e821cbc88889e722d6158452e87d71751027e0218047068a01b445980112132041c1cf85ff0c724d6c5198a3b144627243b8839280ff0d142ff8fd9073e047c8a780791a824d6c519872f108e34f451082ca80d71ac40358a331ace34f452a88e117ba2332035c3450d6201e42ff8f89263a28f436d8109068a363417b807b070607f44db89610452080c9518369083e0372005c043008e01b400b88b300220df4035800a80f7295403f400b88da426403d85ff2392002c60696bd17ee359c6548d8d1f1e06ac23082a48017021c5738e55146637740054087814217fc8e48345020201e40208db50e7608a47c682f703f901ee2ff811f1c9619e405a916b01f501ae008806d002e0df402180470bfe0d141ab846d1166426403587b919f628fc908809b1fb201e4397807b1cfe303c608894f071501ee008806d002e0df40208b89172603cc5c840798bfe38a451189e908c628cc529914f00fd01ae021806d11662f3c0538047808611b403680171166004484c8c271862011c38f837d18163f6473f8c2b171a010453184bd00d633ec87e406b97f617d474994bb1851011e0368011184e010c4599099008e2fec2fa850100d630a43d6844b171a015c289900717a62e9a035c06d008e2fec2808011184e22cc2fa804321324d3c73c8841199645545d3866d082d011e021801700da30c4008846d1166426433491cd1852275c6168cfb22d60ec45c68ba71246094438e89f2808722cc03680112132010c5df83c700d6011c8e9887f185217343978c2717f605d42808b8d211239e451b88411982332ca1c8ba6808f005c03680431862004461388b321321c7c6058079008e28cc6b38d131a7a11aa03cc01100da010c605801706fa22cc38f8bbf00d60f1c618909919f60f045c68c2920aa1cbc5e8406b80da004461388b30be9010e00b80110bfe01ac02180792b7e021c8a6914f00f5021e008806d116642645198a21064e43ec212947c80f7211c0a54079802201b44598aaa808701b44598011213201e402188f680f30044036801700f20f1c988866906fa33ec2ff8c3b1732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3052265c007179112fe0038b968973001c45a44b7800e1f2225ac0070f8112c60038c40895f001c3e342d7800e31520fcc007187211b46f286d10daa001416b884126be07e4b8d42d7800e30e46278de50daa001436882d7154e272c6778bdf08a2101c8cc800717be175c1f442d7800e30e436a80050da2313c60a86c11c3a35445e482d70135124e00395191bc906c657482f7037d02ee34a869b036202ea248c6250c5219449ae448d9cd62f0a245c7bd00a619c49d443a5800e523c1d28bf2890f001c6118e5b17bd11c60038c23180a2f248218c4088d7001c74f88bb1929114e0038c4f188e3104b909136889f179c2a4444b869600fa140c2810fd5031e06f80c687a31e1c3c98bc307a22ee210fc21f0939108e6668e70883314042ff8f66802f005c357869882331f6c08c87d8882f012c92e4409868639e2108c2111f5905060a09284840f081c14c43fd8b8616dc39243d793fe152a1e9d01700e9011e36a8005000e1b440238e8511e1026e04d8bde807f155c2a9803e877b18a436684eb0ebe5e421c8d08f1f4220541de8390816704cc9ec40af816602ba1e8c66b1a950f3600789888797087411443c78ef21dfc39c8506822b045425643c18ba24802120c42506f60ddc1e18240846b207411a979109d648ca1decd5b27250ec632794b2873b06fc564853e873701c433380ed0c462df4277432b8a620caa072c53101c9046e48a901f0235086619c8218872f43ac08180ff01390e562f687af113d0e461c887e885030a043f4439187f60a0615782a90502006c2b193b30be50afe4868d231f06125c0f982be871711948ec438986720f0c24b432f901e04ca002c005065d0cf6039833d2c0218821c3cd4701c90dfe1b9862486fb07d433391731619053694a81bf0fcd00160038c2f029a2e9c002877b18510016002814d800e0df4617814d18520e9c1d6837f17d22e345fd823b000e30bc45c8eab0f063754616414d86fa001c617814d0f3e2fec1bfc007185e0e9c1d68be9008a2e321bec007185e0e845df435f8ea20d7c46f437986725082002c007185e2e9c9108b8d065e0ef41db8be9177e22e43c187a70f5630b40028bfa86df04241df418f831e10821b0c9ad06410cbe00391b88657188431284e501ce01d2193c6cd0c3e1da218dd087117907ee0fd83fc863313aca3d8fd4860f189431080ed09d62af2133ca55155a3e3c38488dd11c2099c2c284a6860730542fc928886030954229838e837b17942f5891503b2525c69681bd03e602247b242e7810a26c216bd2bf0cf50b56a3b91ae859f154c35a869485970f3c81b42c98672547a15ac49511261262159c6c50e250aae8fb88668513115435342798fa646a40df427784522822057c0af072109d600d85e50de64f2a130c01f0829097626787a320c5096612c825b060e0c24847424f8452269a121ca331a26298c30b84c90b4d05ce0b983fa83c3090c0f042478b4606fcbc6424382fa260a119c5d500ca286a117c345049e32b2110c78514d62a246ca8fdf0b3e08e48c0421f926a1262109c4b70ec1083e2678d1f232d082e7d288e0840f269410442038fee29e4556906d0d0e23720f5c0d101b200fa0f3d3e9299a2ab434989e883cb2ab476e41c9870a36420e0c5af17bd064e99e943d1bfe544485c881d1902208c84580f10122120c43793a7273d062632a81c10caa037499e943d2a2219540c9943d03122f7c3b588ba8383037499e943d2a2206240e0910b143107061e790b9287a23c43108625091a348c26f84eb0b1e038c3f78dbb04261f0414241a78a1e3eda0c9c193030a069a0d5c0e3082a05420d3d68523a2348a0c9d33d22150616076818483131e0c0c4881d0ec213ac69191ae831350f462a4185879e16320bac25d23ce436a0b3c1150a0d053600391068297088c1a2839d06ca2ad46c088111239051eabc85e50bd612d400d41438d8a1b1c0bd41398f521fd428a8dbe82430ea4656411b9a4623ca08cc2950522147a08ac9f503f9043e04a80930a22008412e40fb83964d3207bc6c70e1503ce6bc88f081cb023431240dd9b2e3202066cc390da21b543508c2e810f13ac04340b9800e313a05bc415029902d6078912100e902961fb8768814324346b2409f908e24ec47b40338e6e211c8e1926b05de00ccae4408790521d9203fc22d05c901e69c98ee880ef064c169406d988e0e845e2406b8376237202fcc4f1a163102023c3e1008e0294a3988e728ee38ac3b08e8b09c203e2023cbdf08622f2402f822f17622f7c023876f1d923514413806a80bf51cc473876e808f0d141ab825f00222f7c10b805f00da100ca3b842b008e2fcca4c8c4b292602941878e131c3e23e2036cbdf06ae097c478805f960a51cc418883311ce017c11f406b9e4e3dfa02fc2332b3e0ffa023c34506ae097c008840308562fcca4c84f08087175c4f34041822a031a01ac803100203a2019c6771511005e34e869908d21acc09d4011a13a5eec5d8400b846a482a003c011002e001c0058033266e30ea019c8b300da004484c800719d200d408f800b0022005c003806d116642640238ad317d22fd42ff803317ca01040438ae1176e050c06483cd1ace0ddc718840317c6390447086750f722ac452c8658806701b40038017008e2fd45f48ad3006a047c00580111166) (ReplayFast.packedGroup 6 0x3d9c91385010a0a058a109c5bf11f5002600486fe84231ec44c288a106160c141fc4201a8e614bc23787b11eee19dc07c82130bdd00263f986db0e621b5c25882e90012084437c8529099e1b6c7d584cb000e14f405c87370a7640e47998fef08c2065c0df8209141e00d4a02841f01b22ab455789b722fe27a453d836b067e080472446ed826640e47998fef08c208222e8cc7d013507760cb805b141e0772108c00704221b3a1b8c5bf1fb10846279809b0a7e14a439b80070012133c174853d04a21abc226846308c208446998fd91cba17e42fe85fb0bee1b745358a73041207f402d8d8114ee272450389671c920a3c1009331099600445218cb50219084636b84b109e6026c29f87970a1e1e4428f875f0f060ba4357846108c6113400484cf0a5214f429d87f30422132c12280b90d820dc406c841f15f50dc601a8f33037d0846236809b0a521cdc00484cf05d21b5c258853b0fe60d5c21286ed06e24fc41bd823d26620fec54182111f0e02e42e888010bd201d40bf8171094e19fa1b8c3710ec51bb604d842500121b5c2588dc506ee1d6c376475f8a7e0e641d48011097e1d6ea0f90048013002436dc09b09e7001c63e400989e602e434b86d709620ba429e8529000e1b6c0048f5509e11d4e12897b4801302e440187f30ea614fc00487168ea71fcc3d887431eee03e41e6c8f705271b4433b40098c5a1cdc3cb971d198200244c6400d851e4cc2004c60b0a760f34004800d05250f3639b83e114d629dc47b90391e661b4436f82070dde1f7a103c2ef040d0a4e39b8609079a262c50592551fb229ac36f86dd14ee0a4c104474389c61d82279c6ff0fe613cc398c42b11e113ce04d86ff0dae12c429e87f30c8223a448588f10a3e10ec691910b09d618a431084f3097e44946ef84f089e7047c85f84f30ced190629e86d50dfe37fcb5944f396e21904279471f8ffa147a38ece470a511c5e77e850e8e2710c41bb83750ddb03d43764707a386147a174c2e90dff001c367c57f11f113862bf903885d316dc3f9834509961094478834509961b5c25882e9078a10947d587f300160be480284e10ec214fc37f84cf115e22b429e852901721b0436786fa8dff16dc1748a850de30d1426542e98de21b5c25885b7068a132c7d5853f097e11b429487f31b5e02e434b87f710061be437e83a90a7a1b4436f86dd0cee094437f87830f5e1bec2878a7300962684138903905d20c8a37fc17124e91bf600388f68df71e0c79c46f1868a132c2db84250de21be629e80071e111bc629e8345099614a436b8351069e12c47ec86d10dbe1b7481c867708c21bc237bc6d504cd1bc602d80f509424fc407c46ef8aa217ba376c3ff1dd20842375cae91ad60822136c093042209b236bc7410b121b5c29486992072026c81a857e8db7155429e46d78e821a642c487f3000e0914366cef70a6119d633a856900351ad604d86b388a21abe81c85288d5717bcb2b80048d53456c7b696ff0ced1a9e2bf88fa8d4b132c2e68f168d433d5429441db8cd635c20eac1db03aa05ea34ec15f02b605ea34dc7a5175e1eac60146998a52147c3fa84b08d2f14a43fb851e807f288413d928906a200fc05d46938d6e17e469e8a2127d91a3e3b087690f6e2c12343cdfd0ee600420e2c1c500351a0e45e84ca8cff17e4976931887470e9c1d1853e829f0f3c24f819f029d19f61a38fe48cf721d42c288788953199c33242438dc2090a192c4a9064900061a48000817722bc05d42819eba0a0233cc06f19e10076341801c8ae71a0c2b940058d52001233bc6a5000903e607c800482df05bc002416b82d600120b8c171000905de0bb80048acb159400246758df20012339c6f1000917d637780048ae31bb4002456f8ade00122b4c6f7000909a62b88004828715a400240338f1e1fdc42185d310e62a2453b803311ee1b7c7998a8b1e7617d41948269057a050c9ee466f90d60b5a121c5ff0485052e4eb814a82471154091400180022352336d37312410dbe085836e832324540c8466980e22a92332c909167916063fd97ce8457198c11542cf8f623bba0b1c58102c507ae2fc82ce805300a40f5426da40e09b22a2c7b30a8900ae01588a4828b1edc0a2402d805a21b232cc02d0f7d061633581848c871edc4f5463f8786190a31bc82123ad189e6d484ca8c475d7c287461bac5e12c2309d751099d17d66d8853a8be7316c26545f1a13a14fa2f7c6a10009176e35580048baf4ddc00245d58a3e14f4543850e8ba3228c44f83310a29031e20a80c6800f001ca9f4303800e0c0a036c00700d917360038c568023001c00845c9800e1e822dfc0072a31033600380cc80bf001c02f4043800e010a0e0c007038116de00385d680b7001c02d407d800e01f22d7c00720fd16ae003923c8b4f001c64645a3800e5c6a2cfc007219116760038f9a8b27001c8a2458d800e3e422c4c00711c5160e003916e8aff001ca4c457b800e5c822bbc0072b4d158600395e28a97001cb0943d9800e0f622a4c0072af5150e00395108a83001c86b43df800e0f7a29fc007176114f60038c388a77001c57b4531800e2fca297c007123d14a60038c4687b7001c1ed43dd800e0f7228fc0071895146e00389168a2b001c48d450f800e3012279c0070cfd13c60038c2289bf001c33e44cf800e)) (q (ReplayFast.packedGroup 6 0x98237dc65f02aa3fd40028e1521ea151a184c6890f7a0ce4184813e8db71ef419c8097027d1a8e486872c8d0f37f400885cd0d0e5d3401b80fb0d11187e0b880048be33aac31145bd8f221e3429f43b786ae0edc2f845058a5e23b2237c46f09950ee668786a30c92487433184c5117a22e41dc85f2898b14a428f85bf0ff90ee61dc8c611729113e1c583fa853f02344688933053e52ca1f6c229142d09c607c867684334d6c278413587f2026a055c6e12aa100fe28780358f2e0e32015c9150431002600487f300561b6c01f86ff0a0a384405c8697000e00d413884bf026a245438380ab0bda0e5445482ff003617d42de85ee81573eac29f8251122a14a428787972aaa29c453989711342093c1878d9d015504d67d5853f084a14a43c187af098a143c5398251134204d4038807304e212fc02583a904de085c1bd80f5140a57ca138c425122a07d41e286d707161262127c04b075209c209ac529098a29c44b887af122a02ac19b833100ea1c1c0f986d7003502ae2878fab0a7e10941f6861f097e073c0f9804b075201d409a823d2cf500d62658345007e1bfc00486db0a0a384405c80070a52200c34b83e10056133c29d87f30d5e113401a86fb097e45c44dc8cc114f6113c0f984c50e6e341c2fb84f10ae219dc2f7824f015635cc27b864d0cae57a48ee44c58f621312227c707122a1b5c227801b28f60cc46ce849d0f620f72383c1770ce619da37dc91503ea1b5c37d801b0ce618cc39485eb28f51bee01c850f03ea24541988d2b22e6367403e865b0f062b3427846d78bca17d43944035807e1abc2318461089a132c37f80090db6141470880b90d2e2454294853b0fe6100c20f8035037e166c22781f509ea006c319c17707f5113e48a844f0036144c0f684e187ba1262227c331092e08441ee426589962454008839f0f620ce425f902907161dca127c8ab0bfa17ec2f785510fbe4ab4102824e81ab0b8c14c403f8a52035405a86db007e02e4a37800881ab1b6c01f80b900121fcc21588f2807f00ac26785f90db60f8400485290a761fcc0dd869710061adc270853f0dfe245406a803512ea113c13281f304a200fc5358e5d1ae61e5c27b850f0bda22a42a2833716d90996294802b0db6133c0dd86971006138406a853b006a25d437f800700121fcc29483e10bf21adc29f844f122a14ec1328251007e51ec53584f51cba35cc3cb850f0ebe0e5443485c323fa5d3432b84bf09e21b84319444f8a761bec01f8a6a81ab1bfc003869700122454270853f0056133c35b8529100606ec2fc86db0a761fcc0bf87370dae01d42f580d504ca1e0c3d786fb1a66143c5358345069e2bf468984cb09e2004c21284bf09ea00f49e542658bd614a439b89150a7e17e429d88a9113e0cc4417801b0b86170480685450a1e1e5c57e8d331e7213c41a78a6b2796344c00984be81ab17ac48a853f099e073c0f681f5097e01541d480d504ca1ebc27383951152113c19885c100351b5e48a84cf0bf201cc19b861f039e07d425f83a901aa099434cc5ed1dd9099625f84cf04ca143a30fc9151a56457c4c2814700362214a9c872889c3001c27045138f62245419c81ed1b3a457a270c69703761ec436d80090fe61b3c48a83391a5236744c2947b09ea1b5c0f98eea898b1bec29f446f873e12fa150c7070a5100ae294802b09c109ae29480b58a3e15fc8e1402b8a0a002401586971c2202e2015c02b04d61882015c7f30a0a09ac237850f001214a4327866709e212fc1508e6d0172200405a84c5005502d628080b11c6e14fc519868d28f2132a015ce6d017222bc30086030c52032401580b5099500ae08389150a1e0e7c01589b3137632244b88cb102624bf4226804b039e34fc29f402b9dea0da410b802b0d310a8633384bf0c9e13c448a82a111d202e430f84c5915e22ac33384bf0c9e13c448a84c50a250a8633384bf0c9e13c448a82a10162144e10c853e8543199c25f864f09e21ccca3d94970a2602e2135c50508de00243f984eb0e6602e4150864f0cce13c425f826b0c3f51eca4b85138136132c012839f138221c2135c667097e193c278861f09d6143c13595e50996144c34cc6d70a7d0a86282800908de1fcc34c84eb122a143c294800704d61b5c29f879704a23ce453989c90ec61d6c3b3807505c224543ae81ed03ea12fc1d48da701360a840a3801b110a54e4391476783e61d7624d8727089a38ba3adc915066e226c84181f30e591b5e48a82c90f620ce438d8057130a0c24143426b89d624543ae826b06721c6c167898506164002135c75d042e13ac27189150a5214fc3cb82511e7229cc4d0826b11422614185849b092e07cc0fa927507b909ae187833704d601d41cc84d900211a6629480090a0a13ac237947b01361b5c34c87cd18f91b5e275949728f6026c48a85290c4a51043688b2d190a179485f8f6d0bb51a6627587330172525c265947b0136009453589c1122a143c3f990610da21b84278869901fa193427b8db72872170438d853e8d33132c48a90eb073e162664284be8a0b00243f9850488df00243f9846f0a0b162467c869888df49c40044419880a026a182c5bf0a1e106427841ad9dfa1ec419c81ad0ec10ba634a92430e15058e1bb837b04760f7a080c53d099e1ab42fc84f10b7e160cad6810114aa) (ReplayFast.packedGroup 6 0x2dd447f87fc85fb07d432d82fd03410c7604982bf0aed042e04982bf0aee0afc033850f0a3e17340088093041e0c7429e85d30b3a047c3f9825f27ee042c4fd8a891ce23fbc4269635037e062449e858d2a79042e2e682bf041e024c033859d0a1e132c1a2861b0fe6288c2d581890c261634085431d83ea196c0d0857705fb209417e410b9af6344c9fe91968213042c084805a841f0afc278851f27ee35847c685cd057e11b4008825f0126186c265806709e20d7c2ce83450a3e14ec08f87f3037e08244af89ad041e1cbc18e85f70c02180c11c821d0ea2299c6bd89bd151221ec19282c300c2520c1b5431d931a32cc783875110f60894192420f8b9a0afc04980670b3a143c26583450a3e14ec30d87f30022174c2e7853d03ea243426282fd0cce01f4309858d1e7e16ac18e8c8101a205fc107822502650d7e28f89d70171019e00882bf01261734033867103424cf42bb41a183ea068441a4067857e147c26580930c361fcc00885cd073214f41af806700da58d47cb85ab0b2209dc2cac6d50ff909de02987f30442133c33581db0c4201d425e833305ba418c1418a5d049233b47cf42218a3214ec2fb85fd0bf6027c1108d7b14ee3d3c3a88b75043a09dc9a24591868a288c4f3898d1e7e2a2452e8a7b10ea1ff463e87510ffe1f6c5ba926b030b087447f40678b9a004404982bf0aee147c1cc8c8100ce06141cfcf0d0a7906160c281ef00a6037c1cf865f0b2e1beca5b86470ced0e7e2df85ae86bf024c15f866f0a3d0cb66bd8d3d06bd068648684c51072165435140df82e24a0c0d080df04d2001217ec90d0d4619a42ca8074857f0e8404986271171024e04983a1057e0bf440a91be85fb0afc04983a128190afe47c801105fa188c3db82be85fb024c1d083990b9a37f4226845b176a1d7441b81ef08520ad215fc0930742004422d8bb51bfa17341cc873300a60ce441b813f03de10a432542618cbe014c2cb85b102aa006c130819f0c95024e00885cd0732132c1cf84bf01260ce441b8829102a07bc3bd86ae8127132c1cf84bf068a0bf400885cd0732147c15f80b9012614f428d85f103d207bc00d92df065a01b4b1a8f091fde1ff431986d11d6216442f745f1857e024c28d853d0172147c265834505fa00442e683991fde17c4196801b0c6612642f9845b013610a4a3d92df0b2201b4b1a87fd1e121b442f745f38a7a470c47d85290da21b542f992de8c671fcc226838b238623ec47c8d6b013614a436a884f02fa082420691a32bd62d0496f897b134a2ab479e817f136e44c41b545f18a7a127c24e82df089a0e2c47d84490da21b540cc86768127147c265839f097e0bf400885cd073207d4049801b065a17c481f84948be3147c2e282bf0fe602e420188df15622a9c55685cd09960e7c25f81f505fa024c00d82e30a3e0d14214947b25be16542c8806d23861ff41c184630da21c94333865b00fa184c2788d6313d245fc782873f0bb6016c0ab80d11299024e2e6851f012617c440f947b0b8917c615f809305be132c1cf84bf0b9a07d428f806d10761ff42ca85910da21c9432d87a28127173400882fd09960e7c25f851f0be207d41cc96f301264b7c03a806d0b2a45443fe809b0da218cc3928f050cb613c2049c5cd0732132c1cf84bf03ea004417e851f0be2024c386865b007a16c4a5884c08f1b18cc04d470d89e21c3422d8cbb01351c3647d8e290da217ce0b586768be30e2c2e2d14301350afe40e9237103a01b42e696351062147c0088399057e011c29e45b18226165e32f8dfa898b0ccc16f951e85fb1e343f980110b9a0e6417e85c50a3e132c1a2839f097e17c428787b7243a131440e8d4500da58d40f7854d1eb213c22a6c053012e143432f813f18b21534848830f1fea171c2d888770bb60c0c54444c58f6e014c32187010a3617cc41d84c50b2a165c56c45f3a5be07bc38688fb20c2113404d8429093117c62e284cb073e1e3428f82fd0e021fcc2e683990be24b7c40e80b90a3617cc386c6d10daa1e722f9c5d302fe166c23688f7109e17cc46e8ab114b23fbc152870c8be71ac42b7861f000a55bc81345f185fa1e342e2851f00da58d42f080330171178628f804791f2116c04d80470ff917762f988b88b8b1e3439942fd8b9a004417e83a1178237f40fa878d1f8217c427bc0530f6e178433890910e490bf63c680110b9a0e6428f84cb0a7a0d141cf84bf03ea1e7c96f806d2c6a218cb6d87a500ea17742c882fd0e4a1714287807d09ee1e3c75e47a580e60ccc3bd88f88f47147c2788f050bdd1e8657280e88f3f14f42e6878d0a3e1fcc038806f1c2220ec3cf84f10f0b029c8a185f50ade1e123cfc5cd0a7a384405c84cb073e12fc1a2859b0cb6211c47c846108c61dbc3b586130bf250ac35b8aad240a28a439d8739239e016a21fc43f05951e762b785ee8f1b20dc414881500da00443d885cd0672025c3c68dfd027e1e4677386228f1b0e64265839f097e07bc3bd90388f0b176c0b8809a8ef7113422d849528f6026a3bac70104251dc60b886768edf15bc2fa85ee8ed752cc07692e08ecf109c21494b285cf1b7c36e88f510f20b1493582e706491d8e0a185ee82372454691843f085635e42f5956f29824c2408d475f925e188a3aeceab1f811d6e42088808e6731847e042619cee))) (q (q (ReplayFast.packedGroup 6 0x23dc20988f884170914033850f041623dc033851f0596171c08585cd03ea1b4437084f10cb61c92165c5cf0b96019c05c8c7d0136042c2e687010092004412f846d07320a4c03680091dba1ff447c8aad155e1b441c1846108c6359c7838a7b032e02142dc8a0f13620b2cae4831f05721bbc3ee42cb8a4213e431d855911561f62105c067099602e408585cd048a143c28f804900220e643c78c7d013614ec12f846d27ba002414993f711ee1b94371820a857f0ccc21382a92f650a4e0fa876f07160a4c21396f2852707d4138814328f6037c03a4271ad4e006c33985ee84174f74406880b010a08244d88133063e107c1058878848b019c28f853d041e1b7c36e824527ee0822122c5cd0092019c26580b90a7a004410786d5048a1b4428f850f0ba614ec13886c70d821b1409984cf083a20347d387830b3a31f40c0809a84e317340248067099602e429e801108da083c122851f0a1e174c29d825f0f1e4f74405880d0266404c47c8aaf1e0e0b9a122c6df0daa1b4428f88412c6a23d442587e90fd615bc0a1828f048a1f3c04d828107162742122c53b0d8e1b1433b813302ae0a0440695eb0135083e6ee851e839f404c363923e83971d0c7bb80e30755019e39980670806012408580110b9a0e6419c88b90f061e4c3c386230c36014c1848643027e192c45181ef0bd201d20c4c38111f105263f48311028601d2033c8b90f06019c00883a10092042c0a487431eee038c1e841818e863ddc13841499cd6186a08ec17726be0a02051c309014503de27b826080cf0e842ee861300220e84024810b023e173423683990672019ca108bc1048a2f2c36088e11562296445c91390f0603dc5da811d092a073c38885c711460c243c8411d80221734085838b0db61e4207bc8e1154e3fbc5588a591396116c1a68c7d1f320f9c42082f1114606fc2e3897d0e2206040ef4067874217340338bcb1a4639842e6890b00220ce46cf879080cf184c1d08067178200442e683390092042c1cc86c111c22ac452c88b90f06024c1ea8ee70c460c2409f80a3012e123c130409391ee31a4384406791721a1c3c986228093012400885cd0216019c049861b07320ce40c4875e8093047429e80f70b9a00440858067041e02e404984cb0c361fcc02481cb0c2501262e680110216019c08e80490a7a0e6404983390312052440c901d03de03b43bd88fb0da21b5463685ee82931734008810b00ce083c08e853d01ee02e41cc80930672062428784cb0a76186c3f9811f08da01b40a48a651966298452c8aaf068627ccbb8901311f20a362308463059905263c490628093047429e80f70b9a00440858067041e02e41cc80930672062428784cb068a14ec30d87f3029222340e584cf0caa13c42df829300da16ac20489e914c23cec30086030eaa085c10e828d11f608e4024846108c63e2c10442938732206480e81ef0ef61dd20e5c6c1283a2ab45308a290c2a187445583630ea9052608e853d0b9a0044085806706720e640a48819203a07bc165842903321dec04d88fb24220a4a0a4c0f70b9a00440858067041e02e41cc80930672186c03681cb1a363ac424b814900e6100c7628783226d072e04985ab00da047429e80f70b9a00440858067041e02e4265861b0fe611340e584cf0caa084a0e5c6c128962ab45308a290eaa0d8c30e411d81ee1734008810b00ce083c05c84cb068a0e6404983390c3624540fa87732842131415f8613023a01f40e5901d089216ac1c595ad0d6e1b5a0e5c10b0732173400880930c36019c265834501ee0ce40c4820f2842245426282bf0c26047432d84f103ea02e428784290136009451981cb0e52223c38141cb8da2554208ec33928422454262877303ea062428787f322e62244396807503961794447814f01120a14a2c811d0ae217e439787891e7d0afe0fa866722e65a0403a40f787320044085809300ce173419c8189097a163407b891503ea199c262917321c201d207bc0930732004408580670b9a0ce40c4858d224e0e642e680110216024c03384cb0672062429e850f0c36133410780b90a7613c42df80f714aa294c6b38d3d1f1a27cc8098d8d05ee04cc1c18209056b13f431e40f78b7e13c41cc85cd0022042c049806709960d1419c81890a7a143c30d84c3099a083c05c853b0fe60ad40e781ef01ee1c3c80e852300da16ac20482ad13d2298409d860307961d4215ac5cd0216019c1cc85bf057e3b0415a42bf8b7e13c415f83990b9a0044085809300ce132c19c81890a7a143c30d84cd041e02e429d87f3023e11b4201848f11be23ec3bd8aad15620e0c2308463103229846b38a590c7a01b428e90bd0ffe1b1c16642bf87321734008810b0126019c19c81890a7a083c05c850f0fe60afc20188df155a2ac46b38a5905ba13c42df8d8d089a0e0c68d863d039e467216ec3990b9a0044085809300ce0ce40c491270b190afe1cc85cd0022042c0338339092e0b2c226901d207201b2107c3391af2242c21f418980a61ef476282dd0519042e6fe846e80cf083c0498067057e143c28f861b0fe600442e6810b11560c7417e853d06be062430988471cdd0d7e15f80670a1e147c2e680110126083c18e82fd0a7a186c2ce93f7021622ac26587f300da58d48a88e7108462a2c544821d044a298453b874f0fb6) (ReplayFast.packedGroup 6 0x28cc4fd80491a52143c48a8701003e13c4435811f04be01f49f5871b0f06186c2808d910e5e0bd41c289db073a1ba431e407d80ce173405483990022042c1bc81f500761dcc08d807b28f655bc2268915009234a4420830b1202006c36881c30e4e321439485db00fa2214af4809d0e5e1d84258409d9082019c2e680a907320044085837903ea00ec3b9811b0172132c03d947b0136009453580491a52143c00f84f1068a140481d8081870a1e0203dc91529da1b5c1c5403b8022173405480670092042c1cc803b0172242c051807b03ea083c1bc407b80ce007c2e680a9007602e4096806d0e6e132c1a283048077007c2e680670216047c23680810136027406784f100f6359c01d40cf8152019c024810b002217341cc83790ee609941f8838b267e16aa03dc4f10dc214f43588fef00f50276033808101361734085804909960d14054801f10d602743a0826502024874182409d80ce132c1a2801f09e217fc4f48aad0b9a0044085804901520ce429d83990c36027402987bd1a5204fc762853d05c60adc80997711e660cca04ec4f10dc211c2040c067003e13c43709060803f082c00885cd01520ce4033804902160e640c0812d0172033c0fa8379122a1dcc32d8403003e186c08795790bd61794a3d80810ae21c9a040c50f0f121cbc265809b004a29ac4ed89c1089a18b41a2853b023e053c0b089cf13d20274040885d04a90276302862d023e02740d1957d0035027604e81fd2762259c08641618996026c0128a6b13b6270429d85612eb2057c14782550fda21742b981fd0942259c04e810d2761053e30381612b69043e32d877306f20ce49af885f159e1bd423384c10c9a4f2ca768e09021e2214142401f8cb61dcc48a81f506721ec438d81cb0d0206449af8acf007a1304326814f003e1442067c0670b9a004408580490152082c0c0812d01721f2c28784cb0a7614f40e681e90f061ec430d872f1e660d8c03080cf07023fbc104813313e620441128f44870709a43f440cf819e0e0623091e0819f404c7f783450e5e2ab44f489b714c21b1c20f817f1e6618b4104817d07022b741b58ceb019e18221c0c9a50f963cf40a4809b08b61f3a030c72f1e6602e41a2853b0daa48441c080611a4e23dc5568aa710ba27a430386051fde016c104809d043a25544d2829c87031b5439783631e660e045568bdd1fde0bdc0bd43818e5e0d8c5308381102208943a84381868a1cbc4f49211027a04ec78489ab08d2217414e821d04a6255a1b1d77118de3962199c133065b3fbc10441e986720cb445141cb8f62072a0e6c53d10824d7c42f8c7d03d2044c04d838b1fa207347848176865b0ce490d832d00e2177c199809b18fa210483d433386720e2c83d935f11121f0a196d21b216222243f4418180ce001c0c085d084c3169414a85b8841f046c3b9418980ce02a42e680b912160cca0c0c067015217340c0903501710606033800701521734004806d0416143c26580490216047c2368011031212c43d8818104ca14f20c0c18909623c2439b8fef1e6623e47ec838108c21b4410481bf140e25f40c088dd155e29ec3ec8d3d1e66294c53595551ae6148427d87111aaa018c2ac41818d82060426741898e6e1e241968a6b03125552105c0110b9a02a419c80670092042c1cc87bd06121a2409f8f151146479c12b95d70db617a410594590fd6001c63e813484171ef4321921d00ea07bc13040a980ce0d8c2bb8067015258d4004806d06c602e428f810b0022082c2e683990772184c3fe87b70c86014c10784f10b7e3c140fa8671193a31649d780752e56067c8a1878c841f146426583450a76045429e81f5041d045639b93d30d821b7c36e8aad11f248142398e9f08c204546b9420f8a9a0982054c06706c615dc10783630416019c024810b002217343db8da10c86147c0298399108e31f404d88f9089a0e0c29e851b0b7e1b5432f834d03de051403a80a90743050c871434d893210a41a643838f6e36840fa8293014e13dc13084f0841f019c107436380921734aa685cd066601c403380110216012410582cd07320e0c1b185be8707019c2e6810b0416012416685430b5d0d8e8e8834d091e23c21afd1e72c2d0d3632f80532252165a1a1c53d0daa16ba199c04911d10b3648688f327c2179c691420b8416019c28f80490b9a0b3448691430a86026a18fc56f0715077e2e988470f1e2a2c5488a291d3e0c7452c91cf01b23a8c38886df058226040ef431d9d3e28a4423878f239e185c4558ddd0dbe0952166c06704161734166842b05fb026c16ed1430a3d0b3602488eb04150b067ef82550e7208a212acfdf0ef21ddc12a8478848b11a44da82288417019c28f884700ce143c28f878f0416042c2e6824503ea019c05c850f0a3e132c1a2853b009200441cc82cd05ba1074572880d1f522ab47d382c1136e359c2e382cb06d623dc47c8c7d0da20e0c04d87250cce01f432d861313d213c435b80d109f20a4c11c873f00d90b7608585cd03ea019c05c84cb0a760124008839927ee23dc47c8c7d0da2113404d831d05ba171c16587250266199c365861285bb113418e853b023e097c23682fd05b90c760fa85790d9251ec26796f30a590bf620f86bd1f4e0a4c00442dd8e8e0ebc0998879127e2a2c02689fc859b019c2bb42cba7ee)) (q (ReplayFast.packedGroup 6 0x3c740f440f3850a14c435a82850042038ca39852f0a5214f428788270aaa008407182850a5201c42658531040214fc3cb8cd481db0d1c2348527134e102c09d40e381da0084142853d23da072c07182850a6203b404d84511bc235a426d86510c4a07dc8e886772ae2030c432816b1dee0a9c3ad40e3850a14c4076809b0042038a076c1cb004206548e8947701da0faca0b852e81db072c0ca8021050a14f42988f1d0ca201c40768d6902521892076c66b03b61894a3b80ed01e507a61f5852f102e23c40cf94768397072c010828503a314f478e85308397065403881c30da20a1435341c383d219dc2f7865504c9067e0a1811d0009065601082850323124c29841818136038e2df90a481bb18842728195217e067a010c0210cce038c06e89090bda1cb40f88d7919f103760c080e30042199ca5380dd01da5a1411582d103a222020c0c28504d503760ed80dd2a09038e07184a90041038e0108071038614c42bf82a10322026c07184f119ea03b4b428c81088a0b4462840e3838600842bf82a10322072c03891af1f0a20747018667294e060407182a70fd6074642085168397199ca53862124a238a435541918cce2df40c884f119ea44940e580ed01c6074427741918cce072c1f5866716fa0e6cb428c8128ee38a40c8420fa4a21fba105c57103d3494c2f741d185620cf20c8c14303224e5c07141c38042199c0e1807100223b3418341cb8c420c1c27587592a09070e038801103d100860108663038624242f692932541070e010866300e2004449385310afe147c0e184f125c258dc0ca85c48387132c1a284bf0cc61d5c4e08d81238614a431280c9032a10641b341bb9a8658da0cfd47703124ae44784195a17e06540cf84331d420caa0cad685250601bc1954129a17e083a010c021121251bc09482850a62074457680a88253193c332402180e20a142bf812925c2193c11a86210042478c2759637235e207414681808043188406480710a3e12fc298853b07b6004401088f10806067c3528f210fa635ac6c084ef13ba070c7c240218962132c02b801126ba008454984b5045e0bec29f412980e2132c1a2851f097e143c29884f112a2041c4e089c5138e270c7148d81139a27fc50e89df0396470c2948129235e2074201819501360f9c7978ef6825301c426583450a3e143c298853b00221674258820b080611dc1b381bb0252133426a420b80e2132c298968511da0954105809b01921014352428d85a21fbc99f8572850b01c4141c0111179099685f96f084ab187c0b89251299619da0cad477032a3324964924b000908d69708571217e19da0e8c4bf01361d1427841bb88ea11dc0e881ba83ef07dc312420f800a456c33b40f381e614120fbc6ab0d5218820f4c59d118101c603881e9117903be36886ee814b029431440b5870e01d2038c0ef2cda1bfc07780710cc6039405a8441088608aa05ad68501e20dec1bb822d07bd01c637f938301de15fc05a8071041603c4b428c8108624b3c1fb81f709e238a40a186aa83ef193c310838724a21fa4318958703ee0ff2105d2e109e238a431286290e2a49442f740ef816a1bfc2979382816b1bfc2989775102e02d4077853d1b5e33d404d90cd09e102d62bf86ff2eea14f440b853103d212fc6d7979111e216dc04d8403242e27744e683e91e3a055c0a1800480e301c48d7881d077a08d421892cf07ee0c9c1c340718a5202d44139791077a23c4038807306e6420a0f4c3a52cda5354a128c6303d20e9c24941e98a622fb44978be2839b0e8ca34853083971b9c15a41c9800e56820e2c1f50cce45ca0dbc1b72815070e201947708ea11dc2bc81bb83ae0c520cac191217e001433b858f2995064631286290e2a163c2f741899072060603a8625033e23c2062c53b03fa016c06289f524aa1e043cb8506817b133c2fc87cb001214ec4c689e9120229ec520845f0fb6046435c80bc82cf4d4404d41619212042ca2086d12cd5053e796853e82371e24829410b8a1e12c43c488510f96002439b85371e7e13c425e927b0b1904269c484f0820300e428740cfa2a2026a054c8e911da0b7c2f7867719925e6a051c5e520fa33740ca85bb0e5102760048529000e3f6439b955516c22a3c3ec83290dbe0bb42558166810306ec29e84b10a52519ca0e407da9ba137c396407b85060a143de805680db522404640678d6e35ba024c28118fd00ee423851e8023019c00f807b0b7e00442e680a906720124085803b0f7a1a2409f825711ee05d4003403b80ce007c03d85bf1d5e019c287803b003e01ec2df853d09e2132c29d807d00da001c280808108120622040cd671d3e020431e407d80f6019c2e680a9025a02e4287803b003e16fc29e84f1099614ec024810b023e11b4008850103d21e0c3d8861b06c601f452a8aad1f1e27cc1468d8c80fb359c74f81c90c7900ee033801f00f616fc0548049021600442e6803b06121a248f38fd90fd614a201dc0a9002201f404e87b10075027603d8067003e16fc757403b80ce02a42e6804900224e8c48580b900f60ce4451921b0a1e22ac00f85bf0a7a00ec27884cb0a761fa4036873f0e7a10246b38639263a04242f7800505c616d40e2407d8e5e186a03dc0670b9a02a41cc801102160de40fa803b0ee6046c05c84cb00f651ec04d802514d6) (q (ReplayFast.packedGroup 6 0x80428f8ddf021614f2094c2010a3e05e4294806f09e204a40988f590a7904c6100851f108600744868130825308040bc852900de0dc4100806f09e205e400484b10a3e14a442184cf24f2143c39781550a52002403780a1099600440944179840201bc278851f030216fc05381b90b5d055633881a08263038c3708dab02cd04a627884bf020e0d1426780d70bee288c45893bf007628cc4de81b708b64ce499a8367057a081a08dc34501ae344c6c0917106d24cd4163874b0676589c074406f80de03766ff801c8183035c1a28a111162278c6908971137a1afc3618619196a089421e802701fe04c204cc38b093501be037819d00de080404c80c1001214a4b1a80dd05ae069c10084b10a7a147c287871f1ce20334544855114ee2dd206ec201018216ac00e806f2c6a002425880990a7a0f0c28f84cf1cde143c02287130b890306100815501330284037c01d00de3844037801d267a080406084cf05ae01bc29485ab2c6a002425884cb0a3e14ec00883450252270453581791f3e3f7c06e850f0cae068425f8103013217e401d89e91e7e341c53c84c9057a0cd4836839711fe081c4804099803a243404c40dd96aa046c52e80a519a65e3a060c06f0c9e0302037c20100de0954b1a85290bc214f2037c2010a3e12c412a96350a5214f403784cf085e143c2d5800909960b5c78682210b2101be10084b104aa16ac29496350012132c28f801d05ae16440e1865123a2348c37c818901ba23c403783cf04ed070e100853d0aaa147cb6d81c284ab08040aac51f0a7a3c340dc85c481bb1944100851f0c4a03742e240eb878a07bc0758154846b00741e290051062150a100c235003a0a0c00c8201033a1a6c45c424d803a10ec390871309060fec0b88d450a8508d618d8201033a0a0a119c01d087603c4b424201850645e400e80190f3505de33a817683a317e435688d2801b470c422844d001a336a0e3c01d08563f5400e8c7f292203d412041778f3a05da0ddc5ef0cee16ccb1041b9803a10ac47896850c3e15bc3f2838b2675069e00e91d10121068600e82cd267a0682060c01d121a03020cec01d08763c6a0ccc7fd01de2dd20c0d33d003905863fe91c30da211342f796492449042e708801c820b368c74440a181420072071c01d121a36ac99e88e91c2223b416f92251a461aac8b4403b820a1f6a010c253053a256a00ec021003a038c01d810b242214f2085c45b117a0e9c6988bea81c70a0c0e8403b8042007401d81d081173c7429e403b9e9a00ec071808a8043022c085803b102e0074010816103020664265809b0c221ec47bb8e0b0ec2507c26e82cf02de33dc33b41998076022c08581612b2e060640b938309d2415c0a1979082173c3c2bf810b11f5058601d808b102e067c045803b102e04740c085392afe35b2085cf0f02c2132c1a280110afe12c401084cf003a14f4298853b011600ec43586d10dba1b7c397818101362c54202810b139e277c1f384751dee0bc415c82eb06c1060640b811d0ced058e368876282c33c3c2bf88fb0076022c40b86d10ec65e42085c9c313d211cc6d340e3902e36ba05bc6bf0cb9022e37f808b2b2e00ec4138dd10901022e78786fe807700ec47b80b70076007429e853101161b4436a8ef701361d8c3b8947701160074297901a807700ec05bc08b003a14bc87f82008153069c00d408b98ca09aa00fc43111d5007600e9775003a242467e801f0a5200842678531003a16ac003808b013616dc05b84f1015217e40b040b78b6e026c48485f72462059c08584bf0da217b484640a9921202662b880a8803f007c141408ba8de007200fd4ff003b07fc00e808b003e560c0088c6a803f022c008801d01c608cc0cc801f103a195c3db8f7711e2433c3b08f8507ee137455e819d013231ac6c2409980a602da045c0e30466007400f84e90f061edca91401f8376007611980e3003e20746d781b92b0e093411a8181235e51dc21a84e70116007413f401f81c6066432b823302c6007c04c81cc82c731acb1a8cfe813310c401087b7223e08ec0b180f51aba0ffc7748a471ada02648f3801b050e071c32685331c024aac3b24235903a1edc7d182d4833308cc071819900220e9488f81cc833322f428f84f10afe08d48e185291c5208cc40e853101c623c411792cf0a921edc55e819915da19da117c5e709ce08ba11ac57f046609ac7148180837320743f5868f037246ba0e5c67b039508ce11982010d9d08ce100803a845f050c2cc4201a10a22e43cc8f0283ff147c0fbc8470d9d038e071857f01c635d428f41f19af6344c51181ff19d5038e0718be31d562fc20f4c6730035038e84280e30f36207475588b9117a1e0c34d83b325522ee20edc16f0ced072e119887882ef006c0bb8676832b0ac40b94181903a1dbc4788271028651da094ca77060641b4079c5510149038e63b826a814b15c42f74071940a03d4955402181c6008403880a5103a43fc77e852e814b0a142988007014a3bdc04d40a581c601c40109473091214ba038c285004214f429881290136393c0388285099614c4094809b080a0d1c01080e301e643fc297881d235e3e1405284e30302065429f853108a23de436789c1108227349174195903a1ec416790cf1eee05bc6dd867724362b4433a4129804203cc142853d0a62) (ReplayFast.packedGroup 6 0x28499581fd010a08244b089ab0196055446f85931f5e2ab45538f3d13d2272ca1a8183290505562068347102204fc80986c7154e2bec6d289cb03060d02065c00d0172132c04d840d0a76034c09f88df0b263ebc55680cb044a2984336413f90220cba069c40d068e1b1c0698afa823b245408e413d813204dc18f800482172454085408f8ca20ce40474021868a1cbc09d813d08d226ac10e8020826f02644e881359032067a098c56f0bb5023e1e78689011e014c09f8257035504be33a85da823b55e40a385eb1f91046e327901d03e610a40328890821b245416481c528f5042e3278571190a4dec0dd40d9895e013e48a935f113e22842f2804e808f245402340cd8c02180c11c937b05b63782040c081113d030609b8896813b08741034081a4361fa2037c1730035019648a978b0079018e63e87db057a108202ec1f30039013e198801a804f003401382830aed00b620e82252549009e00880268053087402d4027805200341418531004e07e437f4029801a009c141853d099e00b428780b90d82132c258853b0f123b6c04e862d068a49b42fe85fb0052013a016c283099e009c006851908da02e429e86c1099612c429d886b005a14fc3de833900ba12fc0298689079e04fc78a835f04ae575c10b945920b604d202ec00d01720d1409684b10e5e14f4360853b01ae030457d85fd0bf61074027811b1382294c081913908e60e3c230805b062e346499a404f801a02e429e86c1068a2bec20e840d025a12c4397853b2f5e0e0402e811d01d21f2c10e933504a6268c10689b8805b1cbc360829b04461e2cbd7802d025a339c09d81331332294c5358941135e285409791392516005410481d3009d00b645783490696018c0168f6080bb003405c853d0d8212c400485290b5602042c092050bfa10f2013c06f0962133c26580270a1e16341a28011001a1e2439780b90a761c04435805d0bfa17ec03280cd043a08a406c8225023a1b2409d40d9883e1b2c98640cd9a2233aa032c00d10d61c0429d80b900ba17dc2fd85fd0f12183c740802981ae0364408880f026600a44b2855b04a62704521838f0366043202ec7890e5e07c493680dd13ce3cfc8b189fb14d61b2452e881101a2276c675821d00c9009e008800d00de12c439784cf099602e40668027102210741128365137226cc4db8cb313ce2ab43aa860d11c9009e066806f0962133c085800d0f1614fc39784cf099602e429d802700ba17e4094853110ce003429885f90c5a02e4380860f1c3a2ab42bf89c3036a0c0449241298ae2038e48a966a80bb003426784cb0172279c55389b300ba15ec46f874906c9017648a8d290fe6019c0944027801a02e409685190e5e14ec27885830bee472451189e712d628cc5358a25179a017409980270bc60824298885d05ee23e436882f32e9a1e0425f86351b11033603786f080c70d244578063280a1b2c06c80cd01c5042e26584b1013a1bc4085411d8bfa0cec01680e90c3a3474bb6410b801a132c05c810b001a02e43978139099604b429d811d0a6215ec09885fd0bf604ec114855b043a29ac1b28a8f136e178a09cc6c913b104c63978a2313ce27a45358a5d154e0634547976d0ae904b620f86cb01b22bea08ec915023a17e4094c5712cd50476006872f017214ec51189e7138229ac52e8a8f01425db409981b50411033620f86cb019a185a085c81101f710741128fae81c7366429a40dd883e1b2c06c9218819b28bc51489bd155a0db43a688e4813b003427885f70e5e02e429d91c9013a28cc5358bcd014206fc1a2858313ce2ab452e89f3280a5db407440a190ba5e5a04ecd7b1a2634f42ad8a2313e650141a5802d06ba1862032c06501d2286c10a85d9098613ec292406f80de2aea04cc171203a0472037c48d00de38d2038c5710cae17b4b3587250cee2454b76406f917a17341db974d006e1a2407d8772808f195c2f6966b0e5a461401e401d88520262006c01d001a384400680a1003a0034486806f008e4cf46d5809d0a7e132c25885410136088c1a380dd0a3e038c6df8ef314ba299c2ff8cd3137a13c4970963516ea032466d869106d60f8c4804047803a003499e8128803f0e2c00d81ed0931003600e8047001a007c6ff820118c614f403885bf0daa058c06682332f2209a42484071808e003400e801f1bfe08040c981c0803f011c0068c63008e007421d801f01ba080428f88f10a5205840678528803f0274320400d803a011c21d800d235e0274294801f013603748a8851e803f0274294800d0a7a011c085851f0b2a08d4126400d813a003400f809b003a04b416e401f801a06e4023809d003a003421d84cf0a7a1ab42fc81d1144a32f400e86d51bc60f1476081c6801b02742d58529001212c402380dd0a3e033c03785c9003a10ec006821724160dd41bd80f51aba120c96e8071003d00363a88ebb0019027606e8200808f0a0c037801d013a011c096881d02721522023c09d050614f429480dd0a3e58d4023409d803a04c404e41398e62007204ec283099601bc29f84b10a7a14a406e851f0b9258d46df813914ba3d646768cd3013902f605e8528821700744858827021504c6096825482530a0c2588529099e132c0378eb70a7d02f600387370179042e7fd801c80d301a4520406f81ba04a4037820109e2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c39780290176026c09e86e10bfe008435d88dd10922ab42be959c804322f42788027002e12c426587cb122a00a405d809b027a17fc397814f117a13c401380170962132c3e58915005202ec04d813d0dc200b407d853b021a023c25f901d02fe008205dc02d01f61cbc29d8347004a10348d18a6b1f5e2ab455397130142087453089e9139603343a786010c06143c2668229134e0564b654029917a12c4397886b09e211b4265802d0fe6204401486e10bfe023c29f8223068a288c48e408f917a005c6948470805322f401684b1101e204439780170e02132c013860b027a026c1a3802514d65c4c050808f0a7e088c592845b20b626cc47d802913ce18bc3be408f917a12c401684cb004e005c09e809b004a29ac050872f2e2627ec40788110fe61c0430583391a52143cad0850110821df4abc85c70052416c3a68524805300b4265809b081a0d1c29d82d31552061c4d989cb13ce50d42b086010c06081422f805a800322f400080b9004e22f42658017096200b400480fb0b56182c265853b0e0200b4294885714d600240858007207239745478b6101423f6437283f503fa26941a2845b1fbe4ab4234803a800322f405c8001004e005c45e84cb021612c4047802d01f61cbc1a28381017623749028aad0c0e181453089c31d3e1d440da8a8f005102ee04d87cb005a14ec35d86bd0176008425f408f8f9600b429d808e817724540e28c8528f60192047c72f068e009420691a314d63ebc5568aa7151e0284112821d14c227a44e5808f2f0203b2000c027002e22f401684b1100a147c085880f10221f2c265853b0c161cbc05d8117068a0e040658aad136e270c74f89e9151e181c30281b5037e016c074821d15f20002065c91507c21f2c258802d0a76349c470840300ca1624010c0e907020d14397810f0042270453580ca822f132c016853b0136152c1a3905b155a2a9c10e89e9139603b630280ec817712c4397802d100a147c40788110f9611b429d88db0d7a04fc07480bb01360d141c0814b0a7e043425f810f00421a144e08db302060822087c8b1131a272466080cb82062a3c0df40bb8e5e00945358a8f01420b6410486e511f5023e1a3920508d208c44d396ca802f22f405c808f002e018445e84b1004e14c424985310a7a2ba479987890e5e00b42bd84cb0c1618b405780bb18f22ab453080cb0a52001c2aa903919ae51b422b8ce304121d544d28225043a0a62065c4cb0a7a14c431680af0136032c35340bb8c5a02bc04d802d0a7602ec004408f917a14f400b8061011d02be574802d0a760d1c0128ef708a242944e089dd0b5a411c13980af04c5023e45e802d0af614c426584b1004e182c04783e1021e0024294800702ba31e47d782ad19ae51b4556821d1d3e028447f8fd8821f00b42bd84cb10d614c40168f3315d2043c08b8c791f5e2ab455982251d3e24e405081bf135a0c842bf9320821f14c4016853b017702ec065c6d10daa026433b40bb901e20443f98ae91e664a7c47b81b103aa082442080e90176073c55985c7127211f200bc8bd002e02e205dc9f32ee2404c0994017819622f400b84cb09e214f425886a1026e026c39784f10b7e14f4016853b021e1d2447d844d0176107c36383451b4904de0b1802c819722f425880cb005a275c28f40cb917a005c27885bf0a7a12c401384cb005a182c397808f01961a84087c8fb089a04dc35885ff068a4812065c72f0012032c55388fb089a04dc2ff8e74819700b440788110a76404c07483811e663e340df40bb817604da047c09b2182032a00bc8bd017222f401384b1011e005a04ec50927ea06fa047c7830a7a132c016860b0e5e1e243c5850f0a7e023c08780090a52001c0b98f0907c205e45568aaf14c229ec1948cd91e663f6481c8ce30dbe1d54112809c82f300b429d89f32ee2404c376410f897e1cbc265802d0a761f2c087817307c204c47f38f0929562ab442d885d0eda27044db8345036a0e4c0fe820901fe09144d2821d12ae0d9415e829c82e7132c016809b02c700944e08c7d0eda369a087c02d0a761d24087809b0262058c55689b715f202ea0b1c02d0a76404c05dc6d51e660bdc05d410f901e2044069813f1e664cac16c91e10411005e45e8027002e12c2006c00d021d058600681f882bb0034229405f801a017a0aac00d04f904ee0068446817300342bb40b3801a146a030c00d0a2900b600680b8802f003429e84cb017214ec3978017001214a400382ad18fa00b45568aaf14c23a7c53d90670ea2336419480a1030a23da016cf09055a5dc480981331fb21b4436e86df0bde08242a888f919b20bccac78a78802f0034397886b0a7a132c05c860b0f96032c09886d5016652ac7f38f0914a62ab442d885d11f6298401687510e9e0874030800d01723f9c55389e50a7615f4263927d002e181c0d7805a8167003429e87cb10d602e440780b3155a2ac474f8a59014201867f78061001a02e41239148817704fc19640b3801a02e440788110a7a1ac41f087cb10d614ec80988e1027e01840ae897b02761b5439780bb14a629ac54780a111f602cc0d48208817727bc3978d7b017644ac51184d31ce611a205dca211b0235ec05d835b06b22d149d54131826e02641c585690261032e006872f099602e429d809b068e00942068a6b151e) (ReplayFast.packedGroup 6 0x114448c885d08ea4adc13c89ad1ef20c82037c8bd013600b42658025146601bc0068027012a143c06681ed122a1bd406080c5015d030637a81ed122a193c3934095813600b42658025138210341a38095000249c404084cf09e21adc51684bf01ba0432040c1ed122a17b437a86570e5501be00680270e0222f4016853b0996026c1a3806f0a62030422884cf1c5209cc27880c925c101be0008027001a132c0168025138210341a3806f099e1adc08687b101010436879853e815f133c0168cb9097d01be0008027001a132c057850f005a0094519806f019b5044278406f804e2454000800d0996193c016840d068e4b8431091e31bb60324275857306ce01bc4dc89b3136e14a4004800714f62ab439b91870fb21a2c47240af805a10341a387010f5e49c426786b70182020602785290012001c05e873714e901be00d88152d4d00ae32b85ed122a4dd439181f3007a20dc1988698803b2454015947b0591003604088bd005a14ec26584cf003a14c400684f10bee048a006c8bd005a00742bd85310996003401387010c5a15c405785290012001c39b8c7900d22abc4ee8a7b0cc223e447b87d908ae033200ec081117a133c265800d004e00040378529000e007439b853f021a13c42fb810f0a1e1e5c1f9410f899e14fc08684f100de14a400487410a3200e425f810f13820d143a9410f8bee1cdc6898a772512354c71687d906920d2c2c384a50cb1043603780090a5203ee2b881290a1e03be3cb873701db480c034ca7700d103762f6848a815f02642b8867680df20543b7838b00de1c1c9af400d8102009c3808001117a00b429d84cb099e026c1a38025146629ac06080af0a1e003427885f70a024c7406e80ed0a52002400387371ae600ec4f382ed052228944619403026503b600088150996133c057891508b623e4420871b0fd61fa458295e90ed1003601684cb013610341a384cf0e0218b400685290012001c39b845b1202032c25f80d706ce26e44d98a7b13961f6c3ec85a704c103362d285b8819715c448a81f5018b196c393400d899e15c400084cb013602bc0168025138210341a3845b001a12fc06b83671366272c2b081570ced00360008815122a32b429f87b127460f3c00640c1805a00944ee840d068e14ec298812d0db2114477b866108ee35ac42e81e0815f00b42068129015e13c429485f70e6e19f406b8039097d02be48a87af0bda013c0f686730e51020601380810001024e3ca87931741020625c92710c9e4b842b88097010217bc049876b0b662c74060864c812f193c2b881ba812720dc0cd88908103193c2b88af10375018608584b8803b0ce4015891528f6084441b81f30dae0072027c815009d009e00080270102442c45e802d099614f426786c100c214c40b08e1d0a5200240038aaf0e6e3c2405740698dde1f62030c4cf0a7a00b4360853f00c214a400480070e6e507447c8aad155e28a474f8a7b239e0ca47998f551fb20bbc36f80c5068a45fa030c09b102a11b429e802d0d823ccc1a28fef025a01a403084f10426032c73c40698bf21b5447b82f710821fa42a882e90d2a01a4152406181320184214947b0292050c430812e80c3025c03083310ce9020601388bd010214c40b086fe8103133c29e802d0002020404985290012001c39b941d1e122abc057ca7b0fb203bc7ec4093867214f401687b1102a024c05785bf042623dc065c44d108201ba049c6d50d8223dc04988410d26294a057c815012e067ca3d40978132018494185690cea05d41c588610619020629e802d0d82132c00087b10136152c1a3840d20b62ab45578afb042e29ec068932b1e66372429480070e6e155481c917f08ba0772037c09904fe1fac3f4814907060abc2b7842900dd018604c80418bb615bc2274027800222f4016853b0996009c29f80410a6209441444041917a00042658027221612e404d853d008214a400480070a7a00b431684cb0a76182c04b4041800204c436a881511ee020447d40278a7a009c29880af013612e403086490dfe1ec440a8fd30e8613ac02040af88a2363405740278972032c1f0853d0a7600b4305862d0c92009c2948009000e025e7848737068a3ccc7f79039013a11840be8097155a2abc4db89e914f647143ed8207057610741b24097a0260acc04b40cb8a7a026c27987b1102a3f4c7bb874309d6418416786d10daa076a040d39b089a21041888281047e420c21483fa80831ec440a8081059e3ddc9af816d01ce0102013c3390f6220547e980271eee1d0c275817528f60b3c0b680c707f6015c241828a812f1c640744027902a06b2000c8bd0002132c016853b004e14c42bf82890eda23e2013c8bd0002005c01384b10f12143c3c5853f122a008c4208dcf11ed000645e80010a62132c258802d0a761cbc04b84f10afe0d14091818d0c02270c74f97130fc102ee18883d2812f22f42658001002e009c298808f805a14ec32782aa8053568c03a4021812e217c0a3400188da22f400b8701099612c4016853b004e182c00084f10042002429480fb10ae2a24014851f2c6a3c143fe8d6110ea1ba493581bf135a0c946df8a5d19a60662014c017122a009c30588bd099614ec38084b1005a14a442b8a6b0a5207247ec8dcf0a1d008645e80010172005c48a87cb117a13c426584b1005a)) (q (ReplayFast.packedGroup 6 0x3bc294404d80020a0c28f80270b7a14fc00b862d0052133c05c800d0996146403488470a7600b412893f711f2118c6ee86e3032e08244fb804d018901a600082830a3e211c016857100a21a5c294873700d229acaba405180de014418f867880a301bc020c4272031009e00b862d050600a426780010a3e211c05c800d0e02132c0168041097e035c01386970a520144287878f253a027c47b88f927ee118c2dc40518e6e035c12f862d108e1c0429d802d08da01442b8834500d204b49fa92e5138229ac544841d020623dc2dc85a10b520c943a38d73135a1b24129833b2409009e26784bf01ae097c423853b005a11b4059806f0bf21adc028850f0f1e185c94e8a2b1452202c7838aad280a009a028c5f901ae097c42387010a7600b42368519068a04b46ee86e30dca4fd40be81fd0412260c4a080c503c601445568aa712da12ec07f812a80df15c42eb4041802e18b41418029099e000428f88470172003438084cb005a01bc1a2850f0f1e01042b880a30d2e14a439b809f00d227045358855036a16e447b4041805a14ec35b8ddd0dc61b943c7884727ee07f410480c5155a28a474f91cf058100a625c8283000202e4006851f099600b432780170ece00a429f85bd017e025c0208529068a0944064846b03c902fe00082830a3e00a42de853f001a02e432780170ece18b44238701005a1dac12893f711f2113423190190d2e14a4235809f1fb2080c2dc4029801a005c14180010172147c42384cb0a7600b4938850f0f1e0d140148097017e1a5c2948737013e032476e88f711f2481455686e508c2181c74f82c103f9032639b8fd90d0a27a410140bf8c9e1d9c02040b390420afa020c64f25c2478c85f928307fe039c15494b28053193c3b3903d0191005e141800105f90036141853d0002147c423802500020a0c00685490a3e211c059853d099600b401484bf002e133c36080d7068a0f7457d88f90806113424c84971f8607ea00bc02900020a0c00685490a3e211c05980170a7a00b41ee88f9089a192428784b7006614a4020821f1f8609fc1fd856b2235010657782af05fe10047e1849c805318b40008283001a152428f85bd0a7e211c00b853d099614ec016846d023e0d149fb88f9089a118c01484cf0d8204b40208ddd03be1b7492483c102f5010612888471e6601040fe80c513ea01365568e9f078d00a600082830a3e00b490e850f006614a432a9125063200a2006c2830002147c423853d001a009673c84f0801b097c1418025099e013425f82830996035c29e802d0d82000428f853b08da0d14096800d0f1e377418e86df15162ab4086400d805a132c29e86c10002035c1a28afb083a04b428f88470a76034c85d88f711f22ab436f86dd08c228a474f800d032e19148e780bf13ee12b4239878081a704cc020404d850614f40168025099e1b0412f80010a3e211c265853b08da047c1a2812d009a143c2e9878f1bba4f7436f880b101a24ac0998711135e295c78380f6809b0f3c14180250002147c42380b3002e190c63e809b009a15e403a88f903de11341a6404d850600b429d84cb0002147c29e8017004a133c1a2884718fa026c32187b70a3204b41e786c1016623dc47c8041089a04cc1a6880d083a07bc08a8da500ea051429482171fb501067f793f71e660822012c2830002147c29e8f0d0506000428f80170c92143c3c7853d0ba6097c42384cb0a7600b4236804d097e010404d80d3004a2a242ea82c507824a543a340418506005c324804d097e00b4000851f0a7a143c01985290f1e174c12f8847099614ec23683451fde4fdc79988f711f206fc1738a8b15122a444db8d3d14b23bd4572804101d1013614180010a3e211c2e88283023e00b4000851f0a7a005c324850f006614a43c785d30c16097c42387410a7611b47f793f71e6623dc47c8197037e0b9c4f8893d15162a24548804d1e7634f452c804109ad009e9fb80df004d04369fb8ae5018a42ec425802681ef0b14192887881bf203443a82c311bd037610483130395032632781f5079e5bcc3b540c595ca42eca028132815f1c1c3b7801a812f49c404b40a3879e07d414992df0852037a037c3cf03ea01ba047c6e908be23ea037c7b701ed01062bc86c528f623743f98585057e1c2403a86d102e2010202ec9f5078d00a654f8cf4804f04cc3a382cb10f100060088000803b142c811400d936e0da43414001801a009c45e84cb000214c400e853b0a6200b426584f10bfe048a00ec53b005a023c26785f90245000625c8027122a22f4265802d00de0034000802b0a1e00a4267801d097e035c5708a25145e25cc0518815263e017401e81ed0a26032439440a3805a2b845128cd30bf214ec2948009000e1cdc74189e70fb2107420f8349089501764f285f9122a14ec0168815009e02bc9af87b10b36028c3f4853f0aa215b423d949b015a06941a284ba803b0d1400e830300b90076535802b0a1e007429f87971e72017629480c5102a4c7c13a40298002009c037864f0ece030448a8ddb0c42006c1c584eb0662017401440cd894635ca064c46703da24542f5947b09c1031637a81ed122a0312057d35f122a006c1c5833100ba20dc08e4095922a5d340fa84f5007901be006886b117a00b429d84cb01360d1c012840d1382277403785311dee) (ReplayFast.packedGroup 6 0x14a479c8e9f0019017e08d84b8801b0064064802d09622ab4bb88a790e5e14a4004800700d6017c363800c80d3005408780c700fe05d406e8117026a066c036826d02820654a8a812e802b006429e84b110d6026c2db8069099e023c28c80150a7e1e2c0bd408f803200b406484cf08b612c4397850f0f123b6c79983630d3e0e0440884110665005600c853d099e146402284bf02f6006401686c108b612c49958f3311f221743b68197037e286c0478aad156228a44e18a591b4e4ec409281270c3a134400a408f803200b42589771011d05ee0168019019212c439781390702116c9958f3311f606fc0cb89f7011e2ab474f89e908e612b46c8408f803200b406484b1011e103c0744069803216dc04d853d00d214fc0bd84bf012e068a0bdc019005a0324258838108b6048447c89c110b635ec69e8b5d2ee249a4995817a834734ec27840698032026c22d86af018e01a2064c0190a7500b600c802c80df1adc06488dc80a301440378115055237bc83b40f98286207c1d093970bb6157c07c41958aca17ba0a9c14907f60fe40b8977c81ef205498f8176814f193c0b683b0810f03dc3d880a7010e20dc0788152804f193c0b68625004e04341d84021922a038408780c7004105ce03f819b01b904b618880491eba0e2c0c780f1017501c6038820a823704d404c81491dd205da060c11b01810366087817308ce0652060c0c1008e0362072c19b01ca01d4154820e804304b419c801f03e6407401040e188ca0abc0c2407d8dca118c47d4063a72e0382006c00d00c5000603e8000834337b4000404980920002036c06d000105060a08000833f0e44000419d9b9600020cdc387000106661c48000832706f400040e581ca00020c7c24100010636006826683130df4000407f80fe0002005c00b0001061e6688000830b4cc40004183a00a00020c0c4d9000105fe346800082f30be4000417585ca00020b9c7d1000105be31b800081c30384000416d91a2000206dc0db00010116022800082230444000416b92ba00020b4d5670001058eb46800082bb220c0004159849600020aad55d0001054e98a8000829f0f64000414da92e00020a5c00d094d05269c98000828b422c00041379f560002097cdc3000104b6696800081e303c4000412b98fe0002091c00d044d04761bd8000822f0ddc0004115885a0002087c4250001043611e800081ef08ec00040eb845a0002063c3c3000102be1e4800081230f14000408980021ebc88f863704b201e4a0f80e72ace4d7c03a8169018d01e60008815263e18dc9da40058002026400280af028601e2013c9770001006645e801928d2006445e83a50002009c048911f18ed006604488bd0032421a049c00103ea18dc722865b01d610e496f937e8033000400c8089804e22f4044809318ee031600087b71d21024e1d681548123009c1da40898002009c0228c76804f22f41cc802728d2031478740278002009c04988bc80f717d40f44027800222f4346802700021a3407b40279cd657f200bc00102060ce448a864f11a2009c00b807b2ade02240f691730121040e000865b03ea0de48b994968127421c00cc019012622e207fc503000103de00c8aba80d300048458091203a01a2073c7af1519037ea6e800081931fcc06440b58d7a02d206ec0910001030e00083830fd2050c3f580d700ea04ec15380c306f5035e1c1816b2cf205ba069c0010cee17bc07a816b028618fa068c91503da19cc2cf40c98bf23b0a062d4db000102feb368000816b104447240b38ae218b4380851720de35ac420885d07061fac3f485b9028615bc0d1801b29020a8c0ed8074814f374400040a3800207d41e2865b02a5027e000804f00ea08f466884ed27325792027c7af0102013a04ec00127e203d433b40738002193c46894b300e610dc11e8915106e0cdca0482e123ce579414f803d19c2376c4c78896802300340084097a9aa0002046c0010bde09a40a186d3288e206c8ba808c80d301a4000408f8d96499a034c1430d5650fa026c00d2632063c570402984362b041f68f74804f000411b822d0169005e000833906fa0f0c32781d90712371c2f58a5b06fe07b46ed95791df201ea008c6b10ded00361ab80018002003414181fe801b004400082830a3e005c27880a70506132c000851f0052133c00b8027013602e4006802d009a01a4278850f0a3e133c6ee86e91ac214043c788470a7600b4047853f04a24fdc3bf820914d634f4062408f8a3e13c46ee86d1014602cc26f808f00ea07cc3c294ae811f207c0a1876f04e1013614184cb0002147c01484cf002e00b402680698d2e14a439b84f10bee14ec0168345025a160c9028fd9155a1b2437486e7013a1e82026c5190506132c000851f0052133c00b8027013613c42fb884701720034380853b005a013429f85bd068a09449fb812d1a6623e439d846300d22a2c5569249018a358406e406993863a7c521836f0efd0136059804d28f601d40b88ee9015d013640f822e804f13c429d802d068e103404792951ac2053455689b70b060d9c39c873b01a2016a00bc2830052133c000851f017200342658017004e14fc2de804d0a1e01a401685f9108e14ec1a293f71a6623e439c873b08c63774371820900b60314068929080d30004141851f108e00b42b880510d2e))) (q (q (ReplayFast.packedGroup 6 0x1cbc287858d0f120e040fe8209132600a4b7d942a805303240168811027e501c20d8aad0cfe29841a7812319d5008e05780bf0cb617b43de803700a6058c2a781110a16407470a806302a1001600c80050d5d003e00c80030a6214f400b86d5001e025c0b040178032003400180170a6100860b0871c802f006408d871c801b006400185310136114401484f11c52006401480170a7e003400185310136005425880230042133a011c02d0192006427885f70f161cbc09c85311b36026c00a87cb0046168c8528d5110b61ba45568aaf154e065c2c18735141e0d541df805b0aba13242594023803200b4064878b0e5e04e42788d9b2f4a1b2c09990a50dd21b9c10440178032026c001853109621cbc00b84cf004612fc01495f709e100a600c80030962005c014800d003200b42b8853101360054228867702ae53343f980b2805300b400c84cf0a62026c203872f0cfe1adc2fc931906aa0d4c2d190a5155a216c42e86e5145218ac02d4023803200b40648017099e000c298809b08a2101c258872f004613c42fb85b7008616bc2c18aa70dd21b9c4e793e9280e0f9c28b813f05e20822011c019005a005c267800d000614c404d8015080e12c4397865b0b6e19fc2b88023003200b42b8865b013614c43b780a50cee16cc13481570c9a1054a66811301d61fcc9af80c2804717b43de80530a9e38542f74017803203240168017000614c404d800d017e12fc228840709621cbc2db83a5070241bc0f386e50dc6082409f86bd03ae194a00bc00d017e005c25c4021a14a1b44bbc808c802f193c038400d8032000c298809b002a00340b0401580321aca006c0190a7a12c40068019005a032425f8531013611442db83a52362513401889df0b16204436389c302660c04375400d8032026c298853d08a2025c3ba4003801a00540118003003200b427886e1099e1adc2588e930a1e00e425f824320a9000e00c800d0046133c2588015002e008429f878b0006143c01485290012589412e4029803200b4064858d0a1e133c2fc86b7096214fc3c587010e5e21ac02384bf00760114a7e91f1101e0d440148a2a808f043c03280e1122a02449e585e5003d000e00c802d0192133c2fc84b10a7e1e2c08783e10e5e17b404080950cae015402385290012001c79c8d3314d60d3c6bd8a7716ba419c3ed84bd0992151c001850d134e035400d4023803212c40068015002e008425c8019005a12c429f878b0182193c2948f3914d635ec83384bd0c4100860168019021e24540108155033214a4004800703e611341c58023099e1adc2fc803b009a042201dc0190076133a026c6f301c5008e00c80db02e608ac327850f09e21e241c64017803200b4064800d09621cbc04d8017099e1adc2fc80230a7e1e2c02684f10dc216dc02181670b06297442d885d14822d74bb6869d22b1013600c80230a7e003400b84cf0bf2026c00a84b10e5e16dc22d825114464d1c4e083a9276212fc07e852b00b2028a014c9ff0051008e00c800d002e133c00a804d09e21b84011404d805a006426785f90d6e245425885b700461b44b3580458032133c936850e8047006401680c90bf212c439785b713d2290435b809b02ce4564420885b10ba056c0af80230412143c09f878919c900ee70c850e802f0064006801709e21b842ff8015031212c43978486802f006400a8189097e026c48a84b10e5e193c2db816d08b6005c29f878b04a204844e2899d19823ce4752852910824074023850f095e093c18788a0802f031c00b4015805a032400c800d08da12c429e86d5001e00541f0810f0076133c0e88a25154e5074bb88811009900ee00c853d0daa23dc420803a8023359c008403b825a1b5480e881b01e24e6c0c7401580320d0c006400f80321bf2006c019005a0324258872f001a0054267803b000a14a40048007008a14fc3c58f3914d635ec53b802f2b9a419c3ec87db04361324147800f030a283c22694131201011600c8005000e0024294810f099e245425880c70672066459a838b00f6011427892790a1e1ef46f885ee808b006401684b10e5e038c287858d0f12419c52e8cd301e61f6201dc019002a133c00684b10e5e026c2db845b007614fc3c58251008a13c42fb8a23268e29ac1d4877d097e1404080404580320944258878b08b6133c02285290012001c79c8cc514d60ea46bd84bf04ba14ac2874045803212c448a80cb097e011c287858d128900ee00c809b08b616dc00a84cf09621cbc12f80450a520024003805709e2160c2fb8a79008600ec48087d914ba0a4414b82950dce230c4c88a0702464d143aa4057803200b40648045000e002429480c70b6e0054267800d09621cbc08185710252143c2c680570f1249140c98f3f20ce13fc27d85fd14ba33b46698e5d1fbe1f64124822902ba28242ac8a7d2e89011600c85b7002a133c006870109621cbc435805f09e217dc0218a2313f228cc5358045097e0344083935f2076008c280850e808b00642fb825f023e011428787890a024c740508f8d0739017e06381030ae219dc3b180d32ae2053408b401580c2003600c802d0a7a005400684cf0d820064087805f013204c4095960309e1017e00c802d0a520024003806b20722abc2268a7b07f20a3c194400d8032005429e846d096201a429f878b00be) (ReplayFast.packedGroup 6 0x1c04298886b033a14fc009850f0f2e02ac2808e29239228cc51b845908ae0f5c4944013833a1ebc2f692eb00f1002600c80010dfe00b400c80070002001400884cf0d6e17e40078003102a067498f825b0afe05a400480131e261fa2009c019005a14fc287879704a2073429884cf0b6657a43b48217002612fc1ef804b04de26644cb816b19125422009c03d0cb6193408980a908290026001800f102a067400380010f5e17b4a0f80e702de02240a4807507be0602003c019000214c4008802080030064002800302fe14fc0008529001213c401f802d0032001400484f10dc200042948737000605fc29f8011099e1adc2fc87410a32094400388291056037c25f9055146628dc6898a2104f600bc660861503d6033432c4007805a00640028001000e3c2429e80030bda1ebc00484f10dc224540bf8011099e1adc1ca8699105e0cc400d85c30b825d342a284bf097a415465191f0801300640168005000200240038f090a7a14a439b800302fe14fc00884cf0d6e17e4015850f0f2e34cc79c834f14d6344c69e8a7711ca1f6c3ec82bd0aa6155c44e8ae08003003c0878011000a000c40a80e10026245400a800126be217c06c81ed1116362c00f80e70e56024426f4001922a038440a87e9062201240a38395071612142f28563000100560018005001e00440098915102a043c032801526be07b44458728802b24540708049028e0e2c24285e50e51004e00c802d0192043c23684cf0d6e17e41f0853d0daa07445128aa714a202dca0e93190e16062c0a540118032001400980070432006400180050026001c784853d0022003c04380a7022a04340a740138032003c0018005002613c43708eaf003213c4041819e802700640078003010e20540088531000a09640b480270115004600c800f0006021c29f8005002214a40038f090a7a49c4039850f006a13c2008c01908da001400188151dfa004400c800f0006205477e800500e614f436a8eaf0fd2012490d838b08fe051405d400f803200b400280030136003c26786b7002614c400a8d51033a2ab4b72853e80270064007809b000a004c27886e1002e16dc05e4017805a0064002801309e21b84001800f099e1adc2fc8815002e143c05585011466383c51084bd0d2a061c0d085512885005e00c8003000a003c009881509e21b8426785f901361ebca0f80e702de16dc0a6807508b6060406f8399020a12fa009c019005a0324002800f099e17e404d80130a52002400387370b6e010c0b389e9154e1b9453c80b50231004e00c800302fe14fc002800f099e026c00b804f0b6e143c02c8019019200b4128845b0bf200c425f83a902424d1c4e0873b1a2634f44e69229002500c60168915012207d405180fd02264ec413a89c1066234f46dc849e802f00641a18004801f006404d80310d9a00640188005000605fc00780170a7e13c42948f090a7a49c401f40318032026c0028007002e14c422880311c5213c2018c019000e005c2988003033a210404d80050062193c053816d021a04ec0a740318032393c29e40178032000c40a8efd000a11b4007801189e217fc0088019102a3bf4287819d0a7e02fc05884be8023006401680c909e21b842ff850f0a7a0044710400f8032026c0018073012e14f400784be800b12e400c8003000a005c07b86fe802f00640028531013600540168019000a14c404d8451080e000c40a819d0a7e16dc7f6400580320014001817f0a7e005c08781310a5200240038737005203ec29e4029803200b4267941d11f22abc2268a7b26c1005e00c809b002e13ca011c019019200b439b84cf0d82507447c8aaf14f61f6c799829707ca0b6c19f9204802f006404d8c7d0032000c40a800502fe14fc420885b10ba1fac3f48383051e15bc0a180170ae2032c04f80d70ced005e00c80c9005a053404d845b0b6e133c236853d0d82005c25f81211382271c4e18d3d139a29640c6926907de34bc368817d12f602740568164802f024407f40058032042c04b853d000a12fa007c019000605fc29f83a904a211b4435845b212a23e44e2800710b621744ce881526563bf4042850f13621e5c20b40058032000c0bf853f000a04f42948009000e00647ec83cd0da205c407788370e2d00160168019000605fc29f83a904a211b4435809b0b6e116c84a88f913822714003885b10ba34f44e6899d102a48a49958efd0646143c3cb824e800700640018531001e001400c8f1109e1003601680c90d921b2c09940058032003400180050032000c0c8800f803200b406480030a6212c4397800f097e005c014853f0f165e946cd83bb0046133c35b813908aa00dc13c80e8804700640018531004600345638841000e0c4401840298032005c011800f001a000c014857f0d5e05640184029803212fc29884b10e5e133c1d2857f1bca1b9437191e1005a032435b80370bf207f4104813f005250aa01bc937005900c6327816d0c42407403a858f272e0392011c019000614c429e8f1d002d003e00c802d000614c425880230a7e1e2cbd28d9b012e133c0078ac710b600b406486b70bf21cbc09c8de50dca07f41048133280e00a63828aac801f0064007800d000600162bf800480470064007800d000614c412f80bf0afe00146f286e50dc600a401186ae8053006401684cf0962)) (q (ReplayFast.packedGroup 4 0x3c34b85290066004429f88f71e7229ac74f8d3d151658dc9fb92490ff221cc76e8a6f0826003403b401180020064002800f0a5202e409b80ce801f12e400480e102ed001e09b85c48007000400c8005005a211c05c800f000e14a439b80030a7e16f4005cf3911ee3a7c1014003800200640168697026e0ee42db8002800f0064002800f108e08640028001003200b405c80c50a7e09442de800f000e49c42678519108e18b4005942b11ee23e455686e30dca118474f805d03f9002e01680050032000400386570172031400788470fe62034405800901c2002c02a88f90022113427385e7009241442a34011800a032442393f7235223e403e844d0412010497181328017043c048800b030605e42b3801c801f000400c80b9000e12e400c8571001e004429480c5000a006439b88470a7e16f40764011800a006402885c4801f0014000802d0032211c34b8051001d001e0028019108e14f478480190a7a001c0088005000200b400c88470d2e14a439b80230136043c0144011800a00640008847017223dc47c86d1089a116c04d80f902a5003e00c85d0801300642e28004800f001400c853d108e009400080190c9202e2002c0010032147a001c067099d000600c8003000a003c00884cf0002001c00484f10dc21bf400c802d0192) (q (ReplayFast.packedGroup 2 0x400280190172000c287800d000e12dc0b7853f04a201643c78847001e0024786810f0a7a004481e812a8023004408b809301e9004600c802d099e143c1cc8091097e03d4025811d042e09bc4cc8d131a7a01ba007c019000a029c1cf4007800a0064003400d8032000401680050192000c287878f108e) (ReplayFast.packedGroup 1 0x3200140fb80010032001401680b9108e000c287878f001a001c2948009026e002c29f40098032430404d4007800a006400688470432))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464817 : (runProg 6 (evenMask 217) (s2464817,get4 s2464817 0) p2464817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h51 h58 h61 h63 h64 h110 h123 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464817 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2761,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3658,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4108,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2078 57)⟩,⟨⟨(R u7 Z295 7),Z2888,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z996,Z3816,Z996,Z996⟩,Z1619,Z2275⟩,⟨⟨Z478,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z478,Z478⟩,⟨(R u71 Z1148 71),Z3940,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u51 Z1754 51),Z2435⟩,⟨⟨(R u6 Z635 6),Z3471,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1327 27),Z4016,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u6 Z1918 6),(R (R u51 Z2620 51) u59 59)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3703,Z858,Z858⟩,⟨Z1502,Z4128,Z1502,Z1502⟩,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2907,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3861,Z1032,Z1032⟩,Z1640,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z528,Z3317,Z528,Z528⟩,⟨Z1186,Z3958,Z1186,Z1186⟩,Z1805,Z2481⟩,⟨⟨(R Z682 u110 110),Z3515,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R u27 Z1379 27),Z4036,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1967 7),Z2662⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3737,Z894,Z894⟩,⟨Z1525,Z4150,Z1525,Z1525⟩,(R u123 Z2202 123)⟩,⟨⟨(R u65 Z396 65),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3902,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1695,Z2341⟩,⟨⟨Z566,Z3353,Z566,Z566⟩,⟨Z1214,Z3976,Z1214,Z1214⟩,Z1843,Z2541⟩,⟨⟨(R u71 Z723 71),Z3574,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1395,Z4055,Z1395,Z1395⟩,(R u71 Z2003 71),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2836,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3778,Z952,Z952⟩,(R u63 (R u27 Z1552 27) 63),Z2259⟩,⟨⟨Z450,(R (R (R Z3181 u58 58) u61 61) u64 64),Z450,Z450⟩,⟨Z1105,Z3920,Z1105,Z1105⟩,Z1725,(R u63 Z2394 63)⟩,⟨⟨Z599,Z3415,Z599,Z599⟩,⟨Z1281,Z3996,Z1281,Z1281⟩,Z1880,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z761,Z3617,Z761,Z761⟩,⟨Z1428,Z4088,Z1428,Z1428⟩,Z2042,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2766,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z809 1),Z3665,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1486,Z4113,Z1486,Z1486⟩,Z2086⟩,⟨⟨(R u71 Z302 71),Z2893,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z3827,Z1001,Z1001⟩,Z1626,Z2280⟩,⟨⟨(R u27 Z490 27),Z3304,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1155 71),Z3944,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3479,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1334 27),Z4021,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u6 Z1924 6),(R u51 Z2650 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2791,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3710,Z868,Z868⟩,⟨Z1510,Z4133,Z1510,Z1510⟩,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2911,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3874,Z1039,Z1039⟩,(R u1 Z1650 1),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z538,Z3321,Z538,Z538⟩,⟨Z1191,Z3962,Z1191,Z1191⟩,Z1822,(R Z2485 u110 110)⟩,⟨⟨(R u7 Z694 7),Z3522,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1383 27),Z4040,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u7 Z1976 7),Z2666⟩⟩,⟨⟨⟨Z141,(R u51 Z2812 51),Z141,Z141⟩,⟨Z898,Z3746,Z898,Z898⟩,⟨Z1532,Z4160,Z1532,Z1532⟩,(R u123 Z2215 123)⟩,⟨⟨Z421,(R u123 Z3086 123),Z421,Z421⟩,⟨(R u6 Z1076 6),Z3906,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1701,Z2346⟩,⟨⟨Z571,Z3376,Z571,Z571⟩,⟨(R u57 Z1225 57),Z3982,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,Z2554⟩,⟨⟨(R u71 Z730 71),Z3579,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1415,Z4060,Z1415,Z1415⟩,Z2016,(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z2858 u115 115) u127 127),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3784,Z972,Z972⟩,(R (R Z1585 u91 91) u127 127),Z2263⟩,⟨⟨Z457,(R (R (R Z3205 u110 110) u122 122) u125 125),Z457,Z457⟩,⟨(R u7 Z1118 7),Z3924,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1733,(R u63 Z2401 63)⟩,⟨⟨Z609,Z3432,Z609,Z609⟩,⟨(R Z1293 u58 58),Z4000,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1886,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z771,Z3627,Z771,Z771⟩,⟨(R Z1451 u61 61),Z4093,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2049,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3680,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1491,Z4118,Z1491,Z1491⟩,Z2126⟩,⟨⟨(R u71 Z310 71),Z2899,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,Z3831,Z1013,Z1013⟩,Z1630,Z2287⟩,⟨⟨Z504,Z3308,Z504,Z504⟩,⟨Z1168,Z3948,Z1168,Z1168⟩,(R Z1795 u115 115),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3489,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4025,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u70 Z1941 70),(R u51 Z2654 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2796,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z3716,Z876,Z876⟩,⟨Z1514,Z4138,Z1514,Z1514⟩,Z2183⟩,⟨⟨(R u1 Z373 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z3878,Z1048,Z1048⟩,(R u1 Z1659 1),Z2332⟩,⟨⟨(R Z551 u44 44),Z3331,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1198,Z3966,Z1198,Z1198⟩,Z1828,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z701 7),Z3550,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1387,Z4045,Z1387,Z1387⟩,(R u71 Z1988 71),Z2686⟩⟩,⟨⟨⟨Z164,(R u63 (R u51 Z2817 51) 63),Z164,Z164⟩,⟨(R u51 (R u27 Z907 27) 51),Z3758,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u63 Z1538 63),Z2251⟩,⟨⟨Z431,Z3096,Z431,Z431⟩,⟨(R u70 Z1091 70),Z3912,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1710,Z2382⟩,⟨⟨Z577,Z3384,Z577,Z577⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3988,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨Z745,Z3596,Z745,Z745⟩,⟨Z1419,Z4079,Z1419,Z1419⟩,Z2025,Z2704⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2865,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3791,Z976,Z976⟩,Z1595,Z2267⟩,⟨⟨Z466,(R (R (R Z3209 u110 110) u122 122) u125 125),Z466,Z466⟩,⟨(R u7 Z1126 7),Z3930,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1743,Z2412⟩,⟨⟨Z616,Z3437,Z616,Z616⟩,⟨Z1309,Z4006,Z1309,Z1309⟩,Z1895,(R u51 Z2607 51)⟩,⟨⟨Z778,Z3641,Z778,Z778⟩,⟨Z1456,Z4098,Z1456,Z1456⟩,Z2060,(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z3692,Z847,Z847⟩,⟨Z1496,Z4123,Z1496,Z1496⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2903,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3839,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,(R Z2300 u61 61)⟩,⟨⟨(R Z524 u91 91),(R Z3312 u127 127),(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1176,Z3954,Z1176,Z1176⟩,Z1799,Z2469⟩,⟨⟨(R u70 Z667 70),Z3509,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z4030,Z1375,Z1375⟩,(R Z1952 u110 110),Z2658⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2802,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z3722,Z884,Z884⟩,⟨Z1519,Z4144,Z1519,Z1519⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u1 Z383 1),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z3896,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2336⟩,⟨⟨Z557,Z3339,Z557,Z557⟩,⟨Z1207,Z3972,Z1207,Z1207⟩,Z1838,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z714 71),Z3568,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1391,Z4051,Z1391,Z1391⟩,(R u71 Z1997 71),Z2690⟩⟩,⟨⟨⟨Z190,(R u63 Z2821 63),Z190,Z190⟩,⟨(R (R Z948 u91 91) u115 115),Z3762,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u63 Z1544 63),Z2255⟩,⟨⟨Z440,Z3158,Z440,Z440⟩,⟨(R u70 Z1099 70),Z3916,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1720,(R u63 Z2388 63)⟩,⟨⟨Z583,Z3390,Z583,Z583⟩,⟨Z1274,Z3992,Z1274,Z1274⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨Z752,Z3613,Z752,Z752⟩,⟨(R Z1423 u91 91),Z4083,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2035,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2884 u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,Z3805,Z988,Z988⟩,(R Z1611 u64 64),Z2271⟩,⟨⟨Z472,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z472,Z472⟩,⟨(R u71 Z1139 71),Z3934,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,Z2421⟩,⟨⟨Z625,Z3445,Z625,Z625⟩,⟨(R (R Z1319 u89 89) u122 122),Z4010,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1905,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z787,Z3652,Z787,Z787⟩,⟨(R (R Z1476 u89 89) u125 125),Z4103,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2070 57),Z2756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3660,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1481,Z4109,Z1481,Z1481⟩,(R u57 Z2080 57)⟩,⟨⟨(R u7 Z296 7),Z2890,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3817,Z998,Z998⟩,Z1620,Z2276⟩,⟨⟨(R u27 Z480 27),Z3301,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1150 71),Z3941,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u51 Z1760 51),Z2437⟩,⟨⟨(R u6 Z638 6),Z3472,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1328 27),Z4018,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u6 Z1920 6),Z2647⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3706,Z860,Z860⟩,⟨Z1505,Z4129,Z1505,Z1505⟩,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2908,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3866,Z1034,Z1034⟩,(R u1 Z1644 1),(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z529,Z3318,Z529,Z529⟩,⟨Z1187,Z3959,Z1187,Z1187⟩,Z1811,(R Z2482 u110 110)⟩,⟨⟨Z686,Z3517,Z686,Z686⟩,⟨(R u27 Z1380 27),Z4037,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1968 7),Z2663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u51 Z2807 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z3739,Z895,Z895⟩,⟨Z1526,Z4151,Z1526,Z1526⟩,(R u123 Z2206 123)⟩,⟨⟨(R u65 Z399 65),(R u123 Z3083 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3903,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1696,Z2342⟩,⟨⟨Z567,Z3372,Z567,Z567⟩,⟨Z1215,Z3979,Z1215,Z1215⟩,Z1844,Z2547⟩,⟨⟨(R u71 Z726 71),Z3575,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1412,Z4056,Z1412,Z1412⟩,(R u71 Z2004 71),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z2853 u115 115) u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,Z3780,Z953,Z953⟩,(R u63 (R u27 Z1553 27) 63),Z2260⟩,⟨⟨Z451,(R (R Z3182 u61 61) u64 64),Z451,Z451⟩,⟨Z1110,Z3921,Z1110,Z1110⟩,Z1727,(R u63 Z2396 63)⟩,⟨⟨(R Z601 u5 5),Z3417,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1283,Z3997,Z1283,Z1283⟩,Z1881,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z763,Z3619,Z763,Z763⟩,⟨Z1430,Z4090,Z1430,Z1430⟩,Z2043,Z2730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2767,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3666,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1487,Z4114,Z1487,Z1487⟩,Z2117⟩,⟨⟨(R u71 Z303 71),Z2895,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z3828,Z1002,Z1002⟩,Z1627,Z2281⟩,⟨⟨(R u27 Z493 27),Z3305,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1156 71),Z3945,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3481,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1336 27),Z4022,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u6 Z1925 6),(R u51 Z2651 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2792,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3712,Z872,Z872⟩,⟨Z1511,Z4135,Z1511,Z1511⟩,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3875,Z1041,Z1041⟩,(R u1 Z1653 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z548,Z3323,Z548,Z548⟩,⟨Z1193,Z3963,Z1193,Z1193⟩,(R Z1823 u44 44),Z2486⟩,⟨⟨(R u7 Z695 7),Z3524,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1384 27),Z4041,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u7 Z1977 7),Z2667⟩⟩,⟨⟨⟨Z161,(R u51 Z2813 51),Z161,Z161⟩,⟨(R u51 Z902 51),Z3749,(R u51 Z902 51),(R u51 Z902 51)⟩,⟨Z1533,Z4162,Z1533,Z1533⟩,(R u123 Z2216 123)⟩,⟨⟨Z424,(R u123 Z3087 123),Z424,Z424⟩,⟨(R u6 Z1077 6),Z3907,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1704,Z2348⟩,⟨⟨Z574,Z3378,Z574,Z574⟩,⟨(R u57 Z1226 57),Z3983,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1849,Z2557⟩,⟨⟨(R u71 Z732 71),Z3589,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1416,Z4061,Z1416,Z1416⟩,Z2017,Z2700⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2859,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3786,Z973,Z973⟩,(R (R Z1586 u91 91) u127 127),Z2264⟩,⟨⟨Z459,(R (R Z3206 u122 122) u125 125),Z459,Z459⟩,⟨(R u7 Z1120 7),Z3925,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1736,Z2404⟩,⟨⟨Z610,Z3433,Z610,Z610⟩,⟨(R Z1294 u58 58),Z4001,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1889,(R u51 Z2600 51)⟩,⟨⟨Z772,Z3632,Z772,Z772⟩,⟨(R Z1452 u61 61),Z4094,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2051,(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3689,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1492,Z4119,Z1492,Z1492⟩,Z2135⟩,⟨⟨(R u71 Z311 71),Z2900,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1017,Z3833,Z1017,Z1017⟩,Z1633,Z2289⟩,⟨⟨Z507,Z3309,Z507,Z507⟩,⟨Z1170,Z3951,Z1170,Z1170⟩,(R Z1796 u115 115),Z2466⟩,⟨⟨(R u6 Z653 6),Z3491,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4027,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u70 Z1944 70),(R u51 Z2655 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2797,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z3718,Z878,Z878⟩,⟨Z1516,Z4140,Z1516,Z1516⟩,Z2185⟩,⟨⟨(R u1 Z376 1),(R u123 (R u121 Z3028 121) 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z3879,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1661,Z2333⟩,⟨⟨(R Z552 u44 44),Z3333,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1200,Z3969,Z1200,Z1200⟩,Z1829,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3563,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1388,Z4046,Z1388,Z1388⟩,(R u71 Z1991 71),Z2687⟩⟩,⟨⟨⟨Z187,(R u51 Z2818 51),Z187,Z187⟩,⟨(R u51 (R u27 Z913 27) 51),Z3759,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u27 Z1539 27),Z2252⟩,⟨⟨Z433,Z3097,Z433,Z433⟩,⟨(R u70 Z1093 70),Z3913,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1715,Z2383⟩,⟨⟨Z578,Z3385,Z578,Z578⟩,⟨(R u57 Z1234 57),Z3989,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,(R Z2565 u58 58)⟩,⟨⟨Z746,Z3598,Z746,Z746⟩,⟨Z1420,Z4080,Z1420,Z1420⟩,Z2028,Z2706⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2880 u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3792,Z977,Z977⟩,Z1608,Z2268⟩,⟨⟨Z468,(R (R Z3210 u110 110) u122 122),Z468,Z468⟩,⟨(R u7 Z1127 7),Z3931,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1744,Z2413⟩,⟨⟨Z618,Z3439,Z618,Z618⟩,⟨Z1312,Z4007,Z1312,Z1312⟩,(R Z1900 u69 69),(R u51 Z2610 51)⟩,⟨⟨Z781,Z3644,Z781,Z781⟩,⟨Z1457,Z4099,Z1457,Z1457⟩,Z2061,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z849,Z3696,Z849,Z849⟩,⟨Z1497,Z4124,Z1497,Z1497⟩,(R Z2142 u58 58)⟩,⟨⟨Z315,Z2904,Z315,Z315⟩,⟨(R Z1027 u5 5),Z3840,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,(R Z2301 u61 61)⟩,⟨⟨(R Z525 u91 91),(R Z3313 u127 127),(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1178,Z3955,Z1178,Z1178⟩,Z1800,Z2470⟩,⟨⟨(R u70 Z670 70),Z3510,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1376 27),Z4032,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z1958,Z2659⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z3724,Z886,Z886⟩,⟨Z1520,Z4145,Z1520,Z1520⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u1 Z385 1),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z3897,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),Z2337⟩,⟨⟨Z560,Z3341,Z560,Z560⟩,⟨Z1210,Z3973,Z1210,Z1210⟩,Z1839,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z717 71),Z3569,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1392,Z4052,Z1392,Z1392⟩,(R u71 Z1999 71),Z2691⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u63 (R u51 Z2823 51) 63),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z3763,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u63 (R u27 Z1547 27) 63),Z2256⟩,⟨⟨Z442,Z3178,Z442,Z442⟩,⟨(R u70 Z1100 70),Z3917,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1721,Z2389⟩,⟨⟨Z590,Z3408,Z590,Z590⟩,⟨Z1275,Z3993,Z1275,Z1275⟩,(R Z1875 u5 5),Z2580⟩,⟨⟨Z755,Z3614,Z755,Z755⟩,⟨(R Z1424 u91 91),Z4085,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2038,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2885 u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z3806,Z990,Z990⟩,(R Z1612 u64 64),Z2272⟩,⟨⟨Z473,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z473,Z473⟩,⟨(R u71 Z1142 71),Z3935,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u51 Z1749 51),(R Z2432 u127 127)⟩,⟨⟨(R Z627 u69 69),Z3446,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4011,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1909 6),(R u51 Z2617 51)⟩,⟨⟨Z789,Z3653,Z789,Z789⟩,⟨(R (R Z1477 u89 89) u125 125),Z4104,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2072 57),Z2758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2764,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3661,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1482,Z4110,Z1482,Z1482⟩,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2891,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3823,Z999,Z999⟩,Z1621,Z2277⟩,⟨⟨Z481,Z3302,Z481,Z481⟩,⟨(R u71 Z1152 71),Z3942,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u51 Z1763 51),Z2444⟩,⟨⟨(R u6 Z641 6),Z3475,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1330 27),Z4019,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u6 Z1921 6),(R u51 Z2648 51)⟩⟩,⟨⟨⟨Z35,Z2788,Z35,Z35⟩,⟨Z863,Z3707,Z863,Z863⟩,⟨Z1508,Z4130,Z1508,Z1508⟩,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2909,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z3868,Z1035,Z1035⟩,(R u1 Z1647 1),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z530,Z3319,Z530,Z530⟩,⟨Z1189,Z3960,Z1189,Z1189⟩,(R Z1820 u44 44),(R Z2483 u110 110)⟩,⟨⟨(R u7 Z688 7),Z3519,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1381 27),Z4038,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u7 Z1973 7),Z2664⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 Z2808 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3742,Z896,Z896⟩,⟨Z1528,Z4158,Z1528,Z1528⟩,(R u123 Z2213 123)⟩,⟨⟨(R u65 Z405 65),(R u123 Z3084 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3904,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1698,Z2343⟩,⟨⟨Z569,Z3373,Z569,Z569⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3980,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1846,Z2548⟩,⟨⟨(R u71 Z727 71),Z3577,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1413,Z4058,Z1413,Z1413⟩,Z2005,(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2854 u115 115) u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z959,Z3782,Z959,Z959⟩,Z1562,Z2261⟩,⟨⟨Z453,(R (R Z3183 u58 58) u61 61),Z453,Z453⟩,⟨(R u7 Z1113 7),Z3922,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1730,(R u63 Z2398 63)⟩,⟨⟨(R Z602 u5 5),Z3424,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z3998,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1883,(R Z2590 u113 113)⟩,⟨⟨Z768,Z3620,Z768,Z768⟩,⟨Z1439,Z4091,Z1439,Z1439⟩,Z2045,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2768,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z814,Z3668,Z814,Z814⟩,⟨Z1488,Z4115,Z1488,Z1488⟩,Z2122⟩,⟨⟨(R u71 Z308 71),Z2896,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z3829,Z1003,Z1003⟩,Z1628,Z2283⟩,⟨⟨Z496,Z3306,Z496,Z496⟩,⟨Z1158,Z3946,Z1158,Z1158⟩,Z1777,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3483,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1339 27),Z4023,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1935 70),(R u51 Z2652 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2793,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3713,Z873,Z873⟩,⟨Z1512,Z4136,Z1512,Z1512⟩,Z2170⟩,⟨⟨Z368,(R u57 Z2927 57),Z368,Z368⟩,⟨Z1043,Z3876,Z1043,Z1043⟩,(R u1 Z1655 1),Z2330⟩,⟨⟨(R Z549 u44 44),Z3327,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1194,Z3964,Z1194,Z1194⟩,(R Z1824 u44 44),(R Z2487 u110 110)⟩,⟨⟨(R u7 Z697 7),Z3545,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1385 27),Z4043,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u7 Z1978 7),Z2684⟩⟩,⟨⟨⟨Z162,(R u63 Z2814 63),Z162,Z162⟩,⟨(R u27 Z903 27),Z3756,(R u27 Z903 27),(R u27 Z903 27)⟩,⟨Z1534,Z4163,Z1534,Z1534⟩,(R Z2218 u105 105)⟩,⟨⟨Z425,(R u123 Z3088 123),Z425,Z425⟩,⟨(R u70 Z1086 70),Z3908,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1705,Z2351⟩,⟨⟨Z575,Z3380,Z575,Z575⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3984,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1850,Z2560⟩,⟨⟨Z735,Z3591,Z735,Z735⟩,⟨Z1417,Z4077,Z1417,Z1417⟩,Z2022,Z2701⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2860,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z974,Z3787,Z974,Z974⟩,Z1587,Z2265⟩,⟨⟨Z460,(R (R (R Z3207 u110 110) u122 122) u125 125),Z460,Z460⟩,⟨(R u7 Z1122 7),Z3926,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1741,Z2409⟩,⟨⟨Z612,Z3434,Z612,Z612⟩,⟨(R Z1295 u58 58),Z4002,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1890,(R u51 Z2601 51)⟩,⟨⟨Z775,Z3633,Z775,Z775⟩,⟨(R Z1453 u61 61),Z4095,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2054,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3690,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1493,Z4120,Z1493,Z1493⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u71 Z312 71),Z2901,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z3835,Z1019,Z1019⟩,Z1634,(R Z2297 u61 61)⟩,⟨⟨Z513,Z3310,Z513,Z513⟩,⟨Z1172,Z3952,Z1172,Z1172⟩,(R Z1797 u115 115),Z2467⟩,⟨⟨(R u70 Z661 70),Z3495,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4028,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u70 Z1947 70),(R u51 Z2656 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2800,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z3719,Z880,Z880⟩,⟨Z1517,Z4142,Z1517,Z1517⟩,Z2188⟩,⟨⟨(R u1 Z377 1),(R (R u123 (R (R Z3050 u91 91) u115 115) 123) u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z3881,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),Z2334⟩,⟨⟨(R Z553 u44 44),Z3335,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1202,Z3970,Z1202,Z1202⟩,Z1836,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z704 7),Z3564,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4049,Z1389,Z1389⟩,(R u71 Z1993 71),Z2688⟩⟩,⟨⟨⟨Z188,(R u51 Z2819 51),Z188,Z188⟩,⟨(R u51 (R u27 Z916 27) 51),Z3760,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u63 (R u27 Z1541 27) 63),Z2253⟩,⟨⟨Z434,Z3098,Z434,Z434⟩,⟨(R u70 Z1095 70),Z3914,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1716,(R u63 Z2385 63)⟩,⟨⟨Z579,Z3386,Z579,Z579⟩,⟨(R u57 Z1235 57),Z3990,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1866,(R Z2566 u58 58)⟩,⟨⟨Z749,Z3602,Z749,Z749⟩,⟨Z1421,Z4081,Z1421,Z1421⟩,Z2033,Z2707⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2881 u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3801,Z978,Z978⟩,(R Z1609 u64 64),Z2269⟩,⟨⟨Z469,(R u63 Z3231 63),Z469,Z469⟩,⟨(R u7 Z1129 7),Z3932,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1745,Z2415⟩,⟨⟨Z619,Z3441,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),Z4008,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1901 u69 69),(R u51 Z2613 51)⟩,⟨⟨Z784,Z3645,Z784,Z784⟩,⟨Z1462,Z4100,Z1462,Z1462⟩,Z2063,Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3699,Z854,Z854⟩,⟨Z1499,Z4125,Z1499,Z1499⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2905,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z3841,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1638,(R Z2302 u61 61)⟩,⟨⟨(R Z526 u91 91),(R Z3314 u127 127),(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1181,Z3956,Z1181,Z1181⟩,Z1802,Z2471⟩,⟨⟨(R u70 Z673 70),Z3512,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1377 27),Z4034,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1962 7),Z2660⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2804,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3733,Z889,Z889⟩,⟨Z1522,Z4148,Z1522,Z1522⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u1 Z386 1),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z3900,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2339⟩,⟨⟨Z564,Z3351,Z564,Z564⟩,⟨Z1212,Z3974,Z1212,Z1212⟩,Z1841,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z720 71),Z3570,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1393,Z4053,Z1393,Z1393⟩,(R u71 Z2000 71),Z2692⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u63 (R u51 Z2824 51) 63),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z3775,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u63 Z1549 63),Z2257⟩,⟨⟨Z443,(R (R (R Z3179 u58 58) u61 61) u64 64),Z443,Z443⟩,⟨(R u70 Z1102 70),Z3918,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1722,(R u63 Z2390 63)⟩,⟨⟨Z592,Z3410,Z592,Z592⟩,⟨Z1277,Z3994,Z1277,Z1277⟩,(R Z1876 u5 5),Z2583⟩,⟨⟨Z758,Z3615,Z758,Z758⟩,⟨(R Z1425 u91 91),Z4086,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2039,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2886,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z994,Z3809,Z994,Z994⟩,(R Z1613 u64 64),Z2273⟩,⟨⟨Z474,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z474,Z474⟩,⟨(R u71 Z1144 71),Z3936,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1751,(R Z2433 u127 127)⟩,⟨⟨(R Z628 u69 69),Z3469,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4012,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1912 6),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z792,Z3654,Z792,Z792⟩,⟨(R Z1478 u125 125),Z4105,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2074 57),Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2765,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z806 1),Z3663,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1485,Z4111,Z1485,Z1485⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z301 71),Z2892,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z3826,Z1000,Z1000⟩,Z1625,Z2278⟩,⟨⟨(R u27 Z484 27),Z3303,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1153 71),Z3943,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1768,Z2450⟩,⟨⟨(R u6 Z642 6),Z3477,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1333 27),Z4020,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u6 Z1923 6),(R u51 Z2649 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2790,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3708,Z866,Z866⟩,⟨Z1509,Z4132,Z1509,Z1509⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2910,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3873,Z1037,Z1037⟩,(R u1 Z1649 1),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z533,Z3320,Z533,Z533⟩,⟨Z1190,Z3961,Z1190,Z1190⟩,(R Z1821 u44 44),(R Z2484 u110 110)⟩,⟨⟨(R u7 Z691 7),Z3521,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1382 27),Z4039,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u7 Z1974 7),Z2665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u63 (R u51 Z2811 51) 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z3743,Z897,Z897⟩,⟨Z1531,Z4159,Z1531,Z1531⟩,Z2214⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 Z3085 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z3905,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1699,Z2345⟩,⟨⟨Z570,Z3375,Z570,Z570⟩,⟨(R u57 Z1223 57),Z3981,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1847,Z2551⟩,⟨⟨(R u71 Z729 71),Z3578,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1414,Z4059,Z1414,Z1414⟩,Z2011,(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z2857 u115 115) u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z965,Z3783,Z965,Z965⟩,Z1563,Z2262⟩,⟨⟨Z454,Z3199,Z454,Z454⟩,⟨(R u7 Z1116 7),Z3923,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1731,(R u63 Z2399 63)⟩,⟨⟨(R Z604 u5 5),Z3425,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1292 u58 58),Z3999,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1884,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z769,Z3623,Z769,Z769⟩,⟨(R Z1450 u61 61),Z4092,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2048,Z2742⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2770,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3670,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1490,Z4116,Z1490,Z1490⟩,Z2124⟩,⟨⟨(R u71 Z309 71),Z2897,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3830,Z1004,Z1004⟩,Z1629,Z2285⟩,⟨⟨Z501,Z3307,Z501,Z501⟩,⟨Z1163,Z3947,Z1163,Z1163⟩,Z1783,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3488,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4024,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u70 Z1938 70),(R u51 Z2653 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2794,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3715,Z875,Z875⟩,⟨Z1513,Z4137,Z1513,Z1513⟩,Z2181⟩,⟨⟨(R u1 Z370 1),(R u57 Z2928 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z3877,Z1045,Z1045⟩,(R u1 Z1656 1),Z2331⟩,⟨⟨(R Z550 u44 44),Z3328,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1196,Z3965,Z1196,Z1196⟩,(R Z1825 u44 44),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z700 7),Z3546,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1386,Z4044,Z1386,Z1386⟩,Z1979,Z2685⟩⟩,⟨⟨⟨Z163,(R u63 Z2815 63),Z163,Z163⟩,⟨(R u51 Z905 51),Z3757,(R u51 Z905 51),(R u51 Z905 51)⟩,⟨(R u27 Z1535 27),Z4165,(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2250⟩,⟨⟨Z427,Z3095,Z427,Z427⟩,⟨(R u70 Z1089 70),Z3911,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1707,Z2353⟩,⟨⟨Z576,Z3382,Z576,Z576⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3987,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1851,(R Z2562 u58 58)⟩,⟨⟨Z739,Z3593,Z739,Z739⟩,⟨Z1418,Z4078,Z1418,Z1418⟩,Z2023,Z2703⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2863,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3789,Z975,Z975⟩,Z1589,Z2266⟩,⟨⟨Z463,(R (R Z3208 u110 110) u125 125),Z463,Z463⟩,⟨(R u7 Z1124 7),Z3929,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1742,Z2410⟩,⟨⟨Z613,Z3436,Z613,Z613⟩,⟨Z1307,Z4005,Z1307,Z1307⟩,Z1892,(R u51 Z2606 51)⟩,⟨⟨Z777,Z3635,Z777,Z777⟩,⟨(R Z1454 u61 61),Z4097,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2059,(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2781,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3691,Z845,Z845⟩,⟨Z1494,Z4121,Z1494,Z1494⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u71 Z313 71),Z2902,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3837,Z1022,Z1022⟩,Z1635,(R Z2299 u61 61)⟩,⟨⟨(R Z521 u91 91),(R Z3311 u127 127),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1174,Z3953,Z1174,Z1174⟩,(R Z1798 u115 115),Z2468⟩,⟨⟨(R u70 Z664 70),Z3508,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4029,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u70 Z1950 70),(R u51 Z2657 51)⟩⟩,⟨⟨⟨Z88,Z2801,Z88,Z88⟩,⟨Z882,Z3721,Z882,Z882⟩,⟨Z1518,Z4143,Z1518,Z1518⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3052,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3895,Z1057,Z1057⟩,(R u65 Z1673 65),Z2335⟩,⟨⟨Z554,Z3337,Z554,Z554⟩,⟨Z1204,Z3971,Z1204,Z1204⟩,Z1837,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z706 7),Z3566,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,Z4050,Z1390,Z1390⟩,(R u71 Z1994 71),Z2689⟩⟩,⟨⟨⟨Z189,(R u63 Z2820 63),Z189,Z189⟩,⟨Z925,Z3761,Z925,Z925⟩,(R u63 Z1543 63),Z2254⟩,⟨⟨Z437,(R Z3104 u122 122),Z437,Z437⟩,⟨(R u70 Z1097 70),Z3915,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1718,Z2387⟩,⟨⟨Z580,Z3388,Z580,Z580⟩,⟨Z1269,Z3991,Z1269,Z1269⟩,Z1869,(R Z2567 u58 58)⟩,⟨⟨Z751,Z3603,Z751,Z751⟩,⟨(R Z1422 u91 91),Z4082,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2034,Z2713⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z2883 u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z984,Z3803,Z984,Z984⟩,(R Z1610 u64 64),Z2270⟩,⟨⟨Z471,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z471,Z471⟩,⟨(R u7 Z1130 7),Z3933,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2419⟩,⟨⟨Z622,Z3443,Z622,Z622⟩,⟨(R (R Z1318 u89 89) u122 122),Z4009,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1902 u69 69),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z786,Z3651,Z786,Z786⟩,⟨Z1468,Z4102,Z1468,Z1468⟩,(R u57 Z2067 57),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2785,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3701,Z856,Z856⟩,⟨Z1500,Z4127,Z1500,Z1500⟩,Z2158⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2906,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z3854,Z1031,Z1031⟩,Z1639,Z2317⟩,⟨⟨Z527,(R Z3315 u127 127),Z527,Z527⟩,⟨Z1184,Z3957,Z1184,Z1184⟩,Z1803,Z2479⟩,⟨⟨(R u70 Z676 70),Z3514,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1378 27),Z4035,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1965 7),Z2661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3735,Z892,Z892⟩,⟨Z1523,Z4149,Z1523,Z1523⟩,(R Z2196 u59 59)⟩,⟨⟨Z391,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z391,Z391⟩,⟨(R u6 Z1067 6),Z3901,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1694,Z2340⟩,⟨⟨Z565,Z3352,Z565,Z565⟩,⟨Z1213,Z3975,Z1213,Z1213⟩,Z1842,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z721 71),Z3572,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1394,Z4054,Z1394,Z1394⟩,(R u71 Z2002 71),Z2693⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2835,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3776,Z951,Z951⟩,(R u63 Z1550 63),Z2258⟩,⟨⟨Z448,(R (R (R Z3180 u58 58) u61 61) u64 64),Z448,Z448⟩,⟨(R u70 Z1103 70),Z3919,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,(R u63 Z2392 63)⟩,⟨⟨Z596,Z3412,Z596,Z596⟩,⟨Z1280,Z3995,Z1280,Z1280⟩,Z1879,Z2586⟩,⟨⟨Z760,Z3616,Z760,Z760⟩,⟨(R Z1426 u91 91),Z4087,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2040,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2887,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z995,Z3811,Z995,Z995⟩,Z1618,Z2274⟩,⟨⟨(R u27 Z477 27),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),Z3939,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u51 Z1752 51),(R Z2434 u127 127)⟩,⟨⟨Z633,Z3470,Z633,Z633⟩,⟨(R u27 Z1325 27),Z4015,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u6 Z1915 6),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3656,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4106,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2076 57),Z2760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464817 ok2464817)
