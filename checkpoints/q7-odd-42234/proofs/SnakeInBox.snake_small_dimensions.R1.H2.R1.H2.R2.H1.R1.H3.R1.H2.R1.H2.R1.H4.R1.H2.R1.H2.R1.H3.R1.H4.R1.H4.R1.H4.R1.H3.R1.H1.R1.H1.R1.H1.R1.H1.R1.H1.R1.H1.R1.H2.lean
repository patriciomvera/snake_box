import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131407411994799) (lf 286739) (lf 286739)) (node (lf 101716168335497) (lf 3244397) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238779502624) (lf 119311441666201)) (node (node (lf 99516071190675) (lf 141304358756543) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 123156577386536) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 69825498701903)) (node (node (lf 120409073885339) (lf 3227925) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 136352864600136) (lf 99517816152213) (lf 99517816152213)) (lf 120410416455883) (lf 15504007363)) (node (node (lf 1008894837821505688) (lf 3547567) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860085) (lf 1008921229322191048) (lf 1117024664621465800))) (node (node (node (lf 13423149193) (lf 132507192074449) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034107016) (lf 3252619) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 9150593986187708924056)) (node (node (lf 1252017190694215698) (lf 141304358772929) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 62126769446953) (lf 128654940913716) (lf 62126769446953) (lf 62126769446953)) (lf 118211393151171) (lf 140202833862871)) (node (node (lf 10478020867438799962132) (lf 3178785) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 35737953443865) (lf 131955757547606) (lf 35737953443865) (lf 35737953443865)) (lf 663629) (lf 61029808136231)) (node (node (lf 15235080355) (lf 3162443) (lf 15235080355) (lf 15235080355)) (lf 103916399665309) (lf 14698586323) (lf 130857655943338))) (node (node (node (lf 13825851550) (lf 1859795) (lf 13825851550) (lf 13825851550)) (node (lf 129204361715875) (lf 3539325) (lf 129204361715875) (lf 129204361715875)) (lf 5570617411) (lf 122610245001371)) (node (node (lf 18143619751945) (lf 3162371) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961229026328744) (lf 2064508) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12101532530700077006856) (lf 9371950412022486253726)) (node (node (lf 4228112411) (lf 3195179) (lf 4228112411) (lf 4228112411)) (node (lf 1116998273120764056) (lf 139653010145376) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 6375989319) (lf 1071983720075411622)) (node (node (lf 99517413531813) (lf 3359063) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 14295916693) (lf 1024077))) (node (node (node (lf 12013723795) (lf 140754200232120) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 119856968712216) (lf 12684992683) (lf 12684992683)) (lf 46734412128323) (lf 16980287693)) (node (node (lf 101715631349897) (lf 3211529) (lf 101715631349897) (lf 101715631349897)) (node (lf 837768498751226002) (lf 117660629778496) (lf 837768498751226002) (lf 837768498751226002)) (lf 128107132035209) (lf 17248821465)) (node (node (lf 1318945) (lf 3522869) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 62128917192783) (lf 8121032745)) (node (node (lf 126455112851618) (lf 3514795) (lf 126455112851618) (lf 126455112851618)) (lf 140200551866527) (lf 122610110881943) (lf 69826438291535)))) (node (node (node (node (lf 1335443) (lf 140203773452463) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 3285391) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421873) (lf 123709622493337)) (node (node (lf 99516339658901) (lf 140754602934462) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 52232909938719)) (node (node (lf 120409073868947) (lf 3211543) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571364) (lf 119860995244116) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416439491) (lf 1053968771877191842)) (node (node (lf 2617548835) (lf 3227973) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 1728595) (lf 1117024664621220008))) (node (node (node (lf 147339658756124) (lf 141303419314353) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831894059) (lf 3449251) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 12765570287405265141786)) (node (node (lf 118208171548823) (lf 141304224686305) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124835161333661736) (lf 139650057355316) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 963883583378350274) (lf 122610245099727)) (node (node (lf 1286299) (lf 3178789) (lf 1286299) (lf 1286299)) (node (lf 106115288703145) (lf 123159932829786) (lf 106115288703145) (lf 106115288703145)) (lf 1679563) (lf 13208337187768711561254)) (node (node (lf 1351717) (lf 3342667) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 14430134467) (lf 8389533803))) (node (node (node (lf 3422724115) (lf 2039929) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 3441023) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 16980386011)) (node (node (lf 10330428900450345582600) (lf 3227907) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466419) (lf 116560715481146) (lf 1466419) (lf 1466419)) (lf 110514274869385) (lf 193520556818464)) (node (node (lf 6375858207) (lf 3178801) (lf 6375858207) (lf 6375858207)) (node (lf 33539064487963) (lf 138553901154406) (lf 33539064487963) (lf 33539064487963)) (lf 14027448519) (lf 7047274569)) (node (node (lf 98967590600869) (lf 3490135) (lf 98967590600869) (lf 98967590600869)) (lf 69823350956091) (lf 972894631594852500) (lf 62129856929895))) (node (node (node (lf 1220629) (lf 25502392380) (lf 1220629) (lf 1220629)) (node (lf 846773498580123812) (lf 131951596797976) (lf 846773498580123812) (lf 846773498580123812)) (lf 5704884293) (lf 1135030266031145116)) (node (node (lf 7969822186296669536392) (lf 3244301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286613) (lf 128655746220096) (lf 33538930286613) (lf 33538930286613)) (lf 8560226109437932765320) (lf 123709622460577)) (node (node (lf 53328528777241) (lf 3522875) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844221098) (lf 12396644407632502292552) (lf 62129453998121)) (node (node (lf 31338833174565) (lf 3424613) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588751483038) (lf 999917878962176150) (lf 110621361578709332299202606)))) (node (node (node (node (lf 1122313) (lf 9372026984762365821102) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 3457393) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744825) (lf 136904298930377)) (node (node (lf 810733705035423890) (lf 141304359002353) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 12027736546106405347394) (lf 69825364418591)) (node (node (lf 981886983818403986) (lf 3424537) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163456660) (lf 131955623329876) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 6644342821)) (node (node (lf 6644129827) (lf 3227975) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 5704933395) (lf 61030076801099))) (node (node (node (lf 13691617436) (lf 1085498367650955440) (lf 13691617436) (lf 13691617436)) (node (lf 10994736881380318609451) (lf 3187075) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933327044768) (lf 12765570287405265141786)) (node (node (lf 117658348617879) (lf 141303956250817) (lf 117658348617879) (lf 117658348617879)) (node (lf 106114751783081) (lf 1736788) (lf 106114751783081) (lf 106114751783081)) (lf 1646665) (lf 140202699612319)) (node (node (lf 12684861589) (lf 3309863) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280873) (lf 136354072559706) (lf 136901614280873) (lf 136901614280873)) (lf 1695823) (lf 131407277777095)) (node (node (lf 29140078370853) (lf 3162451) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 8043744303020015894674) (lf 876589))) (node (node (node (lf 5570224147) (lf 206716307046456) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 92369177608216) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 14698586269)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840803) (lf 126456320278586) (lf 3959840803) (lf 3959840803)) (lf 128107668906183) (lf 15101321433)) (node (node (lf 14966595743) (lf 3309873) (lf 14966595743) (lf 14966595743)) (node (lf 11584834534455804051482) (lf 138554169589866) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14966972619) (lf 62129454243881)) (node (node (lf 56628003266595) (lf 3490139) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705567) (lf 1540282755446358086) (lf 62129856897071))) (node (node (node (lf 46732801122323) (lf 69826438225983) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 98967321215016) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 1826911)) (node (node (lf 50031738724379) (lf 3162383) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 139650862661696) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1663051) (lf 876643)) (node (node (lf 106113677910173) (lf 3277119) (lf 106113677910173) (lf 106113677910173)) (lf 855786745484361882) (lf 132505178595533) (lf 132506789404841)) (node (node (lf 89464347826477860678582308) (lf 3359079) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356260921) (lf 123709622509781) (lf 132507192090799)))) (node (node (node (node (lf 145140367032329) (lf 7584211025) (lf 145140367032329) (lf 145140367032329)) (node (lf 8560118009301034123428) (lf 3424627) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 9150593986187843240136)) (node (node (lf 1237015) (lf 141304358969569) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 117659824472116) (lf 35737416622121) (lf 35737416622121)) (lf 127007083520195) (lf 123710025195727)) (node (node (lf 4093878299) (lf 3195163) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023605) (lf 119861129461846) (lf 66524816023605) (lf 66524816023605)) (lf 5436448843) (lf 1603338648525766692)) (node (node (lf 12013838499) (lf 3424585) (lf 12013838499) (lf 12013838499)) (lf 106115557187757) (lf 6107586627) (lf 131407411765419))) (node (node (node (lf 148439304618014) (lf 811091) (lf 148439304618014) (lf 148439304618014)) (node (lf 102815948431523) (lf 3416479) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 14698569931)) (node (node (lf 31337759301653) (lf 9482770506747171569856) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030833321) (lf 1884262) (lf 132503030833321) (lf 132503030833321)) (lf 57729796874309) (lf 8265145767599913156766)) (node (node (lf 2214846491) (lf 3457321) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184537) (lf 128657893703776) (lf 136902151184537) (lf 136902151184537)) (lf 7449747535) (lf 1071984270166999238)) (node (node (lf 10773132750418941878306) (lf 3424597) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298023808194401697964) (lf 186922681647124) (lf 925773))) (node (node (node (lf 10403094675) (lf 141303956054201) (lf 10403094675) (lf 10403094675)) (node (lf 368677) (lf 105563317338136) (lf 368677) (lf 368677)) (lf 8338874188302428700867) (lf 16980386005)) (node (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170915) (lf 138550948364346) (lf 12148170915) (lf 12148170915)) (lf 128107668906181) (lf 141302345490641)) (node (node (lf 12819095703) (lf 3391797) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559987) (lf 139654083887216) (lf 105016045559987) (lf 105016045559987)) (lf 16040845519) (lf 8121098345)) (node (node (lf 127004935774371) (lf 3408225) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 12617996332616565440534) (lf 61030076833871))) (node (node (node (lf 46732801187861) (lf 1720444884026638398) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 109962437656616) (lf 7449468971) (lf 7449468971)) (lf 116561655931074) (lf 53332690034719)) (node (node (lf 10404368998033204142098) (lf 3293455) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447603) (lf 123158724870216) (lf 103916265447603) (lf 103916265447603)) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 106113677893785) (lf 3408193) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 123709085556937) (lf 136905372803273)) (node (node (lf 101716168335525) (lf 3506535) (lf 101716168335525) (lf 101716168335525)) (lf 35738222010401) (lf 123709622509769) (lf 140203907735759))))) (node (node (node (node (node (lf 548883) (lf 140203773485263) (lf 548883) (lf 548883)) (node (lf 128105521160359) (lf 3309933) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238511067168) (lf 136903762043033)) (node (node (lf 117108257235091) (lf 140203773386943) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 126455112319016) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 69825498701855)) (node (node (lf 102815008776339) (lf 3277077) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 138551887888456) (lf 103916265447573) (lf 103916265447573)) (lf 129206509478091) (lf 15504007331)) (node (node (lf 1008911880453079196) (lf 3391811) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860077) (lf 1080978823360118984) (lf 1117024664621465768))) (node (node (node (lf 368669) (lf 132507192074417) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 3375481) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 1794139)) (node (node (lf 1252047977422446610) (lf 141304224751857) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11215908654132681343016) (lf 131953475846196) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 127007486173379) (lf 123710025162911)) (node (node (lf 10805813403) (lf 3211553) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023593) (lf 136353804124246) (lf 66524816023593) (lf 66524816023593)) (lf 630853) (lf 13208364209916567371846)) (node (node (lf 12013887651) (lf 3195211) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 14295916739) (lf 129207784521898))) (node (node (node (lf 1204243) (lf 1859763) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 3359103) (lf 129205167055019) (lf 129205167055019)) (lf 6644359235) (lf 999919527894007962)) (node (node (lf 10330428900450345598996) (lf 3187075) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1080969475564880044) (lf 2080894) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 114912455614661) (lf 1843297)) (node (node (lf 6375596059) (lf 3244331) (lf 6375596059) (lf 6375596059)) (node (lf 1116998273120665752) (lf 128658296356966) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 7449731143) (lf 1908841)) (node (node (lf 94569275629730) (lf 3408215) (lf 94569275629730) (lf 94569275629730)) (lf 1564735) (lf 14564368581) (lf 1024045))) (node (node (node (lf 12013756563) (lf 136904768684216) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 123155503644696) (lf 11879686309) (lf 11879686309)) (lf 5704818755) (lf 16980287645)) (node (node (lf 6789122479188201341064) (lf 3227913) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 119859653066816) (lf 1482805) (lf 1482805)) (lf 128107668906121) (lf 15101272225)) (node (node (lf 53328528793625) (lf 3359035) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276699) (lf 53331750395977) (lf 7047028777)) (node (node (lf 126455515512999) (lf 3539297) (lf 126455515512999) (lf 126455515512999)) (lf 864796144299262110) (lf 122609976631495) (lf 69826438291503)))) (node (node (node (node (lf 1597587) (lf 9372026984762366017742) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 3309935) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744829) (lf 136903762026697)) (node (node (lf 117108525703317) (lf 1153061708313116862) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 69825364451407)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571348) (lf 123159530176596) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509461699) (lf 860259)) (node (node (lf 2885984291) (lf 3342661) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 5839167571) (lf 1925227))) (node (node (node (lf 1417373) (lf 132506789224625) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 3473785) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 1558297154224275482)) (node (node (lf 118208171532435) (lf 141304224686273) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 1523770) (lf 97318524526761) (lf 97318524526761)) (lf 1035941177416278210) (lf 140202699612375)) (node (node (lf 10805813397) (lf 3227941) (lf 10805813397) (lf 10805813397)) (node (lf 106115288703129) (lf 126458467762266) (lf 106115288703129) (lf 106115288703129)) (lf 14027432133) (lf 13208364209366475784230)) (node (node (lf 29139809902627) (lf 3178833) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 14430134419) (lf 7584178221))) (node (node (node (lf 5570207763) (lf 25233924200) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 3473791) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 15101288605)) (node (node (lf 88520954929301) (lf 3260675) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 117660227125306) (lf 3959857203) (lf 3959857203)) (lf 119311039013063) (lf 1585320401457250336)) (node (node (lf 10805829787) (lf 3211569) (lf 10805829787) (lf 10805829787)) (node (lf 34638576115755) (lf 139653412798566) (lf 34638576115755) (lf 34638576115755)) (lf 14966989007) (lf 7047274537)) (node (node (lf 1368103) (lf 3359067) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 1761367) (lf 69826572574827))) (node (node (node (lf 29138736029715) (lf 17249050813) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (lf 11953868503918762827842) (lf 1135030266031079580)) (node (node (lf 7969822190145161576584) (lf 3260685) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638464533) (lf 131954281152576) (lf 31339638464533) (lf 31339638464533)) (lf 8560262138234951729288) (lf 9445746397715736690848)) (node (node (lf 53330676293661) (lf 3178813) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221082) (lf 12396716465226540220488) (lf 66527500509225)) (node (node (lf 26940786647049) (lf 3457381) (lf 26940786647049) (lf 26940786647049)) (lf 1144019871287591070) (lf 972895731106496662) (lf 132507192090855)))) (node (node (node (node (lf 40134926082057) (lf 9372026984762097385646) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521225897) (lf 3482023) (lf 128105521225897) (lf 128105521225897)) (lf 106115691323553) (lf 123709622395033)) (node (node (lf 954848893111279762) (lf 141304359002337) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (lf 12027736550504854511682) (lf 105784551419033653416149022)) (node (node (lf 1286173) (lf 3490073) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 136353669906516) (lf 1515577) (lf 1515577)) (lf 1053955576194228418) (lf 860229)) (node (node (lf 87650737709102135901454371) (lf 3342663) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95507501207548606221221916) (lf 6107619411) (lf 61030076801067))) (node (node (node (lf 385055) (lf 1153054011731607728) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 3219847) (lf 96218878664867) (lf 96218878664867)) (lf 9445602263833815416992) (lf 14967070931)) (node (node (lf 117658348609682) (lf 141303956119745) (lf 117658348609682) (lf 117658348609682)) (node (lf 132503030849705) (lf 1753174) (lf 132503030849705) (lf 132503030849705)) (lf 44535120453701) (lf 140202699579599)) (node (node (lf 1286293) (lf 3375401) (lf 1286293) (lf 1286293)) (node (lf 136901614280857) (lf 138553095848026) (lf 136901614280857) (lf 136901614280857)) (lf 5436465227) (lf 131407277777063)) (node (node (lf 3020234789) (lf 3277139) (lf 3020234789) (lf 3020234789)) (lf 139100905971885) (lf 1744981) (lf 8389484621))) (node (node (node (lf 3422773267) (lf 206716307046456) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 98966247473176) (lf 3288703013) (lf 3288703013)) (lf 14161600707) (lf 16980336845)) (node (node (lf 101715631349911) (lf 3416479) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840787) (lf 128655343566906) (lf 3959840787) (lf 3959840787)) (lf 128106595147913) (lf 15101321425)) (node (node (lf 10671579287) (lf 3162419) (lf 10671579287) (lf 10671579287)) (node (lf 11584834534455803985946) (lf 139653681234026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16040714443) (lf 66527500755017)) (node (node (lf 1324083581899038754) (lf 3318163) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11732417495893935505438) (lf 1540282755446358038) (lf 69826572574799))) (node (node (node (lf 29139004497941) (lf 210015244632158) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 1376296) (lf 7449485359) (lf 7449485359)) (lf 117111747322053) (lf 53332690034775)) (node (node (lf 50031738740763) (lf 3211535) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 116561655005256) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979623499) (lf 811075)) (node (node (lf 106113677910169) (lf 3309887) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 123709085573321) (lf 136904835915977)) (node (node (lf 89464347826477860678582280) (lf 3408231) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356260897) (lf 119311441764553) (lf 140203907735783)))) (node (node (node (node (lf 110512261243017) (lf 62129856716849) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 3473779) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171361) (lf 8265118743802991411352)) (node (node (lf 47830433718291) (lf 141304358969537) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446959) (lf 119858847760436) (lf 62126769446959) (lf 62126769446959)) (lf 118211393167559) (lf 140202833862875)) (node (node (lf 2214830101) (lf 3244315) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 123159664394326) (lf 31339638497305) (lf 31339638497305)) (lf 5167996997) (lf 1892455)) (node (node (lf 15235063971) (lf 3457353) (lf 15235063971) (lf 15235063971)) (lf 106115557187741) (lf 6107586579) (lf 129207851638955))) (node (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 3441021) (lf 129204227498147) (lf 129204227498147)) (lf 5570601027) (lf 14698569883)) (node (node (lf 18143619768329) (lf 9482770506746634698944) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 1917034) (lf 132504104607917) (lf 132504104607917)) (lf 12101532530700077023300) (lf 9371954918371161194654)) (node (node (lf 2214846487) (lf 3506473) (lf 2214846487) (lf 2214846487)) (node (lf 136901614182553) (lf 131956428636256) (lf 136901614182553) (lf 136901614182553)) (lf 5302214727) (lf 1071984270166999206)) (node (node (lf 95119098552483) (lf 3473749) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697948) (lf 1531270608053633044) (lf 925741))) (node (node (node (lf 12013707411) (lf 136904835801273) (lf 12013707411) (lf 12013707411)) (node (lf 499757) (lf 109961363914776) (lf 499757) (lf 499757)) (lf 1613893) (lf 15101239453)) (node (node (lf 101715631349909) (lf 3547567) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170899) (lf 139650460008506) (lf 12148170899) (lf 12148170899)) (lf 128106595131529) (lf 123710025113761)) (node (node (lf 14966579351) (lf 3424565) (lf 14966579351) (lf 14966579351)) (node (lf 105016045559979) (lf 138555109113976) (lf 105016045559979) (lf 105016045559979)) (lf 8781650092566125297862) (lf 7584161865)) (node (node (lf 127005338443943) (lf 3440993) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117039) (lf 122610110882003) (lf 61030076833839))) (node (node (node (lf 10182836931263069331474) (lf 1720444884026638398) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 116561924366530) (lf 53332690001999)) (node (node (lf 102815008792731) (lf 3326223) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740197) (lf 126457259802696) (lf 101716973740197) (lf 101716973740197)) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 123708011454621) (lf 3440961) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 132505178579145) (lf 136905372803241)) (node (node (lf 128104447402149) (lf 3391851) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 136904298930391) (lf 140203907735727))))) (node (node (node (node (node (lf 548899) (lf 140203773485231) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 3342701) (lf 128104447402121) (lf 128104447402121)) (lf 11806208974138999439392) (lf 123709622493385)) (node (node (lf 99516339626131) (lf 140754603065566) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 128654135607336) (lf 12819243183) (lf 12819243183)) (lf 47834058006599) (lf 52232909938767)) (node (node (lf 120407194820755) (lf 3326229) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 139651399532616) (lf 101716973625493) (lf 101716973625493)) (lf 129206375243971) (lf 15772442819)) (node (node (lf 1008911880453062808) (lf 3178821) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723570860061) (lf 1080987069898670284) (lf 1080992019110232232))) (node (node (node (lf 630813) (lf 141303419363537) (lf 630813) (lf 630813)) (node (lf 32438613270563) (lf 3408249) (lf 32438613270563) (lf 32438613270563)) (lf 106115288670369) (lf 52232909905947)) (node (node (lf 87421443301523) (lf 141304224751841) (lf 87421443301523) (lf 87421443301523)) (node (lf 11216124826914795126824) (lf 136351522422836) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 127008023044291) (lf 140202833862863)) (node (node (lf 10537361557) (lf 3277089) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023577) (lf 138552827412566) (lf 66524816023577) (lf 66524816023577)) (lf 14027432139) (lf 13208364209916567371814)) (node (node (lf 15235113123) (lf 3244363) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 14295916691) (lf 1071985919098699946))) (node (node (node (lf 1543675923) (lf 1728691) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 3383707) (lf 129205167022243) (lf 129205167022243)) (lf 6644392003) (lf 15101288661)) (node (node (lf 10330428896601853558792) (lf 3195139) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1080969475564880040) (lf 105565599039546) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 119310502125765) (lf 53332689952801)) (node (node (lf 4228112407) (lf 3260715) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (lf 7449862223) (lf 7584161895)) (node (node (lf 98967322140834) (lf 3424599) (lf 98967322140834) (lf 98967322140834)) (lf 35738356244527) (lf 14564368533) (lf 13429788193594112835628))) (node (node (node (lf 14161240211) (lf 1153058409375531192) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 126454038577176) (lf 12685025453) (lf 12685025453)) (lf 46734412161093) (lf 1135030266031145164)) (node (node (lf 7969714099905612644488) (lf 3178765) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834773) (lf 123158187999296) (lf 33538661834773) (lf 33538661834773)) (lf 8560262142083443769540) (lf 15101206689)) (node (node (lf 53330676293663) (lf 3391803) (lf 53330676293663) (lf 53330676293663)) (lf 105015911211163) (lf 62128917192781) (lf 66528037642313)) (node (node (lf 126455515504802) (lf 3375461) (lf 126455515504802) (lf 126455515504802)) (lf 1144019871287689390) (lf 122609976533143) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1597603) (lf 9372026984762366017710) (lf 1597603) (lf 1597603)) (node (lf 128105521160357) (lf 3375473) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389105) (lf 119311307448473)) (node (node (lf 117110136316053) (lf 140203706269886) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828761849185206420) (lf 126458065109076) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314800843) (lf 7047241765)) (node (node (lf 2886000675) (lf 3162439) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 6107603027) (lf 7449960523))) (node (node (node (lf 1679517) (lf 1153054011731804368) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 3506553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 1558297154224209946)) (node (node (lf 86871620378770) (lf 141304224555201) (lf 86871620378770) (lf 86871620378770)) (node (lf 106114751783085) (lf 1572928) (lf 106114751783085) (lf 106114751783085)) (lf 1035945575865450695) (lf 122610245099679)) (node (node (lf 12684894365) (lf 3211559) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184565) (lf 128657491050586) (lf 136902151184565) (lf 136902151184565)) (lf 1712333) (lf 131407277777123)) (node (node (lf 2751766563) (lf 3211601) (lf 2751766563) (lf 2751766563)) (lf 139101174472885) (lf 14698569923) (lf 1024107))) (node (node (node (lf 1812127763) (lf 206716307046456) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 3506559) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161584323) (lf 14698586317)) (node (node (lf 84122774184073) (lf 3293443) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 119859250413626) (lf 3557187619) (lf 3557187619)) (lf 128107132035271) (lf 1585320401457250336)) (node (node (lf 10805829783) (lf 3244337) (lf 10805829783) (lf 10805829783)) (node (lf 34638576115739) (lf 131957099724906) (lf 34638576115739) (lf 34638576115739)) (lf 16040730831) (lf 66528037642343)) (node (node (lf 56627600613411) (lf 3391835) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 52232641470535) (lf 69826572574823))) (node (node (node (lf 46730922074131) (lf 17181941948) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 138548666662936) (lf 3288719403) (lf 3288719403)) (lf 112713432342723) (lf 1135026967093543068)) (node (node (lf 7969822190145161560200) (lf 3293453) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661720085) (lf 136352327729216) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443769480) (lf 1859683)) (node (node (lf 53330676293657) (lf 3277117) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 12396716473473078771788) (lf 136905372803303)) (node (node (lf 31338833158153) (lf 3506533) (lf 31338833158153) (lf 31338833158153)) (lf 1144019321196232862) (lf 999917878962077846) (lf 140203907735787)))) (node (node (node (node (lf 145138219417609) (lf 9372022478413690945710) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160329) (lf 3359091) (lf 128105521160329) (lf 128105521160329)) (lf 141300197744817) (lf 136904298930329)) (node (node (lf 954862087519248530) (lf 141304359002305) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8781505959783715651750) (lf 109963242962996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 105785658223678075989245982)) (node (node (lf 2214830107) (lf 3522841) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 138552693194836) (lf 35737953542185) (lf 35737953542185)) (lf 1053962173398221003) (lf 7046996005)) (node (node (lf 11208532131) (lf 3375433) (lf 11208532131) (lf 11208532131)) (lf 95509714830349899919622172) (lf 5839151171) (lf 13355938164155175485482))) (node (node (node (lf 647199) (lf 9445818464106941382832) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 3375485) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 14967070923)) (node (node (lf 1253401) (lf 141303419248833) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 1785946) (lf 132504104607919) (lf 132504104607919)) (lf 57729259987013) (lf 140202699579551)) (node (node (lf 1548445) (lf 3408169) (lf 1548445) (lf 1548445)) (node (lf 106115288604825) (lf 139652607492186) (lf 106115288604825) (lf 106115288604825)) (lf 5436465223) (lf 128108608413863)) (node (node (lf 3557105701) (lf 3375445) (lf 3557105701) (lf 3557105701)) (lf 139100905971869) (lf 46734814781461) (lf 8389484589))) (node (node (node (lf 5570256915) (lf 141303956185305) (lf 5570256915) (lf 5570256915)) (node (lf 401453) (lf 1245208) (lf 401453) (lf 401453)) (lf 15235342531) (lf 16980336797)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (node (lf 11289668610479358230546) (lf 131953878499386) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 128107132035269) (lf 17248821471)) (node (node (lf 12819095707) (lf 3195187) (lf 12819095707) (lf 12819095707)) (node (lf 11584825526706189451290) (lf 136355548954736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14966972615) (lf 66527500754985)) (node (node (lf 1324114368627269666) (lf 3342687) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691405487) (lf 1540278906820018198) (lf 69826572574767))) (node (node (node (lf 46731190542357) (lf 210015244632126) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 102265856147496) (lf 3154468903) (lf 3154468903)) (lf 954875284611965122) (lf 53332690034767)) (node (node (lf 50031738707987) (lf 3244303) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 117661166649416) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829979639883) (lf 811043)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026805) (lf 132505178595529) (lf 136904835915945)) (node (node (lf 89464347826477860678565896) (lf 3424615) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356228129) (lf 136903762043093) (lf 132507192058063)))) (node (node (node (node (lf 11275534473) (lf 13577312605488242360368) (lf 11275534473) (lf 11275534473)) (node (lf 8560118005452542083208) (lf 3506547) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 9150593986187843240088)) (node (node (lf 47830836387863) (lf 141304358904033) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 123157382692916) (lf 35737416605737) (lf 35737416605737)) (lf 127007486189767) (lf 123710025195679)) (node (node (lf 4093911069) (lf 3277083) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 126458199326806) (lf 66524279119913) (lf 66524279119913)) (lf 630859) (lf 57731273482311)) (node (node (lf 11476983971) (lf 3490121) (lf 11476983971) (lf 11476983971)) (lf 139101174472891) (lf 102157552558725185994768402) (lf 130857656139978))) (node (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 3473789) (lf 129205167038635) (lf 129205167038635)) (lf 6644342851) (lf 14698504347)) (node (node (lf 31338296188951) (lf 9482770504547611443392) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607913) (lf 1966192) (lf 132504104607913) (lf 132504104607913)) (lf 12101532526851584983048) (lf 9371954918371161129118)) (node (node (lf 4228128799) (lf 3522857) (lf 4228128799) (lf 4228128799)) (node (lf 864792845361676440) (lf 136354475212896) (lf 864792845361676440) (lf 864792845361676440)) (lf 6375989323) (lf 1044962122311188646)) (node (node (lf 99517145063587) (lf 3490133) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 1531270608053633044) (lf 8389533773))) (node (node (node (lf 14161191059) (lf 140754200363224) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 116558433779736) (lf 11879686315) (lf 11879686315)) (lf 46734143692867) (lf 16980385997)) (node (node (lf 119307817394325) (lf 3383707) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824099) (lf 109964048269376) (lf 12550824099) (lf 12550824099)) (lf 128107668971721) (lf 141302345490593)) (node (node (lf 14966841503) (lf 3473717) (lf 14966841503) (lf 14966841503)) (node (lf 105016045559963) (lf 139654620758136) (lf 105016045559963) (lf 105016045559963)) (lf 1712209) (lf 7584161833)) (node (node (lf 127005338427555) (lf 3473761) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117023) (lf 119311441748167) (lf 69826438324303))) (node (node (node (lf 10182981046451145187346) (lf 141304358887647) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449468967) (lf 117659019165736) (lf 7449468967) (lf 7449468967)) (lf 116561924391109) (lf 69825498701911)) (node (node (lf 120407194837147) (lf 3178773) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740181) (lf 128656283091016) (lf 101716973740181) (lf 101716973740181)) (lf 12175328519692063703115) (lf 7181459523)) (node (node (lf 123708011454617) (lf 3506497) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504365) (lf 132506252353741) (lf 132506789159081)) (node (node (lf 101716705222823) (lf 3178861) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568176) (lf 123709622509721) (lf 140203773485287))))) (node (node (node (node (node (lf 141841429446674) (lf 140203773452495) (lf 141841429446674) (lf 141841429446674)) (node (lf 97318121808009) (lf 3162479) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421881) (lf 136904298930389)) (node (node (lf 117110136283283) (lf 140754603065534) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 131952670539816) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 69825364451415)) (node (node (lf 120409073901723) (lf 3162391) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 117661971955796) (lf 103915996881045) (lf 103915996881045)) (lf 129207314784459) (lf 15772442787)) (node (node (lf 1335331) (lf 3195205) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 1080987069898653896) (lf 1117020816129196200))) (node (node (node (lf 630829) (lf 141303419314385) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 3424633) (lf 58827831877675) (lf 58827831877675)) (lf 141300197630113) (lf 1558297154224275530)) (node (node (lf 118207768879251) (lf 141304224751809) (lf 118207768879251) (lf 118207768879251)) (node (lf 11216124835161333678124) (lf 138550545711156) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 127008023109831) (lf 140202833862815)) (node (node (lf 12684861595) (lf 3359011) (lf 12684861595) (lf 12684861595)) (node (lf 66524279021593) (lf 139652339056726) (lf 66524279021593) (lf 66524279021593)) (lf 13758980293) (lf 108202919607636519910162470)) (node (node (lf 8338730055520019054755) (lf 3260747) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 14698602707) (lf 925803))) (node (node (node (lf 1812111379) (lf 15168323762) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 3408255) (lf 837765199746654370) (lf 837765199746654370)) (lf 97322144410151951708749891) (lf 15101288653)) (node (node (lf 10330428900450345598984) (lf 3219847) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1080969475564863656) (lf 109963645616186) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 128106595147973) (lf 193520556818512)) (node (node (lf 6375596055) (lf 3309867) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399003) (lf 136354877866086) (lf 34638710399003) (lf 34638710399003)) (lf 14027448523) (lf 8121032807)) (node (node (lf 98967590576290) (lf 3473751) (lf 98967590576290) (lf 98967590576290)) (lf 35738356244511) (lf 14295802005) (lf 1957999))) (node (node (node (lf 7748434236364146507923) (lf 2072701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 128653061865496) (lf 12684992677) (lf 12684992677)) (lf 5704851525) (lf 1008926177527169180)) (node (node (lf 7969822190145161576596) (lf 3195149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 126456722931776) (lf 29140480991253) (lf 29140480991253)) (lf 7969930299079227113608) (lf 17248821409)) (node (node (lf 35736342732825) (lf 3440955) (lf 35736342732825) (lf 35736342732825)) (lf 102816351084699) (lf 62128917192777) (lf 66528037642281)) (node (node (lf 1384489) (lf 3391845) (lf 1384489) (lf 1384489)) (lf 1144019871287689374) (lf 999917878962176198) (lf 110621361578709332567638062)))) (node (node (node (node (lf 13020446866) (lf 8855513644349823500462) (lf 13020446866) (lf 13020446866)) (node (lf 128104447385737) (lf 3441009) (lf 128104447385737) (lf 128104447385737)) (lf 106115691389089) (lf 136903762026649)) (node (node (lf 117110136348821) (lf 141304359002361) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 1474612) (lf 12819226791) (lf 12819226791)) (lf 12027664488512367419458) (lf 69825364418639)) (node (node (lf 981886983952629915) (lf 3326231) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846776247694688404) (lf 128657088397396) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314768067) (lf 811077)) (node (node (lf 3422871587) (lf 3211591) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 5704933443) (lf 7181459531))) (node (node (node (lf 1679533) (lf 1153054011731804336) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 3539321) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 1558295504352788506)) (node (node (lf 117657945956498) (lf 141303956250849) (lf 117657945956498) (lf 117657945956498)) (node (lf 132503030849709) (lf 1638472) (lf 132503030849709) (lf 132503030849709)) (lf 1035945575865442498) (lf 140202699612367)) (node (node (lf 1319069) (lf 3227943) (lf 1319069) (lf 1319069)) (node (lf 101716973658265) (lf 131956025983066) (lf 101716973658265) (lf 101716973658265)) (lf 1679557) (lf 128108608643271)) (node (node (lf 3557072931) (lf 3342673) (lf 3557072931) (lf 3557072931)) (lf 139101174472877) (lf 14698569875) (lf 876621))) (node (node (node (lf 3422740499) (lf 25233924152) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 3539327) (lf 1417261) (lf 1417261)) (lf 15235326147) (lf 16980336853)) (node (node (lf 101715094462613) (lf 3326211) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 123157785346106) (lf 3557187603) (lf 3557187603)) (lf 114912455614601) (lf 193520556703776)) (node (node (lf 12819112095) (lf 3260721) (lf 12819112095) (lf 12819112095)) (node (lf 11584834534455804051498) (lf 136355146301546) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 13893198023) (lf 62129454243913)) (node (node (lf 56628003282983) (lf 3440987) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 52232641372183) (lf 62129856897103))) (node (node (node (lf 46731190509587) (lf 2089087) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 139648178307096) (lf 3288719399) (lf 3288719399)) (lf 117111478853827) (lf 1135030265628426396)) (node (node (lf 1269787) (lf 3326221) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 138551351017536) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262142083443753096) (lf 843875)) (node (node (lf 10625612834976808796184) (lf 3309885) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 846779546229620890) (lf 114912858317001) (lf 132506789404873)) (node (node (lf 89462576903014139050622984) (lf 3539301) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1581121) (lf 999917328870719638) (lf 132507192090831)))) (node (node (node (node (lf 145140366901257) (lf 1974385) (lf 145140366901257) (lf 145140366901257)) (node (lf 6789194545579406164104) (lf 3391859) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744801) (lf 136903761928345)) (node (node (lf 954862087519273109) (lf 141304358969585) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 118210990497987) (lf 123710025195735)) (node (node (lf 1946378261) (lf 3162395) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 139652204838996) (lf 35737953542169) (lf 35737953542169)) (lf 1679437) (lf 565285)) (node (node (lf 11476967587) (lf 3408201) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 5839151123) (lf 131407411962059))) (node (node (node (lf 647215) (lf 1153054011328954544) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 3391869) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 14967070875)) (node (node (lf 18143619768341) (lf 9482770506747171700960) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 1835104) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453641) (lf 9371954918371161194702)) (node (node (lf 1302559) (lf 3424553) (lf 1302559) (lf 1302559)) (node (lf 136902151184553) (lf 126458870415456) (lf 136902151184553) (lf 136902151184553)) (lf 6376005711) (lf 131407143297191)) (node (node (lf 3557138469) (lf 3391829) (lf 3557138469) (lf 3557138469)) (lf 7084401006900703232156) (lf 186922681647172) (lf 1024113))) (node (node (node (lf 10134659219) (lf 141303956185273) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 102264782405656) (lf 4094009381) (lf 4094009381)) (lf 15235375299) (lf 15101239501)) (node (node (lf 101715094462601) (lf 3482023) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (lf 114912455598217) (lf 123710025179345)) (node (node (lf 14966579355) (lf 3375413) (lf 14966579355) (lf 14966579355)) (node (lf 11584834533905444192282) (lf 138554572243056) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16040714439) (lf 57731273269289)) (node (node (lf 96218610196643) (lf 3375457) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 1540282755446259734) (lf 69826438324327))) (node (node (node (lf 46732801155093) (lf 210015244501054) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 105564391079976) (lf 4228243499) (lf 4228243499)) (lf 112163609419970) (lf 69825498701915)) (node (node (lf 10404224882845128286226) (lf 3260687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 119860189937736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979607107) (lf 7181492323)) (node (node (lf 123708011454623) (lf 3375425) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026797) (lf 132506252353743) (lf 128108608430249)) (node (node (lf 97318121824421) (lf 3457383) (lf 97318121824421) (lf 97318121824421)) (lf 35738356162593) (lf 119311441764505) (lf 132507192058031)))) (node (node (node (node (lf 13423018121) (lf 141303419363561) (lf 13423018121) (lf 13423018121)) (node (lf 8560118009301034123400) (lf 3539315) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 9150593986187843141784)) (node (node (lf 47830836371475) (lf 141304358904001) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446957) (lf 126455917625396) (lf 62126769446957) (lf 62126769446957)) (lf 127008023060679) (lf 123710025162959)) (node (node (lf 4093878293) (lf 3490077) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119897) (lf 128657222615126) (lf 66524279119897) (lf 66524279119897)) (lf 5436448837) (lf 61029808365639)) (node (node (lf 12013854883) (lf 3539273) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 14430150867) (lf 130857656139946))) (node (node (node (lf 1695919) (lf 203416228479026) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 3506557) (lf 102816082649251) (lf 102816082649251)) (lf 5033746499) (lf 122610245066907)) (node (node (lf 31337759301641) (lf 9482761497348356702400) (lf 31337759301641) (lf 31337759301641)) (node (lf 864788446912544936) (lf 2031736) (lf 864788446912544936) (lf 864788446912544936)) (lf 12101532530700077023240) (lf 9371954918370892693662)) (node (node (lf 6375612447) (lf 3162411) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120764072) (lf 138553498501216) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 7449731147) (lf 1071984270166769830)) (node (node (lf 99517413499043) (lf 3539285) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 186922681532436) (lf 8389533741))) (node (node (node (lf 10403111059) (lf 140754200363192) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 117657945423896) (lf 11611234469) (lf 11611234469)) (lf 4899512387) (lf 16980385949)) (node (node (lf 119309428007061) (lf 3178761) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824083) (lf 116561118134336) (lf 12550824083) (lf 12550824083)) (lf 119311039013001) (lf 15101272273)) (node (node (lf 8191210140627843104918) (lf 3506485) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399648923) (lf 139654889193596) (lf 103916399648923) (lf 103916399648923)) (lf 53331750412361) (lf 8121032777)) (node (node (lf 95668787273890) (lf 3490145) (lf 95668787273890) (lf 95668787273890)) (lf 140200551866543) (lf 122610110881991) (lf 69826438324271))) (node (node (node (lf 10182981059645553156114) (lf 141304358887615) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 53332690001951)) (node (node (lf 102814874558611) (lf 3195157) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995749) (lf 131954818023496) (lf 103915996995749) (lf 103915996995749)) (lf 113813212455107) (lf 15772475619)) (node (node (lf 864779649745649816) (lf 3522881) (lf 864779649745649816) (lf 864779649745649816)) (lf 33539064504349) (lf 132506252353737) (lf 136904835670185)) (node (node (lf 97318121824393) (lf 3195245) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238779568160) (lf 136903762043081) (lf 131407411994831))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c44d043bb8896149c23d43b9877600ac1dc4d7f915635f64368661076135ee37786f1168e1fac5a74c5780c202b21d8c3b118ad35e63fb81dd0e7535de32e886d0cbe315a6bac5290a2134de2538d3688eb14bc23a4d73801a129439c873d0fee077a6b8c52f08f535966b2875b0eba29e26b7c7f7106935b63a28b1c9ad71d8c5824d6990da359e1d78bb29acb2bfc3b18a869ac7358457d8763150535863a4874b14f1357e2f484cb0bdd35760a68159085d2ece32a8bb29ab71fe42ba88349ab30cd40be80ea9aaf184c3754d55875a0c2a6a9c49d0e713546403804098f317dc63c4d4f8fe620b25f6c7f717d935363b7873a9a970af42154d498632213a6a3cbdb1095351641b82871059234e46989d90d91350e512884a9a8306f469fc1d7043934f65248d3b996a212a69cca13133534de3fa87389a6b1dc44184d338ce61b22698cc45144934be4de88d9909a23645164d2d86662182695c33310bd309e61387229a5331142df4d27987628d2692c37310d9348e3f68be69a430e2c4344d1f8cfa337c68ecc230ba1346e51489c49a332f242e84d17948a270268ac5671372344e46a86c69a2300e41e988f7141225c2687c3b310d9343624487229a17241c5188920998f14dc6634d0986523282635c32918d5341e16b83970611341619482bd085123ee4ea88d18072234447d4d038ace1b32680c9f1148a265267fc5930ce618aa67ec8430f3d33ee08486429983169c6604cd199a216fa67cc9b71472276267bc8d5133133d622484aa99e71f844394cf182120dc249ec8db127924de514893699df2dfc4344ced989e300a675c68110f12dfe5bf895a984f309c4fc4ce996fe26e2673c7cd19cb1bbc3914ce38dde1ca2670c6ef0f9a1d143924cdf8cfa21da66ec6b319b7201c4424cd9893e1ce266bc87319ab30ec4eb4c61910e31844444cd3851e0102668c9b90d9e235646a89da999f26f443488d9147d2eee5dd8a42999b1db442e4ccb92b225e2664c6810d9a331e29c8872998b0cb4430495994722562661c75310a1330634b85e8997f15fc3be8836997b265c4f3ca3913cd244e4f0891299772dd43e68c3e997332cc4264cb78ef22172395c7d70e5532d646a8a26922f28c448b4cb3944e28a44bd4cb18efe310a657c15d07d532b643b854510e932ae01c80f911e6246651989189953328c4ab4ca78ba2150c4394ca58fa621ca651c8dd148621da650c2bd0861327e1d1836a993b1fe42bb88329937162c2dd493986f621a246bc8d71271326641f8957148a285264bc7f3105d3256354850d0c85324e1ce886c99231dd4647c33710bd32363f988869917321c4274c8990a2321e4348c85944a28de51c8a369907234c51b8868990317ec459885c98ff17d44314c7d8bf6226435086eb0bd217b42d4854910ba13342554c7b865a217a63cc59f0bd531de1ec8b8a98eb234c4f94c738cee21da638c6a10bd131be35685ee98db0e8c4364c6b857a10ca634cc5d05dd319e1ba834e98cb229c436496191b62582631c5fb1821318635a8c5f8ff6010262dcc5b136d31764ac8c5b91a63166512884e98af0ebc0184c5590a2289451c895905e5314e46c89bc98a3229c4304c4f8b7627ae4f58a13137531361798c4b937a31264f0895e988f265c622ca39136d310e198886298832f344ae4c3f90ea30f65118c3b948a290a61cc723186f301c5114c3590860c22619c6ab0bdd30c62438722985f266c5098a2a985b290c46e8c2b9446213a497ca21125d258e46e89629853127c60a4c27897a267646c899c984b12342e885450e45308e4e28a291491308619688b110bd307e24f873c983b23d44c8ca211321306e37b883e9833164c342848d0ba1305e23f8722982b167c2f985ea982721445eccbd912b13046457885c981f2254606c3ad10d9302e48e894594122512604c2cb07020bba603ca4513e1301629780309807119c38c4c0191322ffe30a886097fb0c3c5fdc3ab17f30ea40184bf78b1a20fa5fac59f0bea17a25f9c55717d12fc612287a497df07643ba873c97db1fd40204beb8fd61e925f4c29300812f9e44b888497cb1bc43ca4be3846a0db25f0c3e117bf0f7c0204bdd8ff222444424bdb93ce2f6651c8a2493ef284c4fb4bd7976e190a5eac0690b712f4e1f086b511192f460c2815e978f23945e34bcf826a0daa5e6c8d713d52f2e23385b697932eec4e04bc78f7600a25e2c6b117871abc0204bc18dfe211a5dfc8c5000d2ef603885b8977723744da4bb991ba27042e84b91800e06dc5c84bb78b5e2ed62d6800e9767194c01843a7874e0e940184bb185ba2ebe16f800e975b18042f54bab911e22225d4c805174f200c0204ba591e62e8e0148ba1918e239a5cfc29100812e763d38b38918323040034b9b8e0a143c3d14b998e0a1c1c0074b9780e22e5603c8b93800e2e4601488c1146223925c6cb8d11e12e3e4d08b8d946226aa5c5c2d7072e0daa5c4c49f0bcd2e1e2338af8970b142422c4b83800e00e44628a3311e52e06479803896ff235451d4b7d942a29145114b7b889e112c3ce4b798b5216ac0074b7783b21cf25bac74d10992dce3ac884c96e302342e44b6f8e9a212a5b6c31915592dae5568b69864629ca5b3c31306122d965568319151d2d8e5b18b470e8a2d525b1c7470eb22d125b0c1250061) (ReplayFast.packedGroup 6 0x19840184eeb8cba197c0184ee98cee377a105c20d041613ba76ec67b0d9a14d42e84ed7805a00bc1db4ec58e8e213461b87289cd70c341848131012531f6569837b15d131863bd8dc483c73b7444b8c6103c60a143fd8897110a1a8476e8ecf1d7e20ca63aca17107d309e25986c683c7225c76281e30ef60be642f824b86622a3a0f1cedd00821ad4774815905f22fd40a78c7d17c22ac444b8ecf1dd23b5c76e80410d6a348c6b181e31d6e21142c4884112fe04d4333802f16f2092c0d381a91d5e2fde2338aae85f3225c35a88850f8e05645fa8d231dba2f8476b8ee91d9e39ac2f485ef0c0611fc2558455108e0b244bf82f910be1d0c3bd8eb71dd6309c53f8a7b0e4631d45fb4c2794aa2abc55884670026309a775cb0d16562bec5328a830b1a119c0098c478b6e311c25e4cbd997a12f276bcedd112e1aac2d38889110a348c3fd804102aa056432185ef0ca63b5a774cedd112e1fcc73a8ccd0eda221c35a8ee78bbe3b96669873e9d8b3b7444b897f1d8a3b8e75d8ee18ff63b7e1ef88869dbb1acc5ee4edb85661fec41a4ed98b1a2f2a767c5ff196d3b1676287fb0ff21fb444b8ecf0d56169c3298889008205540ac86430bde3b5e22885129d9f04d444b8ec50ff21fec3f98ecf005e010435a8889029e056463e8bf50ccd3b3e09a8ec50ff61fe417183b71d9e3b5635a80409da706d4768c4671d5d3b3e44b87f90ff63b364448ecb87ba0102762c897110a221c35986b51d7a3b14764c3e31d8f0a144174ec5912e221c44286b30d6a3af435087791d7e0f8c761c28510653b061658aaa9d7f14b42c04ebd87b6010275dc04117c21ad44444eb982b217ba735ce6b0bdd3ade37786f1168523c651888f09d6b112c28949b7907e26dc2e84eb3911a22141ec88be940f28c45034d9d8072028447b8a09121927066ce89c09d630b2c1774eaf8b6e27ac38c4ead8e8a119c25d8c470b6d3aae05b8dc29d53223c4424ea7912e2172752c639108d3a8e12287a29d431fac41849b9945226e42db4e9f99d216da74eca2913713a6e287879c9d331ff444249e9945227a2488ca2912213a1e7438a4a9d2f226c4304e9591623332749c8b119893a463cd86429d1f20f42dc4dfd8dde1d2c6fe499994522662713c5f31c4d372e23f8dca9d1b207c3ce4e8b823a1b22744cdb718731bbc61c4e8793ee1c8a742c79b06e13a0e031810a9d03002c25280ad0bdd372e6e5879c9cff119c2df4e7d866a10a273dc05f06d539e62b38e7782da1b3a73ac8910fe62212739c4891ce317443918e6f93ee271a736cc3d10e5395e72b88769cd712ac005800d08aa39a617088469ccf1d146738def10ed39966f788729cc7076439d4e619272397e642884c9cbb1f1c3ce4e5b86e6321a4cdca13133612f272cc7c710e9395e61e884c9cab116c7234e538cee37e2728c47f0ba1393e40e8e4d94262842725c4891c93159c25d4e479096391669885b69c871224720cdf11c42174271fc2db108d31262cf85e6937b26f462482f09c7b0f2443a4e3b944a214271cca39044625941a745b1801200342d848f591ea00e271bc4890ba938d661c884a9c6732144254e298eca38a46f84e31875a25fa717c8ab106538b666a86c89c5705b43648e2991aa214a4efc9e113bd389e2cf8b889b7f002c0848dbe9c4b2114287864306ce2e6a689c8430f3927162b38d131389388e1c088689c43345c4eb4e1f8f8e20ca521ca43148a283270ec2d706d5386e04680ec9c33349c4344e178f9a1d3470acd3d10e5384e3648e1190d228dc4ec4e0f8f92383637b87229c170f0c4434e0180d23802704cd2505dd381e043830e9c0b0fcc3644e03867e02341a14e0188b617226ffcde5108d37f60da87189bf7180c6964c1d983a00e26fcc7651be223544254df7893e1dcc2ff84ec9beb17fc4314df380ee0bca6f8c5670d8d31d663a8a169bdf29244faca2913e931060da82ef1882300a6f6ca4d18a616da6f5c07718b7316c2dc4de98dfe1e726f3c325109d2ee623f8bb89bcb00240058708936f270c51c8a1691a7234c4db4de38b1612245e4c4670ba22f242db4de188aa113c2744ddf864a05b44278a278d92235646a8a269bbb0dcc4344d199a32370a6edc2a103e523764e088dd13ae1b226ecc16d0d9137561938dd49baf345c5114dd58ed6214246cc8d91391374e2c585b69ba3159c6e7c6730d8d37360cd88469b971f1c3914dc98f9621ca6e3c7c71109351e3af8d4718053716198885e9b87162c2dc4dc182c61b325bec83f16fa21426dfc5130c8536f61e48c7292ff224443648db91b625fa6ddc7d70e4536e633e88729b6f1d1c4254db589121ca26d9c743109536c63eb87249b5f1d844254dad88be120425e4dab8b2a23026d4c58f0b222e4a6d3c76d1146217a6d2c3730611368e3e38830977f001c49688c594662312463c8c708c62efa6d0c16b174b2e9401c4d9f8f2a147427c49f193e2367646e8a231095366e03982f0993701dc64d4d9986320b2c1ba82ee9b2f1ddc39c48e591ca00a26cac38b0632322a6c9c58b1b2301dc2dc4d8f863e213a461c2cf1183230c4604d8d891217426c5c84b00ee361e6c38a2c9b1328fc6c3cc530b71361603b82f0992b169c64a4d8380721f9447c89d31415089e113822b1b0318ac31380f101ea13dc2798b929343)) (q (ReplayFast.packedGroup 6 0x249a685c13b01e203d40b78d0b01413fde29a81b50b1a405437986f5201226d44df898112c218ac3138eb101e203d428c8ff6a0131bd437986ef0b6e370c2338071201140560da858d0596249c4a9883f139e314c4b0862b0c4e370c50c8eb101e2146403b837d202705bc808c8cf1249403e2c682cb188a25644d889b30b6e370c50c862b0c4e1bbc37986f50de2119c234807900ee01c4079900b0ba2345c4eb86c70d9214cc806c16f09f6269c492500b8a7640262489007800e264a802c2cb188a25644d982f31d621bcc37a807900e20df446088e5200711a42db5001919226927ffc67315953ff654d867315313fee5848673160d3fe65318ff314c13fde1be8b929feb24840b74ff38b1a1b1c3648cc711d624940b78115023618ac2dc8e9d139d32a61e48ca914313fc648c8b809fdf1b1c2ae882c9fdb268c27d4feb8b26174a7f4cfe906460c645384fe994ee0c745494fe7949232d44278fe594e60c745474a1986ea28627f1cfe31fca2ca43438b1a9fcb19dc33e8b189fc72d04593867316693f8611b87a09fbf172422485ea9fbb1acc76a4fdb8a9615542764fd9801e11542f54fd7967a2d5453586c90d8e05a40b18fd58aca15845d243ab811e0eac1854fd394e60c9c52a4fd18f5a2aea7e7c15702193f36193801303e93f2e0a881809f930a3414881a69f8f07743a04fc58f5a2d3a7e1c2450f3d3f062a8879c9f7f1dbc39c4fbd8ec238aa7ddc7a914d13ee60ad80b09f6f05b43654fb58aaa12ba6d8c6f71b613ece5558fb19df221da7d7cabd1b922aea7d6c7ad16a53eae3db87ad16993ea62b38013097d3e9e35b85590d7a00ec0ad88130e6217aa7d2c55910263e8e01d86be9f431c1c35dc2d9108d1ade35d803d0d6d3e7e2d18705108d3e7623784e69f37056c0594f998e021ce27cbc2d9108e066c1844f9586160c4416c81c29f1729cc1908a549d0328c45474d738cd6339e09985c898eb0b6c2d28846948b09743cf4a2180120b6c5104a398e761d04268878894671d9c4264a31836a3022514c6350f3928860438a1f861a0c2c13381c2943b182c50dc77310c528661658315142b06d41774a098a1e11624ffc16d064210124f0c8ab1925274e3808d7293a322b46bb49cd8b523a024e5c74519cd25d61408f8a805325d4014400792ea001a487c975121d24164ba89048073274c01c48cd93a62332475ca0911d5233e50488ce9197282446549a79412269a4a7ca09129d232651088c892572884495490b9442242a480ca211201238e51088e285ab28cc16a49c9946627fa4d1ca3313452506519894091ff28cc47f48f7946223da477ca3111dd24fe518893e920f28c448349279452249a4d9ca3918e9111e51c8446936328e44e649659472259248fca45123d064e5228192930329144e54969930225a248ac981122904864f08120930727844e8495593c2272241fca1f107d254e50e883e924f286441f491f942a20fa47cca1b107d16764d9859c91ef26c42ce44479306111a16ac95505a923be4a982d48327249c0c94121923e048201cc8f9007123ae47b8038805323bc01448e991d200a2467c8eb0051001e4678006919b233400348cb9196001a464c8c9000d2fc63838bf098831d8c620406580c601926dfc5af1b7d3e4e4558d689d8b1bbc762472b8dee1caa7a0c33b1e813cd619d8f34993f0b5c64f4d798e0635e25f5c6ff17d52fbe3818bee9e77097c79d4f91914e324a7c7c32d1a0d3ad62938eb49f1b06f40e082489f1709741614f8982da0c5c1ff4f87826a19bc7c2c02f07813e0e00d80ea9f0314343d14f7f8ade139a60dc4a70e81285e51c8a1718353df6286879c9ef705e42194f798ab2152c41a4f77905e153441b4f758a1a1bfc3ff879c9ee714342ad4f71893e17e42724f119e222c427b7c01b01d9256e514895a93f728e44fd48f3824610b2473cf5f0fba00e44798a3311ce1ed43d980289edb08d414a4f6b82ae0daa7b4c593160d3d9e11e836891e323c401c4f658a061e727b1c39d12fd3d8635088889c1b12247064f5f872221a27aec68310ed3d6e039839105e13d665d88f5106d53d5e2a7879c91db00a44e988ec9eab1a1c7a9c5930ba13d46081800e94271ba441b4a119422284c4ee4f4f82a210c27a6ca3713853d2e228879c9e931ea458a4f47857a1df44174f4591c223164628006974300a45d0894a99fb33f41b44989944226227a1c24306d1261e51989869e831dfc30b88649e7f1dfc42f4f3d80b2049404a4f3b832e071a79cc01b01c53cde0cf819d06d13cd600d861701d53cce30b88629e63097c1b44f2f8f5a2c3a796c57b106d3cae3eb88729e5315ac5c6cb8d00713c9e33b8e149e4b09141b44f23892e17aa73dc2df1cf53c8624b85e69e3f1aac4464f1d8b4e211a78ac47f1e293c6e0a5812303013c660bb810702bd3c5e22d8f158aba139a789c2bd105d3c463d48b0e9e1f1dfc4314f0d96221edc58a4f0b8a161162784c59316113c1e45a857f10693c162bd88309e0700e447888de9e031bfc3cf4dff85121e7a032c0651bfd3bfe01c88f112912636518898c9dfb1edc5884efb90ea3be61e48aac87cf05640ae8bf487cb0f9c01d83e49def1d4c244884b1bae175a77aca3b13b63a2c4344ef38d2221da778c83b1d0e21d2777c4a90a92155c4184eed8cc6) (ReplayFast.packedGroup 6 0xffa4a7c37d059609441a78d69079229da01bca4912b642dc52788db148e259416583c906ea414c1fe835105e200dc02380f9123a253c46787b9054942e62c58926a16f0b2c1bf90b580f20bc2829ca4f11b6291c4b28a4912b60b2c1e4837506a20d3c17883fd008e03e41368ff0a09f1474829904f158142ce0a8842ea1630bc408b8350a15f24644a0822f06aa011c07c509980261302827d0990c9e413c58950418fbe4102854c16f0d95413e53d831d209e1a0c340884f144a28bc5d9895912ca236c8548adf075e21b2854c2cb07920dd485450ab8f4e2d52609c1b50ec2304c75850538a3a414c5605051949e236c52389651492256c16583c906ea4142829d0532133193c58b50538596188c3278a7b209e19c434186810cfa2c1c2d38653176642646b48adf07920dd4855905310ea25ec4bc895b12ca0bc41a8834f008e42b608b8cab84f232aa855c375059629245238a4f12b6259446d90a985e20d441fe8f8907fe011c08a829900fa240447a509986260c6c430860314b9414e43683730762099456f83c907fa3e2443a82a114ba1f1c58886031d9e20cc68585e6a09f0b2c3118d6915be0f241ba831520a621da814c047209d147628e8a8ea00b1fac39c451d8a3a2ada4dccb370f9a2cea28ecac32052147453989b9213219dc8028b08a14f0c7483bc2cb20ed4266539831d1562213c5118a2d1876277c84c9005863a213c512895913ce212416581b50ec240142dac2f3107216d438c509990ee0f241e783d11ff23fca4dccac1213242344dc505d88fe272a4dccab5157e21dc1e483cf07a20b2c1a28ab10b1a26e27fcc58d05960c6c03b8d91136a26fc4c089610c560d1c17849b9836a417430185ff214a3fe452d89db08ce26e2852c31b189941764308313189a417452a4c4d80ee31346c85099949a277c52389b114923a74165909916262cc42c68677124e428e6c8862b0c4e03c407a80f3088a32a437886f5118a001c49189a902de1b2c28c90a18a6613ea84cd0991569427e2c785911181406e301901aa13b0ce452a509994923a7484c83130636218430185ff2137297476c8a5aa13306d4692ca4912b6349475850918b1a2ac2814d029156d41e613788f0a05340a4547503f8b36232272bc3c90646395a814cac30a3a29cc814831d0ec221345128959143241e433b903f166541e60da831d05961d844268a2512b20bbc50c8a2d13be288c61d8a2b11ae167c43b83c3068e41e45998aef21220c7416582ef06e617dc2f98a6d16063f3414b842f212b058436450919362380441c862aa0f306d418e8e0992b23822822c7c500522812814d08d195240a43a1875d212a424c8485029a1322b046549079195241140da82cb0bea424c8128ccd10c240a418985f50b3e256470082f30dda01a42e4866108ee00342248fdf1892056c7d386bd0e8200fc0ef5099958232a483c86ef036a0b2c2cf85f510c20c4c7009029948e40a284bc7a7150d42565ad90938bea2172848caed1afe2d52847c16d018d38064f389590e323804179508d8cee2ad2845c6fd0b3226ca844c16f0d9d421e0e781cd170542161ba82f09cdb39b4426508390962afa840c5630d8d41fe7138c2919b215640ad86bca0fb2a2482b8b54a0f70a841fe50799afa2bb283bc37d03620bba83ac1f503e606240ea5073854227fa838cab520df19dc55b506d969a159c57e506b89f62684472506999f216da833c9df0d8d4196436852920bd418e4b389cf044e0d3a3c7c78f0c4d41863e68cd71be1417e09a8666a0bb0ce47d9505b91b6293a82cc55f1749415e150831507f9415619c8864a0a729245238a4f12b6259446d905185e20d447c483ff022a011c09c904f81f201f4480891aa09b1bdc3eb89b32097291c43950498aae12a2823c55d0f8e20b2814d02910ed41166be8ae6a087164c55a4d0b8a92160228ec3450a3a342a820cb810f5e2e8a81fcd7d15c540f61e883cf174940ee18e884ea07328645ec8d488a3b3f8c28e8ab2a06f02dc364451d8a3a2ad281ac8cb120540c63b6885e8a3b2adc28e8a8ea05703d45c9451d8a3a29ca811c31305e114761658593204640ac5af8cdf14921474493502b8596164c81885930dda1bc428e887720562d4c7768a1912ae21b44c082610c4e40ce27887a28a3b1bc437a86f30b2629245238d1b13621472818c9b3148e40be43b8ac2a04f183c80d5023836a0b2c2c99023123e254c4d989b713ae255c4aa8983148e28642e99027158540b648088e8a04f05141e788730a8623ac492862b0d9203c481350239582408c4ac8a19205240ae6be8af0a05335f477c5027868e05bc18d8eb0a0471bc437a86f30dde164c4e189d9148e17442e981450d8e14d48118d7d15e228641e2895717022604462804d0c55408e1e78873204600e46f88a0b0fc940963b9885ca0470f3c4398543183a1242685caab1a162acc55b90218ce62ad2802ca7f166206d418e884f200a289280fc9571431342e5588ab3156a2adc5478d0b14e5407616589b28a3b18ac31380f51192269428e85d0a0370ce443050198f4e2d5a80bc13b009a045407b500b8dde1bd4805451d8a76147427d5015879e3672807c9b3148d3fde294852f08b1342e2c682cb201e270c4ec85d10ba61b1c364853502763fdc18a831b1a1618ac4e78e9d2012))) (q (q (ReplayFast.packedGroup 6 0x1664313513b825e03b289cc677227511862308ac2a2571bbc3a5871888c32adc2308037225629cc558913906260c7418d9127227721dc8878a46a24f19f455f912710c144e689c90b185960e0485851398c460b2c1c08e23147628d44ad896318760bc41a88877008e1a0c07c891b120244dc03e50b19ebe28ec51a895b12c642c27adcf5f16fe3d6a89bc6810d060b2c1c08e23147628d44ad896318760bc41a8834f10ea01ac655502da05a01f2895d12b14e544d68658a3ea267175c2e88051014144ae23080370f2644ac558831b1df2409c52a5131808a165c2e9512f9746430c5c0512d857620da895c0372217442c3c9512983620bd2892c55f0d991e4e3c99124a2470f3c1e882cb07021a0489151278bea183c52f51259476388a891cb8117461ecc857492387920f3c1e88922a243165c02685d29247213c512895920ee2e8c5c086811245447e48e80f8a1530004002859c924729244ed892321522e0288dcc5d214d42a666390a888c311845614a31827a1b22230c03708c2446c55b479392b628c20c8c2cb147628d44ad892712c60d441a781910f2608bc01181b101f201c417a511d863a304a88dce23146a30ec43b86810d0621d41c082cb12c60d3c13c83511476256c74e8623177a23ac5c0891d01f201e417a85b9031643b288cc07905e9445e16590b705e201c407c510d85ea16e40d590ec977b16445de4461806e44342308ab691f327dc47c4ca78d1e329a88ac5430ba140563478d1d19e511865398ef908c20c6c711838114aa28d461d8a3f13be430c51d8d1b12b60b2c0da82f500e2445433e858b202a174a88ad01b15654436539910d167a0c74889c84f22232894887ca371c454436230910b863a2afa1dfc6c910e61b1c0b08539085a10c4478826512420efc089816e88c3388c51f89df146a30ec51d895b1d3a0f3c1e882cb07023ac485b907705e206ac038846121871a04861446191e211845c04037806e2a3a884cfd50d8d441e55187cd153d441655087cb1545440e03a80c8a20323c45c090ed18b616dc234846311ca01bc46250ff8ede336287ec8f1170243f48768c5aa1fb01d4036846191ca118446250fb93462e0287cd0f7123e1c6416888c6a1ef1bd437988c4a1eb19f485d4037806e2ada879c7d7167143c659d87cb167100de01b8ac0a1df3644876c58f0b222312875c95f18a625745e690dca09f0674123501587a2405228ec1b51b3100de827851d006e2b0a874c3752181439e2c58b26a1cb26f46e146fd81f20d4201bc6fd006e43945448d691fd1439601b86fd063a0c546b48aeca1c7180424f85eaa1c3119c2dd40379ad200da86fc6ff183d435686a816f0d9107be165884f144a2564179807700e241dc85b8a2d13be288c61d8a2b11ae259443a88770d061a0486f8d2511e22e0446f89211292239448c816f01f21b3c1ab85630aca063400b82a703dd437e139827904fa07bc1ab81f101f21dac48d88e3002d437623387630b6e20e460150db84e609f40f84d25909e28946228d24a1b310f44d950bf91e2239423485be9a4b23c447a88e508c2436c46440378dfa188c01b90bf1a4a1a0c34090d915da3bec438884f144a256485b8965059621b41b98351069e32ac86dc59100e2316a230c58f08c216da4b3ccb512cd436631186fd006e34943418681079242fc43a90d912c228bc4278abea1b30b2c1e483750c4642dc1788071157e213c512896506a232ac1a74d258c4642fc165887707a20f3c1e48aed109e2894516895913be42dc83b86c921aa34940b750d5924223c4861ccc70d8d349603b82f30356349285fca49196a42fc4278aeca17f29244ad9077216e0b2c52788db148e25941e4837520a60ff41a8834f1d620bc414c818b218500de1658623151229dc1e48375006e213c43a8877144a1a0c340895912ca42dc1788351069e01c465546fd94e61bf418a8d6915591bf66b48a730dfa06d486a86710cfa21c41a287c7059621b41b98ed70caa3ac41db895712b20994130896312f20d4407790d90f8e42fc57587cb0f9a2ba47808ae6a17f3e241fe82a1217d436641788330eda1de42c085470c861e842c48eb7123d435653981b521a9435e2ff9024a1ab0d1443683731d62255c869cc3b1f6543463e68ae6a18b03e4605822ea17f29a485f8b209a4b21b41b9807705e2257c62989df1b2216fc36486c7213e05a428f88e48dfb1bf469290c4a19f1bc458f50cd80ee39fa37ec6fd218b35a477d46fd94e6431434086831ad229244ad90b7148e25940d881ab0596188c86683cf11ea2e04436837305e201c437e90aea19b29244ad90b7148e2594165862310da0dcc178835100e203e448c8aad149e236c1fe82991701431686283d110e635a452788db20a62ab2862d0c51ad23be2862c62314e621cc5248a4712ca293c46d90c512b642dc165886d06e60bc41a8807100ee03e448b892102de38b2865c9df0d91432630b9024a18f17fc27750c592b642dc16583c906ea0ff475882f106a20d3c14c829d0356430e03880f9128b246c48e8945045e1bf6464858f0dfa249a860c0771f12332c17850bf8b4e180c2f485e70152029c08586430a9e114428990bd801e253e383823b0f3d00de52788db148e2594524895b06ea0f243118eb120a6253c01b50bb8b16174a829c37502ca) (ReplayFast.packedGroup 6 0x388c51d8a3512b6258c60482f120ee448a490d0511c4628fc4ef8a35187628ec4ad83c9079e0f444909141222524867118a3f13be28d461d82cb070228ec4ad8963124242bc03c81b505e942be1e483cf07a24352490c87307920f3c1e88b111b921f4c8a388eb12822494490915910321b2a828c3cf07a20e04165831b1eb6388c51d8a35147e256c4b189811876277c60482f120ee21cc0d5807700d62c446e487d3228e44f48575029844e0e0416585b322ae414433b86831df244dc8b290b11c4628ec51a895b12c60bc48148350a2cb0c5455651638b3e16847f1513785960c6c7ad8677226d41462d98ef92272414443b4e878fc2121c7438cf2a2c316542e851238356448a8abc1ef006e455c113515980460b2c08d811505ea0d540d5822ea2af22c48a9c7b71579445e18b9152887b03a4075812b0305089e53981ef006e10f41138ac0a18b180c43150a38672286a819c47f128b162c2e849238ee63362113c2cb114e228c4a2822712460f241ba831505420ff44bd897912ee256c4b28c3b05e23ac483b835110ee21d465681170356050c33b87d51ff31f2c8578b8092470b2c56f8ae30cee16344918a49148e293474e89271362277c85149238cee0b2c43b88731b920f441e78ff90fa6248c5c0422785962c445978aeb22ae19dc2c683c906ea291c4d9896513621bb41a782270c4e088c8198b4c928b188c8628a49148e293c4b288db128a457c5564a1b8c2e286a221c443092125164ad82cb16222bac1e48375062a414c1fe82f11d620d441a790770532011c0d58945222d431631182cb157a3ec43418aad07920dd418a82a110ea0ff43ea87cb12f625e44ad896520ee0bc47588351069e011c08b81ab218940ee2ff8b88887b10f481d8ac0a11b26044eb503b8b6607bc01b88a7114640ec8468a49148e293c4ad88db22b245748afc3c920af0dd482b515d914e2ab28adc6ef124d45664b282cb165e2bac1e48375062a0ffc1fe82f11d620d441a7907702d60a6402381ab00fa23f449f88c1211608ba846d1590792423443b5159806e07bc453834515c619dc7d95157965e36f45755129879221da81dc03703de229c81d8a4f11b64534556503b8636228c4538ef9059621dc43a8cad0cee1a0c5718b2f06ea453481d87d512f623ac4ad891d1b360bc403580f8a0a34144556511385960df489441ef957e3f9488981ee9fcf01e46e141ef83de3f9c55f51518de22d3a808c7a7169d05be36486c7027605bc2b29010a29b0f248a5c3751f11414618a905083df07bc55b511b8e0e211a884c0f10c5507be55f81ef158143f600984bca113055c0334deb8fba41020f7c1ef14e50dfe0b788eb124907be0f78877006e42246f5831d06fd429e278879ca11300dc844831d1b1e28944ac8d9b145a277c88d8877079e0f4488450a5824a016404850899bd621da81dc2cb06ea3e241a8896512f13fce33b8fd78c9e2ad2655caad11562af20f7ccab03dd37ae55e88ab1df132ae33b8ab5087b193c56041ef83de2ada112c2cb05e20d441a78071028632aa0f7c2cb006e08940f7887710e60f441e783c91fae2a2c53f8a8914f629dc2c688ab150e37243e99147134610f418f8dea9faf21dc1e483cf07a23fcc18d8fd710ee3fe48a88b309fe721dc1e48ff3162a2c4c56f831d11562c441bfc767109a2894516895913be429c43b83cf07a221cc3e988eb124a0f24165892122820dfc1784ff390ee0f241e783d110e60b2c8a68b5b16622bb44558b551b921f4c8a38923934610f62c68ff313b6276474e8927136216dc313843d0a3613ea0f7c6770d061a0453f8b3316122cc48a8911b2076452c0f78a2d079e0f244ef88eb15c62494455816f165e3f54367492182de3f54366451d928208ba112c623006e147455f8a73156208948a6451d94e614745589151157d14765588623157e452c49081efa07628944ac851d03dd248618e903b145a277c65a86810d060f3c1e48ef9158222ac4788923157a24842b29088844b21dc1e483cf07a20c6c1128fd7962a2c4c56f8d8f223622ac5128a2d162225644ef8d9b2211089618d887707920f3c1e88873059643f45ad8aed11562d543e9914712323f5c1be81b120ee42944ab859121da258c1128355004603e27ebc31b00ee02d47eb89db1d3a256c877915583560bca87ecd8f21fa28b44ef90c29b370b2c1bf8d9aa2a70b2c874515180ee0c6c1658d8f144a25640da82f2a29f24444ed50fd80ee0c6c1658d8f22362894622895905e606ac87e514d90ee0f241e783d1229640ec51689df21a907be18e81b503dd452e18e884f17b242da88dc31d223545267ea9088a28f0f441e78b80a28b157c24284bea24f0f241df500d864e213a01bc037151d1e4643b83cf07a221a436390c3070614845d244618a4a16021dfc37b02da0ffa01bcac314e6118401b83bf156e44e455a43bf956e451418d8315063a0c4c23080370f22449c7118a3f13be28d461d83cf07a20f0c4338345077e3be23c8c3cf07a20f0c1a288671c4628ec51a8a3f130230ec4ef8ab50cee21cc3c883bf15bd1e4633b8e9d07a20b2c2c689270c4e18ac29f8791088a03c42db86c90d8e147c806514594e61e4c01b514392c229047115141a1861b247fac8f102363fd289fc59f0b9144f633b90c30d8e2e045d188c50a32)) (q (ReplayFast.packedGroup 6 0x164c33985d2a4ff229c42f527d8ab21e7293dc8030d5e223293cc13d027e21da93bc88d103e222293aca3712f149ce16789b2a4df09ec9375271831e0624177526f84de0ff2936c5350ad949ae36785370ad549a622e8b92a4cf0e8c187526591463332931c58d0b7149864578ccca4bf0a8492ec5671039094e12983fca4b7223c43652598fda22fa89fc5f7227d495e3b8873aa0a3414400a52558a821c8a929c97924a328dc690524f84861e92926c29307d5492e12183df06e142d61c490b49967213c65983fea4931a3c24285d0a48f1f2c43a5245829a02ca921c77510c549061c5807705e248fe4ad923d9476348291dc77b067926f603b89bd1b2543ae03b90eaa47322c43bc8864a2ff06d43b1917ea46f43b45c0523583be1cea919c1df0e8148c63ee88f0a45f011c07b522d9bae1752915c8ab10d91c564a9883f1366314c4b08a250b760bcc38a8850a45319dc43b862b078603bc1b54d4b9156352a913cddd06d548962c69224946319fc518496d919e25b41c9522580ee46ca911c91f1445414e1cb8368878f0f1c829522187a23d72675c7d319d5487e456886ca43b100c08e83fca437224c4425219a42e0ffc08d8dc2a42f047c6e152158c0217a2909c1af21d9484634d8888a41f06dc1c382eea41b090c3cf520b8fd643fa904cc4513661c3c2db520785e61c5c2df520582d21b3a901c17d086148060ae815706d947fe3528bdca3fb02640b080e2a3f705b41ff897b196a379a8fcc8b3198924a684f8929037147de0548182a3eb1bcc37a88c0a1d706d487582f2a2ff119c60182f3107245fa8f9c60323e30cec43051ef8912383a8e1c31706ea470a8f6c0ed01d205340c14e438b16390a8f5c16d11a6364a8f4c03f07c5479e39d874123cb1dcc25451e38e52478604e9086a3bf01e48eec46908c62e4a8edc91f146947660aa83e2a3af038c8eac1510305474e33e8fb2a3a30ccc8e7c08d061539be7378728a39b1de427751cb88a6152425751c9891612345c151c787660ed40184c0590da0ecc1da8c04a38b16346c851c38b1601dc4de85baa383112425751bf86d609841b8422d84ea063411651bd85421d9c40e51bb90760bba8dcc6f5059a249a5c8c1af1721401637f9004a36f1bd416689b2a36b2e8c8d251b387020bc462585b8a3630cac68351af8d66201c44651ad91423d828d5c153015946a638091a78e06003a8d2c54102922e028d1c06b059e0bc28d0c38b062e256c4f482f705de01cc035883b059a1c643e087c308be2e4a5fcc3ab17f1442e3b0884c9827442c609519f8d1633ca8cec7eb0e75466e2ca88c4a333196c32b8030a32f17ac2aa8cf4982706440f78c1315823be44578d76a31b1a2c4394c13832207bc55f918d063a0dcc60951958b1a18aa8c9c0570121464615d8832a31b2b04454886ca30309441a7517d80ee363c5eccbd905e109460c58251045d43e63ac884aa0ef1d944254ff98f522d3a0c8d153032125a64b48a409b0b03d4078807c832306445394a3398a6254a4bbc3171b0924962c58a7a832328cc16581ef230245f44928b5715de0f241ba8315032124961658abd1ff2185430385fb0c9225dc5708b0714be0dd418a918d199624927fccabd114a192483b8ff912ba255c4ac8bcd130230ec4bc916b231a2b8c345868d170206d43ae87a71346196456f858d0f7243e400180f5231f13ec317518d879245a283bc31310c13fe650c8aac92ef0b2c348868f0d0e2b8c1e48375062a45a44bd897912ee256c4b28c3b1d620bc483b835122d621d40d581171ff1462e2e486572313131c8c2c44908ed43863d38b1e91f701dc870469391f61a4a8c0d1812309461e228854f0951461655e8aad22db0c548b6518393ea346c8ac5181946607bc8bed17d158145fe62585baa2fb22cc6bb517b8f4e2aea8bcc8731b921f345a14967869e259c4264a33946629ca8bbc6a30d3e01020c8c19122d145ce6b48ab4a2d70f3c8b2c7d510e941f65118c3b1f5d28ce8b9916b22ca41f477c8a32a2eb0ebc7755173958227440f751718ad245be01489aea2db0f248b4905b10ed28ce4b08959145e25e4519516b863a0c54576507da2ca3be48b58a2f11b645a45564a33946641f28b5ca3314322bb20c8c97b12f225dc4ad8965187641dc758835103220d3a8b4c37520f5459e5738e2715c145965aa831d15d60dd46094b898bf22e2283ecaed06ea41f28acc48922af1c8c41c85d0a2931db443151418642449a89ec7bf0f7b44e43de88e4a2730e14434513793b63bd484088e49d57346c74e8eab2175448e190816d0805446637d81cd0e49444e225852708ed44363dd8ba283df07bc54750b1a26a388a857c4890975414647188e8a05305b403e4f5b8d8e04fc36749218b1a16da28ec6a900811206240916084f305ac36442278f4e2d4a0f7cac3006f00dc55b4191995a21d40d5814304f22e043e5851c806f29cc113838103de0b2c01b9029124244e45588e23146a258c61d835110ee32b443a8143059628d44b1834f04f20d4451d895b007223ac5c08947123a06442c890ed01f206ac88c492192423be2492c31b1b09248645889211eb62ac455e82cb0702388c51d895b1d3a1a048a3910d0f7e388c1e880790d020f3c4758925147e277c1e4914896ff2dfc1784f5b85960c6c7ad86770702) (ReplayFast.packedGroup 6 0x13b4295847aa80b0a1410f540382b22fcaa00c45b09d54ffe3db8b20a7fb006c11052418036087a8e9d00b14bd40262c5900898270b8c609419183ce0642875c31b21d546ce2c691b2a2fb0fbc8e94fbd863e45f2406c86f248100de171803690170c8c7de4669901600fc40646658cca00b43344c1383ce304a0c8c86f032146ce16591b2a4830b8c0c8403790de00da912c2cb24493f7e2d18fde9c570c94715500b862e4902222c44520154fee2ac8fc09f9b1dac7e64dbb8dee36ea7ecc8411fb147be3a791eea62f1fdc98b4fc78e063f1a751c7071d454b563fe92d4a09f0a2482753a38a9e4e8a96fc19725bd46ae02f91aaa7f32d0c3d48b44a7ef116c27253f58f6e2d129f9c7b71545406680c8b509aa7354c02050aba1562d3a9f8cb1516be43d459253ef80d20c2a9f6c67d091212ec8ab8994a7d70b744234da182ca36829f4c59f108d4f9e33b86c6a7cb31146e9406b80d60bca9f1c5dd10b94f860048090994b1a0465253df8d0233ca9eec08d27b70cbc18653d986520c229ebc19f03bd4f564589054a7a7065c0e14c17982e139a9e8c06906214f3e046830e9867169c61953cd801202529e5c32f0c1a02347b74f45802a01c47a253c987fe101413882a4a78f1fb444f93c587b2221a9e1c77f09dd2efe5df81d29a9b1fcc6a653c18fc64efe43a827b27554ef63e191369cb7396c42553bb801602429dcd01b01594ede70c8874a76b1d8c009832102da0a842b386cd13b624dc4cc81f50e2e42629d9c60f22914ec68e691c109d94ebe29086cea24b1a0489253ad91c2005a9d5c6ef0e494a2618b9288a75306a418453a78646442a9d2c221043e06540e353a388a212aa9d0c27d17014e7e2c986871b194e7643b939b828a174a9ccc58b1c8d4e5e1c78868a72b11942db539380d2316a14fc29b053d4e468538626a71f0fac0ce8370a71b16b4423538ba5f20ffa9c4c09d0d22174a88ac5452229329e68b8c3b194d4e1e6749262a70b1f2c71e53838e821ce41018788a703206425d537fa21a2e029bec1630d914dee22a84aaa6f31154257537784aa0ff29bac84b17b61c629b9c10906dd4dc6480807aa6df0e04178536d81be025a9b5ca25144626c461d878d8c4e1e34439516fa2de15aa9b4c9ad0ad54d9e4fb8a4b1b7139ce2c58e72a6cb185c3058096a6c749d41ff53618d7a17a29afc16d1c594d76227847aa6b737bc43a535993be37c29abc44f08ed4d564f389c2a6a7164c8079284a2ab0b348aa5351987632929a7cb7b08ed4d361e18876a69703ac076805701654d2638c883b05e54d1e27691c109dd4d1625784551e954d0e01c893103a54d0616b8aad267f0dec555533d87460b5c1b44475826611d40058092a6770b5c1849339873e0e8401853378cfa21cc2e8854309214cd61ef880511194cce121836905261e7a998c15d00814cbe0838040a2cb09c48b251e38eea310a2cacc071a2e455c2e885d70fc220e42ca859723c5455e6038d1722ad4cb6198833300394cae00e84e8a6530cb484e8d93151d40fe2cc903ea64f0b5c8e75325893e30a487f8f992647029c8d34f718ede127c2fc857f1ee24c8c2978d710cb630a4713803102b61b5434f8041055e35ba991c5a91f32179c3fb9176a64326c4313919510ee14fc0a08047022e09fc47588f51702247446490f701ee0b444d9531f8cee212c5128a23145a3c9c72389b11876277c2348467232a21dc86186c7028209fc794531d9dd64c6e1d2886ca63316345be51bb93d2256c8dd8718a62f1dc498ac1db0e7505c64589315085a05c4018531591620aec2155313a1021b1c364855f023a2e92988c4990e794c3e44a8cdd26124c3602086b526170f744445309912a4c1e404930587b6221a981c89b19214c067138c2902b602b297fc8ab057a20da97ec2d925f70b6c00752f990ea32b493c827317014bde03c827919f2370a4d3c4fb134e247297ac565259d472e27791cb09d54bce26c8474a5e30c3402e8e6a853f0a7c5d25161886e4582877c07702da4b0c06490ef11c20062977c13502520db2976c68710e54bae30680e4a5d3229c6be52e78a4e14428fdc32523f54b964bf92e387663bb2970c1330cce171c2e284e6a5bf097c12352dd88ce391a96dc12f03014b66094810ca5af0eb491552d58dfe1d02969c30b061e0cc40e152d18d220f3443c52cf8cfa1b1a5c8c46908c62e42965c6ef258e4b2496552cda38e21b2965d087170207c412a8ba2a593073c86d8724a58f06cc0d68b92a58b162c2dd81b52586118c17982f7059e485c464825b11d14b0e0d782cd05e54b0690b825b11c94aae3bc92aaa57f184481252bd9a6216ea95dc58b257301dc62752b78ef6219295ac77b1821450e8a18c08a5671bfc400920ca5631ff444352af9122221a936c013213249b425e52ad82a604328bfc6871b91313e3b18467189e45fa955c61110b94aa61c381b705ed4a9e24492a58b2619cc2e852a38d5a17a2950c09d0d1242ea94fc29d036607c287ec74b0912119c87e528b80264a2a94ec68d10ed01ce1c8807305ed4a6e3478cf2a2ff06d48bf883b18054a663eb8874a52f157414b8830a52b117c3798718a527157427452918aee20b2947c16d01854a363e3879ea517120c25e5289a48220f46c85287879a2e92942c68710ed4a0e4488888a503)))) (q (q (q (ReplayFast.packedGroup 6 0x2b02ad1c7a91581568605385eea05703c4815559f8f522aea83dc32320f5557e24f955eab3b0a3c0ef559b8f5a2b02accc3bb09d1565e7ee8e26a64b1dbc99255959fa22b0274fc4671d3d564e3508e74ab232b4c3d48ad4ab1f245c07b52af8ff64abaa46c5f3291902462e48ce70121486e352921aab1b3cbc58a558b8f522a9aac4c2b1042d555602084a12aa9561e88b8a64a9df201ca7752578fe6495aac2c7a91649560ea8d8b20a36701dc56291b315dd5606252800eaaff12943a0557d91a616e214ec22716b1094e129829d03e9440e0b39102925724ac474557b8fe6227c44555798a1e52b2abbc4a7008155d602280a2aae722fc4444cb98ece32e4a94557186f60efc6418978aadf0074276556d8f6e2d22ab5c21f043a098c161556990062232ab3c701001d559673580930056070aab1cb030f5a2bf2ab0c2630581557e3bb873e87070e0c592555d8a9212a2aadcc8512710e0e1c18b1eaab3201c4048040aaaf008430c80e8aaab3f742d485eeaaa7126c2f655518fe2553e1598830aa9b0b64007554b8b1626daaa4c7a10f3a069412352318fbe48c2aa3c77125fd55161ee8886a45b162c916884a9c0b022418543f18cfa551443483f1109e288c5168c3b13be381466f43f18cfa0fc41fc8e2d19bd551633e8a3b146a28fc65a8c3b13be213c66f83f50d91550e4148268aa83163462d553f8b5e003a695cd2b1a5a185c3c2553d87fa332c177553b91623b3aa9cc5f5189154de1d28f66aa6b224c7b0553394aa54c61928aacaa5f182c3bc8ea6aa5b4b8c436506988ce41a46e743838f522c821a9c35706a60b44169838507062e4aa95c77324fd39963eb8e651b6154a61509122aa4f06f41844c9994321bbc64c50498e76412439e47bd944a288c51b8c3b22d6549c3de87d323191ef61e887bf0f79549e5118c3b22d6289451b87bf10ee32b434687bd91e21ef2a92c7f9008109061208040aa472214443815d0d4a3af2a90c845037e0ecc187551f9012221a4b3c3c912cd54761b7815502190e6e1cd83990061546e3db8b24aa3321043cf55179122545643683a51dd9544e3d68b24aa230c24701830eaa1f1eb458f550d91524c72a85c59f1565542624489b6a6ef21d46568d8284af096c9bb425384ae094aa83c10d006205541d2823906d154162ac8040aa070d94a5255018fde1fc402054ff8fde0102a7ec7470ec22a0aa7dc761151553e612d896ca5b30dbc1b4815525b153de2c594f5a446213aa79c1b704b60bbaa78c76f0fea53be24e873ea9db28d461d83ef29d73ec456154e98ca2193401854e7908a168c2d294e5861a06f40074b7586322dd25fcc08d17f1538e13381c6a9c3049c08654df862e468aa6ec6b10081536e3388888a9b317947dc45838dd614b42c154d78d423d84442829307c650c40a785ed099a1baaa6ac6a11ec222141f08bf30bce17b4a69c5ab015953464578ecea99f30b49424bf9a39e0c345fc8267299b04d41de54cb8ee613a42728617003953262f385ef0c0202b2a63c3a5176553162a994c38b4e190c61994c1825250a2a5fcab9157e2dbc55e54bda97617a42cf85ab012552ee02b80aca9730f7c1b4828d11193dae0ae8f6aa96f210c39e8f99296b0a440ef4c718bf631c2a59c00b001211ec01781c6a9634dd442588390dde43dc3798a23131e30ec68b9336a95f21e46f793aaa95b1e8c3ce828d048d52ae057815ea94f1e74a5387a0a9531fb43ce87a1110e529e38394a58516091a966c6532599528e099830aa943229c6b4549f93ee292c3e68db8a56f0cdc45892b6a113210c420815b211152762a784510a21526e006850b049152663ba873a983f1ddc60f549785ba003aa4ac80911194c7e3a38f270b1a1f3498f542982a650a2a49c75f08ce12eaa48c10106dd523e11e879ea91b126c2f3544da89a2a8aa45c7d7154149063be9240a913020c05380e6a90f22d478954858de2488aa41d479154552060be86eaa8ff1ea4550547d80361872917c62f0c4e050c917547b8ff22212a3cc7a7154151de1118268a8eb0abc41954738de22df2a38c3dd1d7951be15d8432a8db02ac007546b82b2019aa34c67d1bc6162c5248a47149a3a7468d8a3713be374c6e185d110d24b3c234811f091a519e3e1916ea7634ec4108c2110039519619d8f6ea8c720b4a30c54708c1517e052800ea8bb05dc020545b83de2a42a2cc82f28af097415f46db8db620caa2ac05301ed3aae75586c8a8a705947ea545183b20872a27c5fb0bcd51363db8aa6a897155466954498d2221dc0a285d8a88f1a6402054459a4e44a2a21cc3b130221dc439862704fe14fc6c154418a1a50fe28784a8a87b1de42bf861124720ce419b801d239a13b42248d70a8771de430884e4a8731eb455054378a52144aa1ac1b514e93a067408a72a8670c54539543182b20f8aa17c6430252042aa16c02b0cdd50ae3db8ad4a853017c08554039112500c4424e498eb6119c72454278e921d1457f54258dde1c8c3a58745150d508e4cc84ba972b163c0d78b94a84350743218129283f14b4337541d8a8e14942c2541b8776190c094852f0cdd506647c8e0ea82f05b44698d90a51f01dc18b928ea82b04c41e0541385161e7a8b4ca19199645a2a08c6b3281f200c442540d900a221aa05c293101d5026257940789d6) (ReplayFast.packedGroup 6 0x24e45764fc5996a213455f4cc58a5e5b2c23e43e98a5e46242d38cc50d560fa2662c065198a057431a96b307d933162d3852f23120fa61f484d90bcd0fa62d3852f08fa444c32885c32d1501961f4864500ca33140ae964d1f8a33140ae806507d253a432785c70c8a168429786a919a6010414996d307ca5b54237877f2c964bf419696d797f60c2ab6ad18926ae11dc3a08847001600343c282e1066e07045fd8310ada73314354815d07d23f1402082930c8a5a1c03294e92c8a0f927e2ccc50ce201941f4864f1f893b0e1498ec2998b0fa403285a1198a598c1f656cb8b42444cb658476aceb1edc59f4cc587d2168401f8eb52d963312b22c8b1232133161f48645007e5a1c29785c300ca53a4327845b08ee59143bc877f07ca59d46629648aceb0f94142828b081610441349649037e2884007564585160a4c1f296752c8a3adab3ac7432bb64644b0b840b2cea550ab45c5ed2852190a032c3e90c9e191403286af2d0e5a2ab60c0e506795afe37687411d6d01961f485a100ca002c22596c880cb0fa42d0966329d2193c297847709aa0194b5f83e32bb6227c3fc9190ad7f0104b31c03d02aa3ad4321406587d2193c32886450b4200fc01d829307b63ad4321810b110a01943b9876f117d0fa6297845b0776131cb3b8d7126ba11f400585ad09b25afcb6086490c860574b6983e92cc65936b2686beacc717ac4238c5707ca5986453901a87d35b4c0ae86711766598402083e90ab2598c15d8e2eacc32ecc3a1867105260a3c3a08eb7050a0a2c1e183e5076209a40d496612c1e21dab69c5ad001a002c440886d2da3471c73456cf93da2f346298a2b2d8b212c5898dd316455b06297847d1ae259dc1dd83c30e865b04b6696c52c4d5b361dd8d710b5a5b2e00596c9ad7e190ab63c7431fa25b0ab62c7792bb55b0e58a8b2527322d6ab60c00b2d7e16b4321968b82ba220444186af2d155afe094815502155af699c830ead771de4ad356b98ef21dcc40956b7a7f60102b5ac71913ce5772b59c2931fc2529ab58c109001d37be6f79298ad5f2fec703c2db1c0d5ab6547880d15555aae2f785e70c0646aa83ed07d109544168828aa8ad532b443e68ad4ad4f2b5c5ae880d15495a9656b8aa505960d42b51d11714d95a86165837506a15a7e69e965aad3b07bc56d569b86ea3ef2b4ccae925322b9ab4bc44b001d5a56a1a8a90a917522c54f4fc58e860f0c7e2569380ae003ab48c087001d5a3e22484a8ad1b2d443eb8b48ad17010414288332bb55a26197830aad0f13542958580ad0b20a43be889f038a0ee41345683838a09a2919c77524655a061b18846acff59fc0074b6d96da2afab3fc44f108d598e1e187432cc559f60f7967b95a61e9c56a5663acc60a727fccff916b5592eb0681ef2c962a42b3cc7b72bf559de26a852b08f959d60d49374ace700b401783bc898f131c2248478ace306fc134566f87861d0cb13566d8bbe12a2b35c77d2bb559a63d68b42accf0f840205665aa662132b31c877149232d442590aaacc32d4caf38b5cacbf57d45a2565d94fa4e9c570565b90ee21d4afd87cd2bf9596656b8ac91f7a295ab2bc293282559565af96538f6e2d62b28c8b51065593e01e964d807e0fb2b25c03715b21eb45695649ac8e07bca15564783de2b626dacb27169636d458256458ede576ab21c7412c83067c423563f95062b445739057153d58f65878f4916214af695e884aac771bdc3925639966e2b445738a9f22962992b1bcad515d62a8c59d911714d158d655896338b162acab18cb110b162c82b17cb0f0dee2c32b16c5a70bcd58ae565858b159158a626c84c70bcd589e3388fc4ac4b27a4b11ceb72c431c643d6961f954206d4542561d9fca2132b0dc411081a20cab0cc32b239d585e5a796158f5a2d6ab09cfe910a558465ae8e47162d5826b048aa8ac1f29244f48718ac1b3eb45af560ba6ea2d72b04cb5d151a06d49ba4fc595823eb443b8a49196a212c7e25607857e22e441956059f5647bab01c3312a4d47be58191ef16ad58061988308abff2d7c592867d167d57f659b867d163957ee5ac8b210cfa2ceaafcd05b2a5147be5af8b2516a22cfc5a4949f23dd39965ac8b451cca2d327ddcfbb14cd57de5a2848915fd57d63d38b42abe357c459355f38b12211a7fccff916a957c66e98b16abdf2c8c33e8b3cabdb34f443b55eb8e06211aaf4c309061e0cbc04955e78de24dd2af2cb0f2bc71e9c58850e1a1c22c82af0c7a714cd577e2d08846a8ff51fc55155dd944a420aaedcfab203157665aa87b716b5575e3568040abab00c4283879ca9234ce4a4855d382a6017c059499d8912162c25d899d12a5574645a9480ab871d1cae193aa99870c7c661414782c61b240a380c6ab9f073c3ed8724a8331bdca0c55cd857a1dc410f55cb88ce279c62287af172b300c5de85bf172a16da933c2d724cd57266e985b70b1a2c62ae3c46d09d2149422c4e0580622fec7025451837a5142ae2c23b0f45570e61b8850ab8314bc5fd4d578afe355aadfc2d3123d56f66248ab2ab771ff444655b9a5fa211aadbc06901d956d6421830cab6716ac05585ee8d7746a435d800eab6356a4046852f1dda471cad7c1c1062156b60548040a0a305ac0b69050ab571e9c55e55a9811a44faa29d4530805569e55e95a58f6e)) (q (ReplayFast.packedGroup 6 0x191432794e909aa1dcc11e971f2e06210c38396b90c6a18f4a9c836f06e62b04b298e192cb55ae63d082932d72156467dccfb001d5c7e1ef83e12e19147628e9538ae3b14bc1ae96812c4e11eab8dc2d72e355a063bc8476a9ff0a2c14282689f0316b45e1968086bb01947c0950506ba53fcb13c64f2bb55416227844b0b5a1e8cb2b8b7b06ca190c0ae9504a9ff14bc23e84d92cee0d747c0844f0892112c2d6806508b61d0cb3194ff17660e94b13971d0cd25c5cb8f83d500821aa42ad571f97660e94b83c6492e0d5c761ef80410d5e156c43f886cac4f1d0cb139717abca43849cc90aaae0f22f443656278b5a5b8c2f354ff86ba576a5e1c3df17850d767c0844f08960194a7f94e92e2a3e04a7f94e90c9e113c224844b0b5a01941e1845b0e86598c1ae96272d010d762d6874307be4bcc020882b104e152c66d86431d6e0d941ae826903525ad2a7fcf81089e112c03294ff17665c1cb8ac23d0f455c1ea7f8065176614bc23e876f2cee3e04224844b0b5a116cb318f93074a4bcc3a183eb05160a1413481a9157e3adc9ba54ff80ca3e04225844f0b5a53fcb40d6810c855b7658b8cb9164d59be2ad8040a9ff01947c0844b089259dc979844f02ba59bcb2b94ff16f54bce1ef83e100821abc3fc855a9f0335c4b83852f1f025c4c2e392f300ca1d0c8c484770eee5b74a7483990c9e576c11e97030e0e210cb8556dd8c9e1914a7486510b42576cb81870710865c54b6e83eb02b2041cb6956dd8786576c01d82931fc2003c0c1863d00ce02c47b783132dba2134aec5715a9d25c541498fe10c6a3122b89c77d08ed598e0ae96629f0301946b8864f1f0216843c195db2e231bfcb874f819ae2193ca7485c700ca14bc22d874308ee1dbcb8983d507ae0e6415d8f8105ae5c427c0cac12e2e08f47c09682ae2f5c14b0b57138a5e11dc26a97071ae253a432785c70c8a168403288b91d865c4c1f58159020e0574b319719108e5c5cb8dc2dd03895c6642187072da55c5e11e88470f3e208c1ac571587d605640ae85ecae2753a416b93392e235af412f81bf2e155c3e5d88846ae0f35c4322806507b219441f0818307be53a432785c725e614bc22d918908ee136c26a962d2e22099c12f970f0efa5c1c16b830b06de0d0cae992eaae230f841ef96bd2e0e5c3eaed970d80823dce35788031ee55c2eb58836eae0f1d0c3b7877d15825c1c11e87ed2e135bac3d05707957e5c164258a2513ce588ab16c6ab2c595af616b96bcae07595c11e879f0f461434409570186ca190ab7fc15900815bf655d931b8fae2ae21b0d31b17650d661b0835904d15bee11c800eadf30b5c42356f78c6a1e742ac8812a5e7170c97956f59b722b2ab79cad71c462a92b78c93915bd5bbe184831105b6024ab76cc8710955b262d696c8add7143402056e984c221b297dc8471f424beab64c00b0a1e5b22b73caf3161637c458856e58c9600c2b71c15d0d52334c02082930e815b7e6e98ab2ab235b7cac856e1962a162c59256df9c4651fab62ce9d196a5b12b6ccb1315ae2d3c5918b47154a162c6e986f72d9b0b2c5195649962a4e64592560b826604d418755dd85262212741ce830c8552c6b53948183de47ee564962b1c8d103e20784110dd535a65648b17101a2a5a662c8951ad132e66978dd292d30c9465c43e991425202032c06507d218d4b59815d07da05745e143e987d2019422d8cc509b2136c26a96cd0b4219142e3864f29d211bc4b495dd29621dfc8fd803d007605640aa96b9129e003c03382db2c9147ee1f294e90b420fb4149894f23f60ce48138417269552c6322864f29d2168425883c30e86582c01e803b02b20554b6c800f0086019c16d96df0eee5a9c0f78acb159e5a54a588adaadbf5934b6ecac1144630ecb2d9652adb3253c40987771f425922b4fd42b15b1582e1f286450c9e53a42d083c30e860fb4149828f050a595c4a786ed0dfe47ec3c183352c15593642595d89f0308ec02087071f01582e10b81a92c165a7caec55dd8c8a168425887430ef21df4b2687f107da055432187972bba5a160f78aaaac9b0f9432294e9129e586c0078043144207bc5618acb159e2b5cb4a94b0a3f75b641f6496980ca3314b66846f0b8e135426d84d907d214bc8c4964d12d20f741ed8ba72d0925a62d0874323f61dfc4b4829310fe0f8ca188861029e0554072833d0c863e843cb96db98ea003a4b4d4e90c9e194432285a10786253c44288572db605640aa800f00ce288442182c90f3e088c5608a8f28560e047118969069d5b6e0c183e301da5b66b2b96b3001e02c4421863d00cd47ee32786450b420f0c45f888505260f8ca18814f02aa0394321879723f6577663a8fa1001d47eeaee8ad9167e2bbc5ad8aa714da0dd48fd55ddabba2b3c5628a5715ae2a441c591faabbb5b544348a372bb95b561c0837b15255b4e033800ead0b3dcc020564d80ca331426a84db09b214bc22d87ed16f611ec32285c70c9e53a44a7964d113e4642b26c7ed17ce1dbc3be83c30e865a141f19431029e03941a1800f14425b2cb268ac0ad973fa47c58aecac9b3f144bd8a3b2c725934377884d26ea2894b4a89591d015a163be87ed0e860a2c142965710661bb44218707001e5a1451083131f8a28ec560886906e60c3c0d48719179a28ac426964d95ae) (ReplayFast.packedGroup 6 0x2bf458f8b39169a0d74a4f8d0cb00b225c770580395822ae4b06962514925e16bc2887286cf1e8c1b38846b0033a8c32097d29d0b210c3208e849e4b0b7479257ff97620daabe9c2dd2fa55ff63f6888caff70afc41957f983ae0a52bfbd613144a279c75b974329161c640da8a830fae2a12bdbc84b144628b461d89df10e61eb413f87c3163e2bf4bdb8b38ac43585cb098a2513ce3adcb1096630e315fd61ae8872afe70104bf8c10706e15cee3b787712e755fbe00797ed85be211abf5c69d0081466e5c0859723355fa6af387ad2cc55f9e2aa85590e815f9638193eaafc7077402057e183f60a52b31d66315155f7e7ba97dda5660102bedcd172fb35dbc55957d782da2992beac06925795f4e12283709e632f6c03282d71ae214bc2e394e926723cc4b5e57d185ae0e5cb0c57cf8f5a2ba2be6c7c71cd95f2e3d38ae881bf0c3c06f8308af372d6c5af8b49164a2d44581884b0dee5e6abe4d3c117495f1e3f695d4af2f289462287a92f2d5cb63ce976510252f6ea828bdb2e5a569a7d1c03f1f455cb62979680a28358348a096f52e5a3ecc3eb95fca2832b0452788db0f5a450282bcabd14e6415c55657c3aa0a2f6c03297c2af8b2a0c5738a19153d5f0ead3889724ee5f0644386b10d5e317abdfcfa12d215ef62c58eaeaceb59d459d57bb861e0c241998092a423226490857b981560102a22d44512715ede5189312af6b24e46938e3caf6712ac2f657b18f9a38f2aadd55b10955ebe56f939915c154963fd9524af5b21a4b6a8a911a422b12aa6c2db2a99392e5a48b2516ae2cfc7258b02aee35b54bb88a90af572ac49cc8ab2af533bec55557a7a252434443957a5a10e1ca2bd1ce3d15255e8655d979f8fae3852b8ecb37159e5c74572514195a62d4459c8ae9150a4504533579d905610c2bcdc7d7186e3432bcccac707922b72bcbcb1f1ba62c3abcac8772d721f5cbc157938aaa12aabc0cab72f0221cabc8cad5101a2a8abc7c05f001d5e361448268af172b0c77c8aaaaf1330ecbc3d6fd10e55e163eb8aba98df169c6375611a1ce5842bc1cad107922b9abc0c67d156557beaf78b5caeff567c56050e7a1ce2c5abb0d76110e55bd6ba08e3d2dea2b3abbec80100815dee11b82ad855a09a293ec50d24f95de6567867d159543468688aea8683007c1a08216aeef095440e577596162c6c54e8c9b14c509de1aa835104ee08babb9ce2315955d26ba48030aee30e2c56250af8fda222a479caaf156e2acc2b390ae824f049c479554daa9a0cfabb7caaf1b1a2ae2857caaf215e2ae2bb6c07725795966215842f066a3c6a5edd50517b524aeb2c8a9083734dd43dd892b0371488e911884aaed701047e3800e97b32f6442654eb987653ac55557698686287abb3d5ab15755d963ce828d0f455d8e18f8a54aec32ae43e68abcaebf1e8401f8246aebb53a4badc63500825d664028fe097b72f6cad357578376069abaacad91df62d7aba9c03b10255d46512974f946e5d364348ac0ae972b043db8ad51c462a8aba4c8052e8f08dc3cf5745820a003ab95c80903b61d02b84c1c106115ad6185820d061d5abe16c95eaacff154c75a544784c20c3a7b9c69d288d2f6ea82967f2e56019422d87431ee65c242978d710b8e53a497984772e260aec3b78bdb17f65d14b57881f085e35740a5971925f55abe5ed894f001e5abc0d4825f0f3e1bb4b5a57458a5e2fec6b894e905764bccb9580652e8a207c217842b06564b6aba2c52f17f611dc6b894e90b8e253cba2850d0c6a18f4b9e879f108658a4b0c80b12da55d167f087a11a264b7c5fe4bdb83de2b5c53a969515222b4418e8bdaae7f5a4c2f557358e0e09043cf57099ee65cac22d87430a5e35c42e394e925e611dcb8984d50ede5c24b9a87c72e8a1e5c97d973eae8b571400781050c8619c40ad974505b6019aae2c7072b895cd645c883304ba098c132879f10860c3c0f78ac12e6a2b5ab84c8b92a0220cc12e82af2e1142f607e810521795d160f78ad715b65d0e7f48e6cae832bc45708db915c95cfe0f78ad714ea5a545688fe917b721345ed912aae7b08dc02050bda17a00c2b9dd1130f0e5ce63f58de89ee75cac297918908ee13547b987ed1ae253a4b9c86b10c6a3f84020573980ca49dab9bc2b500815cd67f2961d144a279c4ac8e8114ea5a548958ad0ae67016c0075731964a2d246c68b02ae5f3b04547572d963e2ce4b5c8cdeae575414aca4fc59f8a2922b94cfd310995c9ea878b24ae4b1f5cb91c7ad16912db65b68a8ea48b03b4510924501d15c8656c83c915dd5c763eb8e3cad732b4c1e48ae8acff16846b85663836a2a9aa82c64f1ae14bce3228d709f0314bc23b4c7d90d21eb463e435d86ba1f343e58b4286bb2d143eb8b4c86b337c456e406580ca5ae4a828f810c9e576c032835d2d7216b42278f8129d2171ca8296630892112c006877b25e65c741f5839906b25c6c0e2832d06150d667c094e900ca0d74b5c85ad089e5414b31844b08924bccb8e83eb0576003400583592cfd5c763bd8285108e5c0eb8d8358a5e70f7c9798bc317ce15340204f8180ca5ae4a8285ad2cc6113c225835d0a5e11f43bc877f0b5a3e04b81971d2bb55c7e34c855aae3b3e441d283eb29fe5c6c42357039766576ab5cd71d0a5e0d74b4080650786462423d84770b42))) (q (q (ReplayFast.packedGroup 6 0x349cb065341ad7a0b5c12f98129a4f2acc56097250cfa6082411cf310ef2444c2d0851d0c8603bc29791892a721dec01093572d02191432794e90b8e19442e180650e862dec5cd97652e2a1f1c3f788230446098412f80412852052c8f780e51a4e0c3c9a08b3f164a2d7c33e9608a6830b2469393412c2158863778d0cac2321a451a8c3b12c65bd41aa8ada9a4f591cb4e97ad1a4e5bd2798c64f0a3a14bc0328f312c221e042378bdb2bb653a4b7d9620ae271fb45bd56218c8a193ca74823d2e2a18f4b0f9572ac230194798851d24ed3cc632780651e621e042378bdb2f6e576a798c5c30b4214742978f312312179a8c1c2352cdd3cc6327864529d2171c297845b0e865844798846f0f0e460c75b960d2f36585c4258a25144628dc61d8c7d0f5a4dd459c8b1f15d206a46dc8d212d7a522a8c1c44f08962dec5cd97150f8e098412f962106220c4c19791832bde59945128a23146e30ecbaa96f52e8221a41bd8adaac43609caf7884b144a288c51b8c3b2f5a5bd45af4f31ac22193c297806508b61d0c5ed8f312e265edcb1056978c86608c8df82df2d2d5edea74823d2f6e5bee42187072d6246fab08c64f0c8a53a42d0851d00ca1d0cb7d844b089e11bc32187872fae5834bcd96171096288c61d87ad16722c7c33e961119bd5f5e15d8b9b1d1a0984b2c56fba9d214bc0328bdb07362ec41b5836902125beabe0c39b047a3c940e2964aaf6f53a43d1863d175d592e15d839b04d13e963b9847c9caf1de423e451d9cae18d4297851d1f4a1aac354964b2f6e1dcc9ae972d2ecd5edeb2597978a5e11f2b68caaf1be22adab25c63700ca53a4b68846f2c955b463278e571f4a147431a852f23124d5cbcb981cacfb2a1c5ab8ad5154629a40da831b2285587e1cd836c9f4b395c319852f1f4a587c5d9888f10da0e94be1800b001a113cb684e4f96422c6c57a8a7d15c237c42b382a11c9e2772b0fcfa50d621abc28e86350a5e587c9ae97970081587e28e8fa529d21ac4357863500825d64aed504dae2a576a7d2c51d1cae18dc297806508b61d0c7d28bb30c92193cbeb8fa3001a113c23e877f0ee65bdc826824d29420b1493ed67d238e09a40d48eb715625ef4559504d9d6e19c43a191bf193e0b2455c8ac315622acc2c5904d2c3e3aba7d2c51d1cae14bcbdb8fa31f4a4d7423e87732dee576a7d2c51d2bb65edca7497d708de395c7d287750042113c2e385c30a3a19c40328b7b173649f43e3823d04c2097435f815b02a203948f79359a6b22d645a08b0515e22a349da8a6ea6b35bd452689df26b25f045818df116ad5f06a1587b7288a2baa8f7c42f10ae10a27d2d7b729d25f5c237851d0e863e94be08eb723de1eb4c0357d78c6e0194b2557c18c6a2dec3d0823d17b55ede28e863525e6113c7b99797aeca576ab25cbaf17b5147672b86350a5e01943bc918926ae11f432797972c961ab428e97652b295e5e44b97c0ac97395c297877908fa191432794e90b8e19442e1968100161dec010876d0c6e019422d87432f2e5edcb258f9b1d2647540729140af6f19c48df82d730055e5e72b852f0ef211f4322864f29d2171c2e1877b00424d5cb40876d0c6a19c4032874316f62e6c93e8e8d0f8e208c11e82610d7e056c0a880e5085e2b0cb04d6f51492293468d89f513be2acc557935922b21b24beb8ae6a6b32cfc567944515c9395e9ac96090d56395c3a190ab0ce2212c5118c3b1f5e0a725cecb9d16755826c128e5726b2116c3a197169caf4d64bcb80650c6e5edc5d996092bae2f8c40b98250a5e1d0c23e876f0efa3e4c55f86711586116cbfb8c05195629cc72b8aaab05b05945c04be3874a2f8ab04d7972f6e2eccc1293590c6e14bc0329608af2f5edc3248bb30d5e1ac4448968700821feca3a56098ce2116c3a1847d0ede1df4b048abf1096288c7c98c3b2f2a2c9c9cc8b16ac133adc1d28e1d2c123e4cbfb8abeac933fe4b24980f2f2e212ac15c13d2625609632797b7a6b25652b08d60d2f36585cbdb96eca6b36094227863508b61d0c5bd927d2eca1f1caeb804126b25842b6ed6dd16b960a67368abead8b3a3443656118d6219c4b0888732d8a29229acd8250c6a113cbb2927d00821ac40a88f7316f61f1c5cd867100ca1d0c23785c729d2193c11e826104ba097cc1488b7085e609c1888ac306263ecc7368a4d167a2c049ac8b54b053609431a844f2eca49f402086b10c9e2e6ca74825f04ba098411e95d708de171c0a88b7b0f8e19c403287431d1a1fac217982706220c4c8c1d18316b639b45af5183a3062b6c57894eda9da24e28c1cfb31cda29245808b4723062c8ac13d82716b62a9c5af8aef063239b2c13d7ad147628d465a8c3b109621cc5ae582580ca2f6c297847b0c6e53a45d7d823175e46fac11c2dd04720dc2c10c7ad1671606ec0d8aa6b03f024c50f55d78d52575ac0ec6ad0a39606e5818b15151643ac536581985ae0e5c196971b86d20a0421552bb95fa2a1458f8aa1161e4aec533435f86be5c6c13457259582589452488732e4a2aeabcad79510e5605e54b81b514f56036c068afcb02b2a845878ae916724a3c5335811b022550ac09d33906d16046b8d8368b01f2c449cc8b20855b08d4156580d961e2d0c58f980b8b163632bf0c2352fc209a2c04c54b0ab220cac03cb4316a6) (ReplayFast.packedGroup 6 0x6e407e851d1f4a193c3b68065055a56ecaed42ad837203f43b98775004214bc7d286510b42444c28e8643055a50a42e385c308ee002c085814b01ca4624a9c86450c9e53a43b68065058a2dec5cd87c704c209748f793592bf61edcaff42c58eda576a156c1b901fa14bc7d285a10ee64d5c889851d0c86193c3b6836681fb06e428e852f00ca116c3a182ad2b7649dc07e864f2a0a11f42d696292e2d03f603281b90a3a0ab4add888d2cfe1cb44038731111249dca4a852f058a2f6ca61800b001a16b4020824d0c8603f401884d50c8a11bc42388bf0f120adc17081c117f609a226ac74308b65922162c3551ae2168416243558b5a0b1602081070c850ab60dc82ad0c9e14bc23e87770ede19241628bdb089219542d6851d0896190ca14800b021631bc0a58bb300ca116c3a1971729622dec5cd8c05238e1f1c12e88bd08520c4cb6e98292f5657ba162c2ad0c9e2ecc0dc851d0a5e019422d87432c2246241dd935d08fa5c5426c876f0bce5c5a156c1b90a3a14bc032874323120ab45ed800b0b5a112c32181292852042c018814b18de56545bd8b9b2e761f1c130825d058a191423788b7085e2b0cb7a8a49149a32d44ef884b16022d5459e95ef1be10b1622d87432d861edcb0442ad8a3a019416285a129d23cc416285a103721474a74864302120ab4826844f234d0ab616285a10a3a190c08381b90a5e4624322806529d2171c9a0845b0e865cec3b787711f0200340e2835507360aec15680410fea156c2ae8827085e0584b0b884b145a277c36797e916710d5655f884b144a28dcbf48d0116a10b1629781b90a3a0eec9ae847d08f61dbc2d688228373147403286e103722eac37081b92942147426a852f08fa11ec2d696290efe395c1dd86430c9219545d9800d00164d7422d874306aa042c01e803b2e5a0b14126927c86ab147426a852f08fa11ec2d696290dc20eec5d9935d08b65c5475b884705922ac4559858b1466374a0dcc4d5077614bc23d85ad0a3a1b8432180ef1766093c3248655001a002c23e84db09b24d748c4845b0e8619a4b16881f2852042c01d814b1bfa1e0cb8b8b7b1736088c130825d04be21b444a884705921f1c0f3960923860b8c0f2821706260cbc55f96092d9e1f1c8fd96652f5e460c51286ef2b86259438c87b9031206e41bc8354a3870254072948116262bb45528b2314d6470c56b5481a3f65ebc4258a25145628bc622895913ee236cbba87b923061bbc39193ab0396085c189948127322a5c52e83751c563e246cd926f236952065838a992d36297a8c1cb0d27322c726fec47d08f6116c3a1971311221df46028dfc903f1d0c1d2971512fe5c5a334c4d5077614bc23d85ad0a3a1b843218655001611f426c935d2312116c3a186692d16042c01e881f2e5a5c5a40fc4d5077614bc23d85ad0a3a1b84321800b0caa19a4085803b0c92462423e84d92d162ecc9ae881f17360984b62481f88fa1df423d800d08b61d0c75b824d2d9e207c60291c72a8606a438c481fa9025b62334c4d5077614bc23d85ad0a3a1b843218bb32cee4d748c48065074a5c54083881f0f0619a42ad804105565f8240fc4d5077614bc23d85ad0a3a1b84321810717660e9423e9677231201943be881f10d937f675b96cf1bfa2acc9cc98170e3137f65a38a891bfa2a9240fc81f23066042370c52f09aa11ec2d6851d00ca1b84aad92112835556eaad84d50a5e1b8472b847b0b5a002c9ae83bb0a3a506c321864b021600f4b969594aab7135429786e11cae11ec2d6935d07761474411d41b0c96413401846e189aa14bc23d85ad001611f426c96770776462428e806508b61d0ca0d86430c9659bc37088230216052c375889d11425b0caad95d8acdf14bc26a847b0b5a1474a0d864b0776190c005847d09b259dc9ae918908b6208c085968b007a052c375966f1d1a5cb2b37d5db0e8622d4b37961690471354297882326ba0eec23d85ad0a3a506c32580312e2a116cb6356fb95da0e2c55248238a5e13549ae83bb08f616b428e941b0c9600c4b8a847d09b24624032845b0bda576c2d68643235600343a1877d03c2585c411881f1aae032c9a0970515815a5e01e9687829a160ab40cef9158559beb61955ba3f6556cbd75611908a18ec8df5609b01e2d52b02cb0b0ace2bca725ce4b163d1b867b086e12c59450699c82d72f753db6287800e9e6318f4b4b4d019542348457448238b5a190c08388231a023db40204e4b969e4e645874d018aee5c7a411c82b055e59ba26ac51d0a5e019422d87430b42170c32885c729d2193c3228f311046222493b888d10ae226c3e391892a721354be1800b089611bc32187852852042c01e803b0296203c0738b9b003e098412e825f0622085c0e59141164a2c0c5a496211a02392a8a0d3f5275627cc5d7ca372f59135628e852f2312208c03292770c9e53a42d0914109aa11bc5d795db020e4cd4b865141a2264d5c321836786ce576a693c1c10619208e798851d0a5e4624a9c86451046193c32885a11a4e2f6c005844b089e11bc321810b007a5cb4b024d279046193c03295db29d25edc11e8b9a90473cc428e852f231254e4b40800b0ef21dec01091130c8a193ca7485c70ca2170c2d0806508b61d0c32188231a4e50a4085803d0076052cb43881501ca59148a04d27a682)) (q (ReplayFast.packedGroup 6 0x8e3a18a2b13ee604451289e711ae311432484b1102e5f5c01180270366095489581f508c627fcc1386810d064b2c478859111be005c03685b893ff28943778a2b13ee28bc46d88d7188a219c3c58c1304ae27fc86dd0db15395f5e32497d6b04f3e4c57250db87860f2456782d72a6e2eca3cac795157109c686d887504e209ec0f8582591e260945d258138f822e8a3caca730e86212c3ca8787102e1d0c5608a2b13ee60443e18a250f8228b44ef8a23187628dc2588ab70d021a0c4789813225d60964d5811d303b15ac36758178d021a0c5c088f11746604e4d5856b10d2047436757d78e8612c4beb8ab694131c1450457d7945627dcc0886ef144a311433e86810d065dd4beb88f491df1a043418b81272e2e8a3cac74310961e1c116879505c623bc5605811839e1f8c9d5580f87865c8416b933906d23c941b5823d03862d841875743945e236c12b48ef956228943e08a2318761d0c51589f727821f0c51b8c450d86188cbf48875195a1f1cba197e124f25d044778323155923be5128a2b13ee28bc46d88ef3005601e11e8030b0075d0455648ef8f861d0c3778a37188a12c49cb83ff174623941bd898f2e4a427c4d988ef009216e2bfbcb9b001d5cee5128a37272d1e563a186ef0f16205cb9d8aa7162a1e5460987c72e822bbab9dc7431562288c61d86230d861f0cbf488750f8e5d047f4973aa4e71bbc51289e70f821f0c51589f7146e06d47af8719174623944748463131e5c9484f927311915cee5118c3b145627dc9e08cb50dde5cec556923d151d5fa63778a250f82288c61d8a2b13ee4f0451b8c4510e2052439185412fc35d0c34957d793225c92be1c029174626bc5c0856b24f21b32bdbcba30ad605ac36557ab84be4f4abd1d0bb29ee162c0a2804f0ba200e48e4897305a20f4abcfcef50f2253e4434579ba72e4a1a116c22d157527fe19186830d0221c41e591192eea23d40d9825504b6238c0fa89ff002d5d0e3488b812e862e8ab9dc7c32e755dd63419100ae87485c4345725800a07342478728845b08b455c42d582d61b3a116c2d50f0e1d0c1168a72a2ab1f5c42695c3144a28ac51189f7187636ec94c85410796052401c88f5126226440e985cd031e26ca116d79f1a860b8c75b84b10c46212c5158a2313ee30ec6d88dbb253205242a089fb039a073c3eb91a511ea45544c88e3d0b9a08b44d95155829215044fd81cf007223d44b9899107a617348aa89b2845b1ebc11645cd8a821734220848ea2ab0b4c1a59087087e2f92116c9a3128208b2820c8b5140705f46ab42d59d6e205c3a1959510ce0b545508a85036a0c744268a2513ce256438c864f0a462c3c2318a03049e2eca501c31d0f8a27f450188ed00f2455446182f2982706d418e884d144a279c38c84630a4628ac4fb88d7259228bc46d8a23187625643ca87e120820f346095041863a23c44fe87c5004653cc16792ca9827095c3e289fd140623c4476927907120ffa3cac1b5063a213451289e70e32118c51589f711ae4b2418e884d145627dc88c87230e4a288c61d8a251cda21d42a08149234a421c876927285ab56543a182d50f621ebc3278b0d1f262a7c541831d036a2b9c4268a23187628944ac97250fba1e5443b83cd208201e41c482f68f2b1f743ef884d144a256462287950d06304ab92cae7109a288c61d8a2512b23114736887502920f2c3ca86811827192459b4795974a440416690b485ab56547c982d489f336ec2a08db1109a2894511895918761ec43d79299029209ec8da8039216e25cc1e942d5ab2a1d0c3279613145627dc6d88a2318764a6413d87d72e8636ec2a08a2513f625644f38fe91d6e188c6098a7115262a5c8d2911907921ebc4a089a321da26cc116c2d5000613e43ca87b10459304e13d81490a821ec46098a7b11e200e43d788e5126201e496181d298271ec413d8541182606d4b925755909a288c61d8a2b13ee39b43918875234a10dc4c3846aae775d043e3973aae8322d42bf91911e615cee4268a23187628ac4fb8a25188a39b4391911910ea15040a49100ae4b469438c87af1282268c21b822d09f22f92b8fc497001d4fe69fc8b48ae1b0c8c1928a50ae0b5e8c548507b957a29cc83d8aacadeb18345b846f98df21c8a5b8c5a116e15b962f784d10bd15b762878e3f976e38fc00744bd91a226bc25e56d9863a0c9c52944bd897a12fc28f856c82cf059c5d256cf8f9a2ae2b63cef721762c32b62cd8d2d87162c5584f4d9e9a3482b4dcd21155959be357947aac1358241b5564996061224592562d86c6142432156098c6e49daae8c2df2ab716bc423554387ae54161ea8040a96300f41f5537385be4dcaa40c5ad26b950b6b2b9330a6bb143c22c879d0aae5cb29accea3048a069c286879f0522204a93eccb51b6519a616b81090cd1483624b8458a3df5a4c2e451c3821246fc1b5864329d23cc409a85290cdd38161958e04a09b2f6c0204fa58fe24832798c6472dc937f62fe95d0980b4e8c2f74bdb8a1a1fbc3ce4baba9d221a4364824f3055208e3f188f0903f46fca74419383560b340e681928e5b142402046e1805e50b2334c6430a524ce428ece1d06de0a2c12444db88b2003a26ad19100610d9e13383c0858b15dc02042ad8b4e190c0848239046a003c250835481fb0cb450f40658a5e) (q (ReplayFast.packedGroup 6 0x210431c97149f7b093c0f38b03162a2bbc5538d4708ce60ac18c884b035e391c1b98a25145620f484f89591a7242d47de88df11ca60ee00a8521098160ce72d982b84d2609e9b981bb001d084e32398270412084c99d5825873e0ae4c125829848a003ac13d3391e62609611e9817838209a2c07c6c7174614d4be1c9ad2c8d5f0611e894f1736483274dc7051d355c06b8087a0af6f169c08482df238632541b8979b8d5a090c0204fc38e0e3f0abaac2df23855d0e1e5979a9b8300a45d189af1b815c0e3f0848d0e4537065c0856b1b8159c62b586c68047008c55f5647970215ac0b286caa41b4dcc0074973847659c2013c7050a1e4832011c0230c9e2ae43a188170f0e008c013864512e62a2c54084b11b6e28ac5118a2d196a3bd43e089f71876277c9e08cf32f86093ca744973902e1e1c01180270c8a25ca939c01703e936ce7b6879c92e71d0c258884b0e8628ac4fb981115822adc3e187c1144630ec6798a2d13be32d477a97c2845b53a4434823d06e633f2013c0230c9a2ae40328787045a008c3228743004e212c5458a8124e619f453e85f30d061a042d08a251456288c51b87c113ee30ec9e08b81007225cc6d98a7522722e8c673824f006136ce61d83ef068a36cc3e383d310e949ce53b8db7144a28ac5118a370f8227dc61d87c3278223ba013c7431a7a1d0c42586ef0f0e008c32288170e8628945158a3713ee604401383ef24e621c43918ac10f861f042a08149007225ccbe683d2a4e728ac4fb9811144a28b44ef94e9049e2b046568a3709621f044348ab70d0660926d9d273073653a46d997c105765c0a013c743145627dcc088a25145a277c51b8787004619142588817004e2bbc57287c30f82605a013c0650f0e08b40118645102e1d0cbaa802707922aaa013c323196a5d0c01381ef2c8e48f454840278f165bd451589f730222894bdb8b3f14da06cc01357b7946e1f0449c88ef159d5e8e99c82d7078660babaac3230e8628ac4fb98110dde28944f38a3714461e1c11680230c8a16cc25897a3078621c40a487230a8223d44c885cd123e0b24c17933915821f0c3e0975511de44ac0da8a9caf4708b401188750f8e53a411e879f108636cc1b9974ca4e74ce416b8db3a4e653a2609c083001d008e55c8023045a1e1c6d984b1102e1d0c3248c131096288c5168c3b13be2a044398cf30fc6436a609c6490e86304a939c23d24e61e82609cc13156149ce31e836e982712c4609884b144630ec43987e3109628b44ef927298270c8c9d38e6d144a28ac5118a2d0fc6311446b8c3b13be304a939ccf3102e609c86dc6c90d8e49e447889ab0a4215aa609c87719e61bbc433878b0962205c1e68c1321b623c446f832317661b24405824f07ee005c88081ad03e936ce5398db300461e1c25888170e8649cc58a8b0b109628ac5118a2d196a1f044fb8c3b13be3bd43e1981119e65f0ab03ccf3207a21da939c743109649cc18e83132c0e36cc011822d144a288c5168cb5146e30ec4ef88730f8e5e8c016802f0a2e5754421870703862b04bcf88691b4a2a72bd1c02324e60c74b038db3045a1e1c3a18ac1144630ec43b83c319e628ac4fb98110dde289451689df1a2e28dc65a84b10f825e7c5728a9d3052603c2c590bb0ba22b3c4d98145009e0b448e45273ac0e36cc3778023045a1e1c25888170e8621347368a23145a1f1c3f087e31876345c4ef88772f465edcc19982b005a00bc28b95d5108618dc9398b3f0d921b1c93c8f28a4e7288c61d88770786289451689df146e32d43e1927310d25e7c1b9836b159e0e1481e582b89621d0cc1558398736090c67e5837904e139ac19c7430f0e12c40118db32c0e39b43e3822d306600b401785170a0e575442088430e0e1c1432181c315821bbc4268a231a2e289473687e30fc230ec43b97a3145a277c51b8cb524e621a4bcf8373153a003cc1ac059061d60ce3a187870962008c6d996072f6e1bbc4268a231a2e39b43f187e1187621dcbd1822d30572b04c14ca23187621dc1e18a25145a277c51b8cb50f821f0c939979f153a603cc01cacf2f9b44e481e57b78dde21345118d17144a39b43f187e1187621dcbd18a2d13be28dc65a8aef15ca1f04939979eac0f36cc011822d0f0e12c440b8743274e28ac5118a2d13ee30ec4ef98112c0e2c5458587c30f8233cc43b83cd170223c44d597b6ac0f0fbc45c93a70646205c73697cd0f8e00bc283857b2c0e20ccba0c2810f4136ce01187872e820c8c6d98a23187621cc3e39802b01f2fec16b982b17155f5e3f882b507aa1b6c21757cd87de1bbc5118c3b0f1621dcc0787c32fad5d063a1822d0f0e008cc14983315be5f34ba058338e86213451589f730221bbc5118d17187639b467988770f8e5d0457798332f462b82c19ca23187621dc1e18cf30e86191c25885cb24e63ecc5499831a6720b5cc17c36b30570da40809806b0532ac41f787430dde2134323878b102e60a43e197d72e8560a63a1884d0c8e205cc07c3ef145627dcc0886ef144a288c61d878b19e621dc3ca97d7b01e304c5534795946e1f04bcd4023845a1e1c3ca8ab9004629ca4ffc8750fc62e044788ba312920a9490e40238e8627fc011884c93ff0c8c7c98aac8047008c55841b3945a277c0b693ae804f1a0c51589f730221a045c089c90f89) (ReplayFast.packedGroup 6 0x1d0c8c18afb15a2212c5128a23145a28dc61d89df0f8621cc43b83c304fe5e0c1e897a3166e4c4c43457a38c8e612a8c1c9fd05c6084c3a186ef2f463a1c8c1884b144a28ac5118a2d196a27dc61d89df27826132c27c7c32f99613643b87c1146e1f0c3ca979f3005460ebd189fd0426008c3a18647230600c40898d3d0dde3a1c43988770fc60f0cc2587c10f8640f4c2651839a7a093c3778e8710e621dc3f183c3230661344258a25146e1f04be6584d958a212c3ca8a24a3070ae48c157a393fa0b8c10980230efa1d0c56397a30c8e34f4894887715ba0f0cc25c2bd065222d45fd842aaf47212c57c8a25144628b465a94450f8228dc61d89df2f3d460e19483a9116a10aa4fec74300461df48c18b03162a212c51689df144630ec5a486ef1a8e09643c58213102e3a1c43997a30fc62cfc84087c513fa23c49ecd2790d91460e011982504261df43a193d915f62c34233884b144630ec43988770f8e0f0c7e19831005a5754382800f2f6e460a9ecc2130046612c9ec8ab0af471d0c4258a23187621dc32397a2a7b31d0c3778e8705ae0b8c6a3884b035228945158a23145a32d451b87c113ee30ec4ef93c110ee1f0c1e1879530625e7c3238ae5072e4f62c25c02304261df43a1884b102e1d0c5158a23145a27dc61d89df278233cc43b83c33062191c86dd0db15f1610e23386ef0f821f0cc258823147628d44f48e9d13ea258cc21584b88ce1bbc5248a4713d23a744fa89653087300cc2185b68427084c55f58439252163c0c4818b275621c42a283530286447a9dfc4670dde1a0434187c1277e1f0c51d8b9593d23a745ca53bf8dde1f0c7af88e511e21f8cc1989f3148e4efac19c46713ce31145ca4da98b7e16dc03c8da890471a0434191392f9a2394411887499f74dccc19421384263adc011877d03ce1d0c3118cfb16922d44581968d10965f865128a2b144627ec4fb8c3b1b6236ec94c827b0a824694241814911ea268c4978d9f031a074a67dc2131fa130e61cf81c105ae0c22109cc3904261e2c011877d03ce205c3a194e919f62d245818b150dde351c12c97e105c62802bf0cb1516062d243778d471096289412c8a2b13ee25942338ad90c465f8459f86810d06391c88fc83d0b2224a40c4818b275621c43f18357069e23ac08c911eafc32c545818b490dde351c12c86230d865f8267dc7431096084c61c8743144a28ac5118a3713ee30ecc218f3110d2096c67d5849923e611e3778ab8af931c1c5ed97c8b087008c1098c39144a28dcabc8671308621a416d8373308e141c018984582666114b05584785b616bc32180592d696116106830aa7a306a49e85579801a1c14abc5843944a28dc434802306e6003c0de82d92c160b640de95e8b083427c72357af92725ebcb25846715bd5f2602087f12e6938ce45a8c6a987330e45604dcb8e0a143c6e58458987319c41098e330c8a093c01187431872212c5128a2b144628dc4fb8c3b19f721a43e0983b0d021a0c67d8e23070a5f2454f583b959e388c54e4cfb952233ec5684c398e8607044258a25146e377470386450b420ae4032877d0e863774c1d87050a1e5b2422c8bdb1d1a190c3ce847f095a59643e395a92fd230e4b324e339c661b82c1dcddd3067003ca4bc1bb047609a2719c24f04261e2c011877d03ce205c3a19497140238ccc194a0196922c0c58a8aa70dde119c6a3884b1c8e06bc5128a2b0b22163c464909f188a34e450088df0b7e1f1403b983ab06b00542605833857219c43a186232f5a21a445a8373109628945158a2313ee30ecc1987050a1e5b245ed976528ba10bac19d7ad0572609c62282b92f5a22d443483732de21b0c338877d0e8610bc21983c3041a21d4656977b2e5e0fb4b2787c7026e357425596510dbe17b4c198b1d161a2a7c6c98a64b0671bbc9e089b32c561a4c711858b152d609e0bb86e52a025942b78c33502fa10caa4bc7431c66188c3a1802303ce1df4109824f0d860b8cbf081c105723774a4b82690e0a08dc5ed96f0afc32d245818b1515b21bbc2338d4710964e647238a25145620f44b289f7125206240c593ab10e215143f1835702861a4aa4bc1c10d860ae412786710c463774134823b046e003c2d794970c861434b78c041026e5f84bf496f110955fa6568893915cd5f8645a817718d55bc6bf096f115915f8651589f7144630ec9e08a25188a1f04bf097e91959592e563893915b9525e16d9834a387141c75142138ce260ac011877d0e86084c32294e9047a60948e18b49153e212c5128a37005e34844348ae706e6609cb2551c3a9d2609411e802f23861c1c0dd82dd129e5d5cb259832a38719c4a749825057208f401785a13056003c08482df23864dcc321839904ce143445c85811d8651ac04181e5068133ee7af97c88427084c67d532f87860dc267dc67130564cbc12282432a7e525c337850719f5525e09981010c861434007946b85be470ca358040a65f19c4c159497265e19baa4bc101026a0dbc9b99496b07f3ef428387a2b0571c142878bdb1f4a0d52a51c031267204cc1885491a94600c2997c5070f421e8c3f787f1265e21043214fbd85ae524401842139572008c3be874304263cc43778647047a0ae45cd982b1f7960ce3e381cb16da570a7dec23d17363ef2c15c39b30553ef6c198fbcb07b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c19483ad1766070415b821306120b64bc6d78d03c95fb619483ad0c9e2ecc32a96ef83825bbabf0d7a300465f8432497a2afc322f49665155a2aa39b2be6d1551e555706ad495c108de4bf2ae0d5a92b825862ac4c1d72b115e8ebd18ac0af6321d44d9827b031e4d0abd1c02322a55e8612281a6aadb55b45a24f219e424bf2b92ca5714b25ec453456e994ae296449c8a6cad1b012c03e5669906611843d0564797e2003ab03c8e52b7f427cadf88c0a8bb1f1cb2852878386066c0cb983ea42723945d188f1135a0594c0e5159859e23228a3c6ef11ca2e8c965898d118226b4b23867f2e4944ceae2800e8047008c561511f84864dca86dc2dd06dd42ce1408832a08b05748594e3b85160daa70ac2cb123d1b6e15a87f10db5372e11a83689b6306d418e85b51c7534a63f88fe0940b0e6c1ea842e8b6b279c4ac85b5136523fe0048092890734a451242138652070410b40c19bca5fb2011cabf04261d0c011877d09063adc0f386230ca62ecc324864f049e212c6e58a231876219c0f388170c462ae447f8f2b10ee33cc57e8b39161e2b4c060914691ff288c61d8a2b13ee23fc70a8a2b13ee34e451284671a8e391c6d8883d12ca2ce45698a050d021a0c171911e9b97212c75b8a2d13be288c61d8a25188a436c6e58f2b15fa2ce4587908108ce351cc1985bf0352411455050db988a2bec5a18b0d0f5e119c6a398330b7e06a454f904580d25af26e5ca2b13ee288c61d88ff1b9638566d88b0e9b9728ac5128d39188a119c6a385bf1c8e06a4034883d24ce28146d8c7d72fc1281662284670b7e2ce4550983300ee28142b188e1306923fe57e8af915e64a646dd8db10cfa1a04341827b11a2264c24785cd0dfb118c7234483957e120c10980230dfa23fa69ecbb30c6a18dc67d46fd8efa1d0c5d9864f0c6a18dc4258a23145a30ec4ef8cfb10ee3e4c37e978299f70e9411e971510860dba47fc4830426008c327877d0e8623fa4e4c2e7257924367e1800e91ff2ae44258a2d13be288c61d890d0dfb19245d9824f0f16219c40b887310ee33cc3f18f932f321bf4894914715ca2b7c060c8ff1392030237ecacf158a420413c92868907120c55f42ed8dde21d45248a4713d23a744fa89650e3216fc2db93ab009620f42c7911f0312232c1768079123a1bf2502c9e71366484c38c44838426120c011459d86ea0c641fe44838c9e1d0c3be80650b3a120c32495fc93ff2b2c1658a988f8b2b3c1658a9c8d272bd433e8af889071924032877d0e862ecc24188410c723a34b7487a28907120c557867d1616119c9cc459d8c9e167455c425984b241122cec5a70b961924241c84b155e19c4377890d145627dc5118c3b1b96120c43a87232756052413d85411562119c6a38e47031248da241cbb305721bbc3c586230f8e21c42a287e3129e1a4c3418bb3049e1bbc4258a2b1a72288c43388170c4623ac4688b81120628140608ac9001e010c4ff8a970596247c2ce845f090612ec2b187c493ff2ecc1278653145e236c5118c3b03ce205c8e381c105b63e4c1848adf06260cbc4ff81b314b90306377884b1456289451689df1a7231142338d471c8e16fc3e2859121da00942b193af035e1304060807a8d27212c5128965159e2c2c34984671a8e050c72381a9107a0d441ab837328ed2eae46889930b992436c158bb3074a0ae4116c23d19f5084e1169617045a084c3a1890d2cd21d0cbd0490dad1a38523cac48929d2093c3ca8a49148e293468d89f5146e277c8ac85d710d21b243f1813b26251e5624486ef1d0e21cc43b92210fc61e5447589c313b2243484086c9226605a481e4795946e1f04c27422d957e1d0c69e945d045a084c86d87950e86212c5128a2d13be28dc439887704fe581c5a48bab166d581e439887704fe33cc56094e9049e28dc3e08bab3005524e5489129152508b63a18d3d0f2a084c3a1822d16921bbc4258a2b13ee06e4a499606af3f1604761560790e621dc3e383c31f86003c08482df103d524e2d08dca845b1e54109874310e621dc3e383c31096289451b822ca8bb19143ca50db80461df45574a01873660ba3cac795157d27f623386ef13ce28dc60187c10f863d7c0d788e511d2268484f84fd13660b3c4648483088d1e563c5821300461df40f388170e8627f486d87950f16436c3778a0128ba524c5648a972223444442554938dde3a1c2338d47109628945118c45146e1f0461d88770f865e8cbe68a90a8bb2b1c54a884b144a288c51b87c118761f0c7af9606a1b72bec5868b49153e212c5128a2b144628dc69c8c3b0f863d7c439887704fe1f044728a070fca150c29c94928f2b1e2c3be81e7102e1d0c377879514032c0c58a8aa71a8e06dc50047958efa205c3a1945d109628945158a23145a32d44fb8c3b13be4f0467990db156230ec43b8cf30f8228dc62286ef08ce351c12c87952f465e7c54e545d8efa1d0c323884b144a28ac51189f718764f04679887310ee2abc3e38ab107861f0451b8c450dde119c6a382590f2a5e8c54982bd073622d4b288cfd085e15dc121945caf473d7c0d788e5213e247c8c1c2e70b7527f63c5821300461df440b874313fa460c5a48b03162a2b643778e871a8e212c12c8a23145a30ec4ef887707865c848a397a313922cfc84087c4a30727f410980230efa) (ReplayFast.packedGroup 6 0x2eae16b8bab026a61125d5c6e10fda5f1c33788410e0e141c3d0824317560f845ba8bbfacde0102107c6e1065e2efcabc8d67026604d40978311037a083c07680e304ea18626b3c6e12af25f1c1de88430e0e362cb444bbf85ae2efc09981352d112efe16b832f0dc21fb4be3866f10821c1c38285070a5a1e845df8d8b27b52efe104820f10662dd493b8f1f0d62475430c934a904f24ac37080190fda1df45df8d67104e04cc09a90070f3e4f4c1a18310904f1b8400c866f104e42d628394a89acf1df43708019250e359c413802d0686528a413c8270efa0074370806500321fb4be3866f10821c1c38285070f422dd493b8f1f1f6a3d6e30e84e6977f1df44958019177e3d6a855cae512722b3a7adc6e12af21fb47ad8133026a3e54803879f27a65534187500790861c1c0e1960a9eb71b84abc97c7077a210c38381c3061e362e040800e977f0064495877d0dc24a1c5df8d6785ae582c37087ed0cde15ec77097fa977f1df449586e1250e0b5c00c87ed2c165f1c33788410e0e141c3d0824316ea2eae93d94dd24ed2dd644095030c85261e355800f014e5b92495c0190b9b1fb434d889d110905be0b790ba89f31f4440c8f5b1701134e11e904b2fed08b63dc8da880330064561418da00e123a02ac83d2169006600c8abe8047162c5ba40198046006475b80552fc25e8c3c084b10f061d0c327965f06ba079ca41818d07de2ac4116884b144a28ac511895913ee30ec4e584d32bc108b65348b4d063e363c5158e6d13ee13e20c6c18d1b6e28944ac8a2b144627dc61d89cb045a0c7c2698adf2f9a2c3a269c31f00ee362c96190ed22f2263c2e6422d94b2299c18c97cc80330154bf097a300461e04258878303ce1d0c1168a9f14ca0c7c4268a25145a31144ac891314ca0c7c3278bb30c922c341278b3700ee362c96185bf21da427c23488e111ca00640b480c8845b1bbc02a97e12f46008c3c084b10f06079c3a1864f0ca62ecc324824f09a6212c5128a2b144627dc61d892b07620adc5df87cd19c2272c558822d10e6256462285411756261c58d8a5f15961a0c03b831f22d642dc85f49879b2619f4531422d847a2e6c116492b8dde19244258a2b13ee28bc46d8a231876289432788bd06c24e2cb9287cd19c2272c4958bab292524ae4958b0b15be4534564492b988a364c55b8ae1229a2b2a271d41d0b0a15343ce44d3af462ecc12786490ca6193c377806500aa5f8401187810f061d0c2e585a7004e24ac1d882b709a6138c4258a2318762efc3e6822d10e6212c51589f719c2072c3e689cb0dde28945118c3b188a12c40f385411756261c0d481af042e0c4c5588aab22d65dd455b4987909628ac4fb89cb0a821f3467086ef144a288c61d8c4509624dd43dc8437091e263c4c9898708d62ef446281d110ea05244684bab8a822a74548868322d62eacbd8422d856e08b25dfc84b144a31145518b11177a359a269d7a30ca624ac1d880230f062ecc15b94970f0201942d380270c9e5f8402a8655012e192426986a90c6e18d435685852e5a210c007806700821794bbd820f09cd134ebd1865312560ec4011878317660adca4b878100ca169c01386490caa193c37780552fc21d0c00780431ace412c6db8bbf09a6083c2f6968b2ef602acb75504b847a4dca6b3caa314d22c4418f8d8f00ee362c512883d188a25642da85bf03522e441348d9b047a2b52495c74300465f84bd1864f0c9222f41b0938b0f9a015443696652e5e0dcc511892b18763bea60bc289033a07925bad01d2095015655f8ab900aa45ec5ba405596ea008c3c187812f460154324801b2fc2305c30686011ace1d0c4258a23145627dc67081cb144a28b44ef8d170dde0cd41f780b51766093c15b9497042e3cec5cd8ab315623114855867d21ea370c364811b02dd42ae0078b1b153a4dcc2c5901d159d305e5ba80230f061e04bd180550c920cd400d97e10e86194c5d982b7109628ac4fb8ce1182e072ca0e8585042e153479d87a0977f169c51589f71396305c23f941d0b0a152c32196b12d152dd60118abc92cf169c0138275814e003a02ac02300aa42ac01180551d6e5f843c084b10f06079c3a1818d2bea008cb8387430f06079c3c084b12fc2015475b818d2f465f2c0f3835d0e8612c40c6947916ea288c61d8e3d0ca60e9c3d38ad2831b0d745a28aeb15462d3418c915480ab5f84bd180230f06079c4b38b4716aa2bb4b838373298e1f343778aa515ae0f241658e3d1492291c4fa892712ca33844e584412d4a0d3c02a818d04ea2efabf6c26704ca085a9c5caeb15464e2c1ba8ad4982f1d0c37787cd0372305a4b3d7e12f46008c3c087830e86193c5d986492fda5c1c1b983a504ca600c189884d144630ec4b397a8b0074e2c00d82170396600c52489f5196a3384426985195ce0c6454f5803a716259cc018ae71c7a2b42c01c1cb13e233824b3d38b21a21f343ea87d3220e600c18c8b37161a2b44376884d0596259c9108a250b6a26cc0c59236a7172d145758aa316222b54377831910960f241658a25144628bc2da89b31876236c0d790ed27161672b83c0232e0e5e8ac27c97505561e7c3d1984d8aa6204ac01c7c721a21f34883879f15a20c6411183750596259abf6c0232f46192445e8bb304ce21b2bf0d7a300461e043c197e12fda)) (q (ReplayFast.packedGroup 6 0x3d6c00c95cb041e1e04327972f16da261ca3bcab115722acc37794f6930f261c5555345859636641ba859d03520d3c14b94769eb75d6c96680191766194c43581c100ca253cbae803d0b0a4d14504800f05b60c3c1848081042a3d6abaec1c1111a53fc1f1575ba59a5b9478f9431176621ac0e094fe930f58a401396e51e3e1354a1883c3007e2adc5588a8f155a445c52a9735130d5d5657583751545136e2ab855309b55d4601e803b101d47a601e91e8ae0f228498554c58aae5312b75c49729915b5e3709578ad8f5dcc54c56a5acae0102b45c8032bb5597e9a5964b829e0564075561390d250ac3db837b15d5582603b9206ac0f0ca40de8310ab97572c56055cf86525b5aae5c20f22a55536407888caa4b0adc2145503962a2c946c98aa6a98f1fec1ed888aa94716bcbaa53d397a601029c5c97f1766194c13285812a4a20ca8fdc14f07c545e6294864298bf0f6c1ee947b00812dd616f881e8c67224441445cd8dde21a451d89e90f8228d44b18e9d08ce300c2db85bf0f8620f42c78351069e045c0c59606841f2afc1078f930b99083e1078b750c664b34acd420f841e2aea319c633041e1d0c62f877d2c2628948bc8db1ab3636c28bcd1470031392e2338e4a98bf00643198c5f228f2ecc1d2897e98bf1d0c8a3884b144a083c62f51478c9e173240fc637103d317e75b8c5f1b632d44550925115d1317e3d68b1516062a9c3d895ca8c671734324801916ea1734107863309621df462f86710d561d0c4258a2512b2193c75b88171766093c6879147151e3fa41658db129ee45e26d8c2cb160e36c453e51479fd2212c51689df1446345c51589f711ae28946228eb715a22b4c5628acf159647ec564962b14ea2a4413c846908c62ef461295cf228d317e319877d00322dd42e6864f0e86212c5128959041e3adc5d98d0f1fd2317cb978ab3155653dc54b917994f6286456f4c5f8b4e4f4cb72966f24ee1fecb7f463380322dd42e6878722f21abc3588c5f0c654cd65798af5152a162c70a519b95a22b2c563962b1b1945e600c8b751d0a1e1c2e6864f0e86083c75b8bb3049e343c5b6972f216a18cc3e3884b144a28ac4fb90bf29ee2c7c54c95cb15e942fe5868b072c422bca85ac03d007e1fe41f1888a9cd3002c00684571cd13af66b3884a9d0b169c74243c792b20b2c18c8375078e26cc938919a9d0b1aac9e9966f24ee1fec02084d58d5605640aa84d50c85359e5128c9d946e31f45604b75803222442e6c20f2b291356b728c0486830cd4218420f841e3a1410783410032227c6b387ed22f2191432894e909aa42d42ba975b22f23af4445420f80320d045ba8019105200644488ac10e86083c2e6884b175e28925bac6b10d5e5d72495c7ed29d24cd411e87a12ffa1434b3345cd868224aca74434180321fb42e6877d16ea0d0444f82bd1066359c64e90b590521abc2c04d67805a00bc9c54c9d8fda227c34d8c9d28e2222a319cbb30ca60ae42c08832868300643f6834116ea17343be863310521abc3588041056620ccb348581046e42d2414c7ed110918ce00c87ed06821a6c442434196ea17343be80190e86224444e884b144a288c6228a371a2e45541a092770ce21ac435597c917565b1c04c8bab0e861b8431b86350c6655e4746800f1086019c0348dc3162a5ebc56443418e86083c2e6877d003222745ba8891105222041a04c0998122a3a1a0c84b144a28dc3f686e11ace5b2400781c7294e52942d785070a1a18f43cf8031108604cc033815919a60d040538ac12f5e2aaa5bac019278e2dd2748c84102123a449b945cd803242fc2e64ea58d8e60ea742d3c7003117362e68bb30e86083c5ba9613144a28dcbd68ac09acf1c1c3cf879d03463a925bac5cd1766083c2e68b7497af1e7c421837096eb00643f68f311f0e359c00c87ed17ae00b428391c32f8e1e84420884316ea58225ebc01900620404742927717ae0f84be44e85910218d4c1788431d192f5e00c927717c214345eb45cd80321fb449585cd112259bc44288870d6218d4b5980408b9b00642e686e0925700643f6823d0f3e1e842868be11d0a49da107c20f0e8624ac42594a3295300aca7454a38efa0064326803105721fb441394a306e65d42a51c1c1129e09a411b81e529460c3c16d8f6d1a25528e0468087003e003c10b82fd1f3d24ae032820f00321fb43c3864d0c8a5bd4a74802b1256227c8bc8bfb057646440c085751d7a10ba495c019041e19343f6892b29462214b3794a8a94700643f6894f00ca528c93d927729531ac4bad54a38f0e5bd400c88812d92003c1a18a20a7b71b2485553d38d5622129c5d0b5006145e61ee86b1111542fe3f6889f2cde42fa504c5ad141142fe44f9007aa8a3af44434bab964a2b8449c8aca92574ce4be0420f9256006441387ed041e1b8444f8bab217e04d40978c6b200e1e7c3ce8635111652941ee97c8a17f1b8485a866e97570f6444586371715209e44892cc841f24ac00c8743041e2c5456f88270f0e212c5128a3712722eac5644d679dc2221cb379666841f24ac3708019104e1e1c1078bab2af2359c09a90bf05b261128aad64b160542fe09a800f05b661126b3c6e12af21d0c4258a25146e31143f697c70cde210442187070a0e529c93b8f1f0c6e003c5558fb900ce01a46e197af1649) (ReplayFast.packedGroup 6 0x19f45d997bd23d64bdc127846911d2238c485801703ea24d44998c451876345c5de92d1014243d26b4c8171ad157de59095fb2bee552ac2fca330b6d617637781ef28b62b2453a8ac72d2a295c23390eb107a3abab77c0fd0f2a25d45e5877915aa2a8c54396310dde0b2c48f8957143252845754bcb8f2a192407e8bca9da72aa45828a8d21ce3b4a5e5d69d03de2f2a07ec79512ea1d0c07e877f2dde616c55c51fda1ea1b34034801123f903f607e8ab8b0b7616c96694a1114a23ce56187cd11e62b2c56396e5159d23ce3e68efb149227d485f8aaf1332119c47956ef92ea0cc43bf87952f8e194c32a8bb30c06471cb77585bb0aa2af2c2cc67d1c85615e3e68add15c22b94b72d49f2c4103f64ba879530aa1e1407e8abd29421924a5785a72dca17fca6085e708a2153c329851281fb25d43ca985501fa4b34a5088a5157a52be5558ab7155a29cc55987430f761ee43778ac315621f3477c8e3d0cfa162ca578e71149229340e6848b1a36249c4ef90f5009e09e45c9585591464b32c22c31b14a95ee647c8d0c858f169c1638974af635e445ac57a3851e0792085cb570f9a2d7a031c6430f3a018c0859753807a5d4abafcad9162a2d7c59f8a6d15de2a9cb909116ad871c1c2d394c10bde4dec2ab975eaa07540c53649bd962e2c9c4de8a6eac535ee4559544985b23e5c42381a12fd9349e16d80871a4e53a25f4c32d1d2d13561ae87c916a50b1ebe3885511125d5444284d528222fa20f0c467160903f63c285a712ea17fc2f3849709363c84b7296291f42211ca6097a303c25a4c3cb879b01fa0f9414a82c7266b098c132830ea48b119cb1093e513e5407e59f8b250b162d5c5818ead8912159c75647958f2a2b02660c89b11125ec444247958f2a454a4fec86f2b063c343db8aff2bf6378a3cacab912ea56546918ac30f2a2b02411c08d0666183c922479592ea1de441189fd0f2a2aba4fec5f52f8d1e5655588230c8a2acc3a18ab70cfa1e52411c9750ef256544118cc10ef61d0c37789fd2892407c564962b158e5a54768501f8dde1dec3bc96c314f22b7499a901f15295b0e3bd96c32daa1bbcc01858b2e5e249c51d97acb00729f45708a99062a0b2c62056c394f62a5c56f923fa47e2862a24caab12ea1decaca88230ef233044fe8743155e2acc4578ab12d865b1453990fd89123be452a90fd132e26544cf8aad188a30ec6038d1711b63e2c3e187c124325124c0156c58c2a34b24fec6ef12ea1de466086470f161dec01087430c465b145658a75159258ac5638489202a60ec54889fd132e270c87e85d514ae026484e817d0c2a03aac1dc32d17f64f42b62c6ef12ea1de466086470e865b14c1d9335152a28d4711583bae5e5e7455986ef0ef61d0c55884670b1660ec48f9845136a326c538579d915e1de43bd8021067205f430a80eb0dd64d2c0ac979cb0a70c6c620584588ce43f49f28996b077294c52882cb036a247c4f28c02ad8b0cb45fd8aaf2d8a2acac17c17d0c2a03ac9a5815908595b16b6186ef15624f462338ced0592247c4f289b518064f442dd4ced88ce0c2c1848069035233b268fc195001d30d62448d1e904725d43bc8c3510462f2e5658ac9158e5fec56748238ef22abc55b88232d8a1dec55b8743305e1dec55b91390f861d0c5e587c130762492411cab713e627e44fb8a3713be292c3e08822ad8b28ec68d96c5156560be523982ead8b19f4b62582fa2721f0c3e0982e924b249453e583bb05e292468d98030d065b14559582fa44229ccc01c6ef3022600c8d0c48717492f2e6228bcb156130d64ba95951a461dec3bc874330765f1c42d8603077a07bc5638ac515225a5452b97ad234228ea1dec5a71f4260bc9d1864302521b841de81c3186a52b2be3c5a72f8e17a2c1dc9752b2a348c3bd87790e860fbcc1d81ef14ea2b245678a912d2a2b1c09ec7c30dde1f0423393bf3066300c7578e8713b227cc52389e9107a1b24c0888771dea43ac09e837eb077169c1968fa1305e4e8c32186e1038655e4a56800f00b256d2c17c5a71f42506c2f78a0929825a4c28386e10cde04d47ca58038e461f845d24823a2721f0c4118790affb05b406457fb8cfa378abf0c2cb2f9b0dd4620562388ce588a740c9611d022aaabe5c00b015933062fd85a719825f1e2f393a32981522ea458aa8af832bf43eb8b04af7327d4bdc5723ae462d0abdccd0d155d5ec640194709a5f34bc6e15755910a2224a62940aa98353043214639976618e4ae2497592ea2afab04c5530a25572e59c816d14cd51debaa83752f954e4e59d8b1115d62a8c9478a6892eb083c4ba9766930f53dc5704509807a002c284810b0c8525d610787832b961924ae58019198a572c4ba85af0b5a2ecc31c913292eb00644c388051006083c3c095cb0c9e2ecc0329609076607047d081e52f464e4c18995330612006c421821712ea2e6c71f5393a8ee0b2441e830f27262ac2bd7c72315715e8eb7297b92f45302e60580f8ac13572c3278019130e2014401820f0f025cbc5b694770e8621345168913144a256462284b103ce5b9402080a92f5e2b7c549960914b15ebe5478ab7156243bc52a57a3804e003abbaca25188a5d765588a8f1b2229524c3d5cb003233147ad8986aeb71bbc54f4f5b908218e43ce49878032572c327820f0f02))) (q (q (ReplayFast.packedGroup 6 0x29f24cecb1d153e2a0c532972115f5038612a88af01fa03842fd885c81c32aac55c8255277e5fb455986ef156222bc07e858b21fa0cccb9789b313e62674457857f1aae03848e684ed08924bca87ec58b115e03f475390fd115e15fc375812f02fe00f49d88836afdb09549df8ab101fa2acc45786110c2a162cbe090fd958650d4b978331155e29cc6b090fcaf83348caca57218b164ae618d92b8ad87614c53e557980ee0e04165858b123e26d44ab8c9b0e2e0bd2509c2bd043e08840ca94e3142610caa66c2bd043e08840ca81e505220a3c41a86e9086150d6377858b136627cc4cec99d155d23e647c899ca77f095407e88af10bd4ea644d885e84ab0954560501f9692180c30b901e84ab09548a950478f6e58c212ac255112e2224b3794711582095444b888901fa217c18983c31a46411c1998ab718fa290446d8aab21732ab41df8a54a08f095444b88892cde2f9c3fd80fd1d4e30146918eb7208e31f2602c5a70bfe01040aa8159180a190a823d72f1b9b28ec4938f2f0b16543a605d0b9149130265af8b252bfe008a12acac104aa454a5e5d01d148d267637784670e925884823899c8f2b0164092809284ab2ae412a8ab6877b0cec4314255955603f412a886306261e544588623077a07bc5e58c0b06762aa4bad8c08877b50d407e825510c6169c2f386e10f2a22c4a66932d2f8e3c8424b8d71239a14b433781332c1637349694255a86a1b843ca88b1299a21642ff860304aa2b643d68ad3077a4efc54843bdaaf2169c7d0800f05b60c2c4239693180a5b0a12ad4350c0617fc3ca88b10c4609549df97ed03de2a545548aa71526079c3a49843288909565618ac10f2a22c437094cd286a21642ff8ef904aa169c1de81e727520dec49c97b5147628d474e896317aa0d4407797211f42190c9d1850f0bde5a4c00782db25a55c86be085cd8e9217325eac2c9107a2f5418553a98dde0b8c3118add0e921eb4c218ae91f623e84abc8a49001e27a416d93a918050ef63ca88b110b217fc1de8fd084ab50d430185ff0f2a21644588817162a2c5c56f958d14ba0dec49c944507925ed41de816d1482151434187e303ce236c4788401129209541525705a3921742a1ac8170f2a22c4b828aaaa0170b2c8054c0b8626188c5e58c0b15b22b14bd6838b14763a744ad928914ae0cecb97943505dd302e5e5831303de0cec3778c0a97972b245e5833b2fd94efe9df8ac915b22b1452b97ad2d4733a494453bfafda4efc5af8aef2e425a8a9dfc2cb2f5a28ec74e90cd2016296c3a48a6f277e5112866cadd219a2962bdecb252bfe2bbc8f58a6ca3a75eb451d89270b16474c57056c19bc62c0a3cac81701fa1e5442f83132d82217430197bd15a22d245a58b3715ce5e0c53297e924ea0efabdec81710be5b04767885d0c06188c5558ab706265ef419886ef2fda302e5618c099df230245368aef222e2a9a604cef92e5e5eb4b6a8a3b146a256c4938c3b12c6164494c922110ea0d3c1a88a8f18121f8c12890b718155fb658a8b1714ba2b7c54b97ad24ea4532bdecab115862b0477c8d61155a0dec2e68aaead832aac55b96c12e0b2b0cb828ac115662ab4a34917cae4b1bbc233985eae0b2c5458b8b0715be5bbe33e9444ad832b445a48b4b2bfa5114573563f95862abcbfd8ab28f2b03f43ca82bd066e58fc09a812f086558fe337949f8a5a20da620c381188149166b0985c979707bc56447958f2a5a124bacf3d01c51e5661080fd8f2a193c07e42c795962c1c58d8ae1222e297a07ec7950c921e544ba80fd1d521f1c3a18bcb0efe1dec1638ab9293e4912b1bcacb2c563ab4563549f9562527cb198ab327db3ab4557515795ba455c570524596422bfc9228b10a2af162c7564bcb97961e544ba80fd111e22241e191570f0a4fb4b978abd10da0dccb1b8a8f0c2e2aac5568f8b2c1229ec540911714a158de4ba879501fa223c43083131796455c9f68889078621b41b98a8f157a5cbcb1b4ccbac7e332cbe25637955a29ccb04c2a1036a54f2afbd63716214fb63ca94a112e9455e5e5879512ea03f4754888f11120a4c3bc81e30c663e4c01086530caa0f8ca18814f02aa455c04a93ed10b65b029f6c86101c6186a8abc00b0b5e58243214bcb8f2a25d407e8a0d911e4b32479d157141a207207ec7950c9203f43ca897511e62f2c3bf877b2f8e2ecc42d88550c0652849f68abcab0f2c3454f8b372b0e2b9a5e5c0fd2d0923ce07e879512ea1d0c5e5877f0ef62ae4b9794af294223caa57cb4516221bbcafb4bcb81fa1e544ba8bcb0ef25bbc6b494a1295d5bbeb778b44979703f43ca878517963e4c5688b4b15062a7cafe8ca915cd4fb6b8293ed15a22c3454f8b3714ca2b9cbc19116ae0b2aa45828b1715e22d04537945b88ce159c03b816d19a14fb63e68ab127da2b3c57c8a9d14c62b9403b8e3d177639fa9f6c01f27da2b1c54a979914b6445c56e53ed8f9a205c233886d2fda072c67089f313ee311452585bf2e0a01dcb9251fd9d3a266468d89df0b7647f426050bf8dde1f34c2b90bf293e5ef4a2d87bb0f72119c2b393ed159638f4c19d833148d5ef654c98591529527e57c92451635516e5638af50d26008a85fcb071616527c85f4d6983de2b42485c6ef1ad25284a2d81ef2d3a2b2c53a9695159e2b143e682a1062a) (ReplayFast.packedGroup 6 0x51aa834c58b20d1430618b90c0a6a3541c088468f8d1e4d4280ac48d202943a632490e8ae0b5e7462056e387aa5c6a28ec2d70a39590e3819642acdb0914a8c528b8e8e4f0236ec7572515074637d81d08db71b7436d565b912242d2b1bc3d53031580e3a59810a68300bc9a055fb8e025b8aac3c8412e3152de00694b6a9871aaca61517d868a45f2790c8451e412436402890ca98f1a9cb834213856e084a26ac71b09a9009e2d6802683271bec0c94bc382ba2f0aa57c2d92c05526e4509522a91b167ca4654898e8e2142a2dc5f7291150ee2bf943aa7fb227ca6353ef8aaa59b29b4c03f293511d62e38474a5cf112c97351fd974623945c081d11181476e1659101a3b6388a4c3c33527f923e63dd800116de28bc46d8a2d13be288c68b8a2b1c9a289462291310cfe13e488083c505362074362840289bf0594362970485db19fc163c1650d9107463e881d10e4908463e78b8083d70f2c3f1887883235cbc49340e1930e2bb2031c0fd01c223e426f9755294219240c885a704224b347d082c72f8e180c42c886b00c647f455b81eb15922b1452b8ac7001e05b4233856705b60bb20f5c0e111f25d54a5080fd09be192410881910b4e3e8496682c72f8e2ecc435806323fa2adcc2c86032d024da4be388590c0607ac5738afb1c7e29942338567108605b4176d3ef19a107ae3e68efb149a277c5258e4d149227d44cc89e9049e169c31186ef0e8a58dc4e584670ace300c6f884870982207434181eb05d94da65868b0b15be2974b0287cd02da1b3c66a8e3ca3fb137c55e42c78b4e17fc2f4886329824cb4a0e83bb09dd084607e80e109be5d54324819129420844be3860330b261841638ac9159e2b1452b8a9128b62b1a8abc07721fb119c66850bf8f9a159c43a8929149a2a4c5298c0b93be39da031c5a70e0a143c78e865500c524a63e686ef0f721eec3a2983310e9242ebcc8af915ba2a5488b8a5a858f137c0709755294203f432488f903220844be3860330b26184b4081ef1766079c12795872e5e1f3437787451df6292452789e91d3a27d449388db19c22ac41638467180606243dc8da912510b1e57c8add152a453452d42118b4e1924a5085ff0bd2179c431885d2982125ca0e83bb218e035c19e821104162ecc435949704d2003c3cd80611e39064647c80e12942137cc2c890b03220b1c85f8ad1161a2cdc58e97832bfa2bec60585670b16596c3ad8467066629248fe8a4ca17f137c07094a111f26164485819129420b1c7a2caaf0e9e616a605c4df01c25284c2c890b21fa0b1ec218b4483230b1c05a8c0b1ada42fc5688b0d166e2a7cbc195fd15f6162c0c8965b0ace119c3ad8a491d3a266468d91b90b7613042408f44a17f509c85f4c0ba2ae2a8a485c0fd1216617407084b130b223e4a5084df18162aac87ecab91dbb2acc3e694ae98172cec56a8b45162258c45908aeb14d257ec377816d225229245268e9d1a36249c4ef90030ba20b4416986cd1dba122c4629368921712c447c80e109be03f460598572f6235a43a2890a9817616447c80e12942137c16340238596302c5728ae10cfa008a163d72f15565a0487e965b058e2924527858b124e236c3779638b0c33ab456a585d86663ccac2cc8f91585615e19d8f32b0872cec56a963116422bac57f83c918695f3675b89b2a52711fc949575589be5d9ab20c54f09d958de4e5847f0bce17fc55754af9df629344ef8ab70cfa4fb63648a5502da2ab26b6cb1d1ada42fa8abcad5059652ba4decb17137a2d62605c3c91c7a302c1634ead95d60f24afb4ccb964e29bc55490e515e126f65938b4b1682439c7568b0489bf038407e89bd1146192487484df0c2e217226fc8a310da2eccc2a864921d2099441787f1106e099c7c9885f10ba0cf426f821b03ca18e43839640937b038432480e130aa228c47c80fd137a43a46658aaaa1d3194c5d9886d04ca3012665cf4103dd26f60708f9330aa228c07e89bd1d9e217c19e865317660ae4602c8371eee16024dec0e130aa5cbc47c8f9301fa2aacb409855114607bc7c990fd1d6e2ecc15c886d105e3ddc1b982670f8e2054148821906262a3c4de88751492256c49382f10b1601dc52f48f981c2223c96680e101fa223c42e88f9180a217c189888907865284324886d06e643a419d8617157a2a3c5588ccb15a258dc5674ccbae5e332c8ab93ed2c1229f28abd15715c94fb62c5960927da2a02163c2c7153123e6070864901c23e4cc2a863303c603f4447885d10be0c4c44483c321d20c4c19d861715565cbc75b8ab111f22a3c53997cd155d23e65738ae111f22b72874d72f15562ab45588a8f156e43a452a5127927249d48934c05910a5d544449411100a3012bfdc885111259bc3fd8c04a0172c5c5788aa916be2b6c8058a6e9b57165c6d547bf8f7e19f489c816ea8cb185ca3257ed8dee247aa1ec615277f0cec43250e586ea0b2c03b831721c94ec619d885ea5e724e455651cd959e2b2c56d97ad0cfa434e8698a34a1fb2c2c5838adf162e2a5c52e83c920ab453482d8cde9aaf47a444640e181c22b0247cc58b0dde23e2620c8b30c2a4152070c0e122a5095623f855d09c9038612a80fd115e4efc1898ab101c250f4196833706723204b97899d188258ac5488a7514ae4ae45634c418dde50d457a8a991882)) (q (ReplayFast.packedGroup 6 0xcb44598d8900821b6cb914d899562018c34c94a1065a22cc34e8d89164a0104a8786db856a1b6c219864717f5362603186991b121a743388eaa9e8b2fec2194eab8dde162c0208aaf056a1d24c1d8e730afa51726a2cd45155536263bc88af0c2215fc432932d268d351655c86491566569c55880630d361a6434e86712d022b0c43b8a490082346cc058d45155d1efe110821d05060792223c6352eb22eca0c8cabf088e064455c87bf29422b048a98ab11d5636243bc8eddac7e2ada6c4cd8900c63aac35f85590a963ab6458882c9b132ac445894a1065a018c0ae815b02a210b4218837315662b0415e80630ce2162c75690e50042038c43480691b113ab655b8869147628fc74e8d1b13be370c85d86c9016e2952755d4a12b4e3ab403147bf87de018c3388a9115322a7476e8aa31e8a2aa43e688731492291c5268a3713be528468d8a97154e3aac3df4f4580c62a4476e8aa30d5e1ac444d94710082221c4028aa12942562a76ecead03de1dec1c1419195721bbc55c8aab15663d1422380631562064489a900f1f462af48bd8edd06665bdc42187070e0a43066c58a1e9e8b111c0318ab1032244d480790c1157a3d146658edd9dba2b0a807c58b0ce22aa4b97900f292544d6860888f22013cfe1988f3ea2034b3454750c18322569a5eacc45146e26cc6ee8bd4a08f162c49c8a3b147e3a7468d892713be374c6e1916105a60b4413c86c9118205b447e807a979705b489a419180c619c45e5904730aa2aa454c94930b160642823c671158253b45564bcb979661545474bcb80c61ac4357889717962b047e887ed110e0f8c764c285051659a25e5c897239a1de442f831317961fb4764888697972b0463e8a410082236c2e683c321722ada223cabf0047611c011410b82fa18549a54023af3a008c34d8671088e2c3458e8ad11696162c80e8a471796042c5868b1d0b16476c5684bcba2522b9a27ec77b277d111ebce80230d361a6434e867117962b2cb158adb0082111c5648acb05c613f456384892e5e552a27ed62b208e2b543e6887314923b04493444795b62b243118ac504d6430456384893016552c80a89c31a360b341678c4514924e5443b8f2b079a23445c089a9118a13f422e8446a1830b8c6a28ad50f9a21cc0c8c19114912f2e0118649179542c619e886497975e740118bcb1581411e604877921812f2e34e86990d3619c45e582cb208e44025e5cbcb1562302485850c18c2215fc95b801d268d3026620817d067218548728c08a1630e0416590b10ef61de48608a5f14fa614c57a50c18596162c4db95790912296a858c38105960b8cbb9804114be351457a801f14265b0a604c77b00424d2a509c33714264ada5e5cc0917962c9c570944516492f2e2c582cb12a626cc4aa8a47301601048588d4517962b0a6a2c8af0ef215fc6a250b195ba44a45824f3585665ec2604cadf162e511458a4023b08e008a1c1c8b1066e0af47bc86bf02ba3d3a011c0231571042ea508b4880475e7433882e3004643041c1810b164e2c843e68873148e28dcb6394a11649042e5558ab107064304a509773021630221c1c6b10d5e43041c18ad50082226c1ed8887100a528456987a915b10e0e86086af0d6248e444d86711e6a42c402083db110e2014a508382a16352842c5833911365dcca3893a91d2e221c3a186170f8e39c42448b02a0470f6ca064f358d621abc33894a10596226c79a8b1b164a010452f838107b601dc71190b1110e28ec0b0828712b6408c2185239913601041ed8887100a5284b1e50c1a1822aaa872c3390c2e48e2860cf9315622acc79ad77315813ab635786b11c1701046b6c3db0b9b225c3fd888680472aacbce8e0b156219c417185cd03de008c6658ead164235b45934ead8b162f2c5a08b591c862c12665c61700361dfc7ed86bf02b6054479a4bcb97965e9a011c2e319963ab43e680228b9b5e747058ab10b9a19c435786b121822acc5568ac1111e2af487282cb008229cca8383c30f4e221c4028abaa1cb3d0455b8e43155d43065588ab3155a439452a4e0b95565e7455886711c160b2c5618fb3149258cc4934e0baf3a17345588e0b239a43029c5caf506ea600a860c6710b9a0b2c55886af0d62430444b938aa1832c94581858b2a11382e44b86b10d5e382c55682cb06ea4ec458d804114be4abc1e190c0a763162c1ba82cb1c2a255c4bb8a549c170b2c59f8aef14da01041ba90c10ff6382a8e9c8a30ef64ec28e6c7790c2e3a9a2e6c5cd28562ac4bb98ab29b9b002c00682e08b9b0b8c2e68acb1592473433886af0d62225c02087fb110e0a146f18ac70ef220ba2e6c6710b9a37348e997738b16476a8e9cb27288a2b826e6c67115be511458b45cd9b9a2ac444b87ed110e474c1e182e32daa476c2c5977315c228ec2e6895b15ea28647a08924af631dec41751d385960b8c8e94dcd8596373463e579d80c62afabccd0030f762e8cbaac0790b714c862c69320aa0f0dd4a8348e78fbe239a9a8c00926a158863a49620abf71294afd55878e0a561aad8c32f2b615c6e2c6862e89ab205c26a56a58ffa1bfc9588cdd110a1ad4b52571991525c1e6878eeaac131ff444c942d910a1bfc352942d110d4b2e3a592caa1df0c5c87742258a8a0892a83c3152c11535e2fc94d6942722d4509546b8212) (ReplayFast.packedGroup 6 0x33b284ed1c3109206448078ab915622adc8e182071f262b047d48c8f1162205cb1f8779151e2b0c42f83130b164054377909d265229cca348077136a26ec6228e9d19be3464603891f11ae276477a87c11462122c16792ca991f22c43bd8c8ea3873624103501f8cfa21dc5ddcbbb1b853ee619c861a9bcb3a746c949bd8c8604043374207840e2aca113c8c30081081e11389bd30aa081caca4ccf912e31824dec2071092064411389bd2bb60e8c92d49bd840e576c4de88490322089c16b83a3001219545d981bf2f7526f610395db040e21240c8822705ae0e8c6678de50e1211544de8fb9020e0404bdd97ab03864cf401783c310da57941f58ab7007e16148e18a1f00d2370c4da8c3b158619f480f51c3956e5794996885910ae2ae4276963e937b21240c889bd044d333e4248191044e0b5caad88490322089c1d18207199e3ee431d96f8a03f0d7443c4fb985ae14741b7802f00565eac8a04ccf909206444dec3a305ae5b0cb0042079092064411389bd141a403c1034a0d85ae1c1c1228fa50f3e1fbc020810706de470c99c4207844e21240c882d72a7e28347da8fa3137a21240c8822705ae6154a9f8207141a3ee4a808fb50ce204241f58041237e0dac2a582bf06e620cc4188ab10ef2215c80f8a1f00d2333c6e14fb99f6a0b5c7b5933b21113ed608488411d225b1c3214207aa7e210411389bd1092064416b9825141a04241038fa30486190c2838fbc840f21240c8822705ae26f4c2a953f141a0424198877b0e0a3ee4a8083eb008260c4a51836b1ae215c43388fb506e620c455882072b6a01a4943420790821bb4183820700ce13a404c858b2176270c5ea901fad822d227dcc8490322089c16b89bd30aa54fc506810906626094420803d203e492c7dc9601267701a41b9933a9a33162c68c533b95624a1e6e18e9d14765d32925c1090b5e0b5c01e901f1f720c1c9b98f6b29213ee608485af00ce3ee4a35501f810202940334f3f95e205b45374a0da71a003a4dec9bd044e21240c88a0d249526f64248191044e0b5c94388410e0a1c1cb7b88bb001e3c3408489bd1a5627f479f901f1d2238747d18f6b07d5407e08482d726720c0c28380671f72190a79fc8412b6a4cec03485071b86190c4da867118765d8456149fdaf56070c1339372937b3c341988f3f10c2186c80f89bd13fa4fd2b7bc3a317664d66825800ea50f21240c8822705ae54fc9ac88490322089ca9f81bd037e4a1aa9fc849032254fc11356c78a0e4ce2a48c1090b5e0b5ca51864306b6141ca48535d8b5a143c9ae97652dee506aa9fc2d7108e4e34a9f56c383822eca334c2d70cd204247dc851d0606019ab23d3390062040428e563d8c7a0db292ec74f24b9562e02086b111111b16486927b0d89552e8df8248a75b34845af53a18ace0a7c40e46f989161be27d4c67d158536d62448fa893173a74bae48c38d620f8444446c5a8ba0102113c227151d137e3a2867d0dde162c738848b091a3a7468d89f50f761ee4bcc975521ea580c88c88e91702027c4644227844e2ab226ac1690d910b564ed8a0f103a0fdc341868105aa0a7a1fbca49141e276c1fb86cc844f2acc1138ab887ef21e41fb881c844f2adc26f8ab12b16552c424819109aa089c33e87cd25ee390c36281ea844f36d425882268d8b29cc18a82a11315089e54683150542262c4bd89db141e089c461867b0cfe1b143e88b810f721eec40c92c585aa2e8a362c2a1062a1d1440e86c5080a100c1b983c31e4a134c5d948c3862a0a844c589db25ee230c3e887cf0f721eec40c8ba3305a1b32461d2f7062a0a844c58a0f036a1bbc2c587450f72207473887bb0ac2122c5d188e511c2230c49a89c313e64b240fa90bb1702027400b48c3936646dc461498b836a162c3a28e9d126e256c3dc92c52f3207d403b93ac89ab2ac426f958b131658f426a8db58dde162c3a28b051c8658cc33d867f132e26546228c072f3236d49d09620ac7b26645579633891239224c5cab109be562c4c58ac309ab19f43e69632844f1354113867d2c674bdc0f5498b896253b40f390ef14a9137e26f8abc930b1f343dd87b905420c543a286ef13d224dc4fa87192592272cb819119086e11ac4c2898b11e2230401483cd059e0e24a9e558baa9621240c89579911e0d82877ce9d1222256c877554b89be569aa87c0412a0f0f84a2e524ba77e2f84a2e8041121b243416f8109249553b630b83bd8efe0ef2a2ec03b0d62041ca5197d3001e50362878354921b2014121890d0e0a143c3d253bf8d5e49ec286880325a32fc45db970083d71bbc2c587451ce212344ed8a4925ea07ac968937e89bf21240c884df2473228c1b051b98a1a1fbc9c69646918f0b7c7b591bf282a019a26fca8f15822acc55892391586162c40b84df166e2b9c6908a3b146a3a748dc8c3b194e374c5de8cdf08ce0f2c46344df89be2ada9d8c8730f8e3f0a26fcaad0cfa162c6908a3b146a28fc74e8d1b237230ec4ef8bbd03d61b1c26f86c8a71b1c149c64f338ef23cca91cc8490322403ec0288972cde537480748c78cfa162c6908a3b147e3a744ef90031ba6231cbe151358076041c32185291f0e1b84337836f026651ac89a8513001a092289ac50f3051403e44b98051d57599c44446db8db63626a5095a68db75284031869d0d32)))) (q (q (q (ReplayFast.packedGroup 6 0x169c16b88472236003c0848fb50d5a536402080670606358206bc13d0372081c2ff877910c648e477c833d12ce2b047d680d70ce25e1c5238a372b69035e2ff877910c648e42d3941b0bd2179c06b849b092e431c2bd85131379358671d836e92cf081c09e85ff03721de44318ef9067a48e42d3911b12ce19c435486ad1a7a003c561924b158134f6382850f2bae1fc49274c8386e6320a4b3c5a72836259c2f4413d958606e491c8d3d1ac23be409e8ac12c7a19c4bc38a4d13be4304be7563d840e169c06082d7108e48e485f86e1259a1c240cd81a51cd63ef442c885b0a5a58de41b882d050e0afa966c45708aa58fa860cab71e7b1b240b68a549a7b081c09e85a705ae06e488d938d2c7a1aa4356800f0082540469e4d61840e3be409e81b924720cccaca82d70b4e446c9c690c0827b2b0c0dc9239027a2b04aad8ab0827b2ab455881b9247204f46b086712f0e291c51b8b989ac33be40dc9239040e2b0430180210b4e179c2f493a30152190c0808f3d030603b418992cc827b3be40dc8d61156248e455b956d155a3e2c09e556d962a29b4c0d8aa715162c0c826c83d257135860dc9239040e169c88d904d0d521ab430185a7223601041218fa517364dec00780a70bd504f69668ae715ba29dc5498d61036a04f2966caaf14e62a3c5cc8d6308ce06d41c591bb1475413610386030b4e179c2f486e12746029c0549501001e190c38281012ba93be6561904d040e06e43bd92cd0bfe310c12c8ecf1146447c3388ef9156254fcbe74ef996922bbc77c9784a09b081c0dc877b259a17fc62185a704b2446c76788a31582413433886a90d5a3c8c925d7b705be042402083c305160dbc43b83731c313c8e00780ad1e4541367c385a70bd2492c00780ab2f6e3a44826828b26e54b3656181b90ef64b3410385a72ada0b5c1988259108e58dc0608e6b038206f4b238709005a115c22a809306160dcc560963f0ce25a8e4349789146958fe2d396ab0c8558de00f85a705ae211c7d0938d2c6d5546363855d2aa20102b1ec2d7271a169c7d088471f6a003ab1bc00f2f6e04247da8c950d5a334c02096018566087aab6d56d037156d63d68d00aadb2ac4103877b04b24b34560955baa7e2ab288dc2dd223554fe52a8a8f26bb5a8c69052cd914643a2944d7cf15dd3be677c8a48a23f169c2f385e92496126c9ae50bf8b4e179c2f493a3223d3be674e8ac1156229549448a8e97332b045cacd21151d06e656181b9156e2e5400e82071732018c35686a90ce2169c7d99685149a293c4ef88db157a42fc5558ef90f6e399c560847f1be22abc2ff85eb292202b4a5d8c570012287c42b92cca92313b4275852b0b0942fe59b8ae72f062a0ca948a64972b2b0c103860303722e6403186712d0a0ccc4318abd1f6629244fa8ab922f6169c7d085a72ab6272a488c333218906e65cc80630ce2081c2d381b90bfe32c4b97830d157a2b0c7d98a491222256c4fa8929156242fc4e5847f0bd602649474929959e2c2c5728a63153a0dd44bb430d8efe096619d90c483730964b2a8259040e2e640318671172a576c78696751176169cbb08a49148e27a474e8a3722aa24a47d0833110c2217c2ef956d0e86119c3778c03037206a4504800f05b60c3403485be972b22ec0f38603067634b443296750e862e54b2a490b92162b1a12ccab717320964031867115862954556816d155638b47d84929957a24a485fd49115cd24a685f8929158942fe555890b079242fa12ccb9900c619c4103860306764314bb3874310ce079c2d3953f1f42096458b8b4116b22c146f889db133206e4ada8e4884b32adc5568ab904b22ac2adac47f0bd6282413a42598f161d0cada8ad515fe3ec43778a49149a27a44ef8c03210209e412c55b58b4e2aac1e48e672ab711fc2f580a7001e06e4504553f95862adc5cacb95158a2b7c5738aeb12532b745498ef912512e565588ab9157a1f34a9f8fb11492292c52689991c9a277c5ca8a9508ce159c84084c12eee41443664b958f9a2e54557553f8f9a2b1c5488b958dde2e52a48d78314ca2a7c88b8ad0a86f09241b6535da3564ceea1b86428b0f156c3298586a65313ac22794069bdf37bc6dd4b9997325d9a947ca8f155a2adc9478a54a50f2cdc5a28df115f5496e6f88aaea497169c2f385e908a2447e8d586429733081c2d38b9905ae3e84423938d2dee003cbdb81091f6a32543568041249a34f612193732672141c3d04b99840e2e644338d3d0e0a1c1c0079653223e3e1c748511f8212325433886ad213a01041b9911ea13b3864bb04d3d9732081c2d38d3d27d642728e1c287043d42762d397ee9a7b219c9ae4b99840e2b0469e836110862e64084886b192a0dbcbcd8e90a03f17fc7c6c77f10b934f62d38d3d108d2e5623385670f721eec5ca82d49a7b0b7416f800f1a7a38925bfd63d2e29081e1038ab294672dfc43444d394663642103c207109206448e1909d05ae3e3c1cb84d307b2333c676d7ab06d1134e84e8207065a21240c882d7072e0c2c03491c31162134c5868b37169657f46e1901f188a0f0c4ec90950859134e5588ab70b164274103832d1092064416b8397061601a48e188b12c6e3e3c2698f8d06de0da43ca83c321ca33b480f8b049f1b3e34bd544d3872e3e3c5068c8f09a6070a676c6ef0e92) (ReplayFast.packedGroup 6 0x50f400f4367915e0cdca6692b6858b081c16284ad05ae0d9c146829306d22836323933886cf081c36d88af06ce12b4162826b2a1a33b41e18285051620bc3a18a0d1a0215f499c8fbd049e53fc0d48ac115863adc5578ab1180627944f68bcd1876314c51e887715665a64656858b0d224e5c9ca8ba49a031b6c10382c5095a0d9c4578ec319d928367d28a0d0c8e1c1499c920c99db081c67693390afa3cd2676c2d71c3a0da408081092f565eea256c2c50db6081ca8684ad0fe25652256c2c50db6081ca8688af1a0212b25ebc8af105d12b66768671058a00fc25683670db6081ca8688af1a8a1b5c5eb885c9a8b33b433882c5007e12b41b386db040e5434457882d17af1d0c5eb8ac115862abc5589787209629225ebc2430c8e395c5eb81091a8933b616286db040e54344578ced1a0334047614ced99da0b1401f84ad0db6081ca8694a31e6a59dc6a29594a09727a4b114f35915e51d47984ced858a0d9c01086db040e22bc763820719da00eca8688af294602cc32586e50dbe025407290b09a8b3f0c504800e99db22bc41a82af1e612056141882e858b0d9c36d82072a1a3dcc6a282c505ae3cd440a83eb2946191c325933919da450240ac065007a12b440a8a0d0c8e282499c800f20963cc279ac2070db60d9c1628f731a8a3cd42be857700824ce416b810706de192c79897ab047a36fcbdd4f3585ae22bc79a942307d64d62a11c2d7115e00f4a11814f0dd6191c3258f310c2a216c6df9141037e607aa11c2d726b350d44194f35941a191c99c883330564d6415f42c5840e1b6ca868f731a8a22bc1628f3510420fac01e814f102a1bac805864b1e62185404b983d22363eb6a35800e9e6b0b1410386db2a1a0d9c7b988af15820fac083814f1e6a1bac7d68f310c2a099412e8aad06de3e2c421879f2aa13cd636d82072a1a34062ae9422858b081c36d950d06ce3dcc6a28743058a3bc456080410fde2abc55884672c4627b462996de858b081c36d950d06ce3dcc6a2874315823cd416282bf04ca097467e8aaf1562119c3d6962514763402162c207058a3eb610388af10653cd636d82072a1a3dcc5608d45218e3eb45578ab1040e543486381070e863cc48df82c91d6e2ae455d87d72e4e162cbdc4d4586ce1b6c10388af1a8a3cd41f5803d020e516440a900b141a003c3238f312672412aa2cc2d7105a15f499c945906dd3cd610386db115e351416b83672a1a3cd26a2c3670db6081c4578d4529b155463d692baaa0b2c9458a8b03154e2a2cb908a6c9a8b1b6c6a282069e6b3cd4a1ac2bf04ba09941b44f35905e3bc47bb80409de300f4863881486cf1b6c10383670d321a7402082b30ef622bc42e86d7106d0d9e10386db115e1deca1e801f1de20acc1b383310442070479843678db63bc401d8207115e554436d8ef1040e54341598207115e1deca1e801f1e6a1fc41b382c92b1a22bc559943515710d9e01d803f051a2e7c1b88369043604041b34ef1840e1b6c457877b1de25414020542395662b045588aad15722abc547923d0912119c3a494229de3081c36d95b7040e1b6c3bd8ef105723cc2778c207078622bc41787c7158622bc5598ab115722abca1a84890e923bc2adbc107007a22bc3bd943d2a1a528c86380af102a057c42e86e9105955e61428834aaa3493479a55059e620ae47bb54d9867a217a6a2c8af0c2a217236dc2071092493c011c0231a8a1b6c547545d850e4f6e140879e82170ce4085538d91660ce4c17536d8c2a47c43c2885ca59b1edc534524f840e492e6b495a6a48b35a4aed50c7a016041ca5197d3001d402e01d803d281935a64528360840f081c06b86ab1ad2225c74297fb10b936261ec88889ad3081c06b86ab00c655e46b4820701ae1aac03195791b123f2e020890d2bb5362601e8bd307c25174ba84d69a77e576a0dcc2b5105d035e06b80c11b123e4caca40d7840e0304a5080d72a76569a06bc0c1040e035c03186ad0d52169c6c488b1191e406c6b4832d1f4201047e5884305b606e40074fcba71a287c3f882b5001e02147e59669051610c26b4d2451ad136266c480c09a7b0b7c084804100ce3584098936c81af431c06b95948373143cbb240d7a18e030410385a701ae06e469e900b223f446c007500b8d5a1aa4a8297b68373081c2d381b9223660ac00740d7a18e0304103900b218e081c2d3911b01ad431e7c880c0a0171ab4354804120160f54c00500b80820f5412197b72fed3ed60f2821e937b00f401d8107001e0d5412485292c3d035e10385a72836030406b800f03735edc08483d707aa325402040d7a59a5202060c0c100c619c40dc820701ae61544de900b0ef200845618aaf1f6a180c19990c6a1d35fa45a450c79f6629344ef8a47146e292474e8ac115624f6c23381612b6e16fa805c91115863ed67d98a4d13be291c51b8aad15822adc77cd6e902da4f6a4dec1b901ae615410380c100c61ab435486710ef62b0c7d989bd1c77327452349bd956e3ecc52689df2aa1035e10380c100c619c40dc80d711463b3c874877b2d09035e06b9685027b1dec12c40d7a0165d7c7d98baf148d03060dc813d0ef2081c2ff85a72472218c06b82d7265a0ccc42393290936125c4b3911f01822b0438486710d5a01040cd89bd06e65a8c7d649bd85ae5eec0808d6092cf)) (q (ReplayFast.packedGroup 6 0xd9c3ff8f7c8217018c01183630eda22bc204810b0012003416e8d790082041c99d85a710be21743088615133a12a439e819d06de0dc42038a0d0679042e011806306c622bc798864702160e6c15d83c100820f5c6ae8f188217018c011836308122edc1b2800f1e620f041aa8eb508a250ec08543c1915e1db4157840d1add042e01183630eda2edc031840906ca0f046b496f9115e1ce4502873d0f8e1fdc083884727ae217408586e3158202bc0af83c315862a3c9db887515620e2c5248e9d2199103636f885c88131faca478f3087835604a274367a48a018a1b1d24b00c7008c1b1923900c6210438186ff235204241b286430dc200fc2808dbe80c7008c1b1876d07820d9c004800d05ba35e426d803d0fea34dc0318d530e7207640ca819d2aba00841f580b31f1e22c441a8413081a1024432836f12ea186a26dc63b00460d8c3b683671af20b74006923907820f0c20d83d7020e136c2d38db11da612a47358ef126720e7c2bd82bf1d5a1cdc4184ead86e61cec3e38eac9de30b74004836f032e3bbeb0597ba9cd7002419881bd1cd53b4e16e876d0e721cf43e3819d06de0dcc756d60d10ea395eba78a469b630d9c1e0836324720b74011876d08360f5c083863b07863e1c1b7819d0e761f1cb0688751b62291a680c02d1f0918ee1b3836300461fac7e1436780460d8c3b68bb706ce1fd410387390c86128cb58436786c648e41e080230eda106c1eb8159020e0d9c1e184db0c860b2416f800f08a21ce463787c71562583443a9727148e162c9044367a472008c3b68bdb0046106c1eb836686c7008c1b1803f0c76210438087030dfe003c08486430a523404712c6e11b7f19bc124813526e534061b1803f007a0f047c883ea8e675784534463b86c61ccc31d802319e3576c28687ff17e118ee39982dd108e18ec16e865317660e9c11cc23906dd1cce1e0873306c52e6601f94b08e672edcae888472c5a003a1b1c02306c6210437f8d0106cb04248bc8dbe86c70f04aa183632bb6008c5cc87730eea0d9416e800d00120d8c1228cf10b4e3b4c083836f2cda1ccc0d38267307e0722678c2dd0046136c7784b9987820d9416e83630046106c1eb84db2bb6008c20d810707ae0b741e1824506de1e8c28393392cda1f1c5618875148e18e651b8b991559136eb7c913486cb0d8caed8bb70782136c08483652fed136e1b183c10c8614a4287866f2cae04cc7d64367820e402c00785af06cd106e5028cd317e61cea1b3d6f90c863e1c294850f0cde003c09982df1ac251aa1b1c0231cae008c1e0836305ba57ac31c976686c757445da95d10836211c1b1864306ce003c2288cf105260a3c3a0441b801e16b442383630c8638942288f348783008c26d876d2472528c1e085a7235234dcbf28fbd21610f0626d92392946008c3b691a9078200f401f87f500c6354c39c84a30a92003c16e81d91d5a1db4a1a8eee878348e4a5180230eda0f044588fbd05ba35e4020810706d6217c19c841b29553ef645892392946008c3b68fbd0dc226f402090c7856a1fdc41743c1a472528c011876d2162003416e8d790082041c8df836b06e2065c0ce873d095204d41e08e6b06662f460578bd09cd73ccc73550b1a472528c011876d1f7a003c2d690b108a20d5432187f702021cec33782830a5a20c2858d2390dc2008c3b6873d0e72003c3fb8b9f0b5a092408396f91f0e0db2509cb3914262d325c2c4a3170934068d4802299233e44aed472d914e32422c3cf25001d136e01184db10861c04381800f0212528c8df8bb289b73404011803f007a136c3b98d530ffe5d9a26dcd0100463dd4aed8023007e00f43298bb308fa584442382dd05be2ec426d84a30e5a161a825cb17160a2aa454692b914dd340668095db00463ef686397dc9e6b1cf439c829110213bc6bbe8fc29da712a4bbe976a9a03008c6808e578dfe194c6df91a89a8b1264a5b4d01947a5d9a678c811246533b63e58b0e988343c45a04c118de23b4a604c73b03ba0674bf94c018e825dac0ce97f096ff2ba47c592ba947b194c1d38bb3047a2dfa509ce4915f9281639e8b9f0e7126762548bef001d0d7e228800e840f154c2a7873880c71cec2ab873c8047081c011869b00c6226490883e107be2efc10380230d36018c6b48899110a4844b458be0855b0ccc600410b915e1deca1e4023840e008c34b806302161a5c2d385fb0bd2513c45794d110ba21849d1877b1e62190c15690bf01a61bac2bb882b26f60d7c423410b840e008c34b924b00c5008e10388490216008a3f7d2cd14d91b960a786ea8217081c0858611249e1de460846dba49a55e41f543679c4a003a162c2df19e1042e10388490046081c36d82c502160b5c7c78397065a0c2c372801f0f2a0dbcbd5877b06cd1b96620938d0ef60082085c2c50db6081ca8686e507ae0f5425680211582042c0208ab1133a1fbc509499d9ac62b0c4ce8a0515751b9636d82072a1a0b1451e803b181212b4a828ab10dca1f1c3f88d63133b3adc557899d2c4627946038d0d15651b9636d82c5147a081c45786e4940b1f5c4ce46e5856a59442be86e5140928f636d82072a1a28f45608f731de201043f78fd0947b1b6c103950d058a12b4010810b1ee6528c0578f190082284e2bb96451e61042eb82869d021512b6457877b1426) (ReplayFast.packedGroup 6 0x223cad34ccb95d61edc5774c918c1632c2608ce210d9923ce244856711e5089e1138c098c9e569a600d1130f41089e80782271a461a6ca9787ed110e59bc5098ec91811089e113966f2c4d2f8e30791f091070cc461c422797c6089c40794dd1109089e1138e852125089e5f1822717c6284c2d08c091802333cac583e3110605543218e69267530065098be318121f1c327952f1d6e358c5608c0118f930265f388870d620f8a5f1c6452c4e54bc5f185cc980328ecb148ab897c71934bcf4bdfaf8a2b425ebc60b1f192ed63578cda9427226c5098bb520460104357940e976b193c5da95da977f1d446da4bb59426226cb378e0a9427226c358930a941b200498a4a01914a21724ced565143d1b6e2d6850f285d18fe40087a48a13190c0948508812f008c03180970d620f84461863bab76223c44b95da881b041c1f0803b081a0b5c7c386e1286d025e0318097112e60145df45e1801a010425488091f8d101e1998a1a812f018c04b86af0046101c44785018082136e1ef951e880f018c04b86af1f95042e404800f09323e6204bc06300460e0c04b810b0081025e0118097080e46a404b84070046018c1c1804100c6008c4038bb7001e2e14754941a880f008c0318383001216bc08480410c86201c28685011d5238921c1c3df2929042e4038ea919e1040640384a30e71025e031802311321a6c9088cdb17bd018e0118063012e1c0438186ff0202041c0ae847c8203008c1c1876d012e1c0c4208063080e04044588c8f1842217c42e83392352042c35485e11a79042e35f8fa30c36077ca784101880e0e0c91c80230eda025c37f87031086210403191a90212042c01f87f71f4635847c384db0e7e334c08044db8bca177c033830310c5101e01183830eda018c4578407218e3dca203c02300c60e0c3b68367115e1a6436d840700820b141408d6e880f008c8d480968707008c04b86ff2ecd042e1f5840c82030a24162409780c6008c08080970eda22c4085869d0d5a0e0c4228ccd10be3dac19c841907363cb430d438380c6042c34e8023012e1db408086ad07060574083803b080e1facbe99234880f008c0808097021600ec031869d0d5a041c0ae876d0706101c9f5847d8076003c16f840c880f22c43b6800d03be1cf424c8ccd1f72217a085c02300c6025c3b68409021635e4020410b8202008c04b876d1162018c2048a0502161afc252841b09b618fc007410b8812431cbf5409780c6101c083815d02165f4c5db8063080e0574083810b2fa6008c04b8773108e0b7c007850f08fa1cc43ce409780c6101c356810102163e4434e803d0ce2025c4ce847f095211443ce87c70c75267603184070d3a1ab404b810102ba041c08597d300463e440ad86710e721f1c558847d001e0b7c0338f6b00d20dcc5008975164e2d045ac899d160928065ab8b2516062cfc4cecd151b8511f6287979708b1025e03184070d5a04040ae810702165f4c0118f9117161a740ad867108fa003c16f80671ed62804034813106e6141c04b879d199635c429687c7299611fc4ce8975162e3464593499d962a346459249759c3221ca31dcab12caa18ec5ab8b03167e392467b8df08c7721cc5248d1b0f6e267223ec10b0a1e018c2038023020205747c8879d0f8e041c5c586ad0ce2428c55e8ac310e6292474e87b72a05101e01197df02173244080c0630ce2008c085876d2472102408082dd1af20104083815d1ed65f4c60483730f8e583472b88728203008c031810b0eda102491c8bb72df211f43f5948f2baa0404203863b1b65231e55996350ba1101e20d8407008111f6011810b176e5be491c806308fa00ec34e86e11f0e0924900447d8eda102420d847d001e010431fc363058911f63b684090016010423e87f705062f5a204c5550ab21ce2085c0630046042cae88409001a0b74af58f1d0c7e231c01d815d2fa6204460491e518011026ae88bb50046102408580630ce25be44ba803b0d3a1ab40ae8a3d1022284c91987430eea1dcc23f8a0d162e30445a94a138812018c08589750d5a1a7401195d1001e19c479a847f0932283459390e716822d647208b04941b3ebc52489991a3626743d38a13161d267659096310ba125d601180632ba2003c02086490d7e57ec432c63717c62eca204c10b00c6008c20488450b5a169c31f8865118e00ec0ae83712fa6067440891e6918f010411f837108360a4c3b984a91f8d21965db840980465f9401196f90216018c20495db25660104083863b001e143c3ce80650e62282223ec6bf2b022812204c4090216018c01195db08fa1afc502841b2f6e560223ed5db08125be4031810702ba18ec007850f1f0e1e741b587c7004622ec42e885f0d5a19c4558847d08fe126430d833b1aca393c2c585d11386346c6228a490b6e21cc0f0447d804611f4a5b463b82b60574463447d8d5a28242978ab108fa332c55e87b7167e5ef455344db8d7e55dc502440daa960dc2204c0230216018c34e841b2fd6576c203c80104861e941628f6c85070a1c141873a86cf1b5c36c885c86c70a24146873a8217018c011803f2fce15542ac87390eea042c9eb8846821700fc01e8845176e18fc9c740638046018c08583630dfe210420383652351042e031802302160d9c203c76d115e1fd494843c199da2c421b3c0230216))) (q (q (ReplayFast.packedGroup 6 0x29acb7992752295479e8638642a3cb1dbc10751c39fd2213a8e0c7f30ede1cfa8d0c501157d45e61ef9822a2d3227c15a820f105d450607392eb00360cfa89ac761150d44764258a2b13ee447467293f4a23b33945a44e219c422232888d763151d43c6b978b65151e2aac9b78ac0a19b0b6c18550c78a9e114499d4f83866a3e0a858c3df1b95416628f86c6a0631ddc0ed810b0e061cea765c6f116a124ae24c84588f271bb442345098eb22a8a20ec78326550e0620e84232695098e55b8a552ffa2ab2080c227157e19147058101044e30243f6820f0702142401e94e90c9a253c2c0883104ba09941318b9b0f2514261c08c091256382c3f68f8529d2431c4a785a1007e1434284800f0f42344c04392df288d0e067058c090fda3e144468e0b18121fb40808227041e24ac1c08747206200f47c2863307865b241ee814f02aa0564a749059129e0084007833f1d96020c07143819c1630243f68101044e083c4959031007a3e143198a9f15a20e0488e8a8320b205544465031a062302449590b10e8e212c5128a37218e59bc44f97aca18f30240808227041e010470587ed1f0a2234142864d0c6d42c68188c091256040457d8a9f15a21d7c88850598b42190ca7484611d5940c67058f85181218cc560492b9c163e144954d3d921a34f4327950ea01f3c7c44283dd117d041608286429a7b200c2868bf11a793f2e2b3977724ba1bbcae187b90e4609bc8d04fbdac422c6a0dcc20f03713ee644a8d7c9f0b1ac435780411c1620147c24fad907a0d427d1c7a104ba20c27c2d4e90c6a3f827bec1c104353db6425884f0e8e614279ac2b90382088278cc84b1c1b1d1c55c47db8aba368a1e3c3c72f5a28ec65a884b109e61443a98add06322a521e3cb49167e2c945818b5115de2a9c56c86f70ea635242448a25145628bc4fb88db1c1a1ca43ed83c69da72b04be78b65109e289451b8d212871395e3a38e0c9bff059414f47d9811a0c421e3c7d9078d06e63fd889f037131d616e8041047e2f841b447939c0e003a1c0ca9f07022d22080c1011c165a946ff889f0dfe2f6c44e86ab0c6656ec72b96c907861ff411394e90c9a16043cf894f2cae09740078041106231d40a787430ee20cfca2d96cb1d962d6c5448ad70f262a92765c84b144a28bc51b88db2dd25eb459f8ad915de452c5534dff8202382c35586451bfd395e3fe86ff0d560e0c7be93d29c17193caca4a29820a4cea080c6450201105666992d4820310543fe86ff020228a4add96c91bfe2f6c25492d50e720a3c3b8879f29d208ec0ef4dff8ffa2214add86ff044e193c7be8eb51d9622fa514ca29082918fe3fe86ff0c7e143c25488c39bfe4b5231fc6ff0c7e3a3414592b0882b191420a4501aa66213a20aced30c9e10546b28f811c163e6220ac64f1c16193ca748ed3118604042d08885082a227c2808d27911a38946938701083536d67f48c589a4f22341f18e25051e12a439f4501807a395a20ac88d110a089c2d08eb5117e0f742058411082a14040208d271b6a50bc0078703040d36d60048a211b69349e693820710865c2478c4d278b4250bc6938f199ff24064ac88a3b196a3bc64258edf8ebe2aba0fcc2b7085207e41344ed39186040411396270c9e1fcc442889f0e863af4b0b4eb590125254710c88507b622fa461d6270fe61a6c35886af1186589c32782270d361abc358867102021d0ca74824f008209ac5e18e2110962c045918b3d16b62bb463e8a3f13be1f0436486c705da05ac82c4e21944a28b451b89df22aa31f459f8b2515de1b2436382ed02d6158e2b190589787227c9834b859012076c39d8e210e7d040608086ff0ffa24345e28f7d2cce56ea080d627020239d4aca4b75810e39a2280c701170a0102080c1012c4e168435786b10bc253a431a850100820f7c5ba800e8a031fcc3808bc3178a08d4157829500ca1cd422c41018a020e0cb1387f3111a0f84020810100821684a7497e5001e042432185470a9e1cfc0ef8ead857220c2080c701020139f60b98e7c8a031abc358869b0a021fcc461c8c30081284e3af876114f1230ea74864d055e18de2c088308a0314041ec94e90c9a18dcb0f82351789140632782270d5e1ac434d88bf0a01089e461860b044e1dcc42e888f2a5e569a461c2270b42230c3558bf52a72129c2528a130a261ff45e095bb00c2003c1f397348a275304289933b005a50a2509c2270d5654e425284a70b425f947568365001d230e1138a130b42230c7568eb50ffa1bfcadd8e252d9212a496a87392c860a3c9194eb59186089c514c7fd0dfe28a2756c2270b422f0488d890d05be34f40078bc52819382e3f995da9187089c50988c32c4e225c3b687f31c163a9a735c1db0e7d382e5da8885110e1ac41f1828f1c16106a461c2272c4e225cb3787f3118639aa742c16b07fd39ae76f80409cd30b5cb5e839f04be0dba72bc88d02aa4cec3218e4f88a23e62720c4a90e7138964038d569c431c042544e19912e40c2705c73f0e024fba6dfc7f317cd36d612696829b672bbc5458ad922d22a9a6d8c16d14ad35be8e094909ad30c545284d6588923e0269ec5a10d5e200c2868f7d0c861c14b584d15801600341708f9e99ef01045cf91c299e347a41f18cd3280933b604185c896e3183c1998b7100ca218a113c227112e) (ReplayFast.packedGroup 6 0x42e55f80670dfe2014085884b0e8628341b1873b23861e940ee96dc82172fe43558ab3016f019c5118d170dfe2014338894508fe230a033c08300ce02dc011889b260d02de03386ab0106042c05b8191044e06e47fc40b78216019c0dc86ab016e2c7c0338b21198a561205bc10b00ce06e4085806707de09ac3388123078e02dc59d8b4d16ae2d1437b8b630b16212c5128a2b144628b465a8c4513ee345c4ef8ef51b86309485d82df0d9102de1f795a316722d0c5b78a25144628b46228d1713be370c85d89450d9202dc246813b1fe90f1e6628066844f0f6c432412381062c3c5888cc51e91042e03393091786576a03ecd3d1095019e04197670ff6019c01185cd112e1db476340678d562acc03386ab010601f40c8867102162ac40918f18825b2adc56090471555048e5128a23145a32d41138a371a2e277c87490bb091a311451b826b02462b046e986c910d241640968ef51b860b7e09d80b706fd04b613c82ed0259048e8558b3e8217019c355808300fa0644bb3882716ca213c55d80830ce25d9c3fd86ab00ce083c03e81911122209c085858b144628b44ef81230dee3fbc54e8e15159d048e5128a9f15a20b2cbe6410b96162b7c54b8d49145a03864ef8fee80fb0384b0b80e10d565c9c041976701c20f7c08584b10d56019c10788170d6219c403e82d702460b7c427884b062653f415985010166006c9208f3504420a240eb964706d200b418391d685bf56341358a23145a345c4ef894515821eb459c8ae904f21f043e1980e825b0e345d2407d825a020c3389767102e019c070807d021612c41358a25144628b46228d1713be251485d8ab71ba61b1c36490590a6a15ac09d8b8c80fb2c2c587962f15be2c3454b8b1507160c646a48a25144628bc65a87b50f66256468b88db1dea233c47688e51206254403e891f0ba20b3c166848b118101f641e85971b560bbc17881ab00fa05b49e441838dee411a085d7670216209c03386ab04d619c45fc8183167a2c8c5768b4716022d6cc0589c31a3628dc4ed886905da0e349894183aece042c41380670d5609ac3388183163a2c6c5708af5164a1d4c4258a25145a28dc4ef88690d920e340b2931283072fe408580832ece209c35580670ce2162c0c18f18858b1d7c57d41839446345cc0687ad2e61042e35580670106042c0c883c72ece019c10787fb112220bc14292ae825b2d94427410b81c2585c76980e187be2192033c0830d565d9c33880e1104e019c8f28d790216048cac682e3025a2d3c59e8b2315da2d6c56b86f1208d04b617187fb030604b2113ca25144628dc68b8945175504b6096847f1f7e1bb45608c7d147632d44258761150229dcb2e904714e9060e261847f025b5c9c4a28c9d1385048e3fd83df02120b1470e82811e0a4ce2033d76701c2209c35786ab170a019cb0b8a131d79019e04186ab0d5e5d9c5c283df255e56340338b4f15fa284c7254067aece0f7c95786ab2a26020c35580e10d5e5d9c5c283df255e563435885e10ff6048c09696151426019a096d68f044e2812091c0830d560384357976707be4abcac686b10bc21fec3a180652c2e019e2c582d7176e19c44258a231a2e42ec4a2809908fe048c084806700d24af4233956282472edc8d4800f0e821164144864106e10386bb386ab010603848f28d790216048c0c1812d2e5e2aac16f8aed15d22b847f486f129ed0b7e56982df169e2a8481c8a8485bf1bc416f4ad396462a6481c8a7c85bf162c4d98db5157d060e3fd82b303b6130c0c1821b052b133c41841838ff63cec14a8881105d048e04183df02120b7c9578f871ac1038604186ab2ece1ac43578b850246020c0968ad30d565cbc19f818316fe5b2c37880e1181253dc55f4c09a7162a620c1c0210d56020c30c86b1269604bc0c14ad395ae2b4c56396950de2351a096cb1315be2b2454b903914f5048e1ef92af067e048c5bf87ad2a09048e01086192696060c091812b025a555c604836a970b1dc45c24e0b8eba29ca6eec88f158134f63ac8abc981301847cd4bf981062ac204fc26b157a51e44258a231a2e289462287a7161e2c7c5a18fe70b16251485d87bb091a400c24588e5174a027c8db88c089871ddc7354479ac0a2c42113c44f08f104065858dc31635020e3228c091c161fb4080822723ca53a4041889f2495020ea748c091c161fb44a78e9b1f0a19342d080830986003c85e82db010e019c058c1591119020ea748c091c161fb44a78e9b01623e1411381010c9e34f4261800f157e22340a794310106483428040838c1a020c8a044c39c16089c0808c0923ca02c43f694e9008215d42868fa287731bfc6a940b19f0a089c0808c0923ca382c32687ed0c9e168401d890d27fa493c32894e903065d2474d8d29046e0abcbe486ed108618f4418800f111a0f0c26183b9010e019c05896f527962fe422d8ac106262afc42794fd144a279c51b87190352377470343b9877209a40d490f10389130e2f985e70bd2130c8f750f1a1e218340418f6f062648344278aa515ae450c5ad520d944a28dc5608a8f1c462aaa878d20d016214040338a2500d22564878524f807600fcadd86ff0835492e15d882ea48b002c51440db885e036c2155239a9fa213291ac2b904d148462ba882c945328a4020520d967a2a9456b8b5b15da)) (q (ReplayFast.packedGroup 6 0xf0c662809f07c65b2455e8759109628bc46d8a25188a2aac55b8aad0b1604dc10284a912d21ddc5b4420580ce1b6c662809f02120f8c37f96c907864b5410286db02122aac37f8067198a18cc82b86198d8a2a3a102c14f01061ddc10181d9040a1864b2f8e3f2eb925a63ac884b0b16288c68b847f095225142ea87770cf629cc3208969121202840228c5a8d8b3d6c97d43619eb6190a084c3610db6019c36288030a1a3acc5f88bb717b6190c421810923711b165f083610d8a1b6a51ec80314790d861b086da947b14345d9823d0f410d8604f8067171a200c5f080412016041cbe98361001e21ac7488a3c971b019c04f8b8d111a010428692d09abf261c0ca81e49a4f1bc43ac922299e31fcc44f8884993b223444487f3117d324e6db8b3698131c0c50f46dbab2a331436d4bc5912a324a5e1d21d28a52dfe00d956a904f097c12446db957e2aec559917b0db62fe45bf8ab9157a1bdc4138b652e5e53da5bfd17b228e2af2246c48d16fd2e361f0888c970f48741bb4b7f8cf625125a6c16d14b5285e23392bc921b243489a8b54921b1d743ac8a888db7019c289ce752ecd11863d38afc877707745aa820f8ebe2bfa0eec7590eb62c020c8cb871615027e0338083013e008ca4a83bb0106027c011880900ce3aa45f395da8217002cb75409f957e042c402809f15663c7c1dd8ab91b6e289451b8067041e064408581dd27fa027c5598513145a277c033880527fa3c7c1dd80fd158a2b3c14285a7007600fcbe496b310621b6c230855d1abe1b3c0538db087771bfcb2b41dd80ce042c40281911c41042e0c8820f00ce07749fe810b0775230e51b8aab0a274bcc56043bb9572359c6db410b80ce027c1078191156607743fd8f1f051e4ff401f85a70076042c2898c33093e3b7c75e41ddabb606460338191157a2d34033803f041e0644bb38cc5100a230c5b181dd1e3e0f0c1428bf90516020c48686db142e5acca0e850707762dfc5c2c06701fa2adc5568b8516ca2e345b44b85909628b448985a7170a180452a8969222e29cc5478b8da38e605c5d94b858bd213bc04c80a70022423c52a4b7f81064decbe38621014e30ca486c80512192d361078aaa95a70eeca0e86ab28fa139250bc8052cae223236dc03b0db6003a486c03b007e5cd2461c06703225d9c40294950dfe504a432ce4915b9111e7248a9487072b245678e49158d064673a8190841f027c1ef820f0ff63c7c559420f957a083c486977e841f019c1c18191121a5d9a0eecab3013f2afc107806703ba027c22393fd0e3b2ae45608747155a212c357ca25146e18fe49c8aaa888f027cad341dd80ce0f7c0ee87fb11190d8e4258a25188a4b020eec09f121a083c1b181dd27f10d8e04f820f121a2fe41b18447121a2aea223c84b144a28dc9fc8c450b160d14ad18b57142e21a46e1921705ca1ecca7c4363813e019c1ef83ef2ae5083e04f85cb0076019ca4a8eb5070620241ed828f050a0d8c6b3820f2c2d0d8ea4a828f007e1bfc9278d4d0c7d083e425884f0a021d0c1898d2724822daa04fc36300ce064404f8cc5155906463fd820f088d027e55e826b0106172c1b18bf9013e019c07e819116c65d9c4028ab71572162c4258a25188a28bc46d8a2b1a720fbc01d86af0cfe19ec55590032c662abc44683c30bc20c4c191953314e6006c67846af84d6020c2e5836317f2064455b858b1096288c68b8a25188a28b44ef85d104f2123480182ed26fd17862f08b80813f2afc5fc83df121a162c1b1808304d62d8c75b884b144a28ac5118c4513ee345c38e828d267a027c3578c2510ca162c59c8b4d154219fcbcc8b8090cb3adc4258a2b13ee2894622858b1446345c3578c2510ca2af433f858b109628946228b812f322a3a432c7a716751abe5a187af0d5d1c761ef86b180ce2232357cb43166e2a7c33f867b0f623f9c5d2409f8b96027a223c8911d8e111a355d41d2b31111e3fd889111150d8e9848aad1012019ca4a828f00760e0c0858bf9051639d455b8363088e2d5478090108c83162c5128a2f188a236c80185e0888f19ec33f858b07864c2413584470b5e2af45558b810eb2212c5128a2f188a236c80185e116ca0b6c5e0917a8bc348641bbc29f17460ddc1fe4447807e172c404858b078609ac01d91a9001e106c2f087432062212c5128a2f188a236c555907b1702400c90b83c786ee2e8a085c00b0e02042c3a0436397f2019ca4a828f1cea2afc55e87591096288c68b894508fe4b548bd410b8b5a1144a1740b7854249ca033cbc50d562acc1b180830ce2019c48680b70046042c2e692b111362fe4a158aad157a020c01182df156e24e451d8a3f1d3a346c4ef8dd31be21b1c22d8aaf0aba40cca65436380ce02dc04180230216377495842df8dfe1dd4506410b8106008c37f88050d621abc355828f0516106c96a87a50ee650fa05bc6ab15662fe403380b7021633144028671156e45a41f7826b158252fc096ca25144628b465a8c451a2e277c77a8dc3128a42ec36386c90a6a0b7a05bcabf0d562acc03386ff100a02dc425874302470d8c3cf40b7816e2fe2085c0830d56042c091867100ce24340c88ab115662ab45558ab9078e089c425884f0e3a0c640964227844e28921e3c9451386089e51b81b883bb1d3455e41b992722b02091c44700cd) (q (ReplayFast.packedGroup 6 0xd067e8834086cb29dc1938a5886c357747b0434182122b02113c809110904263248026813f5b54548408382e60d02033c36503bd009e01380670106008c1b087fd110a226c37f95bb0212025c04f9431044e169c2f4838310aa1cea113c083004e025c01183610ffa042437f82270ee61cec1c1c6e1209e1e7a113c083004e019c01183610ffa025cadd96c90dfe027c11384a925aa1ce49198365833a1e7a1b0c083004e008c08480671b7e576a113c083012e008c5da889b1c4908163ba8dc4839f02bc5e8812f02bd06e622884a88213020c013806700463aa43fe8512804f009c55f4105820e4cea013c0670212009c0e794c51e3e041404181b90a1a18620e7c027277e06e6082959482272b9c57d925f150504160138109013e041464a927b147a33148ec410580ce009c5ee9766804f04240e780830b4e0414033941b013e0104a83820502260f7411381b906c2009c78f87c716c650844258a25146e447423f95b32986107400785070cde04d409996072e950d8604186212f8d06e6a8385a7010602a42238c332dae12aa089c205039e019c04f81090b4e010408295070bc25b240ac8c3308fe12ac2238ab90a0228ac4fb81130f8e1fb45b18ce48227020c08281090b4e019c04f8041039e17840aa86430a0e19bc08995072d9208140ac8c330956111ca998501157212c423f900f102e06e41b08747070506e608480670b4e027c02081cf020a17840ac95072d92081461984ab088e54cc2808a25146e28bc46d83c3156e06e485c8aee86c328b45128a372dd2277c5678ac515b23be40d98ec50f86151413e9212840b073c033809f0212169c02081052a0e56ec37f96c907ba4bec1b0410580ce042404f8041039e04141b28159186611fc3198b63040a1f1c20642058212019c2d3809f008204140ac81cf040a5b241b28c330956111c1ee80830a0228ac4fb863316c62ecc127847f078604dc2e5886f0c462fe42c392fb0dda1314391863e898b019c0e78633157a042403385a7013e010408281590bd2073c10296c906ca30cc255844707ba020c28081370c6654cc5d9894f001e2fe40aa862310de172c1e1847f049e161c97d8aab0c7e1bb451589f716c61ca455b827d0c861e6c51788db098a132c32987cf170a2e0414b8aad14aa06cc5c3463f86ca2ae22c3d5330a0228b451788db13be28944ac8b632e5e57dcb1c840d12521f3c3e88aab11a2275434a86c710362f0c7ea90b7152504161b281cf00ce18cc5b1808302123c7c662809f040a01042c394c318de143c04c80a9020a59945168913251e2ac22c3c365039e019c3198b6302123c7c3e3847f081904162d392fb1f421e5c082800e888f02a490a440d9d122ae21c1ce8915a10d96033809f0212073c10286330b4e010404195bb0dfe5a941e196c907ba05646198bb310d611fc24f92fb16ca213c5128a2b145e25644b28d3911b62ac41b2840d0706111c9a28aa2888f213c51788db144a25645158d3912ca4d14223440d95ca21945754383a68a2a721b2c38315a9073e0848067013e169c020840d1e3e22242c3880f104a227c0e780fd06ca020c31f94c318de179cb3f809901521884a99850109d228945168011146e244cb7480c7251231f40b68b3e8c7f019c084809f0082103478f85870f8e11fc55c8eb70e8e38d22c3c0670212027c020840d06ca3274abd95da881b169c0ac815523ce30ca1b2c06725065d9a102cbb3047a0e949b98b9b2cce161a0e7c1090b4e027c03380832cce3c7c44481cf040a203c44f8041020e1034006933a840b0424033809f0b4e0d94b338083193a0104083933b001a1b844de41cf80ce027c08492830082041c2d38643218e31bc05480990106327c5e28501145a244cc0a87a72725042655f81090db6073c102927b0a1a200c04186198dc2529a2f0c88d24b22222102c1cf0212081438e9471040a073c03386db02121c741139153039e2b02113c89f215d08160e781090db6027c03395bb0ffa1bfc020888507ba5b24a18814f117e0814802873b09522ab41b08aab044e213c280831316d207641b1cd8b1e710d865b2884f1186289214fc63f1559081637f87fd0ede1dc4254879f25aa07ce0ce81de839f019c36d8109039e200c6628d56839f2acc66286db00ce18cc0f987fd16c6027c0848bf91096288c68b8a2b13ee03f43e38aad156e2ae455e8aab00821234b1093ab026e1bbc55781cb0e4611fc10283c5039e29cc14f831316fe54ca14fca2f11b61eec2c58a25188a400c3778a2b13ee1be45118d17091a190490c91fd11f2370a102c0670db6162c1028ab7109628946229003026e2af451788db170223d4478892f06c60d84191829e86c3020c53981d315a6061c0078bb702090a7e15084050f7605ac5d142059caa28220f9c1090db6019c35896c917f20814257810900ce03f42c586db198a027c1f191d906c204dc1e1863301062d8c4258a251456288c5178c4511ae34e468b88db155a2adc55c8abd15561234b199003155e2b4c3558b6914e600442f082a1039e07ca102c6db0dfe2fe42c580670d62331404f810907c65b241e18633155a2adc55e8aab0eb2212c5128a23145e311468b88db2006081439d873908fe251433d829f16ca2da40ec8e3e853f04dc90c829f0b3a1862102cbf90db6019c31981090d62) (ReplayFast.packedGroup 6 0x116c3bf80a501520d543be874301a20cd400d8f6f00d2022406a846d2d26061c0de9589008203f478695d908f622dc216884b072e4af4b4f8d3b144620e42c6858f14762ccc59795bf227903f635995692bb502ce068833501fa4f2c04694e702e61724059852f137903f605282ff0efe0d543be874301a2026419a801b01fa4d2c059816102fa032c16d8d55095f59d42578b0716262c244e09280895f59d42578b31164619cc46e9280895f212c5118d1716ca546c4258a2d13be2894622922d08fe374c78b86ce86ab009c00c40fd85fe1dfcae9877d0e8602940688099066a006c01e803b02b205cc0ad8f6f00d2022406a802f0b5a11fc9bc84af08a203f47758f0d2bb248b4ac140fd801a2ac407e8355193e199207ec74301fa19942a683ad0b7210b44da8c45112a30ec5128fe3295a3ebc4b4c84b16b916b60ac80d50b5a5a4c494c46d125116b60ac80d50b5a24a629684e690cb15342dc45ad801a35c22a6c58d0b162c6223dc5791ae2139a209c1bd05b20eb4af442ff814a034400d82ff007a02a40b993cb08260034a04441381a20cd417f81731ede022405480a5003600f49a387bf038214b401842ff814a034404c833500360bfc7b7892902fa05e4658847b0082126c7ed85570a9202cc277800905b635543df81e50382087c01882bd084e104c239888b147911ee0688929014a0cd400d82b1130e087c0de8865014e5c7a17fc0a501a20cd400d808d01020224065847b2d260bfc2758497016511ee00681bd1a7e0104059849b280d0bfeb49846d17f600c415b8968814b034419a801b0eee27540528041093a24a4276808d010215349948cd9016502963bb83350036514406880a502b205cc0078f6f0932022427684eb0a5603565fd95250061034619a801b0c2e184c30082ff0eee5144068803d16fe0dcc1d68bfb0a5e16b2068c01b066a0bfc3bb89d51412034406a86010c1a184c30b8041093a2b4c5fd847b062207dc39e88432b9d11ee5fd877713aa010424e80b300160b6c6aa847b086613a42ba88b695a70bfc3bb801b0a5e2b4a4eac1db0562087a2d6c099014a003c8d484992b8e13a42d6857b13a92dfe06882ff0eee0cd400d945101aa0c444a78041014a056400791a9085212640fb873c95a71274522c56f09d1282617f87770c020344309861701320cd40138a090622261c1b983ad057a27564ea8b7f16ae43e45ad4a098c020bfc3bb8335003651443068613148a0dcc1d68bfb15a60ac40fb8a0895a7009c3bb8099043e076c56983dd02b655ecadd901916ff21a451d8d1b0f6e2d965978b3b25022c82569c0270082556424e856f077213a422d8831203221a47868a3b1d3a5722522c2ff0eee034419a801b28a20354300894f141207dc5228428941353bc02080a5001e46a498842ff85fe0cd430980d10c1a180406a8a0915a51b6e5a48b5b162a2c9459f8b331b6e19cc36d4ad3804e2b4c44a866495a710b4522c3dd219a02ca504c2ff004e0cd406a86010c26185c04c8373075a291450482bd113e356c9208d0907ba334a504cb631411291601387430efa2826b2689d5944a288c51b8d1710d22c9459f928116650bfe19a80d10c02183430986170132291417f831106e60eb45b196752bb2212c5128a23146e345c43493f085ff0cd404c86170c2603443068601148a2b4c5048a3d17f6355416d80b302b239f410482ff13a92b4e4218d551479291606a80d1066a006c15e877d2482261c0ca896917f628242bd8de1001e1c2438e9501106128260de86010c1a03443098617013228240078ad308da291451e4ad3837a2824007860101a20cd400d83ad1aaa211405981591cfa082417f95c6948b006c3be857b05fe13a2504c6010c1a0344309861701320cd400d82db1aaa28f43be857b05fe282251ecb632b063c34b3a95d90b16212c5118d170ba659e49f84a098a5e13a24eac6012ba606f40e0861701a203543068613066a006c5fd894f12d20af45b186ab13aa13a422d847b001602cc01e8159102610b445b9717193e55224eac6010c26161401e80b3137b0b6cae749699f6a253e01f803b0562087c669842892530cd400d8f6f09da13ac0bc852b117f2fecad7803085ff0cd400d82ff014e126c24b80a9001e350402042ff866a006c17f821f130e0654432c1e5007e00ec43242ff88fe026419a82bd05620bfc21084272c0e51947b78b63117e184c42282db05ae3e6c0078451092a53044098fe31a2623e6ad581e085ff026419a801b1b8a22fc16d82d90f7e02cc17f815902e610b245fc2bd066a35545b195d92b0648b47869619083e4f2a432c4af1053002c059481b8ffe576a38ec0a50dc305cc79c43c585320f14891406b863e0b3c03546db944a288c5168c451a2e277c6e992a50d8e116c94946c58a9a156437546b18b461694007469b811e0ccc307913a8d2b0afc140828506d119ee4dd8c451a7227642608641a0a21b3a31fc3ad18c918ce45297068c3356b42f445e1adf25f94ab34587972216ea2a2c38b0542494c1fe451390fa21fc0af44c58c9e19645668677159d033606685ec883b009c5614383957a0e0c3ac90108707009c33883418f4e07865a9907d169d04260f08b16804f0d041c18109004e1a6c4148abc881b29144174109821256921c1c027113a2af401388932b49))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x277c23d42ff814a0cd406d80691e72058405986170c02184c17f852b8e861df41aa96752bb2212c51689df08f62c946998b3288f71b2455a867327fd0bfe052833501b601a479c817302f222fc00d82ff037a11ec10f82b1095f003c24ac46d092a010223dc0a5066a036c0348f3902e605e445f801b001e11b423d8cd3092b1254522447b8166185c30980a5066a036c0348f3902e60bfc0fb844f051e05e445f842b081622dc1488f04851f02cc3008613081600fc148828f01962232227c0db00d20bfc0fb80a5066a3ce4211840b05220e0641795a685ff029419a8f390622107c4c340db814a006c19a80db02c2038c04080b30c1a185c30082ff08fe11ec0bc8335057a1df492080d7130e003468f42ff81b60584059860d0c2e180430982ff004e12bc1c082bd16c6113a257c7430efa113eb3a844f16262cc459186731a31113e4258a251446311468b8865160e4a9458443818702102a17fc6010c1a184c30b833505fe072c23d82bd2481036e05986010c1a184c30b833501b611fc26884cb08f60af492081cb05fe227c76d840a85ff0bfc591844f16390bfe17f8b132bde346217fc2ff161a113e3a38db7186e338a17fc58b1b0e324c2c58d8705fe113c4e142ff928a36dc33e8b4a81b705e425780db007e0bfa0bcc0a5066a02240bc8f38895f00ec17fc0b30c021834309861705fe102c15e847b96c63c34aec95831096162c6c3444f988a16e2205c3350036357c10f40db8166180430686130c2e0cd400d80db0102010445f82b108160bfe3be835505fd102e020821f173e0a2478286ab03c31e84aed40db8166185c06d81e106aa01041c0c0a500360cd407182b1129e0c1c4c341e18166180430686130c2e07843be82fe83c3006c19a81e10166180430686130c2e0bfc06bc33500363cd406b803081b7006c19a81e10166180430686130c2e037445f80db05fe1df406b42ffacea2d8c17f884b144a289c62288651ff5036e30b801b06aa003c236852d09d1035e00d857b09d211b400740b3814a0cd400d80e91ab2113c7c18069011a02040b081730166036c1c081e1095e11ec2b7840b004e035c1aa852a8adf0e040528f8302e6006c19a877713aa0102205c40b0a574d1c27594910a563cd4018440b8efa1dfc205447b814a006c19a80e90102036c7c181730702078425780b302c20234034844f1ab2003c24c856f0b5a1dfc23d45ad814a3e0c00d833501d2020422780b301b60e040b981e1095e003c24c93470f7e0704018857b2b4d15be01380d706aa507c9a344afae3e17b21c0c0db014a554c257801b066a0294074808d089e35641c0802701ae0d542d682b7006215bc29784ee8b5b12bc052801b1ab20cd4074808d004e035c1aa8081089e087c4c38195001e07045db84952652571c01844af889e006c3bb849d09da15bc018842783820adc4c34381807e02947c18173066a006c257877f1e820e0421394af1f6912be05980a51f06058400d833501d2020404680691ab211ec205833500360af42ba821f130e13b40ca8495001d102eb3a8b6305fe102c257447b8e861df4257967505fe102e4258a251446289c6228d1710ca2c1c58485cf25490bfe5898b311646219433988d281b702cc052801b066a03a4046806901b63f6c2aa854b0e861df43bb877f06aa139c22d95d91e1a4af42c680fd96661edc59740db814a3e0c0b9801b066a03a40408d5901960784b8f801b066a02947c1817303c2356406d80fc83c306f4ac4804081fb006c19a80a51b1603a206dc0cb0b5217aa065c6b9004e1afa059c01b066a02940748081011a113c209800f075a3e0c0b98d590166126424a8041056200640659241051e352a00cc02701ae2ecc00c80d183821efa065c0a51f060eb4065841710d9032e052801b066a03a4040808d089e104c007845508a6032c18088468197006c19a80a501d20204046844f0826003c24b8d591f0605cc24a804105620eb406d88a7112a3f8c24c845508a211fc4c395e9042e1d0c16481cb05220a243d281e11cca578c2a68d2728322d1a059c01b066a02940748081011a113c209800f075a24a401881c104260adc4c387772f19029606880b32b82029c054844f0196104c00784970b52532406880a505fe1dfc1aa80b32b82113c06580a70826003c24b8c0f075a02a400d80fd00821af415888ad2de103f601f854b03ca139c109846d0061032e06585ad016602a405380a505fe1dfc1aa80d1089e043419a801b081611ec4de82b1051e085c10981bd0062003c2368505092e03f422c49bd80820fb424d839705ae0dbc11e82450062003c2368f7e88f702a405383350b52003c0de958923620fb2205c3db0082126c359847b28223c842d4840b2a4e003a2d6d66b05fd11ee35985e6889f0cd4044810b82f23dba07ec0b30b52125c05480a505fe1dfc1aa80d10036210c227810b09ce152c0208cd307b6084c35e85791c09032e17f80b30152029c3be80d1066a006c07e847b092e16a427380cb0a4a116438295da8197034419a80cb1ede05e445f40cb866a022406580d488f74bf400781bd2b12010424d84e70ade2fec18440fd816602a405380a5066a006c07e80cb02f211ec02088bf08da003c0de958888f700fc23d800d08da0794263c213006111ee97e94e481fb02ccae082ff098e) (ReplayFast.packedGroup 6 0x179c0ad83fc815717d414c8c4304b2113c453888f0682167c05585c90c9e02443308eed00d24294004800b00ae016cb9f8bf5108e11fca4e86710e1233ec24a40ab853209642fa8c43053a113c44788a5114e0d042378473015630545fa849b0c9e1af41f3815709ba14ac26844dd853a305424d888f17ea229432786bd0076204c0ab83e708e6527423788a709ba01a427f852b874e5ffa27fcbf50ce20a7460a847f09291376ac3879c892b2b0c7d98a4913ea1374b408ab9092a399c55144dd95aa272c56844958ab63ecc524895b2e5e5a0455c84951cce2baa055c64f053209642fa8c43089e0d0433180aa89a32b0c1ae84552f5102ae14e847309a254e4a4e847f291a46ac23788a7111e00c426e80ab00c2010427f886b1ac20f9226ed1ab111e229c007886b2b8a08e475b8ac306ba137227fd53908fe523444788a70b3e00240558061008246fc4238ac30dda1c247f087c709bb2af455c8aad0e8a1372268c88f114a229c338815b015a1af401f886b07d639ec5618fb308ab293c20fc8db156e2a3c52a8aad229a2aaa14ec5f5083e0c1a14cc44f06821dfc3ba829d2b623bb444788a50bea167c14c85eb0bce029c05497670c9e00ac7e786bd0aa233ec2684299805e4e8c8c4829909fe5d9cae2971508aa003a11cc2dd047113fe9d1847f111e1d0c4538ac309a20d7427f8eb709b913fe5628ae90a562b9a26ec4dd149227d4bd744dd90e638f426244d19a2a44ca14ec775089e215c3bf8743114a229c44783410bea167c26883070c9e3bb443588832e12210c27f8bf50bd619c47d3847f27461e7475b829d06ba13722adca6f14ca29a452b96811ccd13fe2688eed0eea17d43bf8307089e215c4359709108607042cf801f2892220c3278743114a229c447834118ae00ec0ad81e52a72085c23f984f1d6e13fa295d6811bdd13fe561835d09ba131477d8a4913ea1c8c5958677166d13767d98a49149a27d44ef8723250d13463ba877f083f107c21344afae1200c224ac317210911b65678ac71be22b52213c5f50b3e109a227c5f50b3e2f5c849886117c61dd41988307083e109e8cb8bf4883f0ff4209c03d02b633d4a9c43fd815a002c330847686831dec4519092860f167c2e4809100ae002c5fa97930bd50bfe9808c291c4e02ac32786bd1fb61564100955e8533183c2d28cec851f1ee45e3428b932a345c95341f9916232da0fbc69f2aa507863af9318838f229498e417992b226cc8db82f7059e23041c488e482cf1dd442f40df88fe500206dc86b23a1035e1fe83ff0532059a06ac8d11326162c85d85d11b3a000c24840b390ca2c4a052c01b066a275400c82bd2b9a261c0208173014a00ac12f826703f210ccb25815907ae0f7445588b50c1a1804071809500ba52cc059873709963ab2059c00b2e5e05741e184e90aba20947df90050dda58345148fe310ee29245238a4d124e28dc4ef854d1d4a2c52052c01b00320af419a95cd130e07640e34019866a006c052817900321ddc4ea945101aa00c405982bd2b9a261c06d804102e6038c04080d70932347a06dc57b0fea20c2059c0b30c1a036c06a80a50032006c19a877713aa184c06f82db01021c740208f39093a1aac0fb821f05160e5c82781e1003600643bb833513aa037c040871d0082036c40d428b866a037c04090cc83ef107c18540df80320cd400d877728a2037c24c800e81bf05e406a803100320cd400d877728a22754052800f092a1b8405980dd02f20354018801b00321ddc30686130d56036c19a89d50c2e1c0424a873d01be0c1c0fb842908660f7445b40df81b6035400c833500361ddca288d07295a576a06dc17901aa00c400c833500361ddca2889d50a5a0a3c040800f093211b427440d580321ddc213401982f202cc300860d0c26185c19a801b01b60bfc00c84d909ba134406f88bf0062020406e821308265e8c06a40df875a0cd406f8d552c0e0b6c007852908f5037e1aa8743075a0cd404080dd0826003c06f82b108520a4c14583db1fc623e4382879e81bf0204209800f01ba0d541d6833501be0d041848843108a3fda1a0c355089e3f8c01e8813005e1d0c104842907ae23e4282954881bf0204209800f01ba0eb419a804109fe11ec06f8209068210a223dc843108a11621a0c3c3008201a43a183ad066a082421988950d6e3f8c2ad8ab10f8e15342dc89b5188a30ec512887912d1006606d81790166183419a801b00320adc1588031051e0204209800f0a5a11b46f084e908a60d04423444f912a0f74216434186021efa147c3ad014a0cd400d8d551e72581c16d8173095d006606d82ff02f202cc300860d0c26185c05283350036087c4c381cb038206f4018844f1aaa3ce4205884302e60a3c148828900323f8c5b185290f4a0d04732444f930e06f419a801b043e036c1d680b301ba253c0f242ff82f202cc30686130efa3e4c97f852d0ccd036e05986170c02184c052833501b601a479c816105fe0b6c295847b057a4904227830a88f7036c0348335014a02cc30b86130c1a180400d8f3902c214ac5b1847b16b62cfc36d884b004e28b4aff90ca88f70cd406d80690166185c5b18613014a3ce40b0860108f6009caec9675109628b44ef96790d9111ee19a80db00d202cc30b8b630c2602943008f3902c259d4aec884b145a)) (q (ReplayFast.packedGroup 6 0x572c574435f988a2764268951301022c7c8d4835e89471db461084ff229238646d381cf05fe113c25186db05ae025cae4886508ce01a457a830b080e0dcc70884d08db72b84a228aca89471db461084ff229238646d381cf05fe113c48885ff0db616fc2518069148e28dc434837306160b5c16c82db18fa560480246db8db60b5c04b846715ba296c57b816d24c61b2403489d919060c2a36dc46715ba296c5e59154894716dc2c68fb3012e2ad2227cb3f15de2d7c59289110bfe29b42b7816d0d92276c4eb8e9d187616dc894858d15b2025c59942ff9b4e073c3b68e191842172c17f8407089e2bbc58a8b5f2dc215bc6e989b51876345c4c09129128a2b6423f8097200a2ccc3c68b50889f0bfc20385cb1b4e073c3b68e191842113c58b81090dc21b6c6e98097136a2cd44c0862709e25ce4b06444f89fe073c17f8ab7016a1c6c2278a3b146a28fc74e8d1b1876277c8618db919be09fc5588a31128a374c61380d4889f1db461081cf1b4e0bfc203844f18fa401423f84a322aa511456f894508ce1aee9f289c28947172c5638ac92c562f22227c76d039e21a41b982ff05ae0c2c034808123520d7c2278f2e86bf40143f58fc306be1e72227cdc31a3226d423f8c3b09450bfe27f8ab70eda30845568e191b4e073c2e59635103629520e7c4ff156e45242fa8e19039e3ea455941cf9b4e38645608ac30eda30849d981cf27da1db461089d913ae28dc61d8fb305ae1eb44348abb06e63e7c17f41cfa29217d49d9876d1c3213fc6108a21039e2b0c55b8ab515663f8c2c98aad089e346c2e8847f094629344ef8f3c894721cc3e391a90e71113e4ed8f3c839f45243b68da71c3213fc61081cf089e1f1c3f584a30e02577c16b978b158638ec43a44a38b42288435d444f8b42288435d85a10bea00343808f990e76128ca54844f0196577c16b8e82839f28848a485f5143a1db40e78e4f234e081c72041cf944245242fa93b30eda386427f8c210fea1fdc4b483e50c7a18d40e7804092d328842d085e0929f287c02b899c925340142528878904b2f9c41683e10a96032a071c0e3083e49942ff8da706261534c2a876d122213fc6108aad104a2ada483c6f115d1209652a8ab104a72ad42c6816d2f16094c33b86c913b6158e74e83c597ee16da129ca8d15b635ac5828109002616dc4dd89bf188a235c69c891511b6276484c9103078a094c0a38562883f1db40718911003a308438e88251582107c5788b1714de2cd40b6858d118624e456d960d0dfe1fac47cd6f90f3e09145bc48c3962e28ec51f8e9d13be16dc36781090aba37da20fc76d1222308420f8a5914ee2b7c571858d11864014be748c388fe127c56e80130ec6119c623441f8eda244452a84ff02da2ac48388ab50b1a1b244ec89b10c4e107caca48258eda308427f80e31222025c41248798dfe4bea412caad1f1612520c8cb0b032216da033c6ff0fd64acc033873a883f1bfc3f590a681c713fc55b8ab30eda308420f809709fe3f8c2a68825155a137443c8ab11582295455a840701c62abc66f8db908ce41a413f83cd0a72374c4788e9d277921e63b68b1714de101c0848dd32c1a26d45dc900481c729344ef8a491a363a7426e876d0666101c01085d30ba21b2404c847f02c2401407180690b9e498cac64825883e025c2a684ff0eda308426e8fe30e3a2ab440dcab302da1b244eb8c3b13b228dc4ed8e9d15622b0c5608ca720061f0cba18cde8a9b228c636441f89fe1db46109635083e101c2a69855156e29545558aad1fc62acc0b68737958638b48be454d8eda3084b1a841f080e1c742a68a6f14ae296452f96ef14d91c7627f8ab68a9b5e2c2a68ac319be230c523454d964a2c9c5708acb1f16449a20fc4ff0eda308420f83331b4e153436d8b5e8a9b1c7455b978b0cfa337c5248d1b0a9a174238ecb0715ea3a7c5d5441f89fe1db4610861b24ca107c8a483130e3a2c9452f8b2715c2449c565471d8e3a153623f854c8e3b2ac4bc58ac10db619f466f8c2312891b6e0848af115b657c4674893889ff5c643b688af1b8a13fc00687012b2a1fac36d46e1a1ce009c26e46db8e76077c141882e8c732ab499f8ac089ff1db44578c6310ba184427f86388d7f0dbc1b4815524991ae61e183692f1513fe254955d09fd18e6b8c876d0a9b4014aca44dd89ba153458345cf966616b63d68b2c8adf119c581455b8afa58da27fc7f5105913762a68f0889a3297c58d8dd915c1125655b8aad15862b0452a91271555113e01d81de883f21744578ab686831dec62142ff866252bc14cd6910615030e8df941506d502aebd6841f148102462fa859f012217242978477001611247ef80ad02b6179a048c05b158202444ad8a3b0bea218c19b80a3ad362a3a048c5f510c60cdc556805b0bea218c1898337212601a40558ac3151e22ec40b81e70b96024417882f7059e06dc5578a55156e05b47c493c9079a0f2c4a4890711e2028c892914f018502ae31c897881230e2c560405b8bea167c1a0844f111e229c452829910c6096462180ab05fe1984327886b00b6210c37f87010e064d5c2e496932e7e2fd425386710d7a3dac24a8ac280b717d42cf884709a2102435e815b0bd6129423b85c900b60242268c5f50b3e54e45fa84a500c211dc048449588aa3eba1fec59f0bd6) (ReplayFast.packedGroup 6 0x4c9c04b808117720c240cb825f111e22945df84dd1fc601a423c4bc385ae04346b083eb1c392efe16b8333061602040449327012e180c00782d70b52211c7ec87050152043428e4bb985ae0e8c5dc4b19911e2b0a080ca491d3a040223cc4791612370c58c4479949a277c52389b114923a7416b83a306660c2c04480690612228c452862b01de0dbcbd5825f006214bc29686c708f2185c5df44798b7211e25dfc01b27852ee6a8e933c976b17d424f87731c4e2eae7ed9490971b2bac6e4887315d21bfc8684b87987626049144b859be233e476c43618d420d825bfd0590b6d2dc600984bc8e4b20ec16682cf1192421c47a87e30e492d96449970696a7224c98e48d98ea6236471b4adb8b261a1c31385d1087e13ea569c25d04352b362c68c4c948b15fc3be84ec947b0af43be8f0694630af445a8cbe94530b2c64c4a2193b63a748e24a0faa5a0cf20fcc60b03f128262c6891e93fb27f443041cf8662073a4fec8630ef622ea4e0c555093642fa4dec5f9093e17b24cfc1350cd9113624f9407265211347cc873d17120a448bb499d8e722104ad091a893332b7454a8a5b1186009c4478af7160625a68e28ce91a4124a62f2815b1409242e2048a0502b617aa461cb05152a2b742d986c314b6242c0318af70b1a19dca0b487980ea16e234dd32110e50a0e2fa83330d36023414180e901da229c8fb48258ace1d749da9099133e266446d8a0f2a5221c492f481b879233ac910916b26fd1e36a5a873c8e9f438c87f80a917d91c86375871d825e05fa36dc32918711a5651b8c450b1a21a42db825b023e148c47288cf12061a5403d82e523ea26ca34ac0492411000e00180472e36465429ec53d09f519a633e86730bc32b0c202c027156904660b58119080916b68338a4c89472ae456187cd0cee21ca145c28b177d107e44d8401a046504498643c785421d3c2b3801302da1b3c4ed89dd126e26647268ddb097e1c8492e43a18f9a1d3cb7242ffa6ce3432141c69b16e256a4297866a81c313fc55b82ff01c219c46df8ac281c30bfc43381cf06621db461080e107420a0c20f8af1164e167c0b686c913b228dc49c87ad15b6128c5a9428381c2009c44b828316325a942d642838eda308427f81cf066603841d083c70fe6225c198882f105a157436389d9136210042c685e11a461bfc958840905064cc22f0c8671e5e424cb93440190d20dcc313862b09e203bc6f48c7d05ae0dbc12e8694878f225c0138a3b147e3a744ef86c909a205b4767909315c62b7476c8ade87430bfc0e783330eda29bc52f83c7004e225c51d8a611d9e424c74e909a81c30bfc0e783330eda0e8453788970fe60f1c0708a3e878f073c19982ff14de1fcc3b68ea7112e219c61087ad2dd2299c16b8d23200a2f0441684cb08a64fba1d0c76d18422ab42e582ff09fe1db40b686c913b228dc49c8ac31556225c3f98825110d0bfe43381cf066213fc3b68c2110de107c17f871d074221bc199833106261c6c33891630cee19f471391671632297c8938acb05ae5be4af586ff0e02003c1e3839f0cd10e8638e81cf0662219c437841f06661db46108aad14aa05b436489d718761eb41d043bf805619aa1d0c8731f662aec3e382d70dfe3f0c1afcf9f2db50bfe3b68c21039e0cc4433886f083e0bfc1df84ff06be10046bc8703001a0b5c43796f90b3e458c824819d074200f425487390f8e1afc1b989748743067416b83eb1e6e0dc41d0810c86bf16941af44a38dfe5be2200c1cf0662219c437841f001e168c2f082fe878f27f470343bf8b420d7eb7c86ff1fa10bfe0e7833110ce21bc20f8333062613fc3b68c2105fe168455b83bf06be2aaa1dfc76d184231f480286ff0fd63d2c43c435f9482236c52a886f2f160efc55642ff839e1db46108333062613fc55b82ff14b2298452b867728890bfe17f867715c6449c56642ffa1a60a7a0e7c4ff0eda30848a48e191b4e073c17f835f156e0f1c7f1844f122217fc00f8ab1094619dc5308ae308022b32251caf1166a29bc56d858d02da230c49c43c79c32369c251878d2c1a369c36d8ac086f30de41e346db89461e343b68c212f9e0d7c36d8aaa8f1b169c3b689288db71db427f9149039e0bfc55b86810d06128c48885ff1562188c49c83c906f628ec51a8e9d1876258c2008a5b08ce16dc2df8e3d107a16442e7c351215a0d3a200c76d1272290446d8a3f13be28d461d837b079213fc55b816d0d9e10042ae82971b4638f2251cab309fe386417f8fa9156d06462c6819086bf0bfc0e78da71c32452427f80971fc61e341af84a3167d113e5af867716650d7eb0686770b9d0bfe6d381cf0eda452427f8c2105fe0d7c5858adf162a2c1c4888a5d02da1b244ec8a3712723cbc3c68ac886bf0bfc6d381cf0eda452470c84ff1842113c1af8ae516822c6c2519445159d128e27f91490f1a60821afc76d184213fc8a48e191b4e073c17f844f06be2bc459389110bfe29bc084816d0d92276c4ec8e9d146e16dc49c858d15b6025c59a435f8eda308427f91491c32369c0e782ff089e0b8c25189b5188a3a7461d89d914763bd436486c710d2148412d835f1756244477c879112d90d7e3b68c2109fe452470c8da7039e0bfc2278e9d147621a41b982d706160d7c488878d0f5a1b6a3c6c76d200a1bfc2ee96f88db7))) (q (q (ReplayFast.packedGroup 6 0x42604b866500ae2a3c0848ab6831b27a474e89270313460c60141099562025c3328d6b111e228c6b3805702122b0c838818d0b1a0624575941714d106366ee8ae28313025c33280571ace35ac4518cd5156204244478ac320e216340c48d911bba29620c4c9b5188a30ec4ec8df1133237744399761171a1f1c49141099562335404b86651ad6223c4518d6703ce0cec1868603218a490c3a1818d021219dc5718b2f15ee2cac3e6856708ce1bbc3dd87b905aa19ec4f4818882132bc459a8b59160a2d2c084858d1db2159c3778eaf036e1ee433d418d812e2b0c3a1818d15c62cbc57b8b2b0f9a159c23386ef07ee1eec3dc89e91d3a06264fa8da918060624670418d8b965d845248e9d031a3b6457f418d8b1a291c4d88627149a277c52489f51be22bec37789cb236e249c29d843f059e063266ac0970cca35ac4478d6700ae33545588fe31bdd335604b866500ae2a3c19d8de119aa286c04b86651ad6223c7f188a3156e2af455a8ab315862abc7028df099ab378404b86651ad6223c4518ab1156e53b47f18cd5155e36e455c4db586de0da40aa83ea99ab1e2c7f18b1b164e2bd4bfa8cd51b69381666a917e9bc32ac404b86651ad6223c26e8fe31146359c1a28ab7157a2ab455a8ab315862aec6f084a316ea1dd437f87c70f3a1ce4294949c9bc34bdc5248a47149a3a7468d89b113be374c5de9161232a189c97a8ddb85da1b1c07b89a78a66269a6b5cab71562025c33280571ace35ac6f080970cca474c6b58d67012e199402b8ab11bb647cc6f7cab71bc32ab46eecab5151e29542c6941691a7230c4698aa3170a2a6a469c4671bba234c5718b8515d537765348b8514c1234e03b816d11a616fa6edcab7156235ac6b380970cca015c6ee8ddb0eea059c42e833b0c3537767a08a55155a2a3c8f58ab29bb72ae45588d6b155e2acc6dcce43157936d66f88b2086b3364462289d9282e0d626d8ca9b15c62ca4a0b8a609b5733745f08da799ba2224a8f8ed49ad719c404b86651ad62214444829307c201045ee88032ecd368e2c68ab49af32a8c5298a9d152639e454a4d6b9ad62b0a6b7cb4115e239e45ac4d6b812e41c26b3c0971f2219926afc39b06d500b60168d01255a0daa6a7c58d24c616dc9ca807500da49a26a0c24521b50f3e3f183cf10e933deab5803b19ed2b4e0dd8ad32ead34fe24c84e588de139269dc701094a179c34f8d1d8bd624a42f34d13aa6a576a686c04103be5f9a502c4091409342642292f099f719dc5854ced87ae0da20eec1dd10950826104843298f7210c38087031b163552310c5ef0bd2127c3104c3782ba3ae2257c8a718f5083e2c98c3683bb077410743ab86520eac5fd84ae998b0424af84cbf8fd61bfc41885250f3932de3f58ca38ee23c4a217c39b07ae10ba650c61524c1327e24f972b2b2d327637f87f5113e3f0474c4c99893a3efa64ac6ff2339324e52f8a7d15ea4ae45834c838ee2077a637c8a1260d319635986b5093e130c0204c4d8eb22c42623cc2d1f652916309801b148930e63b78d4e986f1a1c68e9284800306bc00092c305de047c8164c3395e2009c5714bf9930228d25f8c75f10952f6e439827f10ed20363b6877510192f4619a8ca097930104352940e978747ec2c14bbb8c662a3a5bacac325da2aca4bbc89910b91d1655e8745157111e623c89d1114a21b41b9931d1d8216944af8c5300ee39fc55745c18bf628022d2c977155911e6452861113a23e3405a82e308af0cf4430424995c6286453f41038f421e7c41984570aee1442049c79f0f4219743828510810347a444385591111018e77685c12a41017e1968c5080af0e8c16b8c6d114a229c44788a30126002400584790e362eec02b85a5010e017c18592d3265a215c42c802f0b922dd423b81031ade00fc1f5405797760f0c63684790e36018c049888f114e229404082d707462f0c034879500ba015c6b0884704920fac01e8f6b2b662f1e2f485ff26f52efe2338a5a849309245df447988f20b5c04985ab108e018c0048c6d111e229404083a322ba017c5e180690f2a02145e3851d0dfe29945a58b0d166e2cac0b6858d0cee55f25e3c02f0ccd2f0e0318093001231b445282d707464b4c017802b0ccd017e5dd80930b56018c636888f114e229416b83a31c0e17d402d83e72f560fac1b7803f00be4d8223cc06318da223c45388a5010211e45dd83c3177f2c9c7f184d11946275a23ccc6d114a223c03180931146229c04083a322ba2eec1e184791585018e636888f00c52eee049800905ae0e8c64f805926824b4a23ccfe300860d145dd8ab709ba11e455a4bbb8016002416b80871c0e4b4c017825f1cd21afc08183eb007e14443d097669237164c3154479a50a29245238a4d1a3626c44ef85d104f2373c176862b0c4e1b2429a80f7087e05b448d8a6913223744248424995862ac455a8bbb250904062d485e8812731b4451888f01020b5c1d1806325b2024c776823d2ecd024e777819704be040404992d280c7193c0314101805604cc9694081874621b416b83a306660c2c0408309264e025c0448bb9032e003c12f8031114a229c4478b19177e3f8c5e1803b04921414382879d0f8e21cc16b83a306660c2c0449327012e02045dc8309032e097c4528bbf00d204045248e9d05ae0e8c199830b0112) (ReplayFast.packedGroup 6 0x3a2457d88a3163333e473c4a159632407a47dca67165a471455048a394ca364454f46df83b2307a22bc88f1b550b6e16d95810f190a762448e6f1b19078e6bf8ab081830304451952d03c62ac2060c1e30182301455840c181821db455c81e315620a74060877b14e62aac5478a291afe2ab20f1c29d01821de43bd86df03c6094a22ac8fb14a1094e2d98c9283c7078c12988a302fa0ce472041e383c603043b682530ef2115cb3084548a9b5c9454a44578dbe094c22b8f912e5d115e060877b0eda1de414e86df0a9a1bbc0608779053a1b7c73e895330be314c22b46df84a6228c606454d9d222bea22bc5b308ce2efc57b91c51529078e129863f0182094c7c88d6d0a9a01042d991ff1d36078c3bc876d053a115a2a6c1e301821db41298f910b660a743bc94c71d3618fc22bd72f0dbd094e14e80c10eda228c12981e31b46115c0408bdf2e32132c2d784670f8e16dc4da8c071566588455c4457942a094c0f185b301821de43bd88a32a1a153430d8456942b094c0f180c11ce654342a68a150ce249dc5ee83e1099539ce6d182531ce62f7a74fc86d1dae381274dce7d01821db445186ed1d6e1fb4832879c9cff2a7c5738a8315a20c54bf04bdf83c60a74060876d0ef61d0c50a972f0ce22f9c69187c71d6e247c73f89572f722f7a739cda304a6078c14e8e7d01821db43a188a3055a020426585af0f8e1fb475b84670b6e2acc4da8e73180e58845954e73956e19cc7398ab89b4703043bc8aae84a703043bc8aaf04a639f455a42539b465c645568da300ae39f42d98e9b01821de43bd8f8b04a53a6e6d180571cfa03043bc876d114637ec55697191fc62b0c74d8b371bc62c6a74dc5b31db226d461d8d171b7a466a748ca9f15064ae45324da381821db455c8aad142a030414e8e7d0ef629cc5478ac320e254345148aaa853b39f46d1829d156133ee67d8b089d132cac2c68b0c853b162473e8d7f053a3a0c30780c1114637ec4308a150ce22fd462480cf0b9219848c4429d914603043bc876d1cfa410c559952d05390ff62f385eb07fa056ca5d85c89d07410c559410384c209940814a1581821db455c8e8303c62a3c060877b0ef22abc50a80c10ef629cc0da8e7d156a1bbc3a18c05156216347684e83956603043b68ab91d0630140608e7d0ef62ab45478a7315562ad42c98a289d072ac40608779155e03043bc8e7d09ba1db423395c92fb626d250aca15155539fe5658a9915c229f45148b1c9cfb03043b68ca98c9e008a649ca8f14e62ac452a92b9155d30164519514942b2ab45478a7319522b0a129ca55155a094c55b487b99262a6236fcab9156e2acc55784890cd226da0d0c73f0e7206840ef45af910e057444244cb8082032c3fd8be688ab3b7455c441982ba221a170cb1d0d0e2caa0cfd72f02132a3c50a8a7281831064451886d026a217c42e81090062471c1d883a704ca20dc4178f770dbe1f1c60286170c16132c7028027018240143fb873d08aa067c4238bb717de0cf20cfc19f05c1115601385af248a5e2c3388ac308aa21ea20cc8a310da04d4420885d021200c48e383b104ca20dc4178f770dbe301430593650996381401380c1200a2fb43fb91a921124912084c8a310be04d4017949f0cba198429684192c6e042463083b6902b0a4440a4e7b953a376454945598bfe1dcc24f903b0ab23472735c89b2789016616b83a324ce0dbc02c81251771399e44c86a1110a1cc42f64e65825e160a72ac17d116a10ca727c2b507b610c2725c831084220b246ad07711aa340a720ce411dd539263e393b69c830ebca3746fb8df626cc0c78728977f2efc52e478d8f1a1ce271fd05b224528466e88a111bc116b62d691289c7b2a647fe867d004e2aa271dc5fb12ed0226044913a97572eaca4885e70bda00f4a694e258cee41825a6cb4d15b938860ae80ca9c0f0cb4a954e05a0be21b2042c085001d36e63528db897874afca9a85fb0d420d846d58cdd178537be3ca830a9bc31da492f4ddd8ab2032a5f9cbf30bd90b062168433050a0b0212cc77504b136e635380409ad715540ad80409acf0034381904880ff218c43087791175011606380c9008a01fa66ad2a905e64b0c17b82cf071247720bcc315036a1d2c37789e712b21c6495482f30a46118c41e817898370b5c1b74bc7908227063cf85530f45259e3ff8c1a82ab270416b896702aa1bfc423859f16f2350412287951ace0c2a4b3c2d7007e090c6b08369052646ac5e3830f0616546488d884712ce070c38285f5005e3f8404b851092cf00fc16b911b108e17ac0e1870512ce00bc2888fe0978f0b5c6b080590f2a167c7cf911e82ab0b5c5e3830906165eac1b4836f02aa33540204bc793820b5c6b397ab048a0c3c5bc88470e0a003cb49805906d635ac020815d178e30da6b5c03d07d61acca0888590bd1359e1b4836f1b6a05548d580410d66200ca0888590bd217b4420854f0f49335602c81250f2a04342fa86a92979270616b8f8f072e0cb4bd5830b06d233b41b783d5008201640928795235604342cf85f50bd63dd44e04b8da0421742181d339060614bc2e449a585421d740f84999823a0dfa33dc6ef08c611a44fa858d19c21f344e5892710e6063c52389b1232a189c029853b119226943d384fa87ef205c186c8a52b4d0b5657f87b71605)) (q (ReplayFast.packedGroup 6 0x2c2467d858910825b9c4ec845d93624e4218dccfb19ae5b9a003c5a70b3e0a340e485e30a92001c53085a715ee2cbc2b385891b2226d44dd8c45180e39344ec86c70d9e1a0c3408169257229fc19b85dd1656509c3e68ce1051e41e440e40078b122de42d3859f051a07242f18549034e1c7433b818708da0c6c5348a511be2159c4ed89d913ba3a744d88e4d2eaa16dc5de862708ba119400388c11352160c472431b8cee01dc8e289b5137e311461d8981122a2764313862b0d8e1b246f8853302722a1c18d8013018a07bc5ed8ff1202d11b633b8a5b238a26d46228c3b13b22bfc0f78dc908da4ec457e471d8cee167c2c48841066e228c4da8c3b1302189c278871d0bbb2de45f785dd24851c7633b88731cba5fd22f1caa315362a5c54a8aa90b5719dc5c245838ed21eacbbb87d309f515260e481a7051a167c2d3854915362a7454b8583155115260e481a7051a167c2d385890a92230c2d58ab10b06119c5978ae314c2159c0b680770b7631144ec90710d9916ae58b8b3514de28846b745838cee234a2a4c1a7156d113e9c38d208393069c146859f16f2061c2d38589018207242a4844f15ca298c5858b2912d22cfa227c187018215242278adf14ba2c5c67d8b150aaf2f2c690444f830e03042a485830aae2bbc536844f282d160e5378af1275a33a46c84557830e03042a485570cee2b8c9ae8a608aaf03040c385491b62228c4da8e9d130228ec31397ad09e23a8cada45499526294c54d8a9d152e2a545548aa70cee39ec4ed89d91d3a28dc6a7838d10d10d6664781ee841b611453941c9991e167c2c48c92834f167c2d385ab0b522de442285890bf6069c64088b310c20c4c19b854901821db41ac85570956160c3518041041a5cbc38e81c9005e144469485e28e3b5cbc0208b79108a16244208fc90482178e75b85cd9d0220fa2c1c0c1116632042fd859f0b4e16ac2f693b9029a1bac2be882b133e35722abc5ab007a1a7c2bb80ad0bda1bac2ab8425106515260d389d10bf6069c459823f10c20cdc64085ab0b521e142a485e30d3e0104bb588012bb515262d580ad0bda204c39882412bb50d665368b1506b22c0a11fc03d02ee1a8c2c1420d847e0f541b894e106d1069e2e685490d3e1a8c02085fb16f22114420871d0ef6075cad388a510c208340d382331dd51c762fd871d10ab22bc5df471d8f0a152434f86a30082178c2d585a92ed6200438e45498bf615242e68855067a2184457878490ab17342a485fb0b5616a43bd95a7114a0b0c2f69697015920462e095a68a9315242e6c5c118c6569a2a4c5fb051a2de43b68775067a152443088a50b9a1cc438e9519048a5e2c42c87b72cf91c762fd833d0e3a21822e6c7750b120a342cf904b0eda16ac40985a716f221042f680ad235600ec0ac85cd0e820674a8c95da8b9b15243e388112fa65e2c2e6885510b336cc5ab4855a7e60e2c9db4813807a36aa38ec8a52bb518ee38e86c482ff05fc2edc14f0b0500b62d385ab0b522de44228841048a3a8c3cf8bc7274614444098293005a17b22a4c54914b235a452945498a920c6c18b8a768a932a4c1908a7086b32a9c95c8a8a82ff160c732817e858712ac2a4803d0e410a362cf85a90b120a3431d82c310b20d642fd83610d425354a1891e92f650d661ac859f051a03042c482c310b2176c6028be08bb7167c14685a706b2162442c8e9e86b316242d3859f051a18ec161885910aa23ec5f08bbf0bb6348c606877b10be0c4c560835914ca2cac5868a9f244a2b42606ceb706b22c3473f8afa977f217491d886091f71acca3d4855851a2152407c9db14765eb440748558b3e162442a48a38b7216dc03b8bbe813f35e4553809f1c2121fe56f8d9114b10b0e146859f0b120b0c359888910b3223c44b889910ab262c4ed8a3b1af25a6c407cb5715de29b459f8e7916050d66b978ac12f5a28ec51a8e9d2fda23ea161c63b051a167c2d385ab0b522de42c4884109560d64444888d111e225c16185ed015a46acba897d31b462b022e6cadf14b22a4c8d98ae28587226444b888f003e216442a85cd101e21fc67b8d1f033a088416187a3005e144243fcaad11463e2cab6887f154629c45298a9d078e2a5243fcd6d1a4117364478897100a576a1acc28d16f2211442085db0d6a01042e68359110e21744308fc9041a0cf21acc6a10b3e0a3435a86710b12223c43e824106b251fc788887f156d0d665ab8a6d154e2cfc1ac8b1490ff3eeca0b8aac84832de412095188c7721fc6d391af0c7616ac2d485e30d6a21f4bb5487f96f22104606887f183e0764a4c4c1f981a21fc60f859f111e220414685ab0b1255b46d18be107c236ae25380ad0bd9368ebd68d6d931628ea60fc84110aa177439c4c0d851a303419e88610bb60a34606833d10c217ecb528dab1b7e2e742d3859f0d863a7caed4c0d96f21dd49f18bee851b226c2cf85a716f221142c48841181a19c42ed86b50d663a5c020831307b6221c1468fc903522ad45478ab12eba26d44df898112c229548ca8df301de0dc4b974c0d9136221444483dd07b601043fc8c05a8225d9a47dc8fb161d2fce44d85ab298e46b42fd86a129364ee45f948c391862bca5efc5e70bd6056c7d38fc10d792cb62d4800d001617fc24b85e70bd6056c79148a395ce29945a28b0d166e) (ReplayFast.packedGroup 6 0xbe42bb840f1d2d0be617c863313e6582417c84ff2bb50be630a8a5513e62f0c70c83130eda03043688aab10de17ec30386e10c22185444c802715622abc54792b905f12f0e4f996092ecd27ce2fd8ab30bf6181c308802713e62f0c6228aaf1a3e2ac25e1c0c110de1b844e1976f0ce25f024f9cab9004e17ec3088607157a509c5588aaf08ce122476e899713e64e04b1046d18da2071c56046d18da20f841ef8041113236e444287f9157a2f0cacf4ef38e12211a777d845151d1b4644c86d09dcb226426d4b0994c201dc58442f99582295455a8ab114e6489417c4edd988a347e23395c88da31b4444444dbaa3e347a113c899044e136c6dc4edb8c221dfc4bb4a4394864bb2344c5930d1202742e944479fba5234223804090570cbc4154ed5879a3d72391c38f1911139624b84e484fb1ca413e87229da74d8c4344ebb912e601447d8eba81231dec3d5813d01213b464ad8d1b05de20f46c64ebd8bea3a4a745d28b27be3a2c34188f113566072745cef522de1b3209dc673144a288c5168a371a2e277c434825b1362164c2e98e8b0d9226cc315813b009e23941a4958e9d7346448cc4eb58b262df2759c89d1dc23a966dc8884854b0a942014e818fe62f4a353c6a71d013a8e87d84fa9d37163496e4e9197da3b92744c5931e9a1742740c3dd2af5029e5bb85eb0bce02a40538a0496ef21045bb8b789cff1a449ce4e7d916a2fec216842b02f60aec0184e7b9b72222a739c89f0fe64f120a9ce7302a60022739d78f02a604323e7c6c70d9214846d044f98f9e206496284f88097012c8144cf399e61f8492a4e6f88ce1d7c41c9375036a06dc0d7909f11be239429085bf098201dc00a4c85909632147af4c318fc230c2732c771057a3c4c41888b528c1397634683cd10ed39160be88b517a138b689691989c2311fc9524dfb914a4afa5d5c5ff21ae127c4598bab003a0cdc9214a018c2a28026e4c60724c1101e20382829b67182c812475b8eb64e843ea8cfa98c71dcc2d3855891bb22cc95f46d98cee38b436c45d58ce6237495344bd8912164c4cb89c30baa306404e84bc80a3346c4fa85d10bae338c02891e0868319f451d8a491ebe4a6c6d18bdb174902ae2fa813d0682323c3bd8c63015536c644c936c9963183c43146d98cee2f2a32ec1af0b6a46da049c86d004e3bac130921b0125040e01387ed1dd61974081886c889b17fc658801d21ae37dc3b9849f09d62eac22686d90b3e513a01ac11f07f20ba4a7c40038b1a18ac313800301ee00d427d4dab8d4602a44de4a218a4628826bcc7e31af1369e3e0928b1749368e1e68ef29b231f546bcc3cb10e935be34193d89ad31a0c9be4d53823e16fa34acc450d2a498a69dc2cf00e20bca2dac839107a16d268fcdb911111cfe73a87710fe6323404085af0d4236e441f8cd31db61c0439f857f2ab933ee478828e99ef1c043819692896712cc2db4cef911e221a674c6b1108d0a76377829c99b31d1c7e540d78642035a112d0b70449335e3db9468983f009ca4041dd90920772606c0c1157d2f262d48bc887731ff41dc447d9ea211f2602cb792e7d03fe2d48d3a81c7073c07140958ffa37a2007c0ff001d0186030800e80bb017400740438086003a005c00b012904460058110821b002c08640af801602ba004c009021902b600480ac878f0c841e34b3396662cfc3398b2497df243c4d44bcb90e65e9cb54487f99d221fa5e4cfdd0bcd2f1e7c58aac978722645dc83e107be2f225dcc8991112221c4028db897272c545648a5d15be55c45854ae38d0e2aca54bd285156529fe33b8b2a850b10cc142842c94e328344cf4a5181323e0a510c58b1c8a213a4cfc0410ffe354a0fbc5f903ed021e0998eed0c9e021c12f8bb88707127c30083830bcd208e3b09472850b0a14ab0412d944604b461d8bda8507008441182831bf525a6b8a94e8922b00ec6da48d3a3be0bda461c62b0c4e045c21c8b92806700cc01a87e490bf0f6421646e78ee6438c2ac80a7814e46a2141c3330c060a0c3738e1a90b333bc177483f82ba106a2a4c0230b8215247ba82df00811cc602d8730905702348f64813966e43cc5a047ab8bea0d02398c5f52126218c19b88ba8e3b2fb439f431794aa2a3c18b8aac8bc72adc3348ab28bbb183c19d92428b83169c30180a9254515662ac8cd88b070964aca454984b2576a16dc84305b30b6416d4545886610ac0a792da88db159c2d644658bd2475407243f7894a3e621e0c3a115650966060976682cf0cec0b342279112336c1139666839353b49b641a78cee2b0a016c245178d001e00381a7005a001c0e48aad155e2a3c55e813d14e650cc55b859f15622b041c58c630e86119c0da91bb247907260608abc805b072438d8007102e096455b8a73005a22949b6402d955a2a3c18a80070c062b042a283c3005a22647b0402d95822ab4547838b102e1c6c561978b213a3eac338802c84b3180c8f8830d156d07260038603039204f48f88259166e0fdc5a241c983922adc1e080c1157a11940038603114a21841898aad151e29cc15081b5263a21b4bc5972f06e654f2232c8a50b8203045e1878487832adc00395a719422ae218dc6a111090a3644796a48393001c0d3d01b2cc222c44599674800f069c55b828d1586169c2cf81c9034e001c18d87c70782)))) (q (q (q (ReplayFast.packedGroup 6 0x4bf41d54eaba23207346718543091d3aa637f920a9d2f49ac3644e7186563952733c23d06dd393e1948d06974f22848118ba69c7722843fe9522974f2284a9194c7174d37ee7278db8907f22743f695228813102441f4bff86722ffa2edc6ff0bb5378621d90d89b6322b46be4d77856a22d40be8ec3086119b6017802b0cd935164258a25188a2ef4723975523b930066008cee97eb53a440f91bf23562fd268fc46f27761722689cf9f2d21120e8e38309061e0c4c0348483109d15862b086750d8d307e382850f1256307a163c679058d3436247853b0a82189a4b7c6f505a2247a116cc4504590e5646788e9123a232421c922e816f23b4474896f11c602dc1ca4cf5823a047c0644cef98261722133c00d0e0e2a12098c267026200c2660c61704a9317662e8872997b580c3f183cb26b531e631f95a698e32cbc33b8b3a98bb2b8c55a41239002048a264c4c901c9312e55982559ba6116c36382551289234e0da83150716348442c8a3b0f860b3c166895b11a646ea619cd4525f90c0e2cf830302a9308e1b9815497e750d4418426f84de1f043e188e911da2544153838b234649c44644bc38d2a270a049c6ff0b3e5c3c88d84a52a7231e40ad80929773413487540c782da0c840634afd8bea3a5475e8306833f167c2fa95390bd6056c0cf4ad382aa3f4225ec48912ba25644fb827d09791d5e3ab8cbd22552a1e0bb842e950b1e7c3d185530a21290e521881c945322bc95546c1807e00ec36049f3813a026c5c146bb8d7625124bbcea9107e33ba44cc9df1cf120462aa8ea8901b2ba457e8b391cf2299a404c739094e17a4446815908351f463e4888f1d5233bc2d78cdd1dcd1f26447885c8e5f21045bc87390e76129cbf146e5865a4ea236acda318464e22362c7010e065a42230c46115fd197e1ba953c8c77181c8fc463382362e92308c7c9157516a62fd85a9289e17ac35197ca85b307bc37f8f1d25fa0b6428784a500ca11ea2edc7eb0f3d021604296d28b9b0eb429cc2850611138672e88f124624632061d0a5018511d6339867d1865103e3e9868b1cd90c3662e82f685f319cc81b9280855b29cc5578de115590926442888707be3f72108cdb91d55071e0ec8ad281fb167c07e85fb0422071c36a86570cb62fd4a9c9193230a17220e3c0fd0492195c0e34249a12609242cf85fb2315092607e84750bf6424c108859f01fa0c1c673872f094a4f84b9988468423167c07e85fb061a424c43083310cae1e140e3872f094a56e20e3c59f0bf6513c2f586a3033f52ecbe584770b9105fe99c815481fb03f42fd830d1a5903f640895a7114a4db407e81c7151e203455540fd800e2b0a049d2b31a1901763e88210800f001c04982f9113201743f98809100e3b946dc804101a700f42ed405d81260be444c897700ba222414980d30ff22084372804081a7226417c886112ee001c0498db10f0a0cdc0bf803d0c7501766dc8093100a1fecbb34007812601746dc88050ff6001ca41809300ba36e43fd80fc800f009c00380d309ba024c02e8db9100a1fec32c95da81a73b6c069809300ba36e440288090ff60ab4555917b1451034e44c8d771509017604982f911320174660886125564094444840f0ae6502a02ec09304920a4c069800705f22264437897710c23b6c1898a850c660ab443683e3067a0dcc0a786eb0cbe196427086e101ca002c9e6973300ba211c376972f123e255c0cf42ad838e2a12124c8991111034e049889901a62224113c2932dfd034e04982f9113200f42b986c50e42034c430400781260be444c86a110c2001c113803d093615cc0fb86c50bce034c5f98720844f001c3508e3b1132089c638888917e62f84a6b4227800e38ec3b9889905f2024c113824900820a4c4028d1284935d440ac8bb8800f226417c80931c76089c35080071012201c73396870081001e44c82f9012638ec11388610d421b0c3c28331000e31c4a01944e844f1a843fd87f910420104375814f1ec1024e44c831b01250726be584aa8127089c5608fd111320be404982271582009c55982ad14aa07245578861066229cc0098e8312ee1d0c3688aab0d8658243c28ab9110a205c37784890ce226dc2e88e7105a60b444e38d390f8236b425f88c50a7226b42b642278c66024a0e4c89901264aac07ed1530c662b02049c2271572024c44c82f910c225dc11380fd066e1e1406086111772565207ec09311320be44bb89f3044e1b4401382490ef607242e686710d422a1c26e86592b06164c07e4a878dde2abca848ab28b9b222c8f4817e8493024c44c82f910c20c4c4bb89f3044e1b443c2833d0492009c44c86d1156a0be443085890b1a164c55986a118e2179c85a80cf19ea172455842498dde1e1406085cd1581024e44c89f3044e1b44555802710de3b6c5428cef243622142d783c3008219c435083db01263adc32c86e1123e249c4ab8a8f04922aec556837520c5024e44c8093150b0be4b5d897694532bac5438a29168927ce44c972f0da3221c44283df1b71089e113960905f225dc3ba8a8524c2425a113c2272c120be493090e111320c6a113d60905f2089c9309482844f172c1138aab2c12226401386d1018222146fd8db918de2af432c87a715fa2c3c57484671432312cae446d1ac120be493095da8c230f6c1ee80411b72) (ReplayFast.packedGroup 6 0x9bc0fa46bba02a1a1c43b8f2b17b6397446889a914e234644a286bb13861a6e231869a94e31a1c24587c109f6189c3e18983147e5d0a501c39719d9274e4f4912a93332da4730492390663b0c15f48b78c8a008a101c1571bb907ee97e874107ee4f5c10181fb0621217e3bb86ff14e12126380870328d91ef683888728ecf05cc05480e68e9f0f541b645cd913e23ec584415382a617aa29cc6010e9e127c4e993230bd5049e44f802706560e5c16b8c7707b214e40938173021a00246c5830a8a730e5c42f442d935a3a5a1f4cbdb1dea43521c1c60d07050ea673f8d1087072fbcb0c42c18b422ad206fc76114e5036600c83ef07060b0455b80d90c1a180455883a91566178c06f8ab5004e2b0c1f4812d158210b47c98abc81b33694160838300320cac1f783a92c32036406f8ab507d228945158a23145a32d44fb8c3b13be14e47c98ab7004e2b0c51b8c45156202d4560886921860c2c03485b90b7e58d4291825b102e12c47e88ea91572580c7459279133114e6013832b10922af421688b70a7110b61958d5506125eac3d38abb17362ecc0df8d8a81bf0e0cb0c8ab10b1a0e0c19580b507d2289462286950b722b040348d5481b30e0c1d4961915620cac2168ac11aaa01a406c8abd1f262ad42c685b91a620fa206cc383065636942168ac11aaa01a41d4961915621d9c4258a25188a03649318ab481b336941c183a90ece212c51589f7144a279c195842d15820c240d48d5501b205cc0138ac30f7a173455c89cb01be44aa2e6c019065617323dec019065621241aa85cd98f65eac3d38abb12461e7a216c17302c20b0455b83830752586455880b507d2289451689df0d92178c8a986c90d9e14dc2ae8a37188a12c442488170d2a2ad401391e515861a0c43493af04b615ac4d589ad11e22e8c135811f008216fc24d93f687d336bc6d243a99b4a0eb4560837310d228ec65a8dae85830b0445a8abd07061734ad242c18706173456083e915860cac0be80b5140619c41d48ab105822af42bf87bd086610b415d83c31e6221dc55a8695148d1ef61b9897510d21f1c51d927d1c950ea6b0c83a923310b066d28767102e280c1f48ac306560e0c2e68ac102fa00641608bfb072e2aac32387bd15690b0614282c1085a53fc0ae80410d3219b2501c3830c2605f400c832b0dd6280c2bc8bfb0a710fa66d283830c261734560817d00320cac01388a117262af43b38bf707d215e45fd961916c52fde450832b02fa36e41ed8e5b08592e4e450817d1bf6280a1c1cda5086a2ac400c8dbf05ae2aac164838317262adc4258bf7144a288c516858d2c6a28dc61d89df156a18047909139004e19c43c88ac297270e0c6d28435156200646df832b016a2e4c2bf88b5140635dc7b98ab517bf1a546a14b93a2a60e0e21a8ab115820eb41c1921f156d10d697e88450c1a2e4a1c1cda5158200646df82d715564bf41648845108621242d98c0f1586212c5118c3b1a2e488471e871b186612643b78abd194a45ac4688993086a488c2c69635156a180479083830a1e5d94aeb443595861b0c21a84b110721bc499b8abb156618045ef8065183d38f64258a231876488451589f725fa10d416484b115720f3c9ef88d113261bbc911858b0b22123cbd24dbf8e861d546198ab89b4b00645394bf7909648245124befa5fa21145c9c08d1db92d8e33682c08f7b1ef442545cd82fa006419588ad1c821732584d3fd0081294e6d2886892ef127c3bb8b771711029e3bb849f0c02029a491cf752ef9231e3b990a3175520a63f688089023221444396571fb92026a0890068c530e5c16b8d892dc63f72174c2e910d1145e04693cb1df6006c197817525fa20a4074420b87c20da411e836b01f600c428b8f251ea21c1421a87d101de3dacadd8027026e1e2c3ce886d0fda223c449889510123bb4296852f108e2d8c2c48b79109628945118a2d1362345c4ef820b166e2d145958b1d1ba2158433992a5092218a47f6898e84172ac45b18f25108e2de44258a25188a16241b4823d06d603bc2db85b900d22044933830b118e18741a1820b17ed231e0349689038520464258a25188a16e45118d1713621e2c40880b5156e2ad4559848d0ce64a04314913101422fbc27d4811aeea212a407ce3d15392026436888f157d1f46122823d1ea203ec282803089bb1374bae45dd843e08840ec94e288a7518c3ce43178bc6231a16fcc5d012e5ea204fc4530eea1ff419d8e19157a0b7c98186ff0e76076404f85dd062e001c50d80270dfe1ff439c847f0f6e2c945998b150ade1aea229c027156a114c00387750ffa4c0c37f873b05be076404f80271d06178c5568ab702da1b244ec89b10c4e13c404a4453800e1dd43fe93030dfe1ce423f873b05be076404f8317004e296452f8a6314c229b433984531d12294a229c1cf22a50c5e39c881112ed027e37f87fd0e72001c01387d107ee248c5bc8fdd2aee56ec6df880917a60f0c1f386031556114c97d831715820b24b6a809f101e28cc5c98e9d114616345844eb397da553c0204211913a3acc77087f904213c1e15e83352481003e00780309e0b1d7c4284f019c3e4eda77dd3dd1df307048cc4ee78cee5fd26c3c84b0b1a361a772c2611dd53b7623785c888a7211c5bc84531eae12a2151d16505453b6e3a9884a9d7b)) (q (ReplayFast.packedGroup 6 0x956524825514992a6e2348dd2950b291c4d88a491d3a16e408b862a94ff39745ed8b8094c33b6458a419f8bea22c457e819f10b927c66638f2886cf2ed47138df70ee60d9a4dcc46b0e3120163058f0e9007230414747d980ee3abc4df896119a91ef637f87fd0ecf1cec349c79f03e70a240f944c5912e1db43f98ccd098a2f9c47d86b50bbe3a42262c8971919104e2cf85f5000e009caed84c5100620140208fdd082654e418393a326f60efc7d096f929591316aed8007004e13142cf85f50a5e14a418385c90f3a3e843829690898b4d3c66844bd804e0f7c12192ef0f4214a4335444b88fe339217dc4bd15e90606444888507c21fe4554410b98be2222041c3dd010503a607483ad18d23ee46d892e91afe193c1338eed0302097c11b81e5050e007c1098ac302165d845248cb52e522afa085c4c502150a1e19587d8830303a41d680631dda193c7dc8db11afe060442192fd0f3e1e8c3e397530896154c02096572ef60a1c18082fb0b9210a40b092db0bee3f8c349887315851a4e5248a4d13ea277c364830595f23ef459b418181d20eb477686631f72193c1338c691b624ba46bf96190d2606046aa8313060a2b0c2628fc52ec113164dc8a7f18e10c16561810b860a042c59e4305821613120c0d6910e0a1e7c3d197530aa60604020977b050e0c14214469384ce3ee46be8d7f08223554b4887050f3e1e8cb2b984c80b335f416b864f1dda08f4a9b80590822021c6aa40e9a5d236c46bf87670c9e2a146d88ab71afe4ba46d88fb918d21a4c3b3864f1096288c61d8a2d13be3bb412780e91456393454d89f70f7a2bdc5958a6113e21f3418f8d6919b11ef672987bc81d32bfc59d8a69168a31c459780e9210235a48cf84d516531f8c5d24a9b953a441c793864f15352a1659e84c5898a2d524f8c64f16522bdc530856724091ef657c8afb0f9a3c9a3b3cfb91afe2d6432787668d2731a47dc8db125d235fc0668abd0d262d745a08b0516962c9c4258a231a2e4a9c3278b348d2735fc06692e91b621a4c59b8b4715f657f46fc469398d236c497487bd16021a4c70b47bd8f9a36c497487bd1f7a27c459e47bd8f9a4ba46d883a11646212c5118c3b2f011d9e542876718d22cc43de4c69a5d235fc1dd4b319f7236c46bf9111155e03347f18e171bf22cda542cfb915851ef67dc8ac31b6235fc3b3884d144630ecbb087bd137229fe3e68a7e8ecf4ba46d88b3d098b2c045988e25168d042e4258c3d0f7903a65aa8b3b165e3c9c5ac40cd8b3e35f47dc8db125d217dc066810b1dda1984327886b01ce1d9cb4e979103de5a9c5638acf098a37e2073c23d2e2a2a14a4e850b1a863122066cd7d0bee3ee46d880e9073a3bb4330864f04ce08f40668bb1182609d41b484170822039a066c5f70b3e11bc24b8705094244fc2718d43019a139a074c5f701d22aaa3b3c59f0216193c776866104ce1d9c68a8c12894312847854767866a167c3b38d1504ea2a1411b804127f617a2085c7050e0e31a467740e98c9e36c408583350036099c7458705182609d40744e8b8cc2099c2718e8b227e03a423782749d17304c24b92e082173ee46d881ee8117022c0854a059c4e127c3568a0484731984776864f074e4d4411c46298e32116c67742678cc23bb4327823b04cd0c7618e86289d0b1df42bd84ee82170cd40854e4b87924d4a415c08b025e3dba044c01b065e02244154e3d820a217a24ec49d18ab15d427646298ec206d462a4203865a226c0038c771b1218a41018e6a950f59442bb857d150e0102092c2d706160c24bd58c1b122a1e540928009021a362a702cfc319d10d061c5867d1da20d02412c7d31701137e233882484ab3a7468d825483d71f3497b84df03d537ee3dd91dc9b970cec6584cd18b3e17d46b9481b82da119c2b38e7919a2275c03a8c3b0f72206a6dfc7bb23f936962288da49b5f05b470944099d3210249584da589425cb2608cc111b19359e43681351dae0edc70282611a2a2a12016c02d16f124a623d8bb0876b0b5c829432182660ed4185417582ea517c07240c9a1fe389c614876f0fea24a2063c16d0642031caba80c89a571dbc2bf882c884f0574a2544138826109a0cfc52f2312067a06dcc91018234ac21a80da9a87480435e4d31811a3bb44358c3280c7018c3584c7b8d6652321dfc02f077d31a6330935698670cbcad74bf797ee2ada60fc8a7067909a61348eec97ef2ab455e8a5514e6178c9da8aae97df0cf463f4bb3a9fe372a554c0cb00825774444492b8e0224aa4b4c6b103b2359a40fd4931551056e0ad8c568f2f06f472743818e863df45094371a9fa212a082c64f2b2a0414287870512d10d5642184991f7d041608383710c9e19145d894e9237e0f5c013881f1172041411e891504ca168432188470dfe1e5c1aa8380903f041c32794e9004e2ec48df83d7020a08f448a83730c8a0f0c56183e7158221a451a8c3b08fb178c43b43719762057440f41058b422ec401e810502ba041c1b8847d034b06944234b93aec631a25b1c7b50f662392584cb3d164657bc3398027166129c67f28abe926709d42f4425593be09523abc23b00610fa64ed83e8897b39e452f447587123a1222fc6ef161909be572847515c101ce34384890dde29cc0da820d14aa004c25e8757053a1654039845f1266) (ReplayFast.packedGroup 6 0x2ffc8a9818102ca019c2568183156a1634129418382ca16cc03381811166008c04b92610eda17ec7e886ff0fd63254802840d209e51045f5418180ce454c4578183177e17ec0c0418380ce454c4578a8f02ca16cc30a8ca109fa008c6b18ab9156a1bbc2c6858310d22abc51d84670319049609289b483032a3c52a8aad1a4228ec6f28ab282cb019c5149152821740d403d4067a2a6042c0338897199e05943bc8ecf0dca060c16b818104063dac99c839f0af658da0c1c10b00ce225c0b28ecf0bc61de437282e305aa2adc55581831a461fb444b80810832132a0c1cabb15722acc0c18aac8407225c0c087790996377490841659fa20594033810b112e348c3f6888702ba132c691854b0aa2225c3f68887199e1e743d098090e0e0974a5282031245059603388971fa2348c3f694111fba3b24443410ba2a6019c08582d502ca113c1068ebb1d81113e44b86ed1d6e1fb4408420d80ce009c55a858d09a6249c48f8a3b136a348476c8fd1083e29648e68adc82cb042c16a8067004e2ad42c68a9f0f6e2a8c44b8ebb1d9e5cbc2a6410b8f6e2acc0b2810b157a0b542f1820d1bc62ae2106caaf21ca2ab20b2c10b157a02d416a8067004e2ad455b8ab302ca2a7c8e6820d1529059655b82d50bc6019c0138ab50b1a34841c5844f1d1228ec51a8a3f1c263a744c089df02ca374c313862b1b9e309c82c853b308e15ac8ed89ab122e038a106cbc3254d042e5478a5505aa178c0338027156a163455b8077238a26d474e8c071a2e260451d8ab90c563484556889b021608349128aab1cd636243e38ddd026e2acc68c848d224229cc24590870e964eaa085c067004e2ad452a91c51d3a28ec6908aad066e226c2c682d515721bbc3db84d3157a3b0415e810b1cd60f647a78ddc85ab0d6416a806686b3219c3b695a685ab19247e8417188fe532a023c58d147628d451f8e9d1302277c2dc862b1bb209e4023807a824b30ec4c08877024a21ca09ec6771876260443b8bdb27be18ac0a08d10824b2f6c313862b028214fc68841158fd63f42071c047022e03da033c067156e2b0c0718ab50b1a19dc08a8aaf157204e43778749136a3a7477a8e870f821f0c61d8981174621dc5ed862b02822e0208ac11500ce04948a941399db22aba092c8b10eda3f4464787eb192a20b440a946103be06743d040e38b66008c09280e322a5049608a85b322a6025c1ac8aaa822b019c5578ab71586019c09c8ab5024a28fc4ef8a3512c628ec74e85b3012e5e2c555811508ce430cbd492210b6e16fc41e8591155a0dec2e74139822a2b0c2c68677155e3b644da8c451d3a26044ec8a3b0c561b24434813904b62f6c9894115948e28dc0928115156904962d988690046025cbb880e32c2504562d98ac3148e28dc4348a491d3a19dc76c87b715ba2bfc1c59445152a2aac07188670b662b0c5238a370cee188c4348373149a277c5248e9d1db20b5456e8afb0716376466b8a9514b62bd409e812481f7291c51b886914920d141a4915b2fd1019e55b8ac30b66019c0118ab50cee125407d81151f6251145708cd715cd045655b806722a6205c56185b300462ad433b858d09622aac0b88a3b146a28fc61d898113be21cc43b8bdb0c4e18ac55c853f02821bbc5c089271232014c07b8025022a27c4365417181f6454c43484dd02e10496199812489bb160c54783331e6505c62d9806700462ad455b8ac310d20dcc7e880fb0cee1a6c43f8a8f10ee4ec416b83c30d720dac11e879525a503ee2d980670046125435b8ab709ba454c3bc8ac3156a19dc1f78c21116243940f78aab118e21cc43b87c7078620bc15d82b5155221a41b9882d01f615ec2ba842502e20102554c5b30b1a35b207dcfd11e4a20b42bd85750062010407d815f06d602bc03048c78cee16345248a47150a3a7451b85b910d21f04a7c80770d2921fe5238a4d13be2ab43dec6c902da1a5224ac4dd00ce1ef443f8ab709ba019c3de91530bfe3a4c5e38ac30b66008c55a867710ce2954556849502da384c1b98ad290ff454ca9d955a8f7b454c3bc90e512222ae45478a73155a1d2c469458387162ab2033d1530ee613742d980e303de2aac0338fd089bb219c43f95a70f7a2adc56185b30b06025c55a867715520b8c3bf82bd1162439441787c710e6292474e84dc90ff2aa4a76869a8f7b16cc2c18097156a2aa42ff87bd1492291c74e8a37238a348443f92b7155921fea7692cc8f7b1ef455b8ac30b66160c04b8ab50cee2aa4bb085ff256e04f434d47bd8b66160c04b8ab50b1a2aa41718867014e231c75487bd191e21fcada458395522adc56188670b662aac8878a4715ee2bf433b8ab50046160c37f8c6295fb17fc5618afd256e3eca57ecac3118e5d8257bcab71552388c51d8e9d0b66443c4ec89c305c61dfc2f196352eba33045594aa98b662aa4011915301c62a3a554caa9191e454a554c77f10ce2a3c6e288bb156e2b0c55a877f0b66038c62185ff155a2ae42c68ab319ae1aea3dec2e32a7d1a6e171955a8c93027c3de444f889e2ad2095c12b030909565608255177511e63248ab484ab2b0432c8ab104aa11e452a445588aa29e212ac8a50c2a001c06091f12d8a2b0c98e96ac81ab12c434d825525da2f6c73f911501a9231e46388bb21ad1a6e4e18d1b188a29246e9869b0b71))) (q (q (ReplayFast.packedGroup 6 0x2aec0e590df15650f7e55680c1157a2ad455b886f0946079c3d389a51576072c37f80930e761f1c62e420781822af455b877324b5045e0608ac100ce2ac41ef8a730c1e2ad49ea8cb110ba3a9c5568313066622bc5618a8f20e2028c51d8a3512b630ec4c081b5071621648a182f7107a0b34315862712ea045c29f820688332abc0608ac100ce2ac430793d5155a32c41998a8f071621744578ea715860c4c1ef8a73036a1d8c3e187c108322ad483880a310b228ec51a883d059a0b3c4ad91bb1302230c17b441981822b040338ab10c1e3a9c5618cb106264f545568333151e217455783df14e606d43e087c31fa222bc55b85a108322ae41a081ef15662aac2e0911b2a020f845cd8c0087c308f4a7443df8ef6372a1dec067077a2ac203fc067156201fc1ded52f22a501fe433806715620f7c556860b077a29cc03f831306662a3c051838b036a1edc51d8a3510b22af44f4895b1a3627d461d87791fa20bdc03483e1157210663f586ff0d2632521f0cac3156e3b54167883d036a02d465e874b22564f7c6ce845b0e4a172489f843722c6176455943df83f2569a1b2c9db1476292477a86c710d21e4429094f886b720e4376845c866b6024b2d431587c20f7c02087f917ba15443d0835b10d90c1e47d8ee285df009c3f685af102201043828d752d650b8624f91c085bf5c341b2417b8aee15f445a984b17f631ac0a7817b19a6131a0e4c1c904a90b561ec8e7b0ff201040bb91990cae0aec217425389e6189a120c3351ef5083651689df144630ec6b742079a4228d44c08877079a2f6c1c58a7f11ea246481f862b01c628cc16780f681572b0c1038aad00ce02ac4208845156233a48b1820d155609049288a4684834ec4bc340ab840e0b8c0338ab10156030c33885e31892359418340c3840e030c55640ab840e2ab405585e30187348451f89df218102ae43382070efe217445d8ac305c602ac7e88b2d17621dfc42e88bb2236030cbd18b9907ce0104a8082b3048609043bf94e3043620c426784d7180a1722120d70b1ac2350cbc785e88187167c06185c917ea14bc3358129179d08365618345221e291c7d94207955a072655c815522a6191455a81b91452358c0038ac302cb0e2c5398aaf036a059469041b982aa060630392b522a505fe72e919f11e1059618a86ef147628d44f4895b13ea30ec94a82ef19e63974392415580ce2ac20a6caa100ee299a080c6870dde301c68b89810b2a580cb8193890c4e122c75140fb840e06e2056c7030e02362c6044067a2a6019c0c088af2d8a13fc0b280fb108205342fd8155020202b401e86a326f6513a0aac8410bd617a434f937a8203060403384ff000e22bc0a685fb02aa03ec42188410b665b140b28867158646ac0e48101007e00ec9bd94bb2f96179c18787090ce20dcc4348a35187653ac43b8243265d04062fd88af020215dc0bf41c9915e13fc63080230cda070a0bfd37b008216a4a36414d80ce060445781550b6613fc0118c6110ce05fc42e8241089e15740a688330cda0afa0bfc067030213fc4578c610b66008c07d81551fa21c140bf8419007e1fc4106882f0a225d020aac0fb02aa1c1c7e8415581f61bb40c08e930b66019c27f8023156a0cb4003858d17aa291c457884318c22b0c12981c91476070c52940fb8b66060403384ff00462ad42c688af2d8a31840038ac301f60cb4749825314762924434837303923e54034815524c6070c4da8309059261220e4c02f057639f40e483c31cb259420aac13311fd03ee07d815502ff019c003818109fe17ec2d98023156a22bc6308ac31fa21064106817f15562ab45719444841b00bc2ad417f85ae31842d98ac3267236d4bd5823d2d7a0afc034882f24c61f1c4da8c3b05bd055607d8067041a15742be8577008204dc120818100ce22bcb628c611fa205fc7e882d500ce060445796c509fe0b8451a815485c33a742d98023156a16340b28aab155e25bc3e18d4f14a905560c08067115e5b14630886710d20dcc0aa863885ab060403384ff000e22bcb628c6110ce2b0c51d8a4910d23f441b9825b02aa2aacbc590e92f520e1465687c1165109060c0806709fe001c2d980231586094c16a8a4917b60b7c3f182e0841b03ec0a6818100ce22bc63082031fa105360c0806709fe001c457885d0b66008cb62816515861f1c410810105be094c5244101841a00f435186eb029a0404bd9420d80821a7c39040fb807603eca808fd081f7060403388af01f60cb474982b510660726374857d1e8903ee01d803f0302019c27f88af2d8a059410685fb04822de407d8671289e07242f440fb80ce001c0c08ac301f65be47d940fb8b66008c55a858d0302291c4d8862b2df203ec5554241807600fc00680ad095617ac1208fd0841b0834227c067030222bcb6285b309fe008c00386c104d600ec16a84190aba1c8216ac067000e060427f8165115e31846b185b300462ad456182531476292443482df04b61f0416a84672b9226ec69c8aad09764e5c72e8543174910660338007030213fc0b288af18c2358c2d98023156a2b0c42d82531476292443483730b1a0b54c2393d085ab163457d8add0d762bd2129cab50b1a05942b1420d80ce22bc7e893db105d080e3cf94571065063602085770d3e37f20c1c00b04e9060603381811166) (ReplayFast.packedGroup 6 0x24e3bf8aaf0ef62af455c8ac301aa0e8402d8ab280ff1dec19b80da80cb025c0498a8f00ca2ab405b88b100fe215c30780db98a2569a049c07f012e024c20382830ef2036cad34093812e02dc03f877b157a34c4ad24065816e01fc42b80970c1e01943bd880524862af45578ab903922adc3db8ac1111e016c1e08ac280cb50cc53982e300fe02dc04b860f012606d456087b70f861f04aca8abd112e22bc3b6877915862adc55c8065155d01fe04b860f00fe218a049ca73016e0304bb382e328660fbc55e82a1111e06d408b875d1586229455b809702122abc3c285670dfe193c0498ab51566290c3e3948f1dd9042605b885714e606d40608abd0542223c56188a5156e50cc04b860f14362ae4084811989463f5a084c6ef0f9a1d745248a4b13d224dc4fa8e4d0e3207d44e5881d08b6004478a40b7812e183c42e8109155e1de455e87b71582545404b860f0c9e042455790c915721bbc6968a8f17c629cc0da9027155a21743bc8abd016e1d0c555917b143234544ae8d67179a099c4208628821302dc04b90270c1e34b45f1885d02122b04060864f157a04640b2c7a71576545437f8d668233030425887848213042455c84b1012e183c42e8d2d151e2f8c5399027155a1e147e881191586009c91f8d23156a2aac3388307156612247444119812e183c42e8d2d151e409c5568be314e61f043e1810909623f440da8ab9016e2adc430831310de01961a081ef15662aac2cf911b02322ad403283e1173633ba08cc74302c9042604b860f06b2217205bc0970c1e34b45479027155a217412a83590391025e5588067158209540608ab7157a02dc04b88610c2e180c55785e31566390c55c8167006d039e3dc902a806f2ac40338ac101822af412a8ab70ace2acc8348ab5006e440204bcab100ce2b040608abd04aa2adc453888f155a2b0c04b8ab900461d1406a87cd0dde2ad48388aaf0b1a128ca768a49148e292c5278a7313d227d433d89b11c9a236c15087a70e3233844e5862b0c4e1ee440e87bb03d214d421f811920d5025e55880671582223c56180b701822af412a8ab714362abc2b38097156a41c43638cf90271025e05b8ab100ce286c5578ac1114e2ab444780c1157a095404b82591556039c2a482d881cf2b0c55b85670bc616b206acac31562019c56080c1157a095455b8ab9004641c483040b79562019c56080b7111e039c19c825506663a7c5588067158202dc44780e7156a095419d80c1157a2adc06a8aaf0ace10bc834878508ae2aca06acab100ce2b040608abd067629cc3ae8333151e06d405b888f01ce2ad42c6825506722ab41508313156e02d425890c915721bbc06a81090e3227b44f78c53127a16f40fa8079002e1ee488688e082131d740da82a108c611a4084893512f207d400b88df11c6230469d807112be1eec474811902d60e24090410988d2118c0bc87bb172d03560da82cd039a26947048934816f2ac40738ab500ce095419c8aad1582030455e833b14e60a841998a8f06262adc05a8ac320e2113c5578617036a1d7408b81c5068a34ec06a83870712042423488e5016e245c49a893b1362277c8ca82c701ed042655880671582030419d825506720c4c19980e7158641c42278aaf02121bd405a8aad156a185c55e8a7305422a3c0da8117038a03541b997670eba07ac38c410986260ccc5478ac3067629cc55880671582030412a833901ce41c42278aaf036a071455a858d157a1d7405a8aad0c2e0a8408b80d5070e0e2408482f306e634ecbb391dd03d61ee438c86f3172d07ae55a8ac31562019c12a90711582030455e8ab713ca27b461d898118a6128c8ca8dd301de2acc6a08b790dcd042669d82cd05ca47742de89eb269103565478a731562019c56080c1036a34ec56197670b1a2af412a8ab702120bdc16681eb09464ec438d86ff0ee61e3406a849f156507ae3ae81b50b1a292452391bb13621ee43dd88c2838b2ac4033825501ce41c419d8a7306720ccc54783131582255c61d8206822f2ab45478aab2f165cbc32f40e79562019c19d8255066600dc547407f8672183c42e80e71582045c01381c5117601fc20c41c5915e454a08bc0e71582045c8a940e78c9e0cec30780c10f922b0cbb38abd01ce1f1c3e68ab90dfe1d9a073c60f10ba21ac30787c9158628048388ab506662a3c19c8aad067629cc0609767157a1d740da8ab706263bb413381c50d6207ac0738ab909460f7c3778a471556380411e82c9176636d2073c2670d621984776860f0f92280437f8559108e039c6e6847719dd07ae30787c9158628048388ab506660ce4556833b14e60304bb38abd0eba0a8455b8ab303d6290c50886ff03de15745578847155634fc5d8444f95862a3c2d98a73155a12c40608abd10ce095455b8df113b6278c74e88db22be2aac04b8139156910be19d8333151e030455e886704aa2adc2b3885d0c1e180c5588ab3006e41a455a4037804e025c5618037155507ae060886704aa2adc42e88630f92229c199833b155a2a3c0f58ca9156907ae5598ab9157a29cc3a882a115861f3447984a3149206d40f5898487bf030455e860312221f24547916d1585081e55a8ab710de030455e84a312ba235c4af89df155a25644bc915f1556081c38d80b507be2ac42c68df1155e185c3d389a501aa)) (q (ReplayFast.packedGroup 6 0x23743b6823e806f00dc03f8254806f016c03285e30122205c04b80271d0600dc55691531582223c06a8ab11b662fda06acab5156e016c539806514aa505c6ec8a8f13b2278c02b89b111b62aac3159529068e41ca01bc097004e3a0c55a809100ca29542f1809300b629cc1ee889b25622aec06a8ab100ce2b047c88aab006e381c5478eef2eba5cbc4da8acd130206c40d58d80806f024404b80d51136016c01b8aae81ab205c44d809307ba4ac497495da812f024404b8ac101aa205c2f18ab32c6a04641f794a1156a31e4561805b00ca07bc092975c82332ac455b806514aa2ab408b805723d62a3a08bcaad1586016c53980650232295206ac09715822b0c04885e3156e016c539806514aa035402b81171c0e2ab408cd78b2bf23eca08bc81700b601949748bf681ab2b04048881700b6019408b80d517ed045e50e8c1f1b65025e3db80918bc6024c02d8abd01822b0407080671562025c0f78aab020a2ad47418abd01822b0402d80e1012e2b0c0338ab1012604dc38d8fd10f160244a218a350145025e049805b00ca225c70c87f32a8a0cf2049c093157a025c08b8ab100ce2b0412a88a729422adc55a811921ae4c3c5578ac320e22e1208cc1171562019c12a8ac1012e019408c8a8f1c0e186c02f41199566045c558806704aa178c0328a55156e025c56094a1156a024c55e805b14e661146c989bb137e31145e6896113b237c46e78aaf0aba01dc3ae81b52692346422d8170822f025c04980db957a1edc06ad2e9158102de19685f518a2569204bc093012e454c12a409781262af402d8a73155a0a84032801d14aa2adc8a98ac1012e2ac405b877306ce287430587c915660cf4561805715565e2c71f917c816f025c5588093157a016c5398ab7155a019452a8aaf17ee4ed42fa859f0ce217a4bb38c571781025e049915315822adc5568abd00b629cc0328a55012e2abc5fb809f8f4e137c55d828d1585025e04987732ece1bfc091899e8127016c03280c10eda2fb4560806715623f4437f8c95200a07cc0708091067a31fc50e80fb0f4102463b68c9503e6401437f8e9503f217d407d8bea80b7019452a805b01262adc04885e3012e2af406081cf191e2b0454785571559025e0328a5501262adc0488ab30bc6016c3ba88170f6e2b043968097155e027c4028bd71922182c4478a8f158602dc06a8ab522f61bfc42f803d01b611fc24c8f551762346c6748a492761036ea4882010e79035671e8258816f2b0c5568aab2f16415204fc093156e019452a805b0f6e2b043968aad02da024455985e3013e2a3c1028057111e1cdc555409f9562016c3db8ac10e5a2ab40488ab30126178c55b806523d6295204bc093156e019452a805b0f6e2b043968aad02da02442f184b10ace1b344ed8e9d012e58d430d91e32eb9025e02d87b715821cb40498097040a193c0b2409780b6024404985e300ca295455b8ab30ace1edc560872d155a05b436689d71876276c68d89d9111e2b0c347917d09022aac02b8a8f0c9e2ad47419285250246dc1e589f28123016c0488ac3013e1314bb3409190de025c55e80c11582019c558809300b60244055cea91fa1025e437809300b61dd440b87311562019c56080970e5a2ab204bc86f0126016c3ba88170e622ac40338ac1156e019452a8097151e015c2268aab10362aba04bc093156e019452a816d00b61dd440b8731156201dc04b8aaf0ace43f204bcab101262adc02d877503ce019452a84b10bfe127c8778b770bce276c3388dd8812706e412a407f80ce2ac46e4915280b7024c02d8ab70302095202dc09300ca016c560807f016e17d406a8aaf01b62a3c04b80aa81b7016c05b8ac1022e024a06ac0930bea035456040b780ca295403f8aad02da02dc02d8ac10d86024c2f18ab30d92276c4ec8d1b146e5dbc64880a280ff02dc3618093066e323c03f8805157a178c5598aaf138a5dba05bc6c301262ae405b8337191e201455e8aaf00fe178c7419061083901fe19b80930bea01fc63f40b780b62b04361809300ca02dc2f185f501b602ac12589fc81b7016c56080930d8602dc2f185f501b62abc04b81178f56454a04bcaad00b62b040328a55151e028c04b8a3f1d4e277c084ce791579036e04980d580ca036a05bc0b701aa2aca06dcc91151e0ef405540d5812617d40328a55155a05b402d8ac10d86384c1c58a8f066232443d5841313f902de0328a55155a05b402d8ac10126172c7418e130c720e2c547888329d1016e361809300ca2954060805b0bc602dc741802729422b0c556935f2ec102de05b92e9012502de0328a550126016c55986c30bc6030455e8aad02da1b244ed89d71a3630ecbb78bd7111e0462049c06514aa2ac40118067156a2b0412a858d156e024c55680d5155e02dc54794170cee28542f140b79562008c55a806704aa024c55680b7156e019452a816d158203046e28057111e1b6456140d59562008c55a806704aa024c55680b71582030455e8ab70b1a019452a80d51cf2223c4ed8dc5131502de0338ac101822af412a8ab700ca29543bf8aaf163204e2049cab100ca019c12a8ab71582030419b8c5124fe1dfc049861b083e5d9a04bc77f155e1dec55e8ab900ca295455681c9156e1edc0b685671582024c013809700b6455c5584097956e178c5598e831821) (q (ReplayFast.packedGroup 6 0x8c5398007157e2abc30f96a500b62af42b38bf1145a277c032c7b715823ee473b8aac80b7001c55f8771113e224469b9317155a54c45608041109e3a043574053804629cc0038abf0c0a2abc02d87650ea62af40298ab880b7016c55c806511262b040118a7300a6454a032c6ff25623a64b2b8db880a71dc444e805280bf1964560405b8be22acc3028aaf091229540038abf00462e9ca9880271d062ad4b3288d9144a28ac511809d13ee345c37d8c1900af1bbc671827d2685008e0038abf0ec2015c7dc8aad0046183430285f314aa2adc2f18e2a8047001c55f8023157a079c02b8fb916d62ab45b98a231a2e28b40138ab5155e016c55c8659156e4a9c55988990bee295202dc7fd0dfe1a4c51c40578046569a029c6ff0811008e0038abf03ce1fb401185cb0bee17cc2f88a551fa62abc55b80131baa28945168a371226277c0288ac110d2051c3e187c119ea2e8c48480c7155a227c40440518fda2244a8a941105de221a011c1e7004e2ad40038abf15663a0c01184b10c1a181452a8fd3156e178c8858a251446256468b9281171a026c01b8d7f25ca2244a8a8aad151e28645554037944a26c455b8ac10c4e1f04222813a8047009c7418ab30fda001c55f876103ce2ad40118a550c122adc2f180371446345c95297d908fe1bfc34992d4806f001c8414023955e2acc40b8007157e1d840138ab5016a375430f8a2b14461b0c44e8d3913ee345c34480230ce21a1474c8ab90dde122413e8b70804722740138e8315665f642e88e3b2562084474c847f02ba020420a400780ca295402d8a73006e2ae401186ef0e9601445618027000e2ad455b80571582017c2fa860b1566178c7418aaf09124a9c14e8013136e270c4e381cd1fa226c469c878b0f82189c3158dad228a13ec029900080bf015c56080511586001c013803715721bbc011805f11362fa43db8abd2a5e3f444148aaf278e2acc2f18e832e5e542202fc0511586009c55a8007156e015c56080371572016c011806514aa2ab41de87b702da2abc55e88971fa217545df88611a462acc18186710c72384a02bc0511586223c01180570c16218402d80651f72223c507405781822af40288ac3111e001c55b8027156a008c01b8ab900b629cc0328a55155e1e1414590931565014601b8ab900b629cc0288ac101822af412a8ab710de017c55a84a3149227d4b018a4f11b629344ef90710046019452a8eed049e019c55681172a5241cc7db8057079a3f541c48a8e80cf014456092e90045017e0288ac10c9e008a028c05f00a200dc55c88672b4e22bc9558aaf00461b0c3db805b14e61d2c032863b151e191455a819f15663a0c039405f80a200dc55c88672b4e22bc011860710c20c4c7e8886f00b629cc0328a55155a21543e1805f0b461c14b7c8aab2f165114bda863912723b4c3f08a41027e236c3e080d680bf014401b88672b4e01940118607115e4aac45b8ab500be19c434382c32b79017e02d8a73006e2ae45568cbd00a2219cad380650046181c42a88af25562abc43086c31fa21edc3a586ef14aa3a1ca228aab06062acc74184890daa16544ca8b7080a3008c01b8ab910ce569c7e8805b14e61d2c0328a55156e0144557860b0ef207e44318aad178e0cf43e18cbd02da449c55583031566178c37786c91c26276c4eb838f13ea30ecb8187c11b462e92028cab7004600dc55c88672b4e3f4402d8a7300ca29542588051156617d40cf8aad178e449c555805f0ce242fc838405f80ca2954556816d00b600dc0618e1318462a3a028c0130e961bbc244866905fe165474387e313ae26543e18dad00a244dc6b488f080472ac403382551582030455e803700462ad42c6805f0bc601fc06a8aac80ff00dc55c8ab100ce2b040328023156a1bbc2c6863f1f222a3cbae96cd1555017e03f8ab100ce2b0406085ff2ece00dc55c86ef00b629cc55880671582030455e875100ca295412a8ab700462ad42c6805f07de05b404880570db22b0c06a888f0ce219e433a94db110a371c1e18293286254a42f6897b08fe3a744fa85b70b721c9c231806d210d024602d80651f1600dc55c86ef14e62ac40338ac101822af43a88a5500462ad42c68a8f2eba06d43ec405f9562019c56080370046095455b8ab50b1a2ae402d8065155a017c20f975d158626d40f7813c80ff2ac40338ac101822af401b802304aa2adc55a858d1572016c539806514aa2abc3c28c93078e12bc556403780b629cc0328a55006e01fc5568091155e025c55e80931562019c5608255013e2ada049c091155e016c5398097157a01fc55680370126019452a85f50b3e0f9c07e8ab722a622649da8ac112fa5d9c33883fd2a521bfcadd84a52e1e5e2a04bc07f006e016c03280c10eda2b0403380e117de2ac2048c07f006e016c03287731bea0cf404880c101c22b02048c06500fe016c3b980371bea113419e407f806e019403f87732a762eaa03fc093006e01fc55b805b14e6019452a8aaf00260244453889b11622b045618abd00ce1da42b38ab10bea167c05b8a8f012e130425f845b08fe172467391930bd5025e4cb8d39221e277455593e7020a2ad2048c037012203043b68ac121260552048c037157a024405b8ab100ce18fc5604091955e016c539806514aa2a3c5dc80db156101fe64085fb1166) (ReplayFast.packedGroup 6 0x288c5578d171b1a2aca150c7ed113a1a94442425584aa2cfa149c26f215624e47ff428d800e009c55a8b230b262c24313428b800e2afa142ce7317e50a0e0138ab5109e288c68b8feb15c2365454c4259804e2ad48ca8b14801f003c3cf4255a5022c92125cddf14d908fe2db85b900ea477211ac39f046a306a11cc00702c65442116cdf11579056e97e8f21092e056c60a42298602344a104c5131751081e0b58dfe840b179c0ad85ea815b210c05642018d023a1a0cbc197104d07e6104828483eb1b1c3648567169907ae21c851b1bb507a60f9959d06d9073ea8a886b1dda08f41b64153847a0da41b6884317625c545cd845102a507266b985290f3907165d4924c83733d9401841b1a33e29fa0d5ca2318765e2c6398ac2833f0c6490741818d8e174429a87ce8187472416780c282f31d1c377831929e6095c0db82cf10e24dd4462843719c905c63d882791bd5059e41c8711257905968ee8e46802f437474b801707f607d20b1c08d2d11055667e823d1dd9051e3f68891062a221a09cc1b504e104965128a23146e30ec473887282470af43b88f78824322549848cdb1d99047e3a386ef144a279c60181b5145634e44ac8c4508ce047c00a831f2eda366c737411f8e8e1bbc51289e7180606bc0db8a2b1a72311423384c10a4236a208cc4670dde41dc6a38a25036e06bc116410584b625ac4d58393004a047c08e8104822f0e5c16b830f06160ca40e141098e0a1e72082c5bf08ce3a5a007c00f0f3903f644f80fd1fba1fec98240fd913e4c2c2e640e18cc608e206dc7c31b4d035e0e08eea81ab1ec43d788e4818f15fc44e8c388187165c4d9400f848608f43e880410a064da400740c1857a0ca421540bf914231bca638d512a4502f60be86090cae386c5fd8e330706008205cc6ef19e6369a05bc0190113183404440a385d2370a04fc2bd1ca9027608f896c8137213c5118ca714422e9204bc6df093e2de42f74093945a277c10690c31a2101fe65a820d07d101ce15e87eb197e0eac1aa8ebc80cb0af42158c6b1e26053c5f6405f8046017c30686050be6016c511959514aa001c55f8d8f151e303c280405b95765d9c0138e8300b62b0403286f1123d016e55b8ab3000e2afc0138ab51302178c7418a551bbe189c55684f3113e016c425900d0e8629cc15e8c971e31017e0138ab500462aec4378007157e2abc03386c30c1217c452a8ab31d0601cc40b805f00fe345c34486f1012e345c88a8c070072282c3f487530912024c39440978f8e22741358ea48127247c0c793431baa30bc5b8407f94aa2abc0038abf1446024c55c8cc3151e5c64acd405f80e6019c2f88ab30c122abc0118abb000e2afc02f89c71a2e27dc0498e571571017e0338073113a009c2f88e831566182452a8aaf00462aec55a8007157e1a2404b809b00fe027460389631302395c55c87f304222aac02f80f1070a18bc31584f709ea19c444583c306a20d4c16982d104522e0a04ec89d004e3a0c5598a55155e2ad40038abf1446024c55c976f0ea638dc6618e570ce22a3c4fc97191582024442893fd05aa02f405c8aab01e20e14090409b8cb21ecc56040978f6a017a03fc027156a019c3048a55000e2afc2f88ab300e6205c74186c3155e00a44d7807f144626540498ab90ea6122471b8c190ada12fc05f88508127288c44e8a55155e001c55f87f31baa29cc3b88f130123001c8d0407f80e6001c55f802315762abc03385f11566301c72b8ab90fe62274a91889d0fe63234108888502ba0f8c36b8ec280e7008c55d8abd2b461964033caaf00462aec0038abf156e019c52a8073157a1d942b3807f155a54c44298c0b145901fe3d48fb9158101ce00380670c3e008c55b8a552b2a001c55f889125ca35fc1838a8f155a2aac6c78a2f11b6452c1e18889255e3f72033c023157617dc2f180271d062acc55b8aaf156a001c55f8037144628b468b89df254a5f6423f806714e637c455e87710fe61ce4376875f0f5a488c0328ac080cf2abc0038abf0ed61bc43d69223158256ac032d2e511225454b97405b944a26c43c7813a806f001c7788abe8047001c55f802314e600dc304860d0bee2adc55785e300a2014e4aa8a2d17e101465578027156a01444ed8e8315664a94bec847f0ffa1bfc39c87711ba22af2028caaf000e2afc65a8bf0806f008c5398007157e29540298ab700b62ae401b8aaf0c3e0194421870517e228945168a2f196a28dc4ef88db00a22b043db8869157a1f0c1b980670ce23f7436486c7226e09ac0b1855f11e1019e3f6859f000e2afc442888d113e0f0c5569531014605b473b97bf2d6a4a5c2014051800e2afc5f88a2d13be3ee40288109155901960038abf0ea62adc5f88a25145a28dc4ef80670ce201cc55e856700c901ce2cf8007157e1fb402888851582227cb7680a32df218e2033c007157e2fc451689df00ce2af43f68ddf155a227c40840679a061edc0b68073158100de029805b157217cc0138e8315662adc52a8ab500ce288c5168d1713be4a0404d80371f722ab40b68d32806f2adc5598a231a2e4a942f184b1006d01ce7dc8aac80cf001c6db8abe80b7014c55b8a55004629cc0138ab5000e2afc3fe86ff00b6327c3bb8ab30e721cec23f849903b24a944aa8a2d1b1e2a3c97e835e80b71bfc0298ab714aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e4890832309164b2a027d4fd1096289451689df009e2cdc58e8b0d0ce61ef2027d4fd2dda0e341c78373109628940728a37127236544d88c450dc21f0437788e52446245c164804d09e21e743d087070e0a5eac18780691b162194027404d8c4e18bc0a19454804704d402b87ed009a1c142d19713004e008c0e44053800e1c143ce850b09e200340138ab516b62d1c591828d05fe1bbc2c989cf1306003c5f08927147e0b24913404d800e07f40a8813500ae051c3f68027156a0a140268053157e009c55a878b29fa36dc5128a2d13ce26c418089df068a3f0c02180e5167e2c9459996630d921bbc2c986270c561c640b581ea81cb289451b8d2115322a74bad82d880a701340138ab500ae04d40a3815103fa0a142d983ef0fda21bc40b805301ca3db45128a371582348402740e5800e0fbc59e8b5b16125bec6d78a6a80a70a2c0138ab500ae04d40a3815103fa0a146db8a231a2e01340138ab500ae04d40a3815103fa0a143f680530efa006c3068103025e1e743838c1301c904be3be812f0a4e3a12097c511293a3152081c84123961e7423985110a8e5902072c60d0036009c55a85c908e619ac415812f0626039404c825507de3654407828280a7014c6ca8a99153a4a9c54a404d804e2ad402b8135028e05440fe82850fda205c97e804d0516040c05b81630e8e0dccb768053ac92014a081c027156a1fb402b8135028e07f40a88285102e0a2c17185b310de013e0278b3f1666092a027c78b009e2c6c53187470dde36dc2c983252dda28945158a231cc20e3c1c689b113ee345c56787c111ca30943448fc3122e2684503804301ee040c8c7404f809e611c52f87471b6e0c940b68ddf2dda28ac51681b30cf219d41c7838d13ee244c4ef88e911ca1b3c48088f122de01140cec4b704f9013e37782ee809b001c0138ab5050a16cc0268b3d16b62c8c5848a89000e164c377819d0086013c7e189c305862b5a0cec5930f821f0c11c88e5122e067424592a51386346c51b89b113b624e431582ed01ed067647489890e96164c96388c9039a0a74235819d22564d5460c4239871e05ac709419da58e23a48b789890d8e11ac4e989da809f3fac2c9804f2242254c4c1862a8207122c08186f8809b53f44258a25145a277c5118d17145627dc46b89b1004e2ad4142819d167e2c945998a8b0d921bbc2c992a5184a4a0417686c7064605ac313862b0916013428c92ca833b001ca7e92fd07de009c55a96ed06e608e40ce8fc32d225da20cec3ef29fa212c5128a3721560a4c0ce42898d625a441524239a5fa08e4bd5879f0e0e0efc0e14285800e2cdc5a38b49163a164c3398d951bbe2a7c53292fd050a2a0ca7e93a72dda289451187c30f820e3c4d88d1711ca04ec315912123e90a160038b47016e058c57d83730ebe5bb20fec1fd00ae009c09a866483fb07f43f68fc316f20a1416b8f9f2f7e015c09a828900460a967c085c885132f4c63d84bd00810a16003828b026a051c1f78b6d1582316451b8b9483fb07f409a8ac083ff095c15241fd826a051c1f7815105163c645128a370c7221a20efc49b0c02179a0ced4fd1bbe5c345368e6114ad05463f6819d1f864acc0a88bd32aee077c16a41518fda06747e186ff256602540a880fb230e077e3b881df25a90546003819d25661fb47e180950dfe051c1f7813500ae009c64c8d4d0ede3efc1dc849917c24b9ca4e8bb11eb2223465f8d010a4a0a146b5815103fe07f41af8e8506c6187207dc0fb0e71067604a87ed0dfe1e7c01382f7209e0a240ce802f293a320c802430192b20fbc5d78ad91516286455342ff800e2d6c56b828d17f224e217bc007012a1bfc09a8147004e2ad46a692d524ae3254228854f0e8612a417f8b5b15ae2c04544893914763a744ad8ed914322c4c17b8aa485ff0fbc17f884b144a28dcbd692fd27d224e45648ac72be60b9217fc027156a2b645818a8b17e22894622895914c2286455382f7a5fa4fa216ac6ff05a9014e59f8b251606014c95242d5a56634dc02042659fba22047a14147800e04d416a8abe826b1fb40a3889112fe04d41d782f7076104d644882ff028e1fb40138135076e099413083350f3e1c146ba87a085ff22440a387ed1a1e21b48e382f7910e14a4a5342ef85b236da172c75f25b90b5655682d501fa0a840138ab505ca2ae2174d16f0d8d0b963778db715822acc16cc7c102750b5602b8ab6858726c43158a3706b621a41a489b2854303f444f80570fda33c464e95450195040e13e87e680af1fb402b889d110d015e02b87ed113a2ae437f8e99282636e202bc007157e1fb444e883f07860a845f0810300ae15fc161874310590b0e1508be115561fb444e883f07860a845f0810300ae0c6c38d857f15822ab431c8c89133202443be801b0c264d1a02bc31b004e2ad416a800700ae02d455f8aad0c723a0c5558aaf15661bbc3a388511966122475a8a2f05862364762813f05a6236c342926f1b390b560038027156a015c05a8b6d15822afc74186ef0e8e2dac4259223144a0b2434a8efb1561015e02b8091800e54cc55f4057800e0b545598abf155a18e45558a55155e02443778747196612245158a2305863ad446c813f01763b1469c89f712de1a1416980571b5a421a16ac0070b262c8c5928acb15c21d1ca998e608587) (ReplayFast.packedGroup 6 0x1594286807905d600a49ba88191326118c2478ce48a1b16e42df858d08b61014273905d158504fe4258a2d13be288c61d8a2b13ee289462291110626058409f80ed00d216e42c7858d080a2b0c86181d113951426364816101da01a42dc858d1c2e178225ac28b22222ac417f83130b16142425a8743109628945118a2d188a345c4ef85b92176251436480690132309c0b08f39155d12d6284828b22222ac417f8007062614342ae85070d8e0af44ed8d1b196a251442584b5155e3c1c2ba857b130e02941d881952f46352a286c50908b60a2c8888ab105fe001c97f8abd1bf22abc00d84e908fe25144aa8a2d00f914261458ab105fe001c9cc8dd30e8631144ec86c70aba4bfc19a45078aba2af428389db196a43e2283cdcf080a4b3c56145038b264bb45ed8e7f266e445460e44ff8be656a424f8e27003a139c296854b0b0913f6aa1836a85670acc41744f397b61382272c00d0e0212945bc845889bf0f841f3803089bb05dc5f642af84ba0abc6da44db97f615f46fe44d78c4e423436441978f2a065a013cc3b194e009a269c67706c9133e0948009037e101c0184197983635840cb44cb9daa32b45c044c78076065c1ac44c59702268c3788be51b3e001421f8dbb0e561d2c9a1423587720b5cb5788470826101c3808031083e00bc11a8d8b19ee0f0416c44bb8976551c3fa8ebe88071dbc1b643c188060f0402044bd915645ca25dc8ab1945055e0ab810e896f1c0cb8744af9362259488480f11f5907ae0f587a7039112b644984da8957224464644918ffa224ca1640a18a6a164c2488993121e0284890862a80df2dcc51689df145627dc3a395411c8e118c163848f03a22634037828e83a3123c4c78993118a0744468448798f619845f083a702a900b65bc802d17c23c92103c567237a207414d84ad090e12ac33c88f511c61b3c103816d0a4660d2256c5672eee46f425f84bb0a461902255c5670d9a420410344a9a222391417f44a18626480c888449d96d20a2a24ac5211039122e0ed871c8913008c7e842a98ebe285a151c2a305510ff62cf83fc87431d2c1d04001859a0002026c83d009901963b88064872712941c9412d8cfa04b20adc5f302b5003e7e1800e86c70d8c05b446b8c4619aa22bc6230d79113e31186668223188c08840098c460022086c6230219113631185b0888f188c28a44458c461442087c623021d10de31186b6885f5d1455a441fad622ad220ec635156910663268ab4882b194455a44138caa2ad2204c63d1569041e0838ab4880f194c55a44038d5a2ad21fdc69d15690fe634c8ab487d31a5c55a43e78c962ad21f0c64715690f7e3228ab4878f143455a43c18d522ad21dfc50f15690ef62838ab487772edc55a43b98b4e2ad21dbc701001a12943c643af8a5a3c021d0c0051d5507ee42181fa80cb0ca403243938e0a36921c4c5b311450e1e44e873e84c70244131415b886a056a1c1c58d150901ce3be807286f7281483f436d814e14e21b3c5a31a3d094e2c6825286c7184c28b435b8d6233ba1accced1229034e0ae80d286ab22b472040a58eee0292017c02f1cd1077e35981de817b0cac05e43538e0a1282045c60d01150d262cf8968868f1dbc24e43438e0255fa1a0c2d714050cfe2cf8446867b17cc272433b8dfe259a19cc329117d0b7637f8a0c81c30b7407043378e061b7a19acd3d05150cce0118ac28207313408143318a1203920a3d4fb028d09f67f2827c865b190c55a431596ae051c70b8b48860709d45d643018dfe1ce2003c00716d90bfe0038a7085ef001c48642ef800e2c22174c0072ed10b66003862085ab001c8a842c3800e0eea152c0072bb10a7600395108527001c9c1428d800e380a142c0071af50a0e003834284fb001c5444259800e2cf212ac00715d9092e00388bc83fb001c30e41eb800e2d3a0e6c007067d07260038b5482a3001c45c4147800e2d6a0a1c007160104d6003861e825f001c5914103800e2c4a072c007154902ce0038b4680af001c3c04053800e1e22027c0070f05011e0038786804f3b545ed88f08047001c3c58817004e2ad43f68057026a051c0a881fd0046013c0238b3d16b62d1c5918b09162602cc6f182390f82116c0298dd2808f21bc3708027156a205c5608047161a2c2c583845f05dd011e0238b1b166e1d1c6db86ef2dda4e649118a251456288c1bd838f071a118c23489b113ee345c4728c25122e268427d804c808f011c339867505ca2c743a38db72dda391c5128a2d071e0e34234869513be45bc73b40479b2a377c34a89d9144a1b24363884f07f221a451d8a35008e3a744c088fd2b92189c4d0905908724282059c007004e2ad440b8b3d16b62d1c5918b0916261f0411c8de316021df402995c908c602cc4ed89d91a3626c460c87c320d60a32059c0070d8e37642ae8a6b0d2a006c4e18e1109d1014e4da8c451a2e276460c94670d8d013e003886f0dc2009c55a878b009e2cf45ad8b4716462c240298b1315121f0437782391bc61d2c46987c311ca23a48238917134224045558fc3008602cc4da8c45180e345c4ec8c2505d102ce0038b1316122cf405995c900f6118c6ec908d0005013e0138ab510de53f44258a251456288c5168c451362235c4fb8d1713be013c59f8b2516662d2458a825915160b1c9528c191536)) (q (ReplayFast.packedGroup 6 0x20c456811e8107020cad3400b8516020c55e80ed1586002c55782ff03ce001c55b81612b4a0a2c0058aaf01062af45478ab720ee288c61d8a2b1a72159c0768ac30ebe0c7c88882ff03ce001c9238ceb157605cc2f18683019a2ac423384c110ea00543ea8f0282e737e41454161a0ee288c61d8a2b1c9a159c3af83ef1bf204fe341868110e22074bbb91651dfe0a8a076c28b01062af40058aaf000e10140768ac120ee28946228ed903f1047eb7882b71dd503b68a9808380f20a2c88882ff000e0c4c15e80ed1586008c44f80831576090421583db00821fe4acd84051caa35fc717852d089d01fe5118c3b0cee01fa076c28b00162abc888831300f2001c17f82bd1caa2adc5f88a2d13be288c61d8a2b13ee289451b8a8f01da05840b991250d921b3c341855d023e352c56087c31ebe3f446d395011a6a2ae208fc00705fe0af41e184171c3e21d2076c28b00162abc888831300f2001c17f82bd1caa2adc5f88a2d13be288c61d8a2b13ee289451b8a8f085210cc1e188ab1582337c656820d10ea443c3e087c31ebe3f44559912f0f8e2aac6d3826b07ae2ae4abb8771060101e60058aaf05161d7c17f800706e601e40768abd0ee2047c55b91752dda2b0208fcab9000e04fc1ce8aab00162abc145800717e22894622811f158610146bf8ed91561047e145800b155e2fc45118c3b15721bbc3af8a8f000e080491083cf11e2237c08f81e281db01e40058aaf05161d7c547831f05fe079c003881700ae1c6c0768ab720ee159c5128a2b144634e461d95a5073a5cbc55581830b964c3c5618ca5244245ac47888f511be264400a84c1097e378424941838516002c5578ab720ee28b44ef85e31be103b6076800680f301e40c18abd2b4e2ae40058aaf151e0a2c00383b10cc20464558418380f22ae400382ff027e4bfc29683b0827f2b041b9828b0263321c6db40a3aa021e8203cc28b22220bfc0038079026205f40b98423156e028c5f68ca2826301e4145911105fe001c0988ab7027e028c5e883c300162abc1458bf1144630ec17f8007057a20bc3e387f310ea2b0a051c00b155e0a2c008875f000e2af483b8567145634e4ad284c10762119c051413f80162abc1458bf1144a04fc55e886b2b4904fe0038421151e22ac560910f0f5a2aac55d8cbf073504c614582ff000e0c4c09882b103b60864a71819b030612a4250813f1579060e01d803f083504fe00388ad2b4904c60038131115a22d4ad3413185160bfc0038313026212a415e8f77078601043538ac306e60d545608e49105d04c655e95a513a2001a03cc37305fe001c18989d50bba0a5c15e82b7157a56941ce972f0262061c0ec8703043a06a479d813f156e002c557828b0ebe2a3c003884b144a279c4ac8db1252a0bd4558807900e2200a09fc28b157a002c557875f20ee159c3d38a2b1576393409f4131800e0a2c55e95a5073a002c557875f048e04c455b90770ace28acbb38e4d0dfe04fe946881c8263001c55e80eda2ea5692051c6611561022e3e6874d16de38d49118e171456163c2c585910a821a0c4fb81d0801704c414591110116001cad382eb051644440058ab701160bfc0538ab902622af43a685cb027e2ac2045c28b0016178c045816102622af455b8a2721f1022e1458131157a002c0518ac305222ae404585e31c2d022e09895a701160a2c88882ff0036001c18986011f0603b418b93cd03050c5e14581312222001c175c0cd2ecd0a46145911100160bfc05385e3156604c455e800721f2288c68b829108fe0c5c2eb860d14a10a46145911105fe029c3bb81310016006c18982910c1a4d2c01e94908523028c145911100160bfc0538131157a2adc56190f91446345c19a8ab30eee006c1898ab12c6a141c17590f481170a2c0988abd2222002c55b80a315860bfc00d80070626022c558833521f2288c68b82910eee029c5599635062e141c87a847f05d713a404c845b2faa3ce2148c0a30516002c55b8131157a43e45118c3b2b4e128c2094195878e1e72098c00705fe0a2c88880a506261df4783801b057a08840ca8a8f274a538c79d8130814b3c1c3be82bd0522102c3fa80a4826304c4783801b057a1df411081951d5a15d40528ab92f460a2c3a38ac110963f445128cfd221e2aaa098cf0700360af43be8221032a205c1f78cab1a9610cc7a397a302e62fb2051c28b22220bfc00380a3057a1df4783889f0106356c5cf8f128147569c003828b2222028c0b08abd00162adc19a813103f33ee45584131880a0a2c003884b145a277c3648d330ce204fc0908ab881470a2c20280a300d204c4558858d0b723114512807c8263569c7dc80068147002c55b8a8f05fe0c4c7b78f390c1a180404c8ab11566178c94084b513862b046228a370145002e145911105d6002c17f8007062605f409882b71dd6569a098c431115a569a005c61306260bfc00d800702fa03b46ac8159084e002c17f8007062615e42b980410562334c10f82170262569c45681f88017184c00d84e70266171c0058d70884f0bfc00d86130626001c0be8d5902b24d2c24d85e50082334c158821f099a569c45686ea85d7444417f80070952410452284271e0d04fe37791111566180417f801b09622a3c189884b144a28ac5168c4513ee277c3dd8bbd0a1204fc367855d0a6e) (ReplayFast.packedGroup 6 0x86c0088134834f108c5614135945a244c13140679a7e0f6c2ba844680a3292465a807c807b0a2c01b805125ca0b0c32c803d1dda1984033836310a628b44ef8fd7155e2af45598dd1156d044e41e862e80cf044c01b86590516014497282c310a628ac7268663030a007c01e8eed04ce54b40318fd704d20ba442192fd022204d455b81a700ae06ac01d81e500ce3df41418abd0622097c3cf87c70559019e12e87a32226019a0d5c84318ae2ea4ba39554834f4bf442187fd094a1e7c11b81fa826b04d405785c904122dea089c28b006e014497282c30cb2214c51589f71c9a007c01e82670b8a5a4438281ab27d208a41fe82fd08fe1144252879d00ae1f1c3df8abd156e509408940519dda00f4a9680630cc2198c7eb8659051600dc12581a7011a01445098021014608b4ad485f708ee06ec0548464845b5e2c10bc853144630ec24940a385ae54dc11e802f06b22e6408684450145069e01e86592a5a092c7eb828b006e0a34bc5884f144628b461d89df156e069c63981f59e7e1b220e3c6591fae10dc77686632a5a092c0dd8185051a02bc1f2811102bd06ee38295010f3a1e7c285973c807b018c3308eed0cb20a2c01b803d25ca06ec046805100a6071cad485f708ee11245ce83b70bce19c491c8a2d13be08b423041c7807a4b9432c82c31fae0a2c01b8853145a277c5ce8abd1566374455741bb8cb200f4972828b006e06ea033c0670b9106ee1618853145a277c55e87a7101906ae145803725ca0b0c32c8853145a277c7eb8abd156e07d433982fb04dd00f633086631dda3f5c32c828b006e00f404680511426071cad4847703762adc0d5884c83770b5cb5e81bb005d071e5098853144a288c4d88c3b093600bc9a080ef078610845a08b27094e246a01ec661042e00f42e1847708920ff201ec2170cb219847768fd7051600dc0e3826905d24bf401e841a85d30c3c0df82e8807b1394223803d0aa22732134c6611dda038425a41c7806e0a2c32c8fd7083e085c77685c504d2106c00f86c507fa129497e9691037e0a743b881c684d300dc14586591fae107c00f8eed05ae0abc043848f04d2213c60b8a23070230ec55b81a72f0e2bc47158a6e883f0b0c5618853144630ec182cfaf0cee2e7210bc6590cc606143308eed1fae0a2c01b8437084e0c1425485c708ee00340578449096a5e2c1f2811102be2fb420f84a71f321d0c10b8e2b15590ba6174830e883f107c5a044b585ae5af4174c1c105d112a601b828b0cb23f5c182813500c6172424784a0860b213c5158a23145a27dc68b89df060a129c26885932edd129e3398677164d0c1640983048943213c5118c3b0935123e16b848e89375e2c249c4211585123e3628063108d109e2138ac2885719dcbca442988522ba4570917f15d510a62148b1f16424e1456544298d0e4a1489496b922fe2b52213c2c310a6288c61d842395661a1c7d7442198e64a1458d441f956e5e2c6168c728837213c5118c3b15865e2c63988132f510ece187830b037a0a0a1b1d5a90bee444c23b84492eb22f22155cf9f2f7e0c3a146c2672a5a21ac77682d7304a0a7404382e8846731ec8588be11fba565caa6421794c629bc33b95ec842b2bc41918a8c8377131c0864037806e0a2a028c3b3186500de01b8091029256c432c85e306c63bc45118ac3156e345c97280512ecd00de04881492b62196418981bb06c6075c18980910376052432c95b104aa09640978aab22fa30f401b41d790de5e2c2f181d71de2288c5598ab7155630ec8be41d795ba1d7caf6403781220524ad88363006d06ee1d19326829312745b58254819f05249cd40b18cee39b2027c6791701002600486a118f619842c288950b3e02c4027828d067a033c20d886b00162a3c03486b518f631d4145841f1555033eb4891c71f2d02c633085f3019e08cc8e381c102b60cf424b8f9d042a0c22004c02b0cc2224c63d88910b0a17cc2cf8e270bd2002406780b7297a5d440584009851622442f9859f0bd2179c24b96930cc222540048f21238e06fc14e40098be6167c2f485e7092e5a4c0158069080a2a3c0039193083e02a419f800922f259ea067c02b0b3e108411985e923265a4c00d833f019e06ec0eb82ab042d108624b836700363e7220fc2cb05ee51dc5ec423390fa3f742cf82ab18ca107c119841a883f167c7ee888110fa5fe4632841bae663bca1a6c83d069a18aa181c49f0bf21fdc3b7857f07ee130c7e3872f09da0c0c00e441793fe0d44565440b98e63f5a1edc46f12550f3e48585e686ab0f8426f8bfb0576609c21942858dda0a143cf4317842e08643be801e85ff4bf4a9396908533210c383870505310bd61de87a285d7003c5c542b1872e065495995430082041c70e42a382123f0c20f42979cca37a2084c3bf02110a463818e628337129c0cd426b9156593c1f68ebf1d85090610e89c1040108764218705083e0dba100c23d2e2a550c204961e823f17f47e192b316f2047a03cc5fd22ee2de403c893283f34acc37f8fc30f3a0f1c1df83bd2a8601041cd8f5883c71f54412419b8a9626720cac6ff0ffe06520c3c1730f39060e3ce948f02e70ef4018411fa2ee1862052c0a51e8d03ee43987db0d8d03b634f84a70676179c0ec8b78810703ec3ce40798bfa03fa005c28b2222001c005807905fe))) (q (q (ReplayFast.packedGroup 6 0x24003884f144630ec210803f04fe21c468b8a251362017c2588a8f1566164c7aa80cf236e329c01c8a0b01ca1e2ca8a824b102e043c3f240e5af0a2aec2c980e50a05043e37780c281cb13dc31340b38cb22ada02fc0090cb2017c0a58ac30b3e458c1608589021e09540a180e5025e2aac12c83c903de0dd46de820f186a291c5258a4d090a02cc4b284af1c9a277c1a496a121021dc4079875b0391043e08782c082972b0c145805f05820d1432c859f22c6162400480072a16213c5118c3b1a2e329c2108bdb1cfe23ac4b883d30cb2017c2cf86b122c60b040048007109e288c61d93b12a162adc2c48007109e288c61d8d171cfe00fc51689df02e22aea02fcac305163f5c02f80090cb2043e0038c47000e19dc3e28ae5159e2a7401e816306ea21345128a23145e259461d88db06a216741ff80f50c4a4be487b901c80bf2b0c145810f0cb254541258fd700be0024003906f02961d0c3a382c50fd60fdcb8841638ebe2be20a5d515109a39b451187c7187621dc1e1886b02a9043e1458009000e30b47eb80a310e62f6c32c8009000e043c55b80b50b662aec5478aaf0fba2fc45128a2d12b2277c3d890810002083447a903f26d504462f385e9094a12dc13a410f8146002432c8fd7156e001c4278a2d144630ec4ef8abb155e42043d88aad09e6295426a88e4814719648378fd680bf2b0c7eb811100be002432c80a3021e0954072812f15560bbc1658375079244a49a98a471c720a12087cfd7022219640048007109e288c61d978b084100f601e8ae4815f12048db89f2814704440048fd7015e001c4278a231876043c512896501463eca088c11115860a2c7eb8eed074a19640048007185a04d601f8421023b1f1c1e1815482232b0c1458fd71dda093c32c8009023a02d40038c2d084200fc438827f109e28b44ef8abb155e2adc08887dd041a420431986c8823b001c6168421007e21c413f884f145a277c5118d17144a26c41a281350b264454067862b17022464071814a8223001c6168421007e21c44278a2d13be2abc0888ab7041a420436483f3023a404a0abc2a3020e5402088cedf0221052e003884f145a288c61d8421007e21c413f89df144a25645478aad156e2aec95487dd0f9d04464278a231a2e30ec5128959157657b47368bdb0fba2a3c178883d059e2ab455983cd1b3a174a02fc65900122b0c125814b1fae3bb402f886d04c204440038c2d007e10843e388710f3e1bfc5e5405f83d6001c02f414b8cb2092ca8a411184aa050c0e48aab04b20bbc236410f95262a5454c8a910ebe1a1c1e495ec815f095456180e5025e2aac16a82cb1c95028e3438ae11596433c1ba83c91c2a189420b406395321a1c40f405f985a10a202dd11326ae1e8a004d2e3001100f65a083c9159d00ee5ac83c915a900de4298a231a2e103c5828b27090a1a147a94009851600dc01e8009007602343068435061e058c02d840525ca1964776866100c606fc2e4846f00be077c19f84452eb1017e17b840510a6289451189b11a2e2adc559928101325b4c0778cfe80b700ec01e843502c60024046830f2f561834a96828b006e019c32c8fd71dda198c3308063049606fc2e480a308de176ca7e821704ea5b4c0ab810f0bda052c264403b8012018c776803d00760ba497e815b08de071c02f85c880770024a9682670cb2198c0c286611dda3f5c01e828b006e01a42e296910e0a00ec97284e300b602dc08880af02b64fa2057c7450e0a02bc4298a2d122608243ce84511f3a004413140b785ae082c5d4948e80b71c143fe84991a7e1e7c3a0877703e500ee004952d04ce5a442e285c700d23f5c32c803d051600dc12581c703ea0a3424b805b00760044c1b84ea80b72b0c3a38ae7166e3ba4532403baf1621345118a2d1876244c55b8c7315e25ff45374009807a0a2c01d92e50cb20024046860d086a02dc9e781a900c61e4c2e4845b05ee4dd2004c009007619649728405007a0a2c01b805b1dda198413482e925fa11bc0d5847b125611fc3a2815b10a628ac51189f71a2e2adc55e81a5157106ae0d58404834b4a947078b1e80b721141d986b0801300ec972803d1dda198403181bb00b60024a96405b80761964145805b034906ee20286c52d5e211cb4882d707b606ae22385510aa6355a0d2ca230a0100ee01e828b006e00ec046860d086a19640b193cf2f5606a47eb8eed00c606fc2e4845b08de019c0d2827518522adc56194fd1d6e583c63941a59586021e616842080cf0f0c99e978a807700f401d8eed00c6019c2f985c908de4bf41744067807619647eb828b006e09a4250403fa5da21cc33b8b1a807700f432c80671fae171c0dd8661051600dc0438ac303ea023c018859f0356292465a923903821df415c9235182e086417e81a50be65a441268497007e00eca5d84570bd907d636280c8810f023c33080310be60b5c070808717660a74b48877d092e0cf42ba80411ed631220ddc03d051600dc56181bb0e8a0d740588ab6837717cc2cf849f09fe1b143bb83ce835710acb8e8b38834f164c2108687078618ac0778e1c826b2c6c25384d080cf0a2c2808659144628b461d89df1fae019c55b978b094e10840fa40678cb2288c61d8fd7034e171403186611dda01a401e82d701c2021c1578bb32d220a743be806703ca) (ReplayFast.packedGroup 6 0x80a038c6f1161d00eea86802585162ab401283232ece00ec1898abd01ce03b42e584b10d860024561800b0122127455880a7157211e43e686ef0b1a01c4bd48aab1492291c52589f5124e26c472689cb19c21eec07880d70d1a03cc8ca40f18d1614ec31340d785a60b449a181d1053610fc0a980f1022501c616b83a301ad00965568ac3004a039cbb3803b00122af4076884d144630ecbc58fb32f5219c465d80ed109a288c61d8ab9195a2e241dc8e5d03c62ac40a58aaa804b2b0cbb3803b08f2039c0768abd09621b0c0388009109a288c61d8a251b22103c72e88f1135623d44978a2b13ee3934b678ab915621bbc670858d004901c607397670076062455e80ed001221345118c3b08f2364472e8a25151e01c455840ed8bf21d0c3a282f7093e1bfc0768b771a39039624f830080772b0c145810300760552012c9b319f606bc01280e482ab0144bd4403b955a040c55980511a7a368cbb3878b001211e43439285225200ec56487d303c6268c0aa4153892a054a081c28b02062bac57087591096288c61d81a300122b7c57587591096288c68b8c3b0b160d143e987d508f20ea494241038356040c0c58abd21f228945118c3b034a2a6400388751b220f34038c959188a1d6423c858d081e2e0447a81bb21ee34ec03887110b7906ee2c68c4513ce26cc025846323061c620d7c18f03a506ae0c5976700a206aa06bc0d7061106ae16b8875078654dc775410383162af40048b070206001c5b98a23034b30ec0d1d2ed08f1040e0048b070206062c16b83a308f21a1c736831306460c2406b8a7a83172af4bb380e121f2288c61d87590fa61e2c23c8e5d03c6268c5598155909628945118c451362345c0aa41898dfe0b5c1d196f911f22de412286be830b279c62281891365039e14580e10586039c557417187f601020aac14315b5054e8b8881c829716345b98a2f11b62894622814306f20ddc1ff811b18b5050e2c6900281eb09147ac40e788ce11e42c68e4681cb15a48de40e180122ac2040ca2529122ae202fcbe1100e1b4202dc0231579012e1669158807b224473a87f301021dc41598fdc80130a2c556805b00125cbc02f8659000e00f454784050b66012c3c580230e8a2134512895912ca067c55b98471366166c2cc80e48097016c004972f00be1964003803d151e2adc059884f144a25640cf84050b32166c2d98a2f11b62aac1ba8d9914320bc40d7903f11962534481804b22f64f22025c16b009502ce75b94f480bf2ab405980e10012016c01e805f080a16642cd972f00461e2c0038a8f0b662af43ac8b73144a25644b2819f01cb2aac1ba8d9917b206bc81f88c1128623f413b86251bbe361202fc0e10012016c01e8d152e5e19640038a8f109e288c68b8ab700be2ab401180e71579017e37f87fd00461014358950b254a11fc072805e81cf03d402180e681eb2f0437f87fd03461e7a073c84f144a26cc37991b712b2067c4b2878b080a23344a38aab06ea039c13b40e181c25d9c02d8009007a19644488c8d0fe621b466e85af07c63b5c66982e12f3d03bea428b7281c3002401e865900b61014b9780e1010322446468e7501023882070d0e10b262af46938aba80b7016c07086b080bf4b543fe81d900a61ce202dc28b007a017c02d86610be631ec1d38be101de5454243911b10fa2ea42f384971eb103be33083a718f6545c2028eed088e08cc5d8846f092e24a202dcaad01de002432c800700be00f4a8b840501ea016c0a1846080b717dca8a911b1dda198c330886b047a054c02d8be106a60d6a0a1c2c3109a28b44ef8a2b1a7239345ce8abd2bea184410340f5807a545c0048659000e2abc161884d145a277c55e8ab71cf22952077c05f007a545c07a8bc10ffa2ec45e984a507ee0d0c02981db1fba2f242fb89cc80bf017c145406389aa0a3a02fcab3007a018c0048007109e289402f80f5080a164c4d880ef021f611c4d940ef880a0b2407740f5807a545cbb34063821e0024003884f1446345c01e84050b26017c2e8847f00c603d48bd410f807a545c55e40f58ffa1bfc072d2d51b2e1a4a031c28b0cb200f4004800700be2adca8b8abd1c522aba02fc6590bc500f6561828b01ca017c0048659000e018c7eb803d028603d456281ef1f66292465a884d1b1e1d1c08740f58012196402f80e500c63f5c01e8143000e16cc0a58a49148e293c4ad8cb512ca236c4268de702aa0b2c1e483751b325a842ce82f1069e062c07a826d1b0a23f449f88c1211609420aaca5722161d1c53a80a715a1052e004865900be03940318fd7007a3eca0a1c007185a207a01ec0070ce219dc71387c515ca2b3c54e803d166e1d1c377884d144a25944d986252d41043e52c80a715cd018e0048659000e039402f84b1109e28945118c3b1a2e3f5c0318421007e00f413f810f158a2b8416583d1254a164c88a89b311ea1bbc4c88442821f09fc43889b12252397456592a50b2646dc097810f0a0503960728ac2823b21dc08e887281df5454776886b0c5608f4077836e81cb0a2c0048007185a3f5c059867700be039433083a718e621cc1e187c702aa1984bc38faf019230a49928701235614aa072cfd70cb2039455b40c384fe21c468b8c3b1362164c7aa80cf194e23d44c8812f266e1c7c8db80c2825f10fc31340e58cb2)) (q (ReplayFast.packedGroup 6 0x10e429984fb171e15aa013c6770b1a009c5248a47149a3a744d889df16fe16e42db8627232a0b1c3638439134e038a013c6770b1a39746398bdb10e6054c1fa8d830a7e135a012c04b0206009c0128009031203c41458ac315622ab42c68ab7263e19dc6de8ab9148e1fac37f845c83130a2c561800b0f16205c8378179909e288c5588ab70b1a4c7c106944281e30a2c5558ac305ae040c013804b004a002407883130642113c294973902f103c601383a30096009400480f1031205e65588ab7263e2ae2078c84f185a289455989b1034d012e1458ac3004e1e2c01281790316012cbc58aad000e2adc4278a23187628944b289592f523b546568ab90fc62e04555894101e22a3a025c04b155905563778747109e288c61d8a2527be197491b92228097009c0c58009004a05e4003884f144630ec5128959188a2adc76a8ab103462ae41e58a8f27be23d45c080550e8e1bbc32e90ed1a4a26cc0db81550095068e43a87c71f86104c203803103060e9c11e821c831700940bc8007109e28bc46d8a23187628944b28103004e1e2c40b871b0fd61bfc3cf822303165e2c556972f2f52068c76a937704e62aac2ce8a8e83472b3c6338a9c8317009c08187eb0dfe104c0c14179955a05e4081802703162ae46db8a25144630ec7d980250012040c40b8179004e062c558978b156e2ae455597a90dde19f46bc84cb03461f1c08492fd0d021a0c468899311e225244d98407238e104c0188f1921da28ac51789f711b606ac53981c116ce06920d5c3a1035a351a0d2c24f03ce07040ff848308d236820d1c83d05a60b4446287470df9062e0ab83a31836104c203980682f3040c01380250fd61bfc0ca879d02121e7c1de92fd238e104c20e8409030e060c11d825f046e0f9418780411b165a4c095815e82a719dc63981b11cba24640a589d9144a1b241fa884e82971634622817881ab16346f68c72804f009c145407b81aa1ec462286f10cba427c4d982cf23ba16ec17395e680cf16442c78a2b13ee28944f388e5258e263484f8c030741009e5618aad1576054c004810300ce009c5588de70b1a205c378814b109e2fc418c818b1492291c52683831d3a249c4d889df0b72050c31386c7009213d42b5807b120a26ba0c5c58d10e621dc72e91290fba0fd453f86c91232276c4ec8e9d02f326c42dc80e32329054e01380670206205c0128009144a288c5168c45136230ec4ef8bdb02a62b7c5728ae904a63b64363820d13e1054e5118c3b004e009472e80670206205c0048153161e2ce42c6931f2885054e5118c3b17b621cc51289b10206205c27087dd13560384129814b145a277c5128c451db259c2013c02700ce054a0aac46326e9054e78c97891445009e55680e10296019c08180270772054c5f8850108062aba0a9cabb004a28b44ef8279144630ec5158d39144a311401383b9020600243788fb3046a2a3c0a98a5508062abc3af8e6f1a8e0aa4173922282a728b44ef8dd8804f040c00480271bce2fc49d3884f109614045578a730626001c18c8abb0e8658d400d86f11e6a51440a98aab1f6629245268e9d124e277c80182d304f21ec438988e926e216ea0a9c3a305ae14742038b610615009e55d8a2d13be09e45128c4514462accb1a9003004d019e03386770295019e004814b0d021a0c0a98eb700ce2b7c5748ae70fae1d1c6db8e35144a28ac51189fb13ee30ecb1d969904f6469468884c5069608ac87689b280cf054c0a5800900ce001c558884f145e236c5118c3b145627dc512815515722a3c3a3817882ab213c51788db144a522c98d8b430e8e0552033c15302961a0c34096fd03162aec1e58ab900ce36dc1118a25145627ec4fb84c4831730fc78c4153955a062c0a586830d02054c0d180e11576001c4278a23187621d41e588f1000e213c5128959188a2a3c02a80d48347009400482352f52292465a884f0a0205240538ef082a7062c0a586830d0219c44388abb0012040c1dc8ab10f8e48c446f8153064a0c8c0a48091002a1dc41b6899d1de22abc23f8a2b0ebe119c4cd41538fbe48c40048ab10206205c4278a25145a28bc62289df11b626ac3d787b111ca054c6d0856b07fe119c6a9418b804a178a081c1030515046608c884b145627dc6708a2318761bbc341868110ea022c13d82cb1a21015602a975482f31bbc71a8959188a197443a8d79234a43b40bc9755200646d20aac7e30fc21a0c438865d08ea095c6924103955a01440aa814b01c22af4012824b15861d6479381130eb2212c0038a2502062a3a0aac07d157a28b44ef8ac30faa1f4c0a587bb0f7220640a9cda10d9d052e0128ab6822721b420391c682071d643dd8c451b223b54652865d170234948769754804f19f43d8802711c903ce1989105101e39b2078c2cb06ea46046cc40e780ee537c2c3830c80771634baa40258516009401d84792e320024a86972f01ce2ac455c86ef1411039e0058c2a8077009401d87eb0dfe1e7c4548ee510d900ee561802501ce11e401d978b00122ac455d8ab90b1a1bdc94c8a49124e5c64b9740e78076039c012847900125c64005972f1ee22ac455d8aaf0de20782076cc4513ce002c7b88aaf15622aec54784670de21d7c2c685bb0e320b9c98c40e7804a5c64005884f00762b0cbc58a2318762a5c23c40d78ee2) (ReplayFast.packedGroup 6 0x1860c88b0a806f01bc01681dd145a277c5118c3b006e02bc0308abd15565e048b58ab7194a083440c88f1259e1b3c52f8169051d01860378007005a00dc0578413080e00c41d882b7292e0184037802d006e02bc0ee8a2318765d84b97800b03ba288c61d8ab70d062aac55e8ab1151e2ae48b5815481630ee41df839308b101861dc86ff108e373403082d907821074bb240af800e0e742098407006208f415b9497048101462038031032a080201bcab103ba28946228037238a29a453185ab14b500de54e8aa30b562a52016cfd7006e02bc058802d00a2001c1d68329053202c4037803f08421f1c43897610eee1e743318661283a0ce475e85c51a7d02c6003866102b60eaa057c0af006e12c4037800b2e5e213c5118c3b157a030c05883048187213c5118d17187600fc21087cd10e22adc19a8ab30b26140c3799222816301bc005884f144630ec01b80b120de5d82058c7770dfe0dea057c00701a600dc0578fd700de002c4278a231876289425880b1007e10840798c4101864382058c06f0016213c5118c3b000e0e742f98eed00560d9c5d880d50e8a3b9c59c80b1167503566148e27235619c49a6836a815f3f5c037800b109e288c61d8007073a00dc09a8007073a01bc2f9859f1dda198c1b3811d17625c4433b9537166e2cec1e18cba806f001c06a80e90dfe038401b859f108e0b240578abd1fae01bc005884f144630ec51289590586103c5558a8f156e29543dc8d9b081640f40db837d172502be00380d501d2038401b859f0016213c5118c3b0dfe0e74b8784a507fa170c08e83530ce2550c2f791ab039d00de037800b109e288c68b8c3b144a0b0c55e8fd7001600fc210803704fe21c455b8a8f14aa2abc5598593015e4a02070c00701aa03a400f806f075a0ca47eb8eed0cc6198415b821303820ce411085c50e6a0ff455e90f9144628b461d89df007e10841e188712a4a425455b40b18f9602c45ce40d5957a43e416181e700de001c1f78a2b1446393461d8faf156e102c09f87a720d9034e36d8eec816f5b6413e40a180162142037c9d1000d00f62c68f68805b2af487c8a23187600b47d78687163d00b63e58b74804b03dc3184007800e0a2a004cc45007601ea003c02d004a002401e84052122008c5478ab1000e213c51291b7066a2af43dd8d4480bf2e5c179805d8e1a059a01ec025080a00240168a8f00be00f402e80e10b1a001c4278a251d6e26cc03780a12e5d01765588007155a2adc55d8ab91566178c6a4874725ee01ec512403d804a101402e80e10b1a00b402f8007151e01bc44884ab0fe639d4050803d11f616bcb9781cd19a60b84509802110a2289462289b32d7e177c2f2843d071101be003884f144a311401d884f144a0cd403d8aba80bb002402f8ab10012009443786e10e3600b40038405109e28945118a2d188a26c468b89df155a2adc02e8ab280bf0a2c02f802d004a001c449840510de002403780230e8a21445128a2b13ee2d4cb9780b72a6a0c6c0e287c7308e26cc2c4858d186e112c58640b78e8a2144370810f1449020622f89b280df017c0168025000e10140048eb701025cbc558858d00dd0206012808101425d9a040c05f1d6e00b4012800710de002437097672a1a5cbc037c9b30101017e012849100be2aac016972f095a47a4547800711261014037858d016e1a8418d83612b26089c1f189bd0586034c42885fd144a25644d9890706ea169439940b7804a1014037858d0922017c016972f095a47a400388932ece1fcc73a83870b5e19c40638cd3142621445128a231366345c8678e512d7d01be012849100be00b4b97886f001201bc37095932bc901be004802509222c3c02f802d000e01bc411838714f5017e449805f095902864488306812b1bfc16d873b108e07cca8c404f8cea013a016c02d051501be58780ef1621017616385b70b7219cc95292811b9e0be48b084b3014100b601680d501c60b8c0048ab1155a009401184050b1a0b9455b807d144a28ac5118a2d188a26c446b89f71a2e277c0a185b70b720b1c2318abd066a2abc555856112de01bc2e5809515721bbc4d982d3118a074402e8ce4812b101455587fd0dfe127c04a92d51b2e13c40e5814914e618bc94f902a80df178c5598ddf04f244c4085402d955a038406a802501c6008c202858d05ca0e8c16b820b175202dc2e5824904ca00b4a5c888d0e8a01041e1884b1c8e14c45128a2d145e11a462289df11b616e4034830b06262adc55e8ab900de1bbc12b84f91c6902de07080d5004a038c01184050b1a0b9416b83a301e201f45128a2b144628b462289f71a2e277c0a185b70b720b1c231806924ce0c2c05b8745157a178c5598ab90ac209e489886ef1b7d02de01283a305ae082c5d48023080a1bfc05b8af51c220a4a078c0d5156d02de1d1802505ae082c20280090dfe2f0442f80b7089a070a016c3a305ae00b45e040e3804a5d9c4488c6d157603540708aad004a10142c682e50de2205c55580e3144a288c5168c45136625bc4ef81430b6e0b4c3d8871308c62adc0b288c502d610b2071c025109e36dc0a4803d157103565b28024809719dc2c68a25144628b41068c45136230eca2189df16fe16dc3138bdb233e10e475140278b1a19dc01383c91b7a16b4af680d5148e147c25c89b10c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x2fb441a84c30aea0102030cd5d208a0b6202cc053000e12ec01b4057897a001a029c659051600dc0038a3100a211e4557800b1e0a03b45124051800e22ac65b4037851600460038011181e002655e8051001201bc0088ab700161d144268a252ece001c5478895080a21bc1f784010dc22f14b978081188a4714559803715710026028800b00222a3c20280530eb2213c51280091561014e0038121261222543fe86ff0b5e5ada028c0111f72001a01bc7591096288c68b848d144a1eec3778c4520063f9c51689df145627dc5de8e4702de118c33f91fc8023004456140158f3e1e740f991870e81004655e9767000e004402880d90eb200dc05a806100ae014c0ee8a251456288c4f38c451a7230ec6528aab15622abc8b5922108ce159c47884c111be00540f690dc80a7001c19583ad2c320a1c14c80e900b24bf4bd58053296e1e8c16d918680af0184003801100a2036401b8b73144a288c5168c451876277c02b8ca515562ac4557916b2442119c2b388f10b7e1b3c08d828e80af001c19583ad2c320a1c14c80e900b2066402b80532f561e348c387a280c301bc55b4059800e34c46be40518eb200dc037800b16e62894511895918762adc0288faf0cee3f5c5588a8f15762aac85b807a80a301bc01b800b16e628945118c3b0eb2256455b805115562a3c55890b722d64884652865d1a4a0df40db8eb080a301bc01b8011156e001c1f780b5019a3f5c0058b73144630ec6528759144a345c4d8972f0cee2f6c70b8aab156648842c98f5511ea488c884899108860dfc46a4037806e2af2004c009157500de8bd801100de001c01b8051001603640ee8a251446016461d806080a300dc3ac8345002201bc00383ef16e6288c61d8ab700c22a3c03e8fd7082601445588ab90f9a046470b407d96e6288c61d800707de19dc034cc7300c72f6c0494061800e0e748d897ab076a0d0460d83c32a86133c639821d1381014600386ff00a101665408c4513ce001c06c805923622be458581a921b900de003839d002201bc05780370016036402c82d703ba2ac4511858d00720b9457c403780de02bc003801103ce1d641a283ef16e6288c61d8d17081e2adc251867718e62f6c0b08d11155e051405392811565004655e917b157a01bc00880372d0a3f4c5b98a23145a30ec4ef8aab156e29548b59221194a23c40348ab100c63f4c5b98a2318763294910916b11ea26445c08a5514e628ac4fb8a25188a172c03e867700c22ae43778cbb03561ee43dd90ed10f240f203ecc3b1362311417b88772ec201842c68d8712de0d342db806d1bc22322034c06f156e00447e98b73144630ec01b8aab194a48848b588f114aa28b44ef968500ae018e2f1806280af3fcc02b406187721bfc42392fd05b60efc252805309ca136410240578b3e0bdc73697610f8e1bfc04a884702b6014a01cc58d170d00de55e917b00de00dc01c805720de018202bc01100720bdc4258a25188a2ac45478a5514e601dc747831c8073028c01bc0370072018402b8abc80c3001c1ce82d70226104c2038031047a54dc60d84111bdd015e037803700220bdc4258a2d13be28944ac89e7156e3f4c5588a8f14aa29cc03b81b509aa4b0c0358dfb269100e600882f700de00dc4258a2318761e2c1a293b110ee0f0c01c800705ae2e2ca9b8795022d00e60688ab0806f001c1ce801105ee0164b0e8a2318760472016c6891a21004655e917b157a015c03785e300de00dc01c8057005a43e45118c3b20de28ac4fb80110962079c0308ab70d021a0c3a28ab1155645ac47a892f15721f3437793ab035e022a02bc06f005a015c01b40618162025c40083c080af2ac403e8a25144628b46228c3b1a2e277c55b80612ec207f43bb8c4a8073001c008832900de00b455882d700ae3554034879517160f0c057858d20de21dc5248e9d0b71004601b806f005a002c4278a23145a30ec48980391f5e2adc54786710cee2ac455e80990022178a04cc7591f5e0d743d3800707de04645a140118772002c3bb849f05b202648d5832d0d5600443d38a67029a031201cc02d00de002c4278a23187600dc25880d3156e00e455e8aab22d65e049108ca50f9a23d44c885e30016213c5118d17187628946228ab1151e295455996351936458499b403980de00b400580d3006e030c55b878b109e288c61d8a2512b2311406a86710d061a04558809701c22af48b58a8f007223ac85b891d177a03e201cc06f00165cbc55b80e10e8a1a04341884f144630ec512800707de45ac5478039128e038c08c8ab881c725944ac8871044a0d5c1be865d045d03863a2800707de2b545488ad10f9a046204bc3b9066e1bfc04b885f235651b41df832c81ab002c4278a231876018401b40c3ae5e002c4278a23187612c455b867700c2030c55e4061aec221cc3e3806081a71e2c016806f068a2ac405780d18016213c5118c3b144a2adc33b820d0096052c439891903c501863bb80e480af001c1d682d71a0e065c6aa4037aece01bc0ee8a23187600dc0308057157a5e043e387cd016257f4bb040b1800e0ca41d686ff0212104c97e9709030d015e0308007006e0ca4016801f0162015c2098407067200c447f80d081630ee437f9797108e02c497e40618f1601bc01681dd144a311451689df00c219dc55896d10095) (ReplayFast.packedGroup 6 0x21cc5ed8fb315664ec401987e50b26010c29f802480af01640008abd057a1dc402b871b00ee02ac03dcfd11d421fac65f8d0b060101de5118c3b007e108443880770f5a017c58d4077945a277c5118c3b01f5015e02b8abc80df2c8402fcd171876164c34392ed194e39fc5ed8d8280af1dc47e887eb290d015609785028077345c61d85930076033c942400180022b0a025c8b52fae45da000ca8f002216cc025805901be1c6c4268cb5247a1f0c3e0884d144a28dc7af88e9131223b44a88931144630ec51588d712b2279c0008a7680972a3c38d80110b660fbc025805914e601463e1884d144a28dc7af87c111da254447489891262288c61d8a2b11ae25644f380008097001c0a382f70ec2284c3858fd10f823aa40288a7d00962a02000c1b504e20a9c0f881d5000a000437a8fcd1371014645a876f0afe38b2025c13b109d00ee61d803724624bb201bcd171876164c94292ed1cfe492413f8d828023001c00882a5000e0044786800b006e004402c833500ad00de003944d00230a2c558800b00762a3c0088405004616347e88007160615bc765875f1e0a06145124011800e004401d8a8f109e28945158a2313ee30ec028804b006e3834233805716be2d2459f86ef2782061441e820d02a901464278a25146e014402b875f1a422b72028c007109e28ac69c8a2512b23114581856f15de1d7c02a865d1cde0aa4801818510761bcc0cf8b968097004401d884f144a2a3c40b8059221e015c0b1875f0f5a2c145638fd10096018a01dc00b156200ec5478059109e32d4037403b80222a3c258807d006f205c028840500463f44003858d16922d44a448a25188a46dc3d8803b006e16da028c3ef109e28945118a2d188a28dc4ac8c3b13be01643e18f5f00f6017c0288747166e2d2c3e0820d2186481c8b7807720261b3a028c051109d01ee4278a25146e3d7c3e18c45107a0b34167807a80fb2a3c4278a25188a256403e8059221e1f0c02f80ab0115017e41c86f500bd022ea7b89b315961634040c0631fa1017e379900300bd01f64278a25146e3114547883d059a0b3c02c87c31ebe01ee8ee85b680230a2c0088ab080f30e44644406980460182028ca250cba0142008ca8f0022002c706805900af212c512865d00a220e441d920880a31f0c64287c111ca427c91182cf23ba27249ba401185162ac400880c7151e002c1088023080a163424480071d962b645818e1514463c12008cab1151e002c008805100a601840388a1310a22894034910f0bfa02d402b83e9077204445554069800e31144f38069160501c63f5877105ba0a4403c4069800e2a2cb3190dc80a301a402c8a8f001601843f58ac3109e32d403788b51946213c5128a371ebe1f0c5118c3b1456235c62289e71426014432e900300e201ec53e8af5036a313c94a8b9680f7213c5118d17187639fc04d4071827229ca034c059151e018400880b50016213c02b8cb500d201be91e8aac80af213c34a8a2480a736ac3b7840317da1cba008c28b0022008c02b805280bb1d7c5794057880a08440118a8f0b1a3f440038ecb14da2b6418f807705961c52008c28b00222ac2029c0072b1900460298061151e016452a86ff00ee002c4278a25188a28dc4ac92631ebe0ee442382c91be601740088591172216fa029c28b15622b0c54780610016016452a807700a6213c5128a371ebe25646228aad2c6a015a029c8b50016213c5128c450fd6498c0348ca300a501a645a87eb0dfe1dbc20684de80c71fac0fc40619fa201660038ac080af0e2c0734053800e54145098c85016e212c5118d17187628ac46b8a25188a014422a87c3200621ec0da88e51cfe329c13888f080131fac45a8d2a800f001c4e88008802301dc38a40098516001c00492d700210026004828a806f2ef48ee4009800e00246bf8009006e015a028c925036a16d201bc009001600dc0038053007a2adc0288f6300462a3cb9780592612048425587f307ba032c298855503421d0c4288a2500c201c44d94061944a288c62289b31a2e433c80492a480b353f475b8b7c80a32b0c0288ab680a7002402c8ac3156e002402c8051806e07bc005800707de19dc4278a23187601a201bc03700a60184b8c8ab3006e001c03080510016018c2c9833315863d8c05f972f01660a2a031c0510bc1018601b805300c601845594063800e38c40374061806e014403083330b26001c455805300160a2c0318f632e5e02cc09084ab02463882031cac300a300dc031950d006e018cb8c805300a22aca031c28b10de00dc029800707de01bc005806100f60d1455b8ab30d0e213ca678c2d00c501ee0298ab3006e21bc037805180160a2c030972f00a2164c55d86f129e901be00388ab075a0ca463580c113c2053c037826a80a3001c4e88007006e35fc02892d700f901be00382bd11561df479680a507621512029c03700a64b5c0034053800e00dc6bf803700b22b0c03780370516014c03d800711565bf48b98e0d1e4e2ada03dc053006e0164606807b1c1a015c0408b05162e3b646228a250141020601b805300de01f602b8c0d0f16205c5588e0d001621440258ab680f7001c15e877d11563cb41d8922a80c3001c25e803680b303f40034053800e00dc6bf8053006e1dc400382bd115601640538337093e3cb45bc83b100c2)) (q (ReplayFast.packedGroup 6 0x3f4207ec0010afe1dbc3028d3f25fa1fac148969123324cd47504009813601cc0048fd081ab000451e84dd1c6502ee3b780d301aa0c0c8bb407389123f4403980bb109e288c61d978b08fa0cca039c3ef00e602ec427800b9586002c55b40bb8156026a039c001013602ac06c884f145a288c61d8d1715562acc52a89df1456235c5128a3707de205c258871b15862adc2f187c32f021f0489c8bdb1b822e8c3ee8cc90a8624b44a58abb0bae0a9c03980bb14e61d8483a409b80b21edc55e809b00b103e64278a25146e0a7a07bc0d9000103b65ef8a5c8137122404d40cd819a2bec3b58a8281c302d406bcbdf1561028607484d2813701645618ab901361bbc3a3884d144a28ac5118a3713ee30ec3e18cf315562acc07091391b4d026e55c805901362aac3a38e611559026e5618ab9014203b43db8aab15622af43618747109a1f0404d8fd1144628ac69c87b701ae03e452a80fb0e8e1bbc55784671a8e29cc0d686dd01ee49b207dc001116a3f441948354813b03a4434809d24c503e600088b506560d5206bc00107d23f4445a85f90afe034c37580ef084a0d52050c3ef15862ae44278a23187628ac4fb8a2501da1d1c3e180d7014103be0778fd081ef56fc4d540efaa0220ca050c0e9109a28b44ef8a23187628ac4fb8a25188a02845688ac9159e205c94593df1912041410688f081db016456180ed07be03bc55540f39df20002078c0010cae612a076c05901da2aaa077c09b157103b670680ed1585035e06b8ab681db213451287c3144630ec51589f7156e035c55c40e985c60002073c3991ecd02fe05f82430e9d039629e800281c708f426f40e18d220f4443b400b956204b455940018016000206fd1390131035e51b9139244202e206ac57f0bf2127c4bb956e807700ec5b140d382ee22d42bf86a30bf21baa068cad115962b1c9cf8dd71db5033e0ed9600819b1d543a98a7881171fac04540cb945a277c5118c3b196a19dc4398bdb041a430c6c1812506c903260ab832d077e0f1c5d884fc818f105401840c5a91e06e2061c7eb0dfe4acc3ce845328c2035a05fc6ff03d21d0419d83432aee550c7ac400180020a2a05bc77100f5001e003846a8167001c18a40b1800e1fba057c0071995029600386388143001cb4f4097800e560a03cc0071e1901ae003967480d3001cb394051800e0542021c0070cdd00463e19812800301648a9806900c6000455c801100a22b0c0038747109a288c61d8a2b13ee010c5538a9d15261f0c76a80a080870164021874700f1010e3a3884d196a010c91e8ae480871d1c42687c3144630ec51589f701723b54556401180b2025c5478ac30e8e2134512910f0dde279c51b87c3144630ec51589f71362256402880110b661f04679928b156e3d7c05c88e911da00a446788e50d0649e4480892f128e26a443b8f2b046205140a080a5015e01ac55580b100863f42058c59909f618b2021c59f0b961d1c4268a23187621dc1e185b32152055c20c81d307363b141b584411086010c47b406b907a0c74035968c815f01443a3884d144a1bbc51b87c3221e288c61d8a2b13ee2adc7af80b90d060fbc4d9813d0592004443b83c32e5e3f440ab84191abd029651689df102e1b348b78ef7156501ae0da8193225601ac21d88c080fb055c1b58d612a860f041e3832c808739b49d887c700860efc3d2832d04860f02028c05922a601a403180590022014404b8ac300fa0f7a051c747109a288c61d8a2b13ee4f043e087c3145e236c0519279079a5cec5d081fe81471d1c050c723017101f63a3884d144630ec51589f727821f043e1807d15590146561809700c2014402c801107be1d1c377884d144a28dc3e18a23187628ac4fb8cf3057a22d404d8a8f1ebe369c09b868d2a0221dc1e18aab2ca22a1c2be983881371d1c4268a23187628ac4fb8099070a322204cc7c30e8e1bbc67987c11b4e40f494e409780022ae2028cac300b20184547805100c7001cad34051800248e4512801100a228dcb4d4051a4722894a7e8a23187628ac4fb80510dde33cc04b950100c6011c04a4097946e1f0c09b8f5f1b4d025645a9501105a20bc2bb973680a30fbc40b94fd0b660144541407d909a288c61d817f0e462392016c02d2509018e45a857f1d71000601280590002122455e40558cee164c02a92a480030004012c7b700b10006003802500022af202bc1952fb90006003809500ae000454780110ee2016403e815100c63f4437f87eb08a5018e031884f144a288c8878c3b012e3f443f586ff082a060a04bd7791f6500ce2f88032812b001c02b8a8f012a0bdc5ab8aeb0716322204ac00700ae000403e815100b2024e7e886ff0fd61e7c3ce808b0ede5184859820281171e7c206882f05020afa03ec3df002101de37f87eb0f3e1dbc2bf883128ba515a02bc001151e016455e884f144a443c02b40638ee20324713849f1852212424583c080af3f440318aaa8003001c000802596be2d641998fd08003213c003805900022a3c5128a23145a277c02b8abd0ee200940a88fd10fd620b42ae93e7156d009600880250b3e17c47e880338ee203fc3f5900505ba0a44abb917728da17a2012d10f136228dc38d80110f5a00945578037156500963b887c31ebe30ec2bf86051a7e1c6c7e887c111da233c505891d15c6) (ReplayFast.packedGroup 6 0x30ec68b8ab700aa2aca003c01916d602d40049239144628b461d8d1713be001c043803f04fe21c455b8ab300fe164c3e18180800f000404695a908e63f4499c80072d7a00ac0948d410385025e00c80510036024e049807da9fa3f44030c00901060212013c0bb14f9006e02c8097004e006c76f807c8037009c04b807d00021df42bf8613003613bc22d810300120b5c77d8061124231145128f1880fb000400482d71df60382013c001012e0cbc05a800905ae009c03e8b050ebe5bb45ef8373239e2c5a03ec0271dbe009c04b807d0032014405a80091fa22f7c044c0c3013901f6000832f00120b5c8e783731dbe5bb2013c0971586000400c808900fa2adc7e888170f1619dc0bc80271559025e02c809700123f44000982509bd025e00c80971586027e7e880510012020c04280c31c19020e000815701050216000884b144630ec004815705ae0eec72d8c1b1ac238741e18caf07d621d419681590f8e021204ece0d109628945118c3b145627dc51b8adf15e62c2c22f8b0d0f861f046188ed52782369c4778238812f2b0c3be801900a23f4403dc0010012055c04180010012055c16b83bb00f6306c6b08e1d195e0fac19681590f3202163cd83bf0066060a041c2451a821c1c17a933880fb000400c8089156101ee000800906e64ce42bd800902ae0ef4416832d0f8e19c44ba4071988a28dc04e40198032018a029c2b10001006602c80010012006409397d1072e02d407b8a1300f639c45588bdf01d5006602c800100120e5c195809f00e25f4400c80b500a601ee4258a25196a31141f78fd100d62f7c0528b1680e3000415e839718ee0f6444f965880a7014c706406b800200241cb815700d22e2c6a08cc507860eecaf68671019101a600083b9072e0b5c03e40618e8e2c32004c06300b21224004403b815e0c94058402194f60c9c52e4015958601ac04b80790cfa04b4059400d80020f1c1f383e101ba0cb2004c06300120054006802100762dac04880590206020c7e8403b80122dac048805900e23f42010c01515860034028802103ae00840048b6b00b2024408a80010ee20fdc14892fd1b1600ec034968880771dc4416819b0b010086000800916d61dc402c80910626029c00d85e3019e514479a8fb3048e291c51b85db18f900560008021001200ec7e980d900c202f40be88b51586016405a8313142600540784061800200ec0048fd301b22b0c02c800d00420fbc55b806100f6284c425407b80160162030c3ef1426212c06d81091fa100ee006803b00b2014e0858fd080770034004831300c21fac01d82bd0ee21bfc14a8fbe807700043b895cd1e6a413c2ed4033810a0002010c00100120c4c0198fd3158603640108059007622d40be85fd015100ee000800900662adc02c8fd301b2003418980ad15860fbc509884b01b60ee47e887eb01fd00ce000800d0ee20af4019803b116a014c00f817b106d00ee02c800d057a1dc401d807a81571fd42b8883080770164055800c806700340048313021e016400082bd003202da00ac00d0e36205c019884b144a288c51b91390d2a2c1c579803b0029029634a80a181422c2a006c00d00b202940988ab8817729dc1f88a80801b016400080090176003406880f31fa62b0c05a80d9017a03344258a231a2e2f7c5868b07273e2bca079c00101a202ec45a800906263f4c561817d01e303ac0788e5481d70aec26f40df87f205c2068c00d017603ec5618ab914621d1c068884b144a28ac5118a3713ee30ec06f400d800202ec45a8009062600347e98ac301b217f40be8021015303ac054818d056a10cc078c43106e62fec1e183ae81332a341938a6e801b02ec004831301f62b0c0068a311c1a00cc4258a251456288c51b89f7187644e404c8ab8801b000408782bd01e603c418b97a3001a195c75e410f8002391404f810f02ba0fb45fd857d1aed03ee07d80ba821f000426d809e81b732d405040bb95563c645618a251456288c4fb8c3b156e28dc89c922115724f7c06d405380a602ea07cc59f08050026004805881370f0c817400980123f4201bc75f15b900ce5638e9b1591002607c800922a500565798b17006e2c1a004c0090136042c50980330542205c00a878b109a288c561809b0e36041602f8ab28067005404d8033001204145098ab10b1a21345128c45078904163f586ff0ee20af469b9487197e18da019c09b001200cc5098e5f002a026c15080090066284c40b83ef10d20dcc08781051585043e00087eb116a17c48cc82bb232225cc3698289094a3122082c84d01361c6c065c0cb156d00ce2cf86ff0ee20af40198d371d4232fc2c04015802a454a06ec79506710056082809b01ba002400a40dd821e026c202800907ca0374041c7eb0ee21bfc04140dd80021dc43f586ff07720c041fb9317052255dc97e83c128da10bc2f4815f2da60374371812a821f0414004809b021e00563f586ff0029043e004810b013504263f5810b00021bfc20c879f02125eac97e8bfd011e1d5cb48410b8fd60a5a082c00101360ee43f586ff01ff0424adc406f80de2d62004c00922a501ce00083bb037a3422004c0730136002403b80ff1fa1040e000857f0ede184c197801b148a51441a384991d66362c0ba40ff80e615fc04d876f1d420ae43f586ff0f3e413c64a407780ee))) (q (q (ReplayFast.packedGroup 6 0xfc3b8809d057a02ac0329543116a01141b540118012000c37f87eb291e030c7e19543016a01fc062400b8dfe167c05880ba8007454c24480031fa10016006807880030b0401f801b019e0004bd580cc8007018c3c58003000e0014009800b007a0044425800d144629745868a7b160e1f040804011800e000c58b8a8d169629bc04c8b27197234bc88586ef08d2118c03a806d1456288c96388d713ee345c96492a1183200445c0400b8012055c011800b0006001c16f9239144a28b44ef8a231a2e28ac4fb88d7146e31140028013003e2c5c5468b4b14de2d045788b272be234bc9cb86ef091a0bb40d994f708c60124965400b8012020c1dd8007000a004c00183ef0036016c06480df1fa6002c91c4013800a1e2c001800700260b7c91c8a2b144627dc61d80211912096c0068adf00562c5a010c00902ae0084011c4df006208f405240218026000c00382df2472289451689df146e172c0028817003e2c5c5468b4b14de2d0457887c30dde202c0b681b3272e019c36782e50a6e45ba00fc00300f9004e00183710012006c001878b000a0fbc0348017009622d402d8007007e28945158a23145a28dc4fb8c3b122621a412d801301a615fc2fc9501008203bc3758fc303ee109404b401380061e2c00283ef002e001c023800d01da02540108b17161a29ec5798137233e004c67a8da6802f212c0068cb501422c5a00ac03f0832055c0468015014900160028003000e0a0c16f8009007e32241b980c1266636d400ad7ab011d0016001800900b6006c01f8f9f000a54040208fc30d62029c0008089016a5eac07387a10a8e586a002c01b01520f5c07a40039fa2000c202878b000a00362c68009068a212c02796ed1c8e28941c7838d188a26c493185230052233c4d4891d245e10e40724005803e000c0118efc80073f44031800d003e005c3c581e70012205c01d8015000e212c5128a2b13ee26c451b8c45144600241a2802d007a498c434808701da4e5c1c685b700da148c1ca8029119e001437d92091352247400185410049005e03185cb001a007c0f38007102e005cb328a251456311451b89b113ee00ec2c6886904b61a54027926312424e5c0368523047e23a417292090e1e118c0c789911a1a1ca455c403b800e297456f8b1700762c32012c4fb0099005e004800d002b020c0428ac2801b3f44004805b000e007c0128ab1002e0fbc01f884b144630ec027807300e2005406f84df001a550c07340718012001c00b801b00e6055c06480770ce2026a012c0251fa1016e1ea8243015d009600f8ab107de0094027c58d00120d1442596ed1c8e289412d852300e10096004806900c5007e0128fd100b6007c55e403b864a028a00fc007003e013c048402d909628ac51189f71876345c016401f80763f443c581e7109a28ac51189f71876345c00f804f010e00b40518ac2810f2c7402f8b4a805b001c004834515e229645708ae7233e4f04016404f9fa2002404980b3015a02e405a40459e36021a00fcfd10076007c55c80091fa2213451689df122628ac4fb80930b66079c0038aad014629bc3e187c10dde32241c7801111d224040229199168101164d6816d1c56011474b86cf033a013a00fc59f0012024c003803f0036005c15e80b3013a02d406080bd1f4a11c4282845903ca0d4c24b9543003e02dc746821e80773f440f380070012031c5a2965301ae00ec0518aea81af00fc20c809c818f00240498419018d034601f86ff0ffa381202bc0572ecd033e01f82c1108d001e0038062819b1c1c10e400185560002061c2eb0001030614c8000817b0bfc00040bb86be000205cc229000102de0608000816b045c000406580ca0002059c797000102c6b578000815f0ed400040ad9c9e0002054c3410001029eb488000808b03a402240a59836000204ec3ab0001025e4a7800081276094000408f853a0002046d3390001022650f8000810f3414000407f811e000203bcb8b000101561858000807f0b5c0004031873e000200dc397000100660de8000802f0ca4000400780b2122402c8ac3000200fc00c801b0062284c5b5884d144630ec51589f7000e02d4004801719123f441b9825b00aa1bfc3f5800f1c3a0f0c5cc9285023e2f7c5834055803202d45ef8adf00572c3472e802a802f0004509801916d6002400b8c888063001c00d80311586006403b801916d653f491c8a2b144627dc61d801916d6322412d8aad1cba0e3c05c8ab8807f006401880070002002416b91990cb6195c7e8839f047a0da46da835906de2e64694810d088900c6000800700123f440ab83e109be4ce411e8c1a802f3f441b98157002d00be3b08a7a802f038c60d40078036006405a800900a2001c5098017005e2f7c7e88089162d00be003801900a2002401780c31fa100be000801b000e011c00c8b6b00a2002416b8c8b06e64f3cbd583691b6a1afc76340178036001c509801900a2205c017884b144a28ac51689e7188a28dc46b89df0126006405a8a8d15e2085400b402f800200240468001082a10647e8803102ae00ba003c0071585005e5a087c1162e1f0c64493970022239447089ad002e1c5c0d69840800f0064028801b012e001c01f876f1fa21bfc045403f816a53f406b402b871e02e2003c01916d612c4003871b01f2213c5128a231362) (ReplayFast.packedGroup 4 0x3f42009c0130019003e4278a25188a000c00480050e262482006ce0d0005001626f8031007e055c73384de8007000c02c400180120044063800080073f440078003001a10143c5800480070024006800301a23f42007c489001b3f44006800f0f16001400a8019000e003414182df0006002401f80572566041c64483731b6a3dac6a0823d07760154196813302e500660048053000500560068fab001a003c3c580050012000c00c83bb002a001c006800f012200fc02b92b3020e32241b98db51ed60dac11e832d02b2137c1de83bf0066010a00cc6ff007e00640ec97a0803f014c00440159fa20024007800307de2ac40278052801f3f440078009007e000c005878b001a000c38d884b14461edc037400f8012000c37f80ce801b3f4400a878b001e007c0068ab0803f0184199401d8dfe1faca479198802f1bfc3b7808a802b003c0088009007e000c005878b102e1c6c00383332cca041451140118012031c00a400f9fa2000c008884b1446205c38d80090f161bfc3f5948f001e005c26f800d162e017c5834017801e001c00f801d0f16000c008884b144a31141f78009002e07f40ab806b00ee0d1caa1400f803e000c3f580090dfe006c0078fc3017d007e3c580111096288c61d8ab1001a01c2008c0111fa1004e004801b000e)) (q (ReplayFast.packedGroup 3 0x311400d8ea9006e017400a8ee9001e064200dc78b102e003438d80070a02288c02f8091155a2ac452f8ee9001e2ada002cfd10026000c3a180090666001404f805100f5004e0098fd102160032009c009001a002c558801b07de03540098fd10b1a205c004803f068a0ccc00c8ab7007219dc4da8a3513ae1b245bf9263006a21a200cc00d0e36032c4274013801202040064011803e0032005c0110026002c7e840158006001c3af8a5a80170034004803f00160062009c0111fa2004c0038333002a2ab47748a548033001c0098817001a1c6c001878b06661404511805f0ebe2bd200ac00d01fa2ada008c0130022) (q (ReplayFast.packedGroup 2 0x3f4400280031586284c17b800d000e3aa4000802f00120b7c0078761004d00260028003000200bc00382f71586382c1f78fd3001e00640084001800a000c17b8a13001a2b0c7058007001200047e9801d00320fbc0288016800b001419a8002800b12247e880050026001c006800b00060ccc0488501144a) (ReplayFast.packedGroup 0 0x28b00b2001400182f70912))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h61 h64 h91 h110 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u118 := (R u54 Z2753 54)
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
  have u50 := (R (R (R Z4070 u27 27) u91 91) u114 114)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2845,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,Z3813,Z985,Z985⟩,(R Z1611 u64 64),Z2258⟩,⟨⟨Z450,Z3247,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4040,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,Z2390⟩,⟨⟨Z616,Z3415,Z616,Z616⟩,⟨Z1303,Z4110,Z1303,Z1303⟩,Z1880,(R u121 Z2528 121)⟩,⟨⟨(R Z787 u72 72),Z3620,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1488,(R Z2059 u72 72),(R Z2694 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2891,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z3854,Z1003,Z1003⟩,Z1628,Z2275⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3300,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1181,Z4058,Z1181,Z1181⟩,Z1783,Z2414⟩,⟨⟨(R Z656 u46 46),Z3469,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1392,Z4128,Z1392,Z1392⟩,(R u54 (R u6 Z1921 6) 54),Z2613⟩,⟨⟨(R u65 Z834 65),Z3661,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1513,(R u121 Z2096 121),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z2942 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1043,Z3879,Z1043,Z1043⟩,(R u1 Z1655 1),Z2317⟩,⟨⟨Z538,Z3317,Z538,Z538⟩,⟨(R Z1212 u72 72),(R (R Z4075 u27 27) u91 91),(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R Z1825 u44 44),Z2434⟩,⟨⟨(R u7 Z700 7),Z3519,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1424 u91 91),Z4146,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u7 Z1976 7),(R Z2646 u123 123)⟩,⟨⟨Z882,Z3716,Z882,Z882⟩,Z1533,(R u110 Z2150 110),(R u54 (R u50 Z2770 50) 54)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z3101 u122 122) u123 123),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4023,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1698,(R u110 Z2372 110)⟩,⟨⟨Z570,Z3352,Z570,Z570⟩,⟨(R Z1263 u91 91),Z4092,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1844,(R u110 Z2473 110)⟩,⟨⟨Z739,Z3570,Z739,Z739⟩,Z1465,Z2019,(R u50 Z2662 50)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3763,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1576,Z2203,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z3823,Z990,Z990⟩,Z1615,Z2262⟩,⟨⟨Z459,(R (R Z3260 u123 123) u125 125),Z459,Z459⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,Z2395⟩,⟨⟨Z625,Z3424,Z625,Z625⟩,⟨(R Z1317 u122 122),Z4114,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1889,(R Z2537 u114 114)⟩,⟨⟨(R u1 Z795 1),Z3635,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,Z2064,(R Z2699 u114 114)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2903,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1019,Z3861,Z1019,Z1019⟩,Z1634,(R Z2298 u46 46)⟩,⟨⟨Z507,Z3304,Z507,Z507⟩,⟨(R Z1189 u8 8),Z4062,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R Z1794 u67 67),Z2419⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3488,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1412,Z4132,Z1412,Z1412⟩,(R u110 (R u70 Z1940 70) 110),(R Z2618 u59 59)⟩,⟨⟨Z845,Z3670,Z845,Z845⟩,Z1518,(R u121 Z2104 121),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3052,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z3883,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),(R u110 Z2358 110)⟩,⟨⟨(R Z553 u44 44),Z3321,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1216,Z4079,Z1216,Z1216⟩,Z1829,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3545,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1434,Z4156,Z1434,Z1434⟩,(R u71 Z1991 71),(R u50 Z2650 50)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z3722,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1538,(R Z2167 u122 122),Z2807⟩⟩,⟨⟨⟨Z421,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z421,Z421⟩,⟨(R Z1105 u118 118),Z4028,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u50 Z1710 50),(R u110 Z2378 110)⟩,⟨⟨Z577,Z3375,Z577,Z577⟩,⟨Z1281,Z4097,Z1281,Z1281⟩,Z1848,Z2479⟩,⟨⟨Z752,Z3596,Z752,Z752⟩,(R Z1476 u125 125),(R Z2033 u8 8),Z2666⟩,⟨⟨Z953,Z3778,Z953,Z953⟩,Z1584,(R Z2219 u123 123),Z2831⟩⟩⟩,⟨⟨⟨⟨Z141,Z2856,Z141,Z141⟩,⟨Z994,Z3829,Z994,Z994⟩,Z1620,Z2266⟩,⟨⟨(R Z468 u66 66),Z3292,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1769 u3 3),Z2401⟩,⟨⟨(R Z631 u69 69),Z3434,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1321 u122 122),Z4119,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1900 u69 69),(R u50 Z2551 50)⟩,⟨⟨(R u1 Z811 1),Z3645,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R u57 Z2074 57),Z2712⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2908 u118 118),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1028 u5 5),Z3866,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1638,(R Z2302 u61 61)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3308,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1194,(R (R Z4066 u27 27) u91 91),Z1194,Z1194⟩,Z1799,Z2424⟩,⟨⟨(R u70 Z676 70),Z3505,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1416,Z4137,Z1416,Z1416⟩,Z1958,Z2626⟩,⟨⟨Z856,Z3697,Z856,Z856⟩,Z1523,Z2112,(R u54 (R u50 Z2760 50) 54)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z4015,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),(R u110 Z2362 110)⟩,⟨⟨Z557,Z3328,Z557,Z557⟩,⟨(R u57 Z1234 57),Z4084,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1833,(R u110 Z2462 110)⟩,⟨⟨(R u71 Z721 71),Z3550,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1451 u61 61),Z4160,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z1999 71),Z2654⟩,⟨⟨Z911,Z3739,Z911,Z911⟩,Z1550,(R (R Z2191 u44 44) u59 59),Z2813⟩⟩,⟨⟨⟨Z431,Z3231,Z431,Z431⟩,⟨(R u7 Z1118 7),Z4032,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,Z2382⟩,⟨⟨Z590,Z3382,Z590,Z590⟩,⟨(R Z1292 u58 58),Z4101,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1852,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z768,Z3610,Z768,Z768⟩,(R Z1480 u125 125),Z2040,Z2680⟩,⟨⟨Z973,Z3784,Z973,Z973⟩,Z1588,Z2250,Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u54 Z2862 54),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z999,Z3837,Z999,Z999⟩,Z1624,Z2270⟩,⟨⟨Z474,Z3296,Z474,Z474⟩,⟨Z1168,Z4053,Z1168,Z1168⟩,Z1775,Z2410⟩,⟨⟨(R u6 Z641 6),Z3443,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1388,Z4123,Z1388,Z1388⟩,(R u6 Z1909 6),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u65 Z826 65),Z3654,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1509,(R u57 Z2081 57),Z2742⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z2926 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1035,Z3875,Z1035,Z1035⟩,(R u1 Z1647 1),(R u110 Z2307 110)⟩,⟨⟨Z530,Z3313,Z530,Z530⟩,⟨Z1202,(R (R Z4071 u27 27) u91 91),Z1202,Z1202⟩,Z1811,Z2430⟩,⟨⟨(R u7 Z688 7),Z3512,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1420,Z4142,Z1420,Z1420⟩,(R u7 Z1968 7),(R Z2641 u123 123)⟩,⟨⟨(R Z866 u2 2),Z3710,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1529,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u54 (R u50 Z2765 50) 54)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3097,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4019,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1687,(R u110 Z2367 110)⟩,⟨⟨Z564,Z3337,Z564,Z564⟩,⟨(R u121 Z1251 121),Z4088,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1839,Z2469⟩,⟨⟨(R u71 Z729 71),Z3564,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1455,Z4164,Z1455,Z1455⟩,(R u71 Z2004 71),(R u50 Z2658 50)⟩,⟨⟨Z928,Z3759,Z928,Z928⟩,Z1564,(R Z2196 u59 59),Z2818⟩⟩,⟨⟨⟨Z440,(R (R Z3236 u59 59) u64 64),Z440,Z440⟩,⟨(R u7 Z1126 7),Z4036,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1743 u66 66) u114 114),Z2386⟩,⟨⟨(R Z602 u5 5),Z3388,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1296,Z4105,Z1296,Z1296⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z777,Z3615,Z777,Z777⟩,Z1484,Z2048,Z2690⟩,⟨⟨Z979,Z3791,Z979,Z979⟩,Z1599,Z2254,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2846,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,Z3816,Z986,Z986⟩,(R Z1612 u64 64),Z2259⟩,⟨⟨Z451,Z3257,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4042,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,Z2392⟩,⟨⟨Z618,Z3417,Z618,Z618⟩,⟨Z1307,Z4111,Z1307,Z1307⟩,Z1881,(R u121 Z2529 121)⟩,⟨⟨(R Z789 u72 72),Z3623,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1490,(R Z2060 u72 72),(R Z2695 u114 114)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2892,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3858,Z1004,Z1004⟩,Z1629,Z2276⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3301,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R Z1184 u8 8),Z4059,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1784,Z2415⟩,⟨⟨(R u70 Z661 70),Z3470,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1393,Z4129,Z1393,Z1393⟩,(R u54 (R u6 Z1924 6) 54),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z835 65),Z3663,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,(R u121 Z2098 121),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨Z368,(R u121 Z2943 121),Z368,Z368⟩,⟨Z1045,Z3880,Z1045,Z1045⟩,(R u1 Z1656 1),(R Z2328 u125 125)⟩,⟨⟨(R Z550 u44 44),Z3318,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1213 u72 72),(R (R Z4076 u27 27) u91 91),(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1826,Z2435⟩,⟨⟨(R u7 Z701 7),Z3521,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1426 u91 91),Z4153,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u7 Z1977 7),Z2647⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z3718,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1534,(R u110 Z2154 110),(R u54 (R u50 Z2771 50) 54)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z3102 u122 122) u123 123),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z4024,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u50 Z1701 50),(R u110 Z2374 110)⟩,⟨⟨Z574,Z3353,Z574,Z574⟩,⟨Z1269,Z4093,Z1269,Z1269⟩,Z1845,(R u110 Z2474 110)⟩,⟨⟨Z746,Z3589,Z746,Z746⟩,Z1466,Z2022,(R u50 Z2663 50)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3764,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1581 u91 91),Z2207,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2853,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z991,Z3824,Z991,Z991⟩,Z1617,Z2263⟩,⟨⟨Z460,(R Z3261 u125 125),Z460,Z460⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,Z2396⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1318 u122 122),Z4115,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1890,(R u54 (R u50 Z2542 50) 54)⟩,⟨⟨(R u1 Z798 1),Z3641,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,(R u57 Z2067 57),Z2700⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2904,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3862,Z1022,Z1022⟩,Z1635,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z513,Z3305,Z513,Z513⟩,⟨Z1190,(R (R Z4063 u27 27) u91 91),Z1190,Z1190⟩,(R Z1795 u67 67),Z2420⟩,⟨⟨(R u70 Z670 70),Z3491,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1413,Z4134,Z1413,Z1413⟩,(R u70 Z1944 70),(R Z2620 u59 59)⟩,⟨⟨Z847,Z3689,Z847,Z847⟩,Z1519,(R u121 Z2106 121),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z3884,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),(R u110 Z2359 110)⟩,⟨⟨Z554,Z3323,Z554,Z554⟩,⟨(R u57 Z1223 57),Z4080,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1830,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3546,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1439,Z4157,Z1439,Z1439⟩,(R u71 Z1993 71),(R u50 Z2651 50)⟩,⟨⟨Z898,Z3733,Z898,Z898⟩,Z1543,Z2170,Z2808⟩⟩,⟨⟨⟨Z424,(R u110 Z3200 110),Z424,Z424⟩,⟨Z1110,Z4029,Z1110,Z1110⟩,(R Z1715 u2 2),(R u110 Z2379 110)⟩,⟨⟨Z578,Z3376,Z578,Z578⟩,⟨Z1283,Z4098,Z1283,Z1283⟩,Z1849,Z2486⟩,⟨⟨Z755,Z3598,Z755,Z755⟩,(R Z1477 u125 125),(R Z2034 u8 8),Z2667⟩,⟨⟨Z963,Z3780,Z963,Z963⟩,(R Z1585 u91 91),(R Z2220 u123 123),Z2833⟩⟩⟩,⟨⟨⟨⟨Z161,Z2857,Z161,Z161⟩,⟨Z995,Z3830,Z995,Z995⟩,Z1621,Z2267⟩,⟨⟨(R Z469 u66 66),Z3293,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1156 71),Z4050,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1772 u3 3),Z2404⟩,⟨⟨Z633,Z3437,Z633,Z633⟩,⟨Z1375,Z4120,Z1375,Z1375⟩,(R Z1901 u69 69),(R u54 (R u50 Z2553 50) 54)⟩,⟨⟨Z814,Z3651,Z814,Z814⟩,Z1502,(R u57 Z2076 57),Z2713⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2909 u118 118),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z3868,Z1031,Z1031⟩,Z1639,(R u110 Z2303 110)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3309,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1196,(R (R Z4067 u27 27) u91 91),Z1196,Z1196⟩,Z1800,Z2425⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3508,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1417,Z4138,Z1417,Z1417⟩,(R u7 Z1962 7),Z2627⟩,⟨⟨(R u50 Z858 50),Z3703,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1525,Z2117,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z4016,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1681 65),(R u110 Z2363 110)⟩,⟨⟨Z559,Z3331,Z559,Z559⟩,⟨(R u57 Z1235 57),Z4085,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1835,(R u110 Z2463 110)⟩,⟨⟨(R u71 Z723 71),Z3553,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1452 u61 61),Z4161,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u71 Z2000 71),Z2655⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3756,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1555 u27 27),(R (R Z2193 u44 44) u59 59),Z2814⟩⟩,⟨⟨⟨Z433,(R (R (R Z3232 u59 59) u61 61) u64 64),Z433,Z433⟩,⟨(R u7 Z1120 7),(R (R Z4033 u27 27) u91 91),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1730,Z2383⟩,⟨⟨Z596,Z3384,Z596,Z596⟩,⟨(R Z1293 u58 58),Z4102,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1860,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z771,Z3611,Z771,Z771⟩,Z1481,Z2042,Z2681⟩,⟨⟨Z976,Z3786,Z976,Z976⟩,Z1590,Z2251,Z2837⟩⟩⟩,⟨⟨⟨⟨Z187,Z2869,Z187,Z187⟩,⟨Z1000,Z3839,Z1000,Z1000⟩,Z1625,Z2271⟩,⟨⟨Z478,Z3297,Z478,Z478⟩,⟨Z1172,Z4054,Z1172,Z1172⟩,Z1777,Z2411⟩,⟨⟨(R u6 Z644 6),Z3445,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z4124,Z1389,Z1389⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨(R u65 Z828 65),Z3656,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1510,(R u57 Z2083 57),Z2745⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3876,Z1037,Z1037⟩,(R u1 Z1649 1),(R u110 Z2309 110)⟩,⟨⟨Z532,Z3314,Z532,Z532⟩,⟨Z1204,(R (R Z4072 u27 27) u91 91),Z1204,Z1204⟩,(R Z1820 u44 44),Z2431⟩,⟨⟨(R u7 Z691 7),Z3514,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1421,Z4143,Z1421,Z1421⟩,(R u7 Z1971 7),(R Z2642 u123 123)⟩,⟨⟨Z872,Z3712,Z872,Z872⟩,Z1530,(R (R Z2141 u44 44) u58 58),(R u54 (R u50 Z2766 50) 54)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3098,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4020,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1693,(R u110 Z2368 110)⟩,⟨⟨Z565,Z3339,Z565,Z565⟩,⟨(R u121 Z1252 121),Z4089,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1841,Z2470⟩,⟨⟨(R u71 Z730 71),Z3566,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1456,Z4165,Z1456,Z1456⟩,Z2005,(R u50 Z2659 50)⟩,⟨⟨Z931,Z3760,Z931,Z931⟩,Z1569,Z2197,Z2819⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3237 u59 59) u61 61),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1744 u66 66) u114 114),Z2387⟩,⟨⟨Z609,Z3390,Z609,Z609⟩,⟨Z1297,Z4107,Z1297,Z1297⟩,(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨Z781,Z3616,Z781,Z781⟩,Z1485,Z2049,Z2691⟩,⟨⟨Z981,Z3803,Z981,Z981⟩,Z1601,Z2255,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2847,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z987,Z3817,Z987,Z987⟩,(R Z1613 u64 64),Z2260⟩,⟨⟨Z453,(R (R Z3258 u123 123) u125 125),Z453,Z453⟩,⟨(R u71 Z1144 71),Z4043,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1751,Z2393⟩,⟨⟨Z619,Z3420,Z619,Z619⟩,⟨Z1309,Z4112,Z1309,Z1309⟩,Z1884,(R u121 Z2531 121)⟩,⟨⟨(R Z791 u72 72),Z3632,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1491,(R Z2061 u72 72),(R Z2696 u114 114)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2893,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1009,Z3859,Z1009,Z1009⟩,Z1630,Z2289⟩,⟨⟨Z501,Z3302,Z501,Z501⟩,⟨(R Z1186 u8 8),Z4060,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1786,Z2416⟩,⟨⟨(R u70 Z664 70),Z3472,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1394,Z4130,Z1394,Z1394⟩,(R u70 Z1935 70),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z837 65),Z3665,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,(R u121 Z2100 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u121 Z2944 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z3881,Z1048,Z1048⟩,(R u1 Z1659 1),(R u110 Z2356 110)⟩,⟨⟨(R Z551 u44 44),Z3319,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1214 u72 72),Z4077,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1827,Z2444⟩,⟨⟨(R u7 Z703 7),Z3522,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1428,Z4154,Z1428,Z1428⟩,(R u7 Z1978 7),(R u50 Z2648 50)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z3719,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1536,(R u110 Z2156 110),(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z3104 u122 122),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z4026,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1704,(R u110 Z2376 110)⟩,⟨⟨Z575,Z3372,Z575,Z575⟩,⟨Z1275,Z4094,Z1275,Z1275⟩,Z1846,(R u110 Z2476 110)⟩,⟨⟨Z749,Z3591,Z749,Z749⟩,Z1468,Z2025,Z2664⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3775,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1582 u91 91),Z2214,Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z992,Z3826,Z992,Z992⟩,Z1618,Z2264⟩,⟨⟨Z463,(R (R Z3263 u123 123) u125 125),Z463,Z463⟩,⟨(R u71 Z1152 71),Z4047,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1763,Z2398⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1319 u122 122),Z4117,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1892,(R u50 Z2545 50)⟩,⟨⟨(R u1 Z804 1),Z3642,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,(R u57 Z2070 57),(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2906 u118 118),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3863,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3306,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1191,(R (R Z4064 u27 27) u91 91),Z1191,Z1191⟩,(R Z1797 u67 67),Z2421⟩,⟨⟨(R u70 Z673 70),Z3500,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1414,Z4135,Z1414,Z1414⟩,(R u110 (R u70 Z1946 70) 110),Z2621⟩,⟨⟨(R u50 Z849 50),Z3690,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1520,(R u121 Z2107 121),(R u54 (R u50 Z2758 50) 54)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z3885,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1675 65),(R u110 Z2360 110)⟩,⟨⟨Z555,Z3325,Z555,Z555⟩,⟨(R u57 Z1225 57),Z4081,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1831,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3547,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1440,Z4158,Z1440,Z1440⟩,(R u71 Z1994 71),Z2652⟩,⟨⟨Z902,Z3735,Z902,Z902⟩,Z1544,Z2181,Z2811⟩⟩,⟨⟨⟨Z425,(R (R (R Z3206 u118 118) u122 122) u125 125),Z425,Z425⟩,⟨(R u7 Z1113 7),Z4030,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1720,(R u110 Z2380 110)⟩,⟨⟨Z579,Z3378,Z579,Z579⟩,⟨Z1286,Z4099,Z1286,Z1286⟩,Z1850,Z2488⟩,⟨⟨Z758,Z3602,Z758,Z758⟩,(R Z1478 u125 125),(R Z2035 u8 8),Z2678⟩,⟨⟨Z965,Z3782,Z965,Z965⟩,(R Z1586 u91 91),(R Z2221 u123 123),Z2834⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2858,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z997,Z3833,Z997,Z997⟩,Z1622,Z2268⟩,⟨⟨(R Z472 u66 66),Z3294,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1158,Z4051,Z1158,Z1158⟩,Z1773,Z2408⟩,⟨⟨(R u6 Z635 6),Z3439,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z4121,Z1386,Z1386⟩,(R Z1902 u69 69),(R u50 Z2557 50)⟩,⟨⟨(R u65 Z821 65),Z3652,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1505,(R u57 Z2078 57),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2910,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z3873,Z1032,Z1032⟩,Z1640,(R u110 Z2304 110)⟩,⟨⟨Z527,Z3310,Z527,Z527⟩,⟨Z1198,(R (R Z4068 u27 27) u91 91),Z1198,Z1198⟩,Z1802,Z2427⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3509,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1418,Z4139,Z1418,Z1418⟩,(R u7 Z1965 7),Z2630⟩,⟨⟨(R u50 Z860 50),Z3707,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1526,Z2126,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3095,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R (R Z4017 u27 27) u91 91),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u65 Z1682 65),(R u110 Z2365 110)⟩,⟨⟨Z560,Z3333,Z560,Z560⟩,⟨(R Z1237 u27 27),Z4086,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1837,(R u110 Z2464 110)⟩,⟨⟨(R u71 Z726 71),Z3555,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1453 u61 61),Z4162,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u71 Z2002 71),Z2656⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3757,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1562,(R (R Z2194 u44 44) u59 59),Z2815⟩⟩,⟨⟨⟨Z434,(R (R (R Z3233 u59 59) u61 61) u64 64),Z434,Z434⟩,⟨(R u7 Z1122 7),Z4034,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1741 u66 66),Z2384⟩,⟨⟨Z599,Z3385,Z599,Z599⟩,⟨(R Z1294 u58 58),Z4103,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1866,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z772,Z3613,Z772,Z772⟩,Z1482,Z2043,Z2682⟩,⟨⟨Z977,Z3787,Z977,Z977⟩,Z1593,Z2252,Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z2884 u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z3840,Z1001,Z1001⟩,Z1626,Z2272⟩,⟨⟨Z481,Z3298,Z481,Z481⟩,⟨Z1174,Z4055,Z1174,Z1174⟩,Z1778,Z2412⟩,⟨⟨(R u6 Z647 6),Z3446,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z4126,Z1390,Z1390⟩,(R u54 (R u6 Z1915 6) 54),Z2597⟩,⟨⟨(R u65 Z830 65),Z3658,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1511,Z2086,(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3877,Z1039,Z1039⟩,(R u1 Z1650 1),(R u110 Z2311 110)⟩,⟨⟨Z533,Z3315,Z533,Z533⟩,⟨Z1207,(R (R Z4073 u27 27) u91 91),Z1207,Z1207⟩,(R Z1823 u44 44),Z2432⟩,⟨⟨(R u7 Z694 7),Z3515,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1422 u91 91),Z4144,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u7 Z1973 7),(R Z2644 u123 123)⟩,⟨⟨Z873,Z3713,Z873,Z873⟩,Z1531,(R (R Z2142 u46 46) u58 58),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z3099 u122 122) u123 123),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),Z4021,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1695,(R u110 Z2369 110)⟩,⟨⟨Z566,Z3341,Z566,Z566⟩,⟨(R u121 Z1260 121),Z4090,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1842,Z2471⟩,⟨⟨(R u71 Z732 71),Z3568,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1457,Z4166,Z1457,Z1457⟩,Z2011,(R u50 Z2660 50)⟩,⟨⟨Z937,Z3761,Z937,Z937⟩,Z1570,Z2198,Z2820⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3245,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1129 7),Z4038,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1745 u66 66) u114 114),Z2388⟩,⟨⟨Z610,Z3412,Z610,Z610⟩,⟨Z1298,Z4108,Z1298,Z1298⟩,(R Z1876 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z784,Z3618,Z784,Z784⟩,Z1486,Z2051,Z2692⟩,⟨⟨Z982,Z3810,Z982,Z982⟩,(R Z1609 u64 64),Z2256,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2849,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z989,Z3818,Z989,Z989⟩,Z1614,Z2261⟩,⟨⟨Z457,(R (R Z3259 u123 123) u125 125),Z457,Z457⟩,⟨(R u71 Z1146 71),Z4044,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,Z2394⟩,⟨⟨Z622,Z3422,Z622,Z622⟩,⟨Z1312,Z4113,Z1312,Z1312⟩,Z1886,(R u121 Z2532 121)⟩,⟨⟨Z792,Z3633,Z792,Z792⟩,Z1492,(R Z2063 u72 72),(R Z2697 u114 114)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2902,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z3860,Z1013,Z1013⟩,Z1633,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z504,Z3303,Z504,Z504⟩,⟨(R Z1187 u8 8),Z4061,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1789,Z2418⟩,⟨⟨(R u70 Z667 70),Z3477,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1395,Z4131,Z1395,Z1395⟩,(R u70 Z1938 70),Z2617⟩,⟨⟨Z840,Z3666,Z840,Z840⟩,Z1517,(R u121 Z2102 121),(R u54 (R u50 Z2754 50) 54)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z3882,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1661,(R u110 Z2357 110)⟩,⟨⟨(R Z552 u44 44),Z3320,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1215 u72 72),Z4078,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1828,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3524,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1431,Z4155,Z1431,Z1431⟩,(R u71 Z1988 71),(R u50 Z2649 50)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z3721,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1537,(R u110 Z2161 110),Z2806⟩⟩,⟨⟨⟨Z417,Z3158,Z417,Z417⟩,⟨(R u70 Z1100 70),Z4027,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u50 Z1707 50),(R u110 Z2377 110)⟩,⟨⟨Z576,Z3373,Z576,Z576⟩,⟨Z1277,Z4096,Z1277,Z1277⟩,Z1847,(R u110 Z2477 110)⟩,⟨⟨Z751,Z3593,Z751,Z751⟩,Z1471,Z2028,Z2665⟩,⟨⟨Z951,Z3776,Z951,Z951⟩,(R Z1583 u91 91),(R Z2217 u123 123),Z2830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2855,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z993,Z3828,Z993,Z993⟩,Z1619,Z2265⟩,⟨⟨Z466,Z3291,Z466,Z466⟩,⟨(R u71 Z1153 71),(R (R Z4048 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1768 u3 3),Z2399⟩,⟨⟨(R Z630 u69 69),Z3430,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1320 u122 122),Z4118,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1895,(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨(R u1 Z806 1),Z3644,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,(R u57 Z2072 57),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2907 u118 118),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z3864,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3307,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1193,(R (R Z4065 u27 27) u91 91),Z1193,Z1193⟩,(R Z1798 u67 67),Z2422⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3501,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1415,Z4136,Z1415,Z1415⟩,(R u110 (R u70 Z1949 70) 110),Z2623⟩,⟨⟨(R u50 Z854 50),Z3696,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1522,(R u121 Z2109 121),(R u54 (R u50 Z2759 50) 54)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z3886,Z1057,Z1057⟩,(R u65 Z1676 65),(R u110 Z2361 110)⟩,⟨⟨Z556,Z3327,Z556,Z556⟩,⟨(R u57 Z1226 57),Z4082,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1832,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3548,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1450 u61 61),Z4159,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z1997 71),Z2653⟩,⟨⟨Z905,Z3737,Z905,Z905⟩,Z1549,Z2188,Z2812⟩⟩,⟨⟨⟨Z428,Z3211,Z428,Z428⟩,⟨(R u7 Z1116 7),Z4031,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1721,(R u110 Z2381 110)⟩,⟨⟨Z580,Z3380,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4100,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1851,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R Z760 u8 8),Z3603,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1479 u125 125),Z2038,Z2679⟩,⟨⟨Z972,Z3783,Z972,Z972⟩,Z1587,(R Z2222 u123 123),Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2859,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z998,Z3835,Z998,Z998⟩,Z1623,Z2269⟩,⟨⟨(R Z473 u66 66),Z3295,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,Z1774,Z2409⟩,⟨⟨(R u6 Z638 6),Z3441,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,Z4122,Z1387,Z1387⟩,Z1905,(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u65 Z824 65),Z3653,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,(R u57 Z2080 57),Z2738⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2911 u118 118),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z3874,Z1034,Z1034⟩,(R u1 Z1644 1),(R u110 Z2306 110)⟩,⟨⟨Z528,Z3311,Z528,Z528⟩,⟨Z1200,(R (R Z4069 u27 27) u91 91),Z1200,Z1200⟩,Z1806,Z2429⟩,⟨⟨Z686,Z3510,Z686,Z686⟩,⟨Z1419,Z4141,Z1419,Z1419⟩,(R u7 Z1967 7),Z2639⟩,⟨⟨(R u50 Z863 50),Z3708,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1528,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u54 (R u50 Z2764 50) 54)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3096,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4018,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1685 65),(R u110 Z2366 110)⟩,⟨⟨Z561,Z3335,Z561,Z561⟩,⟨(R u121 Z1249 121),Z4087,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1838,Z2466⟩,⟨⟨(R u71 Z727 71),Z3563,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1454 u61 61),Z4163,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u71 Z2003 71),Z2657⟩,⟨⟨Z925,Z3758,Z925,Z925⟩,Z1563,(R (R Z2195 u44 44) u59 59),Z2817⟩⟩,⟨⟨⟨Z437,(R (R (R Z3234 u59 59) u61 61) u64 64),Z437,Z437⟩,⟨(R u7 Z1124 7),Z4035,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1742 u66 66) u114 114),Z2385⟩,⟨⟨(R Z601 u5 5),Z3386,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z4104,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1869,(R u57 Z2499 57)⟩,⟨⟨Z775,Z3614,Z775,Z775⟩,Z1483,Z2045,Z2683⟩,⟨⟨Z978,Z3789,Z978,Z978⟩,Z1595,Z2253,Z2839⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2890,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z3841,Z1002,Z1002⟩,Z1627,Z2274⟩,⟨⟨Z487,Z3299,Z487,Z487⟩,⟨Z1178,Z4057,Z1178,Z1178⟩,Z1780,Z2413⟩,⟨⟨(R u6 Z650 6),Z3456,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1391,Z4127,Z1391,Z1391⟩,(R u6 Z1918 6),Z2606⟩,⟨⟨(R u65 Z832 65),Z3660,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,(R u121 Z2093 121),(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3878,Z1041,Z1041⟩,(R u1 Z1653 1),Z2315⟩,⟨⟨Z535,Z3316,Z535,Z535⟩,⟨(R Z1210 u72 72),(R (R Z4074 u27 27) u91 91),(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R Z1824 u44 44),Z2433⟩,⟨⟨(R u7 Z695 7),Z3517,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1423 u91 91),Z4145,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u7 Z1974 7),(R Z2645 u123 123)⟩,⟨⟨Z876,Z3715,Z876,Z876⟩,Z1532,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z3100 u122 122) u123 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4022,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u50 Z1696 50),(R u110 Z2371 110)⟩,⟨⟨Z569,Z3351,Z569,Z569⟩,⟨(R u121 Z1261 121),Z4091,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1843,(R u110 Z2472 110)⟩,⟨⟨Z735,Z3569,Z735,Z735⟩,⟨Z1460,Z4167,Z1460,Z1460⟩,Z2016,(R u50 Z2661 50)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3762,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1575,Z2201,Z2821⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3246,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1130 7),Z4039,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2389⟩,⟨⟨Z612,Z3413,Z612,Z612⟩,⟨Z1300,Z4109,Z1300,Z1300⟩,Z1879,(R u121 Z2525 121)⟩,⟨⟨(R Z786 u72 72),Z3619,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1487,Z2054,Z2693⟩,⟨⟨Z983,Z3811,Z983,Z983⟩,(R Z1610 u64 64),Z2257,Z2844⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
