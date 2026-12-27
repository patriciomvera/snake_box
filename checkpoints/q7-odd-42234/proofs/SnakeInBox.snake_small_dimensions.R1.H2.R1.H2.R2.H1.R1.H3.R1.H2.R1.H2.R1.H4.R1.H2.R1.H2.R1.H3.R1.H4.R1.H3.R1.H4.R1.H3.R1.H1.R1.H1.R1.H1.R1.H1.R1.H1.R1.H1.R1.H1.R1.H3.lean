import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 100065759117336) (lf 128104984289445) (lf 128104984289445)) (lf 1581121) (lf 9150593986187843240088)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 131954281152576) (lf 16040468655) (lf 16040468655)) (lf 125908377247941) (lf 140202833862863)) (node (node (lf 120409073885339) (lf 3211569) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465954168982) (lf 138554572243056) (lf 104465954168982) (lf 104465954168982)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 123705863954585) (lf 3277149) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311931) (lf 5704933443) (lf 9298240007367613317292))) (node (node (node (lf 13423149193) (lf 210015244632158) (lf 13423149193) (lf 13423149193)) (node (lf 10994520702001000833058) (lf 102265856147496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389105) (lf 14899962010)) (node (node (lf 118209782145171) (lf 3162383) (lf 118209782145171) (lf 118209782145171)) (node (lf 11215908654132681343016) (lf 123159530176596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 113263121064130) (lf 53332690051153)) (node (node (lf 6241394717) (lf 3277117) (lf 6241394717) (lf 6241394717)) (lf 12953526455) (lf 5436465227) (lf 1630363545496281162)) (node (node (lf 3422871587) (lf 3457381) (lf 3422871587) (lf 3422871587)) (lf 12953559213) (lf 1531274456545656852) (lf 140203773485263))) (node (node (node (lf 1204243) (lf 141304359002353) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 116560447045686) (lf 7315234859) (lf 7315234859)) (lf 9445602264933327044768) (lf 68725987057741)) (node (node (lf 10330428900450345582600) (lf 3375385) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1080969475564880044) (lf 139652339056726) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 128106595147913) (lf 141302345375905)) (node (node (lf 6375612447) (lf 3211591) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 16040714443) (lf 62129722712109)) (node (node (lf 11611185315) (lf 3482023) (lf 11611185315) (lf 11611185315)) (lf 69823350956079) (lf 12617996332616565440534) (lf 141303419363561))) (node (node (node (lf 1243008891927830546) (lf 141303956250817) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042021443) (lf 69825498701855)) (node (node (lf 6789122479188201341064) (lf 3178789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12617810068) (lf 1867876) (lf 12617810068) (lf 12617810068)) (lf 58829979607107) (lf 195720318328868)) (node (node (lf 14966579351) (lf 3375445) (lf 14966579351) (lf 14966579351)) (lf 11584834534455803985946) (lf 114912858317001) (lf 132507057873069)) (node (node (lf 95668787273890) (lf 3219847) (lf 95668787273890) (lf 95668787273890)) (lf 140200686117047) (lf 123709622509721) (lf 24830951474)))) (node (node (node (node (lf 1335443) (lf 208915598639164) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 116558433779736) (lf 128105521160329) (lf 128105521160329)) (lf 35738356228145) (lf 1794139)) (node (node (lf 47832447049751) (lf 3514795) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 116561655005256) (lf 12819226791) (lf 12819226791)) (lf 1026937276964839618) (lf 122610245099679)) (node (node (lf 120409073868947) (lf 3359031) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (lf 7315529805) (lf 136905372803273)) (node (node (lf 123708011454621) (lf 3318163) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 5839151123) (lf 62129856929839))) (node (node (node (lf 147339658756124) (lf 1720444884026638398) (lf 147339658756124) (lf 147339658756124)) (node (lf 129204361732267) (lf 117659019165736) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744801) (lf 53332555817045)) (node (node (lf 963870386017198226) (lf 3293455) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 97318524526761) (lf 131955623329876) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453701) (lf 1585320401457348688)) (node (node (lf 85837127663781805736280084) (lf 3408193) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719529) (lf 5302214727) (lf 1630363545428901930)) (node (node (lf 1351843) (lf 3441003) (lf 1351843) (lf 1351843)) (lf 139101174472861) (lf 14497259668) (lf 1080995317913600174))) (node (node (node (lf 1812127763) (lf 141304358969569) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 125356540198966) (lf 4094009381) (lf 4094009381)) (lf 5033730115) (lf 105180088500219139439820828)) (node (node (lf 119307280507029) (lf 3490073) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691405347) (lf 128657491050586) (lf 3691405347) (lf 3691405347)) (lf 128106595131529) (lf 1153045214564843680)) (node (node (lf 4228112407) (lf 3424585) (lf 4228112407) (lf 4228112407)) (lf 9150449853405433495704) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 15369347237) (lf 3424627) (lf 15369347237) (lf 15369347237)) (lf 69823216705591) (lf 122060287959238) (lf 132507057856721))) (node (node (node (lf 10537312403) (lf 9482770506747171700928) (lf 10537312403) (lf 10537312403)) (node (lf 4228259887) (lf 131953878499386) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 69825364451407)) (node (node (lf 7969822190145161576584) (lf 3227943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638307680279) (lf 138553766936676) (lf 34638307680279) (lf 34638307680279)) (lf 129206509478091) (lf 15638241477)) (node (node (lf 35736342749213) (lf 3490133) (lf 35736342749213) (lf 35736342749213)) (lf 105016045559963) (lf 132506252353743) (lf 139104396091621)) (node (node (lf 26940786647049) (lf 3441021) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309471) (lf 123709622493385) (lf 25233924152)))) (node (node (node (node (lf 1122313) (lf 141304224653501) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 125354526933016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738221944865) (lf 52232909905947)) (node (node (lf 87421443301523) (lf 3211529) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 125357748158536) (lf 1450033) (lf 1450033)) (lf 47834058006599) (lf 140202699579551)) (node (node (lf 981886983952621714) (lf 3506487) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772715033) (lf 14027432139) (lf 1117024664621449416)) (node (node (lf 1008911880453079196) (lf 3440993) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187757) (lf 1744981) (lf 69826438324271))) (node (node (node (lf 13691617436) (lf 141304358756543) (lf 13691617436) (lf 13691617436)) (node (lf 129205167055019) (lf 1376296) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 51133398294605)) (node (node (lf 18143619768341) (lf 3227925) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 119861129461846) (lf 132503030849705) (lf 132503030849705)) (lf 1477224663142154248) (lf 1585320401323032608)) (node (node (lf 10805813397) (lf 3522881) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 7449731143) (lf 16040943819)) (node (node (lf 1351717) (lf 3211631) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 1761367) (lf 62129856946257))) (node (node (node (lf 10134659219) (lf 141304358772929) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 136351656640566) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 88520954912905) (lf 3277083) (lf 88520954912905) (lf 88520954912905)) (node (lf 11289668611578869858322) (lf 139652607492186) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 7969930299079227113608) (lf 1876163)) (node (node (lf 10805829787) (lf 3244363) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 62128917192783) (lf 62129722662957)) (node (node (lf 30239321546787) (lf 3375481) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 999917878962077846) (lf 141303419117745))) (node (node (node (lf 117108525703317) (lf 9482761497348356702400) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 109964048269376) (lf 7449468971) (lf 7449468971)) (lf 112713432342723) (lf 105784551419033653416149022)) (node (node (lf 50031738724379) (lf 3457321) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947542) (lf 2031736) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 120410416439491) (lf 15369543845)) (node (node (lf 35736342732825) (lf 3424599) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637226) (lf 132506252353737) (lf 139104396091565)) (node (node (lf 97318121824421) (lf 3359103) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 119311307448473) (lf 141303956185273)))) (node (node (node (node (lf 145140367032329) (lf 16980476092) (lf 145140367032329) (lf 145140367032329)) (node (lf 58827026571307) (lf 136349643374616) (lf 58827026571307) (lf 58827026571307)) (lf 11806208975238511067168) (lf 12765561280206010400794)) (node (node (lf 118208171548823) (lf 3244301) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416605737) (lf 138551887888456) (lf 35737416605737) (lf 35737416605737)) (lf 113812943986883) (lf 9371954918371161129118)) (node (node (lf 4093878299) (lf 3391803) (lf 4093878299) (lf 4093878299)) (lf 66524816023593) (lf 15906513101) (lf 1117024664621220008)) (node (node (lf 2617548835) (lf 3539297) (lf 2617548835) (lf 2617548835)) (lf 12685107357) (lf 1531274456545771588) (lf 132507192090831))) (node (node (node (lf 1433759) (lf 140754602934462) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 139649252048936) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7121298999747529801888) (lf 68725718605853)) (node (node (lf 10330320810210796666888) (lf 3211543) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607917) (lf 128657222615126) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 141302345490641)) (node (node (lf 1302559) (lf 3227973) (lf 1302559) (lf 1302559)) (lf 16711688377) (lf 14966989007) (lf 1941613)) (node (node (lf 1315106069726666786) (lf 3375473) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 69823350956091) (lf 1540282755446358086) (lf 1657386792662171696))) (node (node (node (lf 1220629) (lf 141304224686305) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 109963645616186) (lf 15906250925) (lf 15906250925)) (lf 1663171) (lf 53332690001999)) (node (node (lf 119307280490633) (lf 3178785) (lf 119307280490633) (lf 119307280490633)) (node (lf 12684927125) (lf 131956428636256) (lf 12684927125) (lf 12684927125)) (lf 8560262142083443753096) (lf 128658162860194)) (node (node (lf 10671579287) (lf 3211601) (lf 10671579287) (lf 10671579287)) (lf 32439015923739) (lf 62128917192777) (lf 68726792429613)) (node (node (lf 96218610196643) (lf 3473785) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 136903762043093) (lf 9445818464107209818288))) (node (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 91277957943850287122169894) (lf 123158187999296) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125908377182403) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 3309867) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015777091735) (lf 136355146301546) (lf 105015777091735) (lf 105015777091735)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 10625612834976808796184) (lf 3440987) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 104466155389082) (lf 1080987069898670280) (lf 9298240007368016167084)) (node (node (lf 128105521160359) (lf 3473791) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751548574) (lf 136904298930329) (lf 140754200363192))))) (node (node (node (node (node (lf 548883) (lf 68726792364093) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 102264782405656) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260921) (lf 9150562459341049888920)) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 136352327729216) (lf 11745452199) (lf 11745452199)) (lf 954875284611965122) (lf 140202833862815)) (node (node (lf 102815008776339) (lf 3227955) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167352037526) (lf 139654083887216) (lf 101167352037526) (lf 101167352037526)) (lf 7315497035) (lf 136904835899593)) (node (node (lf 123708011454623) (lf 3342685) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860077) (lf 5704933395) (lf 1957999))) (node (node (node (lf 368669) (lf 210015244632126) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 105564391079976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389089) (lf 122060489179290)) (node (node (lf 118209782210711) (lf 3211535) (lf 118209782210711) (lf 118209782210711)) (node (lf 11216124826914795126824) (lf 125358553464916) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 117661167575234) (lf 53332690051105)) (node (node (lf 4093878293) (lf 3277119) (lf 4093878293) (lf 4093878293)) (lf 12416639145) (lf 5436465223) (lf 1630363545496281130)) (node (node (lf 3422904355) (lf 3506533) (lf 3422904355) (lf 3422904355)) (lf 12953559197) (lf 119311307415701) (lf 140203773485231))) (node (node (node (lf 1543675923) (lf 141304359002337) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 117659958689846) (lf 3288703013) (lf 3288703013)) (lf 9445602263833815416992) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 3408153) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080969475564880040) (lf 123159932829786) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 119311039013061) (lf 1153045214564909264)) (node (node (lf 2080595991) (lf 3227975) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 14966972615) (lf 68726792478821)) (node (node (lf 15369281699) (lf 3506545) (lf 15369281699) (lf 15369281699)) (lf 69823350956063) (lf 122610110881943) (lf 132507192074449))) (node (node (node (lf 1243039678521843730) (lf 141303956119745) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 46734412161093) (lf 52232909938767)) (node (node (lf 7969714099905612644488) (lf 3227941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366442385556) (lf 128658162139236) (lf 103366442385556) (lf 103366442385556)) (lf 12175256455500821782594) (lf 195719848296484)) (node (node (lf 14966841503) (lf 3391829) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 132505178595533) (lf 139104127639781)) (node (node (lf 100066833784994) (lf 3375485) (lf 100066833784994) (lf 100066833784994)) (lf 140200686117039) (lf 136903762043081) (lf 2039929)))) (node (node (node (node (lf 1597587) (lf 1711436585126035516) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 117657945423896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356228129) (lf 52233044189267)) (node (node (lf 10256632915856673923090) (lf 3547567) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16040452263) (lf 117661166649416) (lf 16040452263) (lf 16040452263)) (lf 1026937276964864197) (lf 140202699612367)) (node (node (lf 837756402579759250) (lf 3408183) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558569) (lf 6241755205) (lf 136905372803241)) (node (node (lf 123708011454617) (lf 3342687) (lf 123708011454617) (lf 123708011454617)) (lf 11658630518499585654812) (lf 6107586627) (lf 69826572574799))) (node (node (node (lf 1417373) (lf 1720444884026638398) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 119858042454056) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 53332555817037)) (node (node (lf 963870386419859607) (lf 3326223) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 106114751783085) (lf 136353669906516) (lf 106114751783085) (lf 106114751783085)) (lf 44535120437257) (lf 1585320401457348640)) (node (node (lf 10805813403) (lf 3440961) (lf 10805813403) (lf 10805813403)) (lf 106115288719513) (lf 6375989323) (lf 15906726091)) (node (node (lf 11476983971) (lf 3457387) (lf 11476983971) (lf 11476983971)) (lf 16980091053) (lf 118761551593620) (lf 1144046262788145326))) (node (node (node (lf 3422740499) (lf 141304358969537) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 1490998) (lf 7315365933) (lf 7315365933)) (lf 5570601027) (lf 105181121531399715726917660)) (node (node (lf 88520954929289) (lf 3162395) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691405331) (lf 131956025983066) (lf 3691405331) (lf 3691405331)) (lf 128107668971721) (lf 9445746397715736690848)) (node (node (lf 6375596055) (lf 3457353) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 1712209) (lf 68726792478765)) (node (node (lf 1026915284316102818) (lf 3473779) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823216705583) (lf 999917878962077846) (lf 132507057856689))) (node (node (node (lf 117108525670547) (lf 9482770506747171569856) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (lf 11953868503918762827842) (lf 69825364451359)) (node (node (lf 7969822190145161560200) (lf 3309863) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 30239992635415) (lf 139653278580836) (lf 30239992635415) (lf 30239992635415)) (lf 120410282221763) (lf 15638241445)) (node (node (lf 35736342749209) (lf 3539285) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 123709085556937) (lf 132507057823949)) (node (node (lf 10920724719606218145828) (lf 3473789) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551866551) (lf 136904298930389) (lf 25233924152)))) (node (node (node (node (lf 40134926082057) (lf 17181941996) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 1245208) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568176) (lf 12765570287955625001034)) (node (node (lf 100615582834835) (lf 3227913) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416622121) (lf 1638472) (lf 35737416622121) (lf 35737416622121)) (lf 47834057990211) (lf 9371954918371161194702)) (node (node (lf 1286173) (lf 3211577) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 13758980293) (lf 1117024664621449384)) (node (node (lf 1008911880453079192) (lf 3473761) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115557187741) (lf 51132995625029) (lf 13503521126143666798638))) (node (node (node (lf 385055) (lf 140203773386943) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 128654135607336) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728417) (lf 68725718605909)) (node (node (lf 13745439023113) (lf 3277077) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 123159664394326) (lf 132504104607919) (lf 132504104607919)) (lf 1477224663142137864) (lf 123710025179345)) (node (node (lf 12684894365) (lf 3547567) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 7449862223) (lf 16040943787)) (node (node (lf 55528088969251) (lf 3285391) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244535) (lf 52232641470487) (lf 62129856946225))) (node (node (node (lf 10403094675) (lf 141304224751857) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 138550679928886) (lf 15906218155) (lf 15906218155)) (lf 1614019) (lf 53332690034767)) (node (node (lf 101715631349909) (lf 3391773) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685090981) (lf 125359358771296) (lf 12685090981) (lf 12685090981)) (lf 8560226109437932765320) (lf 1876131)) (node (node (lf 10805829783) (lf 3260747) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 53331750395977) (lf 68727060930637)) (node (node (lf 30239724216359) (lf 3408249) (lf 30239724216359) (lf 30239724216359)) (lf 96111964126363120197550110) (lf 122060220711062) (lf 9445818464107210014928))) (node (node (node (lf 14295441557) (lf 3162371) (lf 14295441557) (lf 14295441557)) (node (lf 4228243495) (lf 116561118134336) (lf 4228243495) (lf 4228243495)) (lf 117111478853827) (lf 123710025195735)) (node (node (lf 50031738740763) (lf 3162411) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 2064508) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 53328528777241) (lf 3490135) (lf 53328528777241) (lf 53328528777241)) (lf 104466222637210) (lf 1008921229322191048) (lf 139104127590605)) (node (node (lf 92919941079177) (lf 3383707) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833759) (lf 136903762026649) (lf 141303956054201)))) (node (node (node (node (lf 110512261243017) (lf 140754468831420) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831877675) (lf 138548666662936) (lf 58827831877675) (lf 58827831877675)) (lf 11806208974138999439392) (lf 12765570287405265141786)) (node (node (lf 118209782161559) (lf 3260685) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695672361) (lf 139651399532616) (lf 62125695672361) (lf 62125695672361)) (lf 118210990497987) (lf 9371954918370892693662)) (node (node (lf 6241361947) (lf 3440955) (lf 6241361947) (lf 6241361947)) (lf 66524816023577) (lf 15906480325) (lf 1925227)) (node (node (lf 2885984291) (lf 3375461) (lf 2885984291) (lf 2885984291)) (lf 16980091067) (lf 1531274456545771540) (lf 132507192090799))) (node (node (node (lf 1695903) (lf 1153061708313116862) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 9445602264933595545776) (lf 53332555767885)) (node (node (lf 10330428900450345598996) (lf 3227927) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607913) (lf 131955757547606) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013063) (lf 123710025113761)) (node (node (lf 2214846491) (lf 3293509) (lf 2214846491) (lf 2214846491)) (lf 12416524441) (lf 16040730831) (lf 62129722712165)) (node (node (lf 95119098552483) (lf 3408241) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 1540282755446358038) (lf 1657386792661942320))) (node (node (node (lf 46730922074131) (lf 141304224686273) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 69825498701911)) (node (node (lf 119309428007061) (lf 3211553) (lf 119309428007061) (lf 119309428007061)) (node (lf 12617973924) (lf 136354475212896) (lf 12617973924) (lf 12617973924)) (lf 1663051) (lf 1876069)) (node (node (lf 12819095707) (lf 3244369) (lf 12819095707) (lf 12819095707)) (lf 94902964506261946789871642) (lf 12396644407632502292552) (lf 110016382146554406048989228)) (node (node (lf 100616656707747) (lf 3506553) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117051) (lf 119311441764505) (lf 9445818464106941382832))) (node (node (node (lf 30238247673875) (lf 3227907) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 125357211287616) (lf 11879702699) (lf 11879702699)) (lf 117111747322053) (lf 123710025162959)) (node (node (lf 120407194837147) (lf 3326251) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 138554169589866) (lf 101717107859607) (lf 101717107859607)) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 10625756950164884652056) (lf 3490139) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1548349) (lf 1080987069898653896) (lf 8855504637150434525356)) (node (node (lf 128104447402121) (lf 3506559) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588751483038) (lf 136903761928345) (lf 140754200232120))))) (node (node (node (node (node (lf 548899) (lf 208915598770268) (lf 548899) (lf 548899)) (node (lf 128104447385737) (lf 105563317338136) (lf 128104447385737) (lf 128104447385737)) (lf 35738356260913) (lf 9150593986187843141784)) (node (node (lf 47830836371475) (lf 3449251) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226795) (lf 138551351017536) (lf 12819226795) (lf 12819226795)) (lf 1026932878649893058) (lf 122610245099727)) (node (node (lf 120407194820755) (lf 3277107) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096552431766) (lf 138555109113976) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436448837) (lf 136904835899561)) (node (node (lf 106113677893785) (lf 3211615) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860061) (lf 6107619411) (lf 69826572574827))) (node (node (node (lf 630813) (lf 210015244501054) (lf 630813) (lf 630813)) (node (lf 96218878664867) (lf 109962437656616) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744825) (lf 14698496154)) (node (node (lf 819742003801809042) (lf 3244303) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11216124835161333678124) (lf 1736788) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 117661570228418) (lf 53332689952801)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (lf 12416639129) (lf 6376005711) (lf 13355938164705535279146)) (node (node (lf 11208532131) (lf 3359083) (lf 11208532131) (lf 11208532131)) (lf 16980123837) (lf 14497259716) (lf 1144046262788374734))) (node (node (node (lf 1812111379) (lf 141304359002305) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 119858981978166) (lf 4094042157) (lf 4094042157)) (lf 1597507) (lf 68725718556749)) (node (node (lf 84122774184073) (lf 3424537) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080969475564863656) (lf 125358956118106) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 128107132035269) (lf 1013431976446263456)) (node (node (lf 4228112411) (lf 3342663) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 16040714439) (lf 59930565189709)) (node (node (lf 11611218085) (lf 3359091) (lf 11611218085) (lf 11611218085)) (lf 34638576148527) (lf 119311441649815) (lf 132507191877809))) (node (node (node (lf 10268876947) (lf 141303419248833) (lf 10268876947) (lf 10268876947)) (node (lf 3288719403) (lf 1523770) (lf 3288719403) (lf 3288719403)) (lf 55530505183301) (lf 69825364451415)) (node (node (lf 7969822190145161576596) (lf 3309861) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1499191) (lf 131956697071716) (lf 1499191) (lf 1499191)) (lf 12175328513094859710530) (lf 1603340847750348836)) (node (node (lf 8191210140627843104918) (lf 3424597) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 123709085573321) (lf 139104127639757)) (node (node (lf 100067236438178) (lf 3391869) (lf 100067236438178) (lf 100067236438178)) (lf 140200686117023) (lf 119311441666201) (lf 3080313)))) (node (node (node (node (lf 1597603) (lf 1711436585126035516) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 119856968712216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356162593) (lf 52233044189259)) (node (node (lf 10256777031044749778962) (lf 3383707) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 1630279) (lf 140202699612319)) (node (node (lf 981871590655615122) (lf 3424567) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 7315497029) (lf 132506789159081)) (node (node (lf 864779649745649816) (lf 3375457) (lf 864779649745649816) (lf 864779649745649816)) (lf 11658900734477227884572) (lf 6107586579) (lf 69826572574767))) (node (node (node (lf 1679517) (lf 141304358887647) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 123156577386536) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728441) (lf 68725987057755)) (node (node (lf 963870386419851410) (lf 3178773) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 132503030849709) (lf 138552693194836) (lf 132503030849709) (lf 132503030849709)) (lf 1477224663142154308) (lf 12986944728738600452128)) (node (node (lf 10537361557) (lf 3473729) (lf 10537361557) (lf 10537361557)) (lf 136902151184567) (lf 7449731147) (lf 15906726059)) (node (node (lf 1368227) (lf 3342701) (lf 1368227) (lf 1368227)) (lf 16980091037) (lf 14295793812) (lf 1144045712696787118))) (node (node (node (lf 5570224147) (lf 141304358904033) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 128655075131446) (lf 11879686315) (lf 11879686315)) (lf 5033746499) (lf 105181121517887267174711324)) (node (node (lf 119307280507017) (lf 3195163) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959840803) (lf 136354072559706) (lf 3959840803) (lf 3959840803)) (lf 128107132035209) (lf 1153045214162190496)) (node (node (lf 6375858207) (lf 3162443) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 53331750412361) (lf 68727060930661)) (node (node (lf 1368103) (lf 3506547) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 122060287959190) (lf 141303419314385))) (node (node (node (lf 14295408787) (lf 9482770506746634698944) (lf 14295408787) (lf 14295408787)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 11953940561512800755778) (lf 69825364418639)) (node (node (lf 1269787) (lf 3375401) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 1917034) (lf 34638307581975) (lf 34638307581975)) (lf 129206375243971) (lf 15906676933)) (node (node (lf 53328528793625) (lf 3359063) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 132505178579145) (lf 132507057823917)) (node (node (lf 10920724719606218145800) (lf 3506557) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200551866543) (lf 123709622493337) (lf 25233924152)))) (node (node (node (node (lf 145138219417609) (lf 140754468831420) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118009301034107016) (lf 128653061865496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568160) (lf 12765570287955625000986)) (node (node (lf 118207768879251) (lf 3178765) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688745) (lf 128656283091016) (lf 62125695688745) (lf 62125695688745)) (lf 1468216364308684866) (lf 8265145767599913156766)) (node (node (lf 2214830107) (lf 3309881) (lf 2214830107) (lf 2214830107)) (lf 66524279136281) (lf 15906480331) (lf 1080992018976014504)) (node (node (lf 1008911880453062808) (lf 3490145) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139101174472891) (lf 46734814781461) (lf 13503584176538449985582))) (node (node (node (lf 647199) (lf 140754603065566) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 131952670539816) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115288670369) (lf 51133398294557)) (node (node (lf 18143619768329) (lf 3326229) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766697) (lf 125358687682646) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614661) (lf 141302345490649)) (node (node (lf 12684861589) (lf 3178821) (lf 12684861589) (lf 12684861589)) (lf 12953526441) (lf 14027448523) (lf 15772246187)) (node (node (lf 55528357437477) (lf 3309935) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244527) (lf 47834326425623) (lf 62129856716849))) (node (node (node (lf 10403111059) (lf 141304224751841) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 139650191573046) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 69825498701915)) (node (node (lf 119307817394325) (lf 3490077) (lf 119307817394325) (lf 119307817394325)) (node (lf 12685090965) (lf 1835104) (lf 12685090965) (lf 12685090965)) (lf 8560262138234951729288) (lf 1925315)) (node (node (lf 12819112095) (lf 3342667) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 62127843418185) (lf 68727060930605)) (node (node (lf 1324083581899038754) (lf 3424633) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115691405495) (lf 123709622509781) (lf 9445818464107210014896))) (node (node (node (lf 14295474325) (lf 3187075) (lf 14295474325) (lf 14295474325)) (node (lf 7449468967) (lf 117660629778496) (lf 7449468967) (lf 7449468967)) (lf 125907571876035) (lf 123710025195727)) (node (node (lf 50031738707987) (lf 3195179) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 2080894) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314800843) (lf 130307766132901)) (node (node (lf 53330676293661) (lf 3359067) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844155546) (lf 1080978823360118984) (lf 139104127590573)) (node (node (lf 128104447402149) (lf 3408255) (lf 128104447402149) (lf 128104447402149)) (lf 7084410014100092207262) (lf 136904298930377) (lf 136904835801273)))) (node (node (node (node (lf 11275534473) (lf 2089087) (lf 11275534473) (lf 11275534473)) (node (lf 58827831894059) (lf 139648178307096) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 122610245001371)) (node (node (lf 100615985488019) (lf 3293453) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446957) (lf 117661971955796) (lf 62126769446957) (lf 62126769446957)) (lf 118211393167559) (lf 9371950412022486253726)) (node (node (lf 2214830101) (lf 3522875) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 1062963875027697860) (lf 61030211084363)) (node (node (lf 3422855203) (lf 3391845) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 1531270608053633044) (lf 140203907735759))) (node (node (node (lf 1695919) (lf 140203706269886) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 105565330604086) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545760) (lf 68725987057749)) (node (node (lf 10330428896601853558792) (lf 3277079) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864788446912544936) (lf 136353804124246) (lf 864788446912544936) (lf 864788446912544936)) (lf 128107132035271) (lf 141302345490593)) (node (node (lf 2214846487) (lf 3342661) (lf 2214846487) (lf 2214846487)) (lf 16711622825) (lf 13893198023) (lf 68727060930667)) (node (node (lf 11342749859) (lf 3441009) (lf 11342749859) (lf 11342749859)) (lf 35738356211743) (lf 1540278906820018198) (lf 1657386792527724592))) (node (node (node (lf 46731190509587) (lf 141304224555201) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 46734143692867) (lf 53332690001951)) (node (node (lf 101715631349897) (lf 3277089) (lf 101715631349897) (lf 101715631349897)) (node (lf 12617973908) (lf 138553498501216) (lf 12617973908) (lf 12617973908)) (lf 58829979623499) (lf 59930162274341)) (node (node (lf 14966579355) (lf 3342673) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 12396716465226540220488) (lf 139104396091627)) (node (node (lf 100617059377319) (lf 3539321) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 123709622509769) (lf 9445818463007429755056))) (node (node (node (lf 47830433718291) (lf 3260675) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 1572928) (lf 11879702695) (lf 11879702695)) (lf 125907840344261) (lf 140202833862871)) (node (node (lf 102814874558611) (lf 3457327) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642742935) (lf 139653681234026) (lf 105015642742935) (lf 105015642742935)) (lf 1053962173398212802) (lf 136905372803301)) (node (node (lf 10625756967207516225564) (lf 3539291) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 35738222026797) (lf 5839167571) (lf 9298240007368015970476)) (node (node (lf 101716705222821) (lf 3539327) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588483047582) (lf 9150593986187843240136) (lf 136904768684216))))) (node (node (node (node (node (lf 141841429446674) (lf 208915598770236) (lf 141841429446674) (lf 141841429446674)) (node (lf 128105521225897) (lf 109961363914776) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260897) (lf 9150593986187708924056)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (lf 1026937276696404162) (lf 140202699612375)) (node (node (lf 120409073901723) (lf 3309875) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465886920854) (lf 139654620758136) (lf 104465886920854) (lf 104465886920854)) (lf 6241787981) (lf 128108474212521)) (node (node (lf 123705863938201) (lf 3244383) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 5839151171) (lf 62129856929871))) (node (node (node (lf 630829) (lf 1720444884026638398) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 116559507521576) (lf 102816082665643) (lf 102816082665643)) (lf 106115691323553) (lf 122060489179290)) (node (node (lf 963857191877664914) (lf 3260687) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11216124835161333661736) (lf 128657088397396) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1646665) (lf 53332555735073)) (node (node (lf 6241624093) (lf 3375425) (lf 6241624093) (lf 6241624093)) (lf 16711622839) (lf 7449747535) (lf 1630362445917274154)) (node (node (lf 11476967587) (lf 3391851) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 118761551593620) (lf 1144046262788374702))) (node (node (node (lf 3422724115) (lf 141304358969585) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 123157516910646) (lf 7315267629) (lf 7315267629)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 101715094462613) (lf 3473689) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959873587) (lf 1785946) (lf 3959873587) (lf 3959873587)) (lf 128107668906181) (lf 1153045214564909216)) (node (node (lf 6375596059) (lf 3408201) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 16040845519) (lf 59930565189677)) (node (node (lf 15369314469) (lf 3391859) (lf 15369314469) (lf 15369314469)) (lf 34638576148511) (lf 122609976533143) (lf 141303419347177))) (node (node (node (lf 117108257235091) (lf 9482770506747171700960) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 55531042054213) (lf 52232909938719)) (node (node (lf 7969822186296669536392) (lf 3211559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772796951) (lf 136354743648356) (lf 31339772796951) (lf 31339772796951)) (lf 120410416455883) (lf 15906709733)) (node (node (lf 1318945) (lf 3473749) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 132505178595529) (lf 139104127639725)) (node (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 136903762043033) (lf 25233924152)))) (node (node (node (node (lf 13020446866) (lf 1711436585126035516) (lf 13020446866) (lf 13020446866)) (node (lf 8560081976655523119240) (lf 123155503644696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738222010401) (lf 51133398278219)) (node (node (lf 10256777044239291965458) (lf 3178761) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8781505959783715651750) (lf 123158724870216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47833655337027) (lf 140202699579599)) (node (node (lf 981886983952629915) (lf 3473719) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023607) (lf 7315628109) (lf 136904835670185)) (node (node (lf 1008894837821505688) (lf 3408225) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12953559227) (lf 102157552558725185994768402) (lf 69826438324303))) (node (node (node (lf 1679533) (lf 141304358887615) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 106115557105825) (lf 53332555816989)) (node (node (lf 1253401) (lf 3195157) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 139652204838996) (lf 106114751783081) (lf 106114751783081)) (lf 1477220814650114056) (lf 1585320401457250336)) (node (node (lf 12684861595) (lf 3506497) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 6375989319) (lf 130307900137643)) (node (node (lf 1400995) (lf 3162479) (lf 1400995) (lf 1400995)) (lf 9298023808194401632412) (lf 118761551593620) (lf 1974385))) (node (node (node (lf 3422773267) (lf 141304358904001) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 131953610063926) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 1826911)) (node (node (lf 119309428007063) (lf 3244315) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840787) (lf 138553095848026) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443769540) (lf 1925349)) (node (node (lf 86441664369572614550798358) (lf 3195211) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399003) (lf 62127843434569) (lf 62129722662989)) (node (node (lf 25841275035683) (lf 3252619) (lf 25841275035683) (lf 25841275035683)) (lf 69823216672815) (lf 118761685827734) (lf 141303419314353))) (node (node (node (lf 10537345173) (lf 9482770504547611443392) (lf 10537345173) (lf 10537345173)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (lf 11953940565911115702338) (lf 69825364418591)) (node (node (lf 32437673631771) (lf 3424553) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437260579666835947558) (lf 1966192) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 129207314784459) (lf 15906676901)) (node (node (lf 53330676293663) (lf 3408215) (lf 53330676293663) (lf 53330676293663)) (lf 855787295844155546) (lf 132506252353741) (lf 139104396091597)) (node (node (lf 10920724719606218129416) (lf 3539325) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200551866527) (lf 136903762026697) (lf 141303956185305)))) (node (node (node (node (lf 145140366901257) (lf 17181941948) (lf 145140366901257) (lf 145140366901257)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (lf 11806208975238779502624) (lf 12765570287955624935450)) (node (node (lf 100615985504407) (lf 3195149) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446959) (lf 131954818023496) (lf 62126769446959) (lf 62126769446959)) (lf 1468220762757849154) (lf 9371954918371161194654)) (node (node (lf 1946378261) (lf 3359035) (lf 1946378261) (lf 1946378261)) (lf 35737953443865) (lf 14027432133) (lf 1117020815994978472)) (node (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (lf 12685107373) (lf 51132995510293) (lf 140203907735787))) (node (node (node (lf 148439304618014) (lf 140754603065534) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197630113) (lf 68725718605901)) (node (node (lf 18143619751945) (lf 3162391) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 1753174) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125765) (lf 123710025179297)) (node (node (lf 846764701413228692) (lf 3195205) (lf 846764701413228692) (lf 846764701413228692)) (lf 12953526425) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 1315075283132653602) (lf 3342703) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 35738356244511) (lf 52232641372183) (lf 1657386792662171728))) (node (node (node (lf 84672462880915) (lf 141304224751809) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 105565599039546) (lf 12685025453) (lf 12685025453)) (lf 1630403) (lf 53332690034719)) (node (node (lf 101715094446217) (lf 3522847) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416491669) (lf 128657893703776) (lf 12416491669) (lf 12416491669)) (lf 8560262142083443769480) (lf 1925283)) (node (node (lf 14966595743) (lf 3178833) (lf 14966595743) (lf 14966595743)) (lf 34638576115739) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 1324087980348203042) (lf 3449251) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 106115691405487) (lf 119311441764553) (lf 8892402629997261095088))) (node (node (node (lf 954848893111279762) (lf 3195139) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449600047) (lf 119859653066816) (lf 7449600047) (lf 7449600047)) (lf 117111747289283) (lf 140202833862875)) (node (node (lf 10404224882845128286226) (lf 3260715) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579116744491030) (lf 131957099724906) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129207314768067) (lf 128108474179749)) (node (node (lf 53330676293657) (lf 3391835) (lf 53330676293657) (lf 53330676293657)) (lf 103366643761306) (lf 1080987069898670284) (lf 9298240007368016167116)) (node (node (lf 128104984289447) (lf 3441023) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588751548590) (lf 123709622395033) (lf 140754200363224)))) (node (node (node (node (lf 13423018121) (lf 69826438225983) (lf 13423018121) (lf 13423018121)) (node (lf 58827831861283) (lf 100066832859176) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 14899962058)) (node (node (lf 118208171532435) (lf 3326221) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446953) (lf 119860995244116) (lf 62126769446953) (lf 62126769446953)) (lf 118211393151171) (lf 1843297)) (node (node (lf 4093911069) (lf 3195197) (lf 4093911069) (lf 4093911069)) (lf 11511056563710617518104) (lf 1695823) (lf 61030211084331)) (node (node (lf 2886000675) (lf 3424613) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 12544200348022960848916) (lf 140203907735727))) (node (node (node (lf 13825851550) (lf 141304359002361) (lf 13825851550) (lf 13825851550)) (node (lf 3020251173) (lf 109963377180726) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595480224) (lf 53332555767837)) (node (node (lf 10330428900450345598984) (lf 3326231) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1080961229026328744) (lf 138552827412566) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 128107668906183) (lf 123709622460577)) (node (node (lf 4228128799) (lf 3162439) (lf 4228128799) (lf 4228128799)) (lf 16711622809) (lf 14966972619) (lf 62129722712141)) (node (node (lf 125905424130211) (lf 3457393) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956087) (lf 1540282755446259734) (lf 132507192107241))) (node (node (node (lf 46731190542357) (lf 141303956250849) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 55530236715075) (lf 69825498701903)) (node (node (lf 119309428072601) (lf 3293473) (lf 119309428072601) (lf 119309428072601)) (node (lf 12349374612) (lf 139653010145376) (lf 12349374612) (lf 12349374612)) (lf 58829979639883) (lf 195720318328900)) (node (node (lf 12819095703) (lf 3277139) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 12396716473473078771788) (lf 132507057873101)) (node (node (lf 100617059360931) (lf 3187075) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 136904298930391) (lf 679987))) (node (node (node (lf 30238650343447) (lf 3326211) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 128655746220096) (lf 12819243183) (lf 12819243183)) (lf 125908377215173) (lf 123710025162911)) (node (node (lf 120407060603027) (lf 3178801) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465954168998) (lf 136355548954736) (lf 104465954168998) (lf 104465954168998)) (lf 1679437) (lf 132506789388489)) (node (node (lf 106113677910169) (lf 3178845) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026781) (lf 6107603027) (lf 9298226494919463764140)) (node (node (lf 97318121808009) (lf 92369177608216) (lf 97318121808009) (lf 97318121808009)) (lf 9371806279240076607646) (lf 8265118743802991411352) (lf 1153058409375531192))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c1784b1d963a267a690c32705b5347e2ac87b69a3b15643de4d1b8642110a68cc4650dbd345e22f848f095d34562c388729a27020c688c3b305e1343e31e88049a1b216440d4d0b8e722062684c5810b062cea683c745121311a436f48c1921227cc4604d058e86201a681c2c70fc134061bd82da975f2ebc4624cff8e761b7a67ec00711ce21de4f0887699f705dc20d4cf982ea228e451803699ef12342de4cf5810616f2679c2490486106a678c7290e46140c2714cef82de0ef420c4895912a00a2676c64f0d9133ae1bd8ce9993a2022673cbeb0fd12c7e58f89d499cb119c36f4bc187620dc243acbc10dbd21ce43a887299c70ec41bd843e99c31d0c4024cdf963e259266ec9db12d2166a66dc3e10881336636f8b1f133d335e39e8cd5900a327664e89e499a71b7c4d08598936b00dc3c988a9131226d2668c21b043e18543098ccf81e203d4666c4e109ba2cea413c3b9104d25364ef894c99971144289848885f7069417d82de8ee3216c3b84c4f8ade313a5e4c3a91791332619482fe998b3314663c773102533165f88812998720d441c83e516f1330640987730eea33023b8c8130ee21dbc660c031197f0ea440b4cbd8026030265dc5cd0976174a65cc5410a6a1f6a65bc79d0ace1f6a65ac3e1107132ce1a0818b01d132c62fb86ca995f0e9416e4cad8cf61b0a655cb610fc932a63ee8ca785021f4a441c883131e1aaa652c1d90421328e0ed83029943167464fc963193b220c64dc9d30fc9326660f87e4929727044a54c978cf6174624e85d0992b19443554c9387923112648cbbf13a5323e1df8822991b0cfc3fd4c8b867e1fe2644c88d12da16e2643c805190b2ecc4f14c838bce1ff2640c79716dd31fe32d8c7d877e209263dcb990b7125c64eb8970969f2d3c2dc4c7993e625b263bc29f03dd31d601b83d3114e26cc491491f93c2247a635c3ad075631aa639c71f06c131c6036810900ad31be45b89df11b130ce2928c3298db0cd45ff4bcf866a2f3a635c76f006131a61c782da93170cd415d84389157262c440c037110222aa633c5590d5d31962c286510c29318e4b189e7131d318619387fc98bf193c4124c5d889e128262dc10906f131663b5803098af0e9440b48ef93ae23ba62acbb31335314e0b1828907f531465e08b8c989f1dac3ee4c2b8ede30aa626c3e117a5312e58e896498930f541804c4787d60dca622c65b1049310e4118b33966627c2620c821187f2ecc4c64c3d851200fa61dc88513212d1e5a389f098730c9c3fd4c379112276c3f44c358cbe1abc619c527104130c619c87fa985f2f1c4104c2d8ce617324cec9e7133930ae3b880309853276c464c9971191309e38487f6984b11ec2d24c23921230864f98926983f22144ea48cb93be232a60ec9d513ae24aa60dc64f180530664958c17910a27543f34c158e1e2ef2609c16307f9304641285331045303e347803e919b27844664c0d872a0dca605c7e918132ed44124c078b7214c44104c058f162082601c88d13e22092600c3a5064210f25ffc2bb08812ff61cd837297f727c444689b90f712fe6193830097ef0e0440448f1910e23c25fac68509ea189a5f9c4770b492fc63ba803097df0d0c3fc4bed8fd620245f5c9d317d3279c4f24be78c5a2f9644189e510112f8e2ef88630fed2f862ec87fc97bf17643fd48ed91da27c25eec3390ff12f6e2f187f697b30f6c5944bd78caa20925eac64f0b992f4e190830097a3175433e85cc97472e8c4844bcf8576110a5e6c79f007d2f2e4b1888313a61fa25e4c3a700612f1e5da87e8978b0c8c1814969911225a25e1c8570ff52f062ce89a1934227044b34bbf93ce258a5dec33d0ff92eee19a8bb9838e08325dbc7ed10462ed64e88bb393e627c25d8c9d5175f275c4de4bad8d0e174a5d5c62d10112ea64a589c113b123a64e788e8974f215c5d2c32d0ff1245e4468916974722345d0c9d10fd52e7e4228812973b17bc3fb4b9b90562e664b889d713ed2e5e19c88610ff12e564528943939e250a5c9c8510bba19f43654b91864e0c0a5c7c85f0fed23de46889b311ed2e3623386e2971721242fc87fa971301b42d44b878902168c5c2c2e117070e8c1d08030970315fc3f04b7f8bb217325bec26504412dee4a689df12692de62a28b7096ef1cec3914b758e861c825b9c9e3134b27cc4d24b71851a00fa5b7c84710692db628a825300612dae28a862491db27cc4764b698a2a204a5b3c3ef16cb0fb401f4b638f3a210441a4b61933a279c4e94b5f80b2166a5aec3ef0d2220f25adc1090c412d661ec837296af1b7c5aac88713412d4e04182f096a316ec2cd8b4f968e25b25a6c68d16971a2c01f4b499106258c2cd4b47911a25825a2c39f165d2d0e3d18b418f4200fa451c8a3112f00a443cc879112d21ce4398006967f1b5459ec6d7001d2cee003802910e6277c44a4b3993e6242259bc0370ab62cc659888a0966b25b4599c88d13a21f92598c9df12ad2cbe3b3876500612cb627a8b2b8d16187a594c38f06e52c9e1e48822964b119c5474b23800e00dc43b89e111452c864518036963f201458ec88513d12c6e3f087e7138a27cc4e84b198136173a58bc0730b552c5618787e8961f2c3458781c7162728f4588c319143d2c3e5868313061e071c5114b0d86120b6a585c12d0061) (ReplayFast.packedGroup 6 0x4a64698128913f23540944037915200da44dc8a7006d00a644f802891332264014487f913600a2003c87f000d21f643e800690f721ec0034dd58e9a375273ec3471cf92fbe3828bee9ce30d1c7384ed98656387276bc7031af139fe42b8e7e9dab0ce46344e5d866a39725bec23d16f937a62898de89da71c143fe4ed1837a071411b4ecf859206dc3704ecd849a0b02765c65518153b2600d80e89d8f13d430f4ec58ac21342761c1a503c93b0636486c30316180a75fc9f110453af63ea853b0fb93aee00d84d69d7313d42a44c3f987e1aba4d5c9c113553abe75787e89d6f006c075472f8e5e189275ac665153d269e4f389a69d6704ac21e4eb188fa1bea757c9e513a53ab60ae83729d57161454e4ea98f361e6401f4ea78ebe1d840184ea5845a0dc2450c8a1006d3a8e12982369d4319f441c4e9f896212cc223846e9d3b09dc13a82ee9d370f4474cc66110492276014898911393a5e3328e958b0a16e2749c73d100d3a463168a9e9d1f1f5428c87da9b2f15646cb8d2a9d1b0a4410a49bf937e27044c94e8b872a205a744c5e70ff53a1e320880490ef21dc003493b931224ea480c62d1b3d21e6150802910f2240249cc9cf12713a16134826705dd3a0e11883709d031f7c6ab493792b2278449b4e7f872a205273ec70f0bf61ffa73dc70f0ff139e639d8aa69cef006c0704e7583560dc2739c6cf0da608dc1b84e71803617ec0744e6f8c5a2012736cb991aad39ae642880693cb279c4f288069cd3054c0564b31966200da733c23306e135f63278d7c9ccb396421c4e638936173a730c64f1041397e22d86e29cbb071c6344e5b8d0e20f272ac48d1ca939660a8812b031d395e22d8e558a961342729c70b0ff1394638287f89c9f1c3c6bc4e4d8e1e1ff2725c49f0b9139262c28a9e9c8f21942b887da9c8b1ee44038be91375316603c83048ef31db462c47778eee00bc3bc4e43806e228447f493f93be24fa720cb27104638fe1dc8a3c9c7b00b4015877a9c77205c71cc6210c3e097c610c12f16d200c21fcc15f02c62dfa1fbc3f900720fda4b6c30d02ee355c20a8c2112d937364f489910c8637344044e3787a238d633788249c67365c5934e31817a02ec0bb8a2d00262a3a717c287046d38b632a8d669c5719643578e298a4616e2713c42d083e0bfa711c3330136388c712c0e90982173a711c1310322055c2e64e2182c60fea70fc2df05b604d403b4e1d87be025c1804e1b94ce0e0453f4e198a3215ca6dec3a51b79385e1638e1587660bba709c70b1a8138461d6881699a7119c2bf8cd2938f271c3f04e0f89521aa2681c467152527164f989c51a05383601f8e0b82b61882704c79f07da20da703c2b10f3e1f6a702c691181d380e2bf8d529c03178c6134de388ce378a6ffc6fd0df537f61f988389bf704bc0184df987e200fa5c0c5d90b512d5e2338b57170137de1f1803e9be700fc5b38df29beb00fc1f98df38d2220e26f8c5d9156d37be0af85d29bdb04bc31249639a06258c6ab48a193be22825abcb57139537ae3128ac69bd3114427d4de7826a30aa6f2c83d106a0f6c43849af93be26ba45ec0370116229c4d988bc9bc716644d086e29bc302c469f4ddf907e20d26eec8470fed376e14f87bc9bb31d342338dd7900a312c2cc496593ae25926eac8851009267e4eb899e918b275c4624dd390961fea6e8c8611861373e39a86269293275c4a44dcd823e1aaa6e5c9e9121a0bc25dbc3bf061e2eda6e4c73506f11ed63da84189b8f1d344024dc5868210e26e1c5591b8305dc3584dbf976a20826dec39b07e936ee6d8892c926324c449989990d5536e63a68cd49b6f339c5fb4db58f06208a6d9c7bb1b6327044df4daf8ab212b2648c7e5192216626d6c6551af936ae1dc882298f731ec4104da981060c346ab83bf1ada0bc26d3c6ff0fb9229645280369b4b1e0c3ec4da3987e1aaa6d0c845196926564cb89949b3f1cf44024d9d96e61c8a6cdc5851aad366663c898c963f1f9c3a68b1e9b2f1edc4f8c9f113e626e26cac07301d5364e64288089b2320146c7cc851041363658f87e69b171aac4048d8997d2263a6c3c33301d127564ea8d76910f26fc44389930d51222644489949b0b01b41704d83880e1aaa6c0c07306911cce39983789aff179c6464d7d966620826bdc7390dbd2e565ca803693ab27543f24d798bc61ff26bbc5590d5135d64fb890d93ae24326b9c9fb12d216626b8c09b065603a266eccdd0fd535be04d80e89113347444489c29adb25cc4cb8910911b22344e287e09ad7002400586d892c725bc4f389c69107220c4b14d6988ae114c2694d67863630ee0bb87e90d56275661d89d49acb0dec4044b4f969e34fa6b1c29f03d9358604181770b76357e4b6888d131a1aaa6aec1770d55356e18e87ea96a315f45a84d5998f227426abc0830b7530de2dd8c3712e5355614f87b89aa7119c2cc4d518afa16626a7c5591a9b19443544d4b8f0a20826a4c48d09a5351e19883029a8b32ac5c64d4386f620626a0c33d0ff134fe2be859a9a7b32ac3704d3b8fda2d843704d398afa2c6a69bc17718cd34d61dc8bd69a6721044094d3186361faa445c88b126134be4f8888d13361b82696c7851a5522164f48885133e1b82695c65b104134a62be863d0b36312c4064d27963a3412692c0831a47)) (q (ReplayFast.packedGroup 6 0x40be817861ea07f155c354503d91e6088a819c62f206540ee2ac8d7702421aba81ccb3315e140de2aa873f0f6d40d61bd8d0aa06703c430a503189ca186a817c15d0c4940b63558fbf205705e444d88dca0531abc28386aaa04f13dc007502583be0bfa811c0ff001d40865978818a03f1d8c40c501d9f362c8280dc4550a7a1282120c383100e09041ae4f478f1a3d1a80cc3cd07962c827a9c2c71ea5405e1dc9008a02b01ac09b5013904a0f2c1e68809100a1aa47df83830a12228a808c35d06c20b3c07c500f8daa003a806c5f11fd5402e2888572a0130e040bb8414a00f2a6c6bb8b029d2318f4748500586563dd27b3cf6709c9050e0a1804901f1400e2a68491096140060a4813f017d3ffe324887f13013ff61ee803e9ff727b44ca86aa8aa719042a94ff9963a201a7fbc0430b1216ea7f6c8971fda2c827fac6fd17493fce2a686ae9fe30cb43fd4fef8bb217cc5054fed8cbe3efc61986411e3a1aba7f5c47f0b493fa62c480490b753f9e23c85a48b1f234407c4001800200142c74fe58bce3e027f1c7fb0e0617fa603c66d180d3f8629885b89f7f197c7df43a99026205c1d48e389fbf017c0604fdd91422c847cd8fd519ba16642348461112a017443b4fdb92662c827ecc65b1f513f5e56c878515ad3f562c0858310ed3f4e0d582349fa3242c4fa82f1104a2f5603c8bd49f6317ec7d84fcf8afa2b027e6ca87076629527e5c8a1053222527e4c5e71e753f1e59988249f8b119c2ce4fc384d609d40f54fc185e23a74792808c9f7f30cc3544fbd86be3eee07686209f73119c37248f781f223dc1114fb7904a0ee453e4fb594fe352c5404fb395ca1e145714fb18e061fda744c3451d113ebe2f184d89f5b1ee43db82951dfd3eae37e87f89f5315f42dd4fa782de10527d2c01303d93e8647a8b209c77004c25943a987522f245b4851b0c4a3e842d64e39902e38e44094ded902e204c12f8e3b1bda1d8c3b98031025e04d431285ad1f4714fc6f44ded902e204c12f8e3b1bda04d40188b690c4a3e860298eda9bdb097c2d485ad0bde146c242803108a237b27cfc79110453e763c28b269207240c4fe4f9b8c7e18ec44b48c79296231a7ccc5810b0621ca7cbc63b0aa5354e2bf86291aa53e562bf8aa49f27193c03c8b7e9f23163443d4f8f87720c646054f8d86f6205a7c5c7e7176a279a7c4c5590f0a1eda7c3c5d90fed3e162ec85a49f07176c7c0c09b0b993dfe2c5891c9efb176c2d24f7b8c56154e2a986a89ef3059c21f4f77853e104a7bac09b0601075e0f781ed0332075a7b9c29f12e53dc65638f6f8caa2b527b6c58d0b1603cc5914f6b853e1eea7b4caf70ab22a527b3c94d11293d9637e8f590ab22bba7b1cc630b31322664489d09ec326543544f5f8ec6204a7aecb9910413d6e44589fc9eb31c0c5494f57868a1ffa7aac8b1119d3d4e1e482f09ea3355c5274f4f8ee229f27a6c741112d3d2e2c28f49923a326a7a3c2950f753d161e683cb11453d0e05886aa9e830b1c7904f3f904a2bd279ec5f31e770ccc3fd4f3981ea2cea798c5f31e613cde55a865115893cd6236800712793cce0308f2711593cc61a287fa9e5f24144d28cd10e453c4e78980f69e5b04f4024811501ed3cae23084949e53204c40b83a9165d3c9e49f84949e4b22ec4524f2393ce3c8648e89f49e3f146c4094c6f827a03c407a817918de022a78ec17910fe237278dc63b1e3311a42cc4f1790f6254278aca9f0ca22a72789c8cd16413c462c285ba9e1b3c347878ac30cca2aca787c6550cb62ac2786cadf158219445684f0b858e0bba784c2290e6d3c1e56d862d15993c1629c854309ad3c0e00784570b9d3c061d9838108253bfe2ab855111453bf626184c70fad3bee03a83a305b93be604185be9def3bdc50f831d14013bde18a831313fd3bd622886249de729343a18a489de30c7400981ee9ddf055c0c74eed82c202aa775ca0313ce2802774c5390af13b9e0bb86ac9dcb285c6ed89fe9dc7150c25249f39c7e27ca770c3b9079228f271fc82513ce38fa766cecd1dbf2bf43a18aea9dbb279c5278d4b14993b6e0ae810a9d9b1b7c5754c0d8e861b7a4f9ca5718fa28ea4e4c9c915ee1d0c57249e7879220924f0c5470f561a5e01c869a8d271a5c01d869293bf058405349d788f613424e7c47309a127360d482da9397272c50f830d13fd272e18b830b1401272639e874d15c5271e569862d158927060508300936700244d945b58b6a0bca4d9c06d132f0b7c16e825b0395262627b84ef090a16924bdc3b30616104a4bbc5ef12eb1c0c3fe497382ee0c5c20d495f90ba33124a9c3d51819249613d8ecc805324940144007924a001a47dc92511f522fe49288be916b249445a4037931200da46fc98911bd226e4d9889a90ff26cc43f487d936621f24a7c9b312a522a64e788a890f7273c43d48e3939e238a45dc9cf117522c64e788b09127273c449493393c2253a47ac9e111e922be4f088ae91e7277c47948b793be22da46ac9d711a924764f389c68253279c094491993ce25da483c9e7123124164f98974829f24cc0a749039266247244fc997113d23f64cb897a91af265c4b94279938209e23f0c9cd0fc123564e487e091a7272c3f0458f92be163a168c90505a122a648182d0914f241c168427991fa09e20a7c8d7029d) (ReplayFast.packedGroup 6 0x490e42188128b7b0634364452f8b7a14bc2dd524190ba3ca291fc1e9017948f68948816a47706d40d98b3aa473020c05d52378e12489291ad1ed060148ce0518300a4631c2c3ff50df90c6437a917c70b171d48b63328f8ea457004c71d91dd095d48a60ac80a6a44f19946a552258bea1fda911c5850ca216e2910c2cf06b9053e07983b7029d487e3358824a43b028c183521b84fa110290cc6331921485e21e84390f9e219a907c585241d485622f86e2a42712ac3de52118a96134a907c6650b75483625284d2a4170a5c77f520987d620da903c5eb10921fea902c3c31145480e3328824a403210441c51ff8b0a19442dd51fd90961fe28fdc63d1aa147e62be891ca3ef1e84345883ca3eb04fc0a08824a3e70bf42e951f1907a1f0441c51ef8656026c6244c2d8136178461651ed851207828f5c28b03c147a6209880723cf2fa449451e1909e47828f2cc991379478e0c186c4a3c30f8441b426784e6099c20951df8596160c48e51dd8a46157a8edc6b10a4a15728ecc45d1675475e39c8eae99db020c7d4490f8026243c488894b1192235c71d80bf1f52152c0b38ceca3ab0e6c17051d388c216628e8c6331011473e2bf86330b3544b68968414a39b27dc63f5051853e41428e5c3ed06e133f667e81d4a393090c20951c78f2e21c28e2c5db0b55470e1188378a38341cc00a51bf851a0ff28dec23107da0de28ddc7e9183b307420a51b98cda12442dc51b7904a304445551b597d62c528d9c6511aad3fce32c8ff2a363218438487fea35f1e3c45051ad9866156a8d5c3d105e2052c41251a9808a03da8d3c283046d417e283905ea34b01fc17851a39ab216f28d0c655104a18548cfc3b101da0dca8cec87f1241466e3228804a3331d0c75751978a5a465622484e2a327108c3635191811216ea8c7c87f12420e2a8c6c5d30bae12828c5c68d0c3d462644689d0a30f0e541b85185871e0dc28c1c281057d3a661e68e98a3033a143dd517f8f1619b4414517d8832047c209517b908620d28bcc5050a0e35428bbd175082a048408e8d3ea2eb049c0918d3ea2e717942e65035a06a104a8b8c78b0cbe20828b7c2971d3a1ee263dc66d18f545b61ed885122d719dc41c516990ba205a8b3c1dd07ba0c128b2cc9d100d458e88b86a11a9545861e78e9d1045457e1df82eea2bb161458d515b80f2059c070515982ee10544958c1f1a61455e2ef915590c630c28a9c3470ff5454636d8714998719f4661514f8d921fbc362497b853e25ea8a6c0eb01ce054c0c8514b87b6212c41c514988d2118459d5147911a278a8a2c6292287059c35551418a7e189289fc4a10ba544f60ca818d0d6e055441c513b8cb627ca89cc759070e203a89bc5d50b5144d6043887aa2670cfc898c07305b944be016802b0efd44b61bd82e0a2571c2426c512987560eb401851279bda205c409839d073e449628d8030a24715c426b5121889e129288fc5710d99447648e890aa2371e0c3ea511986e609441bc51178f6e44565d887e6a2270544362511184da067c110510f86e60ddc1428ea2a21b437436f510b933a26ea83bc55b20ee2562884c38902e2106a883c2f121d20ef44505105900e20141c483870a0e426a880c82713e23552215c813102e097c88080310a321b0c366842b2207055c0c65101826a16a287fc32717220bfc02883e9014d43f61f58370a1f7140423548d391a61b7a87cc3f3014d43de3ac8806a1eb0c9c17f4cc399861722879c33718d143c64288ea0a1df056405250ed8a5e43ae0a68b20a1d30bc413982f2891f161c24785bc9feb21847fa50e788f6419a872c5691959438e2e7854318b94386159803ea1bf17ac7f850dd88b6169286dc8590ed2204a86cc6691041435e3328ab4a1ab15bc36650d389ba228a868c2b9087d433e2bf8614a19b1e0c61750cb85721f62864c859102d088e0cd823f044531ee3c5849118f542a685489ea986f15f461b50c1923627dc86050c790c63fc2862c49d007d430e3a687b6a1830d7438f8822a17f126c00750bd8c6e18e47a250bb93c624143094c898fce15f464450b992d21f8285bc297082542d625c844f0909231e4638e3a915722ac33850b38bbe2ada858c73b15d932fe6a58aec92bf32fc4af50af92ae156a856c67f0cf600fa855ccff18aa352a469cb5511a542a66d887b6a14f0f2c852c78d10452fc63b98bf0a147119c67f50a182621b326b8c18b0bc235c284fc9bb0f6d42763c28822a137156c84cc02912b9425e3188598a12b30cc29784b0a12717a47f55091862e405a847d08321162254846c6410ea62012845c64321130e1440450498ab235dc2a986af0c864122843c755210b0a6c3de508387061d544034de192e225946f08fa8a10325944b889951a7e3d0c7d4507f8e96201a83ec31702ee106283dc5e51f0141e62288513090941de44b9075836a1b82839c893113141c64458998a0df15fc2cc506d891e416a835c175024a1aaa834c47f20cf175c2d2506580860232831c5fb12e9418628787b6a0bf0a843de505d8c7a2a9282dc5870b7141663168ac6a0af36243545055913a23e2829c57d0b71413e009904e9b0f026c2f38d86a0a315643dd504f9c7612c422e8496a09b24144c6504b87722092824c16d1145411e76d8624a08b193c310504390ae29f2820c5ef1fd5))) (q (q (ReplayFast.packedGroup 6 0x3a9c3ec4cc983ba33229fec5e3203523d66d58c8525f5227e2ef85c8847f363c670405d8c7a33844f589ab16ee2dd44f189051b6227a44cf89ed0e86336468386e10f6e1ee4230819b047e15441328eff164223d44998fd510ee2df427180f500ba40cc1c286a5113d4fee33a803ea7f34bec9fbcc8520954fd65d98905104a208430982770a5a26d29f9c5710bea1b0a9f8c2c7228d4fbe2be9147a28e20129f6ca690e9a298a9f5c05502154f0e41c93c310694fa618683b3201136be54984671b5d4f9e7488aa10c662b0a9f2c46719b14f8e30f93e18a6a14442bb53df9996187a9eec1dd05fd4f6e0c881930262006c07353d986620de40d581e0a7af05849de53d587e24f3a9e9c68f27a31e8441a53cf8f4620da9e6c28d0f514f2e25293c989aa135c28b8488a78f2a4c9aa8aeea78b09fc10953c382be2de29e0c01b04294efe00d8212a77b0a2c01f53bb81461732978ce91100944ee200913a98770c6461d47a7861a4bc23d2c7a5007a1e9a8b3c32922cd43ee22490fa9fa70a0c7e952b98dda4ae2877c05521dd4ee626a853709b137666ec8a3ea453015491453b78c7a2fb29dac9e910114ece1999062a7630c841f082fea75f0f2478553ad814248d29d5c37b2753016416e53a78012070c70f53a580b216829d1cb3320954af695e89fa99f305bc67c4f8993f236c47c453a190ae204a9cfd08b1e894e7640486ab049647d42a6539ba3ca1eda9cccc8b0bfd4e5e1f582fea72b196c2df8b9918894e4e04d832506054e4670f92eb001248d29c7c00b021542064f4908113d94e3637e8b96a1d7225c875538b8c7a36329c4c38112f54e1e039938586760b7a9c1c1c727030cd416d537f90963cc29bec57d1bb107a67dc81e909654dee2fd8714a6f30e0497d91e712f54dde0d381caa6eb0e6c40c519da33a0e329b9c5f10b514dc60d885a100b20b8a9b7c0730b594db61bd9164a6d701cc170536983b60bfa9b3c7e51ab247fa691c3b31a454d9619d85f100e63ada9b1c797109e4d861ed8836a6bf211462b535d8012069470f535b8e9a1b7a9acc00d09114d5e42283f4a6ab119c31e8cd8a6a701fc05f5351870e201a9a7c1990dc14a6e94d8794a69b0f84664534b8e7634f287bc38321ed4d2622d86dea68f06c469e534580260c5c0bb829f0ab21abc4c8899311de25246d881ef1c761b7468e534388d232429a0c2470496106a99fc50f0a121ac2151c24505454cf6330933b8786209299cc8971122005a99bc1cb05b54cd63a18d050dc24cce1bd81b105b54cc60d281caa65f0c643f3532d8ea2225275fc7851d7e3552995c29311414ca63168c87264f195463e53258eba204a8e6c97123994c8e09084149b2b17b46ca53218c7218dc44b531f8012042a98ec825263705242dd53198712191c40453178c8a118c2cc531586661ff2932c29724c94c4e2be8c90a62319f4362530f876236d2986c07917f14c2e3c69309879e208a983c3870eaa3aba982c2450f794c0e040866f0b753f862998fe0980f31e45d98c06a603070c1704c7780260c5c63b52ff9896473a97ec74d25914b2e96589d2a5f70e0440352f980ee0b8297bc38708254bd629285330f6d4bce3c28daaa5e30efc5a952ef89ee187a976c29f08354bae16f80511c3d05b60b686aaa5d3115c25052e780aa1882972c45709494b8e1238412a5c3210c40b52df8e721ecc40c837b08254b7618381f906014b6e3f28b610dc54b660848376993f327c2cd52d78e861b8296ac8b100c14b4e3ab8804a5a3014c31052cf86520c02966c6130e3a208284cd0990ab933663a68cd89baf1cf46eb52cb97d24b263198804a58f479c20a52c58d321732961c63d1b3d4b062298488a57f0424312510b8ab2119c3db910b0dbd4af64ca8d76a577114c24252b988a6498a95bc91d12162d4a0e7c295039e07b2168c87d05a14ad607580e900a202b2959c0730b514ac626b912109b14abe1ea92ad025a2ca2956c32105b94aae38592a986621fe2953c39b06e14a9639d87208b6b1f7c2da5235a46a0c0a951c00b00ed4a7616f82db026a4a72950c2db253f0e5c1cc8030a53b097c018529b910226da94cc65b104216e42988494a52f09a48525295900a20243a9838511294a4e19e833f00394a462ff928f803a134a946c29f0fce2ec43dc4f91820a18822c5c58b1f214a2e095810aa513246430990cf104a14b40a28045022e09dc44d88a511a221ec07b9287859a2472789c61b0c26051408d8f12a50b205c409839f185538467088b2ea50715c42f486c29a331d5c68c454d8aa61aa4355854d023e228a940c69124ff0f9441c527d87c620da93dc6d124f31b4c0074ce799ce202493bc6a3237549d64118c1123ea09ac59052738ae2219436649ada3be0b2443d475b805226b43ad52718fce2d8467f526f80da01d40865141a28218824a7c4e5129e2342922c5570c764912936c1750c7e1aaa935c15f014d49a641c89df060d499e55b82f10106284a932c29d1145416e223905aa4c7146c2425261995633fa92fc6651041497628984f8a4b7095c16051598636456292cc12f0215495e32a8fc6982f27dc1878c16a4ab12042d6525396663112928c4671921493e3c388a4a49b04c421f50eb8a4a43aa925c2dd05c20cf40e55249833e0752923c66f078620a2922c65b0d51) (ReplayFast.packedGroup 6 0xe54437557b8c7a2b52abcc65b15a555de31e8ad2aaeb1f94578556b85b60b8419d8076a1572c045848afb21562ba2a48c6d30d165244ab583db001245041b683690202187c273854103524aec41a870f29955246aba84e7292155d63118369103155ae369956b2ae71a2cab8c61f0a8220d2ab7c63d14f155b60de93df228211ec1b68101254200c41038260aad71a2c30f83db10e21a2c01d800d09ce14d466584850bd216a43628073285555a61cf8030aacf130c28b8482aacb1424a3955638496228aab0c689007d509e94f9426aabf057c0ac8378aabb0a241fe555b82b20154056555995e618cc563503d90ca40f21e3c3c5078e2c82aabc1c7066a0b8aaaac5cf0b9a150c97450d590ca4352aa9c74d1a795546157954f87ba1102aa6d1411bd21892aa5d1410c4a37a42d655499aa216642bf8ab0aa8f00c45c194d0aa8b00e401d87a8996315c46585543859e2232a23c559288d550618c829f222954fe2ed92b2aa7b071417151c182ea05dc8e05115a22a347279cc0f11e7154ee18c8f76aa7304bc08755379996134aa9ac841295154ce1f98683107954c6083803eaa5f232c07b552d81360cac182552b8bae5092a94c18f0881549e0ee8306aa4b0fcc01f55239c0a077418255218b5a03242d2551f8d6a1692a8ec68122f5546e157820aaa3306bc7514c0faa121a4460754dd807e127ca6e4c0f981e542290ec3f32439545e0bb8adeaa2b2654357551387aa0dcaa88ceef087d543e13f87d8a193204c63590c8aa1b151c0b18b70aa17472414c81ee9fbf05c47ef55098142174a7fec3df1ff9541e3ed87d304b20af2a82c8e31131540e1bd8baaaa030a7c72254ff82660632047c043011d53f61bf8efea9f70e8c0c74c19983252b2a51c1c714612f9e1c0900917ce24a28eec79f294512be25791dd096553e601f83f1277a20f2a7bc2130422095416054f58f4220f2a79c32327b953c601884810b4953be70f94ed80ee00ac0e554eb97d239ba614c31d00261fb461480bca9d3095415f54e78bda16a2a72c1c305bd538e1f882fea9c321c441a54df804217f407354dd9c0a174aa6dc3eb1079310662086aca9b309f415f54d78e6e06bc11a51af8f2246baa6ac3e5106d468e2be91a30fc9534e70494a3106d534603782dc9b07196c31e94d11012534c3f489d113b62ecc4ca8d831889534e32d8403081e368c62254d18c7a196c4f489e313da307c5d989950fd2311420586aaa99f17dc9c9809b1eea3b6464b8c3ca99b18cc30c54cb807a00ec018810d09ea5324161877704c153263e787c704c1531e2bf862919b944965c08f85026a4492a62c6210c3e0404a61c4ef00614dee645937b191953064308e00a97f0ccc198801ca97b17642e454bb873a3a92a5cc70f0bde0cc43fe54b786464a72a5ad4b5140a0c3c50054b586360c5451e54b3942a0c6c53f51038d9a440c36154b183b6003aa57c5ef0e1237727b1c62908ce3d8c6a654ad853e41f2a55c1bd05b552a640b8c6b1025529e1c083b917ee4beca52c415082618dc31c92e3112e49d2990c9f713ea269c46a83510e4542f64e989d117d22ecc8539321217a1e2c86c50bd879a420c85e88a125294c864e88bb3214e274c5f49083104a304433588a116424c8494a54a38f3a00fa08dc3b30235528664e8e92a93f2fc440c549d8d0600faa4dc791114552663e686c6a92f0ddc0ad810ca92b0e4c1c88030a92723740bd54919032523e1cf839d0061523640b8813073e2fc2a45c681007d52264209284a90f0b6c6c082e0a90b21649424d9d9a0a1d0c6ce548387aa0bfaa40ca29063229d2a3fc823182226d2a3ecaa51462284c9b28a92a5c7092c97151c9849247228afc30b059207448af547b84560dc2a3cc83710720a1c2a3803ea8ef0c2416f537380ce4dcaa3acadb0c522b32a39c24b231d51c65679203161135be1978d6ea8df1d7439b546d85be51ae0de800e81df226407788a4a8d3097417054678d1a00faa32c64f1071518e41b9461a77a0c1aa2fc51b0b59517658183bf1501516e2e38eec82370c3c08d87e69d4319f4750883507de2de42e4545990be3802a2bd01723ce4beaa2ac06f066e0b72a29c6a920d64262a28c63d19c1513e2e485d30bca0292a26c031289713ac30f5449838e0b7aa23c73d2152367aa22c5410c3d510e2e6944180a20292a1fc3ed06e20a1c41e4ead82c63ab2a1ec5a90b5a17a42425439a8721cdaa1dc7970e6e20dca1cc6d7286f0a1411a4e119c22204aa1ac8571e5150ce12e8030a4630d0c4309230a86314f422a84f8a85f0284183542d8016029a9f5c15927d550ae098818ca853058c70549819a0a1d0c67087910dc23464093824910fe225c4c08b210cc219ac324542782020ddaa12c49d0b914efe38693bea8470e048e8541b853a506aa10c01b0415507e64e8e6e9bf30fcc6fc541d870e0a74209541b912a226445088e31d9e45ba81ec18b0d95046e4ee888b13a22ce44e9890717d20e041638bf725f6420c785835f06ba143c08d873d112a099c0cf903ca35318643098147235150663ce8834a82f1c343ee541587ca37daa09c4c70e2d50461638b1aa81f15f4a06c2c72311502e04f800ea81327a44b28d50a80f0f2416382f6a80b0244007528b82b2015494554038aea1b0aa00c805190a31f29ffc6bb0312)) (q (ReplayFast.packedGroup 6 0x33025e5cbcb1aa1306618d8c18ac970c9416f5649a5b62ba2b23c15f02b6591602b800eac87298c5fb8a7aac832e0c16e550f851a543ab1fc9b3001d58ee01e83feac730cf438a4cab99561b7aaeecd6b02155436ae4950cabab215c7f855d3858e234aa86c99d17d22014add42c38dd20b0a960d29f05c10b0eaee9429258258ecae996252baa0b0cb1c90792a1a58daae9d2c12baa0b0c14682852ba658dc08484ef253e0ddab1ecb5b001d58ee16195d5258258ae5ad962aabbb577496056378e6e0db431252c18dd24b02b19cec7007d58ae977800ea58358ccaea92c1285258d4b1b800b007e45042a395d72b7a58aab1bc2c32baa4b04a1496372c7311cc0075637a0f21894085802d257558ae83c962b090958d630f862120f2575cade563385865754960962908a641e400784c7171158c64cf8c1f0dc61f9cb17ca49062a2842b16c7e525b627445318a4915d62ecc4f352c199965244b14803f0c3e151c960962b805e50e2b14c28d1e1250e2b13d5df2a99589601f853f257d588e5ad96090c3d588603385a8ac3f202431e8aa71d262aa2b0ec5d30b92179c8775193884a464ab0dc51308a2120ab0cd3eb0c45585eaeb8622abab1ba4aea5615a5d60c0a9dbcaaf14de2a1c56f8381276d584eacb8a5d1aae280ab08c38114f9583e01d8de92921583601e83f4ac1721ac3ec8710ac1311440075607ac0e003aafdc5d52bf5581e0289234abe757cc31156058642265ab01c051001d58064308ff0abff1a1401f55fda0f2187aafdc5cd0b9200fc050849f001d57e62d495f780da003aafac0a1001d57ceaeb85a8abe31acc35a87d8ab97572c82555ef9bd2187aaf6c4c70e2157ae02a80a6abc7578c3ec87ef10d557a697d8a64abcf299c5318a6b24e229a2af2c33b05b9578e26285170ae5578631295df8212003aaeecccb0586189408495d2abb72bac5578a9b16122c0c9aa8adeabb32bac57e8cff1605575616195d4abaf014cae055d59ad6574e229800e9393272440355d18b9e1a6aad8cb332b55122e26285170915569e3278fc6a82700b401783aea08f12e4227848685871b4c36b95a70586411ca14803f2a9a0da4080827f050a0a34a09800d2b7e5744ac9871508f656c401855d18e121f6428b8484ab7f1fc44e65413ab4e411caa6836910320b0c6f4861f0c9e50a401f83e707da0f5c1d8845b15e256fc89892b30676504aadfd5bf2ba22c22adfd4b52b8e56fc4e88c031d99574660495c6ab4f0b0ca14803f0da6569aae7c29f14f557360c48030ab973d6c84855c99392572457455a78dae00e4823800d0012553408595c1005a56f424250478da6411aad0c3ef007d411e82382c3001a0ec422d8ccb090e1b5c30f8163007e0fb4ad087092b4e193c57a8ae1104a27dc4cf86df1392572657d873b160156860b1803f07ce0fb41eb95a72b41571ea5a87e6ab4f20641b48624ab431b5c32783b115e256843868fc715d62bf45438b0314aa0c3c93855a187621b5c578864f2b4206c431283692b4e20944fb8c1f161a1f9aad3cb092b4e28e49978a86a08f003400486e90912332c01690470c3d571643287d8ab7f266c5aa8bb313b220943f38b06a923058c0ad862285870b0ca4895bf098e00ec00491412b8216a2ae1d5a300ea070401855c1825a042aadfc6d300760b0c0068009090a00b40859140ab7b131c2d455bb95d22c0467f8afaa9231b4ca4855b9a2522062adbcaa90afa2aeaadac3e129c1568e5c1959d86420b6aacbca5d0afa296aabbc4b90b91532eabb8aa2a9230b0c01d8ccb00120034244802d02161892161c6d3058600341d8845b29221c24242802f0a26145c595861f0c9e532c0d88af52b2e267cad154cb8c3e151c8a083691daa532aacbc9f71049532e385803d057a1f643f882daa92352448a0836910320b0c1d8845b2b3a532c32786d72b2e56a2ad9c42508421f62ad7c3372261532e161949122820da440c959d02020db400680090c3e139c27a85410a6a121401884c70e1a56bc36188650382532aad7c031001a121422d952b10320ec4ad782b92b6306a413055af90d61f6412a95a915e24a8418487ed13a256b65d995abab162092ad4cb0716121f94ad3cb611d9956964e9899d2b471b8c57055a195c24b6c578559da28204040068b2b09ce1214263870d2b39567e42686c2ab3b0fac01883db0b5236040e092a0a9231b4ca48559b8c7a1662acccc1f2ae952460068489199600b4a485597981255d2a48c6250c3e0da43459490ab2b2c1c96d8aeaa92300240d49490ab230af443587d8a92300f401d82db05c201dc879832507f90b0e369914106d22064a48845b0586193c36b959115e5564e19e94aaab2327245778af52b0a32fa855c33d05b50b0e855914106d204041b6800d0c3e139c24280310e1e06a4161558f96122afc32d8adcab1b562c57a5579aaf22ad2ac5cad50cb62adaac4cb031576196c56c42c3807a098476a82c2ab0f2bd453e8ad5156e28c45768a131a5a3d6ca56558593ee560e4cf95818dbe2b82ab6d56d158142ae36990aaaadb2b7c8fd8aaea15745041b490ab0c3a003427384852ada1c4aabfcabd0cb62b6a855d14106d22064a48845b0dae187c32790ab0762193c4e4957f15e21f944e989d1133a2ecc65f8eccaaff2c0c572882518aa1b7aabec8191026) (ReplayFast.packedGroup 6 0x493609a924cad931e8c5a656c3956618f454e406b8dd201aab59c43b087e0d0472c56a99bd2462c345883aaa0b54140db56a595020ecc5275613ad4a2902aeecca1024a3242ae7d5cf145d36a652580e3858e2472035c06b01c640bc01d8de906c713bcadc40e380d657741b180e31032204cb1a86b50b525ad4277912892071b5cb0140e3abba0d8cb59806b12060b0c2448487199600b426384c90c3e1894b5a871327d6193c33a867310264904b4f86bd01c625b64b68a6b160e2af45558a51150628642be82c71b5125b64b68b9f93a2571a4b6cbb318f225b471f8ac1155e29546768a1c92db584c51d4363abba01ac48182c30e22131c26484b906c6565440c43638912332c016861f0c4a5ad49f5864f276a03b43458687007e1e8c39b96a910322e7c10b837b0322038c1b18a6b15b62af45558a51150628642be83b312d90d8e3f289d118f2274c4838a4b06c6584ab52c3b314e50d8e1b195e3858e292aaeed68712061c4426396a50912332caee5039acfe40e2889d57b1549307619a82de80d7307403586792bfa188426384c5222501ae48195e3183a5acc16196c90c9e19d433987110e262bc401f84c70dae003cb65847b0b525ad403587310e6a00c4154828f03ba5b0ab65c64f19961894b4d96c3ad861f92b64c61f2c6a332ab63ca63164e2922b59c6772bfa187c31084c7098a332c36281512c693076af189030e22131c25c96b3183a5af49da56c5ad6a16a2b61c9d11766592657a963194ca279c52553b58912332c016802f0c4a40bc9f58edb0012173c4f0869b1d731cdc11ac03d0469307648195e3183a1c4426396b30972131475c82c309925994b5e868d08b61224665802d0c4a5ad49f5803f0f461cdca3c969f10e22bc419a82dd05be039c1bd81b125b65924b1894cb27695aceaf189030e22131c9ef96b30b515ac63a68aeead3f00fcb4dc1dd05fe0c1c19795eaabdb20f48c5861eabc7240caf195ed27f55a160e282daacdb19cc2e4562d855e10ea101c2dd04060b82af1c489199600b430f95d1ad3a1892ae6c57d11a54feeb529684a31715046f44c558cf24fea60ec71312070b0cb4f8c551a66462cb36870d005a00bc28984872bfa1894b5a902f10321dc432780ed1db601542d4932506f63aa4b4d86b529ae1cdc01e82170d36176cae6890314d6298452b8a0314761f94a5a8177077e3072481cee11c7e240c1b055cd94de2c1c5438a550fca0b1c1d989d3120e0d6a8c5d69f0e2e12e42638c551a664c9440c87c110b2462cacac47b2251564652b83bf1475462e2448ccb005a00bc30f8625205e535c76d8055007a57427e9c18324e53156b4f8c55205e41e426396bd19953156ac8918b2d3e0b0c22d95cd2cda1c3415d802d005e144c24395fd0c4a5ad43278edb00aa16a40048ea92be21cdc9678fd3046a00f434d85db003e31540d8833504153156aca962d14d62b9c52886e318aa279aae6d69f1d525a7c38b84c50972131cac8918b2bc611ecb1a85a92d6a13d436b96af0d36219493990cb2b995abeb0185ceabc71224665802d005e187c31287371db6015436b82350b9e00f415995c50d3556468c5969f2b2259b4386802d005e144c24395fd0c4a5ad48178edb00123aa439b82350b5200f415895f12bc55aae0828b3cab235a7cb5595910e6240baac8d6ab2d3e1c5c26284c723165af401c8489199600bc30f86792b215aaeb4f8ea92d3e1c5cb5884c705865abc23d85a92d6a13d436b87352d5600fc0f18031055a0a3ab57c6d72d5d5b0632d8c2ead7f36ac57a56b1ad3e1c5c26382c32d625af62d496bb80da2cf2b5cc5cf2d6f028459e56b58c3e5a8c31256b18912332c016802f0c3e18940ae93eb1d521cdc7e98306a3175a7c3cb82c3165a462c26296b1109e20ec3ec868d21c15ace310805316795ac6161969f23e21a348c5870d098e1b5cafc96af8912332c01794130c4a072cb56d5d705c15aae01684890b5201ac00756a9999600fc39b862505064fac183543b80ea16a28c5d69f20f2121424395fd0e2e18948c5802f0cee1a1caeb943b0b52213c30294132bc936968708da4ad4f0bfc00781df007d5a861e48a40ad3f5a1cb5084c72d4a1224665969ead4b55342d496a382ba575ab50d68720f21214b4fc625005a5a766b58edaad371c5c191965303ea0c1281cd039104139a61898a32936703ac4d98e6901cd5a6657887e513a626745799691ad222bb2b4bc1e304720a3ab4ac6230d8a0544af9569394c60ee453d5691981a2b82b47ca67077229fab46cee114c95a2e15987d8ad13396421f559f8cee567ab43d3df2d0b187cb1a803b1bd15776312802d2bb95a0e1d98a7aad03590c4048ce11c3559f6b3e967f95de1e14576567d904627e46d887bb15dd59ee19c82dcacf319d42a4567787d20f9c01f55ffabfe52f2b3ac6fd0e121212b39c28504fe0982b38ca7f0e7a2a02b37c3ed169559b6380870d090959aeb0783fca9371d24a4d5669a1de172ab33c6d72c893ae634587a11d71599634385c8acc7057c01f5661949a1cf4527565f8456003a660c857198159765448aa11aee2aa295ed2bd1049596e57688050e7a2bbab2ccaad0afa2afab2bc80915e5595617082db064a01dab1dc03b2c75594e19182deaca329740418a02ac9f0a3441a442388461094365564d908a)))) (q (q (q (ReplayFast.packedGroup 6 0x5d66bac8ad6af2b0e3c19c9790af271cf4576579186e209ec21d578f90c617ac618578d856610fabc5c32305b95e2615d832908715e1e92c96aca9335264362578586262902bc1d71715e95a0eb418a629b7f36fc3f2578198121f9abbfcbb32efb4bb44125773a53e0dc2a2ec8252ee6352ca2e577b94a20efc541577994f631f4524577783ba0a3a589cb13061e0c4c51157758a72151c3ec577394fe31f45265771908e38226e4c61d1b915dbe0ec828ead3b1f944e98be92d395db6570976b8e862bb26dfd67f1b7d5da6b3f8820ad171e7c427968aaecf2be45828d2715cd5d9630f86210a26040401857638fce27445d9976195ea59fcad4575f949a0efc53f575d873a20625fdcd4b0f0a2feaba9d67f1b1d5cfe57a8aef25da561ab96caa52e7e2bba604d2ed18115176a2e8a4eae13219476056758fca597e4e88bb32b534bb4411547bae5a2aa2976ca7d077e292a866ca7d13c305dc50942c380620e44a3d420795ee29fc9768a3283ef08cc1bc406b93c201ac0fb86e9040e131c2d187f520f20b7c95f81a9001d081e4f085a900da003c22d806b26ea1ba416186d7035e0dc41bd8ae12ea62bb20fbc06b26ea278422d81f7098e168cb2f9079090a57f495f8517219a081a60ec38f2b5d081e38b8b3d28d61c5c32782df183a4e1418482070c0a1a1cb0595a90f065c22866c2c313c201ac0fb84c70b46597c83c92bf2bfa19d4327902f26ea116c38887172cea003c0de86d7007e06b40d782df2b520ac41848af1219a0a3ab2fc6f71de7120496041f793c216a4036800f00d6278422d82c326ea4acc2d4807500da5d7c374965f0a26187c32786251cb211ec00f8717205e145cbae81bd2ece1b5c59586850a8e56a475c81f713160b6c103960a83ef2bcc38b837b071e0b54b0581f7060a2bc4ae394b513a23abc5d98ae10e863bcc63e8a7eaebb5d74bb1575f93c201ac16185a92ebe01b495997652ec241e438b801f2bfa40bc33a800f2ecf06f401f822f03b20ac41b882d504155d862d4806d00ea5d82bb2d75f00da01d4bb1c7112ec311ecb2f575f80da01d4baec4812cbf4a7c018965f06e15d6e17080db05b55a6671b8b2093c301ac16189e1257e4dd422d86e90912121c01696990e12003c36b975b06f6572457086df16aa27ac4e48af2aeb70dc40d39728aeb318f4553575797d22722baac1b10dc95d4e5798d279a4e3032b4cc45b00d60b0c4f09375257e1ba459f9698aea3041c33c8622ae9b2bbc5528aed2e7f5cac6eb57339d262bba97cc38f21e64be2b3ac6770c3d27862898ccb253e1bdc1b8837325820424585822b2c1101ae03589e110261fbc40c91290a265b144f086e900d62064894851310261fc4243870f2d6a5cfa9dacfd9156d3ae6b7980a693c301ac9da86e91d72278234bc03d0d2d3ae638490792cea1c2c75c83392d8a168cb9f569d95c234145764eb9a0f2504cb6285a30fea0b724f0d69d00d64ed437497332e9a41e4242802d005e5b142ec861f0c4a40bc4f08edb0d36002475c8d6aae9b131c9da85a92e924ed426396bcae7741e4b5a569d80d64ed42f585a900da2cf4ba453b580d61ba42438709098e1224016904719965cccb9d861f0c4a4ed4b4e573b80d61ba4243870f091200bc665974d28265cecba7c1a903955d362639154ae972bd4532967f1c8227dc4868f5314955d26b5a954d1bd25d1e01d95d6abe715d401d85392be55d16b708af4ac3358642e657438bf24552b9dd6b505c15cceb99806b107e204ab99c2c300d65ccc3749743098e5cd4b9d5743a0f21214afe802d0c4a1a3434596b51db600fc2d48d6b0f461fbc41b573b80d60b0cb9986e92e76211c8f888370d1a1a2c5e6573bae7641e4242871528260cf4b5a82dcae830c9cb9fc2df2e7b06a44cb573b898e5af49fd573994ca5cde53e83b314955cce03586e90912121c66584c72e665cd64258c30ae67504c01796b505c206a49255731ad862afab97d72b15495cb6580863d15b15caeabd8af2ae530b8416d833f00ed45ae424916aa6272adc9898aa4a7ef4fdc5fb56578fce274c5f49656ae4f20244028e1b0e7a29a45fb8a80ae4b33a4579572394fa2994ac5904aae4319cc30f571f8fca274459c8a65156e292c509971d81063d4ab8dc5ed25655c6657d8ab915ae47ec5535717adc220925d4cba91c755c565998edcae271cf43dc55919c825644411538197064e02b78c5071c753b7676e96f114cd5c4602c82e08973131425c84c70ce61b142e5818927d61882b87ca652e1b2c9c525570ba8561b1ab84cc2f15e15c1e50b873d14295c16b3f97038fca27445d996e110455c0602a800eadff562cb18568dad1a3f367e68a6eadfb1f944e896fb976658c2b7cca6d14c218f452d56f7acfe292c3f289d117662c9c53256f382c25bcab7ac3bf14ad55feabf8b06ade705643114fcf9f9e2abab78cd4b14d15bbe35d843eaddb03fc31056eb86322f1ab74c13700615b9e11482ab04c15b961dc96e394c2196c52e55b1ab625b8653e96df87722992b6ec32305b55b6e27a86750c3d5b6655b96d79aae284ab6acab91aae2852b69ca6114f2291c1d982c706b5091e3dd82470f6d5b465048a271ee629cab67ca7d25da28c2b66ca2915764bb453a458f90fe163ab64c8392d9220da759c12f1d655b2e3f28d591f51) (ReplayFast.packedGroup 6 0x193c2d88fdd1ad61b84c1581b10b0624741678a6507365facb2a581fa2be607ac17d4a90f8e2164035982da0ce562ac0fc8230f22304418c8bbf133a341c8ef982b0e721d1c7ee981f22ee228ac15cd0718221b7c3708461247621ec08988a51856607a7eec8230f22304430487390e8e607c7ee58298ee20ec4b708bfd020230ac9ba48f98e86193c4ce8be9134e4b5c6068ce11a0a09240d9850b024e2274014889511f22554c138b750e4e1e448d782210cde19841c08ab715aa29f42ee857110ca1b0ac13c52b232960964ce8be92669608e28d806ab0432194658c18b1961607e8fa8661082a2b541bd8d0cb03b0544c0dc12b031960662b885dd0d853f767ee88aab02f269cbc68b74a64327d49909732b02b028485f58139ffa0c02c08c56f0061603ea5b94132db960363f3980b86320c6c4ff580996665fc2b7bc06d0b590a9657a86cf05490f4e1d2901e854b2bc4b7b82a507a60c841d282db300b1bd440c4fcd95ee2b5c7b487b687a732644fb83d31f9a6012c03c9d117666016b7097f0adef5bdc5785803ae1a1f9ac00ca4f143e54ec51e56f79f9a0f4cb7b50458cf218821e9c2a507a62fc40808fcd0ec62bc459990452ed15ffe4d589f89f9b3f3457850dbae2e36ac56a865b14e93f36152876907a6436c3b886ff0e023f343f289d117665c5c327958b2de25fe680d861e9f9b29945188a4b14fa0b1c7c7864f103218841bd80ed1f990a961528af4af77191c3228894addb19cc2ee85caaa030e04a8042a5854a2bc21e5c5f1162d0a96bdd97f9054a0f2c36787e513a22ecc0e396532cfe5fc46d583b114fa1b443699603259d0f2ebdd82a50e320f2c3f251ad8126003a1e5c6cf07952cc6b76800e879727445d997f115e627445d99769079a0f2cb3f84a715de5e4c4e98be913b236c44e88bb3100a1edc97a85070d422cc48d6570dacfe27445d9970caff35fe415286cf2ded5ff62e984bf0b995eeebfc8a64854b1b3c152577b80ea16b2860c14b028202fa152caf515e65fe437f87010f5e1b6c1528af10fca29944ee888b13a22ecc4e98be90e022bb486096078da21b4c375960705bd43061848321064a29f4b708a131b560e0497d841502e24b8c60897ba854b2bc43f289d313a2307c5f4890717662ce45328a3115262bb452582c706260f248d58b2705de09048d781d111c206e415290c1100d0a9657689d11766292c59382c714620c4c59c91ab235e23fc3c889d3120e2fa41e4824113b223c41c08385054a5ff444a8ef12ef619145098641154a5c6c56a46f38de601aabfecaed14961d2416391ab164e46bc44a57fba53e1cbc1bb57efafde27d2bfcc6e707a55fde3f38bb52fe15fd63f689d117665fce57a97f1acfe208abf7cbe9100e2bcabf6c39104a60dc2bbdc9d317d220145794b07aef62c1abf5c1010c415c968f886ff0da61b44b9257e99f522a92bf3c02b22320e5c0849654ae4b19dc343800f02120dcc1bd97cb15e25cbcb9257e595325f8e544863d151d5896b128b5aafc35f1c59557df9c1200fabeec68b28315f6e3ce883aafb3041c8ee883aafaf0f641eb803e87a74dd41e9503986f20a3ca9843d38d9e2bd41e99038990f321c41157d58392512a81cd7bf0c9e40e26dfc64f1b7d5f4e310861f020213ac01857cd96b6512e31081010062512c007578d89b6187ab2fd65f0fcd5cce5f48e92aa8f5ccc57644cb8d92132c36343d38d9e0f4aa4dc3372a8d4e7601f903d820e18827e5c5e1207930a680d85d287a72bd4bdf86ff0e0201acbe683d315e1248e1eb978c87a70f4c5798a3115262adcbe5864f0fca27445d988210f0620944ed88c90b22182434f86750cf25c6c2d285ad007e284caf88059063a004c1598c2920020304041949a87a7193c1a5939d0cea19e45798a3115262bb45528ab72aea00fc2be89d313b227444ed8263180e2efc5f488f1176631e44649317104220947d483b1029246bc45683d3015e248c32388a30e96201c1bd838714fa219419b9790924734fc4048123008601821e9cab71f52052444d8923114a23a42be8a132db20c7400983d303ae3f7c7e557cd80d65f34be8c5ad2f9f01b493d57cd8dfe5efc327867306962bc49cec7e513a627444ed8c1f17d22ecc4ca8821104a4e7413b878f15e62a4c5528ad51b9a5cac6878f9710121aac3a588a302de51ca9cec825104209dc57d8a95154e2b5c31e939d1a1d5f2e2d285ad00e61812be4c1c925815bc6a84927aa937004c18e8aed0fca27445d989d9129623c44e98be914fa05c4a4d97c9235e25fc324850b2de15f2641188210782103433688a511d2075aa4dc809100a092c20388231822526abe3c4f1001d5f16278803eaf870dcc1bb8285046d5f068658030af7f2d6c93d57bd89d6003abddd1f529355ee619c8996af6f4e246dd8ddaaf6b2e0c13057b3807e041c31357b18f3e20eabd7cdab14c93f363f289d3120e29941af8ee19dc23f32868d0d100615666acc89e8af5b2a842ac8a88af572fa4bd4cd9f15d95e9e94f9728aee74b041279772af4b2bd497692669b67156414f8db3132508fe576967f047e2b82866d0cd0d5501ae229806aaf47042caeb92590056492abd0c5f325655e7e2f59498af3b355451b579b909610fc8c18836af33587c56b97271d2651eaab0c6852ac15e5e523863d1481)) (q (ReplayFast.packedGroup 6 0x223c00f825b0ad2082c0ee803ea6272bcc98981f9054a02dc386982b15262a9453287e513a627444ed8be91766265487b8821104a0ec413b96e1079a6144b958ad50a9a2022c15c70d15222a8c53187e513a627444ed8c1f17d22ecc4ca882520960ec4b49985115a63e5cc1558518f265daa9cfd0f7273d56f615b95bcaed70aec19a88652b832e0c21d47938ade1e4aadec3350742219421d531395e602dc0fc82a50e1a56f45498aa508ce1f944e88bb3104a0ec436b86a30ebe01ac36a95c1001e5caca4c9312ab7b2a8c3f289d313a2276c60f8be91766265441283b10dae1a8c27f875f00d61b54ae0800f15a65264c158d83156907e60fc8af093031d84ade41f9854a2b84579976b03f202dc4c087e4b09b0e5cb42498193a61c344c0583b94ca60de97d8a7c93032bb45f4899d0b22193cc0b878f13022a4abb5c2a515c207e405b870d0fca2bcc55289d3133a5dacbdacce5152507e60fc8ea70f921f1c39c864f054a02dc38697b50c42187c09690790b595ed632797b50fca274c5f48af322262012bdac6c9025618820fcc1f90c9e2cfc310861f01fe530ab73c1bd2ad5582e7cc8c90845321945e741f98c9e07e497780b7056e00bc152870d038a2cf4310861f020a13d475496330ae608a4bda960a83f360dc05b864f03f207140178b8330765b9cb1941f98c9e4bbc59e81c5056e1884b6d8053020a00fc754822905be594c0fc83f7051d612e1a0818b0885611600780652709051e0a388aab07f2994c1ecbf714f960ee4328183179d60e652c8bf714e160de32798338daa60b65ad8b3cb03f0ec41bc5427a84e00c2ae0c56f307556f61cb82b7045a071413040b7816e2bc2a4cc10916b62fd41bc8689046200fa47cc3c1303d1efe0f08304816f0a9438b88f9016e338c3df875d2b711efe152871711f202dc3df8ea71b4b5dec03a95bc8f7f1efc152871711f202dc6718da5146201ac1e58a13063a1f9c4e88bb3104a0ec435196312dc20c845c192171df63bbc4d84da580d60a94c1887168f7f0a9438b88f9016e338c32787bf2b16175c6d287610c422c2c2d44da5854a1c5c47c8da5016d3e3e03585a49b4b01ac32787bf3059338e3af84ef0ada11ec28e49b18c424bbcb7b85ad2d5657023dfc5e90c424a0ca4c92ef0f8e2194095815100d6063436b85a700ce003a05bc8f9054a1c5c05b8a3115c21efc3f289d1176660a441247bf8f7e1d7c277856d0f9701ac28e47bf95e62a9425387af1f1e29f43df87e515aa5cac4e989d113b6307c5f48bb3132a37346878821104a3efc3ab875904ee60ca3dfc8650fca274c4e889b11b4a2fa45d987390f961efc412880727fe338a6d2c8650ae227444d88bb30cf219d46d288209f1f4cbc7c789d114ca2ecc41283b10d474a7c351556989de15b428e53438d4652ecab4508991423f0e3578f2b92ae1572684c6472111223e75397c08d470dcc1b88101307902de15288f90e2e129c3d7864f307202dcc1b8a31154a2b543f28f2b13b227444ee88f11766222c6848a651e9e1984327871b0802223c6d586a328fe06d47e14d09a98a08b41ce86d525b22cf2447c3b11a125b82351c66128fe208c1498fc304ea45f420c907d036607b43518017111e22447cc9343112d4b8e97186e09e570c64189831d0ee2612a684d4bb298902dec1c864f054a23e438b84a70f5e28c45528af30fca274c4ec89d113b602dc5df8be911e22ecc4ca8ad52e56562c687865f0cc220243ab87591e563424c1f8313063a292c83d8a12b07f3f0c411826904e607aa684c1b30dba168464881231a113cae450984d114502de32789b114fa0c6405b49b18ae21e4c432983f0f321e6c01f898583061b223c9c75f00d660ea05bc9d11766274c5f4899d0d3e2a94327871b094e1ebc304840126324d4405b85b1308a4bb44118c110f2600cc3388f2b13091e4e4e9899d0f2626c4795c921112d02de4e98be926a22a9498c89dd111627445d989d911e22efc55b866d0cde15f4c2788972fd6236c4a0829307821064411817b04ea07b405b80b519423cac8d1584f954a11a43229312a6a31d649a858458bba6112c26c957023e1574358584b8c9e29e451e8a050cb641ec53a584980f202eac23c321093a126c7fe89c12d4d61162e485cd09365adac21c65f0cc22c8444b864307122022c20c50f0dbd60fe2b88865307e1d84865583f80620624265583d845a00c2c1dc75f25ed4c8e4ee888b13a62fa41c49323101160e61528ae0b06f216499252f789de147214cc29925ed60d62868804a5a7190496958338052225c4ae8b210aba47d435758318bd216926bdc45b1af601aa7d3c897233a3e9c590582f849e4ddac15cd0f0c7a373480994731011607e98c920491f323e457657eb8cde2c8444b8fdd8c8e45d4404492188d21d5c36f48f9854a1c5c5188ae111f2326c4908af330521dc441296eb14f924864ce8be925ae30346708d05036a142c0938b33071721fc4908895104220943c791af1e8a0f0c1c548f995c2129c3d786090fca274c4e889db133a23e45d9899515e61dc453e9829104630443c8982f154a341c8648ad52b1619847ee91af164206cc4ab86e10aba1d1c4518f9b02ea1ac2864c85921913f7657087e513a627445d98b3913ba222c3b88a7d30522a94c0f8a4b10461e4418c8bbf133a) (ReplayFast.packedGroup 6 0x2cc41cd88232e2e5a3c327978d25492cc6b3f87e513a22ecc40c87391c7a34f40d896dd2b2255ac0048109221d25b61528597016a1c4c388802720be1f944e88bb3182e48144b681bd2dc2209432792ef166125b61d696dd12da193c97783ad05c201a459e5205805a00ac9a19427298a0a1462a505f8676417c8949823225215ac1cd801b0bee1344875851d0e724d1cb5a9384a1d7139c27584a4a0bf206439c8de7a68e0b6a60bcb2f00d6305c40c4c2d8bee0cec03781871d6d305e7089129102215ac97b497f903257940378b2e8b2f009c15280b50e221c4c2cb8027016a21bc1528e111c72204c40b8e3d073644a45b495d08f270ec495346499f024e4c7ba86850d1230f22cbc5970bba19ccabb98308b2f177433986212e42165c57787930c920c8c2e48d6b08ae1b640d48e1e8f2719cc31097210daa13bc89495b90ece2cbc58580ff28d60b822cbc6730c425c84616859715de1926b3f84db0c924a944d589f9104656441d892a726ea04045b6464994fe5d7c5268c172fe1165e33986212e4213bc894984516165792013c02715e912f65f48807263224741c381499132067447181b6804f0a945708af10fca0a9405a8713097a0cd43888af1004e2bbc4e989d117d22ecc579874d0b2e2b540a4882522e2201440383b10c820dec9cf921714ca39641b94597aff6614a25cd167007d05265798ad50e9a197c33087e51b72274c4ec86a10c82190c5f48db10f7a1edc403826b048a228a013c2a515c22bc43f282a5016a1c4c25e83350e222bc45798aef0e9a009c25c89d313a22fa45d98c79100a201c410882506f6049c3c6878b029260c4035847b2d0a1e020a4cab7154a613c7d481490f26228a25ccaef066a1f944e88bb3197e20941d89204804f2bcc577869f0802129c0f3860909721f9455b866f0cda1d344e989d913a22fa46d88bb3100a201c09385970f1a228447f897f1bce1644324802720bd379e55b866d0cde1d344ec8db113a22ecc4e98be9100a201c2cb878d1142255c5df8aa5309e5fac2ad930489731f945798aef0e9a274c4ec89d117d236c45d98805100e12e42cbc1270f721edc4118245252e141c87544b9866a2bcc577874d13a62fa4403837b100a27646d892f513b623244ce85dd0b62193c34f86092cfe1e34b6d88ab2e42188409c814b028213bc01f84b9154a615450985971bce292a2cbc3150176165c36f5855855e062c00d80eb08720f5caeb551b8d8a1314c18538183b2546a325c0291306192a25cd3813062615425c52058daa48144479630a40b1b5ca4c800e897b02d41528af1097a2b845778af314fa2b54c2b87e50e9a274c4e88be917664d44402882122e2209432086430f1a4812c2bcad515e61f943a689d313b22fa46d89351100a1a8432087b70f1a610ac29caef15c22bcc552972b1b7112f605a8869054a1c4425e928b8bd25c6c2d485a500ea131488144bd8d3e02d41528af10e22129c25e867315de2b845798a7d309e614a25ec69f016a21a41528af10e22129c3898aef15c22bcc5528a7d1b721914c29928b0979614e3a68aa50fca2adc4e989d913a215f45df8be91b622ecc6039351100e44143db87bd0f1a1014bf58824a5172d6c2ee98550c42614c080929f2ad5132e098813305b912f62ee84cb0d8612f4b76928b0c4161160e286d50dae6112c2ac1c5037a5f32c29c56b0d85402e3ec900b0e6d60a6aa696f69037216c40d8443030a30aabfdc5f12565552e01881c52b45550e44a94c99f32550c43940b5816a2bd29ffc8170f8e2062992c22b038253227ddc28506e53d3e159879b27fd379ec2385c898e7089c1b84859902e4c944098c2b1bce04bcaa5439d801201da05bc335038a082a05acaf1016a02dc3278f4f03f34a143e39374816f0a9457082a5016e1c3405a81f9073a31cc3b886212d0e187c71c85ad0fca406c42c812d13a24fac5d997170ba6562a639ca6515da2a4c55287e513a627444ce8907176633947dd873930522064411837b18e50e7605b80b516b6188430f8e39020e1f1c3e087cf10320e74a47836b06d25f4c273800f2ede00fa0fccaf103f202d4bfd8f4f94ca2ccc7a757fb8fca27445d9875d00d620941d8934309de14743e688129e9f412c7a741f995e207e405a53138652223e9b489c1001d0e2e0a8803e83f3193c0fc8ad50cc21f944e88bb30f5e0e2cc1488228717193c38d881f28fe098c97786210c3e13d4b55803e83f3216471c40b595e20a9405b870d03f202d45798ae115262bb43f289d313a226745f48bb31a321e4c6708d05024e0e2a3c9c7591a7a092440340b595e20a945708b3326265fec0fc8821104a09dc3c9888f0fca274c4ec89d113b62fa44a58c79132a2bcc5328ab715aa412c74c908b21ee154c4518fed0a62400c61a80b50b7d223e3c9931303f22084412827707625fec44780b70fca274c4ec89db17d2252c4ca971715e6299456a8e99211643dc2a988a30a4e14c4256845b2a7e16b403a96b509de26c45c18eef13151e4e98981f9104a20843c180b7076258c43c996e0abe316942d680751d4e00c44d882b72be14c4e44780b72626614627786d730574afc807531393024c4abfdc0b70e1a2a4a989c6a3284e00c41b6977b2ff601aa447d31315e11e4e19482bb0e1a1e4c4328441087606240c1818b0062))) (q (q (ReplayFast.packedGroup 6 0x7e46fb877700d600ec8134df7965a009a0fcc1f915e125b63cf83e3107507e60fc802712da37dc345868d281e5f7c013540f804e503c37988312e4937de0fc97bf12db07e4013940f004e25b433b81f90dfe1a3434586f32d5a5c6457987e513a62fa4bf48df7007e5cbc1598809100a0dec39c843f08765a2c19b8573005a063ab56c02712da19dc4278af32d5a5fa63f289d317d25f66b97983eae3319dc34397caad5b009c4b6867703f21bfc34386f32f9525b60fc802712da503e3b48d3292db009c4b691f0a0ab18841c586c89d830544aeb496d95e6009c0fc940f0d9e4154bf486ff12da5ab41f283e31d82187c2b7856930a95ab61d887e513a6241cc22862101da550ab1bc12f075d550e53e8a6514960e04c27496da0aa009ca07911307ca25b2a88c4e70061503e5799055004e21344279113a22658dc3f253258dd65ab4310505583f231ae3798c0d8c4216b40ad95d692430e3c60e95108d4726745f489a71819131e1cb932483f32bc4570802703f21a8c49086770ee2131c1ed8aed0fca31ac4e944c7804e07e442789210cee32d426397e90d4641543f2884f13a6269c57986770c3e136c5ba8783106941565538ab90fca299ca078a4c924307e43b881f9004e24841ed87e513a6269c5f4899d0d4618245768c0d15e531ae427986315e524860fc8771098e009c0fc884f0fca274c5f489d12fd21a8c490986118d629b4556857d111a0b1c5298cb523c25f743468bcc98d71f944e98be92e5e3382490cbe9177e26745538ab915f62b5cc2d971914ce24842be880508c2422c48e8759059a550a263cae130be009c0fc884f098e19dc31092830c3e41e46358d7b87b65f62635c027109e21643f289d318d62bca263cc9b03f2009c82a985f109e21644ce8d7b15e62fa401383db109e34141bd84c730c7605c3c1883aa0ab326c01381f9109e2164579802703f2213c4ce8d7b17d2617c6828c6b06f6131e345868d007e009c427879f07c60acc263843b087e3bbc06985ac98d7605c3c1978d204d12f62858249024e463c7ff8593097907e60138c6b03f21f944e9899d17d2269cc2f905515c22bcc345860916ce303282ad85f004e31aca448ae10fca41544e95861953a2acca288abea9a70faca69585f8d462bb28cbc99d17d2269c5768af315c230366708c0d1a0a1d0c96b850b06f6049c1248371112a085c4a68723232e1c9a82acaf317d226746068ce10a162fa46708d05133a4b5c12481270e86269c1a598170c3e136c393819b04e24154110585d893a35aca27585baeb22beaaf8ca7b15a62ad45249377142153565428add14a62afc9bb8a1aa7ff535455c4c6b804e57c46998c6b27fd61666728aa4b0af00ec01e879d07ea20eac2ad7c509f5613e163835eb0730fc441b57eb94f64bec53157e98d0e608cbee91f10f3e00fcb40c68702be056c9828626abe31f944e98be915e61a8c5708a6515da1d0cc1b5569ad025be4a6597590e864bec539945114f14cd699a8ae0a9ab29fc56b8a15149a4dde0bb9238a60b5ff461450db83121b22263c027304649342d685a9098e181438b818506821102813c6212bae16b26e7c797106936965748b8d155926c60848dcf25b11a8e35189b11d4e5dec6d292b893631a8c03590272ef61c340358027136200bc2779569054926c63cb8031130257c4be586871361409e351871719c6409c82fcda50061409e351871700d6338c82f85ad2dee5ad427b8b3c8d47009c81387c70d461e5ca6a496dafba37da351c0272686436c3cb90270f8e608c3f289d118f2274c5f4875f1d4e1ce49bb870d0bfa1a8c579880706f61b5c4b698232aee20d4327868d2fd201e49828193026e03fc807530586764c1407357e595325f94c1c5305840a0b8a351c1010d4646f49825377804e4d0c86d8797204e1f1c3af8ea70f921ce438b93770dae5faac22d7dd1bf15faec1187e52fd6007430086d50912134459684a4afd71b54bf558238d0e20d2bf5c06f13a627445f48c79001e03fc02b862100f20254327957715e616ec7d4959725f629ca9bbc75f0ec23a9c1cc8101284e311c9bb929d05c201bc1a4578d87ca1a3441d5027804e409c3cb884f29ab5f7442794d51bee20daabbd577157d5b6e552972b15e61f9cb1bc9d317d260faabbd73114ea2fdc52e546ba8d62a92813caa5204e55daae8c68d0c4155de01390db26861f944e9946b97d22bccb95983ea04f009c3cb946b005a00ac08086a3284e46f41f7963704665894813546b804e55a44c0946aaad301ac3cb803109de4bdcb1b87cd106d51ae03587172ad200c482fd29f0dae417a9a1c8411c214c16bee95a0a51747dca335217812a003a902c065001d436e01387970cee213441a4027804e2bd282fc597201d3c5e78b84e2982f205c409839b2252146c28a82a5ad6a16b2013c2a5004e2b825a2cb45102d2cc631097fd00aa49622cbc22d25b102d63ef859a804f2bc40138597074a0a9405a8713066a206439c8d3d03620e9416d496d80d2409cb5a472f82021cbca134597804e02d42cb896d10de3844b3f8aef0fca27445d98817073632fc86d96e292db009c15280b50e221c4c4b685e92e364a2c2d4983100ea01ac23d8c1710221dec0e28d7b2dba2d544ec95c692db009c15280b50e261f944e989d1134e2ecc4b6967f15de) (ReplayFast.packedGroup 6 0x33438586fd0e1257342a987ef10c21f1c42f806b14ca28c45708ad515ea2bb45498af314fa1d0c1c092fb1a4e27bc233888b154a424458b8a128aa7573406686fd0e161c243049325312629945188ae115aa2bd45768a9315e61d0cc4c958b156e154c5259631058e27dc4fa88d5133e2fa42c3858925ae3464845923a8aa71d0c9fc8a7d0672626455b8f3d14266094009894712de263c4fa8d172006154c62283b120324e7c180893313d601e427189ab0b761c9c2c4821f10ed62662ec87fb06120ce46468a7d28ae284ac49d325019a1bf4384986195c22b545768aa515262bcc3a1846728a22c7658e86deb09f3f949c85325819a4c942f586c30b4a1f240355325a64a033437e870914ca2b845768aa515262bcc53e84672f3f0e04693568780160292992c0cd0e161bf438498772d0e3b0455b8ae115da2a945498af3264a119c3a1857d065a21d402c830105fe0becbdc4ec18c4217acbcf8ec10b515a86b508a5aad0f033438498770dfa613cb439860b0ef177cc34d7f90b9161867fe9324b09f1bf4c30580594920b1c5315687819a5a1c55b85df0b925e3629e861ead0f578c06686fd2b9a58ec86f832d0e122b845768aa515262bcc3a1857d08ce21d402c9640abc7139c30f55cd819a1bf442388392fba20d43c1879f007e0f940ad862709b651de5328ae115da2bcc53e874316ea2dcc97d532594ca2bb49928af2a82b1e84a0a53ef906a61d441c532595c22a9455b8a9314961d0c2339305858e5732598c56f17052716aa2978c819b03345784729a5de61a238cc9a513711b9e31e93ee819b271401381f930ee23dcb43964d0de61b9c3c19545204e033438c8e390c42187c4178541277a2cc4c27861f09b6575c076812f27d61bac183947714ca4c943f6961313a62bb44d38729156e0d5469c4b318c422cc4c2740cd804e27140fc987711ee5a1c37986e72a8a409cb268e390c42187c41780ed2bae15043d493bd05020334b4f81c72e72578a066c707004e187c80d8621260a59949f58607019e03340979805041560062a084fa8dcf271401381f911ee5a1cc4986e73001613e40c8bf10dea626ac00c62101da593441e83b12852575c992c6eb264a51dc1bd87ed13a62774483888b3132613cc005697801a5a5cbe246e7938a009c47b96870c3e61f4c4086e7103200fc2739128b13329a4510953b14ad624e01389c50c4223dcb439893313220f2c4dc12d05c16266013964d01da071c1d894292bae578ac4bcab916a62852af1d38505c252d41bd87ed13a6241c53295e306bd625656b81771429624ec3e95d73123071cb29588f9b522992b43c9c5004e5a1cc42c8451c715a1e0fc98772d0e55143898711311e188430f95d70a826214aad963531160c24a5a8e7702560642c47c1f930ee5a1c389861f0a824f34a7987a8b0d70eacc355885affa4fac02a802d289e126c27d587f95024d2c53d568783f21c4cc3b8711138a009c9af862130fe62143f289d313b62324b438a65156e2a942be8da8b11b29fc1878a4cb117299455b8aa52bc634e2b43c6212d0e129c0f385912c6a16b4bfd815100b252d49bb5889a2b2285a9bbcab715aa292c53e937728f9621e5308a57147629749bb8a02b0ff1884bfe987f27d62cc4c415885b0fa35ac92c810b310738f440c560d80765832c40c3f1107961feb408e5ab0fb0fcc41e4dfb84b637eac3dc12f0c4123de4218e38813f5ff4807809f007d0996209841504ca04ec47b5879908a3ca2c20c50b308161de4e2861f09de1cacadc586b838a5b724e2caf30fca07e44e2986b0f06274c57789a70c3e136c576873d0e4161d6a2293ccb0e70c940535837a82613ea4e2c027138a60dc4288834b06f07e4c358a650fca274c5778be915da1cf4c1b5871876629f2c37c5410f5161b697485d2ac235844757565b90a249fa4e2d86b03f22714635d65b15e5271663581f930d62714a228c6a938b1ea401c89c50de6409ac35c6cf138961a67c8800e98d731ac579565b8fca274c5f4965a98d7327463554e1893a5992635c1f929c231acb2dd72f2cb5619637582daa9c3009c596986503f253840135867981a20eac32d415107931ae013883d18d62712adad5b51079618e1469524b0c3382cb1a4e0dab9233524e2c027138a20e441a828d288a3832c22d8450fc927165798027138a21440fc8aef15c229f4532874d193a4bea96ec03f012e4b72c2fcae514c629ec08d8a48b0ab05540af80e8b08b274c5f4983bac86201440493ed0e9a0e0454057e9866a5f7e0de82e2938b2714579551b866a59024e2c1f9138a1f944e98be91b8f2bbc570972f1b8d47e616391f8a0bf56dc6fbc0e3149d27160fc87111bee1ddc035983103f237dc4e2905f0f5200e4b1a505f83f221c4013963507ca20f26fbc1f90e2237dc31085e92c6a0544a8d4df795e6009c0fc87130e2227144388df715de2b843a687e513a62fa440386210c3e0dec27783352ff6417c72c9725856a10e2b1ad635204d37dea0a8870938b009c0fc89c510a237dcae48af30fca274c5f4983aa81f29f41c08a64938b503c0fc8df7004e5c944e2883d1657150459549c58fca27444e98be92b9220bcada89c52e5e20124e2ca6d155a2afc529857d13895c960fc8711004e5ff424e861f0b9215042f2883d2b6a5ab68778620a81f)) (q (ReplayFast.packedGroup 6 0x2cc06680b92a4a13145328aa515ea2b845258a31058e0f24790809f15da154c39d8ebf14f93c8657a8ab72b5615f47905305819a02e4880c4c515dd02ce06680b92a4a1314193855314fa29945778aa515ea2b8456a83b922021c3c9bc8a93156e562cad584670ab215f44fb89fb12ca25244b889950b3a12cc7ec86af00b2004403c80b302ce0384509510195c22bd406680b9098a2bbc532855314fa54945189305128e562c576967f0e764402a92c8551c715406066870f162d505697b95b8a6f3033438780b930d21fbc71c532584ba0b6a982c0cd064e02e426287152b7e5ff430f81a908b2627a981c8553135372e39d8ebe8aa7215c62b44c590a652a205cc4c5019a02e4379983715aa3d94579855315de1c145188dcb14ca1b3c576873d1c8a292cc6397b714f9391638283272c0d131698180b90aa6372c0668a6515e6131456a8e450e1e57f4b1a93eea607154c05c8dcb019a299457984c515aa62d4722caef15c21d3438a8a310bde5cd453e950125f61e0c4f7883d11160ec4a5697fb1425372e6e580cd01721bccc1b8ad51eb2154c5798af515de3914576967f0e7a365c84fcf85156d39163678dcb8aa602e406684c51b962b52262c5eb306e131483c806b0a3657ccb4a4dcb95e6154c5778ae10e9a2bd405c80cd1b961c3cc5b8a9315da59fc2ac9817213d372e2a980cd01721c54c5485ef16e31ddc7c740b9817203345798a650aa62bbc5b887051462372c8b58849106a1e0c3678aed279a1cf4af1950114fa0ce45c198649b9703345b8870514623d6405c8af30aa62bbc56a972f0ab2372c576873d1b3e42a44f587831b6220d46ed884b14f9372e3678b71819a02e45798a650aa62bbc5708b710e9a2adc722870f067a2a4c981916b10922e2c5099875106a0a341d88ab72a4a1e84525803f058e020c1f28a7d25f60c346e55303954a2bccb97937c9c8b2bcc2a98aef15c21d3405c80cd14ca1c545188e45109217d441a8c310f06540453e4e45954a02e45b88ab70afa2bcc2a98aef15c21d340668a652e5e20144f4899f12ca166c02c8e4515da4b5c0d8930327e2292a981c3272c964e42722d72f15e62bbc570874d14ca20144f7888b1462251c525938914fa31ee4258839282a20d205cc55315e62bd45528a6515de03349828aed2cfe1cf49bc96fb0e0a3d64518950114fa455cba18ab7142615f463d80b914960b1c1e49325164d02e67ac870514625d0c5098013154a455c55b857d06721cf49d39235314a628403c95eb00a2188c16e837b17063a4c72284ff0a2227a414d8295229e23144b88167260602e402f88a2adf70334532855315de2bd4579930515da59fc39e8aa515c25bec3878a93302e119c4dd89f51a4e336481b87b7024e0e0c2a78f4510455bee0668a650aa62bbc57a8af3260a2bb4b3f93790e7a1c5451895011d8229f29bccaf30e7a2a9456a972f1a1e42a44f489e31eca15644cf8bb315c22a4c96b8b271a5a1c3c0d88a4b2b7e2ada982c6cf31a25bec5258a650aa603349bc870f260a61dc55b5305954a2b84066855314ca2bccb7d8a4b31a24de43878a9308ce2bbc3a69304a6f32bcc5778ae10e9a1c545188ec126f229f2c68c6cf14ca2bd4b7d8a4b0792154c5798aa515de03345708dc713d2278c4cf8bb32b56027c3878a93319f119c9ad56fb8aa62bcc5528a6515de03343678ae10e9a633c38796fb152629f458ec467163a4beac67c0cd319b1b3c4a358cb95e62a946e389e913c625c45d998c995aa2bd455b95ab1fb24c361d8930cb18f212cc62cc0d107158d63f785a4898b60c4262914f0c420544b1a58c388ce234ac60d2ef0c3e406cc5fc6d72a12003ac5ec28903c962ee0e482deb1735bdc80758b7819a62d638798b3abfa62c636a98afadee2cf2c56c839106a58349e656c7ad8e2baac54c5530e2a62a4035847b08e61e0412f825d3157361459e58a98aa6033438a98a78bde1692c52c327246a628405358a388b2187aa92c839106a4f543d09524b14300e41ef984f83c243d2c1bc5eb0b495a0629a85110ae956fe193984e96e303342a995bf0e1e61a43f7883927de20d4b4093d316e156fe06685530e2a178cbfe85c90c3e127424d93c310961fc4c4f86d7306e56fac4fd603132d5ee62338a9a813f1c5406685e30b92126c24e97fd128e1b5c30f809f03c6580c39887352f720fdc14782c5313b095412b82e0b13717d461c5875819a45ac42498751069574e23395d2adf71b5c36a800f2df6568ca8d81c500d200c2b7dc4ef0c3d42a685488049d8317d48aa49b3909632d2487c1b100b20b7a2a9c0cd0e121bf438580210aa632045328a3115ea243c76098992b16251c52589b32c620f241638a13264b27dc1888d17921a499a487c0cd0dfa2b843848a93154a119c2a98c8115ea1c2c5188a650042345c42f9877128e292c1e4890f067e17e431086c72ab60604aeb80e6921f29941638ab714260c44041890f24cd345e5798553019a1c2c37e87091a2e2a94066870915262b546408af50dfa2b84233958b156e47ec4b093252df526ce039833f0be626cac4cc5d930d1624e2fc8f3aaff3062c2fc80e9256a057c21e4c5188ce0b7416d805903623142ae6c1a5001d4c9638586fd128d345e58b8947864e251a58bd7f92c3a18824a3c6d72e8248d436a96028aa7) (ReplayFast.packedGroup 6 0x4ff4c3ac05524f54ff62e693fd0ba539b6b4a80cd22b6215420b809f30ea39b2908c48d242161d619387fd0c42187caf593e105be0b740e386f1225243ac9484eb190223ac48944f51ab6e2aec50b95891ea15a56c3a86210c3e57acb4a83272e820b7c0de98db88b21b62b4ad695162d61d673683270c42187caf584590db260560d482de9cdb03348ad8855028e215c20b98152cfe39b472089f7121a61d472098d993ee2adc4b898d89cdb298452e959714d2280c51d8a670cb639b469658d98afa562cc6bd6d9149561d654e8a731412344c5205815958229bc50e8a871f9e2954163974ba23a344ab7dc5150ef5511e2f185cd302a172298aca7914fe2f8c538515b9c7203325f1c73b2215105e06688531c71051e8ad80cd813e051c06684170bbe245c5f187f70ffa173442f830900f20c9c367974a9853028493d4417882e0ce420b80cd028e027c9498c290fe6172498a93e330d2187c7d7849d0d9e37a298acc29108e511a80bcbf723ce405a614c0cd013e1fdc98a8c29288f5bec20b4c29906a4fbc41c93d30f4630a298ac09f082e03343fb96fb106a20e4bee879f1851105e57980cd028e027c3fc841710c24c54c3a8ed715ea59fcb978ad515de2bb4a238a92a60b071cb6e843104293a3636981c7042a084415781e4882f2bcc56a8a65013e051c06687fd0bce3b5c00f9875154a18f453e8af52dc2284c982983f070205dc18b89ef1462222c20b81c71d1961d6066809f0ffa179c3fc884b30e94c563678146819b027c06693152be7218c5ee531595e62adc0a380cd262a57cc19c8aa50d9e59fc56a857d0c7a34acc6ac9f713ea259446a8be91acb3594a80587b838e5b7268ac5891a2957ce04f80cd067247f457a5315abe603360668af28d8317e4c3d40cd94ca29f40a380cd262a1b0447ac6cf11e95e962fa8c148d834c5404f885f0d8262b4532911b94fa39c400f98d115ea272c88d890d14960b1cbd258d1838e0cf4369821504220ac40f2511b87720e0449589e913ee104c97d882305221ce488d58ad8bf20cfc3ff5315813e45ac42488351ce20a34c56931507e923d657a8aed15de59fc39e88f4b17714ec2a0981b8d92606c31158ad90921b3cc56587b868e1ffa066c0cd15e558d639c87b6819b051c552972f15aa29f455b983f13d227b44b289951a7e0164c688a93019a2bbc2ac86b102ee284c19f98bb05ba61ec1d740cdac6a0332c68d72f14fa60fc4f4890d156e29940a398d11496344c50998d3867e418ac68c32720c661d2c64c13702aa064ac52ca0507662802b7fc34720c558d6423883916de1e746fc884710722dbc3cf8e0b07e94c564238e0b107140268048b1d9846344a0a3c14715e51b062fa98a4828f58d404f86c117c629940a38ae0922f177c2e6889f10924f0a0a3c6c12c6a61dc36096350bbe173444f85b12dfe1a7c04f860909362bbc53e874d25f6278c5d98917316e212457a81470142003c47a86d72cfd051e57a96e115de5df4aa190a71822051a360d635163a1b027abc8630bf23d5a58ec863013e2f72360cae114ca2a94b7f86c115de29f4549874d163939c619387f88d835bfcb1a809f0bea63245778a7d262a1d3497d89ef111617d4525938914620d1c3ff861f0c42332caad85f5003639c436084d8b19358d42fa96ff013e2bbc53e8ab714261d341c0880713d2278c4868bb31a26292c61c884915ea36acb3f8bbd128d344e163830d1a25631e42487f6b153332c26784550a7a1292b7fd6ff067258d442f809f315262de2ef87f6b16b054c0c658a9adfe0c9c53296ff154a0c2453e8a4b156e0ecc163857d223a2d4c19f8a12b14b217c2b886c2b1370aec1098215034a079414582890fb61afc22056ffac6a027c42f87f8ac6b5bfc19c96352dfe212c04f87f8adff2bccb7f989b064e0cfc5328ad514fa371cc50ca13149627bc44593e8b1372b8456a809f0ffa5bfcc3a85e70bf62a9431e8aef156e4df454958759bf61882b7fcaf32c6a211c41c97dd16de1e7c04f8ddd18521fe4640832714ca2a94570972f15da2adc52587430afa4fc2614c5e3007e056c0af8c290c4d58d6b1a83392df558d656a963515e62a945708dc713d225c44f18bb3013e2bbcb7f87fd0bc65ede9aa8a92adff2bd4c6496feac6b57ccb1a96fb86125cbc19f9304ad2b178c87785ccacfb119c6935635ac6a2b52b1bc2c7123a242c3d340cdae5e0332b1ad5f315e62bd4b9796e1307e278c5d98c452c6a2ada6fdd5eb05ba0b7ca098dfaac6b027c3fe85e70bc62c5c31095eb05be0b74ba081c52c6d57ce04f8b96abd7014c0968076ab7f0d1c3fe55018fbe4de65af82dca60b29945798af515aa29f4b708a13307e479c80440cd94ca2bcc57a958b01734fdc53e409f819a02e404f8ded0fde16a431085a5025a01ac5979748813f02e4066809f22b720fc71c50b98fea134204fc0cd0172027c85c8855102e204cc3d8bf0a17302e4066809f19821bf43828e450d9e2bbc57a92ed14622b5453e8f65053e59f2663c817198e44a275fc965129225c44ca859d1d7e12ca790c5fb1e7502ce85c8598813f02e4066952501664c1404f870f067a54045328aa515ea2b8456a8a4b15262adcac583c908ce15642be8c4513ee27ec4b2894912e226542ce84b32db23afe7ec86af00b200448ad409fa60a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36a4369994d0da21ff42ff994708fa15b40e392911dc658f2ca6d29f25420b740e4994babd65f0aca4caa515ea650c3f18da9067e1b3cc54993d15aa15f45258a7d15e65cbcc6a8c7eb1531bf43f18da9064e1b4c3fe86d1315217fcca381c703921bc400e9235245249ecbe18b5b253e3b8c2b684d2b28f4a84ca2c76b08fa37fac54c3270da61b44c5486d3240a592aca1c6cf0fc636a4c9e994297f70a7c5fd4fe39fc61fe2ca1caf315de2bd4b3f8ad5154a34ac31e97ab13e9650619f993fa53e4a8416e81c900de00c2b35d66b0df564f6c9d839b0da64dd45f88101221d64ee3b19374b27364748fb991b007d64de88c8236b26b0eec14b8418b267156493287bab2631cf43678ad6b25f1a341f78838b25b190c3209264b2571ee46dd841ab25305cc35553fd8e1e4ff2c93c29d0ea23472c92c3e92c49648e14b87b8b2432cb4c8fcb67323600fcc8ecb3f021246f2c8dc10703ee00e434697b32c79645e2fd95bf8e1e56fabd9c4f72f654a164299284a7b30c049ec8306a8cf5dc442397dd28ce645ac8cd81713e9645e42397712b43568441c59158bea1c0c3ff5913888609fc21e521b819a19e433a921b0cee193c5528ab715ea15f47a0521b8672218c8638ffd05fe1adc90d803eb1c32e0c221511b9d4e571247aca65019a19dcc70991114fa2bcc47a991114fa033433b8af50c9e2bcc9fc87390cf219d401f885f0dfa32a4c56911ab2232154663590b8bea25d2c70ca7d31c2642c57958e1954a2b84066867715ea2adc2be86790cea00fc32793f90e721d343a18aef15da217c3cd98e1128e3d02c85c855102e44a45b48e11019a19e4c784da99b522bc2791c2c71e4563fe0e386d331970854108827d03c923060bb830d1a26230491c58c38daa4f2aab7d4f30602409436a989ea643152c3584ff582ee05d40304da99b5203343278ad5154a2adc532857d0aa62bccab78af51e823fd4c658aef0d9e2bb4bb4967f26413fd62a98af3154a0ce455b857d10c23fd49558ba515c21c245498c5108ce0dec693894715d93d065328a4b1e8258c2ab7cab70d161a34425803f2ade63ac1f18a4b15de20dc16387a32f261b9aab7c84b07c243d4c7f803ea8a7148ca2953b3907e38426d4c0cd0c9e2b545528ab714ca29f42be93b30d2e2bd4710904b13ee27d44b88fd900f22fe46d453b3b2222bbc55b8aa515aa29f453280cd0c9e1a2c346803f31860c9c1f894f3204a43d4518828b053e20dc41f972b15e60e04ab789e913da27bc4b28995111634fc6bb897300b22a4c50993b3132d630e55b857d14960b1cbcc990b14262bcc41f8e11198e32345768ae10bf61cecc618a92b22329f45328ab7154a2b54066864f098a642c579590f87e253ca73dc33d1cf564365088a492f33355c6b68d12aadf0e04ab78bf72f321d3436794ca9acb2efc5f48d651239642e31e857d17ee27a44f6896512e223544ca91fb1a7e416c16782cd24da1aac4398177115a0182c84cbf7320f05dc7fd590587e263a2ab7d2fb2ade2012c81c1e13203071c97558ff851620dac7ed2a51a0e138ac7dc3430e1e1ffac7cc0ff026d63de35e92b4a23f17d488f58f58bea15c4918801d256132a642f87090ae232a2c70c2b131c138663ed8e190fa963ce5768d2d15dd4f3e1f193ceb1e318946b59258a3630d142fd91b0b1df1c245d258ed943a355c52a58eb87c663a6423879f106d639e1a38e50a5531c3c95458e58e1217ec6ee58e38a3215dac70c70b0fa963662fb81810d8d3aee2fb85711d754a262bf9288a6431cf49905295a1064a52a7cc0a329f14b76a7992dca51b0c64946442b90aa10aa9d6c009275951561d19454accf1b54b3354cd8afe5332957c399255d257e42e895ea7f74fec2d2472f8e5e00c2a2ec81d28b93d8e2be8f629c4717ec711530586424c12215c5eb08555e461eb9790ad3700e4b4d53f390c24fca7a7c6bd1e9d5e561eb9794aee700bcbb954cf864a533a6a6c6291a996306343861ea2770d2c89d4649864a1922b2dc6832cb502de15a80b6acdb1754b36566f82c659ba892c25f22495546194955098af10a462b4cc390a2330a770c34b1dc125b6427896cb04f19dc47b561b8a02609a92ec321195d4656280919488a3114492e552586824f028add36903b60fc4a7b4ebf8cba39b60b786aa882f196c9d1414796c637e490040cd819a39b404f84172a4a1b3c0a38ebf31822c5a75fc5e30ffa187c94993e1199613620a3c0cd1cda50d420b915b31c21b3c5778a65154a2b5455b96e12b162a4c57081470ab215f4ad58467067e27dc75f89fa828f03347369435028e456cb0d98d8b1c339b420b809f0d9e4ff40668e6d22b6051ca1a961b14ca636677095ab31b22a92b0dc0cd1cda0c9c310861f2bd613bc89482dca2b7051c57a4e6d813e39b48ad929d867e320a8adce6d019a456c42a8417028e027cb0d83330ffa17ec57a967f253a637e5708aa531bb2b545f1caef15da2f8c549529d8da64a74c54c1c7246a5a56049927aac37051c066915b10aa215c20b8af52cfe29945528ad514fa2adc57796e12b162bb45258e410afa0b1c4fb89f513f625c448389951fb216e4922926d0112021c31080ed06be0d941be821d043e2264451849310f54a7630f961b0df61dcc94e53fd8bf6187c9f098a89cdb5a5473686210c3e) (ReplayFast.packedGroup 6 0x5134570995595ea59fca2e98df93f236c453e8be315d9513657a967f177a1c3cc6f4fe3ad5a1732162cb6b0f4a1a5c7f182c52ac20c9ca26595189aa114c9e4544d87ce0bfc14192a6a2232b5c57b8a95142a4d1451942c58b92115c00781ad035e61a424e967720720dc412b82c49fc764f45b583310ffa1c3c271c4e3154923ee1f393dc85ef2a94c9e82f7067e0e6c47d995505b52f8e5778a3116fb1cec6aa48fb87362732271cad515c22bd4b3f8be285ef2dacc9e834b0d2e18241a38c830e1e3f8c57a967f262a0e6c4e695e52156003c781806f038a111403c9947289a4dd427f864f0e725174ca889f713ea27e448689a71b623f343918a4b077e2bbc3dc87b7053a1484271895511f644445be81a305ed4c56540931514f5656e5248a4d0e76293aca8d67f28ba27d44fc9943934e36c43908fccb26335dc5494bfb949a28f45278bfb143d64be22a861eb1df43bc3134b6b8d2e1b5c36786d50e5e003ca4c810913622fd43449677007e46fc11892d9253e0e5c2778b6b0e6d5e6e57a864f2f3563b658b86969b27364cbbe58db8502084abcdcd0f2eff5dfc4f14ca38136328a7f2d79b1fc95e767f283332f373dd43429676ae9b1c3c3fb4b45968a204aa00c3310daa1b5c00789c1021202841f48bf5228730f41814fe38bce3f9404d868525d2173a34bc697156d2d1e220843b0266063a34bc6970fc636a47f194011daa0e3c5a383db1da260bc1b84b478d2e0ce43f18da9071e0b7402c94010ee221845528ad515ea2bccb97958b1a7e2d1c5df83b1131e450c21e572d90c263baa00c69706721f8c6d4838f05ba01647f1855318972a9456a8ae115de2bccb97874d1a7e312c68753c790963a2a927c8571d153f8e34b938d0d2e0ce43f18da9071e0b7476a81c91cba650c425973507b65e6c06a8fe2968f18f432d8825168e34fa8d3c34520c51a5e34b8ab68dcf071c8554697954a1a5c3f18da928ce1b9a5a8d92f007d1b9e8d38697098a63b45a88697098a15f419386e69da3211c7094b5194fa2b8457a8aed14962bccb97958b0e865002373cad515ea2bccb978d6512de27d47ec930d18891a5e55293c731da469c3f18da90d2e3b44ae4857d16a22bbcba6819715aa29f45708aed149628c4579972f2e5a514423086e713d627b41658db1132a21ec6aa8ebf0f12493aba6cb510afa4f1cc7691a70fc636a434b8ed12b925e7419f98db15aa29f45708a4b15e65d341c3838908d2118444a86e705960b2443958db95aa29f45768a3115e65cbc5098d9f053e62a68f38972840f29fcc4a8206af3b4f1cc7691a70fc636a434b8ed12b92265c02c98a906f60b6cc98982f06e25f845b34b518fc636a434b8327272e06b43f18da90d2e0fac5fc8079064e4e5c9e391a71da2265c0f080590516536c327972b16a14f1e34b87e31b520cf455293c72f3a5f9e1f59368a78f63b48d38697278e5e7656a87e31b5263b48d386971da25724570972b15de15f453e8aed14962bccba68ce108ce11844f489ed13de1b9c5498971132a222c16582c9182a17ecb6c8ebf10f6284c32c88a5061a05dcc9a569f86d6636c31253fd859621ea9e3c7e31b520faca7993c7046e093cbf353c78fc636a41f58bf91da257241bc955f2d3e48a434594db0f064ff45778ae11526442c56a4ed1873620fc40b4697b1da469c34b8ad5154a4f1c57a95c92cfe196c41089f513f22fa46d88d0f150a5e74580469795ea469c34b87e31b520e6c56a98ed15c200249ba87391c7a5ca40d881a7254e0ec46978ed08d2f63b48d387e31b521a5cae48ad510da2a949e3995b15e618f440289e317666542cadc327246a265c9bd92eb245260bccacc2d906ed4f1e43693c6b2a32bd432d977c8d2f63b48d387e31b520e6c6b5869732a13b4632d99528d2f63b48d386d90fc636a41cd90ab036207149ba97d30e721a5c7688af5254e0ec4ad6899b32af1b845705951b2a20404b949955839609749ba5953acfe20a2ca8d7c306ee00bc015982f2f4d63b63f18da931da1b5ca3387e31b52403c4d886970fc636a480796251362058c6e492be936304244d892910c4d653e63c98d6969f15f45a758edb1da1f8cc908da8b1db469c3f18da90daa1b5c3978ad510da003c5528109278e251c9bd8af3326218f4c76994f13620dcc34b8ead07f9653e084929f05aa13bc02b8eed0c4d63b62be82df254201642778d3f0c4e25843278bb318f25df4c765931b05e072c12d92d8a78f2a9456a8e7b15e64f1c570472f87361cbc2cb800ea52313bc94f4b6b96d61e02397d3750eca1cba8d3c7e31b524a44a3391a6adaf1a34b1e51a78fc636a4c9e86cf234e1b44369994f154a49ecca8927b05be0b6c02c806506f662a45ad864f15e65984b6b993115b15b5e2be863d1a7e258463c96d6b29f653c5525951867e653401792bf16b614fc27d594f8da61f8c6d486cf327a49ec0e487e31b5204245ad97c30c9e0dec16c805700f23ea44b78be915e65cbc4045949805a6522c54d8a915a96526015877ca34f1f8c6d492910d9e0c9c1f5939717f21b44369927b2c060424bb991a706f162a66948af2a5231f8c6d486cf328662a4ca492910da649ec084994d22321db40e48397285259ccb12594d96b6042477697c305aa015aca3d29f00620404be15291b2921b3cca186fd0fc6)) (q (ReplayFast.packedGroup 6 0x110282bcb030e9a2baa803c6cf058a50d482b8431019a193c56a8aa515e618f46e389e313da2ecc4ca9631200d511e00f91c0a0af0b1434b8431019a1a24342832d09c53c0e01f8b4785660f745a344e3807e0f744e09025201d10c634b84310d121a143278f0329325f6482b82c52982138c8d3caa515aa5724579863d15ea40e6ba9880489c7178c76b86d3234e1c0c27187f7021200fc2168fba88631a5c78185e32932415c1628fe30b9217341a291b10132127424d92e7007e1e9400783d7045e0dc43fd8431035a40e2781d0570d2e0b14bc197d92932511c327955510c23a2434497e51ad602943428af331da078cab083d7056663441478e191ad65a7c78187f52f2163461eb8783050e63441bd968906e963b601f83d7056608bc0d6828f06e21e0c1bd98d195ea651441057e5858a5f64a4c94470c9e4e34aaacaf52aaa5da2b4bcaf306e20decb3ecaa515c22bb4b3e8a92a9331a5c16296972932178c2e4849b30595f6692782c4af070b1434b8343249e39747278e530b8a5a5ea238697058a526634486850dae5262729c34310c2394aa4cc03f07ae5264807561d83ca084aa23c697162e415e16283d52c3a493c19686971eea007417f89c124f606b400781e10daa114c22b827d05060dc41bc837b1cb2110443085c515aa2a942f1944709a2193c2a58af32c3e18f482b561d8d2e0b141968c4901460f544e0969711f64da401f9569801e4a16278861ea287026c19991431ee93f96158864983ba084a17bcd7513e50b1632482c5098a0bdc066864f15ea27cca3589f49b4b5f645794649858a131434b82f7019a1a24342864f064e3f94942961d0c924e440d898dd0b861ff4384978313ee27d44cf8be92ad23694bf246498bce1922b0ec3270dfa1b4c3fe85c324694a1634b82c505ee03343428689319a3f963858bbd0b8663b217bc2c505ee1c2434b85e3250a1ff47f29293067e6344ca8849d0936516c7f18d6b15e61b643278689007e06a4c92837b253e15b47d7845b2c3a2bf46938aeab28b3214a005925ae5204047dd545b8dae003c08489b10d12516c01f805731df0b547dd58d1867e178c36986d11fc6003c3428689021200fc7dd929f05a665127ddcfbb06ed5e762e6809524f53f9634b82f70bc60b143848c6085ef2bd416292851fca1a5c17b8e6315e65e7434b8e63162d61863ee87d305020af2bcec64f2efa27ec4ca8a7d15aa2a9431e93ad93c21aaa948d2910e6d3f9634b82f7058a4a142f3833f0ffa1bf4c3086d70daa48144cb4e63af3a0c9c9d693910352003c3689741305e57accac4bf5814600fa17bc697058a1c2c17b85e31779138e00780a51cc50bde57a82c50e164a14271869705ee0cf4c938bf51ad6387c0e281bd328e1b64016845908ae01dc16e837b15e63f94327961daefe5006404880730b61d0ca654fe5ac3a189a5fac01f0dae1b540079499021226c45fa8689187a00fc158821285ef138c16286971fca0cc438594010ffa35ac17b96970ba64bac0e281bd28955a5e19888fb2ac13f961988fe489c71a5ccae84e29c4b00a449e846c89c71a5c162870b324e138c00f98d0987f17242e6901b31dd138e19888fb0da21b4c007992513810b1657a8c3f1c4a138c16280cd0c9e58c44fe888b2d2e2bbacb0c4d709aa145c2bb569795aa29f4b708a31295a284a712caf52d2e1a5c2f38c3f09c60b14066864f067e1ff4577963113fa222c4fb890d14fa5b845188a4b14ca0c2c14f8f53083201e40b38e24ad2f2bd461f86972d2e657e38a929cad2f138c1628c3f019a193cb188a9313f236c40108ee90d2e179c1fb8689191a0cfc43687fd0de61b4c3678aef0f4a59fc56a85590f6e1eec39c8291103256e41d683ab0a3a0644b4b80eb2c0603a261fc697187e65762f18c14adeb0bc47a996f4b27b1c3cc93c347190563fe4fa8be91b8f371c579579b94e628241868a40a3831c1419e98fe987f2b5416291c1019a138c3278af514fa58c45778a93142605dc2ac8c3ea3830b1406684e30c9e1a5c2f383471da64702a76cad315b22a3c8518ad6a383079c57a8ad514fa2a94570963115de2a4c4fb89f913f6119c2ac89491b62265435784b31f2e649c8e044e38d2e138cbcd85e3327a0c9c9c88b6b275a5d040d494ecb27b178c324579b8d2e0b1406686890d0a5e6c2e198ddb1ba2e42bcdc4e3064e2dacaedc7150ff92dae1938e450ff9138e34b84e30bc644b2271c33116d61a5c16280cd0d121a14aed85e70b86007cbcd870509c563b65e298dd987a2fe2bcdc03f03ba4f1418255db86622dac76984e2a9631164312512d866239325b5c6cf128e1a5c16280cd2ac2077436b8bc50daa57d2162c69716d60b1489685e315ea1714a5898ed0c9e5df4aaac9fb132a2b545528aef15e618f4c9854b18d2e0b1443686d10da6003c050944d064e48d2a26c3311ca144b6162886d16d61a5ca26912d2b922b5455294b115e65e6c2e6937b2d5952c65b582c5225a1714436974ca25b51345b582c510da1a5c3fb87fb0e060c2457a94b10c9e51744fe888b15aa292c53e83bf0da6323450986d10dd655540bb9603225952c634b87f70e0661a2a26c2c510da30e22e2caa52bb62b84b3f98dc858b2dac34b993d1ad60b142f184e285ef171422b94b11a8d0b165b5993d0d2e0bdc1628fe30c9e) (ReplayFast.packedGroup 6 0x17022cbc4311e761b3c4d89851253e1e040158597198126c636b86d5001e04244d886750cf200fc8df828525223eea803c6eb2462401ca25837b07364a7c5258af330a227244f18bb316d22bd2803c6eb03b21b3c80345c1956e2a9453e8a310afa0e1c8af85c1226a2262803c43131a6642c93d800902124464ca646eba46210c40ec85f526060c9c34b8975200e0ec41f396770cea15944a387a50dd64bdc57a83272fe227d45f489c906f60b6c16e96250d8a573487f80c317214bde5848ae916022a1451b8dcb15f5401e21881d90bea0c9c3fe897526060bfc180944b253e0e5c2b5933125d60b7c04980c3229e19d401f96a7200e11c427587770a3948c621897a503b13d5e275851c994f215457946eb8aca1264be296788d7329d451e8ced14090e6692d821483b310c447a84310d72217c0ec8ed5071e0ce416e8ca707aa48c4375801f2bd60ddcc17870b07311bae7ab86eb0e160082918c85f0672329c1ea83d9071e3b5497b81c324370724af586cf2f85329e1c78b29087a062caf54c4f8ad219d43ed84270d912c5e10b828e8f932c5c01f439990be0d0cc4d923083b31ae421894850732313c0ec879b050e0a34b4b41d988621ae442f839903b2313c131948524360ec413f82852932329c2b787c9253e509c11d967303622bcc57a8ae115262a945c6899b13462d545d9896913d6209455b8a7d182215f43379319262e228a653c6b908625214627839903b2217c653921b2a1e1ce4aaa864f15ea2b845498aa508ce560c4fb977caaab55547dd86c30d9217e4c0e5555a53e0da428a8622a9333a3c3ea929f284e4b640158cc0a437512c1bd90072435512e1b9837102020424c179728a43759f45794e6b9cd62092803c23106f2042459f4c55a4520de2627c4310d72315462785690d2e00fa627c85f189d330612e97a6994f10c4c498947064e4e440d49006989f512c2fc86c28d83095c1bb46b3857a093412b837083b31ae4218885f0e161b0400f81d90cea19e401f82b1067a1ffc10986b305161f6a0ecc4310d72217c38586c1003e313c158833d042608540ec81c52f99313e21886b910be1c2c3608c4f007e15a4a254c4f8d2e10c21ccc4310d72217c37e8cc1073219d433c921b007e329c8df827f050a313c3ea876d284d329ea4c81012bd61de4bb980310ade329c627549986e60de494f827b189d486e218921b0d710e6635c843110be0e642b4921b28971b24c0e8620873310c435c903d243600fc42f8b5b073264940e197d48b7b2d6c117822728950e6694f83990ade16f290dc6fd10be62b2660c6b90dfa10c442f8e708d7310c435c88f5a43623d235cc431198219d433c86b910c65e5401f5335868658b297bcf57068a062c2fc92b50e0a0082375c863068a5fe235cccc10c9e1bac99a86b915ea55545528a4b15e62adca2e857d13ee27d44b88d5715da284c19f982515c139162fc91530e2a1fda35cccc10c9e1bac99a84311e762a9457a8ab70afa292cbbe89f712e2355c509833f0bf219e436a8487191a1ae435e87fd256a1c5410290ab25420dec97b87391c894cd63758cc10c9e526457a955515e65da44fb89f5064e267c5f4933515d95556218885529830e6c40b54998862330433a86d52cee372436b95e09e7721545a24e45afde5df2375ccc10c9e3cec37586cf154a2bd4bb489f712e22adc2be98d68dd71bac7228e708dd710c466094991e761ad419393910dd61ff2a4cc331289a1ad47694f3b8862330433c85f9068e008479d8c8d067e63da8d3c85529193cee2fc8f3b06661af4b4a80e8998310c4bdf8cc110c6469c9e1c71517b9469e2188cc12f7e469cc1983431daa0e3c0e282dd037a652a8d3c8631eae17e48a98714a2872ecc71b5045abd60b72805c1c92f4d330621884e32f7e2a9466098332b922bd497697f113ee2a4c57084672b053306c19843109c65efc57a967f15e640f466083b107ce208c19389f517d227241bd89cd0c3e5f1436c4cc1b0665efc6b598a3001e06bc0d68379060e330417f4f039aaa28c2660c3332451323e8fa841496d329f4b3f8c8e962f2c5c0838b5b03ee003a58bc03900765eca1a3c3471da51a5e083904489c7215440b88131d160e7ca47851916d21b2436197510bf20632218c697058a1a1c066914b0862178cb3285cd093a126c9e1883f108e4f8c271803f07da647472d8b5b0f064ef400786d327be572458b80a5327a2b8453e8aef14622bcc5768d55302e26ea58bc5e3228644b49cb801d0fe23eba2e2c3db107110c634b82c50d0e10c458b44e380762d741f7991b2a8910c634b82c50d0e0334a6d903d288a1a1c1f5883929b64ef497493970fe65992162c6970862033432782c509c61714a608cc1234e154c1624cc1858a1a5c80585c589c610c4066864f058a17143b88cc11e062bcc57a972f15c22bb4b188c8519c1401e4cb8d6b29dd3c0e16285c50d2e21847448431019a1a24342832d1e053306162938d0b8b138c34b8431019a1a241628cc10b8a215c9d083a7902e0e9cb7d98f0998310c427180cd0c9e0b14660955489c71a5c21880cd0d121a1432782c5286a401ca60900b0672138c57a98ff2c61402e19c8ed6a00f0b1434b8431019a1a2434286cf200e21847298e8906721b5c01f86d5132e1e6c159800f00d23a9c777900b050a))) (q (q (ReplayFast.packedGroup 6 0x49a66ed8a3098e317cc1a3491192221b4cbd086d12dae49ec0558c70969730c453e8b4b12221f2c423883f109230c4c9097a12b9217bc94889cb15de284c56a8a4b15c228c40bb829f221a24a44dd96cf326a33bc88487bd224f0e1c77f510d933a44325a5cc31169629f27f9c627175f1b54aef4b4baf4224443e588471862007c5a58baf323a1b5c0f2833d29ee1fbc5ce85a4975f2d2c3e58847107e2124ae48a1315de2b545768ab715262b840bb8baf067a60925d7c559131e26ec7f986af0d62347432e992c96972444c9087cb108e2bbc4e5883f109257245098a3115aa2adc5498a4b02ee0a7c00980831a3a2ebc05f4911af4224445a585d91fc52d2e3e5883f15e62d2c94887cb108e20fc6189126969730c453e87cb1092211c00f891118622d2c934883d013e0cf494580392a8a53dc36b81e4a51720f404f9445007e4ef4c6d5269813e0cf4705960d07ea30f49e24911af4224428b5c5f313132624b625153ac42003a488cc310f96212441f88470c9e1a1c94586cf122127969f4892b121a344c55b491194fa164430489e514da2b745298a1b157e05dc6899799118224442c489950d5640a4835864d00c622d44c149e5a2a6299493489e4a2a745ac9f6874d15a6284455a9153149127965598a4714c2283c689838113ca242a5a5cb4b22d54a2e3e58849108e1a1c618883f2516449c9489446a51757245798a7d25162b52948c5ef18294a2e5329269b1424bea8b5ca17149e2b6455d8a6922a72c749f4512795e629f45778b4b942628c455b8a6514962c749c447cb8f96449c9ea8b4b251620e25a5d3d507e62d2c5a0883496970fcc5a551278f96449cc9c91532cde20d28a9c7a116cd449e3e596c90f961b5c89385ef0b4a16a422995f6a24f1f2c36787cb224e57f460651278dae30c4346883307ea0a14c5c9009a0f24ae439b47cbaae61f2a5b8c5f322a52d4619e984c8f971f2c5a887cb007e1a3441c960f18191f2e6188b710f9652bc704879f31d209fc8048e18a2232b4c5088a4914c6230455a500990b21bf46b58b9d0b4a16b4b5a87f508b2003c27d941313992e7695c806a96e360dc33b95ee8f9700e43e58835106e608c1f68c3d16e217cc2d497490b492dc61d883ed07e209fc5b8927b173a17bc9fd87f6973b49ec618864f22222b845778ad514fa284c518934515252dc66f68c311ad62e745798a65288e2b5455b8a7d1426292c4e590088f971f2c2f98b71224e16925b8c5f30fee454c8b58fb116e145ae38a8eef8de616923e5c0390f060a349de828722d6305c41c8687186249a4777920700721e0c14693bd05020a1c8b58c1724f61ddc61888390d0e49a4777857922220dc41bc861d1a821f2c94f5111a4f6007c01c833d041606a400797a329613bbe972801d24f61ddc77785ef1f1e6582777c5790c9e3bbc579927b06e20de43bb8ae106f64a7c30e851d08b6349c888516b98b645aa903c5ef2e99464e0588a12a2d735ac5ce801f22d651348e0516b986237b487a8eef94ca2bcc5778a7d0702272c576873d142628c456a8a7d053e05dcc954c31909655cc618919322d64bdc948937f109600fc1f193cf106e35ac1408eee973b1c0c5ce4eef97ba1bcca2593349863212cab9916b25ee4a449bf884b007e3bbc903800f0da64f0c2f78c30a40f212c9bf929125ee00fc1f18837050245ac77793f2a327212c9e383a8a2d717ac33b916b2326481a99ac5ad0de61ddc0354eef8686212c1f19335055e20e422081331ddd4fce9f98bdd0e2a1bcc2d6944b8b4a49343fa9528a7e711ccc5352f7a522212cbee98eb007d4b661f0832d06014a46425868d24fd48c642a87f6a44b53bc4cb46b98d7229ca8d8c1072ba144468888a7ea34f132c0c8514b95425b44554513590c22e9287fc3fd1f65431e01c8fb2a017093411b5007950a0efc5294fd78f0a2dda7d9d93706f12e2e5c58aa897f74b5c5fd4f3b9f662baa722c7851c89398e11583769c8b1c84bff88229983119c5454bfb9f722a525c5c785154d23d67eb8ade910b4c5453941d995462ad4575957920a503360ec84310cee03348b58849110a17d43bec77d16cd221621881d90cee0334a33843103b219dc06688f5109245ac8a58e451715203eae4880f110a2b825c5c677106a0fbcc5d8b6693630cfc5c548f58862076433b80cd22d6212441a8b670a821e06313810924f5165e01f84e3866223ea0ecc43103b219cc2ef84e310c63a248638fe289c710c40ec8673019a177c2e6889f09c61e0422b8597182a398c47a8a4b15e660b457a8ae12cfe2da4c8c8aec91eb4b9c93d45978b2e10c23c0c6730bbe5164c3445978ce661da0ecc43111ea10c40ec85970f0246c438498f50cea4fca3c0c4310b2e218c0ec85f531f63b541c783392f2a53a4c8a844305ba60bc0c595eb06ed1df62b286c28dd709ec1b845c190c648922cbc43103b217d42cb885f184d165e91886eb200e0ec42cb85c115ea1a5e570967f31be5fc22e0c6eb200e165c0ec8431234e1e04ca485c1253e1df4805825325b1170621881d924621bac80385970f021ce48d38af515e61c0c1d885f509fe15ac23e85150d2e133c1fe848d007a129430f84450c9e17023c0c7030da649ecc69990b021265341cb81c91f7659aa2e0d7f113ee27d4486897117f62fa47358805024e) (ReplayFast.packedGroup 6 0x19345784c4fa106479ca0e49b780e657949c29413038e1212326c7cb0c9a19dc033868b0d1a21c41c5898395de299401f811b27aa292a326c8010cee1f2c343868d0d16193c033871b0b22207430497cb08b61932376c3250601193653e8a93156e2b54577803f04c615644ea87e513b2276c6d8894b132a12b481d86af092205bc4408983136e19343ca9060871764745a640678dda019c30f901b2cda019c66b88510dda187c31087cb22da07e44b68d7b189e1e748c5838b20aa409c2b787c501f60f9401883a1087d313e428861f30ce20ec6278de89af721446bd516d80ce1bb466b88510c3e27148b69027231620d266bc7cb15e21bb4033861f11ee335cb8d9461109a55542b48de9318951865768af314ca29f45778a1307021cf418d8eae99af2a4c57686ed00ce23dcac1971b15e6187c34f85910c1251841cb8cd729b650fcc374cd7949652d4ae389d313b2276c5f48db1119229f411d8ab715de284c39e8cd71d26020c0938fff0aaa1ef49458411038a5c4405d54618dda019c47b95832e362bcc31092290202041c084861f0d3e164430497d32eca00c42d684ff09ce0164a3394db07d65182a33ca4b296a571c4e989db17d22324a338e931d5e202455d8a170e963ffc0909238a8cf0deca3355838c42041c30f884d2aaa15bc2b484fb2f8a0fb4bd85555909a1884acf86c90bda6072a3bc83b0f3a4e72a23c61f0c420404ac083eb254d477643893ee99730adc0e2821488430c6c50942c395da338457040678dda187c310901b2aaa0b0c03398690ba6176c02a8159007e43bc8ee95832fc1019e3e582c303f21bb4310861f2bde019c4278cb52ab6511cba48de92d5232e42d484210576109c302802101c1019eaf787cb0dda187c033974920f237a42d486052bda5834378964a80cf57bc3768c0d0f960b0c42c95ef00ce1bb430f84db107a1e0ca3b55ef8dda187ca2390790da6588a161d5550dda187c80d8621058661a42e985db00aa056401f90ef2fc21504ac1d4db0da641e481342c3aaaa1bb4310861f0f96560c16195ef2e92144c2d486052c1f2e0cad755ef8dda187c31095552b060b0caf0d0272a8a5746606883c85870f6c5ad8101020e5f14007803f09ce0b0aac1d5550dda187c3e5958310e25744a23918b2d52583cada83f4aba3560c3e595550dda187c3108107007e15046f255838f961bb430f958300ce144c95c95b8ab0741e4be5558186d62db440c55558dda187c80d8621007a00e46f4955507c65604c3485d30bb6396c41c90ef277a0a1c8138e2721f95606376861f007a37a4a23557986f62722aaad5550dda187c01e8de90072409c3cf83ed107955563e5955510e21bb430f803d1bd200e4813957387da20e2aaac03d0dda187c6f48039204e0fb42de92a6a9f31f944ec89db132a36c44e9899d15262bb456a8aef15c2156439d89d520764cd43de86af30821e1ca77c16f24c9465e03982e28ddb1bb43e581f90cee1a34345919728f351e401f51978dda1f2c0fc91970d0e19dca7780672e925534240868d0d1600fc33b868b0ae653e43bc86f9025e0b82a7cc79f0fae0ab401880ff24f5019e03385aca9df465c37688590f961a1c33b97cb08b62bcc5708aed14fa5e7c53251978f96465c57854798f3e213c1598e18a32f512c7d192bf24f61bb442c8609169a0fb43f2919713a5519e93c800ea88f1f2cbe55279807e08bc5b38370823729f408d8af28ddb511ca7794672e9212043788b850cee511ca7794f90f96519c23c954d24f25d242408af10d1a1a2c43880ff007e00c437886ed28f25554b395479807e20dca3c828104c255561bd82df06122bcca94caef2f263abaa7cc7cb0d0e19dca2397cb2a9a120423c86d32b72003c07f8bf0a9df511ca338fa308f24afc93c5467a88e16b434387cb0cee019e2d2860500ce49eaa23d4670d1a1f2ca25845b2a9a511ca5fcd6b24b2620c76d43a9908a0ea2a33c7cb2cde2d34a25845b08a61b64117837106f6519c57997670fca5266bab89d2a8cf59bc5a6944b08a61b6411792a6a8971f2cb8c5447ab922bc49fdc7e527e7274c4ce9580a7d320d41f188709c3757245f489a727d2272470d8b752fd54fa65808afb254a2ba29eec9d3328627629e3ca2f0626292242cc84110b14e6e5238e1714f14cd639d939a9b8b05fc6e250f9b14a280a618c61f09f6188401693ea969705d420a4b1d82ee28424c4c719254924461d98b1d29591f2e48887cb0d0e2dfc4c4952b1bf253e487a498996961f2e48887cb108e21244c485ef208243e499a87f1297e30c459693c5a242658299ac9111312410487c93c30bde1ff42d2806b0e565b128b5d229060d30c6c53898993121b3c6184989922230c43e593c322d61fcc4c4516b986245ac48886d70f964f1499a93c720f218949149234a78f1b54007923500a216b29e2d8b3186145ae488916b27870facc9c4c3192221f2c41f8c3121f24f0c36983270da2003c03682df05ba0724378977b075d4f0e93d8109305143e63e58847122220fc3bb90f90be60ccc7c787fca66b1a2c346883127ba00fa87cc911064e35ac87c81ad001e4cd40ee8b4d31454cd60f0828b23da48d44ef883ca1f30c9c5c890f905fd24463e5883f15e6244434385d92f423f8a5a5c687313124464888b4aa5ef1fcc2d4528b95de)) (q (ReplayFast.packedGroup 6 0x5bdc2d6906700b248a4158879f0f3a54c4606927b09b60d341838459035a1b62158c3512ba20d44a6d85ad00b2019c833977b0c425fec72c861f0f960e2c0fc84a70b220ac42b384e70a7a134c018929f003a5a140f383090e622bc2158c621020e2d94310810700ce419cb7b97fb0c3e0e2c01f91cb05624a7c00e856d21d6134a158c5bd23960ac4bb797bd253d1dfe30f884f231637a42b38cb70fa60ae43bf4921846e43f2256c0670bae3f8a1a8c35100ce12b423f8d6a895b5bdc1a8c68d0d1600fc1a8868b0d1a019c23d8473001e2484ba48fa308fe1a1c1c588590f965534bfd89df1af63b6c92c96c52f0e44bc16e84c3037a5a2c1a443518d1a1a2c01f927b2ef61a3403383cb031e0e2c2d68351109e0acc1f1844105aa10fa1a8c5ad00b2019c1e5868713be1f2c1c588590c123e44b5a84db069a35eca0e434da22212b4ae394b513a627444ed8be9134e2ce446493ff29aa621c3a18d0525f61c9c51e8a75140a0d441a64f9180b20fb47c88301060e0b547f2c28306e13e467c88af915b62b9c5828abd1506294450c94790d46230a7c8d5c7296a274c4ed88c920c135ee1f881df060d1ca6197801b1fc90ea6158977687170e2c33b80670c4217a49f480530b510e2e1d4937327d20e2c7c896328717019c1c5847b27d20ea49b987290f9635ea394c0090e52511a9b9c067071611ec23f83a90f961a1c345868d27d20024036803f0f46511ca3493731dda015c30e80ff00623c2412f825d1b09511e036806730f256e48949373032663e459753e98752019c1c5847316794dde5728ad3142228bcae7897314f533ee56a8a1319f629f26bdc7a311ef4fa441e438b87160ea497798ae87170e2c1d496f70b5a5ad427b8b3d075123061f8952687170e2c1d444ad95b629ac5418a51157a230450c43a980ce0ea433b85e90c42424c47b861f0eee12b46f4806b0076159429e86c30d8a135c428812b031a03442d444ad875260c403343a98f962bc403383a908fe12b423d937708b635ea9bbd74926ed0ea625683a92bc144468888a7a9d9355140ad883c9bcb0d0476444ad87525efc3e58af1075212b4a23806708f611cc3e58de50c3d511e03384ad08f64a7c23983a9094e1f2c2c88621310a4dd430f97fb2eca396412e84fb288e26bca438b0d2a5601640f3873098e70fb463944ad895a1f2c1d4861f0c42041caa1802f072e472cbe28de5b00237928e5c5bd2395550e31081070c3e16b43e58b0b09ce5f345b39279071e21c441c44ad8f960ea403383cb094e1644310988507364dd483385ad288e187c72c94b52df6097402c87ed290e276c0f384ac96e71c845b989c8a8f305dc186923887530ea4033847f2fa10d361a68b52a6ef56e48b6c9af0ef5305e28e929e87530ea43e58af087531a34345803f00ce1a3434583a908e611ec7d186251ad6003c0d4978712434a7c93c43a98d0e1f2c03383a9105a305c3f289d30d1a5dec1e5818f050220cc3c1868b0c1216b4b7b805913be2484b5a84db27c24ddc70d9055066a1102490c92122d951a61f894f3106e581443843a98d1a1a2c01f806707525bdc036845b08f6553407f8031135e35eeae493fa935f56e489494688753019cbfd868d0d161a1c3e589df075226bc1f88c4d10e2518a4d7cd7b0752572434689af2e92553492c946785c251860d8944b9a7a2b824d7c3a90f961a1c03397fb1af616b4b5a93e102364ddc82a83e308b20abc00781af2edd0ea66bd868d075252fcaa643a98f96019c60b88312ff61a346bd83a903261a1c4ef85ad2d6a26bc18381df283b116400749afaff64f8402c84a70b2226bc0f3905526ef1154771523f8a16141435450558e264a3a6bdc68d0d1600fc346868b07da35ec94f927906e2089cca34d7b8f961a1c03397fb20aa57246bd83ed0d1a1a2c304802d08f6063cb7b85ad13be01643f289d313b2276c6d888c922da2ca4626838f0c3a0dc428e827b0a9610e4184833526ee2bdc55c8ae3142a293457d8a332aa61ef4041923ea6ef2bcc3518ae0a2db1f944ed88c913a621c4a3194b520c35354af886a327fd169e2f885a6885b10b421992b4a0ab4dd46bdc3ed0d0e019c25387cb0b221ce43bb8e3d2ff64d7c953839b17fa39649148227050600c418394b528be01643f689db119257c469e89af0362079ca4349afa96a1cc63f689db095b23249bb4067895a1b3c03344ad80ce12b497786212d5612b439889ae99af4bbcb558620935f57f48134731b242019a082c00f0e620414313411b95de299408d8a4a93071d9cbae479590e2260a326c8a1211d12b63e58af10c9a1f2c33b868d0d1612b40fc9478895b19343e586870cee1a34345864f00ce1c6c40e8a93156e2b54577803f13aa1564131991d0fca0ea453289d313b227444ed8c1f15e62fa44838db1129631e44ca8dcd0c82420c84786af135e5f2c22d84ad0922228c3ca813f027a04ec3db85bb10061f7c1af464d8f96193457849b7a0f2121439b851719ad19363f2864d10b22bcc03387cb0d0e19dc345944b07161a3401f8ad514fa35ec327871b0c12274c4e889dd183e2fa44838b391116373436b800f008201b42d48605136e28c418c905514960fc404986eca0ab29f4532838105ca0ecc1638f0b03a2550c120826506b935ee36a806699af09ec3eb464d8f96) (ReplayFast.packedGroup 6 0x15c58b8cfb00ce32dc5528d050d9e3696acc8ce29a0b015c58b8067196e33ec0338cb730a533ee3cf896d31020d6a58bc05707da33ec3cf883c81ff2c5c07f8a7c99f732dcc8e8b4d969a16f2671cad515de2bcc9618aec99af19748c84b11861e2c4265bc0670b6216f45b28da900ae29942be85b1007200f43f2940d149662041f893bd18b7316c97383068f2b1e545904c5b85fe61cc1834c0da06e64ca5b2c3ed16ca0a1c9534b6587da015c41e48c1908238e242cd3e12a6d1e568bb868ba4ca225c1be84128d0f0df444b40578d1a1a2c01f8067019a015a0f5d37d14e1015e0f5991d0d0e019c6d4805730f20f8c3d1864f10b22accb988abf11821e5455d48c19b721b3c55a48598b7a07acc8e868700ce36a402b98790c9e2b54200826315e61f94058c63d13a627444ed8c1f177e31e44ca8dcd1a7e414c7d486a90d56148c0584795909e0acc0fc87d50fb61ce42a58c0c80af29f4033868700ae07acc8e8da916ca019c327868703d664746d480570d161a343ca81f906b616f41f88ad51b4a5cbc4f48d6712ca25c460f8a131a7e3ea43f48859064a53cc02c807929bd187653a9577236a290a1adca7d1b4a03fe8da8a4a80af07ac9a18687156e07ac03386870b7a1b3c36b86d5001e64746d487e513a231e402b83f127aa193c345868d1f5201e418088c10e260c943008193003a630c7748351282a2cbc40880ff00d204da02bca7d00ce1a1c0f5991d1b521f944e88c7913a6241c55b864f0d0e07acc8e8a650f4615f47d480790c9e292cc6b83b3058e019402b80ed0c3a03fc59788190e6e0dec10b835a9773414c55b43a7a5f6296a0f5c067019a2bc40f583e30c9e0e9c3b8879f109e0acc0fc8e8f0faa1f6c39c854b2b820c243f48af317722b52606c7e51773274c4ed8be9132a201c357837b1ef10e9e2de83a7169b2bbc57687e513a62fa456a92c315e52cf682f8a68874f07ac2a6964d108a1a341d388128a9b211474541eb80ce033434380670a9a36a40f58b4c90b329f4698830f0632284c5258729146102c609e80b1205507aea9a81ea8a9b2bc403381eb291215340fc88590fca2cf4552485990b249ea5b2cc9d2aed1536033868703d654d42a68da9169b1f94351d46b13a51536578806703d654d434382630c9e1a8c5598a7515165cc455f87e513a6276c5f4899510121aac1c3816f0a991a8e2de83ed0696019c0f595350d0e07e43d7868d0c9e2d345b287e906121a8c62d927a8d470fb4141827b272e571c5dc86a296cb274c4e889db183e2efc5f48c79132a2bb456a905315e618f48fd8dcd101220143548d3f247e383c3a5945328e52d363f28b3d93a62fa458bcaed15aa2bcca288ae090b31e7c1f6810918b60dcc13d929f0ada1f5c28a92be8f972aac5538aa323322ab2351c0210bfa4ad40c8812b02660dca0f5c067019a2bc434381eb156d0e2eb988d9f157d07ae5768aef0c9e16f41c5857d0fca274463c85bb00f2277444589db132a2764478826307e20c0418388c106120c940e68ad514fa284c518926d1ace05dc040829f03d618ec71596cf0492228a1c5c6870b7a193c3f289d118f2276c4ca89d91b620e2c13186a31496129c3f289db132a274463c89d91b6215f456a8a7d31ae49b43e585510f0e3dac3dd8a310522071c383833b27811f2e2be87e513a231e42dd80870112355c8298b21114a22bc4a18061092a416c65046a38afa414c2dd8a7d15aa292c044926d15263e5c248877f0e82228a1c5c687156e2bb45778ae100ce1a1c3f289d118f2193c5528fa900f2414c24689d30afa0e2c4ce934b19fe06c422d86a3311e0fc418088c1064a1c4c300801d09a91a8e30483ed0d462bcc1f6868b00ce0e6c5fe91d51ad60b6c40c810100ee036c06b98e309a11dfe2ac84911a3a53bc3574731a73629822dec0671549130e1488b16895b5eb4554438ba9f229f21a8c453090d0d36a768aa085632a8469f8ab280cf019c1c582b10cee213494142b186a20d341588b2d0797335c01f435180ce0d441c5834d0c420ac49778797323a00e4aeb8ce30b520f2c07f8b3c86a30ac4c8e8039204e0d363e5838b03f20ac41a68351169911fe15c87d486a30e2c427806719c61e5c15983e306a21f6c92685ad098616a21a6cb4d05621f2c033838b03f2338c3cb88592ff60d349ea835100ea5dec2d484c30fa6381c39c834905ba2bcc1bd8af11dee3aba1a6c68d00ce5fec0c987cb0d0e0ac41c58ce30f2e20c436b98b108fe11cc007806d0b520f2c1a680ff06f6189402b872b1dda3bf4ab7829106122bc43f489dd111633ea1e5cea700620ab477e43519d4e00c415687d4869b03fc80a42b18716216403387cb03f20d44158834d08fe11ec3bf434d86a20e2c158884f196a019c1e584ad2ef61f2c0fc861f0c4239641a68c0d0b7a2e0c86845bd8ada145487587dd09a60aec00e434d80ce0f2c1c5884f12da0f6c1c78107131620ec21f97c5003a1e743e2920c85630d44033861f0c420ac423f8de900760d34ba48d6b2c1249640d482e0869b1f2c03397fb06a2187c1588de92a560e2c2b3847f231611ec3108e5903f2129c2c896232eca536c94f81c105c20b6ca4380590b460c240f382b70fae1ce43988adb15ce2af45418a1914a251e488688c28563019cbfd83510c42187c3e5838b10b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2648b9435b800e015c077803f06b6028c70588391cb61ea442780670b7a3c5c18083092db50d6e0338057000e03bc01f8e0b0b7a20e472d87a9109e3c5c1ad47c994d2298c53696f91b7116f600380ef00ae247c72d43cba1065eec94a40ff907a471c41c400780ae001c763800700ae03bc1e5403387d647dc3e4400795e203fc0198057196a213c0038b4c80672adc02b8033013e001c07f806701de31ac2de857d15e62cf46184bbb9d86549259eca4b14ca2cf45dd838a98631f944e9891d186229341638a6698632fa4618891d28a260125ddc2bb17761b4c0f2403380ce015c00380ff154a0f6c5ad80ef15e600cc76d8da9109e20e26d4c63d07b6019c1c78b2906e204046d48e0c9db70f6c077805715b2213ca3b4da9a5f2070c0e482369b4b1f944e98be905852cf61638d3881ff2bc407f87e496570194c4846a394fa00fc69883f30dda284a07fc0ff000e019c35140ff81fe001c077805729b60fac41c88710f3a46c401f40ff80ce001c07f835a938b071c37d48af811a0bd22a6c54b0fad03fe00380570b7a5efc07f403380ce001c3f289d317d21ebc6718aa4800f019c02b80331b4215346d480070ee21e5659e8c9a800f2adc03380ef0066593442287af138a15346d487e5007e147c4e88c7913a618245528ad5000e2992019caf100661e5445749ad86465f840de81db2dba496c106491fa4021ea2457c057028e2bba3cacab7115e1e5401947b580b257923cac0570f5e03bc56a8a7d123e147c0338aa515da299430487e513a627644e889dd177e36c463c888b000e26b43da87950212511441e83b122ee225c43f894111662cac5f5926520692cae3f289d118f215f432e8da51f52414c2ac808501021254030844719411e563c18789107a0ec43ca47b586120c6451881c724f64b4416f479593ba222c4e98bbf0f6a1e524d6c4ff0c76155c39f91291a7e376c02c978b14611ed64ee888b02de1ed46d24007934e2674576857d15c2247467f90a3059e0b342308877000e21ec4a08955092a63f482987890cba229248fc7a930fa00fa457c0330f5e03bc02b94db16561ea2350c24f046d00ce0198af0871b071c19d82da806700cca9a8aee80672bb40338033156e2a943f2857d14ca5034525403380662ada084c29d0e821ee2019c03314fa0e6c58780670fda274c4ec89d118f22a9456a857d13ba222c6d88bbf06962004077805714964e7466b851f071a04248bb8beb0e7e1d048ce9265082504261cd83b11db62ff4089817522ea0424b6781c72ad50e362be87ed13a231e466b89dd11162ce44ec88f113a62efc1cd834b10021e2459088a5115e247c44988e91ef20ec48bb86a1135a54ec60c838d0496542caa08016935b28c40ea81c705920b6c5a9833b14251a863f689d3177e277444591770afa274463c8cd7167227646d882ef05ea0b2c4d6808300c23374650863b20b64b7c93286a10f793de65fe81011e9b2fc49ba403394fa019c3d78aa507363c5c28f8033061e2c34cad9347149100ce3f289d118f215f456a839b1002292c5708cd7269600cc0d883b1077647545fe8b2100b204b40848cdd2ad63e6c0da8a309e2f03bc02b939c9db715f466b83bb16422fac39f8f4c97d71ee43db917924c900ce3f489dd1116274c5df9177133a0d2c9a58d0717d647240198fa69c731cec3c4821d1aaa1c645bb4da593b626544e88c790cba3ea409e86ae8ddb025c3764cfb8e820a6c3dc4beb8fd22774445934b2392274c4ce8d0713a231e44ec8db1177e15f48bb8beb112e32de3c48fe1164130c65598a6123f2291a5f5c73b266a482c3dc4b6594ce0ecc5264b25ad06292258bccfb14cd23de0bb8a06918306c402c91d48e57119c650461d95422c9456940ef80ce03340774363801632da077c0ef15e10a06163861c81df015c5b280ef00ce0a043d1988106c625b41ad436380ae0a043d180ef11ed0a065b280ef00ae0a044b6879f31020d8a30ec3811f790d8e033835a8503015c01e8b6500ce2c5c077836300724f8c47b91dd0f064f349de82812a5a50bc30f84db1bd21654c9786d12b921f949ee94f320a9165601e8c311af6003a140caef00ce2d94077805723ba23dc140803d00724ef404f8aa515e65cbc6718a4b1b7227a45708c1f17761fa41c5c31314610d8e1c5879f12da620430e40ef80ae2d9446080ef0f462fac72d859506c658a22cac72b0c3d03be57787e515da00f401c805717d603bc1f89881277a50bc30f84db0f06274c4d392a5025349ec57040ef95de2bb43f28b6517d6015c9f7884501de04a453289d11672274c4838039007a2b5453e8a4b058e0c3c1788079175a1734c978621094203b4aeb85e506be284c1bd8c1929460b82094d3ef108a5ce2077c05727de21142de82630c12299471c8e5b0762277444589d11672274c4ce8ad514fa292c5708da5058e0c3c8ef934b24e2341c3c3891d05de47240cc84610b2a164c7cc887b112a03bc0ba837f025138e602b93ef108a16f453286090f065cdc6d2c9d11672274c4d3899d15aa29f45258ae1058e0c3c8ef934b266a49c468392a505de06642a884611e2d34165308a47076629e267dca592146298a5f5cb17156d0e2e55c8abb0fca2fac1c54b6587da2d94033991d162e2a9455b8e5b0f3e369265bc49b289d2c5e5788067196e) (ReplayFast.packedGroup 6 0x126424d803f015a0abc3244ca5801a06f43698ca5007e36bc24e93c89bfb580c2388b8300620ad46fe4f9797065c940184f918ac2134a76dcedb1f221f945824f91a7ce3b1c4f489711eaa3de46dc8acd157a47fc56d4f7995962b648ff8aba9eab2b1456991ff1569386e1a080c91c360b7278bd85315e134465828aad157e2b7456787e50c5219446884e1b9c36001c2f285f10bee17ec03c837b074a55d476dc9d313a22fa463c8ec7157e2b748ff8ace9d8f4f9c4044ec386820b7a72dd8910e0e3a3270dc5e50be217dc2fd80791c2b2adc5528ad515e21f944e88c791fb22bd2705d3e70c522b3a6fecdcf042610e417e81e49b9f00f401c82af042630f421c4dbf8682006c75b84d709aa061428b8795970654f401844a583ca00f401c84a4825304a45708af126961e526d7c00f015a36a60de81db04211296252800b015935ae9f38af285270a4c1da907c90eb2bac7e78aaf00ce21d2688c9d313a2276c5df8c79132a354491186a908b6484262dc1b10dc5313e40985190d992cb615e827b04fe0dc248bc57f15a1239e42a88128cb30b7495080752865124e34f85b115a23c343168d6083ab075447388eb10ee00dc2c38659092616e2351c59101991a3633e89168cef16148d9435b827e04f4178428195e236fc0ffc00715e904a657e971515f1019e55797b915d5001e03380cd000d037e1868a18800f2bc406f80070cee3b1c06f835b0252001c33b8dcf15dd04a606f835b0c12001cc8f868d03fe04a49e7828083ff4f540ff435b81be2cb41ad45958dae3fca1adc007109a2bbc003885114fa001c06f859527862144532835b000e19dc3b686a313a62fa497d874d18631b3c570476d8f4662022cac007109a037c577800710a2210cc8f860902531c6c5798a4b14fa04a4132c2c714c904a618787e713ba222c4e88b3913a6241c53283810766313c70a8d1126460d741af819f0092099206fcaf1000e19dc09495710b2a037c0038a7d0503596c01f40df8eda037c0948595050207fe0ff803e8503292c58a89d3120e1004003867714ca5cdc14040df95da16543b6812901be46c401f8aef000e19dc0fc85690f3a1f4c3ed82590d92187c310812b2a21037e0038677236200fc06f8a7d07b6511441d40df800e19dc8d8803f181e037c5d64c0f87d620e25d6c7e716c70c3c52540df880246c4003867713a62fa4749837b2c4a5f8406f883b0c42187c080836d0a6a139ca1386c90d860704bad818c81bf001c33b85410a76606c36486c301be035416e412995da001c428812914f92cf6511831d14090a5614a88a0825304a4003884d15dd04a6094876d0e7a3274af4491fa5ea38a43db412982522bb225ec753233504a6003885114fa001c4268aef0eda247c0948309061e292c1f59397193a001c33b8b5b1d260dec73a97e08253165448f803b0eda019c3f489d32c4a001c34f851f154a27646d8834b0c1204a45f48d9f1d261cf44ce934b21461b7c25e89ada20a376a48fc0070b2a19dc9ce4595800e19dc2ca89ad123e2bc24d6c3f11071247e00386770b2a1db448f809f135a29945778a4b0f3e25b441d8a7d04fe0c3c1c091d70fa926b62ca80070cee1db4400891f0f5e046c1f18838923f165400386772ae51db6579868db04e001a2cacaf10eda001c4218851109a19dc34683f131021e0c145942f123e165430f992f09b6001c33b87e513a65bc470d491f800e2134421876d0d1a19dc1f89881050e43f41bd828b272e0c24579942f0fce274c5f4927b13911db63b680070cee620414583f10072316a3b6caf10d1b001c4218851109a046c003884d108619dcbdf87e513a62fa45799579287d0d6e003884315e507fe3468dfc82171e7cc1c400780ce0334003410587024e248f3880a819f2aa425690a880af36eca5640339eaa0182003caf1000e015c08280cf006630c4b7840ef8eda1f5a019c03300ae001c08294451cb6033c1ad95b51d8e027c033803b01de4f7cbc68bad3182303c04d82f90a6a247c2698621003a575c92c810b225e1f5c0ff82e2819f015c0038b63175a172406785e52d59033e02b8007020a00cca228835167a2d8cc6084f10b922eb40678e5b084a247c04a80c929ca003a3c0caad155236e4551403380ce0d6c08280ef00ae1e0401994db0f3a31aa3c0c0cf020a015c3c086d309e226b2067c105165a001c02b8b630b922eb4082803b1ad6029406480cf302a5f82618c0572f1926b602b963c86b7015c003810506b626b436980ef16c6187c60797c696c7015cbc68104935b0d6cb268105000e015c4d68b3da88a583472d49ad86b604140038057007626b459e8b5b289d2cf60038057020a0d6c4d68bad0da62cf404a9568969b29f45499051146126b629e878086b704145968067020a001c02b8b6301de0d6c6d08b4d013e187c29e853519962eb42e48c0f0136181c4d69054969b015c1ad8105288a536a1adc105000e015c5b1803b01de0d6ca2293ef26ae396a1adc1050076001c02b835b30ba2cf60338607187d0d6e082800706b61794a70435b80ae041400380670fca274c4ec899d12962a941ad8bad0b92033c064839b05b90d6e033805716c60d34246835a923f019c3039868820b03bc01f942902090d6e5778daf15c104161ad8057000e396c077803f318213dc36b81048b7b)) (q (ReplayFast.packedGroup 6 0x24c2f285f10bee17ec11c87070e1a10da11cc01b068208e404985e50be217dc2fd8091015a10dc25c8e8c815b0d0400d8cb9015a00c2216c01b068208e404985e50be217dc2fd80d51cb61e5421684370e1a02b221bcca509161f944e98695177e37f478a442d8bee179404a85f10bf6006c01380ad058b216430f40ad803615b42698471001d024e04883410036039c65986ad1bca0164039806502ce05fc04980ad085a08e421b84550d36001c16280270ba11a6e34d85d1a5621354cb08517197200c222ac09100360d040738065015a37940bf842d047210dc049816700e60164659800f08aa187c2e8869b8e1e1a6a2e8c0911bca006c1a080e700ca32cc3568073012602b4216817f047210dc01f916700b24ac4c658e8d038a00c42b685b798962ada21bd0bf0b9510b605680910ba202b4356842d086e0ad4af18030886f024400d8cb30682039c0398007058a009c03282132a4a069400781c709326542216c03d012237940bf8341003616dc387912d1cfa10b421b95932c3916de04980911bca059c00d834101ce0194039805919661a6c3e4927b0b6d1f261a0801b0576159c109952509ae069424c800e8d371c1c38685b79abe329424587e513a6274434a8bbf18f237f454e8a9f0b6e488a245caab159a2af4a3a8dfd0ca2220a056c09100360d04073807300b202b478285430a721c3c01384d108b6122a34ac9d313b62efc4ca8dfd0d564f9c556448b95e22a94650857f158d02b60488de502fe006c1a080e700ca32cc04a8239217e006c0488de502fe32cc0564239837a4e0401f40ad8b9e025634a80070d35024e049809100360d04073806500e61ab42528457001d024e00d83410122039c03280730d5a129400783a51966024c01881c52ad5024e23884d509a21c342b098e31031024670d80912ff6025404d80990d5a024c252800f0936513c70d80ad0e1e009c04897fb0d5a024c04a84a5001e126c9af83a50132026c00d8239007e1a64157885d309508e601e853903ca134405b84710061024e049848b0122026404a80ad0e1e009c70d86ad021a026c1a0801b0f9236641578289041606f411c800e9b3300fc1ff849d071e0ddc11682330062003c2388ec48f930f8c01f849d1725122e0498e1b015a1c3c04887072ff6026404a80270e1a0d0400d8239001e1f240de845b0916411c6659381007e2e4c57887a50a9219ec3f289d3133a54349f395ba97271a3c2e446ad868201bc0c28eb68473024424d8099013602b438780271c36006c229836309a214e401f8c3d07c602dc34c856b2935024e056870f0122026c38397fb01320254013870d1c360d0400d80930f92003424d84d10a962e4c016802f0ad61584086803f055e1b541b18b292b9208e432786ad08720dec57995991d8d1ab60b380c305be0b740d881f506f60a3c3c186ad133a2fa43708ec715d11ab64c789bb0f6e51ec3568ad89727386c1a08b931d6e06143ca4b93868201bc0618f968f93003c0de9381007e1274268856117060b6a049c0910132026c04a83410036024c06181850f9200fc3ca8471001e06f49c047c9807a51b4006847103ca025e05b803081270244bfd80ad0e0e122c22d870f0132009c3868e1b0682006c75b805900de3e5c2389603032e06f49c0803f01262a94578809710ce2b5421e87e5071e32843e48c9913a215fc2c089e9159e2b2ca64908e812f19ec3244093aff62e4c34794f505b60decc299766812302b438780271c360d0400d8091012e024cbfd8e5700b201bc0618dbf1b323d5476d845b154a2bc46d78ca09eab15942b5803f07ba3e5a76dc01b1c3602b4bfd870f00f23b6c2684dbf874a1294b2a9603038a0804018843908e23ff424c8ec49b33395c061806f00b20244bfd8093015a1c3c013870d0e0e386c03c8341003636fc6cc83e10a964da400792dd1f2e11c424c84d09caf0244bfd80ad0e1e009c38687071c3601e41a0801b1d6e49740b3818b1abd0246bfd80ad0e1e009c38687071c3601e41a0801b01224ad40b3818b018632bc6afcca51abe2a745559367153d357e6528e57159a2af4a3a86511abe47fa72bc7e513a627445f48c791eaa3de472b8abf0e9a4bc272bc7e513b626544e88c7913a62efc8d191ff091a2b3c9f391fb1cae1ac26dfcaa515e22adc78696ca804f001c0134091815a1c3c70d80790682006c048817f1d6e01bc6df8edb891a2a9457891a3156d38566fe8aa49b7f057c7cb80590e1e1c3438380791b7e580c23884d10a9615ac28c85112de63664705c3a5103136fe0af8f9702c21c3c383870d00f212943248dbf09a2152c9f096f31b3332946cc87e513a627445df8c791bfa2a748ff8a9e9bfb36bc705859a9b332aac5668abd23fe36646a64dbf894a01e466596f32dce0dec76d4daf8afe15f45584ca595b62b6456e8ad327ce36e2324c56b0d8912960de83a52ad502b670d8341003602b401d8099012e05fc7469365094a00349e544a59c360d04056817f1d6e01bc04c801b007637f497284d4815b386c03c8341003602b475b8dbf0316061460a84a5007e127478284990a8a14dc6d784d90012024cc6581e5038a084c0188437084e11ec41d8e14894b386c6df834100360abca928213037a07742528095217d02b670d8341003601cc032806f01863294b018dfd09aa) (ReplayFast.packedGroup 6 0x113427250618c662fb2723c2bb0e1a391a46bc8c911ae02fc2dd81670c9e1b1a7aed20f0cca3d727ecc083239a3f6263fc65b18fd417e3288d60a0ab00bcc3050518bde10b2823c5f50e12448a4ebc56b13ad40de2b884d0a06b1fec3fe870b10d930fe2a1849d187d2e260b08b89014d409e6158075226d405660f95c69ff72abc31e8b089fe71d048424fcf80be166a7ded28910413e9e1bd91d09f2f0cfc6c38f7502aa469a7c9d29f25822c2c1bb8fbb0e5a54627c8d2b11e0a1b0a7bcc05900e6166c5574f61866a61327aacbe9177e15fc8e888050b32092c091850d10fe22cc030804712393cee0018045299a433c79bc52b09c93c5e32d865114aa001c5224f159ec227ea379c6f3306d3b7e33b8a108d0f0dfc3434edbb12a29fa763ca7b1422641cb214ec5834a0142487c90f0181124e2c284929d8729e45238a0f1a26298275bceb929222fe2746ce8d156501464cb805124493a46bcb8a529d1b2afc31697cd156131fe63f89f7121a25c4740ce810f4d12be4ae84ae9cb727d44fd89fd17d226544459319100a1aac35884190a124d0432a865f0cc222549958a2a9caf2acc2be8aa09c933f3c0038d109c830ddc1b8815b237d36be1d883712d1934466888daf1539386e785965105e9371676f8b089b7f473c2ce8d999532119c5744d5f8ade618268dca45077e29da688cdaf1c9132ce5058ab31aba29d2652ca850c6629ca650c381101531ae42f98b698971c2c5de4c278cfa1b0a5ddc4ed18ba00eca204b4f8a62091a441c1dd2699206e099815103211f2640288090a061ab608c94728d3719546bb4695924e2ecc495890d13e63e4cb7a44b98b9e12e42e440a1814217645de45d1a91e0dca25cc161097112ee2ec85d0814354fc7c2870f09da12ec2ec8695107e215c382870f0fe213b405080a30d36172442a8b8100ea1ab489487abad0a00c2356c51b08ee01ac9ba800f0d324da401e8e208d3742d42278c5d001e146c01e936926ea0fea276c5d909d91a562ec92070ff62dc419885d18b4a12ec276d0e316fd12ee2ec84b90076058462e94bc897351042d444a58e9e4cb2245cd8708523dd221bc1c9006110b64308c2687ff18bcc9442c595462b143148ad2856b20c4a9142af89820082094c33322663cf403985f3270e1ff40fa820505fe389c09480ea847311ec2d74129b0aa469a05bcd5513e23902056cf3b2d8d024e0b0809481231a5404985e50be217dc2fd80910682006c05683a504720ad438381290f2a00c403280d5038a02dc2528f972dba62f2094c341195e009c1d2834100ca0354252800f058a0abc8b3843905120f5c1f1820b1e1a06c436a8128858b0194252800f01aa009c1d28341058a0ffc16d802709163c3401d87ab005e06c4100843907b204a459784ed29ad0ffe03284a501aa00bc1d28341021a5d6c1008439074a0d041008443108a0ffc4bf97c2858b59540fa8bc4856b02b434a80930be2006c16282b5006210dc03284a5001e10b46b4448b908a0f9421e4437868232ba162c0ad068232bc34a9525038a00c40de83410036084c05683a50126019406a95cd1b9e12e4162442d874a146440c4239874a0d0415d881a815b024c2fd85e50be217dc0488341003602b402c8e5b1cee059c216843705764efc11c82dc886f006c1a080ad00b2396c04985fb0bee17c478b442d8e1a009c652842d0fca276c4ca843708ab2ab455f8acf0c52325221bd3e70d563cdc56386511b722aea216cca515fe2aac5668b0515ce2af43a694750ca23fec73742c588e200fc24c8f90847302b402c8ec303e202441a08e770d2a1e5400d8e5b012617c42fd85f7083a10cc5e982c505163a3c78b40ad81220d0400d823902ce0384032927b0122006c1a0823902ce038403280930be217942fb842d091a16dc34a834105761c349df80ad2a4a0034ae6442d8472059c04985f10bf617942fb8091003610b40038c4d097610dc15d8ca51a2211547488aab159a122c55e44bb8e1a329422a8aab159a2af4a3a848b8ca22d3a22ac7e513a627445df8c791bfa2a749118a9e886f1154162442d8bca17c42fb85fb091508e604985e50be217dc2fd80910682006c11c848d097e12ec2168e5b086e0aec2458c4d109e381c1624437886e001c245caa515e22adc56a87e50afa274c4e88bbf18f2166c829863d2b1d10b60498239097612fc2f285f10bee17ec1a0801b00ca035422a842d091606f416c800f093200fc25c8213057610dc003886715e210f40b192ef18d512e60f884b903c9122e2f285f10bee122ca92442d8da635a400742398d36019493d80930d36035403286950ba208e401e85e50be217dc2fd80910682006c216848b04260b14a9281a5189a0b6405688671a351a6e34a85d1047200f404985e50be217dc2fd80910682006c72d8e77085a122c1628bd3083a0b7234ac091068201bc0c28e768ba302441a0801b0ba21c1c74683df259d1746048801b068205fc0708039012617942f885f70bf610b42459525058a0b6425cc3df1b89122e15d85b6858b0d0400d8bbb042508e604985e50be217dc2fd8341003608e4032803f1cb61e5415782c5085b1c340138436858b025410993bd058a15b43eb851b09a50b1616284368473024c2fd842d0472009c01f84558122006c1a080e1055e373c16c95248473))) (q (q (ReplayFast.packedGroup 6 0xdc4926837707aa0f5c01f8053025a57ac877810d0bb230fc2e7538186523122992c2d50b51470e1f391c2a323114c7c25133807600f41fd4b9b8c522b4243ac70b0e0a1fbc19e88751c222e6c5704fc5a64a44ca5cdc5b10bd6033468885f90fde01945cd8fc524864d7c40b87391c7a44a48c8913d0a32453c3278aa508ce1b7c4cd8c791aae292a7e2caa5149616c46888c51074a16c46888af514fa2994b1b8a12973716c46888a8d270228fa43ac5eb0bf21c143f7833d273621d497581f5173521d62d887050bd61fbc9cd80cd1a221c2c19e8bf906060ec40fa82df00b2384443a967f273a20ac4fb896515c22a947e28a9290eb2c0c5758afd0e7621d25cdc5b1019a344438590f517220ec403c8e1117362bd49cec665158d2e6e57a85bb2cfe2e6a9cdc70b22f64e263408683321e00fa8bdc8e70bf226cc8bd883930c61e8429d8e3d227a453a9c0ca0700ca29641638963123a19944858a9b1a264d7c5385373a7564742356c6ad0c294d9e727801e98c72bbc5498c6315c14d9654b8e0315c94d5e4ca9930a69b0ddc1b8815b07f94d1e75f86a901ee253e290894ea65b38f440a4d918caa3642326c6610c994cae4f98af49c2b259470a8ad4a62f4bfc96452f9864e48d401c815f309d4bdea6c8440831f132c0c751d98afe473c2cc931700be016c8ec52ef84660dda973c62d217639ba972ca4713ce298286dc86521b54b7623984cea3c719fc8f1436f805e08ac94f836ea5a3057c41e52cd8d86384440985190ef54b1612e81ca941b28745068f5d14154afe4028b08a51319545505281951e195454d525995d62b4c32a8ac4a49b0f641b852258c662ac290dca1d062a29526f7c1631bdd484642b8bdca41b1e1457f520b91b205f2900c3351df62e0c3d551fb957e2b0452e8abb217a2ac28fcc0672ad903ee07d8624a3ef1d7c2b787d2a3cf2abc3198ad0a3bb1b2436385710c05475e85685d2a39b199456751cb94ca29f45258d1314252e964258ba4a38f093415f51b5a87220f28d9ca5d058e290a8d2c3251ee90f1e16387b70f72153c74283c7234a2c828cfc9d11766274c48c92cca33b213433e883a8b672ecc59c89e70b663d4a5eacbd51ea542868509102a153480c5cc920ea0872a1c0038a76a01f21dc7ea84470b3935be48289e282af006c7c0809b1ade055c9ed4fd9904209dc4124bff866e0e9421e434186822ffa7c9c70523f936162ac862d2151358601f868127a1300e52a925f14852f0e2ef923096b7480c55b4b51956a29ecc868a6290a7583441b8547107120a60c981368e5b0ce45e14659807a0ff2109c5cd0bc64ba203bc467140d019639794c110a620fc42b885500ca0e6c03b86590d9e29f45098af5154a2b54563967f02ee18a432a86ab131e263448c8bb3219e467c4144077842601dc004806507361cb45a895eb00d20ddc5ad97c3165e4dd25adc25326e92d4603b80090736492c4d7c02f135d1cb639680770e5e530441f885710aa0e6c0368d850bb202841fc9741305e0ff41bb803d00aa4b12109c213156d2b26601898c919f0c9c16e4213a982215c32c821314f9196603b94c107361962109c39b00ca01dc1098009119e0b6c90d82dc919f0194a608855107e0c9c3ba4213a982215441f872f1e1a01dc42980650736410c39683b104262b7c5688a1d0b0a05dc32c8aaf0c5235843558a5513220c9c4b293788e5f01dc0058009019a2d6c95f96f70e5e3e8a396c07700120e6c5fe80532ee6492a109cf0d0082084c32cc06d25ee0b722d7ca15159229342c28d6084272b54688834b158e480c4fb89f513f625c448c89950b722a9493686291a9a3afc30a86130d56148c07b844d02ee233c50b89431a9e125203bd4c110a601941cd9375042616bc32c82dd00ee57ac71e872d06ed19662d7821326ea0e6c19e86592e5200b40158f928eeb2bd45098ab7154a292c7ec8ad48cb30974ba745af8b5e4dd43ba87630736084c03295eb0da65f0a2d7d3750dde4752109d37529820e6c1098bf10ee601d432c91d50fe61be42d7421396a24dd4807821329824dd4429919d0ef646c628d85a4a33b50ec5974213a982214c42b892500ca0e6c3f987ef0bde0b6c32c801f034e60bc3b282370506084a807d4c120862d449ba8853107e2154032839b254e0ddc1d8815b201e0b7432c926f0a2a146c30f8f850b4a193c2f78af52b5a263469bca1315de2b5469b8a92a01f0ddc3f98f4d8b4a16a428d8b0a96a34dd4a608853107e215c42a8065073600bc015876704a61dd45a88659254e0ddc8ce801d064e1fc43f9810721de16941fe92bb007a4f145708b7f0c9e6552032c39b102e0e6c19f82dd00de44c40668065233a0b6c0d3824f10ae20fc7a691b10072403c11b51b1821a3eec1fe8372a33b0e6c8ce4f4d87360cfc16e806f05b644c406680652366093c0d38f4d305e138c8d851b387364a9c1bb83e902193d361cd833f05ba01bc7a651b192fe08da8d0d85507f94676a4b92a6a3373c14cb05199976624148d04c639aee318c70151919422282450095d31405462e42593cf27a64a0401f51738e9a39ba0fdd29d0bce3e5c9c9809b03f60abc2e5513387562052891ca910e762a5273cce791545444632291058e922012875d23f0b31438e12c82c0a1a318642818804a17f16143328f130b72) (ReplayFast.packedGroup 6 0x4b24552561d93da26543558ad4a00f401c5845617949628c453e897b14c9582670285c8abdf212c7f855ed95aa47fc56355e993de222cb674d61a7aa0fcc6b055e387662f9a511c9cb140a288c1888a3cabc32124ae983ef07da3582ae9c849107220dc3d193daaba32ab454f8a5b141229cc5f38aa0ab9f199452183bf14e93d6e5778a65158e28c45098a7d15aa0a7c7ad55cdaab22a92a74c44329d210f29fcd3f914f95706b4695ab13ee567e4869599a3962adaac9c3b1087956167fd8adeab071b4c9ee82dcaaf317342e985dd094155de2be8c06aae70cdcc9f5571831617dc3624c978bba325aab7c6552ed155b617f827d289d164e40285930dbd550e2d8869f0ca2550cac45089a0564222ab5d0531aa21aac354905b02f2148c79388d8aad30c0c0d69234a9d309fca7440b193a202c45d98fd8aaab047c09386aaaaa700847cb554f90c63a22aa1c007159554de039964a9b2318b46c85531868a374aa5fc00710922b2c3168ad8a13f0f6c21e4dfd95522b2c5808ad90c5a2efc7aa8dfc99a718a46694eef8ffa3bbc0664f5780da1c52774c5a50b52553423d8b0a98a717bc6294eb998fe284a75bc1750d5d15e62ec8c4a80db0334397877700da1c3c03580070e5e60dc56a909f03ff572457a967f1526365c577406d867a001c39780cd2a6254dca5f959300da1ffc73885f30bde07fa036d4bf2b26001c39780cd2a6254dc3bb886d177a4a44bd081ff05ba48042d1806d001e13ac7ab8eb91d6e3ba4624961683ff007c3bb98cb038a07fcb7b85ad2ef6003c01884eb1eae3ba42bc97d32e8e188a0ffcad508b62adcae481ff2b0a63caa98c0cd0bd61ff2a5fc0cd297e17ac3978777306e01ac5de54bf86f6001c3978777019a2b54a5f95310bb23e3ca9bc5d91f0e1ff41a1886caa63572455b880713c62eccc798af4a97f1cbc5794ff99ff21b9278bca471e2e290a7e2c3ab0fea1fbc7e2472f8e5e0332935c64f268939160168e3d2b711cbea5f85ad24d620643978ded80ea2fc2397c4c5297e1cbc6f6926b103216b4b5a85150ef6097439c84db10ae001c690968d15ea2bbc7228aeca4d752fc2d285f30bde007c39785ad2d6a37b43f987ef1f0a215442b84c5000e204416c96f72b7213ac00781ad042249acb9f54bf8e5e37b4ba485a90fe652fc24091292e92206437c82e2a97f1cbcba485a90bde55342629079205e52fc30f552d93f6549e4ca8d36873f50a47d9405587d6303c41b85472a8a1ea4a31828721fa0de41cf80550219377637e8ddcaa4b19f441a552390c62b52a8cc6552a2318a4631550da3a22a92a85d4030a761b0aa7ed40302aa1b1a5a4cfdf0c6a2d2446154038d8e500c0c654f98d1e5062a76cd8923a153865808a8514362b746e18a98a9bf1cf46c253c195a62b5c39d8ad897372e6c5574bc397864d9a620c05931212f0e36783311c9e513441f8bc30142131406693c10e0a649c53e8a9314262b1c5778aa515da2bd42ac81770caa18a43c28c40a6cf1c14c9391c1067a4d9a5e1c70517862b52869c4df21a510ae2f5842b0ff553564b294cd9c062b82a2dc62915a9277e18082ff28b6277a70ece1d007d4a269448a9e9f2b3e545634a8d951a15fc54454a3ad422abaa4ecd030b31074e0e98a30a92f00ec01c87aca92320dc0b1883496df00fc04a879f16dd522e0b18836813b02740074917922e2abaa44d327158d51ee19e82dca73b4e7455b50d7a1ae2b129b0c84b26c1500e01694029803062c4328442968f00e45a347c5860230040a9818e82670f8417f813327b620ec3ce93bd030611043e286c882670f8462682b312da514c812843b0cfa1aec35b81332d162e243bc92c525d551de085944ea8eb0acc1f18440a8db2fa448c88090c2a0dec07683749633179458c546ba79220daa34c43928d209341b854698dd60afaa2dc00903c1514e159954ea89f32d4b2d948aa88f062c2fb86cc80ef01dc504526ba1ea49ac5c854458cca412aa19ca3514424bcc519542f876a0edc1be94fc9eb70ee469a8f5b20f922264448dc2a84f36cc6a7532d875a4cb2a0ec8750e293c5678a904a9f634f4c9ea8df49ebb074443b4d6d81060c446ab8d6d1ea5361e41f8fb08d7b020c7ae448b8bce35fc19f8d870136122c7cb86bd0b99505633d84a091ef23dc53853ff8e0a350215ec2bd0fad4fbe97083ad17e2490a9f4c06f27bf0c9416e53dd80d2003a9edc68129393e267c48d2ca7a320fc9e5c839106e55149e4c54701294f16c4983271ce2239c98193910dea1c529e1c6fd1ce118366e181770c1a1aba9e0c85717dd4efe21b82daa75710f4221827f057d4e6e37885aca17736246a74c538ffa1fec384886c8927124c5684063817e0304021806283f70ccc7ba939318a607ea784d0bb100930fe2fa886c8cb300ec32c4b3f8bc61732109c213007a08c47dd837107ce0a348778b3f05c20b7436b8c3f03964b1436a85d9005e3c2406684f8987f00f436b85cf03964b1436a945b005e13e47844b3f9f76014c59f421384260b6c16e982f06e20ddc0ad939b007d084e61f8327277e60bc11982e10daa003cb01805306e64eac01f8163042637ba9d5c03b27560ff29dfc37106ee4d340ad90ef007e4eae34793d30fe617329cdc053025a57ac08685d90d0a251ca214c3f9daa0e3c19c982f05ba)) (q (ReplayFast.packedGroup 6 0x17e44248a93154a284c525846701060b1c48e890b12de472c1788f570622193c5ee8a3118f621d4ae488d292c7258c62ac06515e52d4e57789a190022bb4ae68d9e92c7123c1f783ed007e21249ed88350f3a2bbc2ef85eb154a2adc2ef848f07b60fbc1f6803f10924f6c41a879d2bc229f400385eb0bf2207472483b107d61e0c4b1851f11862bb439e8d9f158e284c52589e913d627bc333830d12ca36c4445917717d5258e57788c3156e3d5cbd5896e91872004ae6448f903a177c2f58e490bf22124ae990b3091e20dcb0088392a8a193c9ed8681050e230c7ab896f17d20194579837106f6551a461cc5528c5123e4b189a114ca574c40e85df0bd639242fa85f9000e123c4b78bbf17d22bb439e8a93250e230a247c8490bd617e440e85df1c9242cc8f58a4b091e20742ef85eb1c92038c53248c390022b1c5528a132b9a2d5c1c1880c891f17e450995d315da242c8ec88c3109217ac2fc881d0bbe392485991eb12c6001c4008a65154a57345258f57058e020c67a848f0e862b849ff8a3100260c4405e8b5305e643a402d8f5d21d947ae87a8e71064e2fe403c92eb0b7607d40d2864f23d620ea8ecc5f515252d5e31991d892c72994859881d0bbe17ac72485f910922bcc50990c71072193c9ed828b12c643d452549a196ae2bba3a1c4670e8655244d086de9d8b0e0c3a5880c96af29942fc85eb10923b445ab82c7149639c419390f517f23b149c84b579092177c2f585f90bea42cc5328007098a57345528a9315e6574c40e8e4916ae29f41c094090dfa39c488e91caa8132b84bb68467281220325abc5eb154a001c56385f515261314579938d15c25db45ab4ec58dfa3b12b00c8492ee259428f0c5f50e1e631a4f8cd5513e2497a5a3cae11496437cb0085d9226a2d1c5765135a5b226cc8f0854701252d1e52591352c021764430832d2f42437c5a38e5315ea0cb456a8ab72b1660944b789f5104a0ec487a8bf913be07840d280791daa47fcbccc09f158d5e5632794bcaf1b2674bc5c6df08b63e12bc3c5850cce02042dd57838c862fb275dc01b1b5215c42fb8ebb09b2113c90291ad01cd4b7624d92dcaeef19eca9553bb8cfe4eeabb3c5450f59323e1e18c8eaebb0c9489852c7a58e2022badc02d0ade440aaaac06b306d54be2ec8dd0827b194431689d313a2276c5f48c79132a202412589190b0a16ecaaa86ab123a185409e804b112a0d4ca97541790ca0aec2b89416aeaf577cb225753909a3824ba8d3db106948662bf846724315c76b8e8d759aea324aba7c8d123515d363198f54ae930b2448e57418bee49ca98ec66f26395cfe7fe91a4ae735db4579572f90ca2e0c21e843b03125ca615c8030ae4b4f6c41d5719871e4abc19083d518920bfc0ac8375050606ac3508c6882b35c640ac8008ae335c040ac800a99b7214466d50bf8d521aac2848cf8a063274463c89d31232161485f8fe9000640c2b8ad5f50b995c468fa817ca67719ac99d4341831621941a0570b864e0bfc5c8815f28595bde0af80a6918f116c009943b0b52440c02c854b118e02f27c4c73d1f115bd62fc8c8c980b19b46024c419882166ab79cd612ba52e3e37e8b8eadcf5f3cc4856db8da257da6c4cd891b854aae42392aaadaf15a462e50818ca218cc8409172ada317cc3fe56cbaf420332b64c575007614e4b8556c78caa5c5ab62c18b06561102703c70d1c0d5ab629996acad6b156468f87bd25ea5ab613588a0ad571d440da8fb8ad534e4c97f81dd215924de23689370ab95a9e2bf86150c263cec07b803509c953ee15d884f07c231341948c6d02a653ea194c3e1065210eab50c6472d3f017c66e56978fd2274c5f48645306a2f2ab4ad3192222225447c9685a35e208a71ac3c31c695a0e3c6967d8782208ab3cd17314d159be8fa8178acdb19848fa86aaacd7048c2d04f55977e3d548e74157865e17940ab5665908659566b093d52ca34f6c41c564d90a2511aa84c73d0f0a36129e8c5750a6e19ec2e452ff8bc23e02254c4a90b3149ee5708a9315e62a949aa8ad4a18f20fc41b4f659eca2b52407c801101d1a56172869496e71c6c5b94055800e01525a4c05f16913d5e2d898d6936f13149e8479b8f3626da249cc7f09253b260ae8ec89c3f3d5c0134b2b8206431a086c007158d03f6a1a872e801f03f400741038206003a029c053001d0106020800e8017002c086411180160442054c00b01510026004810c9383002408840a580120292053c009014d0e665188a1315262bbc63b8a7c80d301a4348868f187a2702034c069073227064e0927a87330fcc61e406996564e9c01e8069093a54241cc8e1e80d300f459593a7320601a21ccc1c703c101a6595801f007a00ec9d3830129ba31342e685d307d6406c29b8b79246a071cc4882db285601a47288ed10fde0e62034c1c705b60dec9d3800f312201a402c80070c0e4fbc1d7980f0d92094439b884d25fe1f944e98be915de2bcc7498aeca5ff2b345558b0525fe4742595d1a501364e4c1f983f129ba1b4c0f08b2b001d590e24e85e50b9506fe0df820b041a1c1c00f4e6d8c5239b2b1ec57f0c62118c64851e5a3ca347ab1bc03d007202543b6544f90a24f54a2756338cce02247d4562d959e2b743288abea6af4d5c4f656258c5a417e2c2905eac4701648e7562197d2) (q (ReplayFast.packedGroup 6 0x3c845778f3d1c9211943c18ddf0c9e02cc3978a9315aa15645768ac714fa2adc55287c51a9a18a4570898f13261c1448c8db10c261c7494547c58ab22b1c55b8f631549053e3c18465107e5244c1c803f0a3e431c1f58a651bbe38141f0864f01661cbc3e2944d2552204c39c888903ea52dc27f8aef15262b545638a7d156e284c2c281771a6e263c4c98999123236c48198d1d24ca02040a748899a8e5c2c05386d88f8b1f144448d289b9354544974d29864e2e56b03871491131c0c57047c588ca1e0c6ef883f30723814a4886db22a20c9c61c85ef1f8a4e440e59331014e2e4232ec7c51e860f7c0c74497802615643168d9f13d227b44a48995096238ec6a78d77088e125c32b8b9488cb34a4b3f8af315de2a4c232870515ea001c0598dc915aa15645768a31158e29f439e87870f1218b414f88890cba374ebd08a129b9311943828d2915de2a4c579967f15ea2bb45188ac701661e1c3c48ad51eca18b432e937f1426004c6cf89e913da25244ca84b11a9e1aa42469795156d1976563862d0e7a3e5455292f113d227ac4f68dd712ca36c44ca8463239e3fcc6bb86b10cae047445144659a522bbc579967f2b921c5470f81e71b920d0c2008a9315ea2b8456380b315aa49ec316917319b237546e984650cba37c26e4d67f15e62a4cae48dc915ea2b845638a1301662b5493d8e6f0c5a27b466c899508b6353c7be8ab69b932bd45638a7d01662b54737862d1b1134a65778aed0e065724579967f0e1e1e1c3c48af515c228c400380b3158e2b54316917319b227a44f589ef133e36c444592d7036206d46948a4b1b925cd42f785e30bf62a9455b9081142537265188a7d06160a7c6ed8cef1dfe05d41c496ce9a53001c563870315c245cc4f7888b13da2654059870f14620c9c69082df06f634a455b85e32e6a29f414f89731c46284a694c32705be0164690837b000e2b1c31684a70ca2161469492e7154a43ec2f789352e6a228475f8a7c8c4b1b5436b962b2bbe470c3129141007e50a46e450d98bbe227c2e7867f2d0d42d65238adf11ea2c9a859c8092e4e0decb3d504380b2233a81dc05920292dee5bd84e4886317642ef843127cd40561bd88ce9faf1e149524f7787c20cac0c596c5087a095c15f918330713d0e1d294e905b53a8699d88a1235e4362653c6510cb6410a32ec55913d627b46d889950f6e1ef4121826b10f20a8481d88ff0cba5ad2333c6630cce2292643c78b0cd230ba627d37517e21dcc03a939b2581308e3288f4323fd2d4e41a883707da38124d8d3db2b41258e80a89f692171b44afa477d96023f5c57d448b8bbe122c7c396390ff5122e2ef943b068e007c245889f0b9e19ec33f951f007e44dca20832718c21c540ee94f304fe082c0e281bd006211dcafa448b8bbe0d1c2458c610ef9235e5b4978d13e91df67c28bbb226d122e2ef85a5068e42d42278517282a177ca1d915516fe62d48a743478bbe4accaa785df0efa0d1c01085df191a215457780b3091603343678af310932bd4ae68833a5da59fcbc98c868efb177c6468855154a03345778a93194e2b84ae693e48d1b04b40ac44238e9a2b82059c8492dea02cc8aa84230d9e108c05998c70e0621245c7868d0cfa1df441989632a8a542a419c67d084602ccc63870310922e3c9dd889f280614dc361477d81662124750468d909202cc21187fb0612631c3828703171e001c55b8ac715262bb45778a1314fa28c42c2829f00261df452593ef01062bcc419890b0f061a34b894833949629f453291cb18463c023bec0b3109230e2346c8d71385123e01886c30a2e1692211c84901661fec19e98c7187226c48aa84230d1a42cc38a879f0f3a1f0c9ed803f0d960554b008f771495108e3be884901661fec18491e1091e42cc21193db0f461e7c341868d15c226c461c8b5315e64cb40c68817189e44a23bec8490166123c859842327b60a1c419868313620dc494f94ff0ad61b32247c0b322a9108e85980b31092123c63d87fb246e20e421185652799123e859917b051a123c059884922f61df442480b30ff60c248f09237216645ec3468ae123b25bcc57996f516a547669e68c392c1945ee4248838a23b0a34b3150b3909254948598849016643b661c8a4aa167212405989b122aa242c7bbca65058e001c5638ab714fa284c2c2974a9a4b161488e4cf58b0a4ada5a9ca652e6e29f455b8b5315de2f763a692fa96a70e044f489ef121a222c5778413053e287c69289fe92c720ecb0694fc921720dc41a83ed27b5239e41a983927b5234ea8e9491307200fa247c065109202cc8aa8c3910a6239c26293db106a4b343b387a88167177c55b848f109202cc1f893db11a61314485944d066245ec3fc490b8bd6212405988d3098a4f12469c48f01660fc41f9803f27b62124b7983e112c60ec42f585f50bf2242ca0c8a65000e2bcc5a98be911a52d4e4948a7d07022bbc5098a31062e3dda485ca65289a4aacae48af314fa2b8455292fb13d2267cbda48d396a62bca059c963091e0ec42ef85f9109202cc469890b14962f745f791ca97bb28c453282c724ce0c4450948d39496177c4b18a65103a17ac72480e281672b842ef89630bd617d446984c514ca2074724800715262a9452595cd08ce0b1c05948d38bbe258c532848f076220742f58e490bea) (ReplayFast.packedGroup 6 0x26c642697531c121e744d851db838e0b6a8ecc6331aa1472e0e391a3874a5672099c321026632d49ed818b28a545ee23985a4a2a320fc2e0514f9d66056262dc5132b710a8694b82a0923f16b422d8c5a852b1ee448f8294a257476c3555127866e3002892c33518d130966128030a157266c4f186e1100e06c41bd90aa97532ea46ad51218bd249ca88fd7010ba5442604e803e968321449e78851202a596c5a050b3955241663a68aa2a08f51d49ed503b954618cc5625039909a19f42ea9283184e1724b6b85a4a02b20dc1f197509fe7156474f4f918c5a2b527b2c83725b21e840494ed386863b4a225c44b12393d8e44b85030a1a46a42cf4f5b897a4ce46b14f43a72647b47ba4f21838a0b7c773c6d52bed3b0652a831314712d660838b588aa3154432986a89d6b12548d142f383a20bca736c5e5004e136272dd585257d37c681780950c3d2ec63f28bb10f79375632b8e6c9b270b344464cd98aa21e1c99a4c7790fe2264468887b089246a207dc13501f613dcb2248ed823e048c06045b79b5623b463b4251987e2bd466c886d019a35ac12885e31afe30e45798a7d154a2b547b88a4b1426288cbbe83bf02ee396a128ccd9019a35ac61f886d0b823c346c98f21142629f456a85b702ee0164b0e825115e5364e0668cd91e1a35ac61f85c115ea29f456a8ab715e6292c2db8c7f1b260164509837b067e0b72642d83b190a27ca68dc8211a36208a6c4d0d7142229246768ab499b3170457a80cd154a33645778d89104227d45f48dd715e53626552878515e63e54aac8ac715c21d346c48dd499b32bbc2e08aa515ea30fc53e80cd0d3e129c579955914622b1c570866b0cd21d346ea89eb1b6235546ed878d1142255c2ad846919b130fe7608c3e9baf2b846eac74d2ab2201261fc5c115ea03342a98aa51ad63dc461f871b15e62bbc57080cd0e9a3e5456388051b133c244f18905194318543a6880513c62ecc41088251fb21e2c0a28b2112663364280846109c930fe57a85c1019a154c7b895c91ad640e457945c195ea1c0c65088490d9e634c19c8ed70da6033468885c11ad63c34bb489f713ea25c45f48c3f25f25c6491a942d00f2580c2dd90b3157d30fe7868d6b1a222bccbb489f713ea25c45f48f511b3e5b545264849819a21224d0ca171502293c6898aba90932bd43678703194230fc5798849134218cc4198aee93432bcc4d08aca90932bcc4248aa89a37573c68d4d2988fa1362654ceb5153930fe7388c3f18c12f6e3818bda99433284367872e99430194c6987032422644462bcf5b15e9031e06384ec8fff474481d91ce8b5705dc18b80be84a34054404418184a21cda06ed67706e1035e384885f0ae216ac06b802f0a36618206bc5ab01ae315c2fa870910be1ffc2b8911f0d8603740c081871e0a411c01f844f19521de424445ab90be15c42fa87090ffe315c89580dd0d99035e62b85f50e12217c3ff8571194216ac06b912a9943217c3848f8718ae17d43ff85711942411c06b94e699df00f401c869c9943448401e85452a0d315e2b8885f0e1217d400e904709b2113cbad8c5709123e1c7c84c578bea2e3a4d0c0cd1091218e4318bee92630cf47694081810201f4591492f90ae0ce41d2843b18ae110a444c3332da1202eafb82dc868b0d14b6844979b8628420a7cbbf12ca263c4f4880529c10416b3f8af5020a2bcc0a7883f191659fc5778af5020a053c579883f0fee1e0c86383b11bbe193c3fc949101662b54509921114fa0194193833d10a628c404a94ad0bc6549c4974105acfe2bd40a787c514fa2bbcb3f8af501662b540038d2915da2b1c39e8497142604140bb8ab70ca2161482f86ab1496263c5f489191942202c30a8a6506f603b4623449795de2bb439e967f15ea001c56380b31a522b540a7833f253a5b443fe8ab725e217ec3289356820b29f4577873d2cfe2bd400380b31a522b540a78105324e284c19e8be11c9e4bc46c48a92820b053c94e8a311426125c53e8aef0e7a59fc57a80b3000e34a4193888914960414532449795de28c4b3f8af5000e2b1c3c3878901662b540a787fd0bc6125c5494889acfe2bbc57a878316a62d7453e8a13062e0a7c39e80b315aa001c0a787f3064e292c444883d0b9217341d88457014a52b436c892912622fa4978488994fa2bbcb3f8af501662b540bb8789000e34a4327888913da27bc4ca888b1dce106c6779109224d2226577873d2cfe2bd405980071a522684444880a9b933b6c3554d29a0b22b52444c68f1c0a1e0c5a9883116ba001c1bd837318e649e49378889249524c65f085d9264a22262ec97cf0b561bc417047c5867247f2232c29b0eaa34720a7d67f08ca1e0c57a80b3107e377c8639491029e1f1404a888900ca5832444c46526be2bd23e2c7c508ca2f0c57a8783218e377c70283e314fa20fc1d8864f01662bbc56a8f65146235fc50981771b9252b23e2caf508ca1e0c8638ddf1c0a0f8c53e883f1afe2bd42328783218e377c70283e3107e2d4c0a7864f01661cbc3e2870f1112204c892881691132a9440b837b15de2b1c56a8a132c2e18a40bb89308f8b11943c18af5218e377c702827f0512193c059801f0e2a028419e820b03622a945498ae1171a549c4d1471d8c524d920a7c78315ea119441f90c71bbe60e41f08e05029e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xdca0ecc2f327525cc43f489d12aee2ecc71b89d3177e15f463c859d1a720b1cb7c8b5907421b3c0ec43a184c63f6401f864f09ea16520ecc2cb059222945908f63201e11840ec42f38fd2274c5df9501011b1fa44e88b391766274c5f48bbf235645840468ab315ba55dcb4b8809100a3f74ab1408d8fd227445d98b3922c246ac4ed899513a63efc4528b21117634e4514891d0b063f5404682f2869f2ecc54e8aa1155a450c32d82ec852b0a54158c3a528aa408214ad40300221f9c4e88a4b15ea0a5455c8aa715ae15f432d92d8852b0244a0182bf0ee200443f389db132a274463c8b39176627646d889d3134e0e945258af5015e1004253834f0562206439c83a1079e0f442c087850b662a845168ab32aee0a543db89570a0e156a2d9c78522c5160655d8ad92b122aa4abb863b0c7e42221d0d09d2b1220921a7c6090fbe395cadb91ab22c234b48b88785213a3e7454e88810762565c2c0895506e2085c67842b1a806004457a87710fce27445d989d3177e0cdc1588059195d0ac666e82b1155234b454e42bf8022292ca0182bf04722bd478680af08020d3c42d83a088ab216c40b43a18fd23e2c4e889db1766265441283b11d162ffc52f8a5b228a29821a7cd111e1a35ac3f489d313a2276c60f8919176626544128fd907a20d3c5678abf155a2b748678c07298e115408b902a869f0bb4550974d15850bb67ec8dcd205908e62f880732b5e08e45c142bf8022292ca018091094e0afc1d095af066e02bc20085b3069e095463442bf8022292ca018091015e100425382ed0b660d3c1c782bf07ae1baa1a7cf0d066e02bc2008d110fce274c4e88bbf17d22ecc1a783a50b6643cc657806f10ba20645f88825305e1e4a42ecadf17363de22d9c7e713b626544e88c7913a624645df8d111e1a16cc56f8ad117362abc5608a6f0d5b40cc66b956a8b67276c4ca89d117663e2c41288211fb24b945348a5f14ba296c1e8878b0f0a2204922895520610d3e3f1886715ea3e2c41283b108760dec1c7928a85db17c403982392935004652594030122129c0c585f7002220542d9802f09fe15ac42e88652ae2193c67782bf2e360cdc20087e713a20bb45d9834b071e1ab421c834f076220948f346ad8fce27445d98acf157e2c2458094711c6e3f6464392271fb640c21a7c7e713a22ecc4e9891917d22efc4ae8d1117da20141a78ca90d5a2a7a1a7cbed28522ac455d9473261604641a790ce92bb2c245578ac1257e421c5f6485d902a16cc2b59446902b217440a45b38bee2e0cad7801103161a7c52594030122129c93983370fce274c5f482ed327e25742d98a9d15622aec55f92fd156925765688b09155e2c0c5758633163d16ce3f389d1176627646d889d317d22efc6888e37154a55dc2d98a2b159e2b2c56296971fba4c2c3a688a112ae22542ad90848b67199496c42ed93a22ecc4e98be9177e47ec2d982ed00f2039402c895d2946480c54f495d96722eccabb895d14be473c536495d9c6e0b1c4f391610cca473445083cb159516ce5f48ad116122abc5818a6f0c66474425e8bcb21062c7c163838508963892176cc7916723d4c9078a5e8023062c00885f70b66129c048940314961a7cb8d864930422e0c8b482ed007e159436242ed970604e45ac87e713a22ecc4ec8db113a62fa45df82ed14da29bc52e8a2114b629a498595772d2e2204590895d0ab63f7482342ed96722ecc30482c715ea45841e482ec8b6700445259403031617dc324869f15ea0cdc5c1944d04c61f9c4e88b391766182453282c7079246ac176d1b70b6622320a1c35d06ca04640a140119496500c3f1864f0cea19e401f93e700220a049208b091f1629b40f6c38f07ae3a0a008c3370cea19e401f93e70bee062c95a80110c9e5c6c525940301222bd43f389d313a22fa45d989e7104a07b41bd838f100e4fb43678edc83db0ec43f389d911e2513421c8a5d1442296c1488c3705da07b2a26c3d706e209ec21c54298fd2274c5df9697210d506698e8c74a10f45d4a395047a10e225a40ac3a501220cdc0c588149e1317dc0c5833705b60724324949a994318cc2bf874d1e1220144f18bb3120a352c6504cb190a2062c8238cb0a82b5d3464d4815a1922052a01d4030626292a40ac8152813110c12c93aaa6cb062c19b86c726ca511c33d856b007e2e0cc895403812228c29fec783164d4f9e0c59740a7cb25b401f4f77aeda39ba099c85102663dda9e7c10b1c094f1634797daa7370e3c2e297911c094dfe33d92fe99470cbc65153658cfe63629abc6fb0da61b443bc93dd05c14ce619a91db066a1c040e382bb042a1b4c5c1876b0df61b4416f847d240a007a99ac705324e4d9c19e81c72dce01a4b0a532586f6476a7b1c2c927f90d3e334866b0fce274c5f492c923a2092c31989d1176624645908f6307120d3a7b1c8cd0afe24645df8f62869f092c2bf8c9119ba14340918897231e0d3c335866916410d3e30a834f10494b6663c8fa917662094174888ca5572a743148ab2a517296c53691d114bd4a1e57995cd307d49ee1f783731cce1b54081526f9232433a803c039007603749a641eb877e401c0f58a7aa3db45cc6c451cda39a2afa6eccdd914a5346e0668d1a9bb3376452451eb8e9a2b4a78cc6451e3141ce8398018a3c316b4240912905c1) (ReplayFast.packedGroup 6 0x10e4037972910cd032e2f297fb066e09943478e050d220f8c1b1818500620aac21d884f0aee032c24d85c718e6043c21480d1240a1364369848888530b8c0e09644819717942e780cb23350d8e70283e30d1e1794bfd8091066e10f421c884f055615dc018806f01ca0b8c2e384cf057e1b4c23a8432857f4d640e542658bca5fec04883370b9216f41b185cd093a485c01f86d312da0f8c244857709b2032c21c82ab230620f2088c0110bca024419b87e3022206140bf803104ca10a42e482bf093a4f92214c1850062024419b87e31c0a0aac1f1843b109e0afa132c091066e1f8c13282bfb0ca1c4a132c17f002216c45259403066e02bc15c826508760afc01f83d7069d0afe2f2849d08aa0afc12e977484cb0ae4a0180112ff61f9c4e88bb313a607e40bf85e51496024419b80af0852099422a864f057e093c260837114c9130616389e7122e247215fc50705c509963e085b1093a0d3c01f84c7044e078c1474111850200442f283370fc6044424d849d098210cc07480eb013201bc01f80310556070421c84432ce60f8c3e38866822307e414080110bca292ca018091066e1f9c4e88bb3167204442e5807905ba0b6ca4d806f049e09540ac843906ee0ec413282f082230cdc3f1864f057e381434883e308721604155803100de04dc38995730da6044421942bf857e16041d88f3e8b0310f43e78438857f1f8c57a88672b2620920fcc7e3004e0cdc15f81f9170600442f282f30c46160421985b3007e513435694d100611ab6015938f296116ce34292848b0300442f28281000e0afc0fc8b8305e65fec2d88a4b28060cdc057800d0da6122426785810dae16ca311c0990d12172a2d9c7e713a22ce45d989d317d229940268dc51cb516065ac944d2ac200fc2b393e285e7001c00885b11496500c057834f16b20bca0fcc2bf05021f8c00380110b62292ca018091066e02bc01781f910ce4eac1c7834e8867481490b80e483f300bc00885e5066e1f8c0fc856d08660e3c5ac944d05e65584bb284ce8867001c00885b11496500c057834f8fce274c4e88bb316722bd4532804d858e2c9c4f383c91ea646ac2998fc1009a247215fc2810fc6001c0088a4b28060cdc0c2817f057e07e41a785810936127401f82b30866034490287e713a22ecc57a85b30ada39b428d87d727fa29922d9cb830062070416d4433866e59040bf8011093a00fc15987e303f20d3c0c285e528060cdc2b684330c9e17340658e6d0a265862219c2dd000e0dec21987dd1d1e1ce43c18c2f1d5e2c222c0c1f9069e17942c0856d09ae165606585ce8b0306142f28337170600c42c082e30382173c06593eb242e3bd426a45818bca141e06185ce88ab17942e583d181860b721a7c17f05e60d3cab0803f0ace0f421a7c38f066e0f5c7dd8371044e08c4117994705ba577c2b680d11ad10bce1c7849b093a00fc1eb8fbb06e208bcaef42bf82fe00440038281066e1f8c43382f327c60f4424e834f057e00fa1e8c5e50b96009c06584d6869f500c008828102fe001c52581672ff602bc200849d007e098c57a82e9154a2b5453287e70cc20b1c1e48af313a627444ed938b17d2241c5d98995267e422c1208fec85e70044ab0864f000e0a043f1886728060cdc15f800715ea0ba65e39630857f0e3cbc84281857e0cdc6578771074a0cdc3f1806f05020b6ca4f88190562187c12e96fa85031dc41588280857f0e9422a8e0b066e0ac439c935f074a500c65782db00de2fc40d887e713a627444ce8bb30dc22bd492c9768852b06a490286d103950046008935f2806292c0088239000e024419b80af0802129c14a8d6b0fd20bcc0ec82e9057e0ec41f183e5007e299428f87af0fd2276c4ca89d118f22ce468884a7058e3c2c1788ad5156e335c04381d31142255c1a78025023e44aa1a7c8a1115a1fa44ed8995205601843558cdd069d0afe20080af000e0ba41bd884f13b626544e98d6b087a10ec0b3817f056600fc3ce883b0c9e299415f86ab15423d5456141d9909e001c19b838f17b20f6c0ec8eb302fe002c00483a1a40a0b72179c7e913b626544e98919000e35ac6fe82f3074229941c78bd907b603b41b883cf0872059c3558aa1219e2b0a1e7c27b238d0e863f489d317d2001c6b58d11080258b41d08a9d15622acc66e91d125e2048c25e947287431fa44e98be9177e001c6b58401069e202440284bd210d0d3e54f865115410bce16389d31a222472174c9d317d235ac94588092c5a0afe4ed899513a231e44e98919177e35ac6888acf157e2ab43568adc852b024419b818b0bee21446588295170615acb264295a75653a4a04843d2ce64f6c36341d9871e427a046c38f05b90046bfd82bf0022292ca018091066e02bc20084a715ea0a543f489d113b62ecc59c899503b20234b98985b1c6e0ba48b08d3915422ab4696865b2d82190c320878f235e40ac7e142e9ae6231e45d982e9154255ec56e42e98fbe196c62282e90b7502363f489db132a27444e98be9183e10041a7808d058e0bcc1bd838f101229b20ecc7e913b626544e98be9183e274420081d906f62e0c1c784ef07420d3c404808d058e29b21d0c7e913a6241cb7c82c707923e2c1af864f01da188a0ecc7e913b626544e88bb3183e10040ec8a9d15420d3c32d8c93104a5be41d886d7175e)) (q (ReplayFast.packedGroup 6 0x29f46d88be315c140c642f92369f7b25bc4b88bbf13ee35442cd84611f7940be0818372a05b27d448c89f712ca18d42cd81170c29409e99d8fd91641403eb298d21026a0e7495186d89fdf2ab46b58e029fdb5c2cc4f4fe598663cae4508f2a9aeb35d47a94e4d8bde3932769c1ad1fca0782620c965188119262168ed30c9131eec48923488672d748d386d70daa10ca13ccfed04f231ea7f6c3e1109602cc9e54fc3834a07827c9d02500a113b627695c89ef32c4c3f34f67834620f27b2c38f2f9e59ea7aac12f02b11a3634688ce9e7f0dec1c088cf14ca1a361f58c470d1a2fe2798c87311c13ca6a1696029e4b196c3288f09821a2bd277acef52b193c1600982931e4a023a77acad5000e2b1c76fc651156d3b0e41c883507de1e745684ebb95020c3c5274e0b9c162cbc759c075257216b2747c337232d3a2ec3c9241286a1dc4abe8f290ec62cbc3b28efb00ea480421291d5305e4a9a740caeb15fa49c45814e6da4e22b62197c32f235a0c0a5b0c7e716c21b9272dc38726823aba71bc70d1d7538965df8b5e9c3362a440345c5845a492a132c339109602cc5ec85c5273609949b04dfd864e217c66996f52721375e1968c4907aa453ca894dc58e9a0a7c8f44d9f85ba0b6cc178377200e57ac096800900164812481c78b164113b67c28b8109da114c48140d98da6071c4988d61003e03649c24d61838e1c1419e8211042a09f492d8d21319521265e184c52082212269cc27f1c3134761f5990529a605840ae93d884f3462c05983e11ec9068e01e8039012906860d081a304f102f605e80bf114204749054d17a206063498888689a1b5ab444a45aba04e3432047c177062e16ac04780c099e3087410d90d296f70d0c7c9492f908e4f0a45dcaef15aa2b1c576862d0ca21cf444348579a2e24aa32ecaf315aa284c51895cb14f91406224850116f622ea100c4c5064e468c42b892f04021972677c8571e61335e36b8ee699a717ac42f8c3899970de41418fb2996357d491a4ca9abee4be4a164ca797023e1402c984909d92ac66fc882f106215220c0c181287126fe2f78ab315623fbc53a8a8b1a3e26fc3064ca19a6e31ce4df8d1e98e31cec53d49b7816626dc41f84c515a24f34a484c6982ea05bc606460d8ab21832613c68f2a552ffe01e879d05792fbe4df8dc2978306f4b294baf867654f25cdc3eb22d6311a5acd5431575221e2ac88871a3d2b165628edf14912cae79c835e96230e948b44ad1812a00fcb2788388d5b1ab45244acf80e60ceca24476b89021daa566c5eb171d25de638834312ee007c5f7930523812b2e50b8abb159658945274ac394262b1cb128a4a94ef5b9c8e04a5f832e57da522c4372b45260e2ea8c2692bb26f44c88c6729de3472042c08510e5245e18083070646078245dc50108dd1f1e08287c690bb1b443699204902b205401f476b8ed61bea42dc1bd22491f2694f8fba873f049c7ff40fb8072041c07d800d0f920e7a40ac3e91f651f762f787dc8f9303ec27b902e81f7041c31087c902c6058407d902e8fbb2b540ff8ab68f9340f40b1810706f206bc59547c7a41a2be207dc10706e6446427781f701f600c23e0c6cf2a991e4e3a5874911291bae56d8abd2afe19440038acc8dc7186c30b858b0c5e226235ec1c321e5163e0ba816f0b1d124e041858109251ab653d8c7f15a5124e561849314ed16ce2c28083092616cc8ff469180b23852176c99105d914a648c8be91ad6367c40288090c2a184c3aa8753023211342948f668c9341042e046239d862aca2e5c2d905aa08522d9c9710b6516f65778ca115c116ce4bc89e913ee185430989e70f9116560f294f68b034bb485445079d02284a26acab7158e1af450944c7862228c2260cbb32b165df2244ca79194e29d222acd7715dd10a64c1803087af0e3c9264363a5ae2ba45568d990dc50d3e5888db685e717dc94742bf86065bdc17f42ab8f2e4f546b09724850320dc1bc826582ba4f220fccb9121ea0fcc05340c5948a29245238cd3147d030e38684ce804f2ecc9954011866e0044061818b0bca5fec3f181f90ce6009c3248b831e120bccb7682dd018a1354665972083f3030c40a8011066e0a04132838f03f221440c597fb0bca500c04882bf0ad6478c36287e70c9e19ec4e989d1007e2ecc1eb82ab08722b44584891723ce0f3ca3642bf81862054008833705020994bfd9403327e2a943f389d317d22bcc6eb8aee8557193c33f867b2ed2209401f823117810a060c585e524e5099600880c30b62292ca0180af03f221441a741f98bca4d92061d7fb28060a040fc80c306f635acb2b4111909e51d2061c33705b6030c0178091066e06a40e580d18da20e82065c84f29f24f92061c1f90022179408880cb01860344132817f0d3216547824265818600442f285cf01a2030c00881f90222032cbfd85e501220cdc04c86991e0a14e406284cf05c6099401882bf026e1b4c23a970084cb0cdc17181f900560954127815908720ddcb1d40d18186004408885e528060cdc2e582dd05b6526c06281b10392135422d95a50fcd030e00881f90222032c14085e51496500c19b87e3093612740688265030a00c42e680c3242e070417142658fc616c419b80af069e173404c803f07ae10f421c82b310cd034619b86990b8e05fc0b180e5087a) (ReplayFast.packedGroup 6 0x1fcc423884b01ce178c00f87ef22b6101c0038ac70afe2b5431e85911002053c1f583f107e660eca7b89e905fa2594a6e859b00b237ecb22414f855e1fcc046884b108e178c0738407000e2b1c56a863d0b22200418082ff0146170c0ee803f29ea5db41618105029e27a44f589ed262a1c744cf8db1132a3cfc9758fcd03622dcc509860d17f62a42157c08d055e6414a7c8df4855f101c0468fb12eda178c0738007158e15fc56a863d10020414157814f0e3a166c161805913d227ac19382df133e36c40d88d1f0dc22a42157c5e3174a26cc38a8e050b86459a073c08d0bce54c404d83331f92039caa982b51f01039e04683331906179ca98809b322e388c07382af0b9d101e20383271dad101e3678407020a02340038ac715aa2bbc54994df15d9101e497808c82db211c506408d811a2bd456a816d0d462b1c19386550c7a10b44128fd926761dd44c786ab1f7e101c45291d1116211523bac57f0c7a3592216c63d085911562bf89e913c627b44b28905132a166c30a8d5d24da0114030442d93ea27ec4ca864882db164450f8ad515ea18f42bf8655085a05b45d98905104a18541ab888c82db023456a863d02d910b656a8af50caa15fc04682e50c7a05140b6c96113c620241bd832726f105165d98905104a20847ec86130c2a05142968c74817318f4631408d8b22287c56a863d15ea02344fa8be9100a19542bf89190c26140c404824b0c2a04644fd899501721b6c0b6842d089200a449e845508d910b604689f712ca2b542bf959a82db02344fd899513ee25944fa857f01722b5431e85990c7a2bd45f488050caa15fc48c86130a062024125861502321ce422d88951bfe232c0d486d111aa01041a980f702da5d32046cad515ea195421691cf00b22bd4bbe963106720232249c045022e03da216caf50caa15fc31e896112ca24144f488051012092c30a81190c26140c41288211fb2051429688a2817302e43518ac714962b5457a86550afe18f43ba89f713ea27ec4b28be91232265440282c31012184c30a85030e360464125842d09251dd656a8af50caa15fc31e882513ce0ec4532877512c2259448289e90c2a2024076837b06e51dd656a863d299a2a4a2d9c1051b1e0b0a249ca911aee1d6a216ce03152502e656a8af50c7a16440668ac70caa16cc05c85b315aa2bd42c880cd158e1954532977f0b66346c2498591019a2b1c8e8837b085a0cfc6cf442d8b2203345638ad515ea47441bd8d1b0c7a0b0c2d9842d0caa1dd441286d7076236bc1b9822d2bd6492a2d9cad5092616cc3848b969a372b5424985b30e122e5c2168ad515ea16440668ac70caa634cbbe87758c7a16444fb89f513f625c44ca86b90c931aac0bb974c885b2b5424985b30e124a7440085e3085a19242498ad515ea16440668ac70caa1dd45dec65d14c91dd632a863d06965df44fa8be9100a474450989fb132a27dc4b2857f205a16646ae85bd8a1a51ca216cad5092616f42f185b315ea16440668ac70caa2004525842d0cba29f45329327265227d4bb68be91f4e084a2dec5b30e124a722d9caf50b22033456386550b8216f2249c591019a645c249870f15aa2bd42c88ac70caa16cc72983431af21dd441283b1177a2bd432a8a651dd6279c5278a492102290a5decb29071e57acb3d47758b2227dc4fa897117d247b47a845b395aa2bd45638655322e1c3c31e8bbd0bc61dd45028a3d0b6629d23bac5910ee9124e56a8af50b2218f4b7f8d1b0926033456386551a3a28040bb833d264a362a68ed32713ea2fa48e8837b0dcd124e7298af50b22281451e80cd26ce124c53a4d1b9002346c4368e7a9a372b5457a85910c920d0c2f18ef5019a344431e86cf31aa5da25a4d36110960cb460794831892151c9eb4a1f819a2b1a506cd1d181d12be01484ae92bf0e147a248558caa368c4f347e18766100400f830d17ce2bcc26288550fc221d63698d6090ab0c341d98be721111f8654986291b8653544c8454f80ca17fc577854f067a1fec41f87748a9f29941d986290a9e282c5458a291b8616de83894ac8a9f18a482f8a128857017c02d862902ee0c342bf8e6f17ee4d042868c7705921f82098c131032902de5798855208e42144af8c55211210ac05b41cfa142145cb6440b7952602cc57a8a650772421442a84c51c2204143978ac7016e30e419385df039e4ffc9d39235272201e40d890a9141a16dc51441cf90aa384461c85df1ce202cc262810515ea0ee4b5f89f7039e2a8c5538a9d1b9621d451341cf90aa30e42ef8e11133e073c55a90a31571073e42a8e7118721314a0e40b78166215470884c5020a2bd42009085016e1fec2ef8d1b13ee24342009598816f02cc42a8e110e5e2b1c262810515ea29941dc8401210a0c2419e909f149a29045008a1f0afe0a7c6e58013169236ac05b89f913fa1d0439f8db11116227444b87bb083223942db88f10a9e05ac0dc81cf1641427e0598af514ca131442a8e11020a2c9c4fb82c711aa1cbc7ca5089a2022bca843c585156d257e579904714fa421c4af8ae0a10f5e3c07e91571a2257cc8aa83a506721b6c262941d1516314454e4b3b934a22343908723059a138426e821b1675421642a96f4a08f2bcc98186978bea1cb405988550bea48c4387870315ea13140328e112d1a1a5a81ec9f915da))) (q (q (ReplayFast.packedGroup 6 0x2adc4f489ed12ca25c44ca8130829f02a456a808d000e2b1c0628ef500ba2bbc5328a9314fa0e041e840a995aa02340038ac7018a3bd431e9735015217ec6318ab7011a5cd405485fb000e0314367810511762a4a054c08d2e6a1f1456a8007158e031457785910bfe1c0c55b8a1321022b8202ec0c515de02341328a7d00ba20040468ef501ce001c5638ad50c7a164455b8a93158635dc1e8833f13220dec34882dc80bb0314046826506963bd40738007158e15fc56a863d0b2202a402e98d30e06058c2cd859900b2116c0a7816512de25c45f489911b9a587c4028aef196648fca39873d0b5d05962c8857f0c7a200435c8acb09a2263c2949223156d053e00e929328910176062810501ce3bd40468007158e15fc56a863d058627a44f6896512e22654577805d0bf60cfc55b8131a3fe166c355807900b2059c072405d8c7a0b0c4f6899513d225c42c886b9029e32cc6ea805d0b5d02a605480c5011a09940738ef5000e2b1c2bf8ad50c7a164438d86d70d9e0abc09881650b36166402c845b05ba492c1709293005e08b412e873727c250c485c885882cb0314073808d000e2b1c56a896112ca31e44f4814f22e62bba054c2810d9e023414087a30f4200fc1f78591000e1b5c38d826501ce3bd45638ad5055e04c4756837101521712098c591069615fc31e837b253e202427f89e913c627b44b28971120a26542cd85990d72184c30a8cb320d63fdc2249346815304c4af581650152580a157c6d70e3603142fd8aef067e56fc4cb8059240a1114046834b1dea001c563857f15aa18f42c8859b12c22efc4b28c79120a263c4f48dcd0c26185455b92f123a212f47f4934728e50a060628801011a09940738ef5000e2b1c2bf8ad50c7a551414085fb31a60cfc3bb82c32eda1ff48d389e9228e4b9c95a896509b61324266851d253e5402140c783018a02341328ef501ce001c563857f15aa18f40b1859b00b20a0419e947b05be0dec0e38d8b14fa05dc0b79895159601745084281811a001c563857f15aa18f413281630b3601642cc845b0f0603144008ef5003a0a044179773085a0abc3698e2f28da25bc4c784d18d5232cc2a58d4920a50abe0b18591018a3bd4073808d000e2b1c56a863d05865db44f489eb13da25c46d88995055d10b60b18591018a039c77a808d000e2b1c2bf8ad50c7a1c0c3f8976d1aca25bc4c789bb055f1ae45778dd50aa249b45f58cb2850355149e58ad116f214ec2a084d309a21c0c3fa8777182e0b720b1c591018a3bd40738ad50c7a25845df896518f2263c4f486b915de1aac9619894818b02344238ed1018a63943848e01003a1f142168ec31c120abc7568163253e0e5c41b82810ada61843cb82370a36003477184d2885b023442380c51c021c243e298e501ce2b54199c33314c9101e423885329162dba199c63d2b3e27a4c1e42af908e3824761870916de4f242b39506818b02344238591018a0abc6ee86fd27310abe04680c51dea211c0738007158e15fc56a863d156e2b845498e030e8625845768c79120a32043cb8f570c2620dc19f84db02c62dbc15787390e6e5dd436b824d286e0d9c62842af95c218f45498cdf1c0503160468ed1108e039c0038ac715aa09e46bf8a65018a462c3cb8a23106e0ec41578a12818b023413c8a6501ce001c563857f15aa18f4199976d27e20312199c08d04f229944238d7f1da2039c0038ac715aa4e345118a132e6e0abe5f38a7c84f3211c0d0ce0929f237ca0a7cac51569045650393551421039e0468ad50c7a16440738ef5022a06842ff8279055e0ccc08a814f011a211c07381a10b2217fc13c8007158e2b5431e983b23a20dec3464333822a053c3f981a101ce02340038ac70b224e9c19991d106f60b74373923525f23ca2199c115011a039c0d085910bfe09e477a8ad50c7a0abe4f489ed132a1aac6598de11425053e193808d01ce06842c881150bfe09e456a863d25521fe438187092722053c0d8842c834304542fd8a9301ce3bd40468007158e2b54157833307a2068457043d18c7a53b46bb433381ce3bd4046800715aa18f42c8880106f60ccc4238aef1aee26448218e1486670abc0738ef5011a001c563857f15aa18f42c8880106662bbc6bb8991131e25c42948bb886670dec19987af02da29941c081a114f60f8462683d108790abe0738ef5011a001c563857f15aa18f4701896112ca24144f4861522e62bbc0b68a6510120d4c4464279865a212c8fe870904f106861998aef108e3eaa08ac115011a57bc0a7c0071e7e29f208ac14f15de02340038ac701ce3bd42bf8ad52bde47444f18115111904ee79c82d0822b15fc31e91d113c6241430a804f0c2627b44ca89e912ca27ac6c5859b0b32154491f81150276112453e845524ca22b4465894d114221cc24984e50f120ed40d0414f855e0232073c08d029e039c157c8471871039e046814f2bde039c203800715aa18f42c882af225a0c9c9c881b10c1a29f2157c08d029e57bc2038ad5056a0abc19887fd011a001c563857f15aa18f479f91d113d225942cd80592ca62f040fa8b9121ea57d46fc83f1093e5822157c14f080e1c54630414f81ce101c046800715aa18f42c885e3055e211c42587f3029e4e440d882b50c1b3cfc216c947101d0ad65408a7b26aa29c20a7c08d055e) (ReplayFast.packedGroup 6 0x18cc2c88d1103524b243a68a971576119c6b9925e835327a44f189651766552492f8cc082c727a44b28ae1015215fc319949c829f053c55b415380860bc20a7cac70c6601742fc833f0ffa02cc01380a910022bd43328c8502a627d40a7920326fa07ac51f41538c6616445f4891923a2433c1bd80ed1b3e0b6c7dd8373040a468208acbbf17d21ffa07bc02715de01740598591019a2b1c319802715ea1b3c41940a58afe2adc3328f5717325df2013c05d10be009c37e8e710ff21644369938d171e5bd470980b30d9e1b4405280f7022a054c0b198ef2c89058eaf5800f0ef2094421b92c082a700fc1fe90ff0d66003c3bc8ebc822b00e4a4b95070ade559c94f934d02064d5c12797c281ef01740598027171e177c42f86fd1ce24e342c880cd158e18cc2bf8af514ca29f45fb93f713d219948d988d4814b009c367805d01662e3c2ef885f0dfa39c42c886d3271a033456396f515ea01e4aad80ab0072057c7d9968d21522ada013c05d10be5bd405480f70bbe30e403b8027014a00ec33f92e9113d01de2e785cd0cf64ba2013c05d0166217c07b85df187201dc2c880cd158e5bd40548af521de058c08a803d00724ba4a2096870b920b8436c864f06f647444f18bb3004e2094118981e822b177c42f81530ad204520b1c85f0bbe30e4b7a90ef1c26078c3fd8c6b01660b4cc1781cb06ee00ac12a83f722061f0c2b4828f022b4ba401f90d9281503de02e885f2dea384c2c880f7022a0c9c098c0512ad1045603b813081ef02a42c880cd158e18cc36b80f680ef164402e80cd158e217cb7a8e13015202cc57a915700ee06a436b8dfd2eda045203bcdd10b2201740668ac70c660ce4059857f22ae35944fa885f2dea384c57a899700a2016491a93170e7201dc0b189e9039634048e84163805e0ae4b978163076236d4ae24251805e357a10cd7b515c107dea0791d082a707dc33f86cb02a617320fbccad007d058e35f856f31c104c6054805d10be5bd42c880cd01662b1c57a811500ba02cc42f8591019a2b1cb7a8af500ee27dc098414fa1ae5de2098cab725da480a03bcac70c6615fc054859100ba02cc57a896512e2166c2cc8d8900ee119c3ac805b00be235451f82c922910456319857f259227a44b289710b32340c6c440f795262b843a18aec81cf00fc2b4867b1f9503163328bb3120a301c8138615119a03da054c05d0bea02cc2c8880120623054128408d865a0f546eb830105fe0e4c0ac81f72386078202ec0c515de01740468ad50152039c99a811526aa2b8208ad7b71521039e02e808d0262462c0548ad5018a039c0038ac70afe18f440086cf056a1c5494e8a23022a37640bb95e314ca084c1bd816282632bb4062810501522b540468007158e1cf46c28a928153017404685e32e6a29f4046805d0bc65cd460a8ad501ce18f4098880913de222c05498d31446284c0bb96ce81532b54046813100ba178cb9a80a9182a039c570863d101227ac6d8814f0d4a058c0b2ca4b061628c20b1c63d2bd220220a7c74d24d104c60548ad5011a001c56386570ca615fc1bd8389070e04c48b989e913d627bc4b28db111161d3431e859b1e32016444a926505ba22843de87b906121a9413b8418826302a4327805d0bc60dec046838114ca50fc0038ac70afe2b5431e814f0262166c2cc805908b60b8416e833f2526284438181c927722cfcb318e728263053c1c38389011a01742f19735182a129c56a8007158e02a432b865301ce259c4b5896511e2222c4f484bd112a2284098840f15c2634c50089ff03a63d6a098c163067e04c20b1ca01144664d20a7c3870712023402e85e32e6a02a460a8ad5000e2b1c32b80c501ce18f405781771446053c4b58bbf12ca222c4c789e90d62201477f993514921b3cb30414f80ba178c60a808d2e6a039c0578a23003a2b540bb838707120e042538007158e02a432b86530afe18f42cd859900b6116c0a7897d1232222c4c786b10a963bfc7d799350e0629220a7c57f0c7a058c4f589ed13562654358855710fe053cba741638afe18f425e92c310fe225463b88d1129a02e600284e5235102a6054808d04ca29f456a80b9011a039c0038ac70afe18f46ae8991131e26644ca896517d22464445859b0b3210ac52540b9942602a456a805d018a02340038ac70bce058c0b2821922e61d344f58db1017256fc781833f0bce09943c1843302090866570816580ba4a7419f85e7015202341328ad501ce001c563936731a665043688021005a453490281c305b60dec1e88f5882c702a4046826514f904c68318ae081532b5402e80c5011a001c563863d0152462c3e29735067204142f18a9307a2221c1bd98652ed902a65328ad5018a02340038ac70afe18f40548d770d5215442ab813113d227ac4f18965135624142cc86130c2a40cc22480f3029e1d340b281050e3613940b1895482cb15fc31e89e3120a184c4f489650b3211248198165112a253479784e482cb15fc31e89e3120a184c4f489650b3211241c1816312aa13946688d9c82c718f445a845514f9053e224846d126a24f44a688a1005213943c482190eaa1c8a098c08d000e164440092868153263c5f497270d9e60ea02ec13101522b54073805d066504c60a780a915aa02340038ac7018a3bd402e857f0c7a0cfc2fd90633076)) (q (ReplayFast.packedGroup 6 0x610c17ad33f1d0d09d613a88ad02a601840918b4a82a7011c0a94275916e2284832827505e902d666e80b50b063f023d5d12927d21eaa5cbc3b924ea10444668897047a40425c7c32522524fa49df4b7987722f1c93b904a96e70e046738c0a96df5f3c3788ef2967b1204be8458f8da621748d6832518f5012616383b313a627444ee89071672222c691835d06be1054209823d0092163a59dd1a51bf2026c347964295a31b44b804acb864a0fac9f48c4702b20c02562c899229222c42d74017971a44ac00b841103dd28ae03995e4943f0a7c60c8f7306f650bc68587bc828749240a14a0d871e0b8416e8335039527fe36b86d50e6a14fc29e911f06ed2756021887693671d2c1248eae935719043a48d8c8f3f1d2c1c18eae8197213c0658e050f3e49f2065c84f24fe032a4ccc5a51ad525f619091a517a610e4051818e92db0c8417f496b858e3d224b3c12f001123568fa8418913f06c437080bb8e724dd203fc16b00fe02ea431d695070e41fa42cc5d529e120ce8bd95f8839b277444589d11672274c48383b30399130e1928bfd2bd647520e6c2c70702385c780835d039a130a407c0dd0fff3d541bc47f9873625fa3fac3b121391fce2b886ff0fa50f8e43285690ade00fc5c1896d07c60accb7747f185760cd421d4245848a3bc23e2c757112d1f061ea87c08f8757aca89417d86b605f23e0cbd3255e056459446e78fd2276c46488ed2f05107690080d910ca435436186e7083a4da43bacbf32bf11d0e16c85a88dcf480415d843b1ffa46c4bba45ed831617b486a960e8d7f00846b846b9a14e22841e546b39cb25e22351c2bb18011a460e382508d1b0ef4590460da7b621c2177d34f05920bba2fcd4cf002117d6091918e8be33d541b845e788c23d8c44645c593a231e44ec8db11fc24bd471491168b5f1674aee80608aaf1fa44e88c072d2e228a176cc1f01ee0bb2294d7cf23c1134648e82cf167513363c48b208993274c5f4813d1cdd12fe31689d487df18dc1f7445590a626da21bc99113d227dc6e686a9100a20248099564886712049b7442da8d632d2215d80b1679103e515800714710fde286875a87df25e44f490d087cb104c09f841a812f15a42b788652ed62e0c5e78155031230f404b43d19d4e3aa43e990cb097e00c42748548868f489454e433391420e1c44a417b82f6106a178c31d1f490abe0c58325071e0f5421e886528d1094642e82de849f09545788ad504a2093c3f489d117662f5c563904b0c9e562c15782b58bca5e72157c6d30c3e1b44140d01b242e174a12acad531a65e840668a93154a2b1c01386290caa2bcc03284c514ca2bbc2ac8f1484a3100497696e104a22bcc12a81a915e1095656a840125da5b841d891a504a22bcc55b8325327e1f8c6c18aa5256612042f897ca84a30c94c9f877326e9093e56a8401049e2a94157825104aa2b1c7ca83b125da102c14086290caa46940768ab70c2a413464a42af849e2a94579972b004e2bc41878319149628c40e38ceb2db90a061d88bfd2dc1095656a824f154a09445638f950c52195412a8af1098a634c57792bd15250956314830f06322f5c5258a31188227da128c24f019a2bc41878319149628c442e9890849f2b3cbd08a3106322bc2109c4c515e508160f580b315aa001c5638aa5040a18a40138ef515e6318c41f8e7d26f50816552802715e620fc6bf41f58f4638120f5ca7d15de02cc56a8007158e07ac55280270c522bcc41f8f5f020a07d450998e71b0e28c454994271afe2ada0fac027000e02cc579883f1ebe04145638ad50c522bbc0fa8bdb17862a4c5188db31b8507d60598ad502ee001c0138af3107e3d7c563862915de3bd49e586ab0762266444593ff295a28c20f5ca7d2f42284c0f5883f198d07ae0598ad5000e2b1c579862d15e602cc56a817715de009c55281eb0d56370c77a8a930bb23faa0f5caef131e2fa40f1c6cf2f5106a601397a11549058e0598af1000e0f6c1f0816314ca292c0c582c714260c540d48f95163506a60598af1000e2b1c81c814e82c70f8c1f2803f0ad24f6c42686c8829f457455b41158c5a363207bc9db132a27445d9966c81b30c842b785691ffa5cba026c9d116722ecc02689d2815305d46c540a58c82441203bc5eb306e1f047f386d32bbd01765528027815201742c8802700ee17e4ba1833f15de0d1c3fe80d9014a1b5c36a9205019a1c5416f814f03ea0cba06cc05d00ee17e419f87fd2e86009c05480d92c0e03da052c05d01662bd4013967f0b220294066805d00ee02a4013834701662bd40d48ac6814b01740598af5004e02a403b83470b22033481d90d70b6501de08a80a90b22033456380770c6615fc0f18591019a2b1c193857f01522a4c8e8837b18a22b8203bc591019a2b1c3198115004e01740598af502c64744161807706f60ce419e983b042602920b1c1150b2203340b18ac683c727a44b2949d15c101de02e80b315ea045405488010b220334563857f0c6635944fa8a4b23a20b0c1bd86d70daa0b7402c95eb2c0636fc4b0888d058e29941b983b124062adc2ef8076822b0174054802701b2045436886d303c60c9c0f540d990c603620f5ccb1156d078e02e80f722ae2ada08ac591019a2b1c2bf805d01662bd401386cf2cfe199492f89f713ea25c408a8f568353) (ReplayFast.packedGroup 6 0x2b84200805514960efc1a289f501f60dbc03bc07700aa292c06797a109a90dbe02a80cf14965e8455b8eb915a903ee01380cf011a01543f187c7154a2b8456697cf2f422b54a758ac7015703ec36980ab0da25d5a1a2c02700aa033c04697f1154a5df45708acd1de909e64b8890d0a0d033e3128ae1011a033c13c8af500aa0d14262862515e623dc2ec976d2f1a27d4bbe864f16fe52f45c08f85256601d45dd944321de11ec41983f906de00c21a2c8f7019e21841a248f7819e235e2628bc2868b033c70080551d1212ea067cc55068a189456a8ae1011a18945ed976d019e001c5638e6f13d2267cbc540cf811a1894bb68bdb019e01545258af511ae2b821a2cbdb019e02343128055149602cc05b8af515c25db446b40cf811a041431283450bb2177c2f180cd249e2bccae48d6b004e033a1a2d24f15e6009c552978f0c4a0994046877706622b1c1a2808d00aa23dc7f18ee90d0a55841c882272fae0dc247bc05509750cc6046810515e65db41988af49113009c62a47339552240455046fd80ba02da312c065178617647f386d30bb21894b0185a88c4b17645bf85cf0a86410425043458be63e3c1a2459794ea19dc50245819b362aca2a3c6a90d56156447b44e38e7631ca1b4ca89095a2a84554808d020a2a9c0668ac7251254244108af313f239fc6d89634811b01945798027011a2a920b6ca730c5229e2046c6d70daa1bf404683692bbe05b40818b4315ea01543c184d5149502360b6808d0e650db62a3853b0d890da636b816d011a2e0439986d500a505b636b86d52bf2019436b86d506da05b4b5d964482db17ac2ec8ef5011a1b5c0b68369158e015436a86fd06da08b403c80ab02c220f45948af500aa292c2c08a751d1a2acc5b58c7c86db1b5c36a805302da08b4367836b24950da6118822d01f6531401f853f305505b604686d702da1b54029837882db16a42d685ef0d9e4022046c055011a0db40ad86d50dae014c367836902da16a42d685ef2011114622885ac86d3023436b86d500a60da4b3d43319b222b5217fce6b15e9023636a808d071e5aecb3d408d8daa015436b86cf2d7659140af808d02da0bfc116836724950bfe1bb873728be4a7a0b6cb43237d023639a8377253e144c2d6405580aa1894193808d00aa1cbc5ed800702da41042f787fd1dd21c2401787772aaa314c1ea9483292a3b4a0b6c05517b605b45f08b9d1f0905b65ed805505fe02340b686d30da255a4b0196270b5a2f6a17fc5eb306e2e743fe416d811a01545ed80fb2ad205b41d882ff035a1b64bd0942c82db01543978af3000e2b8477a976d15ea56b4735899b06f61b840d88d20811b02341d88bdb29720cc402a816d17c21ff42f5800715ea03ec2cb888909c656b44cd8d47035a1cbc57991412bbe0da4368976d2dba1fbe0d8995689c748a48a0416d8e0a1c2c70f408d89c60cc402a8bdb01f64da41808fb32bbe115caff96cb2451015604683eb182a0cc427197e7060201547d98159005604bc4904055958e0154579808d02da2d241f58c1506620c0403c8bdb2fce52e405986d50d9e16ccb8091ad013a580c77a8379188e007c5a1892506f620dc2d685a908b61fbc10a81b1187252fc4e3874d1ff130e640489e913da25c44ca8f111965015602a808c982b633404683eb01662f6c60a8c3918824644afa4c4198825c0491484532a4131061bc91191f6638bc7b34c39811a0fac5fc4c15811a05b41f58c15060e35ec73a93d9025e3b240044c15811a0fac87a81ab0ffe39d237ec5f322a5128e4ca823f9a6e29f20a2d0b115c102360468c5481af2bcc2628af5020a40f4bb4408d89460234367832d1892520c1ea80d70da25c0466540d7835639d41bc955f07260022046c4a317b60b9406b8e53168e218404640d789460cb462480d7158e2bd47b88ad50c5a051411f85b38daa5ada0a2c32d18920f542008af505ca0d2c55b85b30b0a1b540a289e310120dec73397012a25128e06b8801158e2bd45ed84a31ee229f456a886d0c5a3cf450981770dfa2adc3558991131a25c45d9920f261a56aa37ecbdb01ae2004251886d0bb230e2251c6fd01ae2bd45638bdb09465e8456a8655158e5db4a75898f0c5a2b846e48ac70c5a33844f689952199302e5f48e6f15a9128e37e80d710022f6c1938c5317b61b5406b86d72d76251c5c0947b0d26128c94f8c0b013a165c75484e90ac61522605cbf917e70da4b2246fd8d9e035c57a8ac717b61bf48208ad515de2bb4a848a928dfb2f6cb738bdb0dfa2fcc2ec8c6097e72f6c37e8889064e1b4c91a8ca905ba495494f4b6b93ee27ec4b8899523fe32ca06bc0d717b617ac5b549f1864e581c63040d795c2035c5ed8cd315dd035e06b8af517b617ac3a689f1273a2f9c65f8bb321552f9e36a96bc93e31d3457a87af01ae2f9c36d8ac70fc62adc51889f1128e1f1a06bc6db17b62fcc86f85eb245e217c06b98930b4a5d6c95d4bf397b617ac9dd848b2eee00fc1f390f531ba0a0c4074be797b6437c53e4bdb80ca2f0a5e7cad5276a2a925a2c6d51961015641f8b4500a92f0e02e8af280ab131441f8054977318a45524ba5af9e1be25ccd6c715e92d2e3c49922916f0c0c9ae92348df316b48f084810df256e22dcc6a90b72148c85f45839142160c6e69029112922b601d986c8b07)))) (q (q (q (ReplayFast.packedGroup 6 0xdd453b82f70e1636a436a95f70b5a233ca098484880f0154b8b4375811a3bd457a805514ca039432e40c795ea0154b468a23018d0bde57a8055011a0c2419e832701665a3477a80c785ee031a1b7caf30426001c563862d108e0154072808d17ce176477a86cf068b60ec4f689950a8e2bba072d7a101ca2f0c262820483f705d4a7740e58426023402a8a6515ea5e840668ac70caa07ecbd08aa500aa084c57a80e531a65e8406684c515de2b1c32a971713f62654314993081cb2bd410980e52d96645c563865506de1314bd0834486d30da4563436f867e02345799035004e17cc552412984262bd4b658ac70caa645c046805514ca04a41b484c503f707ec579436984262bd432a8345aa222a92072c94701c907ee6b5802727ee29ca072c1fb00aa299457a808d01ca2bcc0138ef513e627d45f497a1019a29cc6b58bf681cb0154b4681fb15ea023419f8213098a5e8457795ab019a27dc4fd8ac71e1a25944ca8aa5156e18a46bb90a91a7e1aac549807900b2059c2fd80e483f701545328af5011a084c0fd8a4b2f4203345638655154a15fc79143318dc618ac30b43178e5e39e48918ac70c521a6a185c72319e21c82149caf3004e023402a8a652c265742142caf3004e084c046805514ca2bd443687f71f0e10c45399017141109e635786ab0c525eb2132c997195248d20fccb9103f23fb2110c08d0142176481a4213811a2b5207dc7af268a07ac57040cf853e015453294ad12e60ec41dc837b070243d457a8d2115e63f0c14590c6816f02cc010808d00aa299453e8ad514622bbc5498559053e02dc07d8f97019e284c4c889bd062e52b40bb8dc112e60a4c6ed83b707724d0499f8d37024e3c2432988a281f724ac067c8ef118a02dc5498a31011a2b5453e80b300423e5c1938a1307320c5c0bb8013121d02de549808d01662bbc5188ad514fa01545329737016e2bd40f5871515c2033c494892d17d236c45ee8b4d253a2bcc3c18a1324d6377a067c29f20fa4a7450940b7946229f4525830b00aa2994b9b80b315de0a7c0468ad5016e41f4509825532bd02de02a8a65058e249c34a8bb3019a5222059c4c515e6009c55284c515e6023402a8a650bb25e8453e8ad51462284c18b80b315ea3c2442395e321d902ce0bb831700aa2994848892b118a329a046c6fd00aa29940598af50bd602dc42f87f70ff60c24669833f14965a3404680c7121a27dc71f864f013e4e72063c05514ca292c1639266816f031c05b85eb252224c42458ab6816f031c2f58055252224c405b85a92e7660da05bc05514ca02dc0598af50bd6031c4988a7d158e0ee490189f517d22bbc5ee8ae0818f031c53e80cf14622bbcbd080b315ea015453280b707020ee42f5829f01f631843798ac7240627f44458413062e284a07dd7a10b62015453280b7070202cc57a83b91496288c163885712f5031e067821315de17ac02a8a6501662bd452582c72f42288c05b8a7d07020ee407d82211452031c7e897331465088602a8a6501662bd452582c72f42288c05b8a7d070225ec34a8ab6842717ac4f840cf94fa2bbc109805514ca02dc05980cf15e9084e07d85eb0612576a07dc0fb14fa28c418b8dd281f702dc0598af5208229f402a8a6515de033e1c083b91462371457040c7818e1b3c24540c78bbe217c876808d90be2f7ca2c82e50bb216a47c280c7097501de02a883f08a901ae66b8b8080cb02cc02a8c81108e1e5c20386cf106e176470282852012169202ac07714fa015405b80272f1e2a9202ac05500ca218472984c515e6033c04682651daa0e3c19c8dd1271a2bd40d8967b2eda60bc57086e1133656b41d8843d06ea05440d4406580ee29f202ac07714fa019407d808d1daa01540e3833100da2b1a02acaf3011a033c77a80fb15ea5da44fa8be900d60ce410980550ff901ae013808d019a2a9c3998a9e80ab01540678af31dea023407d8aef020a2bd4bb489f7156e084c19c89f91b6225c45258c1d003a0884820976d06621ddc50987b7158e01ac72a8ef88443023408280cf00aa292c38a8eef09a9084e579802701f6033c04682130fba2a92109caf3004e03ec57a82131eca0da2109c5ef0b81069e0d386a0835303540c740fb819e023442583db279501de4448077154902ae7d0822080ef01dc0468aed01560414577873b03522b541098f0901f62f8c4dd94eb18a903ee0678ab704263c242c28af5035201dc0468aed01562bbc39d827904262bd400381a915aa033c55b80550bde481cadf883f01f509e60038ad5019e3bd4577808d020a2adc02a8a931176347c57989bd107e25c45b88f5684270dbc0d4c077011a2bb40558aef0e76100402a8a4b016602dc57a8b69077e2ecc6e590ab146102ae0678ab70802015452580ab0bd6217c91787fb246e28c41848c8d1526284c04188c7306d02ae0678ab700aa292c56a80ab15ea31fc6e940ab898a2bcc0678ab700aa001c0d48ac280ef1004067805500ee2bd400380b301562b8455b8ad503d6377426285f301f72b0c57940ab80ee2bd42008aa515c2009c10981ea80ef3154200805514960efc1a289f701f60174046976d2f42033c055810500ee2adc77a82788157015404680fb2eda0174bd080cf2f9e02ac02a80fb00ba0234bb68acd15aa5e8406783f995862ada07dc027154a) (ReplayFast.packedGroup 6 0x2a245388a95151a448c050883f1afe26dc545851f1e4a3cbc4c689b912c23afc9368bea814301b40668a8d158e015c046805514ca2bd409492811e46292a03bc10515e657240138d85151101b6bd0805780ca084c02b80b300ee02dc08280c700da2b1c06780a115e613b45498d8515dd033e0598065016e031c0368ac7020a015c109808d00aa299453e80e50ca6195c0678629058a18bc5448aa715521cec60687190615033e046806500ae02dc063821314fa04140678a89095a2a9c5048aa31552138c6e040cf842602cc03280b7018e01b4563805714fa039432b86530c9e0cf403b80cf020a015453280270afe2bcc41f8ddf28ca4cb46a087fb102e55141468fc5006236f427f900f036203ec54b8de315c903ee2bf80fb03d6378c5088dc31322264c4b28db10b36017cc9940fb8afe03ec5038a9515221b844cd89a3134a25a47e7830a81f7442c68f8bef142103960598057067a01dc05b80c7019e0194036821301ca20fc5638105011a03ec3148813095a282455487390f6e05dc4e1899504f103ee109806500ae02dc08280c7016601b407d8c63158d07ae8918a9681f72a245538aa315521cec44340e5958e084c0468af32b9235ac01394eb131e5972067c22108a902de03b80b3011a015453284c51da2312c2bc8af315ea10c4066802714e64a249fb40778166015c00f8065011a0154532807715ea02dc06784c518962bcc2ff8a772eda4fe2067c07700aa2bd405b971713f6265402b808d047d031e0598057003e21d205bc08d1de901de03b80b300ca084c0468007158e3b4453e80b715e63bd4316836f2dce5724a75898f275902de03280b31da204140468057000e29f419e8213107e39443fd85ff10261ce405b8f251526328457740b7820a084c0468a8b156a2ae455d89bf1312347a03bc065016e2bcc03b82f6816f292c109805514ca29f44f28a128167015c10980c715e602dc05980cf000e03941fc8a7c81cb01940638af3016e033c497976d00ae084c0038ac70c5a0234059836f064e09940fc81a51a420dec40689e3120a2f944c7805505be01d41d7823b032e3bd45328cb30d563b1c35485851db6349c28286130c2a112479c40cf80ae031c05b80b315ea023402a8ef5177902de0678af500ae01940468055016e2bbcb709586819f015c04680b701f5031e02b8065018e033c05b8076819f0154032872f098a141a063c0650e5e13140468055018e0c9c02b84c5172a39c202bc0570e06039406783271ce241040668375098a4542072c0570e060cf49488e7b23b6071c0668eb106e9033e5118a4b00ae1c0c109805514ca29f45098a31019e2bbc48881eb156e212414240cf898a2bcc01390411549015e032821300aa299453e8ae11426033c5259737061a03945188057098a2bccbb694572bc63c2202bcaed020a2bbc02b8b7c81cb015453282c7067a4a4472780cd1f2a4adc55b40cf80ca2bb45098ae114fa084c046805514ca0c9c06792911c9e03345528f951dea2b1c1ba86291aba13144c6810515de1cec79740cf864e2b8453e80650426023402a8a651462033c57980272eda0e0470c8aa5053e314ca578aee819f28c40328aed14fa084c262810515de2f8c6dd80ce80cb01945528065019a2b1c25d848b01ca101c14984d51cf603341498ac709aa131402a854710a616dc3279465106a4474327808d167e3bd22dbc2130c5201545328a7d14622bbc50997370b6e35722a7cb1d14f5151e02a8507811a315a26ac57f042618a402a8a65149620fc57a968d0caa215441289f712ca24342cd91931ea512ee03280cd0916039420382930d9e292c5638213011a0154184979b144618a42bf8e4f1cf620fc57a8f0d16a22adc7de96d8891729f404680e500ca033456384071496284c2458293098a084c2a78a4b00aa299410987e1016d122e0328aa485272bcc14980272f35101e03288d7080e0c9c02a8065019a0394109808d0d9e115424584bb107e2bcc013983b14e6282455497ad13da26546e044bb8ff63ec42ff448ba76635aa22ac0cd158e084c046805514ca2bd422a86550c5205b45048aa9077205dc564827888ab084c0668ac715ea1954046805514ca1154b8b89f713f625944ca85470e3911565398aa92f5a3c52203c32700aa01940668ac701ca084c0468375080e34443678947255220fc57a8f0d2e2e27dc4b2845500f22f145fc81dd07f6056cb3380590916166c552448b97722b1a22ac9f712e2483c9558b6a880f0c9c7278ed7128d0dd6046805514ca2bcc6b5802714e60e045fb89ef11160dbc7278d790e12452a1b7c08d004e01545328a7317ee27b44ca8213141205dc77a86aa80cb01942f783458dae20ca063c83f18ad0196035805500ca384441f8af5098a0394109808d018e0bdcb7386d5080e193c78795fd315d0bde02a8af5011a5702063c0651c2220fc072808d319a3bd4063406586de0bdc0728375068a1154032892f128d11561a2808d01f73bd41098a7d14622a4c57780fb14250d165798213000e2b1c316808d1dea01549ff8ed106890dd6046836f1dea0bdc02a80e515ea0dd4709840794fa54b4b8b436f85ee2f7c7c3833d01661b3c38a42f781ca02341b7886d05ee101c11080b2880f01541b78af5011a3bd4072840713ee2434acc805506de023443680e5003e)) (q (ReplayFast.packedGroup 6 0x2b1c0f081ab016e0de476489b115e21f9c4e98be915e63ddc56a413b8ad6134a082c3eb020a0c1c09d8e7521fa0a0c0f08105025104ee1f58105060e04ec0d5828306d63eca09dc13b07d60dec082830106122bcc013952915e104ee1f58379025e041418380070ef204a409d815903c2381400681a5016e47c437d803b0ba6173425b84a082b30684082812f0ef226c41f58301060e001c01e8039051609f400584fd05a605643e686e9182d05663eb86fb0a2e05642b984b50b9d056628b8efd0ae504ee4d883eb060e1b4c0f0828b0346536a094c3eb06460c02082c3eb000e04143ff8370820b1b4c1f5800701fa0a1ca6d81052ea6242c0d14105804e001c1f586d301fa0a1c904828330ea0dcc713837b272e536c3278af310e21ad433e80270612001c08291ad1fce2bc43f389d317d2230c4044105804e0c2401c8079000e2b1ca1695f915e21f9c4e989d117d231e44048f11068d03f67d982370056056207dd55f016d03e662395eb260103963198aa481af009c57840cf800e57b2066c007158e2ab46b590ce816f0dc44b383788167009c41b860d107902868ff8abe813f08c41f383a8811b46749e28bcc80ef15c42fb806da7b61b0a035c5990b36017c8a4404f800e2b1c48c86130c2a2fa403582c3123a013c53f8a1515f6359c9708ad6809f013c27084dd027501ae0138a6b199e2be202bc64f15ea2f1cb8b405580aa5914aef810300ae46342e64057a26e1a6202ac1ad2cee0c1a01ac02710d2073a013c02700da2b1a013c03500ae009cbc78ad500ee2bbc2ac805514ca0284570806b15e650d4677808d013e04145768af514961cec719406b81422b840358ab700ee2bbc02b80272f1e2b5401a862d217645ca050c06b156e161402b80272f1e2b5401a807715de156405b85910db65e8405080b3142628c457980130c5a353c4c8898f12922464a758e3b2006184c39e850080db01ac55b807715de015c013978f15aa00d400380fd15ea2bcc0368f89018f1b3c576406d80ee001c02b80fd15e6009c01a84a715ea01ac55b8aef2f1e2b5402a8ae10e9a07fc6cb87830dae031c0369079201208d46f840c7804e015c19c802f0daa4804b1f406d804e5dec02a94c3054901ae03b8057004e0ce401a84a717c2031c036806b1c3d031e03b8aef00ae009cbc78ad50bb21cb4579973515ea02dc01a8ac70c5a54245768d77131e2fa48b98c30816f009c02b833900aa193c05b80c70bb22f84b9a8af50caa5e62063c057004e5e3c77a40b780ae009cbc78ad48167154c02b40a18e0a25da04fc057004e5e3c1009210811b4d7c02b4077811a01dc003802715ea015cbd088611c2654bcbc7805514ca284c5188ad5156e0c44b8e408d898a2bcc02b88611c264e340138a4b319a2d1a03bc057004e54bc563908700ae009ca97833900ee2bd4563978f098a2bcc77a97a110c2384c9c687af080201545328a1314622b5455b8d6d0c5a292c5a3843704ca1c6c4b882bf2f0e06949fa8d2113c6540a03bcac7011a161403b408d80ae009ca978ab680ef01545328057004e5e84a97978f226a292c1638ef531ae24744b7402780ae0ce4552802715e648441d2807705b61bd49d0407780ae2a940138af326be015c552802715e62bd407e8ac7006a129c26295190dfa2b5201aca9300ae01dc01a935f178501de01a807700ae0234b968c3e811b015c3878ba7178501de01a807717861a5c0668f0d1a222bd402a8f4080ef015c2f1872d178500d601a8a9300ee2adc948805720a25e3c8208ad515ea2bbc5708a31011a015453283cd00ae17bc3968af30e9a5e3405089bb16aa27ac969908321164e7c3c58fac811b015c8288aef0bde1cb4579978f20822b843a6808d06722f8456a929115ea0154bc689f501422d544f59173158e027cc66864f32a5028636f845b20cd023602b90510bde1cb482097fb14262bcc9488af500aa299452582c707922bbc5708a310e9a0c44bc68fd080ef17bcb9a805680db176402b83391ddd019632f864c806b015c01a80652f1e2a3a032c0570bde0ce402b95230ff500d62d880570d3e00d41968a9320a217bc4ba95d52bde2bd40368ac700ca2bba036c0570bde0cb44ba80551c9a3fc43fe97fb013e09940d189df057e069420f8d2080cb2bcc792805514ca16143168ae10e9a45cca7589e313ea2414622861506ae451a01ad7a1149600d454985ef00ae292cb9a805514ca2bd45098083098e35d201ac05514ca0b1c79280571ca60d0c7268a07152e020c0328ac7000e03f457a8af3079220949ca89f713ea24344b88be9120e501c2dd85890b0e423c84588cb127e34540cf849506ca00d407c406580aa29948ff896f12e22fa44fb806519262bd2032c0571ca60d0c7268a9716f62a448b9935f15e5017679c833080af015c2628af300da017202bc0572f42015c03b9917067e418c9bd8065042603345638aa5004e2bcc41f8af50caa035a03bc21300da03345638bb900da033402b808d00aa299403b8c8b154a009c579883f15ea0da41278a7c80ef01dc38a806d14fa015c046820504aa2bd203bc70500ae2bbc10980a10ab2019403680cd158e01dc082808d00aa299444280b315ea04a432a8827149627ec7198995062d02ce036820500ad0286109806500ae2bbc03680cd158e01dc082805514ca) (ReplayFast.packedGroup 6 0x15fc81645378c123fba283c38312bd10b61f0842c883b0cd420e4501a7a215ea195c32b1c3913f63c081fc8237046c06b44f3b0be064a276cdf928c5138e2f48c24800f001c56544d58a0a24da186c31d197901fe186807e899f0c947a144c7a49a401a179c2f3099d13161928e3689771144a7d428d8fca0a3225ad0ad2bf512b61ee8cc8849f1a3c127448b864a1eaa243c5d725b91216190981288ab0c8c6d44451909e51da218c3350f29107e2f489d6880f1c3439443f986761a421facebb05550fb642188d2875362341624379a9660b121bac627158d01de3868729109a01da1b7c5d30a6e32ec250436b80ea088a1b4c3151425072e01893dd170a546c0e54027804e1baa1b3c0271a2d0d5e01391dc81ff009c07f4353804e56d21a8c027160d0d3e01397ca8693009cb844347804e579a1a1c027290d0cfe0139574867b009cabe4339804e3602198c0270bf90cb60138348864f009c4344317804e2b6a188c02715050c2e013886e85ef009c30042c5804e2be215ec02714a10aae0138afe854b009c4334293804e21aa146c02716090a16013887084fb009c3024213804e2af2101c0270c0507fe013860683fb009c55541cd804e28620d0c0270e21064e0138ae6827b009c38940fd804e1c5a066d33d1fb2228204fc0fd268607fc04f80cd004e2bc40038ac715e61f944e989db132a35ac56a8ab7154a194432440cd813e4d0c07e81ff0d9e001c0668ac681530e2405441058b5a5fec24240cd804e2b545788af315c22adc31686511ace284c0668a3106324cbc6c68757027903360138af119d628aa04fc213268603f40ff84010f2e001c563819301ae09f404f80cd2a7e1b54b5d80df14262b5457987e902ee18b45f689db06f6265410182dd05c21ac40fe854c819b1e5c109827d0342035c9a180fd019a1b5414240cd800e35ac5ae8b67007e20f48de864f01da073408280cc850b009c36b80fd0d1e0a142b385370b92174c90b8606850b1e5c109827d03261a3c36b86cf050a2e4c2e6849d0a7a580c243851d05190a16347819304fa26043cb82130dae1b3c142803127ba0a3694f92c105ba080c0fe87d6850b13a428e8549096e0d4213ec0fd268607fc06b8401000e2b1c3f289d317d209e656a8af30c5a60fa04fc1930f2e536c04f8e0484ab1b5c00383230daa57d4b5d964506020b740ad9538849f12742f285c8839b001c5638e05040208c48de837b0e6e03b440484db1ade185a0c9c02704264d0c07e86cf0f2e001c5638193007a1b5c127883d0c9e073411883710e6e0dec36a84db09f246f401780ed00a6072c22882df1ad60c2430b897911fa307c4f687e710122c120e6c0270f2e093c0c981ff268603f40038ac7039a09548d28279141e2b6c56e8a61063636da13cc027049e001c563879701fa4d0c0ff8193107a193c0e68255234a09e45828a6b3212286213ccd673016286c6db8a0284ab009c07e9343000e35ac0c982130dae1b3c36a95f92d76175c2d687170f350736013840115e60954783862d16261f9c53081cd148d095606b834f14c9093e0138193007a084c3cb86d703fe10049a186cf000e0fb41f8827f2c521b5427c94130a22543c3eb88310e2e5ff490b960306920b720c9c0270d9e1e5c702883d0326093c01f815f04aa5ff438b42558f2e381441e8193049e00fc0af821303fe10040038255286200bc28882bc84ab1e5c41e8b6704261cdca1c92e9049a32ec3eb424f804e084c0ff84010d9e1e5c24e853d0a6e1c5c39b87d7049a2ffa0c9c7971c0a20f410980fd03fe100412782550dae2d745b385d30daa5c04b019217032609e439b854906ce08b42b196e884f3084c0ff84010f2e14d439a87d70d822ffa12ac7971c0a20f40ff840104aa1e5c41e85d305f2099636b8b44849f1e5c7028835268603f40ff86cf0f9a1b5c12742559bde0fd2127c0270e2e381441e83b10802001cbfe85c91bde17942eb803f1ad6152427995f507ea0954579824f19d1095601389cb15b62c1450c8177258e093e1bd89fe846b481473b422f9c0a47cc41e42238b5216b42eb926284434bec7378a608427035c07e87392686001c5638af3040b1f9460589d2840338144188e8283ff009c9a18af114fa07e69b180fd15aa29f453280cb000e2b1c84380cb000e2b1c5798edf000e2b1c3168007158e1f944e98af3123218545f48bab06a624720d2cf4b14e903f64d881a514fa009c0038ac70f2e2134a9280fd156e16145328a4b058e2bc48c48b14839f1c3400d85f7256106be47988730446485206fc027296a294406f8a82835715a436190db07a10696426879720290566ca789d08143028456e4105993225e207ec84d055503ee0138b0515f62ba45808aad1b3249c205bc10507d6001c05b803901f60c1c6bd828306e20de436c812f001503ee05b803d020a0fac003880f05060a1c117939729b6193c07d95f50136170c33e845301ae266418487c106461f9c4e98be9058628dc5428a1b18762b7207dc02715e2009c08280b7000e00f41f5880f050e536c0d189b12b9203ec35a864f05064e5c1848079064a2e245cd837b0f963abc61b8abe81f700e401e83eb000e4824a318287101d02de00383eb016e03f40d780fa8253274463c8f1081fb3ecc07e85f0816f04a401383eb06020c241838105000e))) (q (q (ReplayFast.packedGroup 6 0x37aa3bfc7e913a22ecc3bbd58b2ed11db61d897f08e8b5f5c1b947418ab621ec4ad473fa5fe424c2ea913727763f9c2e4942b094215a4362467b8cf6424c2ea91370b4a3f9c62e86d32d5d1cce2f185ea8e5f20e4473879d1bf11cb66c994c88e531b44250471f85660a2c3ec428785660a1c3ec40538016014a38ec1070b9e17aa38cc5690b821b22156c5c10d89093612682ad26991c5e2b88da68e2b2e0c2b78fca8e17193c2f5442d923627dc1af835d01e603c438f821d112a20ac33488a08217213c36886d3019610b408581e10e151c4e309904d0d551c4616e82e1038e0cb2387c6d3099d1c2e04e83068d131b4c3448fbb102a170cb788375093a406a384cc29259d1c1610b9184815709bc05547038e02071c5b786fa8dfb178cb2246f58bc637aa379cc4f0dd70e6c16e82db2bd6199a371c07316de4712360c7410e7e2252066cbb3180e033221bc655086d1a861ce93008d3b1b44658469b8ada34a234cc3211df61a5e59e8a448d2b136c2f746898da2178a342c3d506e2520cbc8843b1cea402a326c8230f22193233ac00b00124812333c3771f76069a326d33d18222c8230dc039034e131a2ecc39b254e2ff4af582dd05c20c8cc1745c7a67a5a122e1c5d90af600fa2ddc15d021d15862f796a31bd515167d18de92e8e17aa29dc1a30bd513e61888d5d062d12d61cd936a892f0c944e989d1177e31e469f85bb00b201e4b25830301c207cc7e1422faeda1ce46998af2828b0514577405f8cea1ce402f83f1051253cc1179243069a125c3c1828b050e25b4a7192a706122bbc9e081810cce12d45088a63145e1fb460c89d913ba36c44458f6b285e3dca25ac6930e761a143f38a3314ce27644ee829f1b62222c20d942f0f75125e39c822f069a199c921828907e253cc00e813d107a20dc32788450302602c24b83070b86171c8cd87ed2a4e276a24bc64f0512077c36c845908a6199c0c0980b0e721fb44ed89dd132a222c40c81810e720dec894820726ee147439d86930a961abc56c434d87e253cc01c803d021a1e8c36b86d52bea32c41838283254e1cdc27c802d021e206416a9644845f0fc4a7995c91f621db436b867d050a0c845a2405f8cea381402f95c915e608bc97f805f2b923814117944f021a0d34a6d953327da12d424b874d05560d4e50b8a8106a62aa224bc19314f6284455183538702186a1a6ce0500be57241178fb10f422d0c417921d01460c0419181e1001a55e2117cfb1050a0d4c62680a31685017e7028739021a36840ad81810cce08bc3c187a90a3e151429d85410ac2490c02f85c92b72206428e837b08ee168c36c8bc1301a27644ee8db11116081c5f1937680bf193433381810fca274c4ed89dd133a2efc4ca888b069a129c57086930d2a4d048588af7142e2b643a286290d62531c02f9098869b19340f5834d1aa61c7431484968ac3151404d85d2845f1ce40ad86671c0a043441e83ed1bf208bc04d8f832c8619340f587e513a626745df834d1aa62b82117ce05107a37e41f6873902b636843448323103244a41d6925b0ac254ac0d0801f0b9653dc22a85ad045e113c36c45619c0a20f46fc8561073a2f022b0ce050db2115c22c96090a9215840ff469586f20c6c39d8a168d273b6c39d868f942e05dc56c4689907a36841f683b10cce060439c86890d0a2b82344ca1715b2350c8ac46858e762b5c50a8c19146506065408c7114fd056e702810d1f62060436a86d72d7657d4b2289170ba6056c6fc83eb105e14f4087802b236906067d88181168620bc90e80a306020c8c33cc6d703c10606b328e05107a37e4a6d86d70daa57d42e985cd093a14f40ff8181236a133c9028bae896b1b5c25a4675813e051cb9c467395762ae439e8abe80bb19442c287e513a627447a4891918f2364c167903320da333402e4667858a0aac39d81928cbb2ae439d8ab48c9b39e4554461f941e47fc505461b86364182042c58511c2238c45086670b76416c042408b8a46161424a8945117e022c7f486148c2f156475b895d0f0e347a305c62b0c3d13363a0873f02ea31a444b84cc876f1fb44ed899518ce05bc2ac8eb7021a3dec4ee888b13a231e44ec8db1103a488c248877f32664a6c13b92de86c3156430b911486b3269c48c87df0e4e0d6430c41698ab2319c30586b0828f21049e7814682830edc079836106be104c20a823d043e1f7c16781690282333430d46498c6636da313c9d309a22742312c7070df5188696587e48c3f18bc932461783f61ac2264c9d309921d24a75460d98f22ecc2be865b1a7e301c98e8fd9203914263dc85090f7518262ee90ad284a00fa144d39305124692303c1870d890a9e85692fe85430a84153460586463c82301c3212ad9180686492cc8bff037caf8420786f2081a054c643015102c632d80b08b1f1b442c745fd8c121a722fdc6090d31002630480088be718244e0400b8c12002a27cc60909f1043e304810e8be3182434945ef8c3e2b1a2f5c621158d178eaef8ac68bbf408c56344f189e22b1a080c101158d041e0838ac689d713ac56345d98d122b1a2e7c679158d170633a8ac68b6f19cc56344f589ea2b1a2bdc685158d139e2738ac689ef13dc56344ef89de2b1a2bcc6332d4d15ce3d78fcc86c71b6c1b14563900238322a9c6331e75153640094008a8f) (ReplayFast.packedGroup 6 0x2ecc59c86f928ba19b4337864f0fa217bc2f5907916da14542d687a72d1a575c01d84fb088a209c84e968310262292413c9a114d11e9e37c945d0cda19bc9a68daf007a098c27d88a5088a1e9c84e8813949a3d8cc4b47a7942e293c7b187a68fa31994a2e46f99572290c55d8611877e42722e5cded0df112e65eb92031565113e5d280d7102e206439c844f15d632ac22d85ca889f0d945d28819102e0c2c61580d7004e0d3c83c8ad50fd21f444e88bb3104e1f2cb8b4365902654fc1b285d50b4a2064931844f09710d9689b8075293d087eb46882b15ae298452382c72b8e3e2c5db8f4913a619ac33486110f22241c1b288a5043e162a415d68d1d95209eb4687cc9027035c5d28027102e206418585a7185641e456a8af50fa25a343f489d117665c5c5eb87ca8fa31e0432a97808f9b2f5c56a45cb869e169e2d685a500ea175441545a380e6169a1a6ccd7226d056e1a6815a80ab175c36a96bb2d7257d424e80552c8a16ec2e64529967a44a222cc1bd2db904a6970832330d65b740de82dd0ffa5f0c30d800b02510fc63ba8030865f2e6c87e83eb1cea0a0c75141bba1ce309c2eb877b1bf216a4419825304b206ec0d6882d051e3812160c4ef0ac108262ea86d70ee9069636a98aa832b205c2eb8833032a0cb44e64195aa6a0822013c5910612009c06b8827005a14a4197842b032a079c0d2820b094e51f418d8a7c84ab0c04a16954502c220f20d2c8270612009c06b832f085606945d29535005e017c8738255111e53cc36a82c106f208540d8987f1a7a0c6c508425581ae0cbc2158027104e439c00f81a52a6a0c245d281a108aa0fac1f983f104aa53dc36c82fd29b9114e507925714390cfe503831b14e1069619788271072168c873801f004e0c2406b842b005a0cfc5d2845310261dbca5481a5178216b423b95f5111e5914b23810e85cf3aa4a3741a585b2069417395f708b214743e687d10b95204e4138309004e035c197842b1072168c5d2833f21ce14a4185881328be0b641084839904e14a4016839b106b4dd440b882b98560c2a2d1c309004e035c1978529104e168c41a83b1060200b403c93eb1056158427380930bd520d641a831b09123f1c5434835941e28749298a0a90571f3c18d8a03141628741dc90a88f9f12244158a748417007c13e834f0eea46c424081db037a115410581a10f9e204a2d1c5a3086709f42d4432f904e14a401383092a6e01ccbae8433037a16b423b91ad2c8a206c07081f3065d20c618c8a2d1452105c510482f950e0c6451c482b966a3c422d3c47b0b4d10ce4138433004e54dc03983092e7914a6b8d882b01ae10ac29481b105b2071c50985ad0636116c96d8a7a8a53209c016802f0612009c06b842b09c620ac86485290423007c0d082150422077492d482ba192209c01680d7004e0c24bae82db204206c41bc842b038e61fc18d8a1726962842413c0d7004e0c24894975d05ba0b6c03a8031038a10aa349c0751855085600f81a10429168e16e95950b590afe0ed82be88a7009c184953f003e0cfc1cd912908a616b45e0907908ee57d42f7830303ba170a229c2d90ac206941fdc4eb2bed0cfe18482dd0ffa205c40c807508a630ac2d285d5061506960ed81a526d10b9e2d184770eea223c0ed81a58606082c0af827f07f504a603a839b309a4dd440b87fd0062145423b951f0bdd009e06b80df2e3654fc0138309104e06944158b63150e29d434981290219084e1d58bae834b084c06f953f16c62a1c51e810d05ce0692109c0df2a7e5c6c184882710560c2406f88272e3654fc18883170426299489d8bb5067d20ae40e968d1f8e009e0138489061e3c5a413c39b22611a4e3f283108d1b059458983108ba35c6cbfd830b069e204c28d923c8a27053498d448782e249921ddc5a90b5a1ad428985ee86730eec346425f84be2bba154cad71cda2b4a12fcaed24c22b820b4cae10fda274c4ce825f13b6265416386df1e924f0434981eb02d22bba12fca7b03021b7a104c5d721ce097c89481c505c208240dd425f8ef6097a104c67d184e439c2bb8845041204f419c84872bee44a44e64209a1ce175c1549129038a121c24d89cf04120b6a0ddd0e71082175c2e685c90936580c2e881bb2ff644a4b6e94432a8a4b422e8c0d7108204f42eb85cd0b92126cb0190e71086309c2bb884500e644a40e089cd003a0d0c18484d900be116c9f987e68553381415485d1044a1b622e8ce05106220b4bb786d884bf00c42d48135103104b65eb825f025a2f2441288230c9e17bc277967e825b04b44124223903240843b281010f0214fcbeb85d0825b2f5c32788190bd617bcbf89021203e13dc09682232b55097e40e830b18be204c40b825f0bde30842f5481589ea17ba407c7011389202e36786d7266d2006a4d82030d991ffe0c4842722350836105820d0e1a007a3fed4ab2bed1fee36b86d510151fde36a86d70bc517960bf85e48fc71b542f183768fc31e3448147dda6163a6c48188208f97193c2f747c7976655dcb4c45e5813217946f247c180621eee08085ea8f5713d43d4c5c10bdd0db636285750a6a0db439b4071a9e201c489b47a3ab4e1b22150c6610cbe207c3dd8247252e390c15047a18c5a36e23cdc9d11766195431682ec8f2f13bc2f747958afe18a464f47818202)) (q (ReplayFast.packedGroup 6 0x99ca3f41bb836a06b4708830b007244a41cd968d06f6035c01384ef0bde37ac327815d01da0b9c10b87e913a6241cb698fc7045506d601c81ad032a44a41cd80d7004e0824b4687ed13a22ecc59c8b5b150e28740dd8a54832b44a41cd84ef0ac206520d6c1b500720e6cb46837b01ae009c11281ad0fda114c4e88bb317ae45645434225804e035c01c839b225206d427f837b0fd2277444589d11766274c483968d15aa0894115ca8722b22872112d77d14fa19845328413082a05d45cb41df855a16a20dad0c9036906ee5378d13158106d601c839b2d1a035c01397f4832b16b41dd8f1e827b2adc8ff80792c8a03b4632408589722bd202bca030cee2972027ca7d15de2b545328a31143e284a01cc039204201d440c8739203e035c01385ad08b60b840d88b6115c100e601c80572a6a2e9402780730b4645b440c404f80ae2e94a9a804f05c206c40a2944b01ad013e02b8ba52a6a00e440b8819009e06ec0ca404f80ae20645d2808503be2b8453e873901ae015c5d292e1010a0cbca9a80270fda274c4ce86df08b634f456a813d003a274463c82e5021a00e425382250ef614642698d69091a57dc9118197145206d402742258fda27646d88ad5027a277444589db132a23244e88c7913a60b9402c84a70476089452f804f933a1b7c086859104562adc08685850ca2013a115c62b0c5e00a449e846b156e111c9114225805e08ec00e810d094e00346b4854b0aee3b9401d803d02ee50b448b86b10d5e03041d8862b0c5e2d64a56907283bf206440b9535064661ac3fe877b2df6115c12a85191561021602b92e10e7201645d280d7004e021419687ed13b623246f385fe810b015c970803901ae2e945259535094e009c2c881e700b22e7c59c87390fda274c4ec89db13ba36c4464888b0bfe34f4acc810d00b21ce44ce8ad518f2165c11586df167226940ef83b116ce0bbc28f91c9036e239449d90fb156e1c9c39082710109077e63c89a50e7201649538373042e094c0768b0b09fe2b542cb822b0e4e0894307974903bd08ae50a94791571089648281e598ca2ada0efc62f2a0a090c67986a702ee1ef450b405780ae5fec01c41c1978e12e2094d25f10421954559405780ae2e9406b88190e72519a06ecdeb1f4617aa02bc03900ae01d409485d701ae009c41a82ad03ca1f9a02bc075007204a487380310bae035c01385ab1066070416d87a501ba08ac1b293bb2eee00fc0ef82251032096414782f900ae17321b2c5ab004e035c01c909320ce116c740968d12c65fc2115c22b1cc6131c00440dda0ce439c01885d70b6e0ab406e8e630bde43bc64b8de8825301d409483650889128e57a8459ae2e12e4b728488888b0c2c40b44338fa21be453a43659856206216bc6ad156904a601c84a701ae009c34f85e9106604a4156909305ae432422c87ed13a627644e8899d1b622ecc63c85a7150e2bf457595d9143a2b045818a3914de1cecbc385850b8a38e46ed88a10a0a42ba16bc02701ae04a422242ad8ac215142d24129807217a4419807526ea52142e582d70252007406e877b0a36146409e84d881bb08ac73184c701ba6074004856505590b5e01380d726ea172ca4280390bd220cc03a84e3001a00bc1158e63098e4d34004803d09f616942f7845b0c9e3a043f68bb528b908fe2dd88ad021d087e7728a070ab2285a109c82515bd083e5cc8ad483cb204c57a41ad95be087c53c41698ca2195456040398072206475990208073035c01383652a6a2e9497088191c8a00e4bae87ed13b626540b492b90b5a06b411f87392eba1fb456a85b113ba222c4ed88c905ca043432786570ca6079453e820f10562a4a107ca17152e29a47828a3483cb01643f689db11925d7419196dd0ffa06c422b8d3d0ba628442a79848835b043462390fd03ca3b240048ea282d34ae41a7403986ca2064a9a8ba525c2043406b802705ae084ca9f803908b60d1c0b48a4a807354fc2d681a10866193c107801f035a00f401c92e92882174a219c7ed0946276a109c365103254d45d292e101ae009c2198073069e1ce422d851b05521dec1098a7d15262bbc415d5411461165622d834e896b19447ab42d786ca2e94a9a8e45103212d4a9f801f257206842d681e5035a083e1968343139a4b120d6c1ad05ae06f42ca41e5821a00f401c8fbb24f2002c36c41ada1c6083c0d681e4896b0d9440c8739174a4b8406b80270866518425a44338fda276c46489d3133a1ce421980590bfe4d241a7481393a22ecc7b797168edb0d1c5e3904b1f69140628b85008d2705dc18645a79056204a1b2c81710320d9495c85a686cb206440b83652eba1db4219869306151db63b68af4902729fc53a922715011db61b2876d01ae009c3f689d11766204a415c82b15722aec9798a5c90571994901904b2d1e489c5344813a19259fc3d3d25f156d1db606b80271032172c86487ed13a22ecc4e989a71c8a1ce440b876d0f4e498c2d6951f0ac257dc2f58515263e00ec27d47a78f4e17bc6f5815d271d1e9e26d967f2fe21c84b47476d9032172c8648e45102e1e9c931951f0bde2db43b692a68f4f20642e590c91c8a205c006910f089e0374ac082530bde1ad47a6444f89e21ea2222c7e913a22ce4acc4365889e0d9453e80d7004e206486485cb1c8a5c6c57a87ed13a2) (ReplayFast.packedGroup 6 0x36c460f810d09fe161402b865100ba04342c2896b149501760b78a6914ce298c52c8cd9099a185a02bca6112d6291a024ca7d007244a406b804f2a7e0eac1cd802700ae012419287e913a22ecc63c805d1c220c2c0788085076205c40b4830100f247fc0c0405d804e035c01c91290a52013c2d1953f00ae01243f489d1176654dc0d884ff073604fc02e8b9902e10606560904b14b905c656f83b914c101764e989d113ba26745d9888b09722bac5378a9b15822bf456f92e300b904fe0278049064a54dc02b8039225254fc2d18073075a0e6c2e885ad0ede316c06e85ef10364fac0d18e2101c20c140f9802081e31d9427785ef1bd6068c0ae8ea929ad012601c839b2d1a013c06b953f00ae009c02481c114aa29bc56082c71e95012601c9129009e035ca9f805700e613fc1cd837b004e17442d6876f18b617bc32787e92d1a27445d9821313e629540248a6e80af5c6c027c039225214a406b802700ae03c40869535031a013c873805f04121fa44ec89db1b62232456a8a7d04be116c2d6805905b20b54108956900f238c410f404f94fa00e4894804f08f662c406b80270072015c078818d0a5254d402787ed13a231e44ec8db113a624644ce8171094e0434172839b028a06040da813f081a1a3c2a78edb02ee1ef467f8a0b0c3e1a94353922320b6022a0dac02701ae00e41cd91290a5203c4086953500ae063402787ed02e205140c089db07622774445899513a231e425384ff06f6106c0da96cd06464da412a86d8836b09a42c285130ca2325471586af0c163caa0c0c7ed13a231e44ec8db113a6269c5078ad315b2298456b8ab32f0e2d2c9a58585111a06742e282cf06aa229443d84e10e4d05c606b803906f644a429480f12a6a015c0c68181009e11ec08684ff004e62c44ee888b08260a74a9d841513a206ec76d8a0f15a62acc9a581710b0a0524446404f8072015c078818d2a6a44a41cd80d7004e1fb44ec89dd1b62222c02783230415063689483ad1086490c28d85191306440c89e86c90d021a0c276942d014e580c2d640f1836a03c401c9129031a0e6c06b80270fd227445d990e7094506d6078803922520634873839b06f6035c0138a7d0fd227440da8bb31e120ee4b719716836b27444ee8bb311161054b9181b4831b00e40c6802701e2035c3f489d117660e6c1074209875a0e6c36b86d52d7657d411f9644831b29f401c839b2252063401380d701e21fa42d884ff06f6067cb708f08833f274c4e889dd120e2ecc4458413082a067c0dad5171439067e4128823182247d413588ab02ee05d45cb8a02831b03c401c912907360dec06b802704fa1dd40c687e913a22ecc0cf8459150d067e4e88c791766065c0cf81b508b229bc54d8ac115be0ed4328922323fe41b42488080833f27444ee8bb3111606d425c9517082906360ef82c10b5103c601c83ad0756138c864818d033e03c20daca0b1406511450e41af96060ee4534419f80720e6cba24195adbe2bd20c6c039225214a402b83ad0736035c01385d5069a16949dd845b0a2e063474086c50c9e1db2078c039225213fc1bd80d7004e1fb44e889dd1766222c0788195035a067c0b58a87240629d20b5c41302d610520d6ca0b240628720b5c16b090d067e3f689d118f2321c54d8ac10922198c74a41959606480c55d40f1832a5fca02bc03922520e6c1bd80d7004e06b40869535036a03c487381af033e341487c821b2b8e05dc4e889db13ba31e44ca888b0836015c78b8a431ace1614bc38e2b0c1506be51e8a790fd235642cb419f833e571c4e889dd167231e4445841502ee2804505861f1c3616141758f48833f2e8c3114181b1122b62078ca7d00720e6c0d69535004e035c1bd91290a5206d40c080f1043643e468287ed13b627744458995021a05dc20d8a4b077a0ecc52c8dc318ce194c30540f18fda274459c89d91b62274c483899d0e36043427f8a4b0412089453d8a7114f2295c2ac8f0b058e0d741af819f04da03d407881af112a129411e87bc844b1fb44ee888b13a22ce44e98907133a1c6c2098415052e0a744f08a8f141e2b4c530873102e2348c163889500f60d7410ac19f035d082656c9889150106060da81ad2a6a043401c91290a5213fc1cd837b01ae009c0c090e7044a08543f389d118f2292c10480578766015a10ac10d044a0854ae389d1037631e410441bb93ba222c0dd4225948e29843118ab3058e349210aca69142e293c55d82c719e9060608684ff06f606046828b2521f2086c53e87ed13ba222c1bd8b6502ee106c1488f73269649c40d8845b0b5a0b5452582150766288210dd6a514d106063f689d11672274c483899d043628f453d8a7114fe2a0453c818114ae479416382ef19b20d7c74e8f6d1e91086e3f689dd1116274459c89d3120e267420984150d1e06ec14e8a8f15a6291c53082a92782117c17782c7165508262cb8a3c8377104c20a829d052e3b6c2a78cd919f106d60d69535021a00e489484ff075a0e6c1bd80d7004e210c9218e110e7214645329103149617543f689d313a2241c4d38b39104e61c4163835d06be625c10d821d01e603c4869889511421e1c39041ad835a38440da830b0f5e1c6c01c839b2d1a0dec06b8027037608241158ade84135a34ae389d113ba2ecc59c888b17ae27cc3988a790cd6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ddcb6e825913510976b3f869f154a1f944e989d913a22efc6d88bb30f6e1ee4923917f22f20a5c59b4259933e227a12acb8b251a289a121c9570485091e5c58bb71481005600a80d68477155428787bc84670c3c70b401595ea005453e422b98f215f48368fa90e56364c4ea40498afa4b6200ac01507722994024993b002a0ee40248a650762009c97682258736176410fd3e92041084e8e1803e8417009c55241658b9e00fa00ac0490d9e310c5778049004e2a9400a8ae10fca27445d98213267616dc8fa816525fe2a4c210821e82cb27445d9820b267607542778b3913e6052c0b2822514b23d4c51f416581be0594894897e843f277444589d3133a087c20c422593a22ecc4ee888b13a6267446a821f8f663392109c78d0f1622843f085b1046608ac11283190476087c109423b8d3e46da112c8a10b621a7c1128a59236e04762bf87e713ba222c4e98bbf047e1a1c34584150c6a047466e422b847608aa10fc57f0fca119c4e995dd133a087a115c8a10455090e252823c847f15fc2349096847b156c93287bc84672d8c3c5878d11421f84115c5b10d3e2a4c112c7e713ba222c4e9899d08ce46dc2bf963d2bba225c25291c91f710056570804915de009c55280150fca27445d9822a802b1f944ec894b13a626743c6878b0d3e1f8445288930466089418c831b002a2a4c23384b30f623392112c7e513a22ecc4e9899d044a22843f289dd1116274c5df899d22ee129411e8a5912121a2a11ec9d3133a3392119c23304770c6418d8a130ff228c2119c8a10fca277444589d11766274c5df899d0d3e08cc112c225151508ce8bb84a52f6908ae71a8ab6811319bc0448c36844b119c45091b70afe577410fc4a50dbd08562f784ef09ee523c018873302024bba107c233205d082e99d81958b6e07542f584ef020210a2024c049032a0b1457e968f301106560ca8af483e715fc3348f45035f18d4b4f419581ae01240d78a7d0fca27445d98195213906be54081af1606602415541d58b6e17ba024c0d70092009c57781d515fa29fc54a8aa70fca27644e88db1176607cc571820b2c7a082c99d93750e722fc4b3f8cbf02261ee4334926483e7009c0ea8aa7152a1f944e9899d03e615fc395805926ea475439c81b11f71082e2db81eb841220642f7948f09d61b4c39941d595de07cc0ea8af507361a7c3c281eb14e22edc51f987b144a0c640fdc7e7053e321c61789d913a219ac6d88bb30a123dacb418b3683d707ac3c287e52c7a27644e88db11766352c9ba866b0cd21ce45f887b90226499453e41eb8f0a0e6c0138a73176e2904c3d8a2706321f9c14f89d91b6202ec3dc41d583e60e6c01381d515d62abc54d81fb0afe0c2462841d595de01240138785041e07545388a9103d62edc51f820b0632084e19f96a91449075601387e513a627444ce8bb3214642740ea83b1042346942ec420f8f0a009c73c8aa314e62edc520820b06320c6c51396a91411082e1cd87e71a7627440d88bb305b61fd426141f38736012401385b726ea17bc2f58515019e1dec4d7825d2bd60b6c2f081f284131eec5f8404981ae2bd4024967f0fca27445d9839b2fe20ec41b987a7019f033c9ba4049804e035c3f289d3133a0e6c5528ae1041206c416d91d526ea3914024832501b508263708d4503d500e66a5909d0f0a4bd40a68038840728fc5278a4d214629020fdc0671d01036e1ce95eb221d012601387e513a22ecc0ea839b10321ce44e9899d0dbe1b8403381b108660b6c8ea80db009207ce722839b1032009c0f980d30d8a14642ba85350bdd07ce951839d0e65036e06d820283ab29ec5718aeb15ca184452441bb813e2bba0dac3b5216d06460ba862f192906364528181128612520c0c003089a3c4a078c0f114e905c683c856082df5bec19e416994f231f4523413f89de1fdc6f540f198fa290a055c7e913a22ecc0559717103e2d6a067c10117e102ae92f882314ea0ee452e4085826a04bc2d690791bd501762b085ef0d6a16a2027c0f519f90126327945c807302ac5bb4027804e035c01c83ab075a14a402780732a7e0124b8d87ed13a6267402e9537064a06c40428079019e2ad472f85ac819f1fb44e88c79019d0216180830307e64cc40c881f301c1017606b8027007244a402785a3009254d4a9f971b0fda276c4ca89d118f22ce44ec8db113a6246408680af09fe0e6c02e8a5714ea29c45408a79091228f42c292230ab240cc63382c706b612448158f1d1d3a091a02ec0d7004e00e48948529009e168c02495352a7e5c6c1cd837b00ba1c6c0428d05043603c452183b314b903c6086865101e20ecc1db8a3e810b009c06b803906f60e6c8948529009e0124a9a85a32e36017438d953f0fda277444589d11672274c483899d021a13fc2098415010a2a2c55a8ab314862aec52e91b302ea3c2c742829d06be0d7444a80f504290216013803906f6035c8948529009e168c02495352e361fb44ee888b082a104c1cd805d0e360434042816f01e22bbca9d8297021a1fb44e88c7923fe161459c8d9314963c2c04381d481e304343288a69076e2962042c58500ad01762d1953f0fda274c4ce805d164a086c5b2859519fd0176a9f87ed13ba222c27f8413082a017455c8ab515662aec66c81fa80bb168c3f689dd111610544ed899513b2) (ReplayFast.packedGroup 6 0x124c9374225a4ae2b520cacaa114e64c9c52040cd95da2bd411282550072033400a80270b1e30a412c81950c9e170cb8b89f7183e1fa4184842b03ba0c0a0cacc290b1e1b4c3b485d30b9a07fc37f8195096e1a7437d82d3103109661cd868884ab095400a95b084ab00e4066876926e9089657a8a7d0fca27445d9977d0fca005456a80cd041609542d880390ed21ebc52589dd1116274459c89d30cc2197c1df830f23be208c2e3864d0f2223fc12c87df1faa3f048af8177044909664e9891d058e4dd4532425594fa562cbbe89f7183e2eb2066c0d7019a2bd2129c74720e9091e314857f1042209499d904b0f1e102c81386ab119a26444c78965047b24642cd8493219d084631493f4819b29f43f28ae1002a27445d9823d004e00e43d78aa5048e5c5c56a8aed13b626544e88bb313a60b9441283b104222ecc410878f267a3f649368c79177e267455b8bcf0afa0332123cc090fc9033648e8f1b0096033445e8ce502ee3f94357423d94fa07ac0138247154a00e43d7823d2cea310c1d883b90422299211ec6610cbe193c570881f04aa2bb43c891af164208f418d8319142628c404d8ca304a6174a11ec23d0fd10956576881f0cc2197c3c891af14962c841878b15047b274c4ed89dd133a2efc4ca888b0479091e00a958a847b255c68382471f36225411e8cf90aba1054233966a848f1d1c8e486e0807300e400a830b1c2108f667c8f9b0d6100e601c80d683f749b444a863b207d00e63f28a7d13a22ecc01c801515ea59fc1858dab291a29920f5c01515a900e63f28a7d13a22ecc4e989a7002a2bd4b3f8dab15de00e456a81eb03f6299a0f5c01515ea59fc577803915aa27445d98dad03d60964bf841eb93a22ecc4e9933d2d0645c4590893315c204264d3899d03d633fa01cc027002a2bd457789d1176627646d8967f00722bb44118d2d0efe091c20487b8807327445d98dab13b236c44e989a715ae2b4c72b93c1021200e20fdd1710f0a42740fd8dab2b220ec418d91a5140507ee99e9683164224cc3c28d4b213a36ac32a9693068e07ae8ca8fd6819b196c3a380cd112904762af904e819f2ecc59c933b01574584a3f4019861e29f200ad0c901ae0064367801501562bd453e96e114625bacbf84015819e00640ca8014819f006436780ab019e5a3457a868d2fed033e00c80ab2d1a0fe406f97f481570064c9d8019023a033c0f58019015600542ee811d031a129c34f8af52cfe2bbc53e81fb146107ae00c823d023906362db8c290b99047657a8a7d2cfe2edc52540ab802a006408e818d01561b3c06b8195105e29f418c8b33286506563839891038e61ec09a8eb11989063600c993b01ae02ac08e8019019f0c241cd823d05ba0b6c215806f0cce070c30d83a10016033a055c0d701562bd2089d179213502ae0ca80ab0032044c3b18015103206348944195803264ec089c113300e1fa2089c019022629fc5408a750fd227445d992270329044e00a820b15de07ac253834b022508f61cd987a83d700643f389d117660656bb4864f03d5047600c811d01be0fe4346411d823a035a0c6c56b08fa085208ed7630d9e0062089cab70afe1fa433289d313a2322448c8bb32aee38d441296830319006606b8a7d0032044c18c831b023a0954509411d96c6006600c8a7c817716dc2e4401995ea006400a80bb0226009c577819515c21f9c4e88bb32f5e009c3f389d1176617743c58a65154a5b8411e933b02390956b548a30847b29944e88bb31f6e193c0ea85cd09ee5ada0cac7e713a22eccb46959115c21f9c4e88bb318225a0c59c85b10d3e29945528a4b058e46ac8db811d823a1f8200ccaf50176044c0ca8015004e2bbc253869f003208441f483e70c11006657080270fce27445d9977d2b522a9440f87e713a22eccb418c87267622844ee888b07360064518829f22fa129412a4019990e1f9c4e88bb32d064cec452889303ce00642bf87e713b623244ec8db113a6267411e86351fbe33743da8a12844b10641518414835b148c2928c8882272bd406b81ad2e062b8453e81ad0176005455b87e513a22ecc0138aa50fca27646d889d3133a15f4253869f1c6a5c5c332866d15de1e3412f831906360c3c11e8a311426292c08995dd09162cbc22d822484bf19b43c6881f0fca277444589d91b62274c5df899d22ee08f64508957094a242411e41ad81ae06b453e425d8a1a143c6a842258ad60856277851c835b06b405d80271666085441183b1077e089460141ad95c22bbc10580bb042a0054253869f26ea009c39c8b2f1666044c1cd878d0f164cec450825506120c6c18782dd00de28040d683b10bb109562bf87e713a627645df8db1048611a43188b611182167a10ac39b26ea40843b38101042a3eec75685c1007d02ee05d8af4842f2ec46ed829d036d02ee05d970501ad02ee57a80bb042e2bbc06b825515d9096601383b104225d7a12acae10736095484e89f7133e307c37087e703622c3212ac02707620844976425388ae1b62123c65d157500e69a58f49033a00e210bc21701ad036e1cd80da842f4dd410b8af481b7475416d833b01b5085e00a802714fa129c5778ab72cfe38f439c869f04ba0ec41e183c1254e085c129803109fe091c3f2857d13b236c43db87b90812171459b424787362a9c551824704aa)) (q (ReplayFast.packedGroup 6 0x2c8410e87230f122bba066c10d0afe364c0a28ce5047e2b6467f80cd08c21e1c06a40db94d229843708cd90f2a036c0ce8047115102ae00a802707360fac00385d8807300e4a9a80148073008c00a810d004e00e453d8ad315ca2a8c5718a490fca15fc314830f13a627644e889db13ba33745df89071232269cba48db11672265444585991baa15440558b2514c605d47858153058e3dfc027887710e60df459086c1199a1e2410e87248157043431485511baa0c3c2bf8cdd00b22b8c1cd91d50cce03b430c90cf09ba1384327943f034e4a9c1d881531e6a15641b084cd0d6100e60138023002a043401c87e513b626544e889d91b62274c105857f01560d2c6c9805701ea038c52640f58afe18a464884610aa21cec7a482c7059e28f4079c87b01b502ae0138015021a008c01c87e513a62efc105823f0afe276c4ca891901562b5c5268a670f2a18a41cd8059192215448ea84610cce03b430c84e512a2096448e40ab804e0054086802300721f944e9820b0afe276c4ca89d91b6226744e8873b19fe02ac02b8a3b19b2179c52b80db9696375445240ab8046009c00a810d0072082c2bf87e513a6267467f8461269606c45df823f073647545868059298e166c523863523be39149ba923b01b628b201ccad915022aa452783f5162a15fc31494c713a6276c9288bbf2e92477c48e8995047e166412c846112b621f489588b31fe9008e00a88431c220054921873921921a7c013803914ca02ac1f68ae10f060434552857f0fca274c4ec89d1133a2efc4d38db11b2608fc01187b7019a29fc7a490a319fe4a94167846109be1d02066c7b9021a08fc2bf8d55053a033451986e103625414b29863516bd03369a58f4919fe06dc16784611e61008e0868bbf0afe364c57b84d1123a008c31a82cf0b3601ac69e8059142e06c4b2540ab802a4324421803914ca0434055857f019a29ec5728a49164a0c3c16387e913a627444ee89072e923dfc59c888b04663e34027c2c7036a25ec027835e819b005408680ab0afe00e453280cd12d628f2066c015021a02ac2bf90c90072299492187390d3e04e406680f307ea0ea434680df26961f940d889d31c4a4e12079c57f24a21fa466e89d313b227445df89191bee36c46c98599047e433c230811701ea03cc79c8873053a090c5d885270f71033600a810d015615fc86488430072299492187390d3e18d431880cd102e19f41bd814107ea0ea43f2862713a627644e88787133a36c48518cff08c203520a0c57f0fd2274c4ec89d113ba26746fb8db1167231e44458141149a2d9455c897b082658cc2e2941a82831fa44e989dd111615fc4e88d9318f22464483899d1e92050467f8627059e46cc2308877196d04e600a810d015615fc86488430072299492187390d3e193c066925102720fd41d480df061e4d2c51f81b10bee2c341d58600827315fc92887e919ba274c4ec89d1177e36c459c8d930b3208fc2308df725ea03545268b65058e348c0a9916f02962c8a06acd9326961cb447089570ab6085a066c015021a02ac2bf90c9108600e453292430c6a18c491e8817005e14641bd86010d92059c06683f507521a3406f934b01aa06c49c240cd8fd227444ee8d931116105420d821b16ca0a7c14e9505269502ae00a90c91086490c39c810d103a009c5538aa914e6290455187e5061e274c4ec89d1133a36c459c8b4b015629941d982c704660bbc7a48f7f1c921634a928cfd0f062df2055c0150073210ca604015819a1b3c01c819304aa009c01c81fd0afe2bd400a83170c52195418880cd0e3602ac5328d351e2a27dc4fa89fb0a8e259448c89950b36166478d90cf0c2613e423080450a42139403088b512a902ae12a8027007207f42bf8015062e18a457a865501560e6c8cc8961131a166c27c805927be073201ccaf504aa00e4066871b0f5e0054013813914e629e40b682110fc904e609c8255019a1c6c01c87af002a009c12f81eb0caa4e8c31486550afe09a44fb89f513f6259448c8995048e166c2cc8613219e37543548449129e124a134c6290caa15fc99d8bd71fb2208420589b50a5a1c4a133c629042319542bf821084bf1d7412f87e48273095401c80cd0eba1c6c3d78015004e1fa44e88bb32676097c2bf813903d5097e4e88bb3154234d49ba8a5a8423097c4e841398caa0842055c2550072033400a80270156035c7708af502722d8c92b8a7882731c6c3d787e904ce195453c8a47058e04e2133c7e913a22ecc0ca81690afe18a412fc0f727e904e61df80cf13a102ae12a8015004e02ac188831715ea07f41a882bd14ca1954314857f264e0e6c4fb89f513f6259448c89950c2a13e40768bfd1f760ff409c859b04be016418482dc84bf27dc486896513ea15fc2a3859b047a054c019425581ae29f457a80cd01560954b6f8039019a569c3ae87972b7109563fb813f2386523c1b9837707d208b401f803109ea1e02055c0ab15e905d60ba837f082902ae53e801500721ebc06682552d1a2b5438d80aa84b31f7c8e98f628157292c53287e5061e0b1c7c589d10cc22ecc59c80aa84ab1d749ba42478c7643aa066c0d715ea1f9400a824710260332123caf50696033410581eb048e2bb211ec57f177e08f2123cb330c5219544108fd914fa1e3c99d824716421fa4a6388cd13a6) (ReplayFast.packedGroup 6 0x10e02185db03bd04b678b9630822f2bbc57081090072001c00890f3183a06c49a58a951a8a2a9a084c0390562001a07ac5c301e903564e88bb313a6195409640ad804e2b5201cc0391dee035408b80ad02122bba056cbc70159042606a811700723bdc01387e713a627445d98edd015645c432a8143149a28ec84e8109126640620a1c02701aa045c01c8ef70fce27445d980ab1dba198432a917113a64c2c440895502122bb208bcaef022e292a040cc7907fe16148ff84a51b26020482d86de822f00e401380d5022e3bdc3f389d115aa2ce45d981430cc2197c5528a65214e4ebc1638b21146207447ea8f4882873bdc174412d8c523a6c3ee88cd0479045e01c8ef7004e1f9c4e88c7916722ecc06a930b15aa04b48b88e9b07922c845108a03022e5b8c52e8ef91aae16d42c385891eb9045e00383a52c62193c32a8819204217bc27b836a81ab2bbc57080d5000e00e477b87e713a627444d38bb315da42743c283b10e0a2dda06ac027022e3dbc06a4117822e1f944e88bb30dae20941d88141800e2ca4a5d95eb1419045e7458006821f291c2c08a0e80732bbc0138039021e1f944e88bb31ede2ce44e9890703ce045c09cc3691495045e56a865f0cc2299485388a5113623a44688a4b275e3d4c16383c90285043eb7e8039800e0cd401380390dd632bcaf58b290762089406a4107acfe5c3a07ac8150bd6041c01f40ed94c6296c6728a5881b717bc2f5901b2cd10356003839501a900e601c80db01da03d40ef85d71666010e0138edd01563c5c02196e281f33bb4b2240ed81b600e459980ec81eb001c1d280f3866a1fea076c0ed004e04a425c881f2c6103b600390e72401038e76e86550155036e0138007072a0cd47458f61224a216c657816f0cce186cafb8efb001659fc6be85ee81ab088c3dd902081172adc2c298d68073001c705803880870f24096403981161f940f38027000e10044e989d913a2269c6d88bb300723b7405680ab025a195415080431ed102ae85a8a60807327445d989d91b62001c19a83a51ec2449442d86670c362834afb8efb067a002c39c967f007215ca045c007066a0e940138a4f15b21f944e88bb3025a0ec41e48a69224a46145fe81a704f63992043c007074a4e0a02bc27305e1013e55394a32139010e6a58fd70c9e1a52020c57f1d5500e66a5909d0c9e0ec42f797ed2df5009e58880068047195c1ad86aa802b55145ae400781ae008c36787e5002a008c01c8027028e001c9f7810d13a62efc105857f15aa18a42cd80590da61b4461496451d92043c1d682e10dde2062013c7e5004e0054086803905ca2074724820b009e276c4ca89d118f2274c48c8bbf14fa2adc6ea8040800f0054013839b07d6001c87e8c4701f21bcc26181a705062b4418340418c5216642cd8651244647fc6a68c2320b612a4045403980461b3c3f28039002a043410589d30afe623a01cc015008616c4086820b0afe00e401193ef07361b445878cdd00b247549808711038e199c02080af15aa03b453e87e913b626544e88b390afe274c6ea8a4b15da2464ba486150c32247432984e11ec621dc45288b90672074c457404394fa015c0278015021a082c2bf803900461b6c3f289d313a2276c5df8c79132a166422d80430f5e1da4407868d156e19449118d4d1c1e416c0d684d48087292c4ed899513a6274463c804280af013c105803900460054086839b161e531c3f4805913a6475448c866701da0792027c01500464fbc56a40438afe2efc2cd859901c6297453486510aa2353c82d80868073005401193ef009d008e57080430156008c00a8039021a0354105857f0fca274c5df859b00b2015c7d8815b10221d9c59782dd05c24fa41919331258a48742f9882880af036c1058015021a15fc06a80390086008c3f289d3177e166c4ed899513a231e448c80ab05ca58dc0798057091229d43e786ab219e308c63740578afe2efc2cc84610b3631e448c92511baa015a079c57f13a62efc2cd89db132a274463c8a5d0ca232546118167092e280a02bcab70ca2488c8ff8d4d1846022a027c10d28b6082a021c015021a009c07980431546292453187e50afe5032021c0f3004600e401380f5154a29f45258015021a15fc04f80570fca274c5df85990b36277444589d1120e2bbc1878461167215fc53282331a460ecc0ba8d93009e010c1be9148810f19dc91191ff0322021c79940578afe015a07ac0f3004600540868027154a15fc314805681e72b8453e820b0046005401c810d0afe0354928839b24f62d0c0798b53040250fc01f87e513b6265456a8b5304022a4c24e824f13fe284c2a48177264103ce10580150072027c086857f01aa036c3f289d313a2276c4ce8bbf132a166c02c91d5036215fc2cc846118f21b842bf925115de2adc2a887510ca2488c79381fa81b7008c56a40d584160054011945b021903368ef91488073008c00a8027007202aca9a810d028a033453d8ad315ca2a8c5718a630afe1f944e989d913b636c44ca891d0c5215441678359059a138407940cd828a043455287e513a627744ce888b019a2b5c3ca805901aa06c437040d5ac96594c170837b040d033655287e514fa04342bf89d3123a2efc4ed899513b236c44d3899d13a2051417280db1b260b3c06686291baa0d6427084df10ee))) (q (q (ReplayFast.packedGroup 6 0x1ae463a43959fe624d449e88a1169e00a21c9ce9d23010dfe73788050c662a821afd17106bd0df664381ad11450dae7ec941886d317741a880ba86cf16dc97f436587b643c21b1c71d0f5600fa0c6c5d52126063417c43618cde0f34412435fa11a228a1aec6cf016d0d6e531967914c10d664e88bb32b1620821aacaa505d22b520dfc1db037d0d4624d849d1ffa4c4a1a3cad509922ada19fc62d15410cf608687e904f3274c5f482788673058c1a0408d811a17549dd41b58ef206d2197cc0324be2c9c52e432787d248ca18bc67f030621942ea86c68623060c43285710cfe1774365430b8cf61cfa126c25704990c1e2878ffe839f15c40e7430590ca16dcc0c43038b6e17bc80d84f7317d0be62ea85b701b50bc65cb841285d72a9c0588ab885d302c455b415387aa47bc0a942e78fee0dd427a87448413296c10480b114b90b0636986d1185257dc37e42138e3a1fdc3d582128327064c1ea82c1093e4c4a0fac5e90ae244847e993e72506062400e85fd0a863a9c4e781f485a71c740ee81db007e3ecc22785e2859b0f541b841f590ca17a4941857122423f4c9f38ee303123aa400e841f2f8103fe9e98b5316ce07d407f42c5a35e4c2445042c1a70212b45fa4007800e19ca13cc00704f107e600381f881f7001c07d40b7800e02da059c0070165028600380a0806b001c01a42bd800e14da158c00706cd0ab600383628557001cb9c42a9800e5612153c007257d0a960038ca48547001c6cc42a1800e596214ec0071ff50a5e0038e8c8527001c748428d800e13f2142c00719c503fe00380fe8237001c08d4283800e616a13dc0071b8d09ce003980e84df001cac7426d800e0a32134c0072e55099e003941284bf001c8974259800e0c9a12ac00715f5093e00382a4848f001c1494243800e294a11fc007150908f600382848467001c50d422b800e2ab2112c0071601088e0038adc843f001c584421d800e2a6210dc007157d085e00383ae8423001c574420b800e28da104c00714d907f60fe87f72fae15ec0f742078eb21f120bdc3e502f5080e8ff8c951e5a3192100c00715d239bc56941fd827e1fdca4a837283f71d5c3208d8c83e7170c0f7c4f506e907ae1f5969b237907966fc85691305077e3ac880704921b820c9c5d5095a064a0e9c5d50175073607e81b790ca3aa43e987d50ad243820dac47f006105360038ae90f5e2becadd877d1fae352c84e826f0a56586c0a68fda835b1d4c31b8d8c832742b42e4419196722ecc1e48bd51049061600988ec82eb31e45d985850cca497c603931d1fb226d20b7d33b235e59f475040938312024a08fc11f28e505b63a6816082cf2c7c3a687e713a62fa4403812713a22ecc64390bd22e618dc0b3918f112a5a0c99d88a082cf1f9c4ec88f11b62274c4ce824905361b943de81ef095641da0b0c1270dc261041248ffe82b72c843f08c332185044e3f489d91b62274c5df89d10afa55dc0898f47020d054e35995128093001c584958f00922afa0a5c8650316514c15341478136459c15341438b6e17742b898190d8a17ac432981c828317742b898190d9a3d3c8564131800e2bca08bd0011f8d041e3f489d118f22ecc98e855681c71fa4ba689d2815b17bc27b873281270e4c04940ab8cbe1e3c617402784ce1f92003c0070ee2009a053c18307be1102049d7d7087d009e06b800726be009a040cab70b0a12d2029c337030a01bc0754043a54632c201cc4790bbd009e57a80070072010c1d28027171e1dcc40c40278072010c01380070022029c3f289d913a236c45d98aef000e0e94029967f1526342c68f405380a62b5c04080aa80a7001c19b83a501c61af4879993f0cce32bc30d802d00a5021e23185a081030cf46a5864f0411010e57780430072009c0038087239649748d183212bd6070c040869d1bd617ac29f809303463ff43df40818086001c043925d2bd6254c01c80592396009c04080ad1b5a1e545c540ad95ae283c47a8aa1145a29842bf831d1ab6337461789d913a218c46d88bb319f607cc84e408187a6001a021c039004e010c77b80870fd227445d980a70102041c00383a529821bac212837302022fc419e40a7800e0e9480f8038810f2e9401c4081aade2b52021c08700732bbc5708039000e468c02181b126962bb2021c08100862b82040c039000e0e9410f405185123f0c9c940438072001c190925d004e045c04080ad00a21f944e989d113b626745d989952b560ec402181412bd604c49ae8305014e05842f54141800e0e9403a902080a3001c1908141116e1b5c0284141800e497470590e72b863b9a040c1170696001c01c925d00b20c8405681410fca274c4e889db133a2efc5d98c79132a429c74c9171114a2c844a18043010257ac2f5864f156e2a942be822b20a6167422392988103001c1d28e0b01021ff20a0c00724ba468c0de8059095a3b9c55295eb0f2a170c2f541178072001c8d18117305e299400383d5230d045e00391a3037a299400383d51d160502084c09b163217948b390c4810311cc27b804f8ac216b2021cbb3214e45c474c88a10caa284c0408ab680732bbc57081170072001c008810900861f944e989d1133a2ecc101804f162e3e7457640438212001c01c83a5022e009c74781b102862ccc76e86550085050e9e08d2f0155) (ReplayFast.packedGroup 6 0x9c1f88437a67216dc190836701b222dc9d38cb121b62914219d3eb09d60dd220ec0650fce009c20e8aa50d9e0a12214c7e713a62fa46878ad4850b274c5f48284884b1b3cb86441f864200ac1d184cb30f64eaa20ec0650fce274459c8bb313a62fa453280270f5e105456a8aa52c92292c8458e992716197c1638b2722c222843c989b4883700b4144973f099e3b642e184e708334c7c1ba441586424ce4387840b985222da032c7e7004e01941e6824087a742f457743cd8baa50eca78802f03925f3c5c2434586425b9c369869c8483307c20083bb15a90196013953f0fce276c4ca89d11766274c5f48a6520d2036c5098a9315aa09045779083214e45c4032904884831f9c4e88bb314ca009ca9f906901b62b5474c89d317d2422c59c89070f5e1a64b248a4b0cbe0b1c1e48b2722c209044da89ab1145036e2ea85b707a6036a131d6232559009e0988af515c2098c0138a6514fa5b8455b83810fce36dc1a289d313a20ee45bc8be9176643dc97d92030eae3ffa1dcc3b92645098e0988af5079a098c013988a879b098c01383cd2e365c7a03dc07b148510262f48832879b098c1e643ff8fd20f464e88bb32b165922131cae10802009c5328af5156e0ffc55287e92d2e02c42be89d313a22b545f48bb3180e43dc68483611e8a041c35c88251046098c3c88aef0c9e2bb443280d90d861b241a490db03060f4401f43ff87fe2adc19087e713a6274485e982502e90ffe2c883210fce274c4ce8be9304a43dc57683ff0d3e0fcc5778b1f0e9a201c1bd839f2b3a142cbaa43ff86421f9c4e98ab713a22ecc1b08be921ee31e456a958b1a56422c0fd8c451fb2228c1d885310b7e01e418043f38f563ff4190972f075313bc2b0891f05bd0e6e1d88ffd104a193c40a40278262009c570407b87920b1c5d98b390736279a013caf507521a7c013807b0b62299455287e913a627445df8be907e243dc1b4974c87e3299452583c9058e2ecc59c964907374584608839a87db219415d8097130a09921f2d1d10bea473a1d4cae115ea1fa44ed899513a22ce45d989d317d2009c03d8a6515aa292c55290f70c7a422c74d81fb1f7e0b1c1d4439ba35622aa013c13115c22bd4013807b14ca29f4b708aa5068b0e043f38db713a627444ee93230c8a2fa45d9888b21ee412c6d58c8f1a1a104a013cae100f6009c5328af5154a100417287e713a627644e889db17d236c45d988c921ee0d1451883e515de2c7c85e90a7097a191c1b380bb112e284c549815b002643041cd43e58fce27644a589d3177e26744e883210d3e1ebc0a58a1306d202ec0e88a931b1a004c2338d190c8e12ba1b4c57f0c66473c6c9805b00d50d161a2874d15de0aec18143458fce274c5f4899d25920da4bda430381b2219419080a704cb1ce4bb68ea90fb102ee2ee93bb308e02ea0e8d76d10ca0504181976c804f04c403d87e713a62fa40e8802700f62b54552938b2eda0c84132402780f6009c3f489d317d2074656a905d307d009e57a87e713a62fa403d827b15c21ebc03d87e713a62fa4256832315aa2a949c594512eda009c2e186d5111e20547fe419189ea152203dc07b026104be43285d5025e43947fe412f81b20c842ea943b12da5cbc01791b1091e1c7c856407b95ea0f940c887e713a6274459c8bb3025e16c41a28a65022e28c45259649009a0b1c9d78f530cd245840e8807b16423dfc43b434593a626742ea85b70b4a116cb4885ef068a41e21f2caf5025e0f4c3f389d313ba222c4e88bb317d20fb45328a7d07020f946db43ed825e0f4c2ea93bb03221f9c4e9943b0642299485e8ae115de60944328aed1d4e06dc0a080fc87a717541e985a883230644098419f844a067c0a643df838a06f41f8426b857617b419a85d52ed61fc4636856f23621d0c0c190e52b8a4ef4106419195ea1f9c4e8826b025e29942ea8191149509ae09785d514ca09ac3f38af513ba222c4e88bb313a62fa485e94a707bd0f9697d83b929490f7e53e841d15dd09ae0978a650fce274c4e889dd133a2ecc4458af50baa169422d869f0b625a441ef83812096323c6d583b9082614cc13588aa87bf16dc3cb920114f90f4e2db93bb2bae17aa097c12f02620f365328af50fce274c4e88b3917662b845f490f715aa292cb2481fb21163a64163865f07534584451412f825e04c20cfc5c30f2d04be1e68a6507020ea41e6812f0fce274c1db8a651b6e2fa497d850f070216c40cf83b915e90f3609787e713a60eb453e43bd95d62b4c1ddc62d086d0ede0289536875b0c841d786d70daa57dcb02412f8fce274c5f483ad0802299497d812f2ed90eb63f389d317d20c8c1da83a906f65b7416e83b72eda0eb410043b7837a3b9a1daca7d07670c8c90084ad0b861e5c1d7cae1075b609457643a99f222fb2097c3230daa1b5cb5d87fb2bea1814b22812f042d0e462eb84ad06a2170c2e4430d847a03fa14dc3911d4904862db87970f81045e1e6921e80af1fb44ed88c913b223c44e98be90536004c02b88ed10120484092830c80af27445d98c0500260ea408b889713a22ecc4ec88f10fc22c84411929700ad045e3f489db119219bc08b429b8eaa0a6c40382491de10eae8fa935287531d4c2aa8d8d0a162ea21d2d095185d0e8679b8578810f1914043439b9fb230bc7e3878b2002)) (q (ReplayFast.packedGroup 6 0x36e15e821c817b071cb73989130f60c8c9758267026a0c040188df9056e1e742b380ee811b02f40138361011a04443f589d11672036c0b1959881b70d8404681f70fd6274463c89d91296274c5f48027013e02f4088869f01b61b6c3d7810d03ca16445328aed1462284c55b8a93307e1e7c00986370c72225c44c8959127248ac74f846f0abe198c83641f7817a044406d909303cb1fac4e98be9004e07940864163909a4e24397408d817a036c0138163109a19f417881f70baa172404698570e5107de01380bd021a1fac4e98be903cb07dc552408d909a07940464361804e058c057810d2e360cf6a0a8aa4865f0c94a9b8073038648d4179c5ad08f246b20b1c0bd02230cf401340bd81b64ce42008027013e04345328aed1462044450981630d3e114452582c705e62a4c6ad801313a627444ed8b3918f223241978aa5079a2adc933808b01065e1c1e2866301790cbe5f48bbf0c6615fcba48ec516ad0bce2288a4b0222284c99c810d0dfe424c2b88aa5019601043198ab70fd6020c5e589d108b631e467b82f282c7009c04f8aed021a2b543f384c9065e2ada088c84f066e0d840c58163022259421b0c0af013e2bb40868ad50fce13244e98ab72e9a54fc5524355a82a2822197c0cb004d036e06d8027013e5db4b088a6485e319f44269818829f298cc128a6681b7036c013809f2eda04345328aa500f615fc2289411149504de3f5811593a62fa41bf40db804e027c532976d021a01ec2288a4b058e053c067c5d5198501ee08a8ad4805b0e14406402b83be463a013c13115ea009c01680da804f2bd406d802b004e5a345328a7d14960b1c1c0807b15da1fa45f68eaf0f3e307c31b842c80f71ebc38d80cf1741009e06d802b004e299453e807b026e1924552413794fa5b9c518922d06162ada06dcaf501b600ac1788a6514fa2a94525832f15da04dc55b965f162a5a5c044878f0f220ee43cf88a2826f0bc409b869f0b620fc45d0432f8d9e009a178c13701b600ac0138a6514fa5b845528381065e2adc3f496972376274c4e889dd0772241c5d9888b06c20bc2197c38106ce1b3c5098aed1a623abc4e889dd07722ecc44587931046323c8d743079136524c72d413781b600ac09b93b681b72bd4015832f2e36009c84980db0fd2274459c8591060e5b9cacc430780561fa44ee888b13a62fa434f8a6514fa5b84518983f25f60ee414c8306865f2bd409bc02b00f7299453e96e116e62b52015c13100562bd2026c32106ce16dc05d81c7312212b497595eb23ae406c1ba402b805601ec016ca6507a61f9a015ca6500f600ac016802680730d84abb86b915dd00b63679802805704dc03d8027064200e4026802d00560e8c9f492ad274e2c2c9ee87e713a22ecc19784f70ac10cbe3859768809b009c532804d00f604dc01c8a4509fe1f9c4e989d913a22fa46d886cf05bd0bde01d85c108310b7e5d98aef154a5da4bf890831a123d14abb8241800e4bd20dac1c70c4900e601c8696826f01343f489d1176601ec01386cf0eed01ee0268a65004e1b6c3d7807b026e06d402082410fce274c4e88bbf17d22ecc08b832f154a18cc68492c923a216641c1850d0eb61e3c0324241826e219406c813b048200b40158189100109063f389d11766274c5df81370276036419088650ef209041a4864f10421e0c3e986f705be0a3e02c91cf1549090652287790fce04dc09d80d913a6246402083490a3a193c26d80e50c2504ee06c832126721bfc2c7801d027600b41d195832e5e11d47fe849909a506d601387e713a22ecc34c832f0f0606d401680750b5a1bc45c241b590ca5f4424086e9036904de12087e880f7009c0268a650fce274c4e88be917660a3c17b869f00f60fdc5528d092aee1b3c2be969706c22bb41aa879f0f22155a01cc189074601d409b85ad260200e21fbc6d10da65f3cafc85ad0de22e1a1aac823164e3d143cf8a4c85ef01341ff828f8fce27445d9804d004e0bdc43280d906aa0f2c3bc813b0692193c2e085cf10423ff401f878305661c7c143828e87972194190802d03125cbc38c8ffc82774ce42c7801d0d9e1bfc06c88650ef2291438b87f308fa0acc09d851d0a7a1eb21aac0d906423bec3bc8a4509021b4c28e83fb0b590bde02680270d321f9c2008354831f1bfc2c782f7003a1a6c1908b83148a1b44ac14065870622543ad85072d09013653287e713a627445f48bb31672019420e8117009a063cb18866907ee0b1c1e48b2722c25fc455288a10e360f2c4da43f7a17a293a0c7c02714ca1f9c4e88bb300ca1074026818f0642051c9d386cf2fe21a741d88708828f533c0a386be831f093c3e683b1023a0f24b188655148d0476190841f148a00bc4b6900517a6028c975818f038e4bda026c41d00ca1f9c4ec894b13a62fa42d88a65004e1b6c3d7933904821a7c0a5804d003a2a94684863323a24b242bf838307ee1ce42228c91282a14343ad8897233e25044ac8a93146219a408e444590ca1bfc2ee85710e2e1fcc26b82b32ecd0fde3d786db0e360fdc648404d8fce16c4057804d282a29020a5d3390642052c205441d80ca1f9c4e88bb30b62009c20e869f088a0fc4219c32106ce4e9c21983a330f61a72219c36706424e9c2db8a450d9e5fc41d88301086657d2222c7e713a216c420e869f00ca) (ReplayFast.packedGroup 6 0x5db423b839b235a2f4a028c401000e01440518ef7015e1f9476082810f360882140ca2d0626291a110c0a300a2001c77b87e513a62fa4a9f8a652116088436d89d1176602bc20087af1d320b1c32f86cf20ba201403287491cd22932032c80500ca2022110cad5014601440038ef700221f944e98be92a7e27445d980af14ca100457a82c70c9e197c11086d705010ac66878aa4814701440038139015e028ca0a953f15ea528c1584109948e0c5450740c9862a292a051cad5267201443f289d11766274c5f480af014629942008af5058e197c1108af500a200443f280af0146299420082c70c9e0a0400681090bde128427785c90ba62e0c06497e8850317bc27b8280858f27445d982ed13ce0a4a084c57b1029028e99c805114ca001c184953f0fca486c4e989d1133a2ecc1d792010f2e0ea432789e7149101462008007014601443f289d3021202bc1db91a52e9a0ec455782b1a4ae2a82084c7e5183e064450983bb063a28e2028c0a314ca001c18480510322042434c8414853b4174404425f8af6392a084c7e513a627445f48bb3075a042428f857b102a08820c8ca2d063a283a084c4851ffa3e4c13140518146014420d95a281472994200933901461f944e98c1f177e2fa408483bd15aa0eec0c88a9b1aa62aba0c8d201005e12b413193390c5a0b0c0c8879909d2535a084d339000e299405187e513a22ecc4e98be9095a098c15d84010612170c1da80c303fe17242e6849f111e57d417e81bd0419030e25685c304c6147c04d8ca30ba6127c90296450bbe10c43cb822115a9028e256826326720aec38683510212028c06181971426097c5508ad30fca274c4e88bbf17d243dc1b4425f9b4a064412f426397ea121212fc5670f321f5a0c8c739283d030e2eb92010ada11ec06140a382120d443869339095a0e442e185d3014600fc2b381910a8217ba0c8c19105761f5c2a4825f0a2a13c4218839d2c050886bb6908b0586201c14e97590c820e0c74c822083231e640c84221912a3d14b42411182222012083c57d020d046e4e98be9177e046c8e8837b04c507963a9874915ed078e3f389d3177e2fb42fa85a0805b18e401640edaeda26745f4880701da0e045388a7b19ca29ca0e1c865066e449c0c582b305721c6421e803f02be173c070834900de6042033c0671d9906e65ee8aa2806b1754a9f9137006a16920d6ca5914b648645314199955e019c8ec8ac0832f18cc19f411b955e046c52d417d983e2bd41dd8a61217a2b6208dd0bd155104461528633074d034643281830b9e0d5a067c2211cde29e2003c00702610236b54870e81170d4c5344027ae9a2aa2003c08b000e0234013810d0fd6274c5f48aef154a18cc0f1408b811a001c013810d15de2a943198b1f15c102060c5833710a20f843018cda800f001c04680810235001e046808101a21f9c4ec88f113a62fa406786db000e009c086971b07a606b40888a652106022c0be8639113229f45098a93073228c447181b9002606646b1417d811a02043f389d317d2033c36797268117624404596da82235c6c2ea8bd101461694a1d8501056103460679093000d033e04680810fce274c5f48aef14ca2b845ee8a7c81170c8c15f40818102001c0468027021a0344b8d87e713a627445f48b3918f22bbc0d68a652106033c5098a4b156e022c16397870106198c87488a3114218e494a40d190a2107c34b4081804e023400380810802164434f810d0fce274c4ec89d113b626745f48db1167223240688aef035a2994841971b15c2284c5258a930e9a2c7c1638639112e226446d83c7116205f474e806300261b7c43c921281a302343f389d317d2009c0038081021a0f4c0d68a6521062b845258b1f058e18e42048899032e162c58d408190a20c841f096550c0610ec1bd8023a9321f9a003c13102222b5404680070fce274c5f48027021a008c1bf80d103fe276c4ca89d912962efc0f284010c5a2eac125835b15de24040d6808107722a4c6bb85591a9e193c55b85c9091a12c400986cf146502063f389d317d2009c0868bab03ca0dec9c1402395aa16440688007011a1f9c4ed899513a22ce44ec894b1b62274c5f481e50db6009c0868bab06f602041e981c30d9e39bc3a989010c5a299c5258a33152a3da4509908b058e004c1c98023072a12c20e1d557066a1b443fe4081ab3a4ab40e196da800f07940468027021a001c3f489d313a22fa463c837f15aa2fa45df84a70db61004086862d1756092c1ad908b01022bbc3a9889912722efc5258aa5058e15fc2cc844b08d90206086832127623134034807905f5001e56a808d03ca009c0038027021a034483487e913a231e40404007821a313403c90690fd2274c4e88be918f239bc8ff86cf000d0f4e0468aee878b2fa413d405f989a01e456a810d1cde47fc02f8ab681a304c40688110877318b48458a930ab212fc1d1c6b10cae3c721b0d41515510d6e5348a5b097a0f92068c7e713a62fa419b81e5004e043456a86d317560dec06842fb975647fc1bd826315390ade9d882b718990bc608680112762313459d82b706fe5db4b1b8678856f01cc17d960483ef60ec1ad862d15b229e45ee8ad283cb023401380ef0219058e8f58ad881df1f9c4e98be915c22bbc8b98ad4811b0234098406d909a15c42fb8e0700d9)))) (q (q (q (ReplayFast.packedGroup 6 0x1f94098879b0145030e0068af50802001c184973f1eea026c65183b12a7e1f947e389d313a2193c5f48bb30ba6127c098920502fa62440618a648297145c1a7413b84160c4c121412f84860c5411940db81b6084208bd74d07762a8200ec20b063a08ca006c01d001a001c082cb6314f903a611f830f0485003600e800d000e0386518831914f9014618c8a26801b04c400e8007005a0384028800d003a02bc262858f0fca274c5df89d11766241c5f4899d14ca2bd45708a93154a2adc53e96e1070236ac87b8d190afa55dc7ee8e351146364c562827124410386003801d001a5aa401640d994220c6c53d4051800e0074006971b0059003600e800700a20034064c23f0632082a006c007003a014441780c9001a001ca4088310fca29e40588a72801b001c215830900e65d74a9b825b042e132c006900d29ca008417980e0801b001c215975d04ce01cc1848997001a0412064c0070856133c14491a5001a44cc710809b20f644fa028c051026102ee3f289d317d202ec56a95032eb90146028801d04f21f92028c051003a444a05dc02d000d02660768c9a80a3007400396e700a2021453e831b143a280c507841714150216bfd975d2a6e099c0e2808500610146003953f005b108453e401d8262001c028802d0132007405d8ef6803b02640168007003a076c19e401d819200b400e800703a21f944e889d301321ebc184869901a260940ba8ab68193014404c80bb815e17b419e4099805a00740288865000e0c2404c8ef71d8200440c58021014e30042208b83076215bc3d140a78bda0acc04b81c316620d2204cc02d003a0144003830901b20f2c04c81d1014e1f944e989d1133a2fa45d980bb019203a43bc95c50f0639841a440e981b2219407e830301d102ee003830901321a6406886990b221a7c1f982ab0586058440340a7800e00b418480510132007409d80bb0192029c068ca2f063a2842064c0990796219415982b9012e00c41ab80d1085e00fc273904506e9029e05d87e513a626744e88be9177e219400383090606029c4028807024e0dec552843b0b2619141ee8ffd012e06ac0a78a3103be24746c9831d059e2b1205dc5e9081216942d4847b2b85026606c88650316514c36480978b820592016c007005a04e404b801d00a202bc2f6834107622bd47e394150cca2a7204bc0512672026404b8007005a0aec43283090fca274c4ce8be9100e0dec11487f1030658ec61e87ef0419025e15d88650e72505c00f809707da173c1324099805a4ce415d801d00a221940038309002217b41a086a307620dec5c1856f0692193c2e7826505fd00b600e805101322bd499c82bb0606063c99c82bb06060364432920109fe29943f289d313a22fa45d98807005a045c1bd8383112a08a43f883b11046480c3c191af0ffe2ae204cc051003a2bd499c82bb06060364432809901921f944e98be9100e0dec1a480bb0fe103267238783282e21940648515025e1fc43d48ffc825f0dec40389e317661f2c41040e993a627445f48bb3100e0dec0b840c98796552a05dc5c11ff9026699c82bb06061a7c2c892010fca13fc4e98be9100a201c1cf838314c900760288865000e0c24064801d1dee00442f0818b004203a404c80e705660864221401d81920144432800706120364097814703a202ec0a5801d01fa1f940bc873905560c0c3e982b30f32098a00ec5dd0622611c0a3801d206e2194c0c90e5215a3ff4812972f08e232c20e8ca39063a287205dc12f086e074405d80fd0b6e0f2c06c8865000e0c243f289d313a22fa45d9880706f61b240b882b30572109c131803112da139c17b81e082e31f6c987843a81930144003830902e20824158826b01920d52135c2b1057621942ea943b07be09ac106963b187a060c86a9200856317840c586a3043343545c1420982e24ce40288007061216dc10481d3060a007c1f68051003e025c99c82bb10ca001c18487e513a62fa4403837b0d921fc40c1963b187a08340d88aa515c2351454941d38b6e21942ea81d33032439462e85a484131c54351417180a204bc15d9339060605c40c7c7e502f358844e94171825e4ce415d83030176014e3f289d3133a0864552405180a60144052caf507a21f92032c3bb15e9014e57a8ad500a610043f28c1f0775014e57a817100a210043d7800702f21b6c34c87e513a62fa4029819104121b3c17580a503b60192029c05102e205e434c818f0fca0cc401086db08021ebc0578053148a13fc5328ad500cb274c4e88bb317d2422c74c82b10cb6197cb618064856327445d9905d05d905e60b8800702f2088650981db863a28c20bccad502e201443f289d313a22ecc1d680070612076c0bc84ef0ebe00bc76c8ea90daa535c01e822082f305e427b84f504433ff41958485204a46b20bccb830ac20e6c2f782e312da068c7e1417195aa2bd499c8051000e0c2405181710fca076c0bc84f709ea12b415f91090909076e4e98be92eda0ac20bcc9d117660e6c6f5922917a505c60bc827d069e05c42d44179a4020aec23d85ad04420b6410681db02f257da110d20108f616b43fe817989d61582051c1e705ca100400380af063e244c48a87e511be274c4e889db17d22ecc4ca80a304123a64845817905ea225c87b8ae081470244bae953724020dec0de8807069e) (ReplayFast.packedGroup 6 0x60ec02f82a480f30144b8d8069001a027c0988077803a0262034c131003a003402880772e3602bc08687e506c2274c5f4983b022218cc82c405fa84606e2028c01d001a0434028805f00d21f944e98bbf17d207dc06d406980a20074bae953f04ce4aec1a7405f80a20074006810d013e017c3f289d3177e03b406d405f801a027ca9b975d03620dec11791651a7a0842028c01d001a043402887e513a62fa40fb813080a304c4006809f045e00eebfd80ba803b0034003803b00a23bdc9d8805f003a214436981e1051660e200ec05f001a00ec00380511dee4ec41f0801d021a0c240c880a100d23bec522802f0fca53644e989d117d231e45d5807906f625f2034c0070612003401d80511dee017c9d88069166a01e6003803b00a206440068ef7189a01e408691ff0c3e0c7451440a187c2042a02fc00d0076001c0288ef707c20074184805f10a2513c30182ab26da10ea02fc00700760144068800d003a04340c8862d00be36e4051405f821a18b404f8da480a3014401d80070b1e0e2c525405180760034086800700be04ec626813300f2026c028405f80760034086800700be028409981470c6602c40968db9278d02c6003803b00be00340508133028e043404f82ab0c410286006805f015e00ec20080a101621f944e98be905e10286006805f013e028205dc0850219017eb8d803b001a0adc0038401021a0a0431687e513a62fa416181f9010100ee003805f007604e202fc14f00be04c2058c00d021a29940cb87e506c202141468db913a6276c3a9875502c62a445f489950ab212fc68483a280bf02c402f800d021a02ec55286331682158a05dc00d021a2bbc0cb8db915c102c602f800d013e0ce499c8131014300340868097aeda021608a87e480bf00ec003805f159e04e202fc03b000e04e402f800d021a5c6c098808195c22bbc3d08ad480bf00ec00680070612027c427804d025e58bcbb682bb22ca34f41bd81b10fe208344e698bc80bb45949998d3c809b04c4006809f2eda5c6c102810c807700340038309189a00ec02e990100990176b73804d809a04c2028cb3501410136006803b09760f840268851289e180c0a2936d065101363f289d313a22fa463c805e807700340038c4d00f20b940f38401021a02bc04d831f122600ec040804d0fca274c4e88be918f229940508361032e0dfc84188090ea60e1444b404d989a026c0408079021a2b3c3f289d313a22fa463c805f014100ee4418ed9007e0f84427879d106d0036003803b001a038201cc05114e50036003803b005a001c01d81050b1e01340068a65154a0174b54803880bb0174026c03b159e5c6c09880bb010900ee058804d0186001c01d81710236025c00680a3003a07443f289d313b227445f48db11766420c68484bd0d9e5fc4bb48f45180a09020b8ca27063a282208dc00714060c7451040c38fca025c003803b01623bdc02680c3003a074400689d11766046c21940c38fca001c184800d0076013404b80b11dee4e9c34e80c303a105965128313147d051ebc28a26825b293c1898a34816300ec00680b1000e3b045328097084a1f9208ec5c109ce0dd2058c58f012f00ec00380970441028e50b831d1469025e04b804d007600340038a65154a028c55b81470bf204ec027c04f1525029657a8ad5156e2a940588130812f013402ec7e513a62fa4006827a809b00ec00382210076001c184823900420174026953f0fca27445d98af52b5629941e4858f025901760c58d94809b04c4a9f803b0fca27445d989d315ea2b545328ab7075a324c525403b800e00ec09c8007009a0c24348404d809a00ec006800702722a940488a930262013e3f289d3133a2bbcc678ae0809b00ec02780072e3604e201dc131009a017401d987b170613fc00687e513a627644e88be91b621b3c57a82df14c9013602e803b009e003402687e5023604c202ed6e70077013c0068a6500ba2a9401d803980722ada01dc4ad04c600ec3048131154a2bd428f87e513a627445d98be91526025c3d585632fe227243228506812f18cc2bf90bd24a22b9202ec13115ea0034900804f000e0c2477d802f09c6068453280a5003e11543ba87e513a626744e88bb317d2175455b85910d3e0174b3f814515c2158c4e4925f02c101764e8871b00ba42f40ba405da40213bc2f7805d012e1adcaa840a5828e5c6c55b80a3954a00e63f289d313a22fa457a8131176600e2027c007014604e40068af5014a013c3f280c386b21b3cb3f404f814a071c051804f001a093c57a800706120d140ff87e5023a4bac4e883b118361732052c0a3009e003400f8af508022b540d087e508aa029455b827d026202c455287752401029600f81a108aa100457a8ad50fca307c4e980a513a22ecc25682630b86030c0ff825f2e29030e25689a7133a2bd490083b3033d013e051800d15ea001c184804f30f65b9c0e3837b17064bac367847d060206d41d887392fe227d45f488070261013e0068af508022b543f289d1183e2ecc05280c3156e196cbb4813101622a94900847b09de013a061c00d08022bd456a87e5183e274c0528be9072209ea052c3bb0261028e05180a50186053e0e3800706120942061c00d0fca274ca9f83c48147028cc3d8acf06f61f9409889d317d20a7456a40a3818602bc57a840115aa)) (q (ReplayFast.packedGroup 6 0xddc7dd837318261cd41ba404d8676001c898837b253e04fcb4e40478072001c0238f0900925db43f289d3133a2fa416194cb30b25f8a024c0070fee470c00e8020808f01ccbae8bc1253e04fc2d680dd08ee178a01ccaf500720044bfd81e7008e1f944e989d1133a2fa459c80492eda0b0c68794cb0c8e1914bcb828314f24d4418783bf05de541496b40498dae001c3fb80112ff600e419d801d1f760dcc60983fd02aa0dd40af84f70469011ebfd8aa480730044bfd8157080e2a9405787e513a62efc5f4803915822bac1548e49054e3f743ac891d1a7e3c6444c804725a900e63f289d317d2007401082690585008600387f706e60ec41f48fc7007e193c0f7401d8fca274c5f4800706f64a7c09f854c80230044003838f071a0cdcc9f82dd005e0a5416d4011800e307419b801d009a014401c820b04220894115821f009215fc036818b055e04ec00882430fce008410e82a313a62744b1e872b2bba26745d980592d564c2c07588970bc21f1c10d406d8092001c00e804d00a200e410f8c1d045608941a5822304da093c06a806d048501260038c1d003a01340288039045608441058337071e01240c582af027600443f280fb043a0a8c4e989d9133a2efc6d8894b00de4dc45c6406f843a089411596ab0d3e001c037864b2bba3394150873906c617842db879704620db2037c74f0aaa07a411d4049800e007402680510072087c60e822b044a0cdc1c7826d049e274c4e8806d2f2226744d38bb30486053407a804880a30cdc1c7810d17b20f6c8c2982f079e0b8c21c806f02fe19d201cc01d009a001c60e8401015e00e4157801100ee0d840288a27155e2a8c0a3816680ef2b8400e804d000e00e41578011183a1a7c03b87e513a62a4c4ce846726b62bba03bcaa3028e2aa43f38b1f0e9a274c4ce8be902da201a01cc01d009a001c60e8401049e01b400887e513a6276c5f4899500ee01e401c800706962b4ca658ae51a1e156467484bd023e1ac201cc40115aa18f49aa812d007101e60b28a9715225f8c58f40778fca27646d880070696289c551814715122a841468aa908ca1d340fd8643231e4592036c337071e0f5421d83cf05990136026813080d32efc5f483e480a318cc2bf800706961f946dc8c9113a62a442318bbf17d20f943aa92c8809b024400e8007183a013c552403b88462bba01ccbed1b1a092c003834b0eae119c0f1401d800e3074200834b003a01340ec8039043e082c09d831323de0abc150821b04de09b47e389d1176631e4603836a8073001c02681d9003a0cdc60e838f015e00ec0108039031621941579127124610f40a383d901ce5054053403b800e01340ec8c1d071e1004057834b00220abc3f289d3183e26745f480692a261fdc15582c300764592026c007183a0cdc1c78401015e02443518aa5009a01b410f8211043a0a8c11187e513a627444ed899d177e2ecc4ca82bd00a2095436f82ad0e8e341c0d882e300b218342d0821b0c7e3e6c8f7889511b6090cb378e9b186a0b12036c007071e0cdc351804d183a024405780398fca274c60f8038803b00740984051800e0e3c0fe87f70092544c121401d800e00740ec8c1d066e0e3c057805100421fac4e989d1183e2efc5d98039031621948938923087a0ec41ec80e7014e0664a0a9203153900e65f48bbf133a1004003834b00be00e4034d415022e2aba02fc2c30a9a532cbf1812703be34648c74051800e007419b8c1d071e100400883d5055e014414d880a80a31f9c4e9899d17d2001c1a5976d05863abc01dd4cb00576104093802a803b001c60e8337071e02bc04886a3154a0074026803b0fd2087c1088243043a088c15189d313a226745df8bb300920af474d81fd04aa02ac36f8d07055a1d1c16281b1112a0b8c31f93a4809b0aec1c78bd907b6213cb59403b954a1fa44e98bbf0076505401c403b8fd2274c5f4899d2eda0b0c9c594cb0c3a1b7a01cc007071e1fdc0fe8b2923f20ec47e3864f05cd00760038c1d071e0cdc3518aa5015e04c4a0a95130fee0036bb68428800f001c184800d021a007401c842b01be014401d989130f604d41bd821704ae06fc36783792db60134a50808a809b6244c3d81352546099c0e382730e02203c05e848280770144003801d0072003408680d90076017c045874d0099017e00e80510076001c01c80d9001a043418487e513a62fa4c1281f706f21b543fd96bb04ce50f2028c039003a001c11f831b0465013600e800d00f2043201dc00d013e5db4003801d00720364003830900b900e60068007003a013401d810d019200e405794148077001c00e804d16260cbc01d404d829e00ee00e800d021a001c01d80c9009a014401c86333089014601d804d000e0074064971b003a00340868c9d03ed0136003801d0076013401c800d013e0aac0648621021900ee057801d000e0144074803b00da017c0288007003a03a403683f509e61d34034406d800e014400e803b01d2003404f807700a2001c00e80e92eda01a6b8d8007003a03a40068069021900ee003801d00a203a4006810d00da0fd4279874d00765c6c03ccc9d022100ee003801d01d200ec006406d80a2003404f806d003a0034086800701d25db4034cc9d019d014605780512e3601a403c813100bf00743f289d317d200340868361035a) (ReplayFast.packedGroup 6 0x1fa2029c04f0022012c589953f00be065c003834b0fd204dc5528bed13a62744029857f04962efc5d9859b0b321f34091850d077e463a025c04f0e1e012a02fc04f2a7e012c008800d021a2bd42c78b130fce017c4e8967f154a2ecc56a88232716014c1df967080bf1b3c025405393a22ecc4e98be90022003451e8a47149e290414980f7260e5a0c98c835e809f0fe4025c011001a08f4003953f0096013c07f8096809f065c0068011015e2bd456a8a7d0caa1f947e380a906c233a407b80850782100c3aa837c809754fc2d88011021a2bd45528ad514fa18f43f280f713a627444ed89dd177e2ecc59c899511163efc0278a4b064a026c0259568809f02bc18783bf104609d405a404b801a0044a9f8aa502ae013a01cc6d70fc50036098800d000e00e4b8d809f016e004402583f916260434057805f0fcd00e60258011000e003404f80b707f22c4c01c87e9021a0d1c5764039801a0434003804b0dc600e2025c131001a001c025971b013e02dc086801100a62c4cbb6806781ca3632029c00d013e012cb8d810d015e0cec3f2941513a62a8cc128aa6809704c4006809f2eda004400380b7021a025c0108b1300f500869b68a2a801b04c40068af4803717840398f7d00e21204be4400d801a006c010971b00221f944e989d118f22ecc5f486cf14fa2a94022cab7006615f498e403397662adc5528aed0afa301c4314021803600443f289d10982163c006401b803600341fc8011015e163c58987e713a627444ee8bbf17d22ecc59c888b00425c6c9768c110d9e2a9453e8a3115264c6414c8a4b15da457c8889695113222548d588b11f320b2c7b1845d0b5d0086008800d07f2163c58987e713ba222c4e88b391766274c5f48bbf0b62006c36d87af015e54fc9768c1110461b3c5528a7d15aa28c4549931927164cf414c96950eb6293413a808680370034057900d003601bc008800d07f2163c589801b201a1b6c3d78aa50fce27445d989d312322fa45df8c1f002202bc003834b0afe18cc96491d1049629f499d931925da3044b4a875b07de1434281859f23520114019401b95ea001c006801b004215c42fb869f07f200442c78b130dfe403405787e713a627444ee8be91766222c029806726320244411804b104902461e083c3077e290cabb8307020d019e0088a7c80a7277444589d11766001c0088b13001a29cc52083bf18fa208c025c64f0f06181c3bc87d705220934209837b165900862db82b4803700341fc8011000e163c589900d015e006c01080e3155d0086006900d000e004400d83f90b1e026200dc6cf0b1e1b44369885d0bc65914a0292170a7643fa006c1310096006c010800d0072004403b404bae360032010c01b0042022c01c40218036012c0068011000e0d9c04587e513a62674010821300cd00863f289d313a231e45d98be9133a1a7c003802104265db4403812700a219140298c791766001c1a5859317f609248c78ce515162a54abb931d2d29005e048801680431f944e98be90042001a048c7e513a6267400382132eda6164570404b809600e400685f72565012e006801b0096024204acaeb17d22674bb68afd1d9a164c12997490199024600897fb00ef2c4c3f489d317d2001c03b804d058501de58987e913a626744e88be9000e0134570976d154a164cc2086df03be191c44c85e71495012ebfd84a7001a006c008836715ea005e3f289d317d2001c00b802199d20b0c1bd87f72386008200bc7e513a62674172869f000e084cbb69165024e01443228ae101c25db43f289d3133a27445f48007069634f42c986df03be2c6c2308899033a250c168804b156e55dc75a400d815e003419e801b00ee03f4008800d01162c4c12380071f222fb41bd936b305e0dc49a68e410cb234e2006c01b0022024403c87af0036024400887e513a626745f489d911e2276c4ca800d002202bc5758a39150e20bc00b400d954a0124070800c8123006c03b801101fa01cc123953f069e41e42f78deb2576517c0ae80950a724152045c073064a5d744cb837b0dae5a7203bc07715e9005e56f81fb05522abc153913917da4c6410388951122256400b86dd0366582a03bc01b00ee022c048801101332c4c05787e713a22ecca0a81948123022c0088b13015e1f9c4e989d113b62fa45d98c79132a54fc0e0812904ee207c0b480f11cde5de4316879b0b0a4d442dc408b8072001cbae85a3253d01de008801b2ff601dc03ccb13154a00740064077aff61f944e98be900920b0cbfd804784d22a9200dc131008e01b400d406fa82a2aba036d71b0071017e4e9974d1549011e00d833b015e011c56f862d19d250541bd9131155d011e00d804700720cec00880072a7e4e1c898984d0be206f41bd80070fca33a44e8862d052e2ecc3328168808f006c057833d2eba0dec7c88ce8807302bc19e401b826200e400d804680a729ec5718a91156a38d41c3857d23725a52028c1611545011e003804d2e36011a026c7f71bd60d8c27787c88037001c01c804d2eda1c3400d85f70ae2136422d93fa809b1c3419d801b197230b401881210fee04740e74047aeda014a01cc1e7002200e4023804d15ea0074bb6800706961f948b289d313a226745f48b3900be0b0c1c4838729965e5c141830f077e0bbc96b98412a09007600387f7003a))) (q (q (ReplayFast.packedGroup 6 0x274c5df8be9154a4dcc8e74053800e008400a87f7009a00741918327238607cc01f4021802a10045528021004f5db4003834b0fca45944e9899d17d20b0c32386450075008600381ed002a008455284010fca006c1b180a480371f944e98be90c66006c402402180425db400a8aa50c4210040038015154a00840298335071e0034013813907aa1a144b682d3049d009e003976d002a009c66a8007154a0cd41c7800d0c7a042443282290b6e075438e9791031217ac01f95eb09ce10c2029d76d000e0d2c3f38d8d13a6191c322899d17d2201c01dd18f03be2b82013c335071e0f54166815311f64da4ade82368043005455280210c420062010c015154a100400c801b8afe18cc003834b0fca33a464889d304961434034401983fa001a00ac021021a006c00a801903ce00340038027016e037cae38d8d13a627444ce8be9134e2b8431c86370dc2077ca82819d033622342c2860f0e4e2ae2013c0210036005400c81e7000e009c570800d2b8e274c4ce80df13a22fa40868d8d0c7218dc37081df2a0a0674843888c804f027c19186d707d607ac36a8301016602745a140218036005400c81e700da164400680df2b8e36344e989d1133a2fa4403812715c261040ef86e12a0a067444680210d3e421c0b04021801a571c4e9899d17d2037c6c68ad50c82001450882d715d500166c68807024e164400681df0dbe1b8403888992a0a09f449c8005094e11aa00fc04f13a1006e19a801900bd005600c80070036007c010800d000e02dc06f810d00f619f42ea89b1226e0054a214021800e1b5401d96bb226d007e086838f066a216c0658efb17b21fec36c8ec90015006e00c800d0036008400f802d0fce27445d98ae100e65d8200fc021003600640068007071e0cd442d9201224a009c0d887fd00a604e403090e709d61dd430d801f03420be42f781a91b9e170a029d12507aa014c0f8896c80432b840038019001a008409c8d8d0fce274c4ce859100de18b456a86df0baa4372037c5b103ce000200dc019001a006c0378ae100e6037c6c680710c5a02062ea8ad480e70c8c02e40718fce44344e9406f803616c400c859103ce003403795c701be274c6c68ae100032fa44038127133a1b840ef98412a0a21fc000819d123901be00c806d8646017e02e8ae0803700640068007071e0cd415d885b2402449401381b10ffa006c029805f00c234f4b1740618fce274c3ba899d17d21754370820080bf001c7b0920110b60e3c00681d309d65f0c72c85ef131615ecbeb4053871e0f540c9897c8033108cbb681bb003100ee04f830c804f3d84506401995de003400c803b0059006600c976d0e361f9c4e88027009f2adc0ba8af480775db4003898110b63b9c50640278fce27445d9976d000e006400d802114fa292c57a9327069a2b52010c3230dae16cc36a87fb06025aec5f9401b800e0e3c0794019aeda2bbc003800d009a260409f87f7253e4804018837300ea6322008c13f0fee4a7c7dd80f4801b04c4006806d0041003600680212e36006455b8aa51e1200443f289d317d212f400d9165177e45d44e88c79176615f453e9577263a5a0c199401b8036003439e80c6801b0034577401b801a00ea00cc007001a008400c808d00a6006c008804f162636343f389d317d2201c1bd80e50bc204342db802703aa17ac12c86c70a2a0404c9f803101a607241704053815e001c008800d0042006439c808d004e006c1b087530e7a013c58987e713a624640298bed04962a942bf806080a7004458980210d3e003405786330c6e18e41528803155229045138b150eaa0a7c4ee887f111623740bd404f87f20062013c10d04b216dc2f081d50bd61c7436386c30202144429a929f327e00c401f80d30392089cc4e82608033013c00c8027031d013e0138019009e003485986330afe051438d8011015e0d843a687530eaa29ec5248b15061e33a44e9891900c1013e0108007064a4e4c7ba832726fe30f200cc00700220034010804f06ce292c02980191b19014e006802106ce04345258027154a004412c85b7000e178432381d50e3a1b1c36181872d02144429a929f006200fc11383712aba09fc53e8b1513a627445d9805300be2da404a840e80bf1b5c056405386760714a10404f828a012e090822d072e00e2013d71b0043004400680af00960084029804f032e010402f8b131ef204dc4e98be91232009c40487530e7a1d545528061815e3374091802911322554458855300c1017e1fc8021009e012c00687e5010a274c4e889db02c62fa448c8c79132a017a027c10d009d014e025800d0022001c11e804f07d6303c90486ed2791013e0088af50042012c5528ad5156e360c53e402180960044029802116261fa44e8804f00de2b543f489d118f2274c48c8be900e618b4404837b0da24c0409e406f80220034025805300422c4c3f489d101de013a02fc007069618b455b8e6f18ca080c40486510b0a0464468824b0c26140c43f404f821a130457a402180e6012c0068007159e0084af297fb270e06f439c8145253e02040a584ef009e0852029c053000e5d7494f80730b5a12040454053800e5d7494f837b2a6e01cc00681c700422f040a2816319d218b42d684ef009f11dc37a404b8022003411e80072a7e013c0258b1300a62bd407f8aa5050a) (ReplayFast.packedGroup 6 0x5bc44a40018002043400a800d000e0014007976d016e3bdc01187e71b1a0dec4e98633133a2a9400187ef0685000e00784010005003e0028001021a0054006871b001e00442158067003642ca008c007001a0e3c5ec83db2bd60a6c7338a0c801f1f944e9899d17d2003c403837b0fde0692007cae12d620016000809f2eda00540068007016e000c200832d00bd000e00a800d000e000405b801880030054003834b001e5db40008ae10006008c6c687e7024e274c4ec89d1133a2fa44d38db11766077c36f9841112e463c44a894d15ea59fcbb497f1000a586c1e183c116ea056c57b4003801a0882000c001001e5db400a800d000610ac00887eb1b1a3abc4e886370c720e1c5d9889515ea00160b78aec80070004200800f2eda001c1a587e522ca274c4ce8be9058618dc31c803a80032bd4002801d002a0004001801700ed000e0078002800b003c000801d0006003c00a976d0002003400e842b0fd6274c570899d1b1a459434f81432f6a0142001c015001a10acbb680471b190006003800f2eda0054006834b0b22007421587eb1b1a45944e98127133a2fa4008838715c21b7c370805d30820584000845b065a226444e869f069e0b9449c8005094e06cc2358003114e112a000c5b122ca0e1c006842b0fd6276c46489d11766274c4ce81270b221b7c038805d30820584000845b0bae0cb444b85ad05ca22e402c801f143a1a4c54d401f801a4cf45098a930026023a008c015001a10ac0088a7a803b001c0078015001a100400f80199dee2b84008c7eb13a626745f4976d000e0d2c6c6802b22c9003e38d8019002200640068a130e360054010842b14fa1f9c4e989d11232003c55b8af518f25e1c2c28bb3000e0d2c5ad920f0cca3a5c60383c100fa409c0c08f131266139401286370189003e0078015001a008421587e713a6277444589db132a27445d98be9183e007401a86d70811008657a800f003200540068007003e3bdc5778a3102ce2b8200cc00d001e005400c8ab70fca274c4e889db13ba307c5f48bb3132a222c0108aa5004e10ac53e801d0d3e2bd40068a13002a1f944e98bbf17d23f745778a31260e015c0894027804200643f28401014a001c0f6836280432bd40078007002a0064010800d14262adc3f289d3183e2fa44e88bb313b626544ee888b0856007434f8a7d13b236c45778a3115c21d346028057135900861c781a5305e00e200cc00d001e001c00a87e513a627444ed89dd183e2fa45d9899511160064215804b003b29f40068a1315aa2bd40bb933d1cb630d42c1968315dd003e38d800f0022001c026801d000e1fdc1c782e71652193c1d88fc715e9007657a800f002a012403c401180362a92007c7af000e1c6c0068015004210ac3f389d1001e013c09f87f7253e0ddcc1781a4801f003c2ea801c801f001c0088021002a003c7c88015001a0cb42158bed06f61fea007c247000e004436b85b30daa57dcb22800f02063a9c02a8ea901fa1f4c1b785390bf500860068015000e007c77b81ed071e1f9c4e88c7900421b540198ea9007e009c6c687390dae57dc0d28997141a60bc14d87370a6a56ca013c007003e1b540198ea9004e18b4014886503ea03f40db86d723ee1d840e54033871e0f5c1ec820e805300340878ab30cca2b7a013c0070daa0e3c00687f70dae0b9cb5d80f8804300540068007003e3bdc20081fd004e36345f68739004200a42eb801c8053003477b87e7183e00a4003834b1b1a0ef43ab947313b623240328a0f030a2a3a014ca39077628b2013c00703fa18b4040801c80430c5c0e688650281007e1c782cd305e567200ec5a50dae1dd441992ba802b00340038015003a043400f80212eda02dc06f806680430074086871b0042006e2bf8633000e0d2c3f2801b19d232444e98389070e2efc5f48919239e2014286802910fe255446891a908920e82010c0151549007e003800d071e0cd48228bd8803b0074bb6801503ce008400f87e522ca274c5f482c3154a049c0138645070e00cc724805315d500ce00e80150042007c3f289d3154a009c5f489d117662adc71a803280430074bb68021002a079c00680df2b8e36344e9899d177e2fa44038ae1154a049c2c98f1903be014e69e81491e91007e00e976d002a00340038323064e23ec01f87e522ca274c1bd8be905862a9431985c30bde17ac27895eb2fbe178a00ec021002a079c00680530fca274c4e889dd133a2efc5f48b3918f2222c00e8a13156e00b4552857d1fba016c3198645003e292c041852f14fa01848b283871132225447191071d9e2b82030c00d1426415c40183bf02d62bba02dcaa50fca274c5f48bbf1fba15f44e88bb3000e0d2c4028ce920ae0974a39824b180e23e408390a515dd007e00386d7064618f40568ad50c9e0d8c61b83e703ba316200ec021002a014c38d80070f5e007c026805b0039007e00f87e480b70054003804d00922bd2029c71b004200540068007069601a4509802d154a1f9c4e989d1177e2fa448c8bb300c2014c319857f239e006c8e8880520de5a8402d838720ae1434014887f25da31dc4aa88d1182202e2034c71b0042005400687af00a60184ae389d3177e2fa455286330afe4744402824b2e9a006c8e7906f2632016c286875b00d624741648a4a80c3014c00a83230fca)) (q (ReplayFast.packedGroup 5 0x400287e700060004367801393a22eccbf8967f14fa27646d889d317d22bb45778e93080a5c4a002c007071e4ab4be78aa4800700740098003002a2bd43f389d30b22274463c8bb317d2011453e40038026005400086cf15ea16c43d787e713ba222c4ed8995119227445d989d317d2307c000800d000e000c00c8a7d00222bb400292ed1496304400d800527164cf40bb874b0b05006e8db8c8f00fe0dec02c871080071f9c4e88bb313a62fa45df80010db618cc8e892c90496006c98c906f0a1a000c3ad40198da61b4461485e32c8a4f743bc80190d3a0b54344401981ba203a009caa5003200540098ab715ea1f9c4e88bb30002001cbbe864f0043199436986d10e65004e57a82e5000e00040108019003a00543f389d117660034011909314fa284c5188aed156e2a4c0028e35002600943c7866d185d00963f389db1192276447889d317d200dc44d88a111d622cc0eb80252646018c3c984111d5d0096202840d10120304092806280471f9c4ee888b13a22ecc60f8a7d00222bb456a958b015600144d5933d02ee373472d88a28033007400a8001001a001c00c8aa500420cb4012802700462bd2013c5d528762162012c02f03924a82011c0070002008400687e713b62774445899513a22ecc4e98be9183e5df453e8ad5267a197c50992ed14622bb40bb8299000a160a010c1c70e021c0c3b5877900ea4b0200ccaa5002a000400382c10616005457a800d14fa284c56a862d1c59005657a87e7080200040038e5d0032007400689db1192004400a8591003e0084432869f071e274463c8bb313a62fa45df8a3115da2adc5258fdd2aee02240418ced058a193c46c9711247202fc02c801306ae0b745498189086a1de438b402195aa0ba457a401f800e0e3c00687c32559005600387af080200640008e5d003a004400d8591001a16c400f80150d3e0c145498af500361f9c4ed88c913a22ecc4ec894b13a62fa45188aed1496004c88883ab00421e3c1d2402193a22ecc4ec894b058a255c2af904f128a250c44089870ce23f6200acad5001a00040038e5d003216443f3801d0022007c31e80151b1a2fb457a84a70c7a003400080071cba164400f84010f5e276c4ca89d11766274c5f4834b01ee3efc5768a4b22220b14a39895702e644aa00fc32108150076367800080371f9c4e98be9177e001c1a586330afe4744a0a8d8d20de5a842de4019800e0004552801796de5f4200aca9300222bd43f38001000e39744e88bb313b223c45188aed1496004c4d580ab1d361b9c1628793112a3abc4d9824480230034509400f8afe06ba002c3c11f3d000600081308007) (q (ReplayFast.packedGroup 4 0x1a002c00700060434000800d071e2f641ed91850012003c00f95eb26025dcc00e8e2f000a0d94428804110761fac3278158800b0074000800700060024007800508020434006834b010a065c552970703ca2fb42bf96a128e500260008017000d0016003800307b646145ec838f0002003404f80cb109e0014af5930105c25dcc71781a7107600f4159892303461aec04987792d150016001884f013e001c1ed918517b20434000800d000a04ac0a88e590ef2002400583e3050e08dcafb9772800b0e3c21f8923057239ca001c131000a000c000800d005a003e00680071cba007c77b4005800600040028001001a10acb7380de800b001c184838f2f9e0b72001c7e713a22ecc00080070006007457a9769000a193c0108ab6800b007400280030fce27445d989d317d20004003834b2fe20ec497684010026004400a8aa523a24b2400781e528e500560008003000a00743f389d117665fc497683b1002655bc1e68ad48027001c006838f1cba461459483cf0202004c0c695eb0d425dcc2f1803109d60752009c24f2d1100160018013000a2bd43f389d30b2227445f4801f17662adc53e8aef263255dcb4b8e352d064c1c45140138006001457a80010b22005436780130fcd00560068007071e397419092af255a4e9c021400595ea) (ReplayFast.packedGroup 1 0x6b813100120014001810d0002003400395c713a62efc005828f0e21002e0028003001a001cae389d317d20024086837b2a19001e001800106ba))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h89 h90 h105 h110 h115 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z990,Z4017,Z990,Z990⟩,Z1587,Z2272⟩,⟨⟨Z481,Z3328,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4098,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1736,Z2416⟩,⟨⟨Z616,Z3546,Z616,Z616⟩,⟨(R (R Z1371 u89 89) u123 123),Z4163,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨Z772,Z3746,Z772,Z772⟩,Z1485,(R u57 Z2072 57),Z2805⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1025 u5 5),Z4034,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1618,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z516,Z3382,Z516,Z516⟩,⟨(R Z1184 u8 8),Z4115,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R (R Z1795 u67 67) u115 115),Z2437⟩,⟨⟨(R u6 Z648 6),Z3602,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1402 90),(R u7 Z1962 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u1 Z806 1),Z3780,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u90 Z1518 90),(R (R Z2143 u44 44) u58 58),Z2846⟩⟩,⟨⟨⟨Z368,Z3292,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4066,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1638,Z2343⟩,⟨⟨(R Z553 u44 44),Z3432,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1213 u72 72),Z4131,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1835,Z2481⟩,⟨⟨(R u7 Z695 7),Z3644,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R u71 Z2000 71),Z2757⟩,⟨⟨(R u90 Z876 90),Z3830,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1543,(R Z2196 u59 59),Z2890⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3308,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,Z1701,Z2392⟩,⟨⟨Z574,Z3488,Z574,Z574⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z4147 u51 51) u115 115),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,Z1869,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z730 71),Z3707,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1452 u61 61),Z2038,Z2783⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3868,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1567,Z2256,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z4021,Z997,Z997⟩,Z1592,Z2276⟩,⟨⟨Z493,Z3337,Z493,Z493⟩,⟨(R u71 Z1153 71),Z4102,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1744 u66 66),Z2421⟩,⟨⟨Z625,Z3572,Z625,Z625⟩,⟨Z1375,Z4167,Z1375,Z1375⟩,(R u6 Z1921 6),Z2690⟩,⟨⟨Z781,Z3756,Z781,Z781⟩,Z1497,(R u57 Z2080 57),Z2810⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3236 u59 59) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1034,Z4038,Z1034,Z1034⟩,Z1623,Z2330⟩,⟨⟨(R Z524 u67 67),Z3388,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1190,Z4119,Z1190,Z1190⟩,Z1800,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z656,Z3615,Z656,Z656⟩,Z1406,(R u7 Z1971 7),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3805,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1523,(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3296,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4070,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1647 1),Z2351⟩,⟨⟨Z557,Z3437,Z557,Z557⟩,⟨(R u57 Z1231 57),Z4135,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1841,(R Z2485 u110 110)⟩,⟨⟨(R u7 Z703 7),Z3654,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1426,Z2005,Z2761⟩,⟨⟨(R u90 Z889 90),Z3837,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1547,(R (R Z2217 u105 105) u123 123),Z2897⟩⟩,⟨⟨⟨(R u90 Z453 90),Z3312,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u7 Z1118 7),Z4086,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,Z2396⟩,⟨⟨Z578,Z3501,Z578,Z578⟩,⟨Z1334,Z4151,Z1334,Z1334⟩,Z1881,(R u113 Z2570 113)⟩,⟨⟨Z742,Z3713,Z742,Z742⟩,Z1457,Z2045,Z2790⟩,⟨⟨Z963,Z3876,Z963,Z963⟩,Z1572,Z2260,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3199,Z141,Z141⟩,⟨Z1001,Z4025,Z1001,Z1001⟩,Z1601,Z2289⟩,⟨⟨Z501,Z3352,Z501,Z501⟩,⟨Z1163,Z4106,Z1163,Z1163⟩,Z1751,Z2427⟩,⟨⟨(R Z632 u69 69),Z3578,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1383,(R u70 Z1935 70),(R Z2694 u115 115)⟩,⟨⟨(R Z789 u72 72),Z3760,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1509,Z2117,Z2821⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3247,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1045,(R (R Z4042 u51 51) u115 115),Z1045,Z1045⟩,Z1628,Z2334⟩,⟨⟨Z528,Z3415,Z528,Z528⟩,⟨Z1196,Z4123,Z1196,Z1196⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3619,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,(R u7 Z1977 7),(R u113 Z2738 113)⟩,⟨⟨Z845,Z3820,Z845,Z845⟩,Z1534,Z2170,Z2862⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3300,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4074,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨Z564,Z3446,Z564,Z564⟩,⟨(R Z1237 u26 26),Z4139,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1847,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨(R u71 Z714 71),Z3665,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,Z2019,Z2766⟩,⟨⟨Z900,Z3858,Z900,Z900⟩,Z1553,(R Z2221 u123 123),Z2905⟩⟩,⟨⟨⟨Z460,Z3316,Z460,Z460⟩,⟨(R u7 Z1126 7),Z4090,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1720,Z2404⟩,⟨⟨Z590,Z3512,Z590,Z590⟩,⟨(R Z1345 u59 59),(R (R Z4155 u51 51) u115 115),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1889,(R u113 Z2577 113)⟩,⟨⟨Z751,Z3719,Z751,Z751⟩,(R (R Z1476 u89 89) u125 125),Z2054,Z2794⟩,⟨⟨Z978,Z3880,Z978,Z978⟩,Z1578,Z2264,Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1008,Z4029,Z1008,Z1008⟩,(R Z1612 u64 64),(R Z2301 u61 61)⟩,⟨⟨Z507,Z3375,Z507,Z507⟩,⟨Z1174,Z4111,Z1174,Z1174⟩,Z1773,Z2432⟩,⟨⟨(R u6 Z641 6),Z3591,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1393,(R u70 Z1947 70),(R Z2698 u115 115)⟩,⟨⟨(R u1 Z795 1),Z3764,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u90 Z1513 90),(R (R Z2138 u44 44) u58 58),Z2835⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3260 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z4047,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1634,Z2339⟩,⟨⟨(R Z549 u44 44),Z3424,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1204,Z4127,Z1204,Z1204⟩,Z1828,Z2469⟩,⟨⟨Z686,Z3635,Z686,Z686⟩,(R u90 Z1414 90),(R u71 Z1993 71),Z2753⟩,⟨⟨(R (R Z870 u2 2) u26 26),Z3826,(R (R Z870 u2 2) u26 26),(R (R Z870 u2 2) u26 26)⟩,Z1538,(R (R Z2191 u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z421,Z3304,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4078,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u113 (R u65 Z1685 65) 113),Z2387⟩,⟨⟨Z568,Z3469,Z568,Z568⟩,⟨(R u90 Z1312 90),Z4143,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1851,(R (R u113 Z2537 113) u115 115)⟩,⟨⟨(R u71 Z723 71),Z3690,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1445,Z2028,Z2771⟩,⟨⟨Z925,Z3862,Z925,Z925⟩,Z1563,Z2252,Z2909⟩⟩,⟨⟨⟨Z474,Z3320,Z474,Z474⟩,⟨Z1132,Z4094,Z1132,Z1132⟩,Z1727,Z2412⟩,⟨⟨(R Z602 u5 5),Z3524,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1354,Z4159,Z1354,Z1354⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨(R Z760 u8 8),Z3737,(R Z760 u8 8),(R Z760 u8 8)⟩,(R (R Z1480 u89 89) u125 125),(R Z2062 u72 72),Z2801⟩,⟨⟨Z986,Z3884,Z986,Z986⟩,Z1583,Z2268,(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3178,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z992,Z4018,Z992,Z992⟩,Z1588,Z2273⟩,⟨⟨Z484,Z3331,Z484,Z484⟩,⟨(R u71 Z1148 71),Z4099,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1741 u66 66),Z2418⟩,⟨⟨Z618,Z3557,Z618,Z618⟩,⟨(R (R Z1372 u89 89) u123 123),Z4164,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1915 6),Z2687⟩,⟨⟨Z775,Z3749,Z775,Z775⟩,Z1490,(R u57 Z2074 57),Z2806⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z4035,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1619,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z519,Z3384,Z519,Z519⟩,⟨(R Z1186 u8 8),Z4116,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R (R Z1796 u67 67) u115 115),Z2439⟩,⟨⟨(R u6 Z650 6),Z3610,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1403 90),(R u7 Z1965 7),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u1 Z809 1),Z3782,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u90 Z1519 90),Z2158,Z2847⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3293,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4067,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1639,Z2345⟩,⟨⟨Z554,Z3433,Z554,Z554⟩,⟨(R Z1214 u72 72),Z4132,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1836,(R Z2482 u110 110)⟩,⟨⟨(R u7 Z697 7),Z3645,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1419,(R u71 Z2002 71),Z2758⟩,⟨⟨(R u90 Z880 90),Z3831,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1544,Z2203,Z2891⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3309,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,Z1704,Z2393⟩,⟨⟨Z575,Z3491,Z575,Z575⟩,⟨(R (R u90 Z1321 90) u122 122),Z4148,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R Z1874 u5 5),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z732 71),Z3708,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),Z2040,Z2784⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z3873,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1569,Z2257,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3182 u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z4022,Z998,Z998⟩,Z1593,Z2277⟩,⟨⟨(R Z495 u3 3),Z3339,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1155 71),Z4103,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1745 u66 66),Z2422⟩,⟨⟨(R Z627 u69 69),Z3574,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1380,(R u6 Z1923 6),Z2691⟩,⟨⟨Z784,Z3757,Z784,Z784⟩,(R Z1502 u26 26),(R u57 Z2081 57),Z2814⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3237 u59 59) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4039,Z1035,Z1035⟩,Z1625,Z2331⟩,⟨⟨(R Z525 u67 67),Z3390,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1191,Z4120,Z1191,Z1191⟩,Z1812,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3616,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1407,(R u7 Z1973 7),(R u113 Z2732 113)⟩,⟨⟨(R u65 Z830 65),Z3806,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u90 Z1525 90),(R (R Z2167 u105 105) u122 122),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3297,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),(R (R Z4071 u51 51) u115 115),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1649 1),Z2353⟩,⟨⟨Z558,Z3441,Z558,Z558⟩,⟨(R u57 Z1232 57),Z4136,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1842,Z2486⟩,⟨⟨(R u7 Z704 7),Z3656,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2011,Z2762⟩,⟨⟨(R Z894 u66 66),Z3839,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1549,(R Z2218 u105 105),Z2898⟩⟩,⟨⟨⟨Z454,Z3313,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4087,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1715 u2 2),Z2398⟩,⟨⟨Z579,Z3505,Z579,Z579⟩,⟨Z1336,Z4152,Z1336,Z1336⟩,Z1883,(R u113 Z2571 113)⟩,⟨⟨Z745,Z3715,Z745,Z745⟩,Z1462,Z2048,Z2791⟩,⟨⟨(R Z973 u52 52),Z3877,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1573,Z2261,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3205 u110 110) u122 122) u125 125),Z161,Z161⟩,⟨Z1002,(R (R Z4026 u51 51) u115 115),Z1002,Z1002⟩,(R Z1609 u64 64),(R Z2297 u61 61)⟩,⟨⟨Z503,Z3353,Z503,Z503⟩,⟨Z1168,(R (R Z4107 u51 51) u115 115),Z1168,Z1168⟩,Z1757,Z2429⟩,⟨⟨Z633,Z3582,Z633,Z633⟩,Z1384,(R u70 Z1938 70),(R Z2695 u115 115)⟩,⟨⟨(R Z790 u72 72),Z3761,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1510,Z2122,(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3257,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4043,Z1048,Z1048⟩,Z1629,Z2335⟩,⟨⟨Z529,Z3417,Z529,Z529⟩,⟨Z1198,Z4124,Z1198,Z1198⟩,(R (R Z1825 u44 44) u52 52),Z2466⟩,⟨⟨(R u70 Z673 70),Z3620,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R u7 Z1978 7),(R u113 Z2739 113)⟩,⟨⟨Z849,Z3823,Z849,Z849⟩,Z1535,Z2183,Z2863⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3301,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4075,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u113 (R u65 Z1676 65) 113),Z2384⟩,⟨⟨Z565,Z3452,Z565,Z565⟩,⟨(R u90 Z1306 90),Z4140,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1848,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R u71 Z717 71),Z3666,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,Z2022,Z2767⟩,⟨⟨Z903,Z3859,Z903,Z903⟩,Z1555,(R (R Z2222 u105 105) u123 123),Z2906⟩⟩,⟨⟨⟨(R u90 Z463 90),Z3317,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u7 Z1127 7),Z4091,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1721,Z2409⟩,⟨⟨Z596,Z3517,Z596,Z596⟩,⟨(R Z1346 u59 59),(R (R Z4156 u51 51) u115 115),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1890,Z2579⟩,⟨⟨Z752,Z3722,Z752,Z752⟩,(R (R Z1477 u89 89) u125 125),(R Z2059 u72 72),Z2796⟩,⟨⟨Z980,Z3881,Z980,Z980⟩,Z1579,Z2265,Z3097⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3210 u110 110) u122 122),Z187,Z187⟩,⟨Z1013,Z4030,Z1013,Z1013⟩,(R Z1613 u64 64),(R Z2302 u61 61)⟩,⟨⟨Z510,Z3376,Z510,Z510⟩,⟨Z1176,Z4112,Z1176,Z1176⟩,Z1774,Z2433⟩,⟨⟨(R u6 Z642 6),Z3593,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1394,(R u70 Z1950 70),Z2700⟩,⟨⟨(R u1 Z798 1),Z3775,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u90 Z1514 90),(R (R Z2140 u44 44) u58 58),Z2836⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3261 u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,Z1635,Z2340⟩,⟨⟨(R Z550 u44 44),Z3425,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1207,Z4128,Z1207,Z1207⟩,Z1830,Z2470⟩,⟨⟨(R u7 Z688 7),Z3639,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1415 90),(R u71 Z1994 71),Z2754⟩,⟨⟨Z872,Z3827,Z872,Z872⟩,Z1539,(R (R Z2193 u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z425,Z3305,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,Z2388⟩,⟨⟨Z569,Z3470,Z569,Z569⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4144,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,Z1852,Z2541⟩,⟨⟨(R u71 Z726 71),Z3691,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1449,(R Z2033 u8 8),Z2776⟩,⟨⟨Z926,Z3863,Z926,Z926⟩,Z1564,Z2253,Z2910⟩⟩,⟨⟨⟨Z477,Z3321,Z477,Z477⟩,⟨(R u71 Z1139 71),Z4095,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1730,Z2413⟩,⟨⟨Z610,Z3525,Z610,Z610⟩,⟨Z1356,Z4160,Z1356,Z1356⟩,(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R Z761 u8 8),Z3739,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1481,(R Z2063 u72 72),Z2802⟩,⟨⟨Z987,Z3885,Z987,Z987⟩,Z1584,Z2269,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z993,Z4019,Z993,Z993⟩,Z1589,Z2274⟩,⟨⟨Z487,Z3333,Z487,Z487⟩,⟨(R u71 Z1150 71),Z4100,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1742 u66 66),Z2419⟩,⟨⟨Z619,Z3559,Z619,Z619⟩,⟨(R Z1373 u123 123),Z4165,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1918 6),Z2688⟩,⟨⟨Z777,Z3752,Z777,Z777⟩,Z1491,(R u57 Z2076 57),Z2808⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1031,Z4036,Z1031,Z1031⟩,Z1620,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z521 u67 67),Z3385,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R Z1187 u8 8),(R (R Z4117 u51 51) u115 115),(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R Z1798 u67 67) u115 115),Z2444⟩,⟨⟨(R u6 Z651 6),Z3613,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u90 Z1404 90),(R u7 Z1967 7),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3801,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u90 Z1520 90),(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3294,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4068,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1640,Z2346⟩,⟨⟨Z555,Z3434,Z555,Z555⟩,⟨(R Z1215 u72 72),Z4133,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1837,(R Z2483 u110 110)⟩,⟨⟨(R u7 Z700 7),Z3651,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,(R u71 Z2003 71),Z2759⟩,⟨⟨(R u90 Z882 90),Z3833,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1545,Z2205,Z2895⟩⟩,⟨⟨⟨(R u90 Z450 90),Z3310,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1113 7),(R (R Z4084 u51 51) u115 115),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1705,Z2394⟩,⟨⟨Z576,Z3495,Z576,Z576⟩,⟨Z1322,Z4149,Z1322,Z1322⟩,(R Z1875 u5 5),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z735,Z3710,Z735,Z735⟩,(R Z1454 u61 61),Z2042,Z2787⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z3874,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1570,Z2258,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3183 u58 58) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z4023,Z999,Z999⟩,Z1595,Z2278⟩,⟨⟨(R Z496 u3 3),Z3341,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1746,Z2424⟩,⟨⟨(R Z628 u69 69),Z3575,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1381,(R u6 Z1924 6),Z2692⟩,⟨⟨(R Z786 u72 72),Z3758,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1506 u26 26),(R u57 Z2083 57),Z2815⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3245,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4040,Z1039,Z1039⟩,Z1626,Z2332⟩,⟨⟨(R Z526 u67 67),Z3412,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1193,Z4121,Z1193,Z1193⟩,(R (R Z1820 u44 44) u52 52),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3617,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1408,(R u7 Z1974 7),(R u113 Z2733 113)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3817,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R u90 Z1526 90),(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3298,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4072,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1653 1),Z2354⟩,⟨⟨Z562,Z3443,Z562,Z562⟩,⟨(R u57 Z1234 57),Z4137,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1844,(R Z2487 u110 110)⟩,⟨⟨(R u7 Z706 7),Z3661,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,Z2016,Z2764⟩,⟨⟨Z898,Z3840,Z898,Z898⟩,Z1550,(R (R Z2219 u105 105) u123 123),Z2902⟩⟩,⟨⟨⟨(R u90 Z457 90),Z3314,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1716 u2 2),Z2399⟩,⟨⟨Z580,Z3508,Z580,Z580⟩,⟨Z1339,(R (R Z4153 u51 51) u115 115),Z1339,Z1339⟩,Z1884,(R u113 Z2573 113)⟩,⟨⟨Z746,Z3716,Z746,Z746⟩,Z1468,Z2049,Z2792⟩,⟨⟨(R Z976 u52 52),Z3878,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1575,Z2262,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z3206 u122 122) u125 125),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1003,Z4027,Z1003,Z1003⟩,(R Z1610 u64 64),(R Z2299 u61 61)⟩,⟨⟨Z504,Z3372,Z504,Z504⟩,⟨Z1170,Z4108,Z1170,Z1170⟩,(R (R Z1769 u3 3) u51 51),Z2430⟩,⟨⟨(R u6 Z635 6),Z3586,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1385,(R u70 Z1941 70),(R Z2696 u115 115)⟩,⟨⟨(R Z791 u72 72),Z3762,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1511,Z2126,(R Z2832 u51 51)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3258 u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4044,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1630,Z2336⟩,⟨⟨Z532,Z3420,Z532,Z532⟩,⟨Z1200,Z4125,Z1200,Z1200⟩,Z1826,Z2467⟩,⟨⟨(R u70 Z676 70),Z3632,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u90 Z1412 90),(R u71 Z1988 71),(R u113 Z2745 113)⟩,⟨⟨Z858,Z3824,Z858,Z858⟩,Z1536,Z2185,Z2869⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3302,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4076,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),Z2385⟩,⟨⟨Z566,Z3456,Z566,Z566⟩,⟨(R u90 Z1307 90),(R (R Z4141 u51 51) u115 115),(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1849,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u71 Z720 71),Z3670,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,Z2023,Z2768⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3860,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1561,Z2250,Z2907⟩⟩,⟨⟨⟨(R u90 Z466 90),Z3318,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u7 Z1129 7),Z4092,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1722,Z2410⟩,⟨⟨Z599,Z3519,Z599,Z599⟩,⟨(R Z1347 u59 59),(R (R Z4157 u51 51) u115 115),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1892,Z2580⟩,⟨⟨Z755,Z3733,Z755,Z755⟩,(R Z1478 u125 125),(R Z2060 u72 72),Z2797⟩,⟨⟨Z981,Z3882,Z981,Z981⟩,Z1581,Z2266,Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3211,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1019,Z4031,Z1019,Z1019⟩,Z1616,Z2317⟩,⟨⟨Z512,Z3378,Z512,Z512⟩,⟨Z1178,Z4113,Z1178,Z1178⟩,Z1777,Z2434⟩,⟨⟨(R u6 Z644 6),Z3596,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R Z1952 u110 110),Z2703⟩,⟨⟨(R u1 Z800 1),Z3776,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,(R (R Z2141 u44 44) u58 58),Z2840⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3263 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4064,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1636,Z2341⟩,⟨⟨(R Z551 u44 44),Z3427,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1210 u72 72),Z4129,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1831,Z2471⟩,⟨⟨(R u7 Z691 7),Z3641,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u90 Z1416 90),(R u71 Z1997 71),Z2755⟩,⟨⟨(R u90 Z873 90),Z3828,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1540,(R (R Z2194 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z428,Z3306,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1695,Z2389⟩,⟨⟨Z570,Z3472,Z570,Z570⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4145,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,Z1860,Z2560⟩,⟨⟨(R u71 Z727 71),Z3696,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R Z2034 u8 8),Z2781⟩,⟨⟨Z929,Z3864,Z929,Z929⟩,Z1565,Z2254,Z2911⟩⟩,⟨⟨⟨Z478,Z3323,Z478,Z478⟩,⟨(R u71 Z1142 71),(R (R Z4096 u51 51) u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1731,Z2414⟩,⟨⟨Z612,Z3540,Z612,Z612⟩,⟨Z1365,Z4161,Z1365,Z1365⟩,(R Z1904 u69 69),Z2684⟩,⟨⟨(R Z763 u8 8),Z3741,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1483,(R u57 Z2067 57),Z2803⟩,⟨⟨Z988,Z3886,Z988,Z988⟩,Z1585,Z2270,(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z995,Z4020,Z995,Z995⟩,Z1590,Z2275⟩,⟨⟨Z490,Z3335,Z490,Z490⟩,⟨(R u71 Z1152 71),Z4101,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1743 u66 66),Z2420⟩,⟨⟨Z622,Z3560,Z622,Z622⟩,⟨(R (R Z1374 u89 89) u123 123),Z4166,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1920 6),Z2689⟩,⟨⟨Z778,Z3753,Z778,Z778⟩,Z1496,(R u57 Z2078 57),Z2809⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3235 u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z4037,Z1032,Z1032⟩,Z1621,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z522 u67 67),Z3386,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R Z1189 u8 8),Z4118,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1799,Z2450⟩,⟨⟨(R u6 Z653 6),Z3614,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u90 Z1405 90),(R u7 Z1968 7),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u65 Z824 65),Z3803,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,(R (R Z2165 u105 105) u110 110),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3295,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4069,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨Z556,Z3436,Z556,Z556⟩,⟨(R u57 Z1229 57),(R (R Z4134 u51 51) u115 115),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1839,(R Z2484 u110 110)⟩,⟨⟨(R u7 Z701 7),Z3653,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R u71 Z2004 71),Z2760⟩,⟨⟨(R u90 Z886 90),Z3835,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1546,Z2214,Z2896⟩⟩,⟨⟨⟨Z451,Z3311,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1707,Z2395⟩,⟨⟨Z577,Z3500,Z577,Z577⟩,⟨Z1325,Z4150,Z1325,Z1325⟩,Z1880,(R u113 Z2568 113)⟩,⟨⟨Z739,Z3712,Z739,Z739⟩,Z1456,Z2043,Z2788⟩,⟨⟨Z951,Z3875,Z951,Z951⟩,Z1571,Z2259,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3184 u58 58) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1000,Z4024,Z1000,Z1000⟩,Z1599,Z2281⟩,⟨⟨(R Z500 u3 3),Z3351,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨Z1158,Z4105,Z1158,Z1158⟩,Z1748,Z2425⟩,⟨⟨(R Z630 u69 69),Z3577,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1382,(R u6 Z1925 6),Z2693⟩,⟨⟨(R Z787 u72 72),Z3759,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u90 Z1508 90),Z2086,Z2820⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3246,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1627,Z2333⟩,⟨⟨Z527,Z3413,Z527,Z527⟩,⟨Z1194,Z4122,Z1194,Z1194⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3618,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,(R u7 Z1976 7),Z2736⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3818,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1531,(R (R Z2169 u110 110) u122 122),Z2859⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3299,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z4073,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z563,Z3445,Z563,Z563⟩,⟨(R u57 Z1235 57),Z4138,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1846,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z709,Z3663,Z709,Z709⟩,Z1431,Z2017,Z2765⟩,⟨⟨Z899,Z3854,Z899,Z899⟩,Z1552,(R (R Z2220 u105 105) u123 123),Z2903⟩⟩,⟨⟨⟨(R u90 Z459 90),Z3315,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u7 Z1124 7),Z4089,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1718 u2 2),Z2401⟩,⟨⟨Z583,Z3510,Z583,Z583⟩,⟨(R Z1344 u59 59),(R (R Z4154 u51 51) u115 115),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1886,(R u113 Z2574 113)⟩,⟨⟨Z749,Z3718,Z749,Z749⟩,(R Z1475 u89 89),Z2051,Z2793⟩,⟨⟨(R Z977 u52 52),Z3879,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1576,Z2263,Z3095⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1004,Z4028,Z1004,Z1004⟩,(R Z1611 u64 64),(R Z2300 u61 61)⟩,⟨⟨Z506,Z3373,Z506,Z506⟩,⟨Z1172,Z4109,Z1172,Z1172⟩,(R (R Z1772 u3 3) u51 51),Z2431⟩,⟨⟨(R u6 Z638 6),Z3589,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1392,(R u70 Z1944 70),(R Z2697 u115 115)⟩,⟨⟨Z792,Z3763,Z792,Z792⟩,(R u90 Z1512 90),Z2135,Z2834⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3259 u123 123) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1633,Z2337⟩,⟨⟨Z538,Z3422,Z538,Z538⟩,⟨Z1202,(R (R Z4126 u51 51) u115 115),Z1202,Z1202⟩,Z1827,Z2468⟩,⟨⟨(R Z682 u110 110),Z3633,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u90 Z1413 90),(R u71 Z1991 71),(R Z2750 u125 125)⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3825,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1537,Z2188,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3303,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z4077,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u113 (R u65 Z1682 65) 113),Z2386⟩,⟨⟨Z567,Z3467,Z567,Z567⟩,⟨(R u90 Z1309 90),Z4142,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1850,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u71 Z721 71),Z3689,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1440,Z2025,Z2770⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z3861,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1562,Z2251,Z2908⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3319,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1130 7),Z4093,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1724,Z2411⟩,⟨⟨(R Z601 u5 5),Z3522,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1348 u59 59),Z4158,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1895,Z2583⟩,⟨⟨Z758,Z3735,Z758,Z758⟩,(R (R Z1479 u89 89) u125 125),(R Z2061 u72 72),Z2800⟩,⟨⟨Z984,Z3883,Z984,Z984⟩,Z1582,Z2267,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3231,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1022,Z4033,Z1022,Z1022⟩,Z1617,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z513,Z3380,Z513,Z513⟩,⟨Z1181,Z4114,Z1181,Z1181⟩,Z1783,Z2435⟩,⟨⟨(R u6 Z647 6),Z3599,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1396 u26 26),Z1958,Z2704⟩,⟨⟨(R u1 Z804 1),Z3778,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,(R Z2142 u58 58),Z2841⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3291,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1063 6),Z4065,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1637,Z2342⟩,⟨⟨(R Z552 u44 44),Z3430,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1212 u72 72),Z4130,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1833,Z2479⟩,⟨⟨(R u7 Z694 7),Z3642,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u90 Z1417 90),(R u71 Z1999 71),Z2756⟩,⟨⟨Z875,Z3829,Z875,Z875⟩,Z1541,(R (R Z2195 u44 44) u59 59),Z2886⟩⟩,⟨⟨⟨Z434,Z3307,Z434,Z434⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1696,Z2390⟩,⟨⟨Z572,Z3473,Z572,Z572⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4146,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,Z1866,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z729 71),Z3703,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),(R Z2035 u8 8),Z2782⟩,⟨⟨Z935,Z3866,Z935,Z935⟩,Z1566,Z2255,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z480,Z3327,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4097,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1733,Z2415⟩,⟨⟨Z613,Z3545,Z613,Z613⟩,⟨(R (R Z1370 u89 89) u123 123),Z4162,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1905,Z2685⟩,⟨⟨Z771,Z3742,Z771,Z771⟩,Z1484,(R u57 Z2070 57),Z2804⟩,⟨⟨Z989,Z4015,Z989,Z989⟩,Z1586,Z2271,(R Z3104 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
