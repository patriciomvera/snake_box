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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 119860189937736) (lf 286739) (lf 286739)) (lf 170428463513638) (lf 136903762043081) (lf 136904768684216)) (node (lf 101715631349909) (lf 8523341855) (lf 69825364418591) (lf 3416479)) (node (lf 10625756967207516225564) (lf 1477224663142154248) (lf 132506789388457) (lf 3522881)) (node (lf 7315267629) (lf 16040845519) (lf 139104127590605) (lf 3424627))) (node (node (node (lf 13691617436) (lf 139652204838996) (lf 13691617436) (lf 13691617436)) (lf 12953526425) (lf 9150593986187843141784) (lf 69826438225983)) (node (lf 14631010459) (lf 106115691389105) (lf 140202699579599) (lf 3244303)) (node (lf 1351717) (lf 8560262142083443769480) (lf 61030211084331) (lf 3162451)) (node (lf 4228259887) (lf 123709085556937) (lf 13503521126143666798638) (lf 3441021))) (node (node (node (lf 1243008891927830546) (lf 139652607492186) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 172627352436762) (lf 68725987057755) (lf 141304359002353)) (node (lf 12684894365) (lf 1663175) (lf 123710025113761) (lf 3277083)) (node (lf 1425575) (lf 5436448843) (lf 1941613) (lf 3342685)) (node (lf 16040583343) (lf 1531274456545771588) (lf 1657386792662171728) (lf 123155503644696))) (node (node (node (lf 10604445847) (lf 2031736) (lf 10604445847) (lf 10604445847)) (lf 16980091037) (lf 1826911) (lf 141303956250817)) (node (lf 14966595743) (lf 125907840344261) (lf 59930162520133) (lf 3359031)) (node (lf 1400875) (lf 1695823) (lf 68726792429613) (lf 3359083)) (node (lf 132504104607919) (lf 1540282755446259734) (lf 9445818464106941382832) (lf 138549740404776)))) (node (node (node (node (lf 145138219417609) (lf 128656283091016) (lf 145138219417609) (lf 145138219417609)) (lf 1515577) (lf 136904298930389) (lf 208915598770268)) (node (lf 6789122479188201341064) (lf 139650863194286) (lf 140202833862875) (lf 3547567)) (node (lf 106113677893785) (lf 128107132035271) (lf 136905372803273) (lf 3342661)) (node (lf 11611234469) (lf 62128917192783) (lf 8855504637150434525356) (lf 3375481))) (node (node (node (lf 1433759) (lf 1753174) (lf 1433759) (lf 1433759)) (lf 16711622809) (lf 12765570287955625001034) (lf 1720444884026638398)) (node (lf 4093878299) (lf 106115557171361) (lf 9371954918370892693662) (lf 3178773)) (node (lf 1315075283132653602) (lf 58829979639883) (lf 61030076801067) (lf 3473749)) (node (lf 4228243495) (lf 1008921229322191048) (lf 132507192090799) (lf 3359103))) (node (node (node (lf 14295441557) (lf 131956428636256) (lf 14295441557) (lf 14295441557)) (lf 4362575901) (lf 51133398294557) (lf 141304358969569)) (node (lf 2214846491) (lf 55530505183301) (lf 141302345375905) (lf 3178789)) (node (lf 10920724719606218145800) (lf 6241787981) (lf 62129722712109) (lf 3408225)) (node (lf 62126769446959) (lf 1531274456545656852) (lf 132507192107241) (lf 131951596797976))) (node (node (node (lf 18143619768341) (lf 136355146301546) (lf 18143619768341) (lf 18143619768341)) (lf 8523358271) (lf 53332690034719) (lf 9482770506747171700928)) (node (lf 12819095703) (lf 1630279) (lf 1603336999258325028) (lf 3506487)) (node (lf 7181000739) (lf 6375989323) (lf 132507057873101) (lf 3162479)) (node (lf 132504104607913) (lf 999917878962077846) (lf 2039929) (lf 117660629778496)))) (node (node (node (node (lf 13423018121) (lf 119860995244116) (lf 13423018121) (lf 13423018121)) (lf 3825541145) (lf 136903762026649) (lf 1711436585126035516)) (node (lf 7969822190145161560200) (lf 35738356260913) (lf 123710025162911) (lf 3227913)) (node (lf 864779649745649816) (lf 128107668906181) (lf 1117024664621449416) (lf 3424585)) (node (lf 12685025453) (lf 62128917192777) (lf 1957999) (lf 3473785))) (node (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (lf 136901614182553) (lf 12765570287405265141786) (lf 141304358756543)) (node (lf 6241394717) (lf 7121298999747529801888) (lf 53332689952801) (lf 3326229)) (node (lf 15369347237) (lf 14698520779) (lf 13355938164705535279146) (lf 3424599)) (node (lf 11879702695) (lf 5839167571) (lf 140203773485231) (lf 3473791))) (node (node (node (lf 1677910035) (lf 1867876) (lf 1677910035) (lf 1677910035)) (lf 68723839311917) (lf 68725987057749) (lf 141304358772929)) (node (lf 2080595991) (lf 1459221260487196741) (lf 1153045214564843680) (lf 3227943)) (node (lf 128105521160359) (lf 7315628109) (lf 68726792478797) (lf 3514795)) (node (lf 62126769446953) (lf 118761551593620) (lf 141303419347177) (lf 105564391079976))) (node (node (node (lf 10330428900450345598984) (lf 138554572243056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 69823350956079) (lf 69825498701903) (lf 3162371)) (node (lf 1318945) (lf 13893181639) (lf 128108474179749) (lf 3440955)) (node (lf 15704883371) (lf 7449862223) (lf 130307900350637) (lf 3375473)) (node (lf 1080969475564863656) (lf 122060220711062) (lf 25233924152) (lf 1572928)))) (node (node (node (node (lf 147339658756124) (lf 128657088397396) (lf 147339658756124) (lf 147339658756124)) (lf 66524816023593) (lf 136903761928345) (lf 17181941948)) (node (lf 6107127827) (lf 11806208975238779502624) (lf 140202699612375) (lf 3260685)) (node (lf 1008911880453062808) (lf 8560262142083443769540) (lf 1117024664621220008) (lf 3342667)) (node (lf 15906349229) (lf 114912858317001) (lf 69826572574799) (lf 3219847))) (node (node (node (lf 1220629) (lf 1785946) (lf 1220629) (lf 1220629)) (lf 1414164371881672730) (lf 14698496154) (lf 140754602934462)) (node (lf 10805813403) (lf 9445602264933327044768) (lf 1585320401323032608) (lf 3424537)) (node (lf 3154452519) (lf 129207314800843) (lf 130857723322538) (lf 3391835)) (node (lf 12819226795) (lf 5839151123) (lf 1144046262788145326) (lf 105563317338136))) (node (node (node (lf 5838659603) (lf 138553766936676) (lf 5838659603) (lf 5838659603)) (lf 16980123837) (lf 68725718556749) (lf 141304224686305)) (node (lf 6375858207) (lf 14295867589) (lf 6778806307) (lf 3195179)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 62129722662957) (lf 3391845)) (node (lf 97318524526761) (lf 52232641372183) (lf 9445818464107210014928) (lf 123156577386536))) (node (node (node (lf 119307817394327) (lf 139654889193596) (lf 119307817394327) (lf 119307817394327)) (lf 1040447) (lf 52232909938719) (lf 3227907)) (node (lf 53330676293661) (lf 117661570236615) (lf 127558718357668) (lf 3408193)) (node (lf 4094009387) (lf 14966972619) (lf 132507057823949) (lf 3482023)) (node (lf 1351829) (lf 119311441764505) (lf 136904835801273) (lf 138551351017536))))) (node (node (node (node (node (lf 17314365458) (lf 123158724870216) (lf 17314365458) (lf 17314365458)) (lf 170428463513622) (lf 119311441666201) (lf 1153058409375531192)) (node (lf 119307817394325) (lf 140200686117039) (lf 105784551419033653416149022) (lf 3449251)) (node (lf 106113677910169) (lf 1477224663142137864) (lf 136904835899593) (lf 3547567)) (node (lf 4094009381) (lf 1712209) (lf 139104127590573) (lf 3473779))) (node (node (node (lf 647199) (lf 119861129461846) (lf 647199) (lf 647199)) (lf 16711688377) (lf 9150593986187708924056) (lf 210015244632158)) (node (lf 14631026843) (lf 141300197744825) (lf 140202699579551) (lf 3260687)) (node (lf 55528088969251) (lf 8560262142083443753096) (lf 59930565173323) (lf 3375445)) (node (lf 7449485359) (lf 132505178579145) (lf 13503584176538449985582) (lf 3473789))) (node (node (node (lf 1243039678521843730) (lf 125359358771296) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 172627486654490) (lf 53332555816989) (lf 141304359002337)) (node (lf 12684861589) (lf 13557612740) (lf 141302345490593) (lf 3178785)) (node (lf 1384489) (lf 5167996997) (lf 62129722712165) (lf 3318163)) (node (lf 8781505959783715651750) (lf 1531274456545771540) (lf 1657386792662171696) (lf 125354526933016))) (node (node (node (lf 14362542231) (lf 2064508) (lf 14362542231) (lf 14362542231)) (lf 1564735) (lf 53332690034775) (lf 141303956119745)) (node (lf 10671579287) (lf 125908377215173) (lf 59930162274341) (lf 3408183)) (node (lf 58827026571307) (lf 5436465223) (lf 110016382146554406048989228) (lf 3391851)) (node (lf 106114751766697) (lf 122610110881991) (lf 9445818463007429755056) (lf 139649252048936)))) (node (node (node (node (lf 145140366901257) (lf 131954818023496) (lf 145140366901257) (lf 145140366901257)) (lf 4362543145) (lf 123709622493337) (lf 208915598770236)) (node (lf 7969822190145161576596) (lf 139650863194270) (lf 123710025195679) (lf 3383707)) (node (lf 123705863938201) (lf 128107668906183) (lf 136905372803241) (lf 3162439)) (node (lf 12684992683) (lf 53331750395977) (lf 9298240007368015970476) (lf 3408249))) (node (node (node (lf 1695903) (lf 128657222615126) (lf 1695903) (lf 1695903)) (lf 106115288604825) (lf 12765570287955625000986) (lf 1720444884026638398)) (node (lf 6241361947) (lf 141300197728417) (lf 1843297) (lf 3195157)) (node (lf 1315106069726666786) (lf 1486237360290627659) (lf 58830516477995) (lf 3490133)) (node (lf 7449468967) (lf 1080978823360118984) (lf 140203907735759) (lf 3383707))) (node (node (node (lf 14295474325) (lf 136354475212896) (lf 14295474325) (lf 14295474325)) (lf 8389140541) (lf 68725718605901) (lf 141304358969537)) (node (lf 2214846487) (lf 55531042054213) (lf 1153045214564909264) (lf 3195173)) (node (lf 10920724719606218129416) (lf 7315529805) (lf 68726792478821) (lf 3440993)) (node (lf 35737416605737) (lf 14497259716) (lf 141303419363561) (lf 136349643374616))) (node (node (node (lf 18143619768329) (lf 138554169589866) (lf 18143619768329) (lf 18143619768329)) (lf 4362592303) (lf 53332690001999) (lf 9482770506746634698944)) (node (lf 14966579351) (lf 47834058006599) (lf 1603340847750348836) (lf 3522871)) (node (lf 10994736874783114616866) (lf 7449731147) (lf 132507057873069) (lf 3285391)) (node (lf 864788446912544936) (lf 122060287959190) (lf 3080313) (lf 119859653066816)))) (node (node (node (node (lf 13423149193) (lf 123159530176596) (lf 13423149193) (lf 13423149193)) (lf 8120639529) (lf 136904298930377) (lf 141304224653501)) (node (lf 1269787) (lf 35738221944865) (lf 140202833862863) (lf 3178765)) (node (lf 1008894837821505688) (lf 119310502109321) (lf 1117024664621449384) (lf 3457353)) (node (lf 15906250925) (lf 12396644407632502292552) (lf 69826572574827) (lf 3506553))) (node (node (node (lf 1812111379) (lf 139652339056726) (lf 1812111379) (lf 1812111379)) (lf 4228358187) (lf 14899962058) (lf 140203773386943)) (node (lf 4093878293) (lf 9445602264933595545776) (lf 1585320401457348688) (lf 3227927)) (node (lf 125355869667493) (lf 15772262603) (lf 13355929156955920744490) (lf 3490135)) (node (lf 12819243183) (lf 6107603027) (lf 1144046262788374734) (lf 3506559))) (node (node (node (lf 2080579607) (lf 128658162139236) (lf 2080579607) (lf 2080579607)) (lf 68723839311901) (lf 53332555767837) (lf 141304224751857)) (node (lf 4228112411) (lf 13758963909) (lf 9445746397715736690848) (lf 3424553)) (node (lf 97318121808009) (lf 14027432139) (lf 68726792478765) (lf 3539297)) (node (lf 11215908654132681343016) (lf 14295793812) (lf 132507057856689) (lf 109962437656616))) (node (node (node (lf 88520954929301) (lf 139654083887216) (lf 88520954929301) (lf 88520954929301)) (lf 69823350956063) (lf 69825498701855) (lf 3187075)) (node (lf 53328528793625) (lf 14430052551) (lf 130307497435301) (lf 3522875)) (node (lf 1417261) (lf 14027448523) (lf 139104127639757) (lf 3408241)) (node (lf 1515669) (lf 123709622509781) (lf 25233924152) (lf 128655746220096)))) (node (node (node (node (lf 1417373) (lf 131955623329876) (lf 1417373) (lf 1417373)) (lf 66524816023577) (lf 9150593986187843240136) (lf 16980476092)) (node (lf 10404368998033204142098) (lf 11806208975238511067168) (lf 122610245099679) (lf 3326221)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 9150666052578913616040) (lf 3178833)) (node (lf 8707709976289488486564) (lf 123709085573321) (lf 69826572574767) (lf 3375485))) (node (node (node (lf 46730922074131) (lf 131956025983066) (lf 46730922074131) (lf 46730922074131)) (lf 172627486801962) (lf 122060489179290) (lf 1153061708313116862)) (node (lf 10537361557) (lf 9445602263833815416992) (lf 123710025179345) (lf 3490073)) (node (lf 3154436131) (lf 15772377291) (lf 1071986469458493610) (lf 3440987)) (node (lf 16040452267) (lf 6107586579) (lf 1144045712696787118) (lf 109961363914776))) (node (node (node (lf 5838725143) (lf 139653278580836) (lf 5838725143) (lf 5838725143)) (lf 139101174472877) (lf 68725718556701) (lf 141304224686273)) (node (lf 10805829787) (lf 15369609413) (lf 7181459491) (lf 3309867)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 68727060930637) (lf 3424613)) (node (lf 106114751783085) (lf 1540282755446358086) (lf 9445818464107210014896) (lf 1376296))) (node (node (lf 119307280507017) (lf 8523341871) (lf 69825364451407) (lf 3260675)) (node (lf 53330676293657) (lf 1646665) (lf 129757741613220) (lf 3440961)) (node (lf 7315234859) (lf 16040714443) (lf 132507057823917) (lf 3506545)) (node (lf 12685090965) (lf 123709622509769) (lf 140754200363224) (lf 139650862661696))))) (node (node (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (lf 170428060712982) (lf 136903762043033) (lf 2072701)) (node (lf 119307280490633) (lf 140200686117023) (lf 123710025195735) (lf 3482023)) (node (lf 123705863954585) (lf 128106595147973) (lf 136904835899561) (lf 3178821)) (node (lf 7315365933) (lf 53331750412361) (lf 9298240007368016167116) (lf 3506547))) (node (node (node (lf 647215) (lf 123159664394326) (lf 647215) (lf 647215)) (lf 12416524441) (lf 1794139) (lf 210015244632126)) (node (lf 1286173) (lf 106115691323553) (lf 8265145767599913156766) (lf 3293455)) (node (lf 55528357404707) (lf 1663051) (lf 59930565173291) (lf 3391829)) (node (lf 4228243499) (lf 132506252353741) (lf 140203907735787) (lf 3506557))) (node (node (node (lf 10537345173) (lf 1835104) (lf 10537345173) (lf 10537345173)) (lf 1548349) (lf 51133398294605) (lf 141304359002305)) (node (lf 846764701413228692) (lf 1613893) (lf 123709622460577) (lf 3211553)) (node (lf 26940786663461) (lf 7315497035) (lf 68727060930667) (lf 3342687)) (node (lf 1450033) (lf 1531270608053633044) (lf 1657386792661942320) (lf 1245208))) (node (node (node (lf 14362591383) (lf 2080894) (lf 14362591383) (lf 14362591383)) (lf 532543) (lf 53332690034767) (lf 141303419248833)) (node (lf 12819095707) (lf 125908377247941) (lf 1603340847750594628) (lf 3424567)) (node (lf 7181017131) (lf 6376005711) (lf 132507057873125) (lf 3457387)) (node (lf 132503030833321) (lf 122609976533143) (lf 811091) (lf 109964048269376)))) (node (node (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 4362543129) (lf 136903762026697) (lf 208915598639164)) (node (lf 7969822186296669536392) (lf 139650795946142) (lf 123710025162959) (lf 3178761)) (node (lf 123708011454621) (lf 128106595147913) (lf 132506789159081) (lf 3211591)) (node (lf 15906218155) (lf 62127843418185) (lf 9298226494919463764140) (lf 3424633))) (node (node (node (lf 1695919) (lf 131955757547606) (lf 1695919) (lf 1695919)) (lf 136902151184553) (lf 12765570287955624935450) (lf 141304358887647)) (node (lf 2214830101) (lf 141300197695649) (lf 53332690051153) (lf 3227925)) (node (lf 11611218085) (lf 1486246156383649867) (lf 13355938164705535475786) (lf 3359063)) (node (lf 7449600047) (lf 1080987069898670284) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 116558702772373) (lf 138553498501216) (lf 116558702772373) (lf 116558702772373)) (lf 8389107757) (lf 68725718605853) (lf 141304358904033)) (node (lf 4228128799) (lf 55531042086981) (lf 1013431976446263456) (lf 3227941)) (node (lf 97318121824421) (lf 6241755205) (lf 59930565189709) (lf 3473761)) (node (lf 62125695672361) (lf 118761551593620) (lf 132507192074449) (lf 138548666662936))) (node (node (node (lf 10330428900450345598996) (lf 139653681234026) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4362592287) (lf 69825498701911) (lf 9482770504547611443392)) (node (lf 14966841503) (lf 179225630408775) (lf 130307766132933) (lf 3359035)) (node (lf 129204361732267) (lf 6375989319) (lf 139104127639781) (lf 3309935)) (node (lf 1080961229026328744) (lf 118761685827734) (lf 25233924152) (lf 123158187999296)))) (node (node (node (node (lf 630813) (lf 125358553464916) (lf 630813) (lf 630813)) (lf 8120639513) (lf 123709622395033) (lf 17181941996)) (node (lf 6107144219) (lf 11806208975238779568176) (lf 140202833862815) (lf 3195149)) (node (lf 1008911880453079196) (lf 128106595131529) (lf 1080992018976014504) (lf 3162443)) (node (lf 12684992677) (lf 12396716465226540220488) (lf 62129856929871) (lf 3539321))) (node (node (node (lf 1812127763) (lf 123159932829786) (lf 1812127763) (lf 1812127763)) (lf 4228358171) (lf 14899962010) (lf 140754603065566)) (node (lf 6241361941) (lf 9445602264933595545760) (lf 1585320401457348640) (lf 3375385)) (node (lf 1368103) (lf 129207314784459) (lf 131407546245323) (lf 3539287)) (node (lf 16040468655) (lf 5704933395) (lf 1144046262788374702) (lf 3539327))) (node (node (node (lf 47830836387863) (lf 131956697071716) (lf 47830836387863) (lf 47830836387863)) (lf 12953559213) (lf 68725987057741) (lf 141304224751841)) (node (lf 6375596059) (lf 14295834821) (lf 1153045214162190496) (lf 3457321)) (node (lf 128104447385737) (lf 13758980293) (lf 68727060930661) (lf 3342691)) (node (lf 11216124826914795126824) (lf 1761367) (lf 141303419314385) (lf 117659019165736))) (node (node (node (lf 84122774184073) (lf 138555109113976) (lf 84122774184073) (lf 84122774184073)) (lf 516143) (lf 52232909938767) (lf 3195139)) (node (lf 53330676293663) (lf 118211393167559) (lf 129757943210180) (lf 3350935)) (node (lf 3288703019) (lf 14966989007) (lf 139104127639725) (lf 3441009)) (node (lf 1548453) (lf 119311441764553) (lf 141303956185305) (lf 131954281152576)))) (node (node (node (node (lf 1679517) (lf 136353669906516) (lf 1679517) (lf 1679517)) (lf 66524279021593) (lf 8265118743802991411352) (lf 140754468831420)) (node (lf 120407194837147) (lf 11806208974138999439392) (lf 140202699612367) (lf 3162383)) (node (lf 2886000675) (lf 8560226109437932765320) (lf 1925227) (lf 3211601)) (node (lf 1433647) (lf 132505178595529) (lf 69826438324303) (lf 3391869))) (node (node (node (lf 46731190509587) (lf 136354072559706) (lf 46731190509587) (lf 46731190509587)) (lf 172627486801946) (lf 53332555817045) (lf 140203706269886)) (node (lf 12684861595) (lf 1630405) (lf 141302345490649) (lf 3162395)) (node (lf 1324083581899038754) (lf 1053962173398221003) (lf 129758144315562) (lf 3178845)) (node (lf 12819226791) (lf 12470404365078758055954) (lf 1974385) (lf 116558433779736))) (node (node (node (lf 10256777031044749778962) (lf 1917034) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 139101174472861) (lf 105180088500219139439820828) (lf 141304224555201)) (node (lf 10805829783) (lf 15369674949) (lf 1594332548917125154) (lf 3178801)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 68727060930605) (lf 3457381)) (node (lf 106114751783081) (lf 1540282755446358038) (lf 8892402629997261095088) (lf 128654135607336))) (node (node (lf 119309428007063) (lf 8523341855) (lf 69825364451359) (lf 3326211)) (node (lf 10625612834976808796184) (lf 44535120453701) (lf 136905372803301) (lf 3473729)) (node (lf 3288703013) (lf 14966972615) (lf 139104396091597) (lf 3359091)) (node (lf 12684927125) (lf 136904298930391) (lf 140754200363192) (lf 116561655005256))))) (node (node (node (node (node (lf 40134926082057) (lf 1638472) (lf 40134926082057) (lf 40134926082057)) (lf 170428463366166) (lf 123709622493385) (lf 68726792364093)) (node (lf 119307817394313) (lf 105565935485086) (lf 123710025195727) (lf 3514795)) (node (lf 123708011454623) (lf 119311039013063) (lf 128108474212521) (lf 3227973)) (node (lf 11879686315) (lf 62127843434569) (lf 9298240007368016167084) (lf 3252619))) (node (node (node (lf 148439304618014) (lf 125358687682646) (lf 148439304618014) (lf 148439304618014)) (lf 16711622825) (lf 52233044189267) (lf 210015244501054)) (node (lf 1946378261) (lf 141300197744801) (lf 9371954918371161129118) (lf 3326223)) (node (lf 55528357437477) (lf 58829979623499) (lf 59930564976683) (lf 3424597)) (node (lf 7449468971) (lf 132506252353737) (lf 132507192090831) (lf 3539325))) (node (node (node (lf 117108525703317) (lf 128657893703776) (lf 117108525703317) (lf 117108525703317)) (lf 4362575917) (lf 68725718605909) (lf 141304358969585)) (node (lf 1302559) (lf 46734412161093) (lf 141302345441441) (lf 3277089)) (node (lf 10920724719606218145828) (lf 5436448837) (lf 62129722712141) (lf 3375457)) (node (lf 35737416622121) (lf 12544200348022960848916) (lf 1657386792527724592) (lf 128653061865496))) (node (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 4362592303) (lf 69825498701915) (lf 9482770506747171700960)) (node (lf 14966579355) (lf 1026937276964864197) (lf 1603340847750594596) (lf 3473719)) (node (lf 7181033515) (lf 7449747535) (lf 139104396091627) (lf 3342701)) (node (lf 132504104607917) (lf 122060287959238) (lf 24831082578) (lf 116561118134336)))) (node (node (node (node (lf 11275534473) (lf 117661971955796) (lf 11275534473) (lf 11275534473)) (lf 8120705081) (lf 119311307448473) (lf 1711436585126035516)) (node (lf 7969822190145161576584) (lf 1581121) (lf 140202833862871) (lf 3211529)) (node (lf 123708011454617) (lf 128107132035269) (lf 136904835670185) (lf 3227975)) (node (lf 11879686309) (lf 62128917192781) (lf 9298240007367613317292) (lf 3449251))) (node (node (node (lf 13825851550) (lf 136353804124246) (lf 13825851550) (lf 13825851550)) (lf 136902151184537) (lf 12765561280206010400794) (lf 141304358887615)) (node (lf 4093911069) (lf 141300197630113) (lf 53332690051105) (lf 3277077)) (node (lf 15369314469) (lf 120410416455883) (lf 13355938164705535475754) (lf 3408215)) (node (lf 11879702699) (lf 1080987069898670280) (lf 140203773485263) (lf 3441023))) (node (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 8389107741) (lf 53332555767885) (lf 141304358904001)) (node (lf 6375612447) (lf 1459221259950293061) (lf 1153045214564909216) (lf 3211559)) (node (lf 128104447402149) (lf 7315497029) (lf 59930565189677) (lf 3490145)) (node (lf 62126769446957) (lf 14497259668) (lf 132507191877809) (lf 139648178307096))) (node (node (node (lf 10330428896601853558792) (lf 136355548954736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8523358271) (lf 53332690001951) (lf 9482761497348356702400)) (node (lf 8191210140627843104918) (lf 179226167328839) (lf 130307766132901) (lf 3391803)) (node (lf 11678351531) (lf 7449731143) (lf 130307900350669) (lf 3342703)) (node (lf 1080969475564880044) (lf 999917878962077846) (lf 25233924152) (lf 125357211287616)))) (node (node (node (node (lf 630829) (lf 1736788) (lf 630829) (lf 630829)) (lf 35737953443865) (lf 136904298930329) (lf 140754468831420)) (node (lf 6107160603) (lf 11806208975238779568160) (lf 122610245099727) (lf 3244301)) (node (lf 1008911880453079192) (lf 128107668971721) (lf 1117020815994978472) (lf 3195211)) (node (lf 15906218149) (lf 12396716473473078771788) (lf 62129856929839) (lf 3187075))) (node (node (node (lf 5570224147) (lf 125358956118106) (lf 5570224147) (lf 5570224147)) (lf 4093992987) (lf 122060489179290) (lf 140754603065534)) (node (lf 6241624093) (lf 9445602264933595480224) (lf 1585320401457250336) (lf 3408153)) (node (lf 2751782947) (lf 14698537163) (lf 130857723322570) (lf 3359067)) (node (lf 11745452199) (lf 6107619411) (lf 1080995317913600174) (lf 92369177608216))) (node (node (node (lf 5838675991) (lf 136354743648356) (lf 5838675991) (lf 5838675991)) (lf 12953559197) (lf 68725987057693) (lf 141304224751809)) (node (lf 6375596055) (lf 15369576645) (lf 7181475939) (lf 3162411)) (node (lf 6789194545579406164104) (lf 15906480331) (lf 62129722662989) (lf 3375461)) (node (lf 11216124835161333678124) (lf 52232641470487) (lf 141303419314353) (lf 119858042454056))) (node (node (node (lf 88520954929289) (lf 139654620758136) (lf 88520954929289) (lf 88520954929289)) (lf 516127) (lf 69825364451415) (lf 3219847)) (node (lf 35736342732825) (lf 14430101703) (lf 129757943210148) (lf 3375425)) (node (lf 3020251173) (lf 16040730831) (lf 139104396091621) (lf 3457393)) (node (lf 1548437) (lf 136903762043093) (lf 141303956054201) (lf 136352327729216)))) (node (node (node (node (lf 1679533) (lf 138552693194836) (lf 1679533) (lf 1679533)) (lf 12953526441) (lf 9150562459341049888920) (lf 2089087)) (node (lf 10604478619) (lf 141300197744829) (lf 140202699612319) (lf 3211535)) (node (lf 6644097059) (lf 8560262138234951729288) (lf 61030211084363) (lf 3342673)) (node (lf 3288719399) (lf 132506252353743) (lf 69826438324271) (lf 3416479))) (node (node (node (lf 46731190542357) (lf 138553095848026) (lf 46731190542357) (lf 46731190542357)) (lf 1414164371881672730) (lf 53332555817037) (lf 141304359002361)) (node (lf 10805813397) (lf 1663173) (lf 123710025179297) (lf 3244315)) (node (lf 1376423) (lf 1679437) (lf 130857655943338) (lf 3277149)) (node (lf 16040452263) (lf 1744981) (lf 62129856946225) (lf 117657945423896))) (node (node (node (lf 118208171548823) (lf 1966192) (lf 118208171548823) (lf 118208171548823)) (lf 16980091053) (lf 105181121517887267174711324) (lf 141303956250849)) (node (lf 12819112095) (lf 117111747322053) (lf 1876069) (lf 3211569)) (node (lf 8560118009301034107016) (lf 1062963875027697860) (lf 68726792429645) (lf 3506533)) (node (lf 132503030849705) (lf 1540278906820018198) (lf 9445818464107209818288) (lf 131952670539816))) (node (node (lf 88520954912905) (lf 8523341871) (lf 69825364418639) (lf 3350935)) (node (lf 10625756950164884652056) (lf 1477224663142154308) (lf 132506789388489) (lf 3506497)) (node (lf 4094042157) (lf 16040714439) (lf 139104396091565) (lf 3391859)) (node (lf 103366442385556) (lf 123709622509721) (lf 140754200232120) (lf 117661166649416))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292e21c88389493030c49547698f2e1da2523c63f0c69291632385fa948707442e34a418aaa0b2c51fc609127e0f02393c78f0e4d1a0e34186088eb71e3c3ad46b98f1e1ae251ec64b0bfd28ee330892e8e231e3c3884a39815e12d251bc7a10dca080a375c7030dd528d60978156946715543044a31872228be07d84b8945b237c3114a2b94421bf2380c7010e061d4c25a4a298aaa25d2513c903121928962c8862494471714510c7790eed259e2f589670781287e27f8940943b09a43124a1b80ae08344f3826f0efa080a50cc4ff0bc51a863508026942f16442ef4a15927212d23a7c7510e9d284e2a28608942322d42974a0f85aa1442506c9550e8d22262f685551111282e2e087a98f521eac3b84a0980920242503c95f0c1928164af8622940722242f64a0192021d223c6c78d13e91a163bb86850e9a12ca4ffc2630c6d1a1e343874e93fb0b1418d49fb880a25924fcc54109c9233646680268f1b1e342f549f7880218024fac391096527ce10089f18f5e1b963c786e4932b26542f84687937a1a1c3bd477d8e661d44374468b8d161df42f347258e5e1e7c3bf46818d021c9249ac21b01f617bc25a878d926a1e32451c8a313a927be02b80fb07ba1cb6396868b0e8e12d24f6c0fb096927ae10e85f093d325543c449e780ae0f72499c3dd12661cca4f2c1d10b85278e16583c093c30ec41e049df8722277623184b293b7164c31149d992fa231a4ebc2270bf927561d883c293a725f427349d1876222124e3c593138e188a4e7c0fb1295273613488f49397190430a49c9843617c2344c6890e01271e3d4868b0eae139a4e2c59313851a0e3d086830eb6139a4e1c46d0c45270644389ae928f0b2c4a34887910e1d6a4dfc3910b8126f61c885c693770b2427249b980ae26de1328202936b114430449b38cb218724d8c5410c351b861da889a8a9b135c2a682cd09c91ad637087ab0d6926be2a5860a935b135c4d5c54309c926a600186cf0ceb1e6433a49a781f21a7e34f8026934b0ba41ef49a380ae0f7a4d0c0f504da0a6a349c6930031267e23084d0933b1db43064903920617ba444c8890f1919ce16584e48ce319cc338499b84c6091415b49998a9618224cbc8890e4d26563c9872b0785264e27288890eb525d6304876d92ea1e722d0c0270b421a943a1876c932305940b4842b0852025404c898f864e226a314c2690c511c563cb87148aff196c2bf48eb84ba23aa4c5c98b131b160430a498b921218524c4c6350c720a1445c45838c2a16042c189888aff18542bf857d131300844c3c25d0c312616115810f011d260e20a84d293031234265497f83d20aca4bec8ad0bd525ee2f181b50bb11a063408749096925e61e289778e4a25d634089738f1617aa4b8c9250bd51c4e3bc871292df0bd41f7496d8a8213d24b5c463096925a613c893c92cf23943c54965845217fa4b1c2290bf92586304895f91ba1e6a4aec4050c01256e2d288b092b311b44abc26f0c4d1cc63c787309147228c1ed49558f561cb24a9c12f0a0213da4a6c26104be253211fc521047d254609785010aca13da498c3651261253e10f891291e3087c478494d8afa00823a2c21f03d20ac2353c7450cff009c33f86a692970e4425b49498e4a1e7c3a4494787220c0a4a2c5790041250e12c86188da71e3c369494185c613d2495c57d125524fe4438726927b11b4313493b8c4a225e44b87a8927323743a34937837a00ba49ac6830e9524ce34387930bdd24c61b38622925f088c2ff492d91d2188a3acc79f0eb124ae2bf80208d771d4435d49298a1217ea493c6e10f561bda492c6830f191af63cb86bc92471e343c786fa9243143c471491f8c4e0dc4312491d894200ba48dc5ef11be189a48cc3db06de188a48bc5990c45245634587a90c4d244e0f482b8922307f427d490f85ca0082486c24b0c191b5634286d492170b641e549098b060082483c22d0bf924162f8860d12071e2c480c79f0f3923fe22086810f3a183247ec3f70c0123ee1fb85fe91f3088c2fe48f7880217ea47ac4670c4d23ce23083ea91af235c37048f183d20aea477c5ad005d23b639286810f1617ba475c25b004123a646f85ee8e571a1c39548e78cae17fa3aec75d0ef21ca2472c79f0e49238e113860091c3087c097815891bf1e2446ec7ab0f511dd63c6878f0ee9236e24c83f091b3110430646d18f0e1b42376c68b0dd9235e34588d58f1217c2469c40d0bf52346398878f0f5d233e11186610bf92336350870f8f0e1c3a465c3f507d9232632f85fa918f0b2c27448c58c92105c2ff48c384ae095401048c18766179a45fc3f707d522f638a87970e0922ee27c84f706ba15ec01048b986fe22ca45bc4d70a9614b245ac79b0ec31eac3b048b3838200ba458c6470c6922be1ab8614915b1d643cf878a91571394454c6850eb9229e02b82029147228c39648a5893e127401748a38d161c8a450c3570041227e2d7802e8d3f1a7c34ac0190cef19dc34a46718ce2000a44ec33b0a79226e00180190ce21e5c34948998f561b8244bc68b0f1217aa44ac5750ae60082449c33911231274219488f84f21892446c003004e19d43cc869e91171a7c01348898c12221e34187a0910b179c2f6877d0f561e22441c2bf0a6d220602483d090ff083c2f7487d825e13e243dc0bb0041) (q (ReplayFast.packedGroup 6 0x2baa5d2c39113ea02c425b438d871a151c2e04ba3812a10aa5d0c0e708712e7e25a8931173b03f4363c6990d8d2e6e25b834909692e6637786f8972f225430d4b958ada186a5c9c56d09f505ee126860b02f608ea5c8c0d114f12e3e1348b88971b189c13d827d0c1a18242598931049a0d2c34f4b8b86a60ea25c4c24b170f03ec14b4b85901a27d44394aa788a22a9a068c0d1006a026a5c1c38505d60c025c0c45d0cfa1cfa5bfc7a50e9e12d2596c4551659262e28e898a96fb221c3054b7b870a12da5bcc2e307952dde16e83ca96eb1b0404d4b738a5205aa5b8c5030839246623f891896df0dbc1ed493188e224c212ec61904ba0a2a01ec69d11162d145b3899507820b34349803d0ce92db626c867496d711b45a74b699092164c4234b67876a19d25b2c6e30f5a23ce1018627009e23ca5a8c41916a12d8e1d8883296c309943fd4b5f912e189a359c1a30356051a02ec203155a1acc02e4b5d87822d6e16284fa926324c42594b59847a2d5e049843496ab0b2c2754b5389ae20aa5a8c5030bf52a8e1178aa2969f0ec41ee4b4d8ae213ea475c0070605097612e8b4b11d50a2e30c828b0c2929d621c82bf07a5293630c8615033229d452680c300422d2e4578b49958a10e2526c19907a60d7401082bf14992d1e2c9888e968b114c227869496870ed43384b41889e2cb259fc3b3102d22fe230804f117d2cf61dd8678967709a410c891a9673091430c4b378bda2cd646f879e96670fdc2fd4b3187ee0f2a597c3f9079510fe21f8b2d871612ca595c0f1056d2ca60e88294964f20e4592c46710892c8e0e885c49643219c1c88808963f13f458a839110bd2c76122861c96371d3c2594b198ada185258bc6890f692c562818806962708bc3014b1184f2080a587c57f0fe12c3616e82c296170edc584c73312e52c1e13e827b0d3d2c1603484b49607189c4324b018132226a57dc41115f51ab6356869695ff209c231883695fb0b3c001870895f708bc2ff4af98e061d844c8852e95ef185430c825d11292bd638582ec8d671acc3504af38f3e2bc639987ac95df0d7430a4aed81fa2bae33e86c695d3113c16683c095cf2044231880e95cb20e4414846310892b8e36280fc8d57222c355804095c30edc1ee4adf95be2b8441a847710492b86233846d10452b7e427883308c6210256ec37506fa0c8256dc26504960a5256cc38f07121a7a56bc21504261eda56ac2bf08712b4e10e800702952b460708112959f15ec01082e509f52b360168379159714fc0c6816e95930dd41d74ac395862b1e436854b10b52b16073809e958721b43d5885a9317293c2a584e48f57135c27247838f06219c2a588548f3f09e43134799805216e23cbc02909511e3e07580648f0f04cc0ff4785841608343db47838a8a1554429478185ba0cec1e98537031a10e42b7887a8eff07b40c981870a711d5615f82d90ea91dae00e809e8eab14dc0c6858e8ea3099410582948e870cec1614739881a1cde2818600831b14dc0c6853e8deb19744c540198dea0062001c6f500051ac637a86b0804f1d0c01346998ed61a6233ec76b0cf919ee3b5867a8cf31e1c33c46cd8f0e1b32359c7870d651ab63c386ac8d231e1c34847178f321c5a36cc7990db11b2e3cc86ca8d571e6435543bd8f2e0ef236bc7970dad1a8e3c786a28e671e7c3bf47218f3e1ce2377c79f0ddd1c0e3d587368de71c0c37946a58ea21cca2f3c7850bcd1a8e3c085e68d371e0c2f344dd8eaa13721dec7210779009e35280268d331a8c01340198d36006234bc697003119f634c8018800719f4001467b8cf6000a33cc67900051a0e2aa8682953b08c454e49078a0a241a54ac23115292b0628189f6957f14143004abd801a023a49cc3390865107e26884cb021e107a3bcc939096d1d963bc87648f3b1e742f74abb801a02423b1c79f0ec52ae605c82b48f3b1e743c54ab7876e203a55ac5a90b4e00ba559c5690ad60082558c8950c2d1a7634e8026955f123c31c4aad835a06ac1004aab850211cc3134aa98a8a182a553c4411021282e2ed835b0bc1270e1c88a0b13852a960e2815e8eef1ddc3bc874c954710142ff46758cea000a550c46107e11b7e2208a128cef074c00c86770dbd1c1e3c38706953f06840cf8200953b143c20c86029537143c2fe4a998a86206254bc00d01112a560068419011d2a4e22086089523015c3de4a8f92be182a3cec79f0f3a182a546c0dd00c92a2e17983e69513126431e4a8781b602e40894a85858a0e0c18d4a838a1617f2540c5050bf929fe28789f694fb143c3004a7b876e20424a2c5c30c1624043b9458785c213d22bdc57b128916162c2801f0b0d1c2e3cb870a94f309e411e4a77803a006c2c44a758c320a2e21a8433033202f4457802085130a2c014828894731e843a5845714721832539c28114e312043134a6f9416223a536c36307b50c36047830d07d929ae12587f294d30d6c1d44a6784b20a1a532c2650401298e28589d694c3098430c477f8efe179a17ec2fd0965297e165880694bb00bc52dc0e5086929660ef85ad0bc12476251891c93c70ecc4f14929880224a252bc285005d23061fb83ce91570b2c45588c094ab0a0c0174a5387ee20a2528c0e907e1293e26b885c949b02f421c47258bce1c944f3469d8f2e1a72455c8ab0f05) (ReplayFast.packedGroup 6 0x192c57d4d2d87622902695c4190a2934a601c81fe9a4f17ac4f48c7c9a4b089420780491575348e32289429a430b2c228899284a30944305411b89b2046c2734cd399a6168a68fc4d70a86274a608c24d1821347609089d29a37001c10b80fb03a20e4425b874b0e9a1b4c3888a21029623ac27189bc9a330b344b34d178302061414e4d1586a20d2c25c41d582fe0752689c4731a2309cc3134d0f8ab21a4a686c1c70d39342e2b3861492b31cc44ac40b181620a5a684c40b1411341e226844b0d291d5616e87549a0b094c22d860c9a07116416383c0996b072465a4d018762259a67fc4290c120c9467ec5410a6d33ee61e82ce944b098c5124cf982fe171a67bc05509020f725b7c37116dd24664aa88dd123133d63d787ad0e4e24041e0896d8c120b144b64bc3888e2f0a679c24b0c1533c6128829499df0d941b885c099db09bc4534ceb867610ca674c1d10539339e32186188b7f15042df861b048a0a52274c5eb115a13a24bbc977078533962a584e68a3f10a428f862289bb13741ca49938aaa264a671c451147f151451f4ce1888e182266fc4511425304e1c882cb0b82304c2724cdd8e9e27d266dc7330dc6229a66cc065011d335e02483ce99ab0c8415e83229733150c296475184ca1d445cc823a99a719fc3b74cd188da188c1ed836f05d92f8e0d08be2999f1824306855b049e1a4a666c00f0639332e05c809e99931c842148bf30c4e0dac0698033035a222c5b6873294c3298444a4b2d874e101c26549bb8abe26ea1c2cb2d096612d41c280af0d3d331e2518cc5850a18e2661c2830c6d330607580609207240c3068923895e248a65fc625123e033c0d1888a997b0e9c33284d4997700643b38562997317b445689ac99470e3c2278ca288a703e422984b4996f20a410180570f8932d60e7869e996711dc3114cb189ae2c224e4c21b139132be05e809e995b119c5af4cab831205ba654c2cb12cd329e05f82b6946b087c51a4c0986ca3022652c11d0279328e23684b287bf190c30a436d87be0db41ee4ca18cba2bda64fcc210c31327609381231135326e02b806c9933142464bc4130bf532561db846307b5324e02a8479169d324623e8626991f0ecc646c44712cd32261db8c8899170e0c18e4c8988ee0f72643c5910a71321620486490bfd320e139869e990311dc3134c7f8c8218e263ec3b708c60f7263dc64b0bf931e622889e0819f0334067862698ef18f42e5863898eb0a543058c7392021be20cfc1a9033e0a521dac3b50e6531c625c8365072931be2a0879c933f015c5a746e7800e1b9c37487130d761a944758071169e0e0c078899e98db111c3064c6b8766111c1e149598f5e25625d7c1d1175d26a64d4813c98d305f414a478f80ca1e3c074863898cf05dc44d46918d220022491c5ef12460a5a632c627123e120a631c46313cd2dee2358b7a8503167434e40d78502080c06b862697730d245dc405380a6080a630c9e907bd25fe32d897e98bf11643044c5d845e231262dc05b07b93166345878898af06d40f64c55953e1712629c29b015e0a52628c34706922782627cc4d052e02c405689d4989b02dc05989d49897166423886229893072455685c2988f122431c4c458cba1862621c76d0c1509fe13f8aad0c4931061378200987f0edc4424c3d9202182461dc8e50e6613841e04c39809e03c404449c981f60a5c37d8925139130de1fe8c358cc624ba619c4d90ce130c611885fe9313123c4c44c2f89a217d42664c2d83a21d42615c2cd113530a6345879a984f046408884bf01be18e2612c3f3079d308e2b8856f0041163600e801b0b19308612f82610041307e1ae8020983b1ccc3714c1b8b22176a60cc5c1182f1dd42f64c15825e13da609c7590ee52f6e305860904a609441a48bda8553185430c8199182600841ad84cb09aa0aa4070c0e10221304e06183ce8d371a6c2724c118ac2182a4c4c98907cd303e3258aa2981b038c0304c0b86da302606c888a980f080c0d48204980b13bc278835e98070b7c5de4c01873e26025ffc2bd07d92ff60f0802e97f711ec3114bf988ee209a5fbc3a509a90c9e193869e97eb079c15b4bf3876610aa5f8c1e70bbd2fbe32c861897cb2f943d14933876224ca5f6c6f10f5e08ec290862497d7112c2268b0697d31e6c38184288de71bcc3d345e78e56179a353c1c90529120e353848297cf0ff4414498793b6217237ac9870de91a6e454869a97cb28842e0427b84f62f8e2cd8624921316044844be1858e0bfa5efc7730b812f762c9862497b70e4c26ec0190e3d10c6218842901320254222889a8007000c26e4bd9888a0f025ebc40716f12f5610b8b8e97a72f2c5e8869308aa156c3044bd188ae2f3e127860c81e70e444fa8b2d096e115c0794bcd839a171a5e5c24d0aba182a582c7270e621d3c4ea8b05169d2f2610b80fb05352e1e1348b868d231a4434b4bc78d121d4a5e2c38f069e17025adc12116b52f0e1d983c0978303e405a84b4977f0b8c5dec3f507951b1e36380fe8e6f106439b4bbb86a217025dcc1d30b8d2ede2288816976b110441c4bb3876e1cca5d8c3b107b50bbe00382ee975f0e442e242ef85de0c02079c0f30d3d2eb62068b7897432e842194bab8aca13d25d4c2d70a312e9e36b816a9747110c5d14aeb896a12cc06580fd071e))) (q (q (ReplayFast.packedGroup 6 0xb14230851b05460b6425e840b097e004415d81f502ad0b6666b83cf0022012c0ab812d05b2008218acd87051a00b42548e4108c2361c14681b3037a098c1628511062a144c15184e89c8b0b147064e439c8a10da150ce1f1c56361c150828d038206cc6ab8e431c8d0a8e10482a28543392c70f8e2b1b0e0b14146802d038206f40d98d57158612a415085df0cc2393c18883f9002213a428b4e4f9b0e391a726c497005d392e70f82889c931024723cad51c8b386c1e74e43897612f42ef4e419182386c56a4e2d9c5a255a71fc7910f4617ac67987f69c3f2b540728d57093a18cc3188489158600bc16281b30506177c3c1c86310a21fc43c18e011c652b0e187835907510a8e70f8ac30c4e1ebc49285ed054538ae7158e3e9c7b0afc70e8e3c9c7f0afc70e828d057e38f6448802e9c77216c410886d101a21e4439884f09ae3482715c2bf087238ac0148e39995e186a715c2bf087210cc2308263058a38e4715828310c6380416287830fe22144719ce3309c9338e40e8875105e0ec46714e3980521dac18a8311036607040168e31057a177c3188e391c420a8415384a907da38dc6064e398c620a2271bce1b012126ae42c886b135621c271ac7830c152b1e43c87fb158e2b0c719c88719e513a6274815695872b0c43c476b8ed60b9a718c30f06b20b9a14fc1b30382230c14f83590bbd38be2308b5e9c5b2c5c5ea4e298f0638a442c4e2b9c02219442886270f5e1d6c27287831c5321ac2a188709c4f36bc2f64e25838206e429c4e2384962aa2274c12109d1388633285de9c3f1d5c45488dd0f22189c2f688769c3b03b407284369c3702ec04f4e1986220f3a70bcc210c35385640d83b11059384e27286091beb37d440a42a390d2215c4c5887485430a8c15085de9c23381c31348ad90ee21e42f588ad158513a6700885109d22182707c451078138364318dff9c021e0c42f88651bfe261a705c879106211b44264e0990ca381e422846d10513816439882d08da2122701c8650fe2211441487db10ba1f144e28b171a0d380652788509bff1ebc6fec75b1bf713944284ce390de21a440e8ce3109537e6417846d109537de22888449beb11444214df38bd621826f8c827105a26b44154def893a37b6219837b0c6937ae07180649bd3135c34d4de790c6111c41c4de581222afc0094ba78cca2e9a6f1c27504ee222a5fbc12f043e07fa0f5c66517ed061e2ef85d9035e061c28081ea9bc327841e083b31045377e169831d1bbb0d4c1614ddb805200ac2db4983874e260a6c9c3911b25305e10c81d1182d37661fc8cd69baf04b40ff469181f203ec3484c17982e26f2580c09516012ca610c8b289bab0afc18e4dd38c822fea379c6f30479374608982b89b9f00bc17b8dbc9b9b1d3c25b4bef8c2a25345f746cd8d9a1a5a6e5c33b1b1d37260e8894491ff092c5c488ff0df1371e0ae815b031e07ba6e2c02105ca0f2a6e1c901152537060c781ec9b7f19bc31a4dbd923a0fc2140c59f05012f866288be09b770a1431b4c61876231842f54db9888e10ba6dbc3b3087a265260fc8c11662030c60f4db5866a0082695c9631a5625926d9c661125136c61fb83e69b5f085410787b881c3135407084ca9b5b10342848a449a0f07445e44bfb8c32253430a4beb8f161e2448088dd04f6341c5f5859917f52fae13e8bcb17d61a746674d078f12237413d878b12022f2c313891f08fa1a744458d07199d02ae13280aa9b57129431e4da9892a00ba2eac5d5099d1e6601587989423135c4d7854b1421369e312891f0b41349640b87db0f8a34944034c69830631a2620c20b026e31026d2c84b087a20f26b0c5670a75339626b8ce4955f118431c40ab841e02ac2f643ef891e2abc31a81c1050e358406f83ef0612134a6d1c199032e07fa6d0cb8f1b3f31cc6794d9d808a08843c344dd89662f0426e4d9b88a226626ccc8950a71365e1f383f1080601826cac021066210ca6c9c54517ca284a6c8c37b0865363e29e8537037605ba6c6c1b902dd298653086149b17195c57b4d8981c6027a6c3c0ed14b51cfe26b89af0a9626642cf84e7137602dc0c1867d0d2a1cfc445847308fa11726c2c50d1a91360e1258c6c9b03073c3498c490d392e9e08784d281571e54344878911321e2c3778901049624346798bcb040208f411d835101561514349819f023a2e9a6bfc5ab0c69178e28685e29afb0a1452a4d7b876231625c5c3731715081e13c82069af3038c6654d778756132a6bac18703d535ce260810d1566177a6b8ca1d12be33ca6b7c3fd07cd35b639987ad0c5535ae243802e9ad333cc6b3c95f12ad35961d88d63985218226b0c0e9050d22e631c88b90c69357e1068265171135765538813088e20d26adc2cb132535661b983530759355e15f84329aab12846a9c5af0c6935462d886369a9f07042db4d4d8366057245cc0e91171352e006815e9a9300340ae4d47837e00ba676caa70c1116d61068cec8b6716cc01685b488630ecc2184b9989ae2e62566c381159935160db816e9a8711444824d4184f2080269fc4411219337666e87b2934f03d44d34d3d8cae185269dcbd1160d34e60038217029534de4b1841c87c311b41f088d112792c163d08b050f4934d627e88ce98131a546044d3388a2280a698c24b185934be231842895f7) (ReplayFast.packedGroup 6 0x172c173801d1da9172e14f82bf029e0a842e588ad0a1613f41628e8508220fdc2fa88ef1cea2b1a456c50909fa198445682e7003a2d22456ce910bf210e43b5cab91589175632986148b97053c15f848b0a1213f42e5876b0871172e2048e90829f0afc0a784328a371754266414f857e053c0a8c439174238e20a7c2bf053e0a842e584990912053c0a88a0f058a0b7467185eb1a021e2c47289011d4e3b14711886282a30afc5d0849d005e126421c8ac5003605c405c8caf02a22ea44d582d50a35054677b81dd1d35053e2e58489093a2b0c15f8ba1005e12641508439158a006c0b88caf1d0e0a7c1628e71115a053c16a850d1c0239bc0a88875103e1f843fc8831043227420a8ce3f14d6350a0a7c5ad0a2e077c0e1814f02a207fa456c5ad0a0218dc2eb8ed68b970afc150829f058a22b415f8439158a006c0b880b9174232bc16282d705ba172c23085b30a32329c0178ec31def077415881510385172e16e82bf08722b1400d817101722e8465782c5194e00bc2e584611d873b0c43245cb8a02078415b85cb1daf04fc0e14a2d945a17aa507ca0f1355340640d8ed71a0220b277ac9570fdd3bce10782130fa10a865d082a09de32144777c54b10b928b67358a2c9ddb39ac3114e718b5a193c7384ca7892e121c6534eb78bda1e2446e88651cd63ada502ce6b1409107e332841e9daf3b5c40d4eeb81f61f12774c451103127064e0898a9a8721a43f987dd0432350a737ce6f10b13b9e554885e9d9314dc0dd85b88f2f00b43cb4e759cea39da6ffc86510c6381c6ff4e7590c61ebc3da875b0d1239d47644ee5857e3a1a771c02b1c35390e1d5802b06ea390a770c9e50fe13b7e20b8c3491df18dc24f849d11dd3b7613287f09db7192c4974e999d3220c276ccdf7102d3b5e4388451109137de6fb88629dab10e45d0809e988f19246234ed39052340440b4d679ace243272dc5ed0f16240472d4ed18c1a18245358545121a1fd2767c48508653b362f58789113220a43e28ecb80ae2c42764c86b108e1fcc3ee8bd50f8d3b1e2058cd6994f37cc3c588e510c6329c4144ec590d620ac4238c791031350e6a1886a9d872184760c5eb0f12237475fceab0c4d3af67358eb29d7717ac75cc78911ba3ade755862496c309e45b04eb59cd617ac759c7891d63237444740e381d6038a6fccdf910ed038e071843696c72d8c41044c189820ada757c21911d13ab670d8e5882db05b40ed819a9d5709a43f84ea983a21d42753c7e70ff21fb463c87e89d4b20a4751c9e70f893a8641589e70f8d3a7e3f68265047106062e281810b8133a63f88ce90fb50696120823d034a05aa74ec5a50c752dd633e8b74914b18e44528636957302f455c4e9b8c5a0ada653c84518f2205a061c0c3194d22962d888a49d332094228880e8d9b1b340944e9784ca1fd205ac979016a259a74ace010e65286e74a8877105e20743fb87cb0762286a74ace950f12389a74ac8dd12aa1e7c4198821133e1f3a749c2650fcd06ee29b81bb0a793a4674383ce9d1f1e7c4324e8d805a05ba745c5b102da14e24d5ce29058a0afc4d584329c3b07741594df587621a6a456c461115926ae700848919c638742f5878b0eb226ac2728df49d0b3a146ab4d6b891635aa744cd5715aa0f3c24f8e1a9d0f10cc740843897fb012c1e74a1797fa285a742cad5079e3a060738e1a915b3a044564e8384261f72740c8611cff2cd42f54e7d91ba1e7a546c091151a023273dc13f02e2070a73cc437099a036c7214e779c0e1e7a73ac98b10a139ce13487f29ce307842ef4e6f90ae20544138df51a01350e40c8d43108d38fe2a5898b115238fa736c2650fdd39367268e6b90be164c42e4e4d8c4a1ec451085c510bd392e7268db09c7b06e40d9819a935b38f47258815103626b440c4e4b9c7a37c47258d0110d226b44374e69905611b44234b5396a6209a733cc0d07d1399624c83e69cc703a40174e61870216e22c1c6570b05397e3fe881313ea206a66eccdd0c4d397642e86090a8a217a72dc60d10c539460158e509cb3230c5fb4e57838218d272ac6450b0523b647689e09ca724343f74e51805a0a324bec97d0f55387672889731c523872728c85710ea264c4374e4f8cae2a8a725c8151a02215a71ec75f11521cac3c885eb103a27844174e1d8eb2240430489aa854310e404f801b1b1d0a7e150829e89d308543e142a1857e3874150802f159a10ca150c1c10a6d0a7e27482a109e20a7c16c82bf044638f2724c8650c4e1eb4480884510c6183422888191552206a720c3f107ce1014606429f854213a46ab82d9057e0a7c16b84f10a32087c71ece4705b6230a14fce3d05b20a3415f84e9054213c4131829f1c82391e0ff8e1b087138f627482831c7913a627482889c83082423088610bda1e2446e8b028c6320843fd884f0496350a274c2a105ba0b6415084f104c6355c31884990c2a0afc27484390126386c56280bd03fe082411488631c571fc4125823d0de2387e3728cb689d3355c150863305b2127424c848915860afc31886150872024c70d8ac5017a13c413182c5050e06cc2ef81ff19c608242f988630f161bbc25fc23d062b092c3f842d9857e3872151c02d050d0a866c382a10c3632bc56a42a19c56361c1318e1f1c960a8414681bd0366355c18a8e4905aa)) (q (ReplayFast.packedGroup 6 0x15840d6871e828f19942f5878b0f12169c0a3890111ba15042e985c90c4e182c6b9899a828f19941d387890b4e23742458487142e188a091c45b179d01ae095803d0a2e0bec2de8e4b00d633c43ed8817108a17ac10987910f121e5436a88dd0d122c3c239851d051e3aac50e81231b4e049c359412388e6369c31281c70d6606ac629829b1792048c0a484af00161a343478b431a321a52035ce4b025600f428b82fb0b7a1f6c40b88630bd61e2c3c887890f2601ac47289010daa23743a788451bee26d423884730c1a157c2b0821909c6084c3598625034206a40a344e38246138c1e4896701661b8210cc69d1d121a7a035c4610b4e1fc410c806a8b4f0e9c72c86651cde169c2d4802f1d37041c2684e598ad2053c72c406b8f12226446e84ab05f61094147806b07aa3aac312891f155a1e2444c88dd01ff035c241406b8f16240412888171a0a1e54344878911ba1e4436a88e5105211fc2408e910d2a0cac362870d038e09c414d862501fe06ac0a4806b05da3182748c817059a116476942518ac20942744c71b015e0e5425c406d809e01b2742c47108e6222c34a845704a6183273ac35109c939be1d386651cde15ac5f84e6f8042043418b4e598ad23132058c7950d121e2c480825301621832725c12b10a133c632c8d0a989b0cd41af41cb839633c25c6c34f0c111c7e00c86950e3e222c1ca80cf096d27e620383ca93670b144fc814e931728e45c6403d807a2172195c48111161a5422d8c4d0c1900f609585170fb6214401e89730656218c1b4857f0c4e3abc3f8432b8eb22404672898b133226bc093834d016e225c31186270b3a2c1a01ec851084a17ac3c5832b10c626cc01e4bef8cb22fba01ece0110a217ac3c5878911ba22643ca86890afe1fc41b48817188200f24d9cbfb0ba219640a78bbd1c0d00f6312859f123e086447287590a9a0ed472585410a9e00f44d98c4f0d3d392e2a6891f09ce327433c80a50d4224ac4d9403d8c4a167c48f84250a82153c4d9803c86d315fc755432b88c21d64480876319ca262c4cc89af03060d3405b80190d261c6419588b705021204239824b105221143f883fb074e1994265432b86d20caa4c1c10f130526ce0678473052e211412289b29c930e9c1fd84ca807b00f42414ba98ec62ea445b4e47874a0082395c8971bf904ae43284ed02561cac2b684fb032b15b430d81950ada308419a8d8e9c8b13bc30d4e3f8f222884403885f137e2112395c72b10c138e675e85ec9c6708246438ad68e571cac75a4e2b8eca1ec2395c72b10c1388e75f8a1d108a11b43f4472b825615dc2bf85010e55384e16084328e571f6c3f88b3b08c2186c21a824501261caa095c12b10c937a622d84590d25372624283fb07d12fb61258dc8825704ac43041d7881e2202095c12b09da075c2838bed0bd5321e02281fe97db3ad4431878911ba3acc3cf83710c421e2444c88dd0f161bbc480817b194e15046118609014a21ec42f859b0fb6205c109845901ae1a7a0ebc12b09da146475a8863025e2d3427d85eb0ade15043c5878912022374679879f0fe211840eb8e5895a70fc418583ea8d931504364412b89da04ac2b284fb0262372a43dc04b07a51b2637887af047618940b08c868257219443184ff0a0216f426f812a83af21ec21a412b90c217ac3c58789124a240437788dd11321f6c403885d042609e406b888f040205ec14081370d9204ac0eb8bed0c15075e42e878911ba223c3ed82131132035c14086dd0b3e1e2c377890104f205ec3c886d50496093c0eb8e130d262b4c6f484590f8a115440b8ec7108913b6276814e9c2721742a880d7111e0a043494e0d8bda237c6fe4dff8be61e2446e88651bfb39ac3124de98f16240430488629a871ff4228880291230cdc4484d01893a35fa671c5ab0bbd329e19d82c30a6e0dfc764496192c218925fac2f3058528b62308a2c97530c942194ba79d7217b25a4c14f09f52b0e773885c862f134418b84ce94470ffc5d34a0f85820fc24d5c3cb07a601242104783866e00ba3b5cd311456290a395c5eb0f161bbc5b0823c8b972fd4010451b90260e443fe44f1942621721d5c8651d5632da173c4fd0a120b9a0a8c39103a2288c3a6414f857e05440a78432853f104466b41f18812146a0a7c5cb057e0a840a7829f058a0eac6238ad5093a127c24c8ac5195e00bc00d80b902e213c43b582d50a1e1e0c0f88e011c52214427287590ee61d7c395813f0386164475389ab1c6627943f047838c960adc62b86368ed72b54562801d058a0b9c74485f50bf21dac3c144f1893e2b54562801d195e024c15f849909e2218c5a48e47041208a476e8e2a8757172c23082bf0542053c14f82c5141e00a456183ab1c1a0afc27882db169221944318279062a39225a4c2231186391a1d5c46107563912563ce011bf90eae50782bf05ae0b6c01683ab0a0a2b1c2d98439158a006c0b881f11dad2b1e21c8663158a1dac05c85f909a92b0e15f82dd158610247424a0f88c235ac5078d6b057a0b1416e8dff0936392a561c2c51d0e23046ff4ab99dd2211a507c865058a3bb43d787ad0f661d6c480874f10c6283c7148e011c25283e422885f162a205c6fb89f49357219c70a8de910a923be2e188ad8a8a21722eac663081224ba2e5c14f0baa0afc0a7850909fa) (ReplayFast.packedGroup 6 0x5c271864f0bd61e2c4808789143604ac70089b316862c3c40f8b3b87621a2a587c5eb0f16240476c899893672064415886b161e0ec461e451790a22cec00b84e30a2e122421982bf002e193c11f85eb0f162d2c431451792e6005c271864f047e218c00b84e30c9e04ac70087591366240459d89af1696091424e849f005e005c32785ad0506078428b82b3056e2b4404083d296972ea42c886690ad52d0e40788251b3620c259dc12b10b92c3e55c886a919b1fbc42188270e7e1f0a3fcc7f9109a20c439f87cc915322a441544e3802e138c466494d93a2205a271c9cb129a138a524ccf30fdd286e24c86d51a0231dc2d6802f142f12644cdc0e901ca283c21d48cd8bd61e2c48088630256214442e854b0b9122a63f988470f8e1cfe07d8c9a8e3f122408684d08a2f005c36a80c307a60f3c18884210a2e042411582b88ad710d470d83d285430cec150412b802e1694095873f0ba22acc2b5887b057e1c7a44bc49919d506ae0d580208e7f04ac0a7825184a20f4a0aac22502aa023239ec225012205560aa81fe8e3f14fc6c686368dab126431a4669850a127c31d412b802e04ac2d2864f1a02193c6dd8a550c6d184e48081a8895b24343f4432b8656205a095c817002e04ac0bf85eb0f160cae48088631bee06a20bfc64114c1051e48687ec8257005c2d284890c9a18d200bc01710c901ae74383d2802f04ac00b8850807b32bc21a401790c2005c095803d0a22144c0a38259188a01ac7008e6b02fe186c2a08a77065617ac3c587891daa1d8c46e83250a5a39a43cf432b843e0cac0ff8ed5009a0afc5de432b8a82380468e417f9c020964622821f001a186c53b832b03fe3b546ac82bf06ae0b042c4831b03c605240418141037a0ac2035c017028e0964622812b007a144c10f851105f605fc30d854100d6184c09084ac8c2717ac3c4895511ba274c2f2885f108a381c41487c51896188c6688cf70b362332035c2590c36150410f84ad024217ac3c5806b0eb20b1427544ad84b2117612881fe8657150468e425186763a1a0bfc21f04b2003430d8895008a04240628091152e100c6f54147802e00f40bf81470cda298473585eb0f1223747114147802e04ac01e8511028e101c76383cf13f2012c1288e01136622a43c88e26828f00f475a812b02fe00f42898511002e0cac0a38a1a86570cac75a8251912a053c128861a86571054112804502162aea128ca611842184c1d08c4c82ff04ac01e851102fe005c01e866d0256298414586150c3229dc5a58c2082ff0fec2428a8a802f2194095885110c217ac01e8861002e217c3c58789120223744318555108a05fc3138c4b0c12115436a417f90c621142aa847108e617ac514878b0f2212b422a8457120228842e385c10c16068c0bf869e802f04ac42888610bd604ac01e851304a214444308b3510c6217c255828f05f6050c21286690bd620a4240847f0aaa1e2c3c887891202288446e86090c1602dc38f859b0d3a1b7439e832b077e117400b8bb8865720a423f84810aaa1e44510878911ba1e2c48086090c161c7c2cd869d0e36239440b8e9106560e4c67c46698bd6218c42f85550f161e443c4890114422374304860b0cd21c7e05b85c30b8218940bf8be306923022334c21f10c6217c2aa8791144233bc3c4889911ba0fec1ea8461095610942cd8483086a031c33487c5042a035a334c10f001a38da148c4cd061e27e2128c03d02562184148885110be218c3f888450cd217ac2aa878b0f12240446e82510c12188c625862708aa115c2cd8c828cd3211443185eb0aaa1e2c3c889011442094430484ad08aa17042cd8e848613217c4288863102e37dc5144291807a19a409585110522101c76383cf0796012c18780e0852312ac01e812b10c2144417d8309090a217c42888630fe23a441484309895600f4334812b10c2144417d885f10a2218c40b87f11452116418482918aaa205c2f588290f161e443c483b111ca240451088dd123209443058bdb0b82171c2cd82910656189a184c3fb062e132c1848dc91af210d230ec65b0c3a0aec084892a8cb3103c66b403d807a2192271c6190ba2186a1b4c1e10b5235ca11fc6190c2a24ac52480bd14e9052610f812d02ad00f643084e3007a11840a4403d82562144095803d0a1a138c38f823f0afe10d46ab843305160f4c2f582c10cb202ec3c48d8911ba3afc1f88e06847f21744038e01102e17ac3c587890eb21bbc46e867316ae15041b4861b0c4a091411f471f90c2051c0a484e28dc3036c01744e390c2225c271879e8dab304469d46b383d2087c33285d391860aca2d3c3a51cb1138e430812b10a2218c2718147007a17ac3c5850d0b4d172667987f08b4f21744808759077e11845d4859d0e7e201a271c12b10a2051c0958e01007a14342f58863102e1e2c3ac8eef0ce6201a257c1211a51087633288f0843308ac08782ba838f0cec0c641a9921a1fc201ec03d10c101ae19d8bf4807b04ac28b803d00d606a455981ab90f6012c70c41a9835204ac28b806b0fb6053c0eb87c5043a2cda0d4c147007906860a783ca828f1184675406b807a04ac28b806b0fb621440a381498bd61e2446e83690c4d051e431881705f616f459d87f1028e17ac4228df70f161e243c98925120223743a78a39136a188c31389310abe)))) (q (q (q (ReplayFast.packedGroup 6 0x32da546c8630a5200f439e8817007a1424403884512b6219427e88510596381c4148c791cfa1c8a4ddc04904521044546488787ee1d82257c2cb0d161d5c39188c7095e0f12440c9690fa91cf67098e41086914a601e850b09fa142439e85290bea19842e8865f029e1f6c428884510ca217440388630fe2152c1258cf313821e9c1658689102e2f5444087c48a531cf401e84fd1c02142c2848529110e1f6c428884510ca217440388630a962c3c70388290f3e1ebc3d686a30eb624041dc8ce513762f4464e4b0f87ee17fc104822312ca1fc46d087c4910f14a401e84fd0a122144422885d102e201c431854b0596366c44387aa941f092c4e04529807a13f428488b50a5207c621a840903e22c3c1e748b587fa1d8670983e6865f0cbc219473d807a13f432386391a0218d42c885ad005e0a14072843b064a214442e88630fe2152c45b88b519e514a6700885d0a52218a379c5af1af919a631a8cf10c7114a642888171052201c2a582cb1be9106e1d288c286f7376c334403d807a21820d5c7610ee105562288d648173092c67982650de501f609884fa807b06ac00b812b19d6320c01e8e55017216446ed807d086a32bc30d8541121213bc71985f30f2228843ed8ee110bd01f600b81ab025633ac641803d09da02e46ed856b0b22395428384350866386c1bd85b71a8e06d403e841b025e32bc66584fb0e7a15046d78e3f0be501f6283801708660b0421a8a0f1cca3624211807d00f602f47228156817306ac00b812b19d6320c01e80b902aa14a24a6c3d310f62424488861a8a5310d40498e5509da18f41318d870a2e32bc04f861b0a8213bc71985f30f161e443778a2110522174121885f102e27443ed87f10a5227923c1ce7b0f05055600b81ab086a33ac641803d017218f428384ed0256005c72a80931356106c0978deb04c6361c70d8caf09f605542a08daf0be61e2444c8cf70f161bbc1218e3f0a52253267bc82b114e1f1a08ac84701f61f1a05cc01719ee10d42198e1b141e362460680bd0c360b042778e6500fa07fa01ec1ab002e00f4322828a807b04ac675803d1bb6144c28884351c3634646f58b4b1a3a08246d78a970172045268cc2f31b2d00f6095851319d6380428881ab002e348c01e85eb0f161e4c35d8d191052205c1d887329a4b083c3f94d1d9c0225364a688289a3310d46ab82fb02860efc5a583d30cb2036c01c8daf0e7d2b4e4e487c88e7f20a442287f10e7e349201ec43515a633dc6c4803d19f329dc30d4cf7942e2a22015c02b066e027c21d4cd1817a10d2641c64305151db63228af6869b385c19a8536862f0d3473a41ab90c6005c09581ab0a3233443b68ceb190619446ed843519960c5a678cd911a9d334600b876d19a2194431a4cd1825633ac641c5eb0f16217c480885d0a8a17220d5c1ab09da04ac6758c831bb6141c668812f09f633dc17c8cf099ef0dfc1bd82c299a3005c0958ceb1906376c668876c862b0c543ce4c83802e18d431e8a5b0356141c3b68017190613b4675812b19a20be409784fb19e30b0c198858b0036027c21a4cd188660b045078e6507fe0182641c0170eda1944151c02b054522763288cc48edb2274095876d136726cc431476d8eda04ac44e8c831b221db2641c5b7005206ac276856a913b06ac3b680170b6216bc276802f0a6a13ec655889c98a7062444e4535984614d404e84368edb1db443149b38bd61e2c4808c828edb1db40958c531366320e76c8e5c98a7005c4498c53025636fc00b4c4d805a0ce4626816f0a7d31de28b863a98a735f431e49b3802e18f44d981aa989b0ce40c64bf197e218e2604ca5b1695297671489748357005c0d586390c6a07046c88a5c97e3070450b8d91005d06ae431801703561944095885f10a21fc42aa8b3b8eda33ca52ace530c1218342aa824b0fe906ae431812b035617ac3c589011467217c4288ed914650a4670a8732835704ac28881ab0b0a053c4fc812b0356295414885b700522d2a148c12b0cde005c5a582850c7906ae0958511035610d42038b4b01b60a420d5c863002e04ac289851114aa19bc59d885f10a215542f5878b1202182c21a8433048a0cd410f865903562a1c5f1c1e305612d2e6ab856a967735f43374a55802e04ac59d865114aa38a443185eb0f1624042e44b3b969604ac52a8be30bd61e243c589011c0238a459d8ed90c112cee40f8b3b10612f8e095851115a60bd41f38403179f303421a4b4b825629542c2814f005615aa52ac893002d04ae0958860897f16b4141863a825704ac00b89cb002e12fc244812b09fe127c24e84ed16962d5c43185eb0f1624045e78a55005e3b640f0860d0c1209142a082b7056639c411083a9003a044a5edcbf11ce205ba5a5c017097e1224327886316962f3e2f5878b12022ee676c81a896af122424c89aa9697005c25f8489025613fc24c84ed135512fe0958017097e272e2bb89ca897f005c25f8c76968710d437084d0961f036c70d44bf90c6005c25f828505061e0c21944bf84c617ac3c586ef086a024c25f44e38b4a159427149b389da145e21a83d301ca386a271ce250a7232ac27d412b90c22144271857f002e138c32789b30a2e286c0958e01161e17ac327878b0ec6218c2448433064a22dc2c88634961f20644158d7b0bd526ce271857f0a2e) (ReplayFast.packedGroup 6 0x2f960dd853d995614f25c4c2290e6d2c4e0058b13086a027c00e801b0b162c5621982bf09e92c4e6ed8a5b0c792a563238639116216b452d8286927b191c52d863891732e24364c92713710c8e19188628993104c58a43c587fa0fac6b7864911710c8e19188b512790c8e49e83c50645116e331841716250f16331800b11f10c8e42888170d920c8c42f87f11052201c2aa83b1059634b4679845b08b21e843ad872716aa13941e284d919e61e6c376824b04ca02e411d803318cd0c8e364893d00162f9442f87f10aaa33cc3d38689082634c43ed82310c0610cc21a82bf1bd6104c0068a9509920c8a5f2c6c910be1fc441487c50aaa2f7e125860b0f421b944dcc20d13712ea632485fa942f0afc16083188d93285c111893d0cbe002c3648a4f87fa17ea364ca17102e082442887f1105209941d886c9114e08a43e246c984961b8c37289010e66293c4ad88650d92182a58ac65f074e132a50bc93d0016197c2fe493d942e088c49e8a170c96002c2fe4a1790c6285c5d48229162a21125d4c851108a002c3008a171752101420c881708a2217c4148d2d100d2ea650b8b158fe228cc546c7c50f4e1a246af4a1790c624f432386391a0222c42d6899b12b6380440b88511db22174414854b1ac9266e4cd802e927b24f411189c0927b211449e8863102e214476c8a330f362374005885f142e18042008a41900e28de69085e51481285e73b88649383082476c8229128524f649e88448b6b1ccc37185b4807b3b6401e493d9382218c4328ed91d5606a43cd88dd127a1cf441449c18016233a05dc0bb0099263611886009287218c43288450fe23aac3e281a918e62e2201ec86310ca381c015cd670fe1002e01e802b001629342fa8887879e3b941e5400b805600f4005876b8c7e0a2a005c03d0056002c3b586550c32185466889088ed700ac01e800b0d1f160c27e850509da179c42f88651d561f6c42287f1163e074472645e78ada329a0f8c619131a3082002c7270e221cc43a783c5000a0c0a0a5c5e70781002e015803d061e1dac005850f044e07c440b886510a2211440388291c0e09e41658391076224f43d787b30e4e1c44398874f078a0c0c752800596d612dc01c80051871002e3b5803d00560c3c05b851505f6205c43288510fb609e46788865108a20a47038e1107621ebc3d987270da61cc4351874f15d22dac4f38a4f09b201646c586750fe21a3c0e8820b08a6002c64e814a8ed700f4015871f816e217a187c655051507c639e803c81b7195c4a140b78ca62fea015c02b007a02dc2768d3b108a2c7c43181f110be14143ed871f19d621742a28dbf0ed61fc2015c02b016e07c438f803d1aae0c3c334402b83e202dc38f803d10c6036c42288871aae00aa443c85f10a2155428a87db081a3b6c3f88bed19e616443d3863d0d12098c68386590f891c7e38f803d016e13b469d8845162a07c4431886510be221c42e8e6b0a8a270c497cb311051221e38f84ed016e21ec0f88d868e3f07c405b803d01b61c7c42240db881234ec06d82bf029e0d747218e788e3f218c0f8885f10a2155443280b7007a1c7c2878887100e2174735839117522f7a38fcd79016d06862c281a0816f02dc01e886303e2217c49784ed0a06141450b87db146e311c32486350b22270442e8d4f0a8a0cbc1bb8bed0fe2088c62e871f004201346c44a37807a24bc28287db162a02dc43181f110be211476c8391146e21742a28a130dce1e8c2c88a210c6a290c32587f0946f00f449781f1016e140c50b84ed189a27062d78d28925f00f405b886303e2217c4288d1d0aaa20a4497850f044e201c4e08c470c9223143e28be50c6a070413188290b5e00bc02b82850fe233cc1068a369383205c4318ed91a5924be43181f110be21442aa80b7007a14543ed89c10c92104c31a892f0b222fb43f849c1902e02dc68e88290762218c0f8885f10a2155401e8ed9138238046b149c19db2218c42f88510aaa18243d386890fb634c43f886f38c9618e43798634816f07c4431886510be00f4675885d1cd615146e480b70a0a1f6c5f687f1186e3b7c3e28279151a223a05bc03d03e2217c432886319d621747358545102e21447008df50a1e201c5d482cb0ee61eb44e08993071a170405b824d070e2c1c3124df5807a07c442f886510c633ac42e8e6b1b92151428a87db17da14a43f84dc990c6151440b8845136a3ac43cd4dbf8c962d2e28b8638861f17d41e540db93f20c3c617843501b62d2a50bca17007936ee0de81409b37198c1594d898262368c27d4d8789da308c653402b807a3474287802a910f355c01e850f110e00ae43d874300560be26bec6390c6a0a8c6a74d7b911e216a6bcc1f10a2a0b540f8803d0a2a35ce20683ca9a7710241e54c4d807a140c2768c4d1a530be43a1410b8452105c022810b1bc9347601e81f1142f1d842fa88b38c7219a431a8a171aaa22ca678c515007a332e2008a8a97cb00f4623864919e218d24ddc2cb0d351b9e5f286088a53104c61a41f1807a142428580130a52256c3ed88650dce07c44438e0713761e7c13c87c5151b1ebc1088e1e8dcf00f427e88510a12201c40b82cb0a52256c432850b0fb6004c546865f116a09e43738229082e10d42678deb020a386c0464b0f93c224fc0d446e790521f1410880570dce)) (q (ReplayFast.packedGroup 6 0x15e42c3498d89f6053c27b426b84d6072414d497b872232d42e2445788ae115465a429d8b8628ac14e48af839e15644de46bf8392170a301c4190a1e26322d4c4130a06180a1b4c0050916121c06d82230cc612242308369005e205c414886510a2218c42f83b10aaa1e7c3d787ad0e6224044f3860b0f8a091408785a7857606cc15a4369800a122c24384890446198c2308817105200bc43283b106d23804579436983c216a41b482bb1186169c505468f91860aea29ecab31c41077e002848908c21a3c35a87f110ca218c6b4854103be0a8429e41df8d6a1fc4002848910ca11844318d690a82122c243802f0cbe13f44bd81de8d6b19540f846ab8a0a3052347c7f10d561a3c43146ab90a20014244886508c235a42a0854b05422172347c6550c32308445780050916317226ec03d10c10bf622888e5120225b463c41b1825e056a0cac56d032a2d24459415b82be056c0d8814082ab03ec10689b90d6a326a01ec00508c200f40aa85e51916088c4228817105237dc43182fd10ca13744728901187a31e44da8851058a150427a84fd194e397226ec7ad0f3d0bf66458863093a127c3258c7b005e3134141885f0c6e16442d8885d1c02151458f86e682ab00142308845102e20a41d880db10c605540f7caf310c90556414849d093e192c0178c4d0506217c31b85b1115a055201ec00508c2109434785e5108a205c41487f105fa217c26e8865007a255c3d787ad0f661ed437287310dde1d3c3448b6b1946114c02c86ab10a207bc3ed8c41185a19e412386968d57136461986790d261afc1238b9089bb118424e849f005e067457888450fe237dc43181a90f421e9439387310e9e27545a78453053212cc25a8031071203ec35542fd9052205c42287f1000a11842de80b71bee218c01e890d0c8e2c3c3d087a50f4e298c39387310e9e1a243ed826513aa0f6c259820b03960bf4628836309b92bc631f8a6103e23802347c00508c2205c41487f107621a3c4328af112ad1a3e347885f102e21143f8800508c220a41d88c9d18521f14431863f14c207c44b2885d10a210642a189bb100d1a3e3f88829102e211405b8c2910c507be11380050f2e1a3c097814102b207bc0c98c149537089c54d4cc98f8632764f3877d137130a622883b118522432563cac70f5d25ee32f8509074e25ea645c5831b163802534c5e114d2176a4e2c85d138a217a633c2831aa131766578438989b0a0c60fc6470b5a18da540c231150130762b28e249837142420c8a4498270d6c1d64105882a04142674bfb876633225c7cbcb199d0aa632a82a88987095c2614aa5876636e237ac65d0de90fbe1fd83ee855310241544a178e6e3792261c01b1b390da6261836893bb10f44ee4989893210ca44ec495113905260f181488e7b066460f46538ca2262225fc64f097d0eae2448c82861f08ac6a5429988de02ee07a84b4800b0a64187873d053202ec6c5865300162a9450b8b1310be205c42288291d56381c403885107560e441d88e11059608a43d780050f652c4e2b68bfa942f194c0058a1707570a6405d8aa50756362c5b08e111626205a552c3ab10c922ce2b6819509ed02ee00580bb11662a46114895c8ed7211442f885d0ed6201a459c3ab053222cc32a86570ca621947358817108a1fc4414885f1d56381c42e888f0f5e1eb43d987310dde1d3c5b58ca308a6016421a8093047a090c12381691135285e20c84331ab2285a05dc73d017527061748c8a81770eac4e082991166195432b865316c2219470887af0f6a1cc43448b8715221fa441287bf154a341c12287d5025e089c05d4a9187560a6445986550cae2d844328e110f5e1cc43728a910f8a26e402b8b6b0fd902ee05d81fe970f385441687c91c0a279a4e0c73d053222cc32a83ab1c02195c32989c11cd6223c3d786e51522223c589c7af10521cc41d88e071d492a963f488250f7e08345c34a91901e1f9c4dc87bc938320cc3e787fb16c630744dc499b86ae162245ac7ed0fe61dac3f248b385160a623b5c5431825194e14c865305150eae3b5829886472a444074299875622d414c822305320eac19185f70ec113264868c73171d0c8e1d583231166270414c432385320eac4e086350c7234042d6899a8533218c1d58323001617f414c866119d6132456088651cd63b64422885f10ba364c4034a95825e057c4a1c15b03ba050214cc863108a002c19183ab0c02101456080110992205c22887f110ca3aac3e289430352092c07d82170f4e1f6c3448299025e2a92264c323001617f43238ceb16250eae00583ab099221f633188f8817702ec21a44c990c620a443e800b0646205c2648844927b0ee4338487d80160eac1118c7b10c914d616b84f889930ec4228846d19ea1e7a1d5c8630fe20c8c43e8535075633ac29e43ab8a6a002c32f84c903bf24f43f8801103be21943c28a950dca0eaa0efc12f044e057c0ad81df02812a56134824b0df61e843d7829519e618940e28541183524f620b82290c0514d662386490c6a070429a893d050d14f6432885d10be39ac2a28d708a6b002c3248c470c6a07046be82870a6a13d427b82bf0a7921f643183230016205c76c87f110522c3c0d482c50f4e1a2454a885f1a6221f43ed4a95952a00f261cc56517f713d427b82bf0262363a5f6c4f5057e) (ReplayFast.packedGroup 6 0x11bc22b4043853e010a04fcd310fb5010e021809f07ee2f3a04fc09f0c7e218c0d08743013e191c31f80c30539068606187f1013e192432380110086030c0d086d50016089c3c080290282371a3c0c63d001636440178d4717211b56005822714b60a8c14389371a99010e14f809f0c92191c24c80c30c7e118431688870f02010a2c6cd5f0df61b944dc882880871fc41df84250b1a21343e6883101f626e464e81550dd20ee43a784b517362f0422f80430d621d022c6c58d0daa22922c6c5f90aaa210c3e1858d104d22964128bdf0f8106860d085f8910f027c32486470932030c31f8887053a1d0c68e48879c52218c3f886d510891d0e20689208dab2a3467945f98f922124416858d8d92357a14ec8630fe2217c0d0c7c50fb620a43648d30813f0a7404f81a111490a7624c8bf10c69068604f8a4d03420a7420685fb001618cc1d4c75507950a7606182a305f2027c60480c3093e18cc14381b905b21d0a0d0c09f12b612242d28637053a030c0d081b905b20f2c1e980390822221c3f842d9857e14fa04fcdef013d0a7650d8b32813f027c017849f0c720b6428b41a1916218dc24f8286813f17e4061829d034208fc6d685ad0daa307c0d98a6909fa00a43f883a90b1a027c53a8039110d22d642187c302aa209a443c7c5108a055441443a994d2177c0a783a907a60d4c743429d9a7612246ab41a18052068431b86d5126e0a742fcc411110d0a760d98263053a10342ff81f3079d0a760618a4d10c622d442288290fe21f143c288b883430a7452684110bf630c42fc8b51034117e628a84ed89da0f2a14eca4d053a10342fc81a10bf50a7601485911a8e06d452680c3053a22d652680110ef2161411389d702ae053c450c1f907a5224603487c4853b218c42f87f104961e1442e85450f8a1f6c42287f103a203ec14e45f98a06234a061c891116a2bec061822d190a00bc116864b050622840ee86390572030456840c3918a22d457d864b005e0a0c6238637036a23bc47c851509da0f4c1e580c30bf23742477c2d51ae5231645a864b1a02313401748b58c96127c662477f8caa17ea22dc45b0fcd16a626b85930a5a38ac312436996d2213a09fc7e70fde1fcc26b88b4800b04fc01e8489000908c611488c483bf143c1188d48827f00f409f8485000904fe01e813f03be198c11185a906d11dae3318c968b6721447358c9b1bf90d7e198835e8b071954431445b8fd2267c3dc413f807a04fc0ef8d3506d106be0b081c282e32a3c313413f807a077c1b4803d03be088c33180050916121c230858308b600443bc8817035e21947358d6b10c604fc0b881c51b36098c3b5862a82e32194735885f130e1ec451088ee827f219473585b3027e091412a81710efe07140e182630c561eb44808ac28eff2194735885f115a25120d7c99b0efe06bc0d98e250576043461141af856a0acc08681b5035e308c29c477f851a16e43bf82b29337230c12a83350ade363a450c22d1c39116e22d822f021e105c66c850500251dae3d7873110520ec475243e387c6228427a445d819e0a5a1f1c4f9032e13d2173c231157d00f601e828909320012144c03d000a118414482e708ba36cc1f18cd101b60a221f1c289007a0f8c22ec2e7000a1184144845d0afe1dac43188651db2214442e879f12be26623b5c2891a6a1176173803d000a126c144845d0ed6195c69e825b8c32096c4cd8c5c88bb0b9c00284610512160c65142e7807a001423082891b160b9c6d983e310ca2c843cf43e384462b02173c289007a001424d849708ba233c51d83e3005e0cec3a181bb06ba0b9a22ec45d0512362c0028461108a205c431845114661e6c3d288dd0e9e1e7c5c2445d97720a241118d2909da329c61184ef04ae1172694c03d0512001411184970c020f8c19d87431d920b6c27988c31d0e07fa68ec0110ef133c60df853e99a3205c4228e2910c611444328a05940a1822651c86519463bb2541c22d0cc22a0a61cc14102b92ee627e8c3885130a2405b800508c221943cf832b0f590c365dc88628607006438482ce851321941818289000a11843cf87b50d120c3442f478386420c7c1ac83ac861b21143f88eab0fb6341c3e2428990ca0a2401e84050606001423082290c02217c3cf87b50d121ebc37287f11d561f6c10581d116220a6c02780f106190a264328303007a0a242f3c51515210a26181800508c21e7c40387b114422b2401e84050512126c4b282290cd6180427685e710be16cc7358845072217042e28541038a186c70b825f0f060d7a181c03d060610044904ccf84622572590c7ad120228ce5198862915f1f9c10687bc8ef3141411381b08d232c843f94303908a0c0c002846110ca1fc43cf885f100e1f1407d83910ef10c0e0028461007a10141188abf0286219442287f1102e21443cf885f100e1ebc3d887b305960e443888a210e9e12dc1818b41115e1a42651c7b30e9e211440b885f10c6114460a476b902e380471d88511cd61daa590c847022a2c8425b4c9b8f6228843f88c8b10b92f3e5e783ea9917217c3ed8c298a86279245ac7f5116a1fba60ac9f5100d281e5038ebe972306d40ae49f393e618925a4caad0b4124fe40b884510a2217c4318ed90aaa275449f89b4961f08bc39b4af18c8e298a451c4e710a1161e1d888a28af3))) (q (q (ReplayFast.packedGroup 6 0x375212dcc4f03f50946235846f0762083c2f7878b0f121e5447286ef11321a2462786990d3a1b0404d8239137209443494239848e0a540ba823884a31a64357844f008226520fdccb50d2a091c14a412b848e1a52064c49f093a00bc021800503f6126402184dd04a21db414185b1033a118412d88251d3220c4064812b105903262f5878b0f26249448086ef0e9e28e43048bcb096612d42a08ad90a7209dc06481610485096e0d781fb0932010c26e82510eda1184422828f033a218c2f5806988a21e2c3c48793124a23944aa874f147227545d88b4f096612d41b180688257193c0f0812b0bb617842a0838307c50946021849909ba0cac0fd817f035e1fc412d885f093220a4021849903f6137442285eb0f261d3c23084530f1623941d88791144216c40ce820f032a21441a68ae90a82075c128838906de306212dc04308c2126426e85eb0f1225545d8882883f7010c002886103f60a0c230825b0afe16b432781e10256282c2ed85e10a820e0c2e982090bde218c1bd884487c717ac1bdc78b0f2624043a7860b096e0914595425b835e096c42f885d0bd61e2c480884519be218a12dc1fb1caa191424f825b0c2907ee24c804309ba07ec1954069819601a45ce41fb9ba607ea195c5eb056f0cac3c541fb808600140fd425d993a1eda0fdc861093207ec414423f825e083c2f7878912aa3a94112800d02b507ee42e885f093206bc23085eb0f1225543c9874f0f2228840fd819d047e0bec2f5878912aa1e4451083b1108a1fc475282510712165459185c50fb607140978507044a352a128c3b10bd61e244aa83dd00b62ec4350870f05d908fe1d88bb107ba1fc4422805b08a6201c5a082eb03ae152434f41fb893220a402181d98bd6205c3c583b11d29075e1c882eb137a22e425b41af8086205a0aac1c5035d044e2ca8b22813b146c40d4043813a076402184890c9a2cb2021c09d00860b541284081856e020415940438226355c08981d90086193c04e81d710f610cc21a8a870a2e0cc446185ca8087044c21982bf013a1964089843300860764095823f10f60f4c5de803907c60552089c11305aa0272089c49f093a00bc43d81d9013a044c2bd8a1e822721ec24f809d03ae044c0ec83d304ba193c0f08283057207ec15b425d87a600e404e81d70932010c0ec823f1d0e0556192825d02aa389c6d7878b0f121e4c480876311321aec45487f90a96135c4d78cf30a661fa41bd87b883b3027416a81d885c7216431e41d984a207620aac84b0fee20bc0aa87ca83b307642448433057e07644fc809c83b30b8c0ec8d5685c707643b0425d916a1fba119c22b1579076612e809d03b20b8c24c846116f20f4c207887b07f23a1c19283e30a0e21742f5878912aa22643c5876312022b5c431885f0f8a151455488291d4a179445382330a650fe604e82e312990dee11988a683b3076412ec04310c1076624f849d005e027416a8043013a07643168a4d0bd61e2c24f887b03ae044c0da86330b220f4c74383251ab20b043c08439043e0ae20ecc49f093a00bc04e82d504ba1614021809d0cb2127c1e9887b1d0e044c6ac82c10872010c198802103ee07e40f981d91c7a0ac41fc425d893e09744528ad484bb010c04e8659093e097408b849907a63a1c32c8d5900720bec1df837b02860b0421cc51319990f3620783cc87f319bc31b437b9b5e17cc3c986bb0e7d0a8614185b10c7502e60988b4c813b027405c8cea84371a745e940b98086218405c80430912127c24e821b025622da10dc0b900861264244849f093a118404e851d0c3e201c414884510be00bc3c68391033a17ac12e878b0f221e4c492886312021bbc51087130e9e28e422a8bcb17a612dc3b489ab058a0bfc175869f0b46033406485c10c0e08f205cc09d043608fc19d82a10872150404987f10172218a10dc04310c2086c12ac86b10bd086e30284890086126424f849d08c2027428e83bf0c3e10944d582c50fe2201c414884510be00bc0ce83910f1a17ac3c8879314421c4c3a782ff174a12dc17580f50cfe1d043b7845f0b462eea04ec3f90436194436a8433086a0dec25f88d30b560afc3708b430ad60e942e7809d050a008412a82b691a7194421982bf18ed0dee1fc86d504361944219837b057e15aa10dc04310c21b541fc843319063b1c10d864d057e2d2a10dc85d10c61fc442f87c50496151410d879c918b19bc33441e583ca04b40af488790ba266442843f98daa10cc16083f908691d862b58ddb0a2e18f21fcc8870ec20fc41fc8c0c910f1b5421982bf110d22e607a8cb48dab1b54021812b0912127c24e88b9116f22dc01748b98daa010c0958499091222e416e83d307963a1c210804707c522e636a823f0086126424489ab058a218c428885d141e1fc245bc5ad0c9e07845344887808626aa435c7f10156218a36ac86b0932010c24486d490d7127c0218887058a2b544528e0110d522966578cf915890976322825c910f010c5ab486b9c5221842f5878b0eb237ea42cc635050619ba3c0ce2912021d8c3c08e3514d622dc524478190e221ac5cc8858847f190411f477394ca1fb21abc3570c351b5616e89aa88af213441887e108ae1f32364c0fb0f8517e613284578d92341a14ec8710bf21fd20d0c41105cd030e1c887490ee62dec25b84b9137a) (ReplayFast.packedGroup 6 0x52471e814086a708ac022810915750cf671882c306a60dcc19e40e380ca01e400680e305e60c6c6ee8079045619bc55d8109096119be115804500e6172a071c22b01c601cc08482d3096116de0a4802081c701e41158abb008a0b4c2e540658cb2038c03245338b9e14cc407881d1a4e2042299c5cf0a6620f44178da508c61cb463e45338bd61e2c3c4890112aa14cc2db866f10621554676466f8bd61e4c3a7878912aa1e2c4728c6118fa0ba441f8d5d18f22a1425c4607804a005a071c49f0a1e01e4027822b001a040c55d804501c60ba440b886118c220a2071c0e90b9600e4287850d0a0e013c169831b07060e841ad835301c6181c334c2590c35181e2e786070bd61e2c3c488e512aa1494407862f98fa2042292c5db0a4a0f0a303c81d107a20bc63e8a0d13b9176e1d983b11045173e4258849109a210c6ae8a288a2f0e84266449f80f208ac24f81031576003426ec1f902b5127e03c851709ba127c178802e893f01e426e822b001a07740ae82f3093d145e03c822b001a01140398517063e0bcc032451785a6230c01081e30a2d172e4618be3004117161cc831c8b6f20ec4248c7d105914ce41b884318fa209a03cc5330456106420a840f080601e4006856b0b6e172c32285c506130c24430449990ea207c418884d107e17ac21e84630931172e15a828500c9171632788f08b6f14cc0128403081e105420c804f048a09646f9878b0f1224044aa85b71062213463e883e8b6f357430645a3845600344a1830e8ad7141c54a45338806103c20a8419009e20a440b884510c217ac3c4895516d62192292cd5d087a20fa28bcc390a2700b401481dd02ba24dc15844dd8456003455d8321063e04241ac84b19186375c010449f828200a403241d9836a21444308d1f03b112766ae886289331e2c3c4879311ca25543a789e1192a12cc16289c089130ecc420446b877e00121e2c48f0789115e1db8c6281df18b431780ee889f009429f8acb1b1a00b40148daa87c7314c6e543ab92e21ebc4328e6b111d033600685070361032e06680cb04050dee4308a2d066f009443241b590da39fc43440439a3e135c4e38876804b010c0028024835f08343e5402590c206d40128489127206ba15bc13109ed06d6430802509120adc6f681af835e06d401287f10657227401741b5836a21fc3c586ef051e00942448edd089d0ade42e80250ca21fc415b80250c9a217a17ec52504750ade0da8545167509ae2ad8c5e838b074409c86c7053506be4308025091206bc0da800b038a217c2d684bf0c761fc40d9820f049631bc2ed41c5835e009424481b50c0a16f412a82830c7106d643183ab004906be43080250c8619443268254804b010c00280248277099422b40c99456341a012c861004a032419b898882271fc44038baf0fb5032606488970049032602180c9004a06d40178a5b022618e454485b70c9e0caa089c025036a03240898a88804b010c26e8025112620a402180c9027606bc40b800b038908e65e58de9171d071642282fd10c506be021813b036a0cac52b8043004a04ec19580c9061206563278e9c827720a40128195004a1db401280c902fe06bc00584250fe217ac3c5884507621e244aa825b0f2a1a2444c820f14ca071409d8238838b071442f4239908a1fc476e8851041e239462786ef07622ba410180590cf60a44360809b0471009643088290192002c012826b008606d44d981af0762218c1bd885d108a11441d882b7051607a40a088e0856f17bc4e8878b0f12136c480889912aa18343048bd104b609342a882918d2e1a4c33c83e300b2301a135c8610bd6009402182b6847f0f6c40b41d99c020a444b940259052010c0128e5503b21372089cc7f0b6d009643080251ba6217a012c85d008603240058829102e21142f5878b11ca1e54344878912aa22643c88a2107621fc40898edd041e096c10080250b2e07241358139189e3a542e284b10fb60d3411f880688bf073c2a485c28873170c2e08c51196907362a481cd0b850f8e34e867100b20db2171c0fb0f7509461658978836b010c00288610192094402183e3019206d42d8825105c506d612880c9036a12fc21c444f84962d6221cc043065506d642f804304a2032446282e3036a00b40148d470016205c4318ed907b628a43d08851124a23842f7828b84261f6a128c0c9051633ac2f58251019219a432284390f1222643f8820f0406013c70988da887319a43228edc87f309943f642519052218402180c904a2205c1fc800b08710bf617e89728873211443182fd0f1637ca1fcc0c9008609441f1804304a20c221f1c4bf06550f6e422885f10c6337c42e425b88de316a128c0c90516094412d8e550fe1096e0d780c90516094412d876d0fe1096e1d883d500860dec26e425184a20f6c12d885e87b715b47458dca84b7010c1ea81af09ba211442e83b1033a17ac089c78911321e44510878b041e099453282030e66016402d84db0cea1b3c445813d0712044a128c85f084a067402183d5035e032400584dd108a07161d885eb0f1225543ca868911321e44510878b11ca2144574820f04ca26e453282030f8a04d402d805904a20f6c12d838905d60dbc59185c5100e1f6c0e2800d044a057212dc25b11150dee2f58e950f150d361c6897a8517190414542779ab2)) (q (ReplayFast.packedGroup 6 0x1c243b38cfb11ca0ecc1e0834f0e420b2c2b1804100661ccc2918aa484332c6c3d941e588120f3a0f1c167047504ae124812a822b04543f941df8fda26e43e041dd8f5a1ecc3da89010e9e1a246828609096a12e414d834b1a2e119c23884730d2634343eb41d996c600940dbc1b70bb6203a0dfc26f0fd506de2ed8a7a836b092c307419b8cbe293a0a6c50b11c5052623389f481d71bdc46e86fb0dca1e7c45f8b10811b0fb466083e681033764598808101070fdc5ff408180c203ac15e8db080f3155c6874065902a20dc21e88428087136c399402d93ca1ea444740179a8a33c2006c23300f208ac0068081002e0c44185802d0962008404181491b76172a016c25906ae0b0a00bc2330456003400b81e303ba008426e80650456003454b81030299005e040808d04b208cc03c8403081e105420c8065045600340ae830f024204bc0cd8a9703ca040c01681bf036e1e5c6cc801715be186c428854110be010c0da419b845600340ae808104b201e404185130281023612c822b03d21872040c0650456023401c8a9701e200342b58079081e106420184150102143430385cf033617ac3c9874f03b2207c418883f087a25aa0eccd5d096a2bfc41c8463145220b20cdc5cf10de207441e887510ae20bc2aa8da508c62dfc549408180ca08ac0468039152e040c11984b1001a02040ae81dd029b0b4c0a6802e81030194115808d00722a5c0818233096200341698081126e053617885c4810301e420c841500ca08ac0468039152e040c2d1814d033600b411984b1001a103c20182b303ca199c0df879701020e8c2ee82c10a8210cc43084991aba25d2016c079080610540f2802d037e06f4071863c8337023401c85a3029a01941158a97046612c4006856b00f2103c20c8415055607940df8a0b06110236115800d0ad601e42078403082a023417482f504661434040408d811a03c403c840f0832100c20a800d0336009413b81d903d2173c24c81df154e207441e8219105d09de28685cf03be207441e882f1b4a0866231858683bf17ac3c5878911ca2554292880f192a20420ecc1df03c9066e201840f082a10640ec408d80f2100c2078415083208ac006808d05d20c2c183856b033607a40ec864f14b207920cdc19b004a076640b8861105221142f583b10f161e24472895507862ec42288e0a811b08cc10c808d005a01e4201840f082a1064115800d0ad60762119c065045601140848a96843308ac006856b005201e4201840f082a10640ecc1d903ca07a417a41e58456003461c41d98a1a181c0cd408d80f2106404681d90c0e00bc0efc065001a08ac04481dd0a2607f418741d980f2100c207841508320764283850d03350766006822b00f2100c20784150832020454a819a810308ac00681e501020082046c00d045601e4201840f082a1064041856b096202340cd850d0101066e2e7819b0bd61e2c0ec88e50a4a2b9a046c4150806038c20c800d0c0e020413b8432810300341d182d3063901e6032822b001a02344c28353046600e402480f100f202040ef82a7065e086401282890c0e0c7a10cc219063f335418f878306b20794010432f80ca0034115808d010208cc153807901e2012401c8985058210cc19782198a1e0862197c065001a08ac046898506a6012403c8081054e00e466a815b152a04b401083a305eb24fc41442a785e60fa20efc08100ca25bc040835303be0a9c0f1832f00410a9e032800d130a08ac0468049004a0a243038353061e04b41788ddf0041077e0168065046608ac00681df0a1e2a741578c3883bf01e4032823301e20034115808d009200e44c28219054e2a540ef42a7801a0e7417883208433141c28681df8a66173c0cd85eb0f161e240ec88e512aa1494407881107b232520cdc81d107a20bc6d2852508c61a02040c065001a08ac04680490072020456e837d06ea143c303831b058a066a0ecc78b0f2623943a78525096a357440f419b90c2205c4bc83b3107102060328233020600344c280e305e600340328233020626141f680e280f301941198103001a0d4c4c282590102066c03c8021025a078c187850f05ea181c69184a683370bcc17880e3894a00942544081801a08ac032808d00920d4c12c82330206261407182f1005e077400b80811b0a06f44bf4017804a0a246ca8017025a056a040c065001a08ac046804906a608cc08182f1005e07741798259130a02041418937054e2b7c51a81df02ae2ac409081d881030194006822b011a07e4006822b00ca023402482f3130a08cc08182f1005e077412c80810cae191456f82c1061e055c28381bf036e14fc0da8851102e176c658886081c700341158065011a01241a98259130a0fa403c8021025a05240f1830f028206dc005850d033600340a081bf036e00b46cc8c1313fa00e418785070a1e205c4d685db12f2369203cc2d3063e0c6c28683991826186a032c06500be0bcc6cb8079093e143c303806506a6038c1798d2304b2017c00682f5005e129c0ee865d04310bd6016837502820c6c0a482d30041038e071833d00ca017c03c8353001a0bd414681bd02920084169833317e90bd6141802f05ea0dca19ec0e3093e141c286858506790dce25083e6867b01e41a980650cb2127c28786070a0e0034179833d06360b4c4618021025a) (ReplayFast.packedGroup 6 0x2dc447c413b853a20a4572878304ba1fc409d87850557074415547838fda1f0464e88248cc71f7c3d044f38c9218e431b85b10925122640f88110f7a1f9c47f8812861b1c9c3d0830c83cb11dc13787e8813f308c2b7809f0096079411188c303fe13cc1e941e5813e0a24611856d0aca21940f2866b0eaa0a7c153c85f10721f6c3e287f1108a07443c1409f8ada0a242b28541054e1224282809e891312243358755121e17f2244c09f044e04bc0d88417157d0a9e2b688630ade230c111856d051215c461185650a82122428284ef03fe00e405f81ed0cc612741534489844617f4331849d0c121e6c46e8865164e1e7a153c6090f421c9c4898489054d244e24e86090f3623743d087270f3e191442c83c2921f088c04fc863013e239e6f38816813f18243d387f10d12027c42f48d18576234415a48e196c23844469c7af0fbf1b94361c38710510a2601286c30fbe234c14448db84c60ad23efc7df004a15b4361854111a633ac2308df30f161e2448088dd0c121e7c183884e8fbf15b443146c391a61b0c2b685651846239c46d886f04261f7c10782150fea163c3e448db91b61b0c012856d1846029440b886310ca20a46f9878b0f12240446e836311c1239e46d8817105215942b68c23014a0094361885f10c221942f7878b0f12237448083b11232218c470c27b04d62f2c34f8b0714e1236e19d8ece91a70cec16e806a8d87308c00281e5809607921b1c3b1123103f65d884b5096603f41b18af50d8523460d98dc080d31e2403488dd0a6523163318aa28f0f09843c34525903620ec43888490882239411985248b0b095c15844ed8c0213b40024437829e14521d7c0f9096d0cde1fb814c829f00142d48585066e143c0a780250b5234ec422892f06bf38a44328e6b100e270c42f4337844e00942d4800511a223143a1829f002216140ad812d066e0f4c43d802106620d7c56483af1dc610da19bc845058a20a47148337158e2712468c00508121802462c3f716661804116866a914b2df427545a98b5200122fbc4611a3516a62fb83d3114a186c2d4804b121116a605b85f7149a229430d83d31d0e15041928657004a2d84428886510be16a442e48a58bee07dc1e945f7949a3b941e785f7114a0b946108ee50c3613cc0ff48a595aa02dc15f8ba1114a10ca45fc7b311731d3c1ce48b789fa291245ac48f0c6922c633188449153119c1bbc43d06f90446088837709951ed608880df099d044626787b50221226e2508d7e912f280463646cf9086211c2a18848865314146678779044e1b3a193c329064d0aa620482a90bfd224e230895a90ef1c9c4f1885090eb10f4422486b88ee20a2322c6451021216659f8838900320041d987fc90af09e4410483794be0f0209cc1390fb5208e3ee87690f8d03b631b80ed0c69207601780e30b5a22c2406c0ed0c6d122624488208ff3273441c46d98db220a23e5cbf9106d1ed600e8d768f53043c33282ba8af313fc2bc479783c20a0c15c44d5821e105426a478384d2273458b8bc88d0f1a1c5184781844a321a3bec0250cda07c23b7c15113bd086610c8956826f04dc33a476980ae08444f3877d16211d9e31f8b5086af0d5c61142e385c61f923b0c4f505b6008212ec7d10fae118c12e475781da038a3aac50513ad1d06673826112120f7a249c4931b511cfe31f872d8c7218dc6ed870f8702038a189c657120d06c628281b1157e13e418980108dcf02fc0f6c2b5057606cc0f646e19402277a36acbe90c1104f626c813c8b6b10041f5450b8eaa2cc219ec1d11486150419e43738a1614142fa822714c2214470083d5081200140db84170bea1b542da83df1a4618642a08a7718420dcc613835b185e118440b82cb09ca1d5c4aa89e68b6b205c70083d5036e12bc12c8e0107aa06dc43287f10b6a1f1236ac3d5036e1b5440046d988ee20e236ac7bb0e4a1ccc23b86e3101a26e469187e48d9f29fc008437d90be201c1be88508d8f202c4f1885484371d3c60a41a588122dda0bbc4730435035613d891f17ba08f411d80d502ee06944454681876631ac681803f0076226a33fc44117d22a4a33dc0dd018919be27b84f50262243a0cbc1970265191623388128c3b200c233880c8b1f007400d8257008a2fdc2c7460f842a1f3a2edc0ed14a1173e32b88f88b8b1b0c08045a3906220cc4168beb1045161e23b883e870f1fc44dc87c480a717042e18387153e378c029888a8a3f1e2446e878b0e42147a2b5c8dd11321e7c1eb8b108ac732044688c888aaf1fec01287ea819b089406645238a4610a2299c623035a189a115c22b122513762828c7a834b1b6433a8099034912c61c884410dcd12a644e864918ce00bc2498d52894b3204414449f904e33243f74499854618dc1c08638881f088c47343e9922a1d1a187c8650f8a20a440b830f10890e8e1ae83ca873b1f1442f8845139e201a1cccadd0f050df64fa894913c50dce3e189bb0f790d66484835789de321a1a9c64b18ce3554663802e86971554549433d9a722d6c475432f900a150c404431f9532205218ec8e516b90c3e02b895916d50c2e23189ee861317fc300850b0cd50c1e410845110f10bd62a48bcc85e32fec31142ab9b3e2b6a153c3c3104109de16e83d28467240447283b318da18241e0818501660d3c33e80190d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x21145498441127d049e42f885d0a0638a44318e6b0a1e165c43288510fb600940808839108a0d2c3d087a30f4e1d6c510868919ca049c1298edb081a100420c8817105224e43e242538fb61fc410581d11486268456c80f904a633a21b4c84f06d2223a237c8bd06590fbe1fb83fd007a35721e2c46308da155a0e9c3910f461e94510874f0b82171c0be81a30cee074c5d286dd08de244a1c3c59908f624b2173c2dd09f503561fe80d505ce35bc1f6849100c10b9e15e8b3082170af41e540d587fa335c1fe89650caa231442f810101aa0b9c085800510ca218c17e807b070e04c40108333078a16443f8853b0fb6092c0b08ea8878b218c44787ad1202078a1c3c85f118a0ff44b2865501aa0014080886305fa01ec27d82bf11060af40dd8d6f091a16e217ec86511ce08c67558e6b115a258206ac10110ca0ff44b28655102e0014462885f0fe2201c1348583049608c4428883903c6239c165855509b21e6c50388a511ba1bb406a423190a2239c6ad413798e634c2080c64912860402088c48f099d04060808c35046204045d485030c92232408884f300f60a8c71284930f69044611881011752140c32488c905fa123c09b8ddb02210bf63248101046217fc1048ba90a0a2324414885f0fe21f6c0e8874110c61fc41c3892715b508c632481010bfe089c5d48231186a0bf41e283ee882f070473143ef804a145441c88290fe21f141db89b90dc632744498e9485fb19240808c35175217fc1138c9904620fbc428820905fa009441c8829070e218c1db86e314c23a521f7c64907dd0bf676e87f110520bf442f836d8aaa33ca17ec24b0f421e9c372868910be0a540e888a70f6d078e41c814b902e360c3f841378c760a8c3da410187fa20a409b826307fa105c324814b02021b8c0f18907070d078e3ed8cb704221f12080c6ef02960ff409b82630c3e10240ec8413082e192440388170f8a1ccc17e885d09b604043aa87da8203015c01288390956001c10888a70dd21aec352807100de324c1b680ad0076078c33a87410d8a218c125810085fb052c09b84170c9201ec2548e25070e1fc424986e512b61bec42f82fd0fb62c64698886285fb19243aa414b90a20ff42048413082e192430880b70c3e07640128807102e239c165814b05fa3804397895b08c23a8a308c3fd026e098c30f840903b2104c20b8649004a201c40b87c50596015c17e86e30e5e0e1c1018ea30422118447c87db0de60dcc7008e290d350bf640b88e51d2a378453088e6826f1c9417e84f30c3e0ff420481d90826105c01281370e5e2394480885d0a8a184209bc4f310ba0bf43928545026e2404472861f07fa10240ec8413082e0094308c73309b6201c3028839102e1f144738681049a184209bc4170f8a13cc42e86e30eba1adc3248409082e187c1fe81d917ce1c940128605102e239c75180571346152c42887550fb6001c108806f114e0814603803b026e302a3aec413100d1c965f384f30c3e0ff420481d9082e192443187c50c72118439286b51c010bf617e885e8a970b2c2a58de10eba1eaa2ddc24d0aa6184217ec4f310ba0ff4204841717ce009405b88e710c613cc30f81d90b761fc412583871dba1b8c48086ef0e660bf430845bb8812205c01288390826201c05b88631a6a38044288ef1115511e6005883888bb11846d84055876e11e402a83dc86ff0dfc2dd427384e611724b8c3f7147525be5d9878a8bc719940f483a70bc525ae249863492bb193c67149599d9625364f889689293111c1194945892618ea3abc47d1a2108ae087866504550de61bc87569287105c4b2491788fe245a4a0c5031281232627e88c8927f2804518493988c6111c582834a925f10443004915853e0012487c371121d244e1c889bf0b8e33bc487c1a30d3915662ac812716a921c62f7878b120211645c688ec8faf0a0431243c984e629c2138c59b04e21892067c473019e12d2059c0b3079108ce472823318d51e3e24986388f0714c42cb859511191cfe26d852e8cf3194426a41e38cf219d43508de303c5198e428880710c6205c69088448c5f18fc31b45b1963e21120e2c20b038916be05b873e886f10dc3034585804a20e2227cd8b0b5102ee21e80ba86af0ecc22282c712cd0d1e10f8584861b0ecc222834712cd0c2e23c805b169d0aae41f884d08c620c210dc21b0f4907d622081b1876e0c2a0d2cce1102d04ee3d3868901831f6c61687f0813f1fac1d987e6810f26fc4f287e480f70a242b68541013e01ec2548231078a0694331886311ce182203dc09f0ae2308c06082270ef204bc0d88abf0eaa1414194808700f602140ff84f9017a0afc22780ef8b6216bc077802e8183308c06080c3809609da060c09f0512308c2b685650a8204ec42f82291712004c155835718f620a424e8013008a03040fa80f110c61fc43048901108a030c40341f5818a37ac04440c1861a011424e8245018207d4431860b011213e43d0804f058a1cc46f0862f10890d5e1558229184601141ab80c1142e02242fa878e855708a46118045080a257404880c106ad04ee2b68289013e15942a0813b06a60a7412e87f1053a1e0c15588628f0b099447f47838fc21f643eb826511fe1eda14ec7850f7208443e8425d90e221243e487f51d2e23fc41d413b8c3e076409d864b1db6) (q (ReplayFast.packedGroup 6 0x18245e5824f0ab613341e884cf9022118c40944c387421e4c3a7878912aa1e2c480849d036e03f43048bcb049e156c26184cd901e0f4600c870907a1130e1ee855b00322bac38483d110250e863c58901093a183415580fd8f261d3c3c489550f161c8424e81b7107e20c440f80fd1099064e0068221021e105432885290326230c1d08678832707b44688193056a38f424984ce87a323941e08c3d069e0b3a1cdc259172e2e5426141738b4e05cc43285ed0f12237473b43038cb618620cec53314722e7a07ecba304b603f20b9c1730cba13520b9c41507a205cc08785a705f632f42f6878911ba1e2c48085a3033a0c0c42b8c8110210c0e44c88dd06c629cc3cf827f08ee161c34e823910750676480884110f22084439844718da09ac4768bcb1112093c1814173821e180420a819d0b4e12ac28b8173005e0e6c2664173818e17b43c4878b11322374377842504422194588827f04f235040b9888e833b18042d3810f082a145c2558865044206742f68789113223743c586ef084a2c446a08279111e035c0b9c04f123e31940458699004e15ac02286c10db61a2c010811f02e62dcc068c23b048602a4068460188c2169c2fecb3710c9135612c800d0442043c26a42c9888e0ecc2aa86d50c121e6c46e870313b60b22294c651021e14a44c145b9929225ca26acbef09a9169e10985b889ab185c0c9c2bb032607b21e8c04907a104160878221099e041426a848d074200bc46185a68b7300343ed45b1897e00ba0afc6370c6a389448e41058922041203fc12f043e07a4280815f02b216c45fb85351b76004403f87448b6314040978257117508d621582350c4d16561a582fc8b0f161c41841bf800a06fa088c651022114d6283812f0a69164e16a83ca8b070d5470b43d185aa0f422abcc71096914ee11087a886571944633853a8543123c32882a1065514ee32884f3113a227a195c6511aaa0caa294c7970925042e24783f302160f9a279c637050625aa254c5a50a711176220884488b7084c3f143898712119425943e39742038c21943c78bd61dd42e340bb88d202ea153c4d90d1508c61f1898c83bb08c443282a70cd6001424e83c713f6218c3f88817108a2c9c3e2829d1d7e09bc07d81dc878f00141538adf093a08c410d886510c629544af879e837b1fa40de845a837f188c0df862485fb1f2c3e1899f104d0a9e10d8865000a205c153885f05fa188c3d6890108ba218a17ec8170b26218c42c8de7107221442aa82fd078d0a9e42f821b102e219411887f1000a12ac17d88631bce1f6c41c885108fa11ec2aa83c70f421e8c3cd872714421c0c4f28a430b361a74445871b07260b341a08aa510b20a9a118c5290461117642883c78aaa379c30442318436219400280db102e127459382310a3a218c42f8851000a155442c88390c120bf636a879b0e060b2621585550c121e6c46e87a10e4e188c31385330b32034c4458717054e0d0c19642a793260f1c0198b6c8463219410d800501b62c9c714849d140a218a10dc8650a06086c0da82a71712088c56080050ed62b7c24e81b710c63bb43d787ad0e6224045c38a131d4106d600281b483cb1f243fa89b9105906d643282a70436218c0f281b5088e08c442f41b590c606d441d41e590c60bf440d41bf83ca06fa153c07b0a060b5c27a42538a0623da10dc503043622cc2d4421b9712140c2e786b503a70a9c43241bd88ee1faa0dac00505f906ce1138abe818339ac43281b310c6030431f89631cd6217c43281b30182218c31f85fb0b2218bc1318a4708c217f40768101108a1f142e787f1044e12643ed80e31a0e100445c86fe836739ac43280c1024e1fc473588650202211401281b310ba20e40de87c5036a06c441441bd90be21742a28e6b10ca009441c8101036621140608229152224bc300882919da1064231821a836b1fc4735885f10ca00942a28101036606f43ed81b5026e217a0dec85f0f8a151442f8e6b10ca00941138a7f04a6201a0d9cbb51089049e1118c7a818339ac093859110ca040431f8a470c5e03b406080e30546049c691886481830304093832910ca16443178a47123a0a0c3f8863f04c61184080885f108a16c43ed89fb0f8a03ec0e98d068183219409385910c5e291c48e82830fe218fc4fd8865024e16443178a47123a0a0c31f8461020216a40d9850f0182185439e86188183205c30c824510be20e442287c5018210f407d87008367049c2c888650c5e291c48e81b3037a118408080110a2a020411381570242205c40388511c02231c45c875e858f10f436341d39b9a1bfa093c1271cd6218c42f880703a61414432802502020b24422839110ba1f6c41c87f10a8a16542cb844103a21a1c16382f5853e1f12164c1d30a0a049c42f880710c639ac432885d0fb620e408085950b2e21142d88441058e2bec3e2800714261e843d287110e9e0c044ef84b305d2117441442c7907211042a28859102e33b43d087a30f4a28fc3938a210e9e0b1c63582f513ea12e423480ad0d3d074e093885f10c639ac7148515086e050c254822d051e3804403886510a220e408088450cc611041a589930d0628f416481d314a512a67358863100e38a41298e0110ca214441c87c5020221143318a9308821e944c9874f058a277c597882884a7219441c87f10202) (ReplayFast.packedGroup 6 0x5cc187437586ea2112187c80513ea32ea0b9c9e3100d04e630987ac805721144328451077e001441c84670056211409c81730a12233a0b9c865077e001441c8467043605ca09cc3bf000a180c29a850f108a219441c8139150608b44fb830f06eb21941b8c4670f3d0c3e1df87af0f5a1cc44808595170d04e642288651072119c301850f11c6100418787b902721fa2187c3bf061d00f601e8838868f001441c4343849e2c1a154c223000a20e402681ff11a204c4078824110ca0aa4141828500c2373a154c63718ae0aca120c467142a1e7a026c04d00361b9a0d8c01104821de40d84241841a099447f8374836306c440341cd80a222320d8c43d146221dc3a540bf883a217c05f82270bfe18fc18740bf84ca10f405f87bf0ffe1f545188119978e341a05fc43d03621f12029c0bf023100b6431865506860d1c1b883750552201c080865514c202dc0608865051e0d1c01685ff07fa06fc3d786e5051e1b0a016c10110ca082405b865514c2030444787af0f6228843d687210dde09a44f982270b5220e41a383790d46047c02987c70f7a1edc01681cd071a0902029c65514c221740808865041202dc32a8a610182223c3d786e5136e01442d488390f5a0de435184db0cea1ec451087210dde014c22f838d0482205a1bcc5a910b10dd638f886286e70edc414437190c60d0c3f883710dea21421b8c44f107232842ea8c3510fa30dc1118259036e137c1b887ff16a612bc4074371820202dc0608865068e11dc1b9882309ae09e46b642418a8204044328b010482149c0b38431085e11f423d84490d3d090632a8b1d04810d1e32a89428687218c199c413081e040432a84130efe143c2818865016e29845b085b2864f1ec442e87f11442322c428431b8cbe3262178c72f0e6223943d782f107850abe4a68b10855b103453e428980f613da118c2890461065e236846302a7161443241419c122114012883901cb118c4144087810e26fc3e94073841e1fd2023c57f1b162bdc650876d04b219a42b688950aea012c039839b0f0208846ec8109008e37ac1e98089057e054c1a38e5101ca0f8c051407380961444008807307a60af415f8197079e087c21082ad055e057400b8140855b03142898c0d159639841f84073809607fc1e983cf04120ab415e8421018a01cc6068aa0860732e442442f78aaa074463a41998b32222a038c2c100e102162828227025e06cc3bc8011010a07fc35584f903320b6c03d858a836b0ca405b8bad03690b8631b83790a6d01c617b8ec880df01bc038869d015a171216bc90f0d250b4e0b38165064d0b4611684dc8593217c422883910ba11042318545047d0b0e70f86fa83b7218c42287c50fb638b43f84083868611bc0ed406d91822cc401c806d01050ac6125875084b71ddc4df40ed8a861fba071c1010b5e18fc05b80e31a9e03b2112c2251bad08fe1c88685137d08ce12c8c4481c7038c0178e570c71081602482768343068411687391a3907d63e281f5107101f6025807d0041077e5f284fa808f011c06241db86860b420e1c5530aa21a4a0cec84b105e37e423180251079064e07c80f516e904e602b813918f9063e3a5819c8313077c412417995ee380209cc731027105ce42f82c910a104e63d7879e826708443ed41058fda0f143f440fd93ea217a057c415199901ce2fe8860802b005403983d50b4e019c057865102f102be201810480e719642d380fd027201cc122849d1cb501ce00a82f300e501d6327879680e7088405781ff00e6005420183ed00ea0b4c6ee831a815f01cc00f80fd002a19642d3800d02660b8417982c30af20ccc2f6878b120208fa03bc64f113616c2039c233002a100c1f681730466005409c807300ee100c006822100be129c56e8375070201d418c81ff031208840ff8139002a063c6d185dd015d05ce0b9801480ef08840b9891d0506064c084802103b60acc32782f308060fb403b83988327247414184a10806003411082b50562193c0ed83ad0042011404581ff07ca0c640c4c2d7026501ce00a85a704b6064c0b981090042088448e81db05060acc31685ed0f12226417981db0442100c03983ed0312013c0e18135040901ce03981fe84b704e407e80150806169c2f6878911ba2a2c110846104b6247425182830562076c01080450146031212dc25b0606098c5814303856a175c158425b8bd2219433388db0c4d08ce1798014832700541ea85a700ce05e62f6878b0f12237444c8865111e1e7c13c802701ae0dc401bc00100b9009e377888f0f3e09e4588827f01ae0dc402e8027006e00d436d873314f2090c0bc8b7280e701cc1f6417388062a2a09cc01508062a2c23085a7004a17f207ec0fd002a100c00685e9151615fc1cd837a81fb096418180151a4602be2018a8b05e60fb402f84a7159a0eaa00ac1731a46169c0b98659004a00341108067051e0bec0c9849d0bde0f441d080fd04c60a0c142802f06c216f42f787930e9e1e244aa8899036e0bec1008203108a20a412d805902721a7438d8233002a02bc2ab42338d3a1aa42f787930e9e2e7402084b5132a133a07ec28f00ce00941d082450c9e16f43c9874f0f16127415a82b301e2040c0f0802f0b5618ec23080fd096a204c119883487a317bc3c58025051e14943c58901093a06dc1d084c30556))) (q (q (ReplayFast.packedGroup 6 0x205c00cc019020221941df802b1dbe30dc0028839036e01043d08731105211dc7514041877e00ac00c8005107230dc6368829077e00640158c37000a06dc41c81011dbe219423b80410e623a8a026c04d03fd00ae1df8347010a034c3d0872710a200ac1d98447106d034e22380d3010a295206ec031040502163f880d310be0efc00288390c0a00ac06980851b06092c09d40d3877e00640808865000a20e41d9844701ba232469a84fd07fa33d406940dd877e00640028839088e0ecc32f89430056040443280dd186e058c0b9873b0f421ebc636886b0469037606e801902020ff41df80051072197c4a1802b0321037600c810110ca0efc00288390cbe037409c839f005e031c1c18125024e338448085ff04122d845b24127877e001441c84470766049c3d68901187a394a093c01902022d84432891f111e006432f8a63024e068c0d387db05621fc2093cef10a3a16f42d04125803204041df80051072197c4a1802b10ca058c0b981bd0f5e1b6429940dd8272066c00c81010cbe0efc0028839088e250c531802b10ca037409381630a8204920cdc0190202197c2fd83bf000a20e44a1802b10ca16442e680dd037e058c0b987ae81bb066c24884d301ba0faa0cdc981005d04e600c865f077e001441c84470202219401481390b222ad4443879b11ba188c659846110520ff40cd85cd099504e61df8019000a20e432f8943005604044328139044628ec61b81e103ba177c2a0816283bb13141d2868e827300a400c865f128607741fe813908c201841f54139803204044328ebf077e001441c84470271077601580190cbe250c1df8005020220e40c8c8650322058a0dec019020200ac32f83bf000a20e4223894310ca05cc3d087af18da06fc0c281dd0abe201c1658de10e461ca44aa8713037a0bfc682875706de1a7a0c8c0190202197c1df80051072250c43281730f5e06420eec7cb1de906464148eab190105ce41c84470766006408088650e4e1cc41e082fd09c21a8a0b1c447076633843d087270e620f0452f82fc824f201c428854b10b9049629c8d750bbd040e017839f091a288a069c6d91d7d010622383b300320404432873b0f421ebc0698608805700642098101077e181418d892103b900661ba885f02062114228804100320ca40158a3710a100ae402845114810066081802b024a0d4c020801908c221141ba80251072049c187851515220a743c2822e824f01ec0b9812707e20f9c20285f500c2176c31c412785820af40ef412590ba0dd40608041108a00ac01288390a8a12c440340fd84161f6a020c01908c2332c0814019908a040c1ba802b004a20e41d98451077e058c0338c0f024e27d42598389071e03f4676867f0f421e8c3cd875b0e4e1d9438183c3078210ac5d18099012e010400c86a90d5e30cc338867d024a139a07ec84508a212cc1c789f5045200ac0818c0f004a20e42aa855d03221f946c180fd08a61ab20c8c73710a1058e422810306ea00ac0128839077e11440b1864b06a63b6c0608401100e0d1411f82450a823bc435582a882c721141ba802b004a20e41d98451024e27d42598389071e06443d087a30f361c9c3b28703078210a42158ba30132025c00c855503c6030428e832d02c61c620f1c3b308a21e6c381842b013210a43d0872707822e8c0f18c2b0d26136438a8af90659078e1d984510f361c0c214824d02c61c6419689911421058e22886b101fa1fc200cc2cf15fa1c1438487150d3a0064196859702c6157439f4191805600941df81e2824f0ecc3a587490e4e240439083c10c123b4452a8429058a150419281de8207049c0818378824f049c08188450056009441c837502820ecc228822908321cdc52a88290f421e9439387310e9e0e32093c103108a00ac012883906ea050442f88070fe2092c1a24103908a00ac012883906ea05042288edb073210641be882900563b6c1cc8419024e00941ba85050206030416488068207192c379807b05c21c3c319810303210e660158edb024e2114012883906ea217c1df841d0a0620a43e2893910a10e3663e83c3096a013c01c80f101150dd6015864706ea24a4284812718360de61bc884486f7191c24c880d10390de622887df0f4206a21bac02b0c8e0efc1ba8379116e13f469b437980560dd40a0802510720ecc422845110a2201c4f1854b0e46217438185a508520c9467e885108a2201c4cb89e286eb00ac5788647004a20e442289fb06f20d4c2d2829d0c6e098c1ba87c486f300ac01288390766211422883791c023bc46b143798056191c4fd8af1004a20e44228d35053a1f1476e837591fe1fc21b5c7b70f0a1f42117c4510f7628dc3e14191845e0ae415a819118ad0d16228889713e90c3e22887f50fde28dc3f2417380f62fb414440fd87661e843cd87a50e4e1c0c3a783c3085627b42298033008100ae1df8347108a114443283750f5a2404304846707661c8421483450c1a061421580a90f661d3c01584df02e60c3c00c870901fa0b3a187c3750f5e1c9c42283b31c1d05ce1ba87af0e4e1eb41d9802b108a11441e084fd08a224044b640d3830a10ac0548429068a189c311853301a60dac34f402b805611ac41c884510ca119c1d9845106ea1ebc3d687b30e4e2404390874f0c12221c306842908560d1428e80a9030a) (ReplayFast.packedGroup 6 0x4043f887db100e217c07587c480c7218c08080251072110400581410eaa2bc4031407b801602840a08053009e219403d8a630fe222fc75f40a180a6013c47d8b33044e00b428a87f1046204dc41c40538102014c045c8650016050402788d31d7d01ee005814110ca013c0ed405380a6022c1fb807a811707e41e7407b8c8e009441c804f0bea022c03d8bec8117218c005814102021104031405390c6040401288390882191c027800b00a60fdc2fa81410512018e52a87a50e9e0b8c42f40538c8e0094027800b079e014c025808100c6028407783a8809f0a7c02782c9016e042a027c1010016219414f80051072119c045829f102e0404432804f17120a7c00280b710be20e42338ebf0f661d3c21e8c14809f2194080804f122a180c41c846704ba02dc14f820a842f085c41c425d8452002c43183090032104440b408b8116218a10bc10110ca119c105c377102d022e24e80191ace1f9a027c20b10ca002c0278863003205043cf87ad12020a7c00287e7093a2432027cb61041621940058229020202dc14f885f1c2200143d787b310722b7c393874f102e20a421e89f50ac6275425a8807009e00e407884190115082e432800b0452040454889fb080a00b43358515053e001441c84670f3e1eb4390820b112a205c21e83b308520c94764853707022a2a105c01b008a1e1a0a4c5a9063e0cbc41c843d0291074629782d30a5904de431810108820a74005825d06d604dc48641b390c600640058e930911054e43180190202002c432866b0bf62ccc1f787e709921ef2089c4b7096a10f428d410180162112075c5bd1a36034c42840d5900e002c016885f0fb621143f88edd01aa2194069851510a203ac37c86fd120228841b681131522218c2c887c50bee291a075c1d117922a443e240d58fb61fc41058edd005a217c0e8800b108a03545e487c50272179a06ac6f701d6237400287f8805b02dc4318019102e02dc431800b053e1fc442287db0f8a085c016806d8f0a054a016c0fb042e2f5437d86b900d9002e19e810110ca1024016865f0bf617fc104822916c20d4c65b86e50f5e1e7c230800b0db100b6161802d0e860354414402d881200b41e78ee51a7500b6016810110ca102416181b30fe220e41348c810f5a240442f836d10a10b0e17a87f10fb6217c14f83d5005a092c080886504d20a741618c2c85eb217c17a82f706de1f5217bc10110ca0a7c14e802d0fe2092c61680eb10510bd617b87f10fb6085c17a42f7805a04044328bad0fe2217c12582690fb60bdc428436f81aa0d4e32f835311f505ce31f817286a707cc46043478202256c32385a506f618dc1fb891d03720b641e541f583ea20a21a2c0b705910cf6015802c865b1fa422b87b885c712cc25a839105c5096e2a1825a86531f9c21e87ec864f220c1e5417182e2219218dc74f073a1fc2187c863016e219406083271dd90bf64808a9310890b861bb8844859300ac43142b1887a205a154c5970d7d0a4e1348cbf05261a540ba823a806f247c01b8026850b09a4474892312ad064e1258903123500d6132878b0f121e5437788990d1226dc11d823d052e0a540ba80350325034665280d0850711542a88a0284db154c126879c80ef193c03b891d0b5a330a03bc64f198a01da0aac4fb03fa0f4a09ac5ed0f2a1a243c488990f161bbc132824b14ca2b6c11d813502a9094e1d384ff0bb108d6332839f074a00bc46184bf05060784260422f83d2087c15941f183fa0f3a0f1c10f081607ac50488c3043a196400941dd84f61a7411c41bf83d21ea208dc11b040106f63c489550f2228845b78cef14da306206cc05b04060364499418f8bde1e2448c88710d3d01064928041031d069e26b8c3e83371e2c390890108822a4c291896e832311043c641738932038a0b1c74b0f421ebc4c5415192021c8467f413b869e32ea093c7950d121e2444c826d01960a5a06fc39f074a199435988c311e2037c08689370b6d049609c8861108a049c09285ef0f12237447a88390f162404147895708c204ec4318df7121904ee303877d0aee2c5209cc84517120a7c0028807102e20e400c843d08ce218c05b885f07220862093c28f1d55049614781251d56049a092c205102e218c00c8124824f21141028817024e20e421e8467041e218405b8b8910be33744034127840a0014092c20f10c1042e0698101108a009441c8817021610f400c814110c60df431f8a9d1a55042e40b801910c618fc4fd40d38fe2217c0808845004a20e40698817003210f4431863f1632030408587c515021d9c3ed88070ede27ec414410b8032009408088630c7e2c640608839108a10f442f810b04a60ca440387db02a228c2085c101108a03ec012801910c618fc58c8839087a217c0a0872d096a098c3a986890eaa341c3ed40d38fe20a7c3e280d30c7e07c2069c101108a009441c88630882218c080884501f6217c00c881701a612d45188141100e0fdc5bc40d390be006440b874b0e921d343698711120228842788101108a01ec4a086ab100e1f6c1c8833c819f0404430802505060a14069802f021e0434152839f0f8a257410a857b1566380406788591109033e0808861004a20e408580ce81a70a0c142802f073e124c32684d0819f30fc41440858882280a020c7930e9e1e2446e80ce8057)) (q (ReplayFast.packedGroup 6 0x8c42f8391009a214402788631b1600f4060885d10ca150c537404f809a214402788290046217c00580190baa211400284410dc20d2a026c04f10520edc00580190baa2114002802310be0e4403183bf09be0a7c0d0804d0f8a1f6c43180070882277c3a587490e221c846e188eb170610a42a280828057013c414800b003217544228025053e21943e28065034200aa032c023004a002c22788630032001417d8865009e20a442f85d5108a21442aa835f138616440e38065057e0b6474683e280cb006443d8db500d5013e011800b00321754111800505f60fdc47e8edb081e2194431884510be0e44032804f086e21442aa8a6f0b22142a032c02310be002c00c85d5108a0fdc20788631db621940318005107211044fa8e7d0e8d018e00c800b04461184031806507ee23f476d886508ce11e2032c00b003217540a04063801600642ea8844809b036c005403d9a46002a011c023004a0064432800b053e198453189710baa1f143ed8845105208444ac4023801600644b8883906e6002c00c8971004621942ea8141053e198453187c50fb61da44144023907200f41db8022807b002c00c89711051008e0058019053e25c42ea866114c6050469a8ea50f8a1f6c414872f0e6a084402b8e950dd6080c2d289fe80330d1400c833d0016001417d80230592113c7278839007a205c56f82e0807b00f4005402380320b2400582230b9e09641ac8d3c8033002c11188170032218c05b86570b9e09640118313009a13bc69e40238016205c00c88631a46002c40b801910c621942278839000a0bec05b88a9067a2112002c80700160014011803d9a460b22002c02300162194002803d1a6a086a01ec2790016140c3b58b0f045a0c4c56088630032203c191856300790016011806300160b2432b833302f2001456f81b703dd018e0058401081e0b22011c023100e20a420680538cb201ea027c3f70016088c276402d88e205da011c00b004600b42ea8802805b002c2068223001622c42ff4023853e008c403840d00163b6c43287c50057015c09982ae8047065c0058a83045a0ab43dd880b00ae00ac41c8025089e219443182790c4e0f843d787ad0dca1cc448086ef040e0f741dc8bd317a21af4385893d023a0bb41218023013500ae63e872f0e6224043d7802b12d22192015c00b150608b4156880b05a220141a58d2310c5002e00580b710c6014c015400b805a0a7c016800b0c0608a439b8d2b009e04040028839102e0064431863f10ca119c187400b8202014c00288390562014c002802d0016018c4b188170032218c31f8865042e04943f8406380c6145402987f1005a002c085813910c9018e282885f020201941c8804f00a6001441c80630182002c09f806d10ca119c31487b314de1d3c0a4406d80a6042c01640658202013c016885f00a6001441c80631c0203043fe87e51012200419780650c7e27ec07187ff06c2065c57c87470ee21c8c14c84530871019602980051002013c70088390016219430e8af280c703044318e29003212c43fe4053853e00b60318081005a013c045806d029e20e470080c100a6040400587f1017e119423480a1087a019422187fd1032206c2a1834d03560742050c00b009e014c045806d02021fc406080a10ffa027440c87bd102a206c12d8a2e8143013c045806d00a61fc405f846100c6028400c88630c7e291c55786191bb6070453340bf805a014c031808b00da0284027814f020202fc31f88390182002c064843d0c2a02743de881b0a82170407d877b0e9e044a064c101009e014c04580c100da00b40a780c906fa20e2069c32f101503263fe8819102a206c2a1823e817f20e4080800b10c638a424e80191b861d2472f40a181020282045c063005a002c05b8af1029a0cdc431886507de001400c87e70c8a359a036c02d00a63472031c04f00da218c0b9806280db04043f8858d0f8900b6080806d10c6022c01680bf004a07d43f840bf80da022c0168865001605040ed408b81162194029804f0016035442f8eab1c05022e029800b01aa03aa036c053009e01b406a817280db013c2d480b70361014e036853500a501b614e80530a0604043f887c50fb601b442f85f901a620a40da815280db02dc4318019175a205a029c04f020238043f888510f8a3b7410680530fb6022c05b88631de23684036408b90ba030442f80c91851014e113874314fe001442c8cdb1051013e029881700a6001441c808b017e013c0778137153600140778839026e02dc0d88499023211845578635082e118400585b502810466080843d0fe21f6c42f87c51dba04644f641b38d921fba0d8c00b03a504de1d98101087a18fc4328b6108ce090431387af0e4e1b941e188911621022e0298005017e013c077808b107204040058209115e0a7421e83b314fe2a6c31f886515be127c1788ea4817f1fc4005804f00a6001441c87c5026e03bc05b8101017e04040d880d4826f014c40b40ef90c606cc00c88ae8143001441c8101001621940508467087a0ca43de881b04d203ec1f4811281430404002883910ca119c00580a11d7e1ebc3d987270e9e0b8c16340a18fce206c28d82188117140c589407b95160bcc66088ca80a723bc040805314c218fc045406390ca002c47040538142014c027807b068e018c00580eb8282) (ReplayFast.packedGroup 6 0x1e2444c88dd0f2228843c587210eb22d840f280a3005205bc16c85911af6170c2e084eb023608040be84e5028a1b342f28341069210ba00ec01d0c36374c0508ce70b0a006400280731bb200ac16280d2805715046ec85f30f161d643c488990f2228842c283d31c0200ac422807b08c211a423280c1100e217c04383910b2221442e3863d0346098c58486a102362cf2060c01103f2056a03dc5f306361e4a039c01d0c36374c0508ce70b0a0064002807b009203042a082c506ba03b42c480730fe2201c42f8c170fb501ee2a085f30f261aec01e8039029201ec16280c082ab118c751407b8be61e4c3a7878b0eb203b43d58df108c61a4200ec01d00f600640028bef1d8e21942f9878911ba22645b081e517ba33da046c8f51902209200ec01d0032186430d8541011a216c436897d058a0552046c07b0032001406082bf0bde1e2446e81b7035a3afa03dc07b1bb20fcc1e582bd011906de5b081b680f7006400286190c3601ec15f884510ca2d842f7878911ba3afc47a81ac803b186400e809e836f23d44224155818201ee1e983cb00960fcc03d40238092008a05bcc210b020b940aa40a992160082030cc0d0cf60182050c2770096242470b861b05ca244200ec5771c2e09dc30d801d003e07f45674081956a358203dc92b013d00f604083ce80470b7c1e64005803200fc7638dd9000a00f40e3820f0ff61fa405080230b0901ce12f8224807b01ec01f8dd91d8e001432c8067036e083c3f787fb0fd21fb43f280a10b0a374c02d80590f161e4c01e83b700e61c843a78b6d17462b8c4a5407b807e376476381c7007e3b1c6ec80a900f625a446f80b6838f187c5b08b5f000b00141078104814317ac05040fd81fa3bcc05041b7840a00fa0dacec70cb2027c060861506ba327a0a8c3cf07a612f41aa8146822b11a444540ed908e0c0c42140d390a238042f9878b0eb203b43c9874f09ca2c24367811501a6054442f40ed8fde03b4272415b83e6056a0acc62711ea11840a381131bf9043608682a50a79055e0ab81590a1a00420d8c4fb057e05ca0d7ca4b158a051a0ccc59b033106b623081468307139427584d903061b32092c125026a051a0d5ce2f09a106862208a2880831e2446e8467088201020cec3b3087a25da0cdc39f026a13420cbc3a71431065646183a51445061e37887af047a08ec04b80950a42059c349862b08f61a720bfc2dd09e905e62a485470d25058e233816282ef18942cf8d13123e222a09ccd130fad046609c8119005d05ce0a38e811495057e37780950479045608a85430f9203ec42440ed8fea03b43f941538be61e4c3a7894b01ea0e441d78585087e1e54344878912aa1e44510861f192a0bac0eb897b19a606b42df41518722252c21384b8829f0edc0cd414d8bd61e2c472836518a20c34241404f8bca013a0a4c03f119901a6236806880a70fd402940a3884a028a0a3c4331071050621a8838827f0cc441c4139893620e209bc48b107104d624388388267121441c4125867220e208cc4971071044e19d883882170cd441c41018c0a2972077c24d068503ae12a8018815f02bc18c40e5843e172a071c22103c501ce039808a81b715c415b40d59a4a026a064c43b1071031e10a87c4800b00140ce40c1800a26aa05fc005083d02de0028df28153001442540a1800a1fda04fc0050cd9026e0028868811700144374083800a199a040c005084101ee002882e80db0014211404d800a1462015c0050a210096015817f009a00641478025107217ac3c5890100d7211443184410351019648e863d0bb60a1a031c5eb05fa1e2a026c00502fe218401588450fe201dc012883906e601dc012883910c603942d280251072110401288390bd61e2c0a88862807b2c2c3f4402b8b4a00f4026802b000a19344a2886110c61fc41078134809b1934685402b807a1fc400280251072169432688b5007a0a8c41483b710c200ac428886304c6092c107804d005e031c43f879d0f161e2405885610abe22644aa8733009f1364148404d800a2184107886304960014430886318de389201fc0051b5e06bc3fb403d8c9a1694279402b8b4a159401e864d005600fc0ca8945092a08d4738403f807a033c015c5a50aca14dc15f84e3000a00f432685a50aca00ac0c38537116a0c9431d8d0b08c212ec01f83270a02218430f81d9004a20e477985f10f161c844738428807b16942b28537007a13fc01fc2bf175500f62d285650a6e2e2c015803d0c9e2f6a01ec5a50aca14dc01e8b8b00320c9401581870c8200fc01288390bd61e2c4808721009a10a41db84ad10610136012883908ba218a01fc02510720aac2f5878b120211744868104807b00642d285650a6e0c94015807702be190401e803f03720afc31e8461165e009441c849d0bd61e2c480872108520ecc04f890d103d00fe2d285650a6e247431e82bf09c500f62d2803d0c7a30742b28537005632ac15f84fa807b15942d2815f0c8201dc00c8537004a20e428e8461057e00f427f8baa807b0c942de85eb0f161e4c48087210e9e00f43e687b908ba243201ec86309be11744ce8609085a051c01e8185015212cc3f2838b197500f649a81468057159425440238f1225545704019800a2182005c3c1078600fc6154005800a00ac41c4005800a002c00c85d5108a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1434980a1134e0e5414b82cb0165027e2a78c6909cd00f601e802b013e2982050c9a7168a12e204dc02b1089024e1cb82ee80e7237444c8757009709fc6d3402b97de00aa01fc477166d00ae00c804b00e6024c01f856d16c20f54589802b0a0e03f42f6878b0f12237444c886510be223c1c38ebf0b361fc423e87db188200dc04ac1cd162100fe01f8b6110ca03f4706403f809601cc5b080cd007e37fa049c0730096024c01f80cd01f9024e00c886511d22d840398eb7111e1e7c2c88461094a15b429c85370c36042c0c58021017a0502039c0190fe2083c3f8886500e6001442f85ed0f1223745b0888f10a217b43c488dd123e09c444c83d50956205c06b8c650116066203cc29b03aa0a5a039c86500323aec42887f1009620a42f5878911ba001440b82fb09560f2475f885f041e0664365847f0b3618842f587950d121e44510878b11ca1d64627869d0e3601e403982cd029a13ac27284d9078e290c0e78128810f1c6c043404b80960062015c02b0216385a046c20f14c9012e43287f104d2012a030c005102d014609b802e809700f4025893b0ada164429b82bf1726014427a404b9276217c01e8005102e012c42885eb0f122374030878911ba1d5c089802a81170ecc2f687950d121e2c4728081025607ec14b8449015a2652043c07900e502061d982cd17b101ce1c98cb50b8d018610785990b361a740cc83d50956201c2f687950d121e2c3ac82cb18ca0ecc1ab80b50d2a01e46348b548097217c00288170bd61e543448789113223743c887130f1623942cc84ab00e606640308805104e255c107804b162101ce10780d680c317ac3ca86890f12226446e878b11ca1d642cd859903321a8436880610ffe26e41078a6513a2313c0e2813c80c3083c34e806100e5016e240805b126501ce165869d18ca0ecc1ab80b5196a1a5403c82950ab2060a030c3b1189e094403c80dd16da19ca028c12f0099013e06c8b48807b00f404d886d1ce61caa025cc4f07b22f840fd404996da2c2201ec865003200f43f885eb0f1223740258bdc807b1fd402888730e56022a015c133028d008e13386a6803b02644d440058032001400e8c21007a008c0158dd31bb23b1c2f987930e9e1e244aa88990f2228843c587210b0a019c19f80490fd21f943fa87ed020a0edc64a83911746252c06582eb173a2bb45568180809309940028019003a0914610803d0056374c7638dd90be61e54344878911321e2c3778585067e0a5414b8049104a20b407c8201039e08f411d869301320202024c005003a091400c8c21016e00f4011802b1ba63b1c2f987950d120a5c14a878912aa161419f804901f203d464a885f165207240e7804f0d3e0bac402404f8b0a17cc3c4895518fa0edc44c82a7040201644d44049876e17cc3ca8689052a1e244aa88990f161bbc4218849039e049c584823d012a013a01ac8431962211a015c7f1003a308401e80191bb2018405b833f048a00145b0802b14c2027c01a85ef0f161e243ca86ef11ba22644aa8689011a0a5442d8833024e08ec1db815f161205d402740358ae6042c0a38a4b01ce2ad429b402b803a2d8401e80191bb2018405b8005005601cc42d883310da0edc658402b803a308401e80191bb20184024833f048a00140da83d30afa160c0a384610bde2d843c488dd006a00aa030cec7007901461348872809709a4432403d803a308405b833f048a0064002803d0b0a374c02580511806021c1328060810f1fb42f789e90659018603080871c4e1e243ca889912aa1a2414a8297039e03ec07a80f903661efc0278b0a810f235c0c4406195a62122028c7f1003a00f46e980050032091461080b7009609942f9878911321e44510878b0dde161419f806100a21fbc3f287ed0722080411d823d023a026404a86710d2601e40ba85c680a317cc3ca86890f1222643c586ef052a0a5c0e78eeb0f821dcc07b89b70d26014411d8081823a19c2030c84915a61fd2025c03d0b0a0074610833f04c2091400c80050c860f7c530835b01c20fcc2f9878b0f121bbc44c8edd047608f467b816902ca2c0201ec04b14c200f404f85bd0a3a00745b082450032001403080810142213a040cb611c4e1e243ca88dd11321a2447a879f0ee61fb423e819f1b4d018601e804b14c2027c00e8c2116c2091400c80050216051c525846101ce024c04081610bde1e2c3778e9f16be028201ec01d009600f400c800500c207dc612406196c217cc3c488dd113212943fd80610f9d00f6610810b02e600f2025c00500320074610804b067e09142f787950d121e2446e878b0dde2d84422808701431fec4e487ce810f1fc414a829701f20a4a025cbef009501864dc883280972d8400c80051bfd00f61e9815115dd007601e8b970096018400e403d803a014c01e80a10b0a006400285f30f1638041b9873280f72264361407391d2023201ec01d007a018616a83d2807b012c01e8061013e1862030c92b0c3500f600e84070b2500ae313884e803b0074015803d003a186c2b38019000a00ac6738dd90b0a147442288070fe2217c414846302a500f66738585172e012c01e83d3057a01846de8029022e028c062402b803a2e5430d8a610ace027c7638b97009630942a0801b014a006400283cf07a6131c25e82bf018a051c04982c50be6) (ReplayFast.packedGroup 6 0x11445e88aab00b224c4052403b849617b4513878b0f121e540588459120223743448c1112ae287413982d70529002e1d9844718d60a9c01d800a816b15047788ab50bbd02ce1f9813307960afc0a340a9825a02a2056c1e901c6087c1f986b3045e253c1d283a303e2041c6008e211a8e055a023c8650bda1e2405683f3008d02b600480a790ca17b43c5878911322374428890118222114747805917a22aac053400192023bc4700888710a22404305824d049e1d641df84e7062e1b34349868b00020ef2053c471014b09fc34f40a38882058a050c27d1921027e5568c5481372a4c3048447102502660898b0c812f11041c28465000a2e7468a8694812b110440940038b0a17bc3c5890100050246067822a811b118c0a7406b8cca04cc7244003800601aa045c0030b1d021e00183068107000c1ed4081800603aa03cc00314650196001808280c3000c3e6405d80061f8202cc55f08aa280a024c55b0896280a023c89911ba09e4479403d822614fa004c8630007000c2bf80190006348c004403190520edc0aa40238442042402280908013219401880230006005400485eb0f221e2451088dd10be000c12c83691cd6201c4d889be8013000c12c8b95001100ae03680348013217c42880090bd61e2446e8b4710b9002602380030062005401585eb0f12237462587910e2600f40338213155609ec34e868d0012205c4a38806807b011c01885ed0006012401e8143073500de01b888e807b17b43c4889911ba1e2c3778c4b155600f2024c78911ba0dc2023c023108900c60238ad7004617b43c488dd00622112023c85f004639fc2f5878911ba2c9444c878b0dde050c063884508e211cc01ec27b0d421a6436886c11a822c4413c80d0806b051c0a082c11ccd00ce41483b71d4900c613c81588057011c001402987662ada013c5ef0f12237413d889901ae09e459b888f162231940cc805907ae0122011c2330005007623480cb09690016232811480070064013800309be161400280250ada01841d9801d162617ac3c587910f121c845108899004610f40ce8967058a077c5c98325025e217c02682fb058210a4217873308c200cc68c802900ca16445e28afd023e02343f8401d804e161403083b3000600142b687410bd61e2c3908845087a259c16281df064a34bc41440058bd6009c2c28061000a000c3a0878b0f121e5444c8689108a272c42e87f10766083c42f8edd011a00ac00e4023804e000c3a08844803b1d8c39086ef00861ccc00e82470046026404b8b01046e263c2a38782804710bc2958242800b009c00187410b0a21d403040038046009c01a851d0b0a001401887ef1086205473685eb0766083c3c587891b6e1ccc44c80dd0402047c0014031804600d4002803d102e1fc401385850766009402e85eb0f1623941e083c30f2a1a243c486ef10be083c44c83b3011a26dc132802b054e00740188247185501761d9884907f2083c2f58967132a2c243c587890f2a0b3426c86ef11321a2404680dd003a30cc12482470d2500f60118027006a009428e8585000a0ca440b83b3087a1124222884907f2083c2f58b090f161e443c4879509b21bbc51088990d12023400e8245048e186c58086930a82090c36b8c4902d500d601a8dd3004d00d601180270b0a001401a87ef1086215440a88530bd60ecc21e820f0f161e243c98795132a1bbc3b1804311321d3c34480bb071239b4015820101ba007433a8671048e222c0bc898f0b2e059c2984035800a008c0138585007a17ac3c9874f0f1222643c88a210f1601841d98035087a0e2405087f301aa099405d808b18763124445403d8fea206c433887f0766026a011c0270c8629840138bef0c86161401e83b300ba1fbc42a88531cda083c2f7878b0f121e54377804311321a240468b39003b008c616801d047901760138585007a0ecc02e8cb10fe501760138585007a0ecc5f783df0a8212ac04f805d00f20ecc65485ef132a1e2c3c8878911ca1c8404a8a21054e02045f980a70132025c5808671039e021c1e383670b8501760138585007a0ecc5f7864307be1504224844500ba1864247824500f2028a04dc09b0f11028e1d985ef0f161e443c48795012a288444c89550d120284132882b052a0c2c0de8d8081430ecc658409f88c2017204dc4d70d15025643384d70e6501760138585007a0ecc32183df193e18641ad824509a203c402e80799962035202ec5ef0f2a1a241328296807b009c5f7864307be15042c2861f000a206440d87e7102a17ac107878b0f221e243ac8a2111320aa4132808d023632c40ec83bb116a26a42c88c28804f00640138864805703e41248296804f1fc4015803d0b7a009c5b088450a3a17ac1078b370f1211cc025c8dd1132012a013c01910ba219403c805d01362d841ea84db007a15dc015895301fa17bc3c5878911ba2264447891f0b3e21143f88d13012a009a03cc8650056027a02ec8650fe217ac3c488dd1d7e17ac015884500c2027c1ea803d0b7a1e54344878911321e2c239847104de083c1da8625027205dc2cf86dd18b22d9c02e8c4101f601e204fc7f11c0e3afc3d7892510fd026e00c88651d821fc404d8005102e00f42de8ebb1c02214442e862108e611c42cf82811116083c43f878b0f261e543ac88e50e9e1a2438d854d013e)) (q (ReplayFast.packedGroup 6 0x27c0024069908a00c400785ed0f16240401b800b0b0a2a4c2a08069009a05fa034c12f05cd00c601b800f0016161401885ef0f16240404d884512020bec26f8585088223640c28bd110be156c02dc6970e0e239440b83b3059e0f02018c845006e002c2c2801d177e17bc3c489550061013e007885e8097240403c401d8012000c033800f0016161414780150bda1e2c3c989010e9e007404d802b00921574422804788822f444038391032200ee25c846915d900ae2dc881a803b003c00a85ed0f16240400e804d006e002c2c28845152615040bf401d801e002c2c285ed0f162394480801d005604bc10285c90a8213ec1628bc3007500ae52a844110921fb41b68842803b00ac2f6878b1202019c0058585006e04bc102809b0a8213ec162800b0b0a00746478812803b002c2c2800f0bda1e2c097890101361504021828f0f261d3c3c488990f22288422088d917a209141268bf7007236dc40d809d003a027c04b40438ffa350c1d9831c806f003c00585850bda1e2c480885110be0d2c422402b801e002c2c2800d0cb203342f6878b12022954223803a801f00240158043001e00da01ac5f10f162404005814b0b09003e00780350096002c01585850be21e2c480814a8087002c01a80670b7a1614763803f8b72205a01dc7e71a7e204a01ac02b0007000c005402b801e01fc147800b004a161442e87db006a1f1401584ab0076201c4f580070f161e243c9889912aa1aec01f8817009620a465b803300ae015413a847500dd00fe48088e5088e0ecc02185bb0d0100ee01a87c500fe161427f8bd7074e205c03b8029088e20a42f8805711da1e241628955134a02ba015c00b004a21742c288450bda02340158828806b193c1108035021e033c03a878e806b019c012885d0b7a161442285ed011a1e2c41489491bb2205a016c5b90f7900ae03b800a801f003c00580251de20c52007c00f001600947008585102e0ecc44240278f16240404d400f8016009442e88511de21614007801b034e20a200dc3f30ca5003e042884480170024432800f0056002a007c8650016003c5b087f10496006c42e85ef120a1e7413689250896061a00dc5bd0a3a01cc46a400b8016003c3f880ab10bd002e432802d001e1fc440b800b10ba006c4148ba710fe21c402d859d0b3e00fc136869e8037006c25583d501762352005c02d102e003c5b0801b095616f400584df0a3a25443ed802711ba226405d888f123e013a013c7f10f361bdc0d4812319e6072c013401b805a003c00d8630805b003c0168ec7006a00de2f7807b0f1100b6432801b801e1fc475581931089003e0048865001e006c015c0690bd9003e007801b005612ac005802d0bda1e2c3c4890111ba011c40b8a7306c6077442f402d97ae00b471c401b801e002c26f85bd003600dc01485ed0f161e24472890111ba02844478817088e048c6708c6d078209341a78cbb0b3a007a01bc00b01860b742bd88a109f5006e00585ed0f161e2448088dd005612ac0238037102e048c01d807d0aca006a03ec113035d00ee1d88a7310ba223c136859f031d00de06180370af60b7427d83d300fa0e9409f8c04806f15ec337402d824a0be404c402b801e02da00fc24d0d2632ec07787d6801f17b43c587891202237444c802d003e0284007879f08f609e4447827f1bfa205c34e851d04721682007c01f005a17b43c887130f1624041ea800b09be16f403f803b095600ac00788170246111c6368ce10766093401b85410106259c2dc834f19761a5428f870d0e3a201c3ed847b0125020e33284ff07f60e9c0cb8253064207841bf40378b7a137c28e813b12cd00ae2f6878911ba02841ea8067006d007e2f6878907aa007c25580ba803f00b42f6878911ba002c05e879f08c2205c0328083003e00ac2a0801a805717b43c58901136a211200dc01b0226363a00fc01f0055020e3c589010105007e00f802101b602e40a083050622399a032c0650f1223743c5890104423af4060801b04ae01140848bf703d903060608c230161030605380210a8215c44da8368803f007c611810b1b1d02f601685ed0f12226446e878b120216f442288171d1e2f445558d3308e2223c13f869d0386168201bc789113223743c58279006d02c608581bb0232051a053c8c3004204c40d881fe805b17b4005802d0076012c034cbeb10bd012e1f98bfd1b8a04c42bd82e6807724940518844805b002c6ec85ed0f261d3c3c488dd0f1624045df80350f8a201c422803b10be2f2c13d8c4b005a03ca01dc5ed0f1223746ec8035108a2aac3c5890117a2226437785bd1d1e11c413c888f04fe05ec2d082830d3d00d61f981330069002e004886500162142013c3511975002e013800b0fe23aac414824b0bda289c01d878b0f1200fc142890111ba30446798c810abe2e0201fc2690161009e004885110ca002c01f80a7051e002c414881700b609e42f7806913a2009c3c484d7009500fe01f8828814f002c0538ec71d9902de2f780598f1223747038e8e801700240058850808f09e446e8899016e1e7a005c86500b212ac02383d5102e17bc3c5878911ca240405d8c1100162fac4a440bb84f2237444c8e8f016f09fc48f80fe814b19940f480df1d3602d202cc85110ca17bc3c9874f0f12226446e878b1202011c42288171822) (ReplayFast.packedGroup 5 0x403f802d005e000c0f48665041200442f580df0f161d64480860b048a087411781071ca20a3449b81c102ae04340908e01114500be0f486650a82178c00880df014a04dc05a402d80fe07a400e80010cca000c104801501c608ac0df8263048a230c1d280bf08c204dc05a8170803f1e2c3c4890111ba182c122802c803b000433280030412007456b801507fe043c009808f00be040c0f0801f057500b62f08a250565007600085bd0006082400e802f006608540164033805e07a433283f317fa02a405680319b76055a017c3ff021e06fc00fc1eb1185007603f800100060824099801d016601ac00880a50002004406f807f03d2199400182090bd61e2c480860b048a134411781071ca20a3449b81c102ae04340908e01102e21444ec8806803b06540df40018002003e43280590bd50006147800300022b5c03385eb08b6005c020800e802f084c3ec400f8002000c56b85eb0f1624046ec8bd1001e137c3c488dd0b7a2aac59a8471002e2edc304801d0aa23a0a00ec609003e183200bc0030412159405880a7118638cc0898be4801f2114000800315ae17ac3c589011bb21e2446e8865166a11842388017001d00062de8003018e019c00085b91bb2219442b801c8003211403f85eb0f1223743c589010002219459a8471001e21942f58b3508c2005e0898146800301fc0a183d5000608246ec85eb0c1e1e2c3c488dd00a6004400080170b22223a00bc11303d22b2c01e8537031a005c0dc85690ba617440ae401d995a204a007cef117a2221c3058087157211541268aab0d262c1c3eb400b8cca088429d810f03c2079c0cd82b5005e03a409b8089017e01147234007888e0252002c92510ca028c5f588488007002400180050069000e00380050006003c00585850c3e00c42f8878b11ca240442f801d03b2205c2238c6b18da0f043048039048a0b142a08bf7009a13d200ec9010b0a0a8400e4031800e137c002800b0b0a0bec02785ef0f1624045e58817088e09ac091805a803b205c22384f08037043c1ff8110800f003c002800b0b0a217c40b844711122142002c00f0102000c007800b0b0a3b1c2f6878b0f12240444c895510be01245e5801b0f8a20a4019805500ae11d4603869f0d3a11345c740038012000c422800f006217b43c5890100161614034809b0a82007403687930e9e1e443898037051e110446c818510be1b7c0248005008e201c4fa839113be118441483e705d20b0417f8301058a001c0ef87dc800b003c01885ed0f162404005858500d2026c46c818517a21e4c01b84410f12217c02486950a821d3c44c8791144204bc02189f50722))) (q (q (ReplayFast.packedGroup 4 0xbc007828f002e17ac00f802d00ca205a017c00500062b5c00780050002000c40b8015003a201c1098032801f00140018ad7000a000c10486590026003c0878d08801f3764007400580060024063802f000a2194010c0010bd61e2c3c488dd1202217c4148817047209ec53989170d3900160008005006a0084432803780023ad2010c12f021e00842b782db09f5008609788c30f02308c01080e500e205b42ed828c806b00bc0a180010006031c40b800d100e0024019c5eb0f16240409185eb0f1624043ac885f10a209ac16585550306310a017c00500063b1c063402d842a0102002c003018e003c0008865005a17ac75e80050116308a002c001005a17ac4328009000a3af43c488dd0f3e118409784fb057e00bc05887991d5a0322017c0010bd6219429b8ebc805b00042f5878b1bb2012a00fc01708b61e2446e821311010076109805c8023085403040018002000c005c20f0fe1000600485bd00060004008800b15ae019c071803e8017004400e80010cca000c1048ad708b60054087801300161ea415c88c304c60e940d5400b81c6078400f800b083602fa00fc13500a1004600180c70022007400085bd00ce038c115826310ca2d7c2dc8477101d004603f81e9000219940018209005a183c0178011074e143400f85ea8023) (ReplayFast.packedGroup 3 0x440098067051e003c01585eb0ab615743c5879311ca24043a7860d048a093c5fb803918d6204c04e803b1cbd004e0048011000a00042c28013102e111c1958100802700042c2885f000e28a44284011800a0004012809100fe002400085851de2003e01385ea800b000c0028205018d001600180c7000a00042c28ec70012214442f81a1108900160008003041200943278e01000a00442748ef103d2310c4e98245024200c41174005801200040128ef11d8e018c2c240018006002c001800515ae001400080150026000c00e845b005e003c01b804d002e008406d83ff0046308c3b04017800a0004001801d08b6)) (q (ReplayFast.packedGroup 1 0x414580028003000c063800900020014009812f000e006c2c285eb0f16240400682c509f615040d2400d8052323440b4007800216140028007001a) (ReplayFast.packedGroup 0 0xc80030016))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have u27 := (R (R (R Z4071 u51 51) u91 91) u115 115)
  have u29 := (R (R (R Z4084 u51 51) u93 93) u115 115)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2257,(R (R Z3102 u122 122) u123 123)⟩,⟨Z565,(R u27 Z1553 27),Z2401,Z3331⟩,⟨(R Z763 u8 8),(R (R Z1824 u44 44) u52 52),Z2686,Z3619⟩,⟨(R u6 Z1073 6),(R u71 Z2004 71),Z2796,Z3837⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4122,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u90 Z1413 90),Z2274,Z3231⟩,⟨(R (R (R Z631 u69 69) u73 73) u93 93),Z1618,Z2425,Z3385⟩,⟨Z845,Z1850,Z2704,Z3697⟩,⟨(R u7 Z1118 7),Z2048,(R Z2829 u51 51),Z3876⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4139,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R (R u29 (R Z1453 u25 25) 29) u61 61),Z2332,Z3292⟩,⟨(R u70 Z673 70),(R u97 (R u65 Z1679 65) 97),Z2470,Z3446⟩,⟨(R (R (R (R Z950 u67 67) u81 81) u91 91) u115 115),(R u6 Z1909 6),Z2753,Z3749⟩,⟨(R u71 Z1156 71),(R (R Z2138 u44 44) u58 58),(R (R Z2880 u52 52) u64 64),Z4024⟩⟩,⟨⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),(R (R Z4155 u51 51) u115 115),(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,(R u90 Z1526 90),Z2382,Z3308⟩,⟨(R u71 Z721 71),Z1731,Z2547,Z3572⟩,⟨Z1004,Z1958,Z2771,Z3801⟩,⟨Z1198,(R (R Z2195 u44 44) u59 59),Z2910,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4108,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1375,Z2261,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z574,(R (R Z1582 u91 91) u93 93),Z2411,Z3339⟩,⟨Z777,Z1831,Z2690,Z3641⟩,⟨(R u70 Z1089 70),Z2019,Z2802,Z3858⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4126 u51 51) u115 115),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u90 Z1417 90),(R Z2297 u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u6 Z641 6),Z1625,Z2433,Z3412⟩,⟨(R (R Z866 u2 2) u26 26),Z1866,Z2713,Z3712⟩,⟨(R u7 Z1127 7),(R Z2059 u72 72),Z2836,Z3880⟩⟩,⟨⟨⟨(R u90 Z463 90),Z4143,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u29 Z1484 29),Z2336,Z3296⟩,⟨(R u7 Z688 7),Z1705,Z2481,Z3488⟩,⟨(R Z976 u52 52),(R u6 Z1920 6),Z2757,Z3759⟩,⟨Z1172,(R (R Z2143 u44 44) u58 58),Z2886,Z4028⟩⟩,⟨⟨⟨Z528,Z4159,Z528,Z528⟩,(R u29 Z1538 29),Z2386,Z3312⟩,⟨(R u71 Z729 71),Z1746,(R (R Z2565 u52 52) u58 58),Z3578⟩,⟨(R u29 Z1022 29),(R u7 Z1973 7),Z2782,Z3818⟩,⟨Z1207,(R Z2218 u105 105),Z3052,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4114,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u27 Z1383 27),Z2265,(R (R Z3183 u58 58) u61 61)⟩,⟨Z579,Z1589,Z2415,Z3353⟩,⟨(R Z786 u72 72),Z1839,(R Z2694 u115 115),Z3654⟩,⟨(R u70 Z1097 70),Z2028,Z2806,Z3862⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4130,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1421,(R Z2302 u61 61),Z3247⟩,⟨(R u6 Z648 6),Z1634,Z2444,Z3420⟩,⟨(R u90 Z889 90),(R u97 Z1883 97),(R Z2724 u61 61),Z3719⟩,⟨(R u71 Z1142 71),(R u57 Z2067 57),Z2847,Z3884⟩⟩,⟨⟨⟨(R u27 Z477 27),(R (R Z4147 u51 51) u115 115),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1496,Z2341,Z3300⟩,⟨(R u7 Z697 7),(R (R Z1718 u2 2) u33 33),(R Z2485 u110 110),Z3501⟩,⟨Z986,(R u6 Z1925 6),Z2761,Z3763⟩,⟨Z1181,(R (R Z2167 u105 105) u122 122),Z2896,Z4035⟩⟩,⟨⟨⟨(R Z552 u44 44),Z4163,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1543,Z2390,Z3317⟩,⟨Z739,(R u97 Z1773 97),Z2583,Z3593⟩,⟨(R (R (R Z1055 u69 69) u81 81) u93 93),(R u7 Z1978 7),Z2786,Z3826⟩,⟨(R Z1215 u72 72),(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z4096 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4118,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1393,Z2269,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u29 Z599 29),(R Z1611 u64 64),Z2420,Z3376⟩,⟨(R Z791 u72 72),Z1846,(R Z2698 u115 115),Z3670⟩,⟨(R u70 Z1103 70),Z2038,Z2814,Z3868⟩⟩,⟨⟨⟨Z421,(R (R Z4134 u51 51) u115 115),Z421,Z421⟩,(R u29 (R Z1449 u25 25) 29),(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u70 Z661 70),Z1638,(R (R Z2461 u44 44) u64 64),Z3434⟩,⟨(R u27 Z903 27),Z1892,(R (R Z2748 u113 113) u125 125),Z3735⟩,⟨(R u71 Z1150 71),(R u57 Z2080 57),(R Z2857 u115 115),Z4019⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4151,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u90 Z1520 90),Z2346,Z3304⟩,⟨(R u7 Z706 7),(R u97 Z1724 97),(R u57 Z2497 57),Z3519⟩,⟨Z999,(R u70 Z1944 70),Z2766,Z3776⟩,⟨Z1190,Z2188,Z2906,Z4040⟩⟩,⟨⟨⟨Z560,Z4167,Z560,Z560⟩,(R u29 (R u27 Z1547 27) 29),Z2395,Z3321⟩,⟨Z755,(R (R Z1797 u67 67) u115 115),(R (R Z2591 u113 113) u122 122),Z3615⟩,⟨(R u6 Z1065 6),(R u71 Z1999 71),Z2791,Z3830⟩,⟨(R u90 (R u89 Z1303 89) 90),Z2253,Z3098,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z4105,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2258,(R Z3104 u122 122)⟩,⟨Z566,Z1569,Z2404,Z3333⟩,⟨Z771,(R (R Z1825 u44 44) u52 52),Z2687,Z3620⟩,⟨(R u6 Z1074 6),Z2011,Z2797,Z3839⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4123,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u90 Z1414 90),Z2275,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R (R Z632 u69 69) u73 73) u93 93),Z1620,Z2427,Z3386⟩,⟨Z849,Z1851,Z2706,Z3707⟩,⟨(R u7 Z1120 7),Z2049,(R Z2832 u51 51),Z3877⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z4140,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R (R u29 (R Z1454 u25 25) 29) u61 61),Z2333,Z3293⟩,⟨(R u70 Z676 70),(R (R (R u97 Z1687 97) u105 105) u113 113),Z2471,Z3469⟩,⟨Z951,(R u6 Z1912 6),Z2754,Z3756⟩,⟨Z1158,(R (R Z2140 u44 44) u58 58),(R (R Z2881 u52 52) u64 64),Z4025⟩⟩,⟨⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),(R (R Z4156 u51 51) u115 115),(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,Z1534,Z2383,Z3309⟩,⟨(R u71 Z723 71),Z1733,Z2560,Z3574⟩,⟨Z1008,(R u7 Z1965 7),Z2776,Z3803⟩,⟨Z1200,Z2201,Z2911,Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4109,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u27 Z1380 27),Z2262,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z576,(R (R Z1583 u91 91) u93 93),Z2412,Z3341⟩,⟨Z778,Z1833,Z2691,Z3642⟩,⟨(R u70 Z1091 70),Z2022,Z2803,Z3859⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4127,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1418,(R Z2299 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u6 Z642 6),Z1629,Z2435,Z3413⟩,⟨(R (R Z870 u2 2) u26 26),(R (R Z1874 u5 5) u33 33),Z2719,Z3713⟩,⟨(R u7 Z1129 7),(R Z2060 u72 72),Z2840,Z3881⟩⟩,⟨⟨⟨(R u90 Z466 90),Z4144,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u29 Z1485 29),Z2337,Z3297⟩,⟨(R u7 Z691 7),Z1707,(R Z2482 u110 110),Z3489⟩,⟨(R Z977 u52 52),(R u6 Z1921 6),Z2758,Z3760⟩,⟨Z1174,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2890,Z4029⟩⟩,⟨⟨⟨Z532,Z4160,Z532,Z532⟩,(R u27 Z1539 27),Z2387,Z3314⟩,⟨(R u71 Z730 71),Z1751,(R (R Z2567 u52 52) u58 58),Z3579⟩,⟨(R Z1027 u5 5),(R u7 Z1974 7),Z2783,Z3823⟩,⟨(R Z1210 u72 72),(R (R Z2219 u105 105) u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4115,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u27 Z1384 27),Z2266,Z3199⟩,⟨Z580,Z1601,Z2416,Z3372⟩,⟨(R Z787 u72 72),Z1840,(R Z2695 u115 115),Z3656⟩,⟨(R u70 Z1099 70),(R Z2033 u8 8),Z2808,Z3863⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4131,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u29 Z1430 29),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3257⟩,⟨(R u6 Z650 6),Z1635,(R (R Z2456 u44 44) u64 64),Z3425⟩,⟨(R (R Z894 u66 66) u81 81),(R u97 Z1884 97),(R Z2725 u61 61),Z3722⟩,⟨(R u71 Z1144 71),(R u57 Z2070 57),(R Z2853 u115 115),Z3885⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4148,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1497,Z2342,Z3301⟩,⟨(R u7 Z700 7),(R u97 Z1720 97),Z2486,Z3510⟩,⟨Z989,(R u70 Z1935 70),Z2762,Z3764⟩,⟨(R Z1184 u8 8),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2898,Z4036⟩⟩,⟨⟨⟨Z554,Z4164,Z554,Z554⟩,Z1544,Z2392,Z3318⟩,⟨Z746,(R u97 Z1774 97),Z2586,Z3596⟩,⟨Z1057,(R u71 Z1988 71),Z2787,Z3827⟩,⟨(R u90 (R u89 Z1298 89) 90),Z2250,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4119,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1394,Z2270,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R Z602 u5 5),(R Z1612 u64 64),Z2421,Z3380⟩,⟨(R u1 Z795 1),Z1847,Z2699,Z3689⟩,⟨Z1105,Z2042,Z2815,Z3873⟩⟩,⟨⟨⟨Z425,Z4136,Z425,Z425⟩,(R (R u29 (R Z1450 u25 25) 29) u61 61),(R (R Z2328 u105 105) u125 125),(R Z3261 u125 125)⟩,⟨(R u70 Z664 70),Z1639,Z2466,Z3437⟩,⟨(R u27 Z909 27),(R u97 Z1895 97),(R Z2750 u125 125),Z3737⟩,⟨(R u71 Z1152 71),(R u57 Z2083 57),(R Z2858 u115 115),Z4020⟩⟩,⟨⟨⟨(R u27 Z493 27),Z4152,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1522,Z2348,Z3305⟩,⟨(R u71 Z714 71),(R u97 Z1725 97),(R u57 Z2506 57),Z3524⟩,⟨Z1001,(R u70 Z1947 70),Z2767,Z3778⟩,⟨Z1191,(R (R Z2191 u44 44) u59 59),Z2907,(R (R Z4042 u51 51) u115 115)⟩⟩,⟨⟨Z562,(R u29 Z1549 29),Z2396,Z3323⟩,⟨Z758,Z1799,(R (R Z2592 u113 113) u122 122),Z3616⟩,⟨(R u6 Z1067 6),(R u71 Z2000 71),Z2792,Z3831⟩,⟨(R u90 Z1307 90),Z2254,(R (R Z3099 u122 122) u123 123),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4106,Z141,Z141⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2259,Z3158⟩,⟨Z568,Z1570,Z2409,Z3335⟩,⟨Z772,Z1828,Z2688,Z3632⟩,⟨(R u6 Z1077 6),Z2016,Z2800,Z3840⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4124,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u90 Z1415 90),Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z633,Z1621,Z2430,Z3388⟩,⟨Z852,Z1852,Z2707,Z3708⟩,⟨(R u7 Z1124 7),Z2051,Z2834,Z3878⟩⟩,⟨⟨⟨(R u90 Z459 90),(R (R Z4141 u51 51) u115 115),(R u90 Z459 90),(R u90 Z459 90)⟩,Z1481,Z2334,Z3294⟩,⟨(R Z682 u110 110),Z1693,Z2479,Z3470⟩,⟨Z952,(R u6 Z1915 6),Z2755,Z3757⟩,⟨Z1163,(R (R Z2141 u44 44) u58 58),(R (R Z2884 u52 52) u64 64),(R (R Z4026 u51 51) u115 115)⟩⟩,⟨⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),(R (R Z4157 u51 51) u115 115),(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,(R u29 (R u27 Z1535 27) 29),Z2384,Z3310⟩,⟨(R u71 Z726 71),Z1736,(R (R Z2562 u52 52) u58 58),Z3575⟩,⟨(R u29 Z1013 29),(R u7 Z1967 7),Z2780,Z3806⟩,⟨Z1202,Z2214,(R u57 Z2926 57),Z4090⟩⟩⟩,⟨⟨⟨⟨Z187,Z4112,Z187,Z187⟩,(R u27 Z1381 27),Z2263,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z577,(R (R Z1586 u91 91) u93 93),Z2413,Z3351⟩,⟨Z781,Z1835,Z2692,Z3644⟩,⟨(R u70 Z1093 70),Z2023,Z2804,Z3860⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4128,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1419,(R Z2300 u61 61),Z3245⟩,⟨(R u6 Z644 6),Z1632,Z2437,Z3415⟩,⟨(R u90 Z882 90),(R (R Z1875 u5 5) u33 33),(R Z2721 u61 61),Z3716⟩,⟨(R u7 Z1130 7),(R Z2061 u72 72),Z2841,Z3882⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u73 73),Z4145,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R u29 Z1490 29),Z2339,Z3298⟩,⟨(R u7 Z694 7),Z1710,(R Z2483 u110 110),Z3491⟩,⟨Z978,(R u6 Z1923 6),Z2759,Z3761⟩,⟨Z1176,(R (R Z2165 u105 105) u110 110),Z2891,Z4030⟩⟩,⟨⟨⟨(R Z550 u44 44),Z4161,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1540 27),Z2388,Z3315⟩,⟨(R u71 Z732 71),(R (R (R Z1769 u3 3) u33 33) u51 51),Z2579,Z3589⟩,⟨Z1034,(R u7 Z1976 7),Z2784,Z3824⟩,⟨(R Z1212 u72 72),(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4116,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u27 Z1385 27),Z2267,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u29 Z590 29),(R Z1609 u64 64),Z2418,Z3373⟩,⟨(R Z789 u72 72),Z1841,(R Z2696 u115 115),Z3661⟩,⟨(R u70 Z1100 70),(R Z2034 u8 8),Z2809,Z3864⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4132,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u29 Z1431 29),(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u6 Z651 6),Z1636,(R (R Z2458 u44 44) u64 64),Z3432⟩,⟨Z898,Z1886,Z2729,Z3724⟩,⟨(R u71 Z1146 71),(R u57 Z2074 57),(R Z2854 u115 115),Z3886⟩⟩,⟨⟨⟨Z481,Z4149,Z481,Z481⟩,(R u90 Z1518 90),Z2343,Z3302⟩,⟨(R u7 Z701 7),(R u97 Z1721 97),(R Z2487 u110 110),Z3512⟩,⟨Z993,(R u70 Z1938 70),Z2764,Z3774⟩,⟨(R Z1186 u8 8),Z2170,Z2902,Z4038⟩⟩,⟨⟨⟨Z555,Z4165,Z555,Z555⟩,(R u29 (R u27 Z1545 27) 29),Z2393,Z3319⟩,⟨Z749,Z1777,(R (R Z2588 u113 113) u122 122),Z3613⟩,⟨(R u6 Z1060 6),(R u71 Z1993 71),Z2788,Z3828⟩,⟨(R u90 (R u89 Z1300 89) 90),Z2251,Z3095,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4120,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1395,Z2271,(R (R Z3210 u110 110) u122 122)⟩,⟨Z610,(R Z1613 u64 64),Z2422,Z3382⟩,⟨(R u1 Z804 1),Z1848,Z2700,Z3690⟩,⟨Z1110,Z2043,Z2820,Z3874⟩⟩,⟨⟨⟨Z428,Z4137,Z428,Z428⟩,(R (R u29 (R Z1451 u25 25) 29) u61 61),Z2330,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z667 70),(R u97 (R u65 Z1670 65) 97),Z2467,Z3441⟩,⟨(R (R Z921 u3 3) u51 51),(R Z1902 u69 69),(R (R Z2751 u113 113) u125 125),Z3742⟩,⟨(R u71 Z1153 71),(R Z2086 u33 33),Z2859,Z4021⟩⟩,⟨⟨⟨(R Z496 u3 3),(R (R Z4153 u51 51) u115 115),(R Z496 u3 3),(R Z496 u3 3)⟩,Z1523,Z2351,Z3306⟩,⟨(R u71 Z717 71),(R u97 Z1727 97),(R (R Z2511 u33 33) u51 51),Z3545⟩,⟨Z1002,(R u70 Z1950 70),Z2768,Z3780⟩,⟨Z1194,(R (R Z2193 u44 44) u59 59),Z2908,Z4043⟩⟩,⟨⟨Z563,(R u29 Z1550 29),Z2398,Z3327⟩,⟨(R Z760 u8 8),Z1800,Z2684,Z3617⟩,⟨(R u6 Z1069 6),(R u71 Z2002 71),Z2793,Z3833⟩,⟨(R u90 Z1312 90),Z2255,(R (R Z3100 u122 122) u123 123),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R (R Z4107 u51 51) u115 115),Z161,Z161⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2260,Z3178⟩,⟨Z571,(R (R Z1581 u91 91) u93 93),Z2410,Z3337⟩,⟨Z775,Z1830,Z2689,Z3635⟩,⟨(R u70 Z1086 70),Z2017,Z2801,Z3854⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4125,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u90 Z1416 90),Z2277,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z638 6),Z1623,Z2432,Z3390⟩,⟨Z858,Z1860,Z2710,Z3710⟩,⟨(R u7 Z1126 7),Z2054,Z2835,Z3879⟩⟩,⟨⟨⟨Z460,Z4142,Z460,Z460⟩,(R u29 Z1483 29),Z2335,Z3295⟩,⟨Z686,Z1704,Z2480,Z3472⟩,⟨(R Z973 u52 52),(R u6 Z1918 6),Z2756,Z3758⟩,⟨Z1168,(R Z2142 u58 58),(R (R Z2885 u52 52) u64 64),Z4027⟩⟩,⟨⟨⟨Z527,Z4158,Z527,Z527⟩,(R u29 Z1536 29),Z2385,Z3311⟩,⟨(R u71 Z727 71),(R Z1745 u66 66),(R (R Z2563 u52 52) u58 58),Z3577⟩,⟨(R u29 Z1019 29),(R u7 Z1968 7),Z2781,Z3817⟩,⟨Z1204,(R (R Z2217 u105 105) u123 123),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4113,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u27 Z1382 27),Z2264,(R (R Z3182 u61 61) u64 64)⟩,⟨Z578,Z1587,Z2414,Z3352⟩,⟨Z784,Z1837,Z2693,Z3645⟩,⟨(R u70 Z1095 70),Z2025,Z2805,Z3861⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4129,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1420,(R Z2301 u61 61),Z3246⟩,⟨(R u6 Z647 6),Z1633,Z2439,Z3417⟩,⟨(R u90 Z886 90),Z1880,(R Z2722 u61 61),Z3718⟩,⟨(R u71 Z1139 71),(R Z2062 u72 72),Z2846,Z3883⟩⟩,⟨⟨⟨Z474,Z4146,Z474,Z474⟩,(R u29 Z1491 29),Z2340,Z3299⟩,⟨(R u7 Z695 7),(R (R Z1716 u2 2) u33 33),(R Z2484 u110 110),Z3500⟩,⟨Z981,(R u6 Z1924 6),Z2760,Z3762⟩,⟨Z1178,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2895,Z4031⟩⟩,⟨⟨⟨(R Z551 u44 44),Z4162,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1541 27),Z2389,Z3316⟩,⟨Z735,(R (R (R Z1772 u3 3) u33 33) u51 51),Z2580,Z3591⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R u7 Z1977 7),Z2785,Z3825⟩,⟨(R Z1213 u72 72),(R Z2221 u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R Z4117 u51 51) u115 115),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1392,Z2268,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u29 Z596 29),(R Z1610 u64 64),Z2419,Z3375⟩,⟨(R Z790 u72 72),Z1842,(R Z2697 u115 115),Z3663⟩,⟨(R u70 Z1102 70),(R Z2035 u8 8),Z2810,Z3866⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4133,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u29 Z1436 29),(R (R Z2326 u110 110) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u6 Z653 6),Z1637,(R (R Z2460 u44 44) u64 64),Z3433⟩,⟨(R u27 Z900 27),(R u97 Z1889 97),(R (R Z2747 u113 113) u125 125),Z3733⟩,⟨(R u71 Z1148 71),(R u57 Z2076 57),(R Z2855 u115 115),Z4015⟩⟩,⟨⟨⟨(R u27 Z484 27),Z4150,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u90 Z1519 90),Z2345,Z3303⟩,⟨(R u7 Z704 7),(R u97 Z1722 97),(R u57 Z2493 57),Z3517⟩,⟨Z998,(R u70 Z1941 70),Z2765,Z3775⟩,⟨(R Z1187 u8 8),Z2183,Z2903,Z4039⟩⟩,⟨⟨⟨Z558,Z4166,Z558,Z558⟩,(R u29 (R u27 Z1546 27) 29),Z2394,Z3320⟩,⟨Z751,(R u97 Z1783 97),(R (R Z2589 u113 113) u122 122),Z3614⟩,⟨(R u6 Z1063 6),(R u71 Z1994 71),Z2790,Z3829⟩,⟨(R u90 (R u89 Z1301 89) 90),Z2252,Z3097,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4121,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u90 Z1412 90),Z2273,Z3211⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z1617,Z2424,Z3384⟩,⟨(R u1 Z808 1),Z1849,Z2703,Z3696⟩,⟨(R u7 Z1116 7),Z2045,Z2821,Z3875⟩⟩,⟨⟨⟨Z434,Z4138,Z434,Z434⟩,(R (R u29 Z1452 29) u61 61),Z2331,Z3291⟩,⟨(R u70 Z670 70),(R u97 (R u65 Z1673 65) 97),Z2468,Z3445⟩,⟨(R (R (R (R Z948 u67 67) u81 81) u91 91) u115 115),Z1905,(R (R Z2752 u113 113) u125 125),Z3746⟩,⟨(R u71 Z1155 71),Z2117,Z2863,Z4022⟩⟩,⟨⟨⟨Z507,(R (R Z4154 u51 51) u115 115),Z507,Z507⟩,(R u90 Z1525 90),Z2354,Z3307⟩,⟨(R u71 Z720 71),Z1730,Z2541,Z3546⟩,⟨Z1003,(R Z1952 u110 110),Z2770,Z3782⟩,⟨Z1196,(R (R Z2194 u44 44) u59 59),Z2909,Z4044⟩⟩,⟨⟨Z564,(R u27 Z1552 27),Z2399,Z3328⟩,⟨(R Z761 u8 8),(R (R Z1820 u44 44) u52 52),Z2685,Z3618⟩,⟨(R u6 Z1071 6),(R u71 Z2003 71),Z2794,Z3835⟩,⟨(R (R u90 Z1321 90) u122 122),Z2256,(R (R Z3101 u122 122) u123 123),Z4103⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
