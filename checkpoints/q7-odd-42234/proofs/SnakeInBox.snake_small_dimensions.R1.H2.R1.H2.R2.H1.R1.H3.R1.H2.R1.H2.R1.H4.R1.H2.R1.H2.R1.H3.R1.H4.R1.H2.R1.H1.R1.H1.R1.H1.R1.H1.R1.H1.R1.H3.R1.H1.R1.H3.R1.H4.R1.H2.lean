import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s2458692 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 102264782405656) (lf 29140078370853) (lf 29140078370853)) (lf 4362592303) (lf 6376087583)) (node (node (lf 1695889) (lf 3506485) (lf 1695889) (lf 1695889)) (lf 1400875) (lf 13758931139) (lf 1892455)) (node (node (lf 87421443301523) (lf 3359079) (lf 87421443301523) (lf 87421443301523)) (lf 11879702697) (lf 15906480325) (lf 1630363545496207402)) (node (node (lf 2214846487) (lf 14630821978) (lf 2214846487) (lf 2214846487)) (lf 1116998273120665752) (lf 5570617367) (lf 1859795))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 126455112319016) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 141302345490593)) (node (node (lf 1712273) (lf 3375425) (lf 1712273) (lf 1712273)) (lf 7315234859) (lf 12027736546106338197510) (lf 131407143526567)) (node (node (lf 119309428007061) (lf 3391859) (lf 119309428007061) (lf 119309428007061)) (lf 3959840787) (lf 14966972619) (lf 16980484301)) (node (node (lf 12819095703) (lf 11274616839) (lf 12819095703) (lf 12819095703)) (lf 9224227824150620029098) (lf 16711884953) (lf 136904835801273))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 125356808634426) (lf 127004935774371) (lf 127004935774371)) (lf 106115557171361) (lf 811043)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 15638143173) (lf 1621353597059760168)) (node (node (lf 102815008792731) (lf 3391869) (lf 102815008792731) (lf 102815008792731)) (lf 101716973740181) (lf 1843409) (lf 17248936173)) (node (node (lf 123705863954585) (lf 15435874311) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 9224371956382669815962) (lf 140754468946156))) (node (node (node (lf 1286277) (lf 3309863) (lf 1286277) (lf 1286277)) (node (lf 10920940888539839889416) (lf 138552693194836) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 5033746499) (lf 13134550210374361710628)) (node (node (lf 99516339658901) (lf 3391835) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 120410416439491) (lf 136904835899561)) (node (node (lf 237595) (lf 1187845) (lf 237595) (lf 237595)) (lf 170428463366166) (lf 981901281160872082) (lf 1153052362330144944)) (node (node (lf 3422871587) (lf 14227767313) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 8389304349) (lf 141304224555201)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 123155503644696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592287) (lf 123710025195679)) (node (node (lf 1433759) (lf 3424567) (lf 1433759) (lf 1433759)) (lf 3959775267) (lf 125907840311491) (lf 61029808365607)) (node (node (lf 1253401) (lf 3539303) (lf 1253401) (lf 1253401)) (lf 12953460909) (lf 7449747535) (lf 1941613)) (node (node (lf 4228112411) (lf 15301910628) (lf 4228112411) (lf 4228112411)) (lf 34638576115755) (lf 188021991850006) (lf 16712130791))) (node (node (node (lf 565253) (lf 3358995) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 105565196386356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441187619047702560) (lf 1153045214564843680)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (lf 4094009381) (lf 127007486173379) (lf 135805189808295)) (node (node (lf 7969822190145161576596) (lf 3539315) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824099) (lf 16040845519) (lf 1135037413527748780)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 9224227823600260169882) (lf 6376087579) (lf 1121531562716496056))) (node (node (node (lf 9740061023700435124228) (lf 3178785) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035923583082487942) (lf 116561118134336) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197728417) (lf 15504007363)) (node (node (lf 46731190542357) (lf 3375445) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 1044949476048404616) (lf 15638257893)) (node (node (lf 120409073885339) (lf 3539325) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 5704933443) (lf 17248936145)) (node (node (lf 123708011454621) (lf 16912449543) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 6510305309) (lf 140754468831420))) (node (node (node (lf 1679517) (lf 3162411) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 136354072559706) (lf 101716168335525) (lf 101716168335525)) (lf 14161584323) (lf 128108474425541)) (node (node (lf 6641530511650192507012) (lf 3318163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 1679437) (lf 1908905)) (node (node (lf 4093878293) (lf 10201636888) (lf 4093878293) (lf 4093878293)) (lf 136902151184565) (lf 46734814781461) (lf 1153051262549885104)) (node (node (lf 11208532131) (lf 15033171985) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 6510338139) (lf 17248821441)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 138548666662936) (lf 99517145063587) (lf 99517145063587)) (lf 516143) (lf 122610177917086)) (node (node (lf 1187857) (lf 3359035) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 15369674949) (lf 13208364209916567371814)) (node (node (lf 1261021641035644936) (lf 3359083) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 434227) (lf 6375989319) (lf 8389501005)) (node (node (lf 6375858207) (lf 16644087928) (lf 6375858207) (lf 6375858207)) (lf 11584834534455803985946) (lf 136904298930389) (lf 25233924200))) (node (node (node (lf 1613957) (lf 3195157) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 125356405981236) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744829) (lf 6913040483)) (node (node (lf 82814444134824463330082835) (lf 3162439) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11611234469) (lf 15637995717) (lf 9076843046387410583718)) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (lf 33538661834789) (lf 14027448525) (lf 7449927727)) (node (node (lf 35736342732825) (lf 14227767303) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 50033349713947) (lf 16980598971))) (node (node (node (lf 368657) (lf 3424547) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 126456722931776) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933595545760) (lf 57731139264549)) (node (node (lf 83418980732527781374738436) (lf 3490133) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243499) (lf 1663051) (lf 15638257833)) (node (node (lf 120409073868947) (lf 3441023) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 679955) (lf 15906709681)) (node (node (lf 8265006124671624773776) (lf 11274616849) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714816837451367415836) (lf 8389353549) (lf 25636356158))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 136354475212896) (lf 101716705222821) (lf 101716705222821)) (lf 15235342531) (lf 130307766132933)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 630853) (lf 7449976875)) (node (node (lf 10537361557) (lf 12080685108) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 117112149942421) (lf 203416228479026)) (node (node (lf 11476983971) (lf 15435874321) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 6510338127) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 116559507521576) (lf 125906229436579) (lf 125906229436579)) (lf 105565935583406) (lf 123710025179345)) (node (node (lf 663569) (lf 3522875) (lf 663569) (lf 663569)) (lf 1417261) (lf 5302181955) (lf 135805726957799)) (node (node (lf 119307817394327) (lf 3342701) (lf 119307817394327) (lf 119307817394327)) (lf 483379) (lf 14027448519) (lf 13429788191944442740780)) (node (node (lf 14966595743) (lf 1105937) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 136903762026649) (lf 25233924200))) (node (node (node (lf 319495) (lf 3408153) (lf 319495) (lf 319495)) (node (lf 6912532515) (lf 105565599039546) (lf 6912532515) (lf 6912532515)) (lf 106115691323553) (lf 843875)) (node (node (lf 14161191059) (lf 3162443) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 14564253833) (lf 66527500755045)) (node (node (lf 10404224882845128286226) (lf 3539321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387137825643986964) (lf 15101206735) (lf 7449927727)) (node (node (lf 87046200935750735069642768) (lf 15033171975) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860085) (lf 999919527894007962) (lf 8389500989))) (node (node (node (lf 9887797121271134814212) (lf 3227941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 123159530176596) (lf 26940786647049) (lf 26940786647049)) (lf 1597507) (lf 57731139018789)) (node (node (lf 117108257235091) (lf 3473751) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 6107521091) (lf 16712016101)) (node (node (lf 1286173) (lf 57349) (lf 1286173) (lf 1286173)) (lf 4228177943) (lf 14295916739) (lf 17248886993)) (node (node (lf 2885984291) (lf 12482723857) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 6510256157) (lf 141304224751841))) (node (node (node (lf 647215) (lf 3375413) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 138553766936676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042021443) (lf 1062977070778040484)) (node (node (lf 2080579607) (lf 3391845) (lf 2080579607) (lf 2080579607)) (lf 11215908654132681342992) (lf 13758980293) (lf 7449894955)) (node (node (lf 12684861589) (lf 12885991488) (lf 12684861589) (lf 12684861589)) (lf 864792845361676440) (lf 972894631594852500) (lf 2023603)) (node (node (lf 1351717) (lf 16912449553) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 6510338079) (lf 3293443))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 105563317338136) (lf 55528357437477) (lf 55528357437477)) (lf 4362592287) (lf 778319)) (node (node (lf 1302663) (lf 3522869) (lf 1302663) (lf 1302663)) (lf 3959791659) (lf 14295802051) (lf 61029942616103)) (node (node (lf 83573018345606) (lf 3408231) (lf 83573018345606) (lf 83573018345606)) (lf 12953460911) (lf 1062963875027697860) (lf 1630363545496010794)) (node (node (lf 4228128799) (lf 15033171973) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 6375923735) (lf 1859763))) (node (node (node (lf 73733) (lf 3260687) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 136350717116456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356260913) (lf 1153045214564909264)) (node (node (lf 1204243) (lf 3408193) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 13893165251) (lf 135805726941383)) (node (node (lf 101715631349897) (lf 3424627) (lf 101715631349897) (lf 101715631349897)) (lf 12550840499) (lf 16040714443) (lf 16980484269)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 9224227824150620029082) (lf 1117015867454554264) (lf 1153058410315186392))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 126456320278586) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728441) (lf 15504023779)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486564) (lf 15637979273) (lf 1621361843598295080)) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447589) (lf 1728595) (lf 16040960209)) (node (node (lf 123708011454623) (lf 15436144742) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 6510305365) (lf 1153060609606910140))) (node (node (node (lf 1417349) (lf 3408169) (lf 1417349) (lf 1417349)) (node (lf 10920940892388331929608) (lf 123159932829786) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 6644359235) (lf 13134568224772871192612)) (node (node (lf 117108525703317) (lf 3490139) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 113263389532354) (lf 15638241449)) (node (node (lf 2214830101) (lf 1089553) (lf 2214830101) (lf 2214830101)) (lf 1396149972701069334) (lf 1744981) (lf 1071986469257216176)) (node (node (lf 3422904355) (lf 14228267092) (lf 3422904355) (lf 3422904355)) (lf 139100906021021) (lf 12839366270349736509468) (lf 17249018081)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 125354526933016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 516155) (lf 123160269373646)) (node (node (lf 1695903) (lf 3473719) (lf 1695903) (lf 1695903)) (lf 10994520702001000833058) (lf 125908377182403) (lf 56631493189671)) (node (node (lf 18143619768341) (lf 3178857) (lf 18143619768341) (lf 18143619768341)) (lf 12953460905) (lf 5302214727) (lf 8389501029)) (node (node (lf 6375596059) (lf 15435874309) (lf 6375596059) (lf 6375596059)) (lf 34638576050203) (lf 188022797156374) (lf 16645021926))) (node (node (node (lf 1122437) (lf 3391763) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 116560312827956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806208975238779502624) (lf 9445746397715736690848)) (node (node (lf 5570207763) (lf 3178821) (lf 5570207763) (lf 5570207763)) (lf 7315234853) (lf 1035941177349128326) (lf 9076870068535266394310)) (node (node (lf 7969822186296669536392) (lf 3252619) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824083) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 35736342749209) (lf 12483354682) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 6107586635) (lf 9445854497302006923448))) (node (node (node (lf 11342651529) (lf 3211553) (lf 11342651529) (lf 11342651529)) (node (lf 1035923583015338118) (lf 119859653066816) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115288670369) (lf 15504007331)) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (lf 4228259887) (lf 1044953874094915720) (lf 128108608659625)) (node (node (lf 102815008776339) (lf 3359103) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 5704933395) (lf 17248936113)) (node (node (lf 123708011454617) (lf 16912539772) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 6107603021) (lf 7449862207))) (node (node (node (lf 1679533) (lf 3195179) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 138553095848026) (lf 92919941079177) (lf 92919941079177)) (lf 15235326147) (lf 130307497681093)) (node (node (lf 7822122132367603810436) (lf 3375457) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452263) (lf 5167996997) (lf 16712016041)) (node (node (lf 237589) (lf 11274616837) (lf 237589) (lf 237589)) (lf 101716973658265) (lf 5704818709) (lf 811091)) (node (node (lf 11476967587) (lf 15033573472) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 53332690034767) (lf 1157563659344150720)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 98967321215016) (lf 125905424130211) (lf 125905424130211)) (lf 516127) (lf 1843297)) (node (node (lf 139273) (lf 3391803) (lf 139273) (lf 139273)) (lf 95669055742114) (lf 125908377247941) (lf 13208337187768711561254)) (node (node (lf 1261025489527685128) (lf 3391851) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3959857203) (lf 7449731143) (lf 8389500973)) (node (node (lf 10805829787) (lf 16912449541) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 123709622493337) (lf 3080313))) (node (node (node (lf 1105927) (lf 3227925) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 126455917625396) (lf 3154452519) (lf 3154452519)) (lf 106115691389105) (lf 827491)) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 13356277897) (lf 9076870068535266164902)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (lf 29140480991253) (lf 14027448525) (lf 909391)) (node (node (lf 53330676293661) (lf 14228185172) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 12765570287405265141786) (lf 16846119099))) (node (node (node (lf 630801) (lf 3457315) (lf 630801) (lf 630801)) (node (lf 57727112241189) (lf 136352327729216) (lf 57727112241189) (lf 57727112241189)) (lf 9445602264933595480224) (lf 59930162520101)) (node (node (lf 83418980840616371454885892) (lf 3359063) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449468971) (lf 6107537483) (lf 16712016103)) (node (node (lf 837756402579759250) (lf 3473791) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228276263) (lf 6107586627) (lf 17248919761)) (node (node (lf 8265006124671490523280) (lf 11275477032) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187765) (lf 8389353501) (lf 210014103650366))) (node (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (node (lf 101716705222793) (lf 138553498501216) (lf 101716705222793) (lf 101716705222793)) (lf 14161633475) (lf 128108474179749)) (node (node (lf 1677910035) (lf 3514795) (lf 1677910035) (lf 1677910035)) (lf 35737416622121) (lf 7315497029) (lf 7315677227)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 119311307415701) (lf 2056439)) (node (node (lf 12013854883) (lf 15436226662) (lf 12013854883) (lf 12013854883)) (lf 7084401006900703232156) (lf 794719) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 119858042454056) (lf 99517413531813) (lf 99517413531813)) (lf 105565935583390) (lf 141302345490649)) (node (node (lf 1187977) (lf 3178813) (lf 1187977) (lf 1187977)) (lf 3288703019) (lf 56630151012419) (lf 131407277777063)) (node (node (lf 101715631349909) (lf 3285391) (lf 101715631349909) (lf 101715631349909)) (lf 417827) (lf 14966989007) (lf 16980484325)) (node (node (lf 10671579287) (lf 1187975) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 16711950553) (lf 141303956300009))) (node (node (node (lf 581639) (lf 3424537) (lf 581639) (lf 581639)) (node (lf 6912598055) (lf 116560715481146) (lf 6912598055) (lf 6912598055)) (lf 141300197744817) (lf 6913024067)) (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 14564335813) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 15101206733) (lf 16040911055)) (node (node (lf 87046201075363972919820304) (lf 15033491552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860077) (lf 1126021967331868826) (lf 208915598770236))) (node (node (node (lf 1286289) (lf 3309861) (lf 1286289) (lf 1286289)) (node (lf 57727649128485) (lf 125358553464916) (lf 57727649128485) (lf 57727649128485)) (lf 4765294659) (lf 59930162274341)) (node (node (lf 99516339626131) (lf 3490135) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 12175256455500821782594) (lf 1908965)) (node (node (lf 2214830107) (lf 1105925) (lf 2214830107) (lf 2214830107)) (lf 170428463464486) (lf 14295916691) (lf 17248886961)) (node (node (lf 3422855203) (lf 12483436602) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 8389402701) (lf 141304224751809))) (node (node (node (lf 9961593105864873607174) (lf 3391797) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 136354877866086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 1044961022799544484)) (node (node (lf 204823) (lf 3424613) (lf 204823) (lf 204823)) (lf 106114751783085) (lf 15906480331) (lf 7449698347)) (node (node (lf 846764701413228692) (lf 14227767301) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116998273120764072) (lf 117112082825364) (lf 2056419)) (node (node (lf 29139809902627) (lf 16912621692) (lf 29139809902627) (lf 29139809902627)) (lf 4362592315) (lf 778331) (lf 3326211))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 116558433779736) (lf 55528894308389) (lf 55528894308389)) (lf 532543) (lf 778271)) (node (node (lf 1433735) (lf 3359031) (lf 1433735) (lf 1433735)) (lf 3154468899) (lf 15369543875) (lf 57731273252903)) (node (node (lf 86871620378758) (lf 3424615) (lf 86871620378758) (lf 86871620378758)) (lf 106114751766697) (lf 1695823) (lf 1630362445313294378)) (node (node (lf 6375612447) (lf 15033475168) (lf 6375612447) (lf 6375612447)) (lf 34638710399019) (lf 188022797254726) (lf 1728691))) (node (node (node (lf 172037) (lf 3293455) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 138549740404776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221944865) (lf 1013431976446263456)) (node (node (lf 1543675923) (lf 3440961) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 15503777987) (lf 135805726941351)) (node (node (lf 6789122479188201341064) (lf 3473779) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170915) (lf 14966972615) (lf 139104127590605)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 9224227824150619963546) (lf 1794139) (lf 1153058410315186360))) (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 136351925076026) (lf 127005338427555) (lf 127005338427555)) (lf 106115557105825) (lf 15369789635)) (node (node (lf 46732801122323) (lf 3211601) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 1044953874766020804) (lf 15638257893)) (node (node (lf 102814874558611) (lf 3441021) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 696403) (lf 16040960177)) (node (node (lf 106113677893785) (lf 16643981319) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 6510305357) (lf 140754468946108))) (node (node (node (lf 1679493) (lf 3457321) (lf 1679493) (lf 1679493)) (node (lf 10920940892388331913224) (lf 125358956118106) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 13356277955) (lf 13134568226422339960868)) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 119860593524939) (lf 2040041)) (node (node (lf 4093911069) (lf 1187973) (lf 4093911069) (lf 4093911069)) (lf 106115288703145) (lf 5704933445) (lf 1153052362329948336)) (node (node (lf 6644129827) (lf 14630469649) (lf 6644129827) (lf 6644129827)) (lf 106115557138605) (lf 12839492374438240419868) (lf 17249018049)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 126454038577176) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 4228341807) (lf 123160269373598)) (node (node (lf 1695919) (lf 3506487) (lf 1695919) (lf 1695919)) (lf 102816082665643) (lf 14295867589) (lf 61029808136231)) (node (node (lf 13745439023113) (lf 3211625) (lf 13745439023113) (lf 13745439023113)) (lf 7084346957107568115856) (lf 6375989323) (lf 7315693645)) (node (node (lf 4228112407) (lf 15436128358) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051498) (lf 1540282755110715414) (lf 2039929))) (node (node (node (lf 1220741) (lf 3522835) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (lf 1441187619047604256) (lf 1153045214162190496)) (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 14027382981) (lf 9076870068535266394278)) (node (node (lf 7969822190145161576584) (lf 3375481) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 837768498751226002) (lf 1712209) (lf 909415)) (node (node (lf 53328528793625) (lf 12885426183) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 6107586587) (lf 1153058409375531192))) (node (node (node (lf 6198790635083801870468) (lf 3277089) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 123158187999296) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 1035953273856082082)) (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (lf 7449485359) (lf 1044953874766020744) (lf 16712016103)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 745555) (lf 16040730801)) (node (node (lf 7084274890716363292816) (lf 10200743953) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 8389353557) (lf 25636487262))) (node (node (node (lf 918828892453732484) (lf 3244331) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 125359358771296) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 130307497681061)) (node (node (lf 7822230220957683957892) (lf 3408225) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 630859) (lf 7449976931)) (node (node (lf 499741) (lf 11275378728) (lf 499741) (lf 499741)) (lf 136901614280873) (lf 1531270608053633044) (lf 811059)) (node (node (lf 12013838499) (lf 15301640209) (lf 12013838499) (lf 12013838499)) (lf 139101174472861) (lf 6510338139) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 102265856147496) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405487) (lf 6510338081)) (node (node (lf 270353) (lf 3440955) (lf 270353) (lf 270353)) (lf 102266259734699) (lf 8412670172895966150788) (lf 13208364209916567142438)) (node (node (lf 1261025489527668744) (lf 3441003) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3557187619) (lf 7449862223) (lf 68726792429645)) (node (node (lf 10805829783) (lf 16912523388) (lf 10805829783) (lf 10805829783)) (lf 11584834533905444192282) (lf 16711885013) (lf 25233924200))) (node (node (node (lf 73735) (lf 3277077) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 136351522422836) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389089) (lf 6778806339)) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 14564335815) (lf 9076870067985174806694)) (node (node (lf 50031738740763) (lf 3473785) (lf 50031738740763) (lf 50031738740763)) (lf 1387141674136125476) (lf 15101206735) (lf 909359)) (node (node (lf 53330676293657) (lf 14630469639) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504365) (lf 122610245066907) (lf 138555311210682))) (node (node (node (lf 368669) (lf 3178789) (lf 368669) (lf 368669)) (node (lf 26940786663433) (lf 138551351017536) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933327044768) (lf 55531981545509)) (node (node (lf 86321931657363) (lf 3408215) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 5302214723) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 3506559) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228276247) (lf 6107586579) (lf 17248919729)) (node (node (lf 1335331) (lf 12080021521) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 6510256205) (lf 210014103650366))) (node (node (node (lf 385055) (lf 3260721) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 126459138850916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8338874188302428700867) (lf 130307497435301)) (node (node (lf 1677910035) (lf 3539297) (lf 1677910035) (lf 1677910035)) (lf 35737416605737) (lf 893005) (lf 7315480619)) (node (node (lf 10805813397) (lf 12483338298) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 118761551708356) (lf 2023651)) (node (node (lf 15235113123) (lf 16643981329) (lf 15235113123) (lf 15235113123)) (lf 9298010295745849426076) (lf 6510338079) (lf 3227907)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 123156577386536) (lf 125905692598437) (lf 125905692598437)) (lf 105565935485086) (lf 141302345490641)) (node (node (lf 1319057) (lf 3277117) (lf 1319057) (lf 1319057)) (lf 3020251173) (lf 6912794691) (lf 135805324288167)) (node (node (lf 119307817394325) (lf 3482023) (lf 119307817394325) (lf 119307817394325)) (lf 417811) (lf 16040730831) (lf 15906676941)) (node (node (lf 12819095707) (lf 10200743943) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 15101272217) (lf 141303956185305))) (node (node (node (lf 1122439) (lf 3490073) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 119859250413626) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744801) (lf 6913024035)) (node (node (lf 12013756563) (lf 3244363) (lf 12013756563) (lf 12013756563)) (lf 12684992677) (lf 15638077637) (lf 66527500754985)) (node (node (lf 10404369013426501156891) (lf 3219847) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1387141674136010772) (lf 1712333) (lf 16040911023)) (node (node (lf 123705863954589) (lf 15301640199) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860061) (lf 1126021967331803290) (lf 141304224768237))) (node (node (node (lf 1417361) (lf 3162407) (lf 1417361) (lf 1417361)) (node (lf 10920688686960707141640) (lf 126458065109076) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5033730115) (lf 13134568226422340206660)) (node (node (lf 117108525670547) (lf 3539287) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 120410416455883) (lf 15638241449)) (node (node (lf 1946378261) (lf 1089543) (lf 1946378261) (lf 1946378261)) (lf 170428463464470) (lf 14698569923) (lf 17248690353)) (node (node (lf 6644080675) (lf 12885426193) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 8389402653) (lf 17249050849))) (node (node (node (lf 1302673) (lf 3424565) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 138553901154406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953868503918561476612) (lf 1062975421309026468)) (node (node (lf 188435) (lf 3457381) (lf 188435) (lf 188435)) (lf 11879702701) (lf 14027432133) (lf 6644391979)) (node (node (lf 1302559) (lf 14228168788) (lf 1302559) (lf 1302559)) (lf 1116998273120764056) (lf 118761551593620) (lf 2056403)) (node (node (lf 55528088969251) (lf 92369177608216) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 6376087583) (lf 3350935))))) (node (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 119856968712216) (lf 55528894341157) (lf 55528894341157)) (lf 4362592303) (lf 123710025195727)) (node (node (lf 1695879) (lf 3408183) (lf 1695879) (lf 1695879)) (lf 3959808043) (lf 117111747289283) (lf 61029808365639)) (node (node (lf 86871553228934) (lf 3457383) (lf 86871553228934) (lf 86871553228934)) (lf 11879686313) (lf 5436465227) (lf 1630363544824922154)) (node (node (lf 2080595991) (lf 15301640197) (lf 2080595991) (lf 2080595991)) (lf 33539064422427) (lf 188022797254678) (lf 1126035161941164210))) (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 102266661453876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441187619047702576) (lf 1153045214564909216)) (node (node (lf 1812111379) (lf 3522881) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 15503843527) (lf 131407143297191)) (node (node (lf 7969714099905612644488) (lf 3506547) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170899) (lf 16040714439) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 12080701492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224218816401005428890) (lf 6376087627) (lf 1153058410315055288))) (node (node (node (lf 9739988966106397196292) (lf 3277083) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783718705347707014) (lf 138550948364346) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728433) (lf 15369789603)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (lf 3288719403) (lf 972891882010476680) (lf 136904835916005)) (node (node (lf 120407060603027) (lf 3473789) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 6107603027) (lf 17248936169)) (node (node (lf 123705863938201) (lf 16644104312) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 8389402715) (lf 139105000063164))) (node (node (node (lf 1417373) (lf 3522857) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 126458467762266) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 130307766132963)) (node (node (lf 117110136348821) (lf 3342685) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 119860593516738) (lf 16712016041)) (node (node (lf 270365) (lf 10200743941) (lf 270365) (lf 270365)) (lf 106115288703129) (lf 5704933397) (lf 1153052362061512880)) (node (node (lf 87650737709102135901454371) (lf 14630920282) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138589) (lf 1826911) (lf 141303956119745)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 136349643374616) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 123160269275294)) (node (node (lf 927837191354318982) (lf 3522871) (lf 927837191354318982) (lf 927837191354318982)) (lf 102815948431523) (lf 15369609413) (lf 13208364209916567371846)) (node (node (lf 1261025489527685140) (lf 3228009) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1466419) (lf 7449731147) (lf 7315693613)) (node (node (lf 6375596055) (lf 16643981317) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051482) (lf 15101272277) (lf 25233924200))) (node (node (node (lf 1351813) (lf 3178773) (lf 1351813) (lf 1351813)) (node (lf 2751782947) (lf 123157382692916) (lf 2751782947) (lf 2751782947)) (lf 1441187618913386528) (lf 1859683)) (node (node (lf 3422740499) (lf 3342661) (lf 3422740499) (lf 3422740499)) (lf 11879686315) (lf 14564253893) (lf 8781695141208057757862)) (node (node (lf 7969822190145161560200) (lf 3408249) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482805) (lf 1513254010252525584) (lf 7449927759)) (node (node (lf 53330676293663) (lf 12886007872) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026797) (lf 6107521051) (lf 16980599003))) (node (node (node (lf 237585) (lf 3391779) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 125357211287616) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595545776) (lf 1876069)) (node (node (lf 83417800140907063963435012) (lf 3473749) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3154468903) (lf 1044953874766004360) (lf 1908967)) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 680003) (lf 17248919785)) (node (node (lf 8264866511433774596240) (lf 10201735192) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714830349899919622172) (lf 6107602973) (lf 25636487230))) (node (node (node (lf 253969) (lf 3309867) (lf 253969) (lf 253969)) (node (lf 101716168335497) (lf 126458870415456) (lf 101716168335497) (lf 101716168335497)) (lf 14161600707) (lf 125909316706469)) (node (node (lf 7822230220957885309060) (lf 3440993) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8781505959783715651750) (lf 7315497035) (lf 7449976907)) (node (node (lf 10805813403) (lf 12080021509) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 119311307530389) (lf 679987)) (node (node (lf 15235063971) (lf 15302008932) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 53332690034719) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 105564391079976) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 1585320401457250336)) (node (node (lf 401425) (lf 3506491) (lf 401425) (lf 401425)) (lf 102266125508770) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 119307280507029) (lf 3457387) (lf 119307280507029) (lf 119307280507029)) (lf 3557187603) (lf 14027448523) (lf 68726792429613)) (node (node (lf 12819112095) (lf 1187847) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 14564368537) (lf 25233924200))) (node (node (node (lf 188423) (lf 3375385) (lf 188423) (lf 188423)) (node (lf 6912548903) (lf 138550545711156) (lf 6912548903) (lf 6912548903)) (lf 141300197744825) (lf 6778806307)) (node (node (lf 12013707411) (lf 3342663) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 14027382921) (lf 1908841)) (node (node (lf 50031738707987) (lf 3506553) (lf 50031738707987) (lf 50031738707987)) (lf 1387141674136125460) (lf 1712335) (lf 7449927759)) (node (node (lf 87045020344130017658339344) (lf 14630838362) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504349) (lf 1126021967331868874) (lf 2072701))) (node (node (node (lf 630829) (lf 3195173) (lf 630829) (lf 630829)) (node (lf 57727649128487) (lf 119860995244116) (lf 57727649128487) (lf 57727649128487)) (lf 9445602263833815416992) (lf 59930430971941)) (node (node (lf 99516071190675) (lf 3424599) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 6107553867) (lf 15638257833)) (node (node (lf 981886983952621714) (lf 3539327) (lf 981886983952621714) (lf 981886983952621714)) (lf 3422871575) (lf 14698586323) (lf 15906513073)) (node (node (lf 2617548835) (lf 12080783412) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 8389402709) (lf 17249050873))) (node (node (node (lf 647199) (lf 3309873) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 136354743648356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 1062977070778040516)) (node (node (lf 2080579607) (lf 3375461) (lf 2080579607) (lf 2080579607)) (lf 11215841098488869093392) (lf 14027432139) (lf 7449894987)) (node (node (lf 12684894365) (lf 12885426181) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 118761551708308) (lf 2023635)) (node (node (lf 8338730055520019054755) (lf 16644186232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808193998979228) (lf 6510338127) (lf 3260675)))) (node (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 125355600674856) (lf 125906229469349) (lf 125906229469349)) (lf 105015844126878) (lf 123710025113761)) (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (lf 4094009387) (lf 6912860231) (lf 131407143526599)) (node (node (lf 101715094446217) (lf 3359091) (lf 101715094446217) (lf 101715094446217)) (lf 3959840803) (lf 13893198023) (lf 15906676909)) (node (node (lf 14966579355) (lf 10201653272) (lf 14966579355) (lf 14966579355)) (lf 7010609527555859234970) (lf 136904298930329) (lf 141303956054201))) (node (node (node (lf 1237127) (lf 3522841) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 123157785346106) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171377) (lf 811075)) (node (node (lf 7748434236364146507923) (lf 3293515) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218149) (lf 14027366537) (lf 66527500738601)) (node (node (lf 87421711769747) (lf 3375485) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447603) (lf 15101206733) (lf 131407076245678)) (node (node (lf 106113677910169) (lf 15301927012) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 1126020317460381850) (lf 141304224653501))) (node (node (node (lf 1679505) (lf 3227943) (lf 1679505) (lf 1679505)) (node (lf 10920940892388331929636) (lf 136353669906516) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 5570601027) (lf 13134568226422340206628)) (node (node (lf 117110136283283) (lf 3359067) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 120410282221763) (lf 16712016101)) (node (node (lf 4093878299) (lf 1106053) (lf 4093878299) (lf 4093878299)) (lf 170427658059798) (lf 14698569875) (lf 1153052362330144976)) (node (node (lf 2886000675) (lf 12886089792) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 8389304397) (lf 17249050817))) (node (node (node (lf 1433745) (lf 3473717) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 138555109113976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953940561512599404548) (lf 1062977070777794724)) (node (node (lf 253975) (lf 3539301) (lf 253975) (lf 253975)) (lf 106114751783081) (lf 15906513101) (lf 1630363545496207434)) (node (node (lf 2214846491) (lf 14630469637) (lf 2214846491) (lf 2214846491)) (lf 1116994424494424216) (lf 6376022039) (lf 2056371)) (node (node (lf 55528894275619) (lf 98966247473176) (lf 55528894275619) (lf 55528894275619)) (lf 4362592315) (lf 6376087631) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2458692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc4a588cb11f22ddc4bd80e518172c1c5c9c72b163710143e74b078052009c58d89870d7e19845838b5f8c5e08b43564b1b92b6008432184910d5619ec2bc84a50432156c00f4aa78d7e1af44c3898b0c86124433d85790432156c2ac801e91fb202446985848f3b2c9449f479b931e1e743cd896f01f6259c013802516be2a9c3c4898b06220ce443f88811006201447e88d1182e1eb435b8b1b18152a9e07d89670f3625bc5538b5f804e00941ba837712ee25ac188833910f622043ff880510c623445c98c170f461e244c58237080a2d7a60bc59917992e4e01380230d6e2e4a609c6df0f511e764c7879d0fc6260a3cecc130f393056404894b1791304e3cd896f004e0094188833910f23046404894b181f17cc5bc4c0d929a23da5bcc4050fa1235e57f8584919f24cc46b479b81f6259c1b7802700461e6c4bb8b7917ea1adc6068bb70f12303c4c5897b16ee232c46787ff1006218c47e8b1b130e1b844b5823704c1303607d85a112cd2fd62d087ac973725344694b798f361e763f289768f371e6c3ce4aa78b421e9a3cec0fb12ce0dbc3ce8405154e260c2cf87a7181e25ec5bb88cf100623f46064aa786de2f24553894b0f4e20246078bf48f3b1eb42028aa68f372e6c3cd879d16f12f462d087a8973703ec4b3836f080a2a9c3d48c0f12f62ddc464880912962f42553c5990b3e25ec4c18b77154e2f225bccb590da62e6c5bc4b9397260982607c0e515cd2fce57488f696f31adc36f86d317e62de2606c6b70d9a1b64604cc091315302e36f898697e7262c5f9898698132c6c4c34c078cc6261a602c21f0dba19e25ffc3f107de2ffa601c58f0aed2cfe013802506222cfa600c3b3071d2d3e1b28b4e97ff1c840364bfd8f32201c49c4bfb86460f4c1a44b53846e2d4a5fcc365061611323fec07b0ffa209a5fbc3b9071d2fd64648bcc97e72f1c58d4bf182a20ea25f7c71d00d92fb61f487c490cf201c4334beb965a1e425f4c7370f992f9e59288f697cb1bac3d44be390f20ce258dc029004e2c6a5f0c71b17bf124433b4bdd8e421da25edc71d0ed12ec63908bb097b32a1c43e4bd7950e23325eac6310d1d2f4e318869297a31f443f185f313052f3e31c8690979b2ddc4bd4bcb903e1cd403d4bc98be61f425e3cbb310c52f1659288ea97870ba40474bc1900223ba553caa712952efe36687a2977b17fc39987d497772ed445145098bee185c28487cc9773226c1e74b79804e008c35b86eb16f12ede1b487a6976b250c43d4bb3928623e25d8c72300d92ebe08a8bad926e2eae479883c97532bf43e74ba78dca1e8a5d2c72d0d2d2e8e2468574974322144a688a0973f20044984841927621025cec931126622925cdc98b046e25aa5ccc1a508392e5e39987ce972b01ec09d881f108724f44214b93846e1b344c54b91970221e25c7c5f317112e362f98b8b8e5a1f325c4c793170f2c9c3e84b858b0a144c3e64b83925a17ec5c0c80912961f425bfc30b08a92df61ef83a296f70d1c33e4b7984c225aa5bbc029004a2dca5bac5750efa1f025b9c5450ad92dc6401886496df1dc443c894d123d121e243857496db1c9c0364b6b8daa2da61b987a496cf24bc5b2c94312812d8e3f387a296c30da43d24b5f804e0094188833906b62d7654c887896b71ffc4814b598dd62cc25abc6eb0f452d562f687d096a71af4583c02700462c1c1304b19963221925a8cb1511092d3e1858456969b1cac3564b4b9012252c3e74b498dd61e925a3c80711052d161b98b43861609f25a0c56d1676232a59fc339167b21ec59dc7ff167324bc3c94b3787d601b259ac80511a12cce4a188ca96630db43d44b2f955e21fa596c92d165720244a58af296531e643e78b27925a2c964a6894a96471e643478b2195d224b258fc661163b2b0c3ca4b1b8c62198258cc91d12692c5e4a58b1590122c4e496879290bf24ac42f4b1185ae1f3a587c38d112320244484b0d861e1dc2585c3131613009c0128338960f21944018b02960b1b1c3d14b03926a1e52580c5950f452bfe46b8afd9266254257dc36915f31f943d24af7904222d649588b495eb18e43b84af38e5a1f3a578c5430ad92b06560887a95df0fa422b4aed8fc61e8a575c31307720cd2574c94d12012b9e3bb857695cb18c432f4ae386961e1419383250af2120c00f4ae188ba13ac26d847f15bf22e449d88aa95bb19ec33c85010e3e01b2565c52715952b6e12086d50d612b6639d808e95af232c47c856d0cc203040fc834e95ab1e243c34ad38c661c2c37f4ad18c661c2c54786ff159f24fc566c94d12212b2e176808e9593192c00f4ac78c661c1a562c4fb0f812b0e47c8ac1928624ba55fc0ff01fa2ae255ec35b0d222aee4458907923a241a55cc23904762a2e545800a956f07e433e4ab5874606942dd4ab382a216ea558c41707452abe40188fc955b03ec1ae4aab846e0d6a554c7ff10f60cda553c80911912a76005820715392a96194832b003d2a8e40f87f380b21fcc4094aa18fda002a54fc00b153b01643f6893b10212a6e1ad892d153325344424a9791a62024496878e952b1ff44634a9386460f4c1d14a9188161f3a547c3c30f752a362708474951701ec3f8893d103d2a2640f807a950f20044a24a85923e25344964a83892215d2540c02d016a05c40a9807d00d9) (q (ReplayFast.packedGroup 6 0x1842647c09d013601f44cd80e5069a04941938106991308144eb81f908ee323c06080e51912273a647c34d0f0a15ea644c6bf040a275c64b858f13d52b5e64189f71202274c35f820513ae07f41018941124223e446581f90c66016c4b289e30a8a326c5868ca513d62b5c647834d06920eac2ce89cf01d6028c3ca8ca7126224dc4fd8801100a0fa4452883d1912277a56bc8cb1242250448089d3040607f410289d7190623e44fb86bf13c6326c65286330a8a2c340fc899712c20244040805f00b6259465389fb18fe32a41a78ad701d611e400d80a3017202d400584e30fda1fbc40880590b9e279c3d785be995307e446588f9128224044e9820303fa08144eb8c8313ee1afc319892113c615145868c9b194a329c4fd83df13b61dc419083e913be0eac63f89cf0f2a24dc402883d1262200445289eb0142027c040807f1912197438487dd191b32343b286cf0e7d32260fe8203132e258404884790ad6002c3f687ef102201640d88c88994f27ac4f18c9b0c66265c4b0809100b62594385865d08f216742f0805910221fbc3f6800b014603ac1a783ab190932964f181f90c26168c3198545161a265c4b080910bae17644fd805910221fbc3f68c7f191e0d2423c83df0016276c190877098ff048463f834e9947175c4f54ca188ee15ea64fc7090f8d325e1d583e9192e277a64ec325064e007a64dc63319331c3423d865c992f06d43cc8931126e200440288a5107a322621782590229320e48089d3040a275c4a08921119607e46418c88992b1b343eb87a49927044c648c885129a20da647c6330a8a2c342b680c1069932262ca89e30a8a3222646c0a1013e322e3848768991318cc2b68b0d01820d3c1d58c7913b60f7c643c9fb190b1c2c3dd4c839202274c0fe8203124218cc4cb8961012216542cd89e313d611ec23c85450bb2016440887ef0fda002c18e877098ff0f7c4ed8c7986321dc2480c1f9013e026c48089f318f227dc36a827904fe08b41b6837713ae273c1888c7f08ee320c2a28c689907273c050809b01f60d7c446880511b61624640c497099131fe465859516e6278a63ec35b1752222263dc7af0b6d31e648089f303f2027c04d807f00ba1b4413c822d04820a4c13f864f0da2028404f807f00fa017c02e8793125a2024442894b18b631e44ef841d080a0d6c3e7830f06321cac4ed87630ece1ca43df87b1074131e61b88c7781f6273a62dc36106be10141888c5a8fe324f43f84aa3954601ea63ac76f06bd31ce24b858898e31ca43b140d3905e034a637c0fb06bd31a62ca89e298bf03fc62cc31106b9240646581f90c66317c62c8c690f3e27dc3c7892d10122404396809f01361a441168c6d8dd209e2277c7070e0213bc26d4c6b8e162a3a634c09f0136319e374827e98b3232c050809f18be3164632c70918c71ba43b44c61818e0cda62fc1f9013e026c35b86b90cb209fc4fb836d0b2a16844eb89e3139e2dce0658b7298b323e40fc86330cba11dc62c4c5d875a10a262dc9d706ca277a62cc6810142027c04d808100fe266c37482790992092c00e84aa98af08dc3484c5586260eb419a4c53925a3146404894b189f1cb458d4c4d90220162625c0a1013e1adc3b44c498bce18a2622c5e70bda3112623cb670f2531162db89e69887163c4f14aa18fde2a82620c3f90756114a61fc0cb066d22e649d88b8987b119c27c84949877155c2dd4c078fbe301a61cc80912962a425edc53f17b52cde1f68b36986f13fc27e8676986b1cf412286ac98571c943e04143828616e2614c73d0ecd308602e805f01421ca43b44bfd8f821c943938bfc9817190c33d4c078f821c8c3908bfd80da2b8e1f687c4954f1ebc2f68a6891a3148c28b876690cb14dc3b34803894e1aaa3cbc79b184203ec4b38ae312ee1e6c55388d112f6165c1b380f101ca04a40e58983185625ac01380230f2e24b449a88091006252c432826106b22f225c9c7810af12a9e615896b0f362a9c6144ae38f362b8c5c9896f0052009c0128793125e1ffc43d88f9067a2c2c19c83ab078625cc3b689930f621f0c384871b180d2a9e3cd80fb12ce165c0728aa695b31cf456c4b938f3630ac4b580fb12ce009c0118b9312f6165c0728aa70f3224b4497893510121ffc401894b11f22194130823713161b3c6054aa792b6008435b8aa691072ff44414c338616113a618c4850cf530ae615896f167e1e6a617c3010ecd2fae2028bea985b1da4170875e985703ec4b38c2b0b2e25ec5c9879a98571e6c07d896701e2012c1b5812b01ca30a65c9897a984f24bc3c84c2592a2308e5cf878e95c71e6c5718c21967e25ba60cc4a70e761aaa5a9c04b02592b8e57186b70f3603ec4b38b5318321e625a9cae30d6e1e6c5a9897b11a323445bb4b5395c603ec4b380f101ca2d4c09584c30af92d4e3cd80fb12ce0dac4b58b530d9e262a60dc4910af92b8e571879b01f6306c4b34c1f845a0d6a60ec40b1791305e385898697271e4c5bb8b07966624ba468c8d10f22201449b4ae3982e03ec4b380f10f361e4c49787ff119624b4404894b16ee25ec0728129025623e44ad8021009625ac5a9898b160e2e4c4bb844915c5305e3cd80fb12ce305c60dc793183324bc3ff88cb16ee165c4bd4c178f3603ec4b3836712ee0dac4b58b530f26262c496892f1012) (ReplayFast.packedGroup 6 0x15e2567cacf0e01341625284749a0703ec0874d0185260e82678c09d013616541b78cf099ff15343d04c7786ea31dc1ae4cfd8dce2c0267dcb9b11d533e6372876699ef1adc3c84cf592922d1c19a4cf386460e8a678c0e5025d33be188833499cf03046734ced87020d32675c6db13dd33a61bd80e50701339e23b857899cb08145724c0d981a2212671c0a1013e1f5c366876695ef2bdc03d4ce181960ce25adc2370ee21a445ad892099bf10145bc8cdd86b6336e4a888899266222266cc95119af24cc4824cd5813e027403f807d083e114a669c3ad071d334646d88f31119247e63c835b1242250c44348099012247c3b8464d8032006c3264ccf91aa250c4904ccd8dca028404d8ccd08e211ac2644ccd8142026c040899b00be2594255849509912b264cd89650c922b225e0cbc11261332e1e9841e9993081419e4b15962a234a662cb9b12592d0624b84c6900b1e8446d80fb07f60c64402888d06b924462a287a091f3202446985869023204419b48cb8e561d8a0f7c1ef0f0d20465cd88788fff1cac3e647ef8abe054a3d0c0fb0b0d03be07789cf0b4203bc4e787a113ee034c07789cf0b2e278c2a280c10242193c050809f0136266c02e89650fde1adc35f86b91952274c4f9827d03d208a406b801f094a132423b8b408fdf278c2a28633132e2584048878f125a24bc40487ff11a6252c46588f90ada197c64d85d908f21c3c02c88110fde22c42f987cd0b0a1ccc39684a090030eac3e347a18b3a27aa077c0d3100203bc4fd89110f4227da59dc36d0f492a160d68616922327ec02f805d0c9e1ca43198cad0c662584050809f01221adc3b1872b0f2624b449788090ffe24444a588f912822b4c38087cd0cc6321422e84eb053e169c286816d00b2136c45c881087131dc4542879481df200459d863301de331466489e70f8a1ec44ed838911ee202448f854d18f10e2604f80a101a627ac2f687c50f62276c2e189e30c66197c35b87670e56153466588091222247c4a587010ee20e243ea4ccb925a1e4c2ca89f6999303bc59d8cc6998b33144f38cc78f5e1f12662c5a51987028404e808100fa18443144b3b96761ebc6614b3b9676330e4f387dd13d617b43eb87df13ee277c660c793197f24b4404894b16f12cee3ee8b3b0fae27da59dccbf167623e265fc78d1002042406986330142026c040807d00be197c33186b70d7211dc4f984c90b46183c252856f197b138c2db480181de1c2438589fb10021f5c3ef87dd13ee277c4f58793125a20244a58cb70f8d32ee27185c0996f1ec43d789db13ce32361ff8b5490031c24050809f010201fc64640ef875603bc4fb8cb70e121c2c4fd8cbb068e0d141ef83e91952276c4ef8795125a24c4404880112962294050809f07fe1f3c214872b036a1d943ee89ea997703bc4fb83ab0182034c65d4cb781de27dc1d580c101a632dc65dc9d719732cf419e4cb78c660d1c1a28ca9195b2c7432f4ca9813e026c35b86bf04fe274a647c64d0f0d229e4ab8429100f201c4534b0d89c616fa077cb0d02121f5c0774c7f8e7e1d9a077c6e50c9e028404d80811336017c02d89650b2a03bc075834500361e9424a878909561322634c72d0d1d2c364fd87a18b3627ac2eb8c6881a707e406987ff1072221c58689f7191e277c3d08c7f13a608144eb8ca906460d3406085a1195a273a654c1f918fe274c10289d7195232ce2d089ce9953277c4ed8ca9018232b607d8cb2995307e404e809b069a0c3c1fd835d01e2049465489ce8f43323c4ef8b0d13ee034c3ff8887195a275c1b789cf0f42276c65ac3fb19630c6455647a1961a27dc06987ff110e323c4ef8cad13ae0dbc4e787a10f3e20e40fc832301f632cc0608cb1069d32ce08781b50b3627aa658c64f013e0f7c6104caf950e3212656c7a103f2027c04d820513a60ddc13c89cf045a32861888c6e991f2c344fb8c8f06e60da44e9820513ad323e0fc8b0d13ee31fc4e9820513ae2fec3f28c86991317cc3e64c87813e027403f807d083e1152641c31906b931fe04f809b0dce09fa543ca8711f52c3659d80d295af1ae43c7490187f2102c22983d913b51fb63968690867f1afc3c740d38c6623e4490890113a608144eb8c8313ee1afc56b8c8901a60d1419f89df07d20f4c4fd89db0e1631e432e854319410cfe49089411202274c64189f71912034c19f842107010cfe1d586bf0f2a24c440088a5125a2024442820513ae18cc643836713be0cfc1d581f918fe0f7c3b789db07f609461ad824f084d034e56b80d30b2e273a069cc8313ee24044e986bf0f2a24dc402883d125a2024469888515ae158c10289d703fa24840fc8633132e2584656834f061e2c342a7855101f60d7c0058c8f04a21fb408987ef02c6034a656cc8313ee24044e986bf0f2a24dc402883d125a2024469888515ae030407d8c8e9957153c5504c8f822209442c789eb06be1dbc2f9858699132b5c64189f71202274c35f820513ae07e464789cf0f2a24b449b8809100a221441e8c8906920d4418780c101f60d7c128811099530c3c07d8ca787f60d72644c3ab03f224044e9820513ae2b5c64789cf190627dc35f894111f218cc64383e907be277c4ed8795126220044528c890cba1c2464b89eb194b06d41fd8428992f028404e808100fa1f743e086290f5e))) (q (ReplayFast.packedGroup 6 0x35a403d4df3856a0a4a6f8c5db0f72016415583349bdf1eec1e583c90bb601626f6c2d905ae0d6a6f5c4131bd317e43e84de7818e0f2c19b4de582d60cda6e0c08f154a37026f1c5b714ad37066e083a29033016447488189bc317ec6e8c54d0b0937060a5801e9b77171c52b4dad8ec213fc3b34cd183321152645c31101f60d7c668858a86b30d64087468d9b66113413e83291b4a092c17183a4808b108412689e112f626c4022837306e20d9452f8a0514560c4407d8795125a24dc4a688f3110a20f41ae8411082636ac6a0804506e6297c1b88a0506ca28ac188868d049a108407d8795125a2534469888506ba0d7c11689b112f6278449b88f3107a10442098dab0dd20c2c3d0854d14ae1ecc49789431282278c395872d1b3229746458de10f0622b26d5c5f30c0601ec411881d123624ec426880b0092044408980c70375322e4f1897d1915368e1ac87ce98cf07242294bad8c62296a3f8c7f1001522b66dd84528d1b01141b98a5f06ca28ac3c8892d129a234c442831106e2281434680fb06be0d74456822d0eea1e2c36b8dde8d1b01141b98a5f06ca28ac3c8892d129a234c442831106e2281437480fb06be0d7434688ad8fd23702346c22d01f61cac3e5858b092e1a346d64827925622b2022c30b1b4636bc5158c67140a03ec371882713c625f4227845507560f5c1ea81a900da123c6e8804514be36843d687750ef21dcc2cd867b1b4a073c10983a901120a4a022c795175a01126d4c76f0f41368e4138c67140a03ec6d18a5f0f2a24bc4a1887b125a2534442893711e620f4185844f08aa0eac1e981a91456011418883351b520d7a6d1cc671bc61dcc3bc88271366278c4be87890dd61eb42cd830b089e11541e983d707aa36940e783a9011237746d5827698cf0c2c6334d9f8096367c6d14c67904e2fd452f804b089e0eac1e98a2b0622319a5fac6eb17e9378e1858de3140a03ec413844f08aa0eac1e981a914560c445a48a5f0f2a24bc496893712862534479887b110a20f419a835f008a36a60fc8da89bc70c2c6f14d9f8b3a072c0978d9f08a11eae37585a10f55378e0258827089e0eac1e98a2b0622378c52f8c678f1e24bc4a1887b066a07e46334de38dd62f426efc72b0f96377a6f0ca5f0f1e24b44a688d314b237042f9872b1bbf162c24b86ae9bbb07ac1144ddb809604926ecc3a11baf0ac414948278616209a6eac1f303e20e826e9c04b0b4204b26e8c31104fe09f40fc822d066a2d741af4dad8d662972413c6e9104e0eac1e98a2b06221f9452f878f125e24b44a1894d10f6221419a8dad03f208b413f835f00962a5607d8a04904f27844d8844d03521f9452f878f126224cc47789510fbe1fa45308a59191217cc2848d8517920b6430b807b0bb6209c54a852e9b9f2bfc3d04045808a012c5028dcd81f6044a6e5c93310fa0cd26e4c04b099d371e3ce87ba9b8b2a9425286aa9b87250c4a087ba9b3f02cc6cf4dc194be29642f98d429b7f08e431e86909b7b14ec3124c8b87560f641eb83d514c201b429e8c8b0f7536ee6d283a29b731ecc52b85ed171536de2f68d429b6b179c6a14db3874636942264db1890a19da6d6c3ab088e36b26d7c21f17f536b619a81f904ed36ae0f8824a9b5308b413a4da78a8207246ca4da5832605bc0e74da38096072c2ce812c9b431b843d24d9f87a60f5c0764d9d8e5a29726cdc54d14ad36663f485410ecd365e4f1897d08aa11343ef83ab07ae0f5453087bb00da1c2429e87629b2b2fbc3b44d93828a0e8a6c8c48f0ced363e4a887cc97df1c7c5f748b1927622c26c6c31908160e3a6c5c5570f8a30ec6c4c5b7058205cc562806c9b0f190c20dc4a70d61106620d8089083136162098ba98c0a1f42482cba91209360e1cf8d8185ce0a4a6bfcac1066935f6034806b07e535ee35c879116421a4a6bcc34d069205e40754d77806219ea6bac31907f60d6a6b9c6e7167524864908770957b18e455e4d71842619e25e1c041178535be01680310af135b636c867e9ad70ae41f94b2f840a2cbc6724d3d8036007469e4ccf8b7616f423984e298f331e466787a09ad324ec40e4b2f965e0cd26b3c46709c535962ca8a689ac700b40bc8bb09ac31dc4667858497ff26245ff8a309abf00b4018857a9abb24cc49887929ab70c4c19a4d5995760d6a6abc311155935563728d449683028404d8b40993b25944cd8c9c9a4b165469248cd9266233247dc93311f520ee499883a9aa71b943d44d518c721cb462b4d4f928a22241ae4d4d81be0d2a6a5cc530f2535264a887ce911f22a44474d47920e23626a2c0a10136266c04084cd099e120c2554d438f1e350659387cc9a7f30943e84d3d865a1e1a69dc7911a7324c4499895117150dee374837a977f1e245df4d378e5634d66718d338e5a27ca480c09f013a240257ec7710f9a2bf44914d3199b21f32697c6d30f5134b612086ac9a57101462c4d298e561f3a693c6c70d59349636f8d209a471adc690c4910142026c2674d1f8e36028404f87d70db21da268ec643043e1b2c33d4d1b87fe1f3a68cc0fb0f421014668835c95df027c04e836915dd345e36d87689a2b18cc32f4abf86ba2afc1ad4821904201ea689c6c50ced34463d089ce9a1f24b44a688d31a1b1534685c5e90f4123c647988f09a131e4c4fb4d078906) (q (ReplayFast.packedGroup 6 0x1f125fac37717e91eae1bb87aa9b0f1b246c34b698dc22da26d2c3771ba52df61918b7c99cb1aec6724c358c9630d217cc09705f10bde04b82f6836f02540db41bb812a06ea0dcc0950371034601280d08413009c104420d804e0832105c027041508f601c823c894300ec250447f805211fa570c02915c111f6014847c95b7192c56d40478046011a297c0990a5d01260118048819f00940674d9f856237726cbc36917f5364e1b28dae95df1f6c57744ab808612aa074c02d01d103ae01680ea81db00b4076430d813e0c320e6c09d0399013601e804c83a702740e941cf813a073a565c0431595041601f8104820700fc081424980820922123c041048d041e01f8106845700bc11541d1813a0742125c041049512560188494845300bc1144225805e0892113c02f044d088e01782229acf02746d24c3d89f2359a619c0311879234e37087a8910b03ec3c9892d129a22144698ad986c20d74116876f18e61aca552c21104360a4a485c1b50851219603583f6808b21943b9804514c222b63ef8d92808b0c2c43287730eee01144d989e3082a105c04788ad14ba2b643688aa50ece23444a5853912162962552c045154a297c1fc87e9171e2962456c045154a0fe44564aa590ca1dcc3bb80451366278c20a8417011e0dcc18587e50dce23443d6894b1b262984485859b14b1242e2e38de290cb01144d989e3082a105c047890b154a0c2c56c86d110c92a9602283f9154a0dcc6194d958f62364e1ec87c4954b01141fc8aa51867297c6ce8af5962e1f3a552c90b1691252e294851b0ecd25063b0851d0ed1242e02287e914b2242c36889e31366105c56c87e514be10c421d8415011e200c02286d113c626cc20b8ad912fa1dec3c1864b0c92007c02289b313c6105420b808f07f214dc3b18df3074e054452b89318bda2e2248bc7a11409242e02283f914ba1f94456ca5f10fb2c5c579483d87f22ca225fc91d122d011625f804510f620f41e98a2b121624c425f804510f6242c43e883d07a628ac4be84bf121622b241ec045097e21ec485883d097e30ca456cd9f115909ae13584c892630dc4456483d86e20d94502883d145522b6502883d94be108412689e112f626c407d8793126224dc6a0893311e618144a8883d1b56207620887ce896f012c0974443845a125c35840459216011435b89e312fa297425f844307560f4c1ec83d707aa28ac530806d096e297c35c830b0a7a365452d44b786221adc5b5830b0a7a1da438e84fb14b632144a2893f12662534491894b15ea150c2a68a570b6e179c3e64443897e297422180450d6e26cc4f1897d103a297c35c830b14b6114c6d38a591282113c1b888ad0f06113c1b884531b4a22b41d2832905ce37cc25b481d86e630ca25fc90b0fca1fa443e44b78cee19e425b848f043a01b2221c4431216011435b89e312fa20743bd87730f66295c5b58a5f154a0f5c1ea806d097e1aac24b854d0bf6235c3e644bf861612fa552c30b15492dae3b98b68954b20743d98a570ee61dec22180450d6e113c1b9837106ca297c5028a2b154a1ab470286aa954b1adc52e8d9914b2250658b8db8903b0c2c40e83d513c625f41eb806d0886011435b8dac90fb29644098a5e903b0c2c40e487b8f122daa40ec4431216011435b89b313c625f4227837306e2297c40e8dc51c01207622986b714ba1ae43b08a5b0c72381a221c30b088512de33b8679090a084c5528d93003d110e3f280450d6e12dc22184491039207e499887c903b365c52f44bf8d6e278c4be8a5d0d7214f452d8bef0ec512de3f28a5f1216011435b84bf0fbe1fa45308a59096e1dec3b987b30d56295c24b85ed0f9a153446b44b794b21a0448580450d6e26cc4f1897d096e1e4c498893312a21f3c3e684110bee2072409c793126224cc4a88c88897f1f9452f890b13c225ec4d887df0fd2298452c84bf06ca28ac1888793125e24c44a18933128221ec4a885dd0f9e1f346f584110bee01ec40f893d102637c46f744bf94b237040228a5d0d72296c226890b0d6e26cc4f1897d0c72381c3b1853d1c0612fc10e878300da07146d94e0793c625f43848bef02de0e94140879312271c04497868d9286244a25fc44d0ec6380c10e806d038a1a3425f86769c0709fc25f867e92170c2c022890b0e561adc70183d713c625f41ea8dad00d9380e485844f06ca28ac1b88a050e56011435b8d9d1c061dec3b987b30d5a1aac52b8e05845a125c2fd8c8a9c0725f44d980450d6e1cac485844f06e236746e289e31c0336644564dc58f061de46e2490b808a1adc18587e51216110c2248a5f0e56365e6238d969bf31774399807b103e24f44098def0e261c4402c490b8fd229643ef8a61121637063d98dba92171fa452c87df14c21f9452f830b0e56011435b89b313c625f439687350e66297440e84b7896e1d8c4858dd5048637cc1d087830ef23702485c27d009636cc3c187790d5912de1858537096d207612689e112f626c41b28a2b0f2624bc4988943126625044a88deb00f6207c40e893d1276204c4858def0e161b0225bc44d096e1e0c1d18db30326012c047824304f912de6fc82430d5e12dc13e4df99b82023c3bc8df89b831ab43558dd5094e12946e04dff891e19fa6fec7931bf7370c4974df983260e8a6fbc19f074537d629f86289ad3) (ReplayFast.packedGroup 6 0x2f7a747c6b71b6e1cb43628a32983f22dc2504be19c563a3c3178dd312a22e7c5f08c1f1cb12f8653887910d6e2f82739c71b0ced307e4a88b9f0f26255c4038e7311262ed41898563131e271460f83ff075a242c19b838f071a356c099813703b20344417863f1541307e3b5862f0c7229ec52989f71322254446788890626161420586c9183e1dcc6034c1f892e29ec60f86b08def2c2c3e8840d081e1f343b58793125a24dc5cd88f10b0a161c736803b08c6144c37b4e8f862639cc46f854d1d1b38b45344e8b925a3a265928dd29ce724bc4a787931ce53a1632186769ce71f343968a7b0e363926362864317bd390671583831c82392450f8a3114ca0c4c2a68e7314ee374c4a88957103e2224467882d100e3a145278e8787fe0eb4128c2511ab53a1631c8a750f12395c3d08a0a9ce715341898a6d13da26f450f89870f2624bc4968937176a236c46f8b9b164a23c42c285870fa21f342898463031a103437bc8211cee07ec3fa86f71ce539261c18e491c813a0e32f8a890e1a1fca740c40f081a2a8a724ce2b0ac639244bf89b5143628b410283130c66374c4a8881f111220b42a7855108160d6c1ae8d5b067208bc07d83b70fef03443fb88349cff39ec6e94e498a9a39242a686331cfb102c5e48e7b92a20c644164e79826e2a7a72bc5991cad39de0c68e6d007610343e685131ad217242e28c4d076a356a73ac4f5189939ce05685b29ce300ec20687cd1cdf144c57bcaf7094139b604c80950c2d39267248a2e9cd7170c51d4e6993ce005c009801511e5399e4048b129ccb391c4974e4b9c96296a731c63914e9398623f800b115d397e18c88de9cbb170c3c98a5e9cb70c4c46f4e598f2629a272bc3750f4d39564a88e538c6620b2728ca6114d6170c5394e419c8238e2727ce33027139067208e43945628bc2e18a2c9c830c4c7158e4314b6295c2a68e471c81390e7218e4b94da170c5324e439c96390a726c8df129d392e2a38e2b1c9339041898e478c66237a722c03b0a16128400588b69c8738ac5318a1b0a8a08144f289b512fe38fc720c94f1ba538fe1898bb511be0ce46ad86350c6e033406283b5154217546264e3d8c72237a71dc63111bd38e651f8e379476170c51e4e358c6620225c8c3ff1722267a719c843151138c62a685869c5f14242ea8aa29c5b2c5c6e9499f875a267a715c5f30bf6298a553caa714e138a618c835a9c4f29c42e38a689c4b146c29284cc9c470fec1d984269c4312ec26087629c3f1e4c5b3cb671909387607383e70695386e07d858a9c332fbc0368e17892619f270ac2e705d607da709c2450d6938466428a769c1f1b6c33b4e0d8d9e1aaa705c1a30209382629084e69c0f149425547ed8c721fb26f7cdd31bdd38160cf81529c07020403e860e9c0318cc6f8c70b0cb937be5bc8a389bc724746eec6330cb935de0178d769ba7102c3e84dc588160e32306c0890c1d182e306808b0c15370604380830c1d36e624684c69b67068c0834daf8c921aaa6cfc34b06a20c941124bd994da171c5324b2f81f6281a4cacb2f13292df6193855b0f0d2cbe3dd83b915b728bc4e5c5c71459271e47985c7125126ae00c83271355270e5ec87ba937f00bc01683509377010c02086b4936f18c411b88df0d2626ce2c0835e933307ac4cc49af840a2baa4d5c0df134f0d341a582bd0449268e2ca8d2e933f0c4c10283349337165460949998562088a4caca3f0b8e28f24c0c20315c9257e3ef8d9492b71aec597494d8f5e301a00fc97d003d24ce4bc8932925726544954929930a24a2493c991124d24964b88924924725a44914921931a248248ec9891239246e4b6891a921f25d448748f3930223ca4a1c7b116f924f63c48ada811f259404748e992ca23a2471c96311c500f6015803c80672574019489f8042227a49dc02f1b3d0136015804c808f024c023404981260122023c035008d012601a8048811f257c0474017802e023a00ac015011d004e009808e803f26cc00f4933935e007a495c9cb003d24a64dd801e924f271c00f4925934e007a491c99f003d24864e1801e923b26fc00f491b9346007a487c9ab003d23ce4db801e91d3266c00f48e39332007a042c085003d020e041801e8087010c00f40418082007a01ec03d003d00ce019801e913f256c00f4087810e007a01fc03f003d016644f80588017227c005407b91d201ea3fcc8e90ff122fe47488be902f246c40b47fb92361fea3fbc91b0fed21d648d88748feb24ac3fa48e19256243a42cc92b10b120ce4958832901f24ac40748bb927a22ea435c93d10d5215e49e8856906324f44184869927621a242ec93b10b920b6499882c904b24cc41248df92862482414c943105102c64a180b091b7250c47048939286224a40dc94d103522a64a688de904722a441148999152226241fc8a9107d214e47988e290a323cc46d41e7923a079a3b8c9290ee1213e4938770905b248c3b8482b924a1dc20f3c85303cd20a642781e6904b21440f340b1905602c2411c82d0161206e41480b080f7209403d4817904601ea02cc81b00b1205640a80588ff7205c02c400b8ff6002a3fcc7f900151fde3fb800a8feb1fd40054ab980722ae26d5c79314e135ee3188d7a99ab0fa466a4bff8e362ffa6aac5951aa9308604f8c20974b18e45d24da78f62)))) (q (q (ReplayFast.packedGroup 6 0x3a2c78a8f0e9e33356c78bc3ab0f893c5620787cd12a20c4c4a7889311121ebc3e283ab071e3c460c3835c9e1f102c2d28efb0f9a25444a7889312ae201c743881f1dde0c4c5848cc70756356c19b838f03f6031409d8845108e3c441f68f0f132e3c4e78587f49e1f3c4c4a8881f1dde0c4c58489631e1d3c4e3d78bb10f813c464ee8f0f8baa1fea786c6bb129a25a44c685a1177d3c2e2a4863f10593bee2f98efa9e13032c4858f0797760cda782c51f08da138a77dcee1142e0ffc3e88e3392ae201c4a7889312a2207c1d683ff134227442d28d5b1dfe3bec7194f0387fe38cc3e84f018a8a161a77fc3ad1dfb06bc2144efb876a25b44e987af0626081c14e8a1f071a2ff41ff8a169df303ec4fe4e3392a2207c7778957100e253c449831307fe0eb47198427071e0cdc03c8875814e04ec423887505ed3bde2a2882c9ddf0c4c1db80cd066d3b864b689d3129938ce4ab8807129e224c4a8881f06260ffc1d6838f071a0cdc21380a702760b1c7194d8b83ca3b846c58eee9deb06642294ef3802e004c0204eef8be638b453f4eeb892215ea774c6431d271b1433c4d8b9b163a4a758c2050c62339439c8eb09d0718cc39a8e829b173ba43d787c50f820b042ab8d5f07063bac77285e71b1630ec2db805f01022a0461e857a9dcb3ba43d787c507561f041c187d107fe3b947778ef10e36155c6af89ef12993bc610286bf1107220c6ad4eef8aae357c4fb894c9dcb1ebc3e287c10582155c6af89df07e63b946c44eed840a1992775c7af0f8a0eac2ab8d5f0b4a2544748881f1aba294c6ad89f717fa081453b4ee994462c5c7744edb87da2cdc56285010b7e3b6c2bd4ee98aae357c4e98d890bce1f441ff894d142d3b860f285a51dc217cc5128dd314c20c4c4a888891d2229542058e7706ba29f43c48e5701f62842748c957100e253c4498951103e0c4c1ff83ad1d213b867708e93943217cc7494ee785a62e526c4c7af0f8a1f046c485ba9d2725f44f187af062616947738a5b17fa29241ff83ad1d261f425f0c0a717c13b9e4be89e3172225345244ee186260e0c7708ed89dcb05cc0bc85bf0af63b8e2908c3c9dc31ebc3e287c105820eac1c1805b1c060fcc61d890102623b7e5e48edd9da60e3a76cc7af0f8a1f0416085571abe362c76c817900da2b142df8edb816a381276cc5571daf16542bb4e55863217b46e985471ca93b563648c0a9da722644ab4ed188ee15b2767c2051c7d3b362ec85d50fe53a2e1898e8a9d970ce4764c76b0ad21982763c1e9048d3b162068ec38e6a1f3a760cb5d133d3afe2a4854b15413af6330856906713aee73b8a4f0d8e294275cc957100e2544743c889103e0c4c7434eb7819627f275ac5550fe93ace1ff8d3e9d63198454484f30fe53abe20787d09d5b27c44e08aa299cf08145d98bb50cc2339c19c4ea78cf23a9c5264c398d7a1cb43c88c3912593aae31f8ea98aa6237a753c1f918a93a966ad81f90cf13a8e0fc867e9d4319ec33b82bf04453a363c88a7a9d170ed472ec201066939062aa8553026a2a2a128c8b91899079672081e504a23942721ce2d1469094671582511d1a390c7458daa9c87374c4a88b9f1cb923f647e892c84a31b7c1288e428def15344764251862638ac128854d0dee23b453786430f12374c4a88889119e161424b86b1045a3a3e2058e2884a30c4c52b8a1b0a8a23b453387890f4a094450380cb1ba62544466881f0ada0ce423b81f918150946189838306ea292c6f7840b075a25444ab881f1112201c12846f7862638ac2a688ed1c561bdc42889551ba51bde37b87890c8615342c284971d1e1ac417582470c8607a474ec71b0cf11bde2e18a5c83cb390471586f703ca29ac512854d1d393a7e73b8a7c9d3b1b7c6e98e7712a229f446787890f421e8c2cc8a109d372f244858e99900e255a73bcdd3081608dc74c41e59c5607945098a2f1cee28b274cccdb1c5139de2a68e7714520ffc5e4895111121b7c5808789146608dc7144e779ba60c644a888ed119e28cc3d087891cae27fa0f2ce2b06260794531854d1ced3a5e38d8e958db219e273bc8ed1cee29ba3fbc3750f59079671583130ac607943fb8a4b07fe0eb45e48e9392a2253c4ab881f1126201c748c337071e242c214815b014e05fc5f0c13b01a220cc42247f79ba625444448cd70fee299c3c48e57165e279e205835c8fef286c36f87f7046e2e923fbc9e70f1a125c6b28be083cb0c4c2b1854d0fee25ac4d08e91142e0ffc1d68bc912a2253c4ab881f119e20b444988070b0a0e341c7890b08c607940998137154220bc06883369d2323b451087891cae27f457ecdcf1ba523b631c872d15f91fde2a683130ac623b41ff83ad179225444a78957103e233c4168893100e356c19b85850b0e0e3c485802703f6029401d846302661fda476c8ed1cef1b1c3c48b0091db23b431c862f131a27cc528871b0db219dc2498b370f912f8624887ad09960dd402648ed8a9a0c4c3c68d6111be202446a88ed129e21e42c387d10f9a1e6c73b81f90e5a2f82747c6430d8e1e243554be18e36347c36c8d6d0cf200c43bd8643180e294237bce411c562f845358a73146e29fc512854d06261e4c497892d176a236c46f8b250ded2f865f08a2f146a28b47478a2907fe2e3a747c97113ae3a3c38d8c070ef6) (q (ReplayFast.packedGroup 6 0x3c9e2d28c151e33177418983b90f76176c58785f30fa225444a78955103e224c4788b09071e39b43f98f09118a01dc0bf8f289e2330542d283130772176c78c8f270fa225444a7881f1112224c584838f1e223c22793cf27167e263a794c52f0c2d3c9e7938f291e5f1e4c4e24f2d8bba27844bd85a506260ee42f987d112a2253c40f888911260d741c781870bb63c22795c5f70bf20c4c1dc8f29128a24fc40f8891164a0cdc1c7838d0f9e030c7734f298bee17e418983b90f76176c58787f315121cd43e78951129e207c4498f09071d2c3e1898b0e9e4f0c4c1dc892f125a2ed44498b250bba0e3c3e885db0bf23c22792ca870f753c8e3998d689e43009401180fb02213c7e248867e9e330c4c1dc89f513c23bc42ab89ed0f2624bc5da83371e2f03047754f1383f62a7a787c48b0ae93c261898e8b066e1fec053884702753b860f2840b0bae3b8418983b90c0a1f444a8894f103e233c4498337071e159c0c385869dc328742d28f0913d2260c18983b90e6a3b843e74f09943a27a44c189b90b4a3c22786c6f307193c2618983b91df62e5c770c951129e207c4498eef1d160e3c2ef8ee11082313277dc3130772205c6b488471df61eec2ef85e1189a2c3e74582a1161e21e277dc313128a24fc40f88911dc20e3a772c38d0de21f3a60acc15127d3b861898eef066e031409d4b858c062e1276dc5130b0938ce30188d717d10ed618983b9125e24b45b28bb50f763a2c6ad8eef066e13d40fd80c50ace20543fa863f101107961c181e5076a284c4b889d7146e1ebc7198a2b0aae3b646c487c50f8228d42f38edb14523acc35f8bfe9db71ebc3e087c50aae3b6c6c44e33946e28bc509840b1b9e28c42a28ee10be61f444a888fb1c6607f410187af0f8223ec4ea89a513ae25bc4b88709176205643198c9b0cba20b4626847906422a82719c7af1c661f02770c7af13ae25c44a68a29179225444ab8889100e3c5c21382571c513b360da89fe9d7302941ae4e978c6e18d43f84e338e1234526c5c5f31e010ed60f28383076a29cc4c289eb1b1629642ab8ed91b1229c42f38b171dc9362e50e89e9130626e418985a51b1629341ff83ad1c6639c44cf8d5b14da07e42a28eb90f9e2544416862f1d2d3ae636c8e9d1d3f190c743c72d14dd39c61d683ff062621e44408bb511222c9459a88a3071e0e343e787d10852109c0c582d30a2a056c17a8d69151221246268843037204ec065855109e215b2719ca1d1b16293453883ad1de229b46e7c71b1d75362e4f58985129915a62a28808876b07946c58569076a373c5084e2f8a92152c3f84dcf881617cc2a28bcb9b9e2f221daca25076a2bde52a83ff1d722f221dac5a5144a2f2c53f8375076a081453c85f30dbe1e943c48e9e876b2bdc1da8d5a95ef21e45928b9b13f2272418985f30a8a2f242c287cd1012103c20684630a261a1c57b43b5944a0ed41db899313f2272418985f30a8a102c3e889511112233c41685870b0a118c2ea8c4d06b608bc07e8aa0979727e44e48793125e2ed47178a5507fe2f2c62a4e2f932627e421089c9021238bc2058e329c5f1e4c4978bb51d163bbc49b88f1125a2c947178bca8ad3362c2b481e49c7f0eb47844d37901223dc32f495b8e5a29ea2b4c95b0626169469b84211dc23a1c2b48793125e24d44968937176a2dc459288f116123bbc7458339019638fc77d8ecd1c6638be207840d1ce206dc7174e3386261e4c4978bb50672032c0628e8b1dde2c244968b25126a2dc444987cf0fa217e42fb8e33059a0b4c16b825d072a04ec422880f008d38fe1898bb516121afc7678e3f006a00e41304ecf8126025c132456988163a1c2b48bc89d970b3416b825e8ad33b2c4fa89c5131e0c4c4a8894f11f6207c767856906713a1e013820504023b2c77d8ecd1d0e2f2c207840d0e6638ca766c7af12ba265c5fe89bc97971e4c4968b250fa217dc2fc87cf0402009c7668bca9df71ebc4b1809117fa27b2765c7af132227dc5fe8a768ad31dac2b486630e123aea744c131071d3a1e3c9892d164a1f343e785f90bee1034719cecd151134de4ad8d370be638ca71fcbb517660c4c10286bf1d9638fa719c5a51c661ebc18987d1081e10341ff8a5313ba26b44bb8793125e24dc5da88f11dde3a2c7178e71036e032c78b83369ce33b344254e3392a22e7c719879314a538ce4a8881f1dde0c4c5848957100e253c4498b9f07fe0eb477f8427071e0e346ad833704b60764062878f0276271478988449a6f0c4c2d289d11342288c50b83ff075a38cc3c987cf0fa224bc2fc85f7176a224c7778337071e0e340628ee692b73bec7878e8712b617cc3d78e711a6e3a2448087c50fa20eac4a8881f1ab53a2677d8e711ba61c24189895111f6207c7864e718f5e1f0c1d58d5b1d1221e24adcf0f0be63bec7438f1f1e3225443e883ff12b61c6c527495b8f5e1f141d58d5b10f22e6c77d8f1912a21f441ff89dd081e1c24189895b0a8a161440486351ce13c663d7881f1e313c7e3d783830f860eac6ad8879164a37ba743cc1d040a3a1c75d8d379e3a34dc4a64f1d8e36262275dc7af0f813a1e2f98957100e25441028e87149e1c6c1028a4f03f23aec73b86790c862942787c5f31e1d3c3619c80cb1e1a345278dc22d0fd93c563d78ae29e1f3bec3e68951103e) (ReplayFast.packedGroup 6 0x1f94514894f16ca171c51685d71456155c1d98c47190a28c2796c8271029390e1da8a2f0be6390a795c2ab0f753c661dd87ba9e13098c13082a305f13a461da81e5146e1f5c1da8e91146d3bee31e82310d213a7e3968a329d230ed40f28a35145e2c5c5e483ff0fbe28a25c9c5950dbe12445c9867a9ce3203c40a4cdf82620e4a5cac47f0ad92e4607e87f4961f0b2c1314af78aae15da1dac31303ca0ed457b89b9130627a450e87d714e60ee43f28a4d07fe2c3c52c8b910fa22e5c3e7873519be2e544a2893f1292207c44888071dde0e3c214818b1eca06e25cac3ff130627a45c887cf077226e43dd85cd0e1239c44cf8aeb14da07e436c8e9e97230ee41898951129e255c40f8893100e3bbc1c784290b9a177c0bf8f08961f0ffc2b18b0f172a16947154b0f8ac60ffc4f489830fa22e444a8894f14da207c5b28aeb1d162c3c0fc81fb0b4a3d1266fc3b9062630fc43c8891071e062c2e68efa982b207c19b4be18b42304a57bcaf717c230542eb8a18982b2f8457b83b503ca102c2e38bc90fca285c2b18e9097c32bdc5f0840b0bae171c7968a5697c32bdc1dc83130ac63dd460a85ed0bf2102c66f85dd1e32251449f881f11220cdc5f0838e99bf17b466f8f189e07155c7154cdf862617742f683b9128a252440f880719be3d1c4ee89ad1e55305620585c718293bfe2a7858499bf0094013833a95ef0ed40f28af7144a337c50c85f30fb63bfc2e18a1a9dff285c4d089d10b4a0c4c1d683ff0fa2253c449838d12ae201c4a8881f1ab63bfc14e8f0299bf17cc2b18af703ca0ed451287db142e0ffc4d0896b0fa225444a78957103e201c7b68f7f14360c4c1d683ff11260e3c09b8133071a337c19b81df1ee53dfe4ab88071eda27f42cc8313075a0ffc4a78893071e04c42ab87af0b7e16ec771857495ef0ed40f287d70fca2bda7bdc7891ef53df62a285849ef71684697446388c612827bcc3ff17913dde1ff8ac09eeb0ed43f281e49ee703444178eab15413dc61ff87d093471e244d14f679dc616fa7a0ce050b7d311e2ca8a8289ab3d9c2db43b589aa0ed45388c471cef175c52f4c4794e2288c73b8e26876b135475389b9130627a450e8f41188e29641da8daa9e83102c7a04c478ac616946234f118e5a2882753cb17183939de2ee856308163c4226ac1e509aa254440f8b9f1cee29cc50e8a710f221adc35f86bd14da29bc321871b0fbe3a9a7a4c54511d939de2f984d51e92288c53f8e771446254440f81e50fbe294c1d68b911ab629dc0fc8e9d8d8a190c74e4f6f8c6629da73bce7714f53db61ff83ad12153d2658b84d49de31e4c53f4c9f88162ab226ac4d5183a29cc50e8f49193e3bc47154f5b8c7e237a778ca090706179c7ad8a72993f179c715810914e2155c3d785bb1ec215ec23b8793125e2ecc64f849114d9327e77886bf1dda0eac64f4f499e9207927b5c72d14f93da60cf80be9ecf067c2df41b7836e3d9640b884c9ec730f42df4f6182e202d40744e3f9c7e1e4a7adc5971eb53d7e44988a29ebb08dc53d4f5b8aae1ebc2ba8577187616dc7acc171016a054c7a7c46709f2022c2714de58626379226ac1e5183a29cc53884d51e931f441ff8f4889ab07947158a5913d226e42d284d50f2624bc5da889308161f3c5cb8ee7075a3d263ef8a4c9dcf0c4c19b838f071a03140c58ee69c7f24dc4788e6c9bcb0edc6f24c6189ea1fca600c1fb06712f0618983b718c12b061898e3e93972f043c944d58f262b0477741e583ca061c51789cb030e07947a18a2b13aa26944b78a2f142616947a78f4912a2253c4448cd716ca224c34685db0bba0c642058f570fe631344208c0106ba38a407b80f3015a08bc119838f15422a243dc863f0e66135437f4c018632102c7ab89ff0b3230027abc3bb0f760a841c64c0193fe102c2ee85db13aa25bc626884118021e9c3d687890d6e35445194c0186320dd41ae8a29015a30027aac40f081a2a22658c40b19613d4e38b898093cf0c644f34f5187fe3d1a7a7c187146a2c5c7a4c1871e913d361c68391064204ea7a5c7130f753d2660e8a2e95371af411b8a9b0f213d1e1d9890a9e87175c5174ee193ae004c00b8015124936ee3858a308b53175c6dd41879dc207940c38a1d0b8e286a0c3cee1062607941dc818714c6102c7a18879112216a27a1c40b1e820ee46ad8e8b135e07e40fd8a6d1e863d1653189e9130626e418983b90706265438484f50ba6205471587d10a9a25444a7882d112618bc1c78679026e1b1c3fa863b14dd3d065318f4114e13d0e49f8b251c561f427a0c3b906261e4c79fc92f125a224c2d4cb25071e16a43e84f3d8922302a74fce9f0cf1061e0f2840b030d30563e8894f16ca3c620c3cc150b8e3c62056c187015a04ea79dc6310d761982793c6f311bd3b8677085a503ca3c9c50e840b172b27a44c189b906260ee45878945127e207c4488b25066e0e3c3e787d1172e0574053873503162e52587c31307721eec27a8b0f11ca05840b5838f066e3cde40f889491cb178c3fd88e4988f311c1dc89e913060c4c3dd8f3702d62cf659e83369e6f13d42f188e70e260162793c1e508163c9c79b4f39802a246a79bc96b13a20c4c1dc85dd0be61f444a8894f103e2d944498d5b071a0a740ec85db1e6b205442c8f33990a082a798c015124d))) (q (q (ReplayFast.packedGroup 6 0x346d98927061e1e143c18031005e357c4be832d12561e4c497892d16662d945da80630cfa26246f1896d06ca0dc449289231bce177c7644de393120044007800d1b66249c3c9892f061e1afc4c48bb30022003c006870b0c66378c2b288de80c70044007800d1b66249c3c9892d164a24d4483892f061e1e0c4b1895d006200840178063131219ec35b86dd0d8a246c49087ed0c721cb434782350462237c3e787cd1c5e3efa031c06300ca193c3944ec992c62574008800f004200341b28371124a248c7e480cb189a0ce40ff8ebf101219542b649bf8ad60ce2196c77f0659061e35f8186811f0044007800d0f0a00c4016808f04cb15ec00f4187840a056e3198cac811f023c374800f001a00440ad8925205e24bc5da8b65061e1e0c018802f1236061c1d58335040a262433e87090e361eec4954187937e003c006801102b62494812902f125e24d45b8808f1236061c22783f9125a2a64187835b046e1b3c4c64187976a2ecc187878312ba00c4010802f05e21d4433e8989040a0ce413280cb018a3b2446f8e97101a011a047c00f001a00440ad8925137e40bc4968a99126a2dc44978bb5204a0c3c3c1802d005635dc4c490231236081419a83390756032c4b4903105e20c0c12f808f03961144092901f020d023e1168011001e003448d8db3124e24943bf87790f0a1e0c0318065130a061c4878237131a4064356872b0a4e36dc149808f09c623cc81385b6a0630044007800d2046246c0ad89250ef20c3c3c1844f08ae0fe40e581bf030e243c20a808f048e0d6c11b841b1319408e015802f20454096008800f001a36cc4938783005600bc35b8d7713121afc812502f8022003c0068db30f26249a816c541099d26fe008800f001a36cc493815b124a1dfc4bc89bf07560f0c49587c30e3626243c98633061e24bc815c54511bd40a635f82051959409e0d2819f0749407e016802b0382068409249bf801e0034008815b124a26fc4bc501d801a00b4015812f203704ac0ca8106937f0044007800d1b66249c1878b3d12d20044007800d1b66249c187802d005610143c9892d12722a64403835d085203c40d4812482b70c8c4df89750756406c80f8979203a40844be8011001e00346d98927061e258c4ae80210f2624bc496893911262c9454c88071b1a0e343e78b9706ba10a4213818b05a6056c14d8a890fe6210c2e580aca0431e146af501fa036407c008800f001a36cc49389bf07560c8c4ba83e91256408459c502592da408e185827ea0430044007800d0efe1e144498d8d0262357c2dd897d0b9a23ca80fc32312ea0044007800d137e0eac187878512c600842f3901d07d224ac6e98951129e233c5b288931eae1eec6c6816109ea357c626897d108217340568f00a03b0044007800d1b66249c4ba802b005e25e46f7895112ae22245cf88071c52109c11682f104ea246c12b8798a0370c8c2058974976f1f9c5db50198ef21e0c80bc6ab202b1ac439e8246a02718d431b8aa09b671de46d990118fc6403e372900a9387270c19b500d8fce402e2cd87a29023151406588110f4140262fd8b78a00f23543d05005846e246a801c47b08f22a7a800c7851abe175c4be4db38f0a357c4be800d001e00446d9892b0bae26127fec809127d36ce3bf8db30fb60cb619687c49b6726143c28d5f12fa15142f9830f12f234644b480610022003c00685c311e640047fe877f0f0a36cc083819b0b7540063bf878503a2064c7fd85ba9fff14842df4ffd805a00ac2d08126865b003c00683e907b20cb276cc9650022003c00680fb06ba223442887a11e02153400f8ed911e53fee0cc81d09ff3081c68a4b91846e18ec5c8835e9fef0dbc7fac0e506953fce03480670e513fc62c48d470d25146637284ce88df11bc28c84aa9fdf127424f8a8a9fdb0fbc1f8806c9fd70fec7f1835c9fd325143dd4fe78a8213327f2c465095517c62f88e1a9fc7237c4434fe186ba2aa655488869fbf0e8c15983a89fbb0b3c0ef828a9fb733cc1d382e51be53f6610f86789faf0f0c1028fd49a9f10141888d4f151d100e1ae8fbd080635a27eac8fb103e197c7e9c76d06693f460cc81cc9f9f13ac23e4fcd93d6005400989289f9718dc18a882c953b07fc54e4fc987921c5c3dd4fc78c6e0c5446f4fc580761fcc7df4fc3953220241ae835b0c7603cc07b8ab89f830d9c5fd4fbf8a2206445444fbd86ba0b541af4fbb81860c5c19b4fb9802a005c01f4fb7839604ba7dac5ff17d13ece01680310af93ec623b85749f5f124c6894fad8bfe1f325f1c80917c53eae2a0862c9f5314fc3164fa78a821d7a7d2c5410c453e8e18487649f431df47cfc7dd0f892cf60658b3c9f3b12842c441dd83ba082a7cdc16111c93e6646785889f2f032c0884f9583160b4c5444ee5912a25447724f9383be097a47ec54511f93e462a28a1896972d2c4504f8f95123a5c4044b058f122c1275ecebd11bd3e3623b80c10ad93e2e01a8039137a08141304b6d8e4a2db27c4cecf040a27b27c3c02d006215f44be4f85813a02843164f83807600dc2c44f819016011a7bfc059118d3dd62d981370266172c54f4f7389e22a7a7a2c77d0aed3a461168e289c87163c2ab8a8283cb07941da8a2f1d22390c2f987e514520ffc5178f450fa13d96347876b0b0934be3c48d2e9e8b) (ReplayFast.packedGroup 6 0x26446cb8925084215a44c68f8712361c2c18880cb040a0ce443c8a9920a6207c4a2888117562c944b1895d00421f0c7e489c304660f2c2eb85df0ff61fcc4268a8903760d645cb4f8786e61b5481147c3a03e21e22b4c56912da0dcc37390228ad318c40658311040a0ce42b48878830f25d4031802d005e061c4b883d3069d061e4ba8011001e003481a891b030e2624018802f0f863b544c647c3879e143e3c88935120e35421e7c031005e1adc35e903a830f0e0c008800f001a061c49587b107b2143c44d82050d7e0c442108791125e2ecc5da8339066a05a41e782ad1ff1143e006800f0022081435f831112c625740108791125e24b45da88db164a2a6419c905920aa25a43e190290ed618dc31a8aa1014e0314052801f1f0e3ef482089851ad223cc2f687cd0a1e16ca3e1c00d001e004449587090fbe1f0a82ac311040a1afc3c8892f176a0ce419a8169125a2c9454c905912722104008800f001a032c061801f027241542a18d5ea0b3104c1ae818f0fa1415e38a84f11dd9061e10283110d7e1e444978bb5066a1ee40c350558622257401088df1f8e18d455080f30186208a829c41301ee0d72827c793207b33142c45035862200ac008800f001a00bc18586e9204609e41b8822d12461e4c496901f953231ba59ac031005e1b7433f4659909e1dc446f8b35168e24bc2b683390cb21e527dbc5570af53cfe02481149db30f3c753c7fb113925d64ba8f3f1db23edc4b48011001e00344938ea7130a2d4480f502d806200ac35b902ca03f102c18c835d01e2407a7c3c00d0022003c00f85931f0d3ede008800f001a102c18c8fb7003e357c2a1855701f623cc1ae90058bf6223442887a09f6f003400780111256249c81a892508160c64018802f01962d441ad8fb713121c6c774867f12421b748024fb7805600bc1168fb706722ed449787950d6e1afc81e4fb7845a00ac017820512da0c2c6364ed9801a003c0088f3f12561f6c7db89851db241364b485a120993b664ba840b063217cc76c504d805a00ac0068375025e04ac0df8106a09716844b44fb7801e00340089035124a1f6c4ba840b063240c48258fb70b3e413449188f301f6032c663835d07562aa27dbc00f001a00447db8923209e414646f88871559413e3ed86330c722624582898ca09b25d420583190022003c006859f124617ec76c4fb786ea3eda825c54520630044007800d003e16447c34f3f92ea271c79f8971209640c44c8504b9e7e25c43c9892f173e2d9418c840b00c600b4017834f07563b943dd4f3f8c260044007800d2096249c1dc840b0632258c4ae80211bfa1e4c497892d16ca2ed44498b251eae1f3c6e98b971e7e379427a8ee711c9412e1dc840b06320044007800d209616442cf897d12463f8607d80cb1fc1412e3f3840b20920044007800d06e60dd449186e50022003c006891b0fce0cbc18c80310f461dd407d8ea106ba26244438bb5135d412637287ac9f6f00b40158fb6a08f117426d4db3839636ca822c8f31abe17344be504381fe161a4e3c9850022003c00685d7003e271c820c5571abd40fe3fd889d079940f64b6830b04f140ee605898ca073165c093503180c600b40179030a06f0eac6fe503580c600b4017903387d20d3a818c369069940be1e983a0a04b1b8c33d5021881e37a280fc02d0056072c2ce8126a00303ec4914fc3885a05942134f9582da3b260b384289c6b090c17f82ee9b671674313432d877237f2132c0c5066d018e008800f001a36cc493830f00c6099449587df12f21e4c4968a99080a0d741968ec901fa38d2764c063001a003c008826512561f7c4bc84051b66249c3c9892d15320c3c1ad822d0ef21e0c015802f045e08e44b6898d0da209e43a586ac865b0cb44c4902112fa0044007800d1b66249c3c9892d061e152431a88089c6b018c006800f0022099449587df12f210146d989270fba26143c9892d15322c94187896312ba00843f88deb0f9e2e5c6f68a88865b0034007801104ca24ac3c18031005e0cb2132c785006200b4008800f001a099471a902f1272201c4968a99164a24bc4498bb516ca018c80089850fd225e4008800f001a0c3c4b1895d00423b244878323124a0f0c547840506ba0d6c19a842902ce177c3e78b9703020b5c1558aa29d93258c4ae802107fe0ecc68d8f57172e0e3c1c6842902ce177c3f98f949c6b40bc4968b2500c640044c287e916f225e26bbca8906f710446f687ce811f153472340639d92018c4bc8011001e00343c1896300620084017902f125e24d44968b650d1a241c5928a991aee023c4c4867b0cfa1b7436287090e36246c490892b0fda18e439686ff0f760f143e6823518d21f3c1e384ed1f89023e047806312f20044007800d205e24b454c8b25061e1e144b1895d006200b480f840506ba0dec19189751bde2a445cb818f1bda2a241328a9906b62574008800f004200347e1891b045e38bc71a4fc392c62574008800f00420034368836b1242248c11c8e2f1f850dee031808f1b660dea80fc011001a003c3bc8ec90f06018c4bc902f125a2a6480f86ad18a2248280fc30f203d35de008800f001a36cc4938779061e1e0c35b8d7713121ae44c686ad203f08b480cc40506b53b26817806312f21cac6f1c92d164a2c6a196c71b0cf9018e0478011001e)) (q (ReplayFast.packedGroup 6 0x249c3c98939100e2b640c38f9512f133b618e854b11bd095e008800d001e061c4bc8ad9130a249c3c98939100e019421382f1125e2ecc64c822d04ae31b448d824f1a2925a64c2896900c225c40c38063005a00bc2cb8cec98db00ac0178c6c99330044007800d130a249c3c9892d15322b6403089711c52243c6fe8c9912550196030897100c600b401780649adf029454f4c49845a0d8256cc187080a25e24c2c98512d217cc56c4985830e25e42028011001a003c030897100c600b4017834d06de248c1a783ab12d22de44a88957119e201c21481b5130a1644488897c95b3166c4c249c7835231224c8c889119e2b624b4c00d001e0044030897112d20c644878c991256271c030897100c600b4017834f07560d340c38979080a003400780111ade26441b6836f0fc62efc48d8923124208dc7d285e716f2254407d888906c135be006800f002201844b889690632243c64c892b1f6625f42ef85e1030e25e4202896312ba00843c9892f125a24e45b28b25100e1eec3e78b970fa210a421382cd030a0a9c5514c9980c600b401783df069d2636491897581f60d824b4c18712f210140308971030e25e4031802d0022003c006802f12d2221c4458889111e2ecc48388a512721e4c4c8834d069e0db41b783ab1236248c214842705e60bd40d581b5036226144ba87e3205a2efc4908d6f131218c464c898d003d32664b1895d00421a4c3488513151232643f94f8789ea19726b7c031005e1b647c3498da03e35ba4b4c011001e00341ae898d114a2e7c800892700c225c4031802d0022003c006802f069a03ec4b4836b12361e4435f83cf131140061ae806112e2018c0168011001e0034017834d06de400280ec7d7177d26361ae80f100c225c40c3897900c600b40158011001e0034017834f075610a40d48127200125d6030897100c600b4008800f001a00bc1a6836d123608dc4c688818fc62efa032c3ab069d01860c38979005a00ac008800f001a0c444408969080a4074822835d01e2049c0d4806512ae201c0308c5d12ea243a032c18712f201946078984a08b01944c2818712f22224820c951181d40760328985030e25e4008800f001a4074440904aa03b249c78ec7931823304449649758022003c006877d0f621ecc822892a80c3019444089690622061c030802d00560d740788975024d39761df8e5c9e270efc19a82a38546109a411c0c5104525d60d481d1032e064c0c3897900c60044007800d085231741d589749a33144434749758746243a1acc85f047908ce176841c80cb08cc008800f001a22044b480650b3e40741bb891b1a3225f42a28311030e25e42028359125632f43e78f1312ea0d6a789c88716ca237c3768a8e92eb0044007800d110225a480e8377123608bc4b1895d030e25e42028cbd172e361454483c3062200b4015802106ba25d407e81270fe206a42148f0b114932f61e18405062225444ab881f1112201c19a835b049e2e721acc18712f21014008800f001a22044b480650b3e40741bb891b1a3225f42a28311005e1f645df8921046e0d6c44388df0c5e18c44c48f1d1d2908ce008800f001a22044b480650b3e40741bb891b0622061c4bc840105e608cc1ad8889114a0d642134b9d8786109a032c88112d21674032420184023c4a12bc2f1045a00ac01786b704ae09e44b646218f262e7421445618f621f1a032cd190022003c0068927110225a4188818712f200b401580650ac210143c9892d12722a64403835d01e2049c0d4842907560f0c310892a80cb0044007800d124e22044b4802d00561e4c49689391532201c824806512ea049a032c18712f20044007800d0352317448787b100c931761fd8c5c80cb06a40c3897900ca0eac8204065910225a40e0806300c2003403283a302aa18863ee8cc680cb061c031806100220194006841d011a0b941d38155198e188465e5049830e25e43c98939100e24b454c888112d200b40158011001e003449583c312ea049c0d49041880a10a281ac87105ed25d6188818712f203c44ba50318c6a1fd26afc793125e0c448154d19910225a42c98fb29a171b543d448819a1626140068011001e061c4bc83111102249c818892b1a32357a818c00d0022003c0c389791102249c685898520620eb448787b107563e7a818c3110022003c0068b3d1abf007c2c78fb29a330f0c59e4d0b801a003c0088881124e1e4c4968b9b1a1640c44be4d0b8022003c00690411abe23cc2a18d0a9103061c4bc8881130a0c44008800f001a40c400f904111e615342f48d18a06303ec0c38979036a0c444b18021019615140878839106e2ed454c8b9b066e0d747de8f010b1217542ec83bf1f89220618880fb206a1f6481880cb2092204419b85e711022eac2cd810f0352189a824c18706b225e281ac59b001a003c0089035125540ee3738378a06b061c4bc83c301f60c44018802d0afa25f4065833710f22a644bac40506b90d66008800f001a0eac1e183ad1256243c3ec8da6830f0044007800d12ea061c4c883591256408e3d883d90fb61f121acc00f001a00440c3899106b2007c2ca8fb2a03f1ddc5d34359830e26441ac89890bae26143f38031005e1b7c2cd8f878cf61dd43d14359830e26441ac904c8f870dd42d085698fca41221acc00f001a00440178975030e) (ReplayFast.packedGroup 6 0x1f46a24d21878637f2600c31518011ace3ba86b296832d0469086cf13e534866908db713de028404d805f099a133c24b8465092a1e4c497892d176a2c945cd85850b161dbc07887d11eca386c4e74f65813a026c03f807d0102049c09680c101ca3b8419c8205080a274c1b889de9a8b04b409780b3020d34865a089f30142026c3648d21099a278c24b8b150a8a028404e85850bce17cc31289ea9683028404d8db71eca24b45cd8b411a8a278c2a28585092e1b6c2664d458d021b6c6a24f658f1e1a04050809b01021adc8454db78be627ac04e85e7014218925a0c9ef211a27ac2f989ef211a27ac56b892d173624d4483892f176a2ecc040807d0c1e1ae4318868100fe36dc4e78c7b212a15dc06080e51dc226247b28b4108ee351433082050dd2274a84ac09d0136150c2f48587168203c42b890389ecb2e6c5928997012225842c2858b0d263d942a8854f05ae1cdc5e487f5031a20826dbc9ef15ae24b45cd807d010227ac3078c7b212a425c7d8810915ae24dc478892d164a24bc5d986b90c62265c048807f00fa2584040865d0cc21c241558db71cd242644fd8c890bba1c5412b873900b21fcc4638a89213700bc79450998f5e017402f87c718762a041ef8f609b6f2b5c4968b9b164a24bc35c8631132e02444b0854d00c607846db88df0b0a0b6407c80f503b63fba63dc07f00fa020402f89e30a8a16145a08495186611a42eb85c313f631ec734509793de15dc84acad7125a2e6c59286b9132e024403f807d12c202042a1855b0aae15642f4858711d239a407c80f503aa018c6db909385b23fba848c0e50aed423e330876d0671423656b892d164a028404e86250bce2e2a845c4cd1fca133a844c4050fa5421e1858760a10b0f7c841c323074126ce3b789b29ebf3d7c1c6507b869a0d240bc907aa1030c8c1a4907f87b60f74036507d864a191c1a683490cf219ec0bc850120f70b0403650798be61f342c28513094141de36a8b309ecb2ba45cd8f64a0eb0db41b7804ca0e7013426450718c8e19f275ac5531d6941be2db85b90f66064c0b781529c9f0c7c46f41898b6606240b08e4ea0db1ec43e287c107c62ec2835c8fb103e3f4c33050698a82163c31150678da2090c3565065848e1294358506386161da230ac6150c4141863e78b97005e0b34544505f8a821fa4316505d8052009c332505b99da0c6c3fa50558ca63f4a7ffc5571ffe30ea491c9cf002a005c0098922a09b0c441ad446f899e11bc265504b86b60d7411b80fb141941261a680b91af13fb62bd80ef0ae93bfe22d8efe8bd301fc03e80810a86155c2c285e91cd100360068fec9f7300347dc4b6d801a2db26c4c00d1b113bce0068ef29c33003470c4085801a02126e0c00d1b81020e0068082807f003401f4087801a021a020c00d0081010e0068042937700344dd4bef801a2fba6bcc00d1af12ec60068bb0980f00346034bfd801a2ff259bc00d166d2536006894c95bb003456e406d801a01b2822c0c11a0540b62fd87cca03f18cc1c450018b2e03a27d9cd5d11493cb60b981529dab1f743e04e7587d210d40ba87c51a831dfc1a547518bf635020abc3e90fbe055c39187c882af003473a836502ae1f7c1f48083010a23a43e487c517621c6c3bf87b1044a107c1a7817508a5055e0068e7511d225343ef83e90896055c3d88bec82af00340418043007a23a40ab87c917621c6c39087510eae05ec073849509913b2e2f68e2c9ceb00343ef83e90106021473a830b06121f2438d822506921dfc3e24e758fbe0fa44af841f089d35fe1888d7f0f213456191841e99330e540ef823c953b11ec23c8a9c98db150436784c897ff16242888586931b2b944c0898c966b08d47658690938f161c4e3810e95b3080c4c6c1fd153d26260ff8315067126162cd8bbe92fb2c1c2b649798b3615a24b8c6e70f5925b62fd8eb292d31c5c1e287ba92cb165480e49638e8618a24aec7d9201520ce2a685e90b09203e08982550859196e4968b25079f1cb468d42c98c021f42063c47d018e3cb212bc60317d107862a685fb0b0d061e29c875e830b06d4087406588122a8a031c5fb0fa101863ed87a4806315142c4402f830606143e8402d8a46138a015c7bb00432d94451400f85aa003a008c1e103ae0cd2007c2c9084d00360318965005a0044007800d005e01844b88985124e00ac4c4834f075600844b68b350e122ffc6fe892a80430044006800f00622484030897100c600b4017802b13120d3c1d58ad9130a249c0c3897912c6257401083cf0f3224d44968939120e2a64403842708520bd4179823706b61db41b086930d22060464c851302ce39d2018c02b131200c40178ed480570044007800d130a249c56c806112e2061c4bc802b005e1e4c49689391532201c032842705e2095c3748c6d04fe08b41b5898c84af061c4bc8ad90022003c0068985124e1e4c49c880700ca109c12b82a712c6008468a865b09ea205232dc011001e00344c289270f2624bc599892d15322e6c0c3897915b224e440380650852095c21382a71f66246c179896912fa345480085450d7e24d45b8806112ba00844078833008e033c2b6865b08f2098411787f4a00315140c3897912c6257401080fb03561e842c485111ceb35a473a4fb395b20c7407e835c9a2b0044007800d130a))))) (q (q (q (ReplayFast.packedGroup 6 0x10144a88889119e31ec79f8cf113ae32cc07789e299e322246784f3f816617cc4f54cf1813e026c188904d155a08b44e7837704f932ce67889cf1b522ab2077c8cf0dce027404d854519661e842c389d7139e03c4598836d01de0492659c889103e027c04d8311209a08b413c827d03f20ddc67089ce98f7233c32780b313d601f404087890c1e17cc6aa89e30a8a1e846598c7a955302cc60789ea91d7233c820440391d6185a059c403155202cc4f1858f16812ade3848ab69db7030419b80e513ad393e1e18db786220cda688c1511875100e05989e30b1e3e12059c4030b3a02ca335c7d10ccf06342c340b38166277c7c287e71efd02ce201859d1efe100c33389fb0ac6028404e859f0c4a179c059836f1b6d02ce03f807d01023b84059837713a632f45bc40b3813a026c02d812f025a02cc0764403880619ac6844b118d8e1e92201c4031622179c050809d0c512c464968b9b0a8a3442335c66b0807100c554c7e313ed203e06583c306222aa440644038cce27ec2ef85e10a8a273c4cb809112c21e4c497892d126e24e45928a9917362eac40380fb0f4216245ff8e4f1db60f14626881508061db482d849d101e10045888360901f02444cb8961189a100c18d881910c21fcc7e28a8906c206ac407823c9c9f199c4fd8dfd1c9e3b6e3f489de9c9f1e4c49c8807125a2c9404889611c9e0a9c3f989970122101483084289c9f10142134df1878a1c4c6fe4cf781960cf2671c0f90c0a161a661c5151db52e165cd8b251709325e2af815119031ecc2dd4c4584320d3a621c4070e721f3a564c3b30f752a76075834e91970f1421346678fba199a406c4051559199e406871b0ccd2036050809d0c52020403e86110f5e1f1433589f70bce20344eb83e907be277c4ed879307fe2e1a406c66b13ee27bc7c28b13188619ac4fb87930a8a028404e86290bce3e145cd8587010201f430887af0f8a0eac49b8bab125e2ed45998545132e02444b0859d139e03d4065856d067a262423c8a9d040a1fc40b3880d1e7d19ae2cd8f848ccf3aec6614471880a2bd2235d09f00be020423889f30c92138c23589eb188a3202235c47113e6199c4f780d300be232c2358ac913ee19ac4fd862f0142027c04d8c97195a1adc264869f0fba1d9a64bc66b13f61c2464b4c81959227dc333847113e61e4c4968b9b00be232c23589e30142026c2a286cf19021612238c0810d0211c433388cb00be11ac050809b19c6131a5f6c7df17d911c623884aa99c7199c4f78ac913ee1ae43178ce319ee275c6f880d3163d37c6671877b0cd627ec33387090f8e0fa44ef83ab13de2b244fb86b91196278c3c78939100e0f7c4ed83fb084e0a9c4978f950c5e15146f8832111bd37c646589e30cce27bc23c847b0ef619ac4fd87090f8e0f7c4ed8ac913ee1ae43c7892f0a8a18bc4cb809112c2205472787f499ef1dec33589fb0cce1c243e383ab13de2b244fb86b919ee35fa699c2a7084d33de33380d313dd338e33389ef159227dc35c878f125e2ecc0698ae49607241c58148cba13e199c6718477159227dc4f7862f0982163c4f580d30f2624bc4968bb3164a198c38480a1013e17cc46587cc99c7199c4f787811fd93336050809b09221322333cce312a23334333805f01021914271866b13f61dec3e087dd13d6311469987cc99c72b244fb8b9f19ee3336321866b13f6028404f807f01021c6c85146a182a20e9a335c6a1159227dc3db866b13c642944f78df10d7227cc6668ce29be32b244fb8b1d0f021a8433589e30aea42944f784770c5e37c2852c781150519ae335809d01421a843128ca2a1431c2c32f46a180fa01fc040877b0f0219ac02f86a10c8a138c2db8e690a9a2b244fb864313e6191c47487930b9a24bc4f18e3d092215ec06f83111dc1312e371827e98432ed41e5816b06791a863db86a113de2b244fb862f01a61c2c65646a193de2b244fb80a1013e026c02e805f0d6e1ae435f89f313a6192c6668c210ec61a8434f827d04f21324114846b06ca163c3f5466b959227dc3db862f00fa020484f866b13de428466680d30e1632b4625861b0c1d428656489f70cd627bc2f389f31a722b5a335cac913ee179c050809f00fe02043218d330e7e1f344a88b9f0f1e1adc33587629a67190c699509f95923dfe5a089f699c72b244fb80a1013e026c35b86b90ec6133434f89f28cd7028404d86450db619ac70384c8999b017402f86430e5131c67bf852e918b23142974ac98142026c0408ac913de190c32286df0956132433580a1013e01fc04090a295932b242ca8c710c9e3332638c64f1592028404d805f0d9a31c42ca869f213d31c6050809f00ba017c6718c70a13f11ac264509987560cf2564c781213e278c2ba80a1013e01fc0408ac913de190c334866b21452b2684c87e313d61f5c4fd87e50f02427c4f18577214a2b2438590a0a14b017c32786e521321f5c050809f00fe0174040872921471cfc3b150a193f6277c03f807d0102036406f89cf1dc206d41e18a8f080a0084214509f8142026c02f8563213e1464235c46b092931163c0877b1889427e32180a1013e026c03f80810db21cfc3b1866b0a3142760a885bea1331dd45d35097813e026c116823713a60dcc373827ca12b15347268062a11b37541234f658aae1e1a6dbc09d0136) (q (ReplayFast.packedGroup 6 0x1e444968b251bd62e6c49a8b71125e2d9406389ef08d6265c04889610d8a275c39a873309e62a244e787f305520a9412f80fb045a377c5e449d7816632244f544f3816627ac3db80c713de265c050809f0122258439587351bf21d9c3b189d70fd6039427983670cea0d42684c0c71a4a27ba66ac9b30f4132a61168b4c99331f943fb4c8386ee2f9262dc1eb04492fb61ef87c687a33a9c1e844f3816627ac2eb84f313c603942bd4aef81ca0d3a554cdfb0f2124061e18fd71fd122ce1fd8c8290bf0dac2cb80e5096d1ef63c789f689e702cc4f5807f00fa02042eb85c72146278a165c429085e0b2c17b41ad9946278a07bc31106bd03be07b811281a718dc0eb865e818f193c04f809d013601fc03e805d010203bc4ef890113ee034c7708aef125e24b45da8a99018e1adc35f87bd13a6273c18881ad066a0eac07d835d06be0fe4205822d08a6276c13c87df045224ec4fd832915520e820d6c0c70f7a273c48089f70d7e274c35b8aef125a2a6404f809b03f232a413c822d01f6316a063caef125e2ed4040807f00fa034c770890113ee02444b08bed139e217c4e98205035a1dac3b79029163e0cd419c8ce1055a13cc22f80c6835b020403f807d01a63b8442f89d3120227dc0d689fb11661db4385902891672584048808100fe01f40698ee1016627ac5f689cf15de24bc5b281ad13f63f242ee8bb310be274c82b88151f8e08145da89970672237c0619030835b06b448089f7010201fc03e80d31dc202cc4f5885f076a276c4e9820517da273c577892d17362c944978bb501de277c4cb896107b2326419c80c3212e40a431a8e97116641e264cc0ef13be24044fb808100fe01f40698ee10166217c1da89db07b2274c3b69097205106b6040807f00fa034c77080b310be0ed44ed89d315de24bc5d980ef13be339438481ad13f62f061ec8560835b2f04577892f1766020403f807d01a63b8442f89d319ca081479d84f30c622fb44e780b313d624dc4788935120e2d944cb809112c217747e48fc711be313402c83171542231c22d868f0e6e06b47584bc195de24bc5d9808100fe01f40698ee110be274c6728205176a03bc4ef876f066a0eac84b870b13f5217e66a8aef10be24b4592872d1521217e05989eb15de24b45928cd51a122fb44e7892f176a020403f807d01a63b845e090210626093454c8893132e02442058dd315220d7471485ed1bda2a24410884310be02b464c4d09816627ac2fb8dd299ab2fb44e780b313d62bbc4968b9b164a276c66a85f70f9a144c70d4cd5810201fc03e80d31dc22fb44e78aef125e2d9466a89fb1f9224b454c8b251a1106b60d685f91e51345639c87cf05aa4292684c0b313d617744cb809112c2176c3f9831120a635da66ac0d317da273c577892d153203bc4ef809f013a0f643d88cd51a2a03bc4ef84370f893356040807f00fa3b841ec8311013e027422683f915592fb65f689e315de24b45cd8b25016627ac2f98f0117920d542a28e6515dd2fb62cb8cd495df240468447bd81a624044fb80ef13be193c02e86b70d7e274c1b88f3f1951034e48089f7167201f403f80810f7a27ec05989eb0b8e39a45b2890113ee03bc4ef809d15de1ecc20f80d3190a1afc1d58bf913a52bbe57789e300fa01fc04087bd13f602cc4f585c71cd2155c5b2890113ee03bc4ef864f08d6028404f809d0136017402f8729190a0eac06986b70d7e1ae44e989f306ca09f45fc87630d4a2fb43c340d38f7a27ec385863315de278c03e807f010202cc4f585c71cd2155c5d9890113ee32b432e80d31f612bbe05989eb0f7a2bba68ac7df08a52fb603f807d1a291ef607789df07d2356407789df0f7a2fb266ac9011efd1ef63d887bd19a935660778d5913bd425e3848d598fbe1f22665c09f013a01fc03e84551996115a6aac879066931de00d80e8920324044f18c771aa9321e66c87d298ef24044f1859501de277c3f28bbe920302cc4f5890115df175c4fd4901990e27cc07789df0fb621ec4e9808100fe01f45778ee112021e2463b8cf98da6018263bc20506ea273c1888ce110f22a6463b4c87810201fc03e80ef13be328c4fd8aef1dc21f6c4808cf9013e02746ac845707b2321a6acc37313a6425c18886bb1ab24292651c0b3194533e607789df0142027c39587e519f142ae2cc8d2ea1530a9c156842ea14f0a9417b4c6b96ca31aa79fcf3f045142963188690a147155c7344de38e1618cc642865f19eb0eac0fc8348955302cc4f5807f00fa02043d985c71cd103be07789d31552427c4f98cf513ee378c19f509f880a18c435d8237120a1a42820c9530f9d33d667a8aa9080a02cc4f5901d0b4216542f989cf13c63fb63e980fb1a6b25444678f00955333d407789d30e562aa44a88b9f067e34d44fb4cf593f61c2c7f689fb01de274c202807f00fa108420e80b313d602042e38cf51cd2275c31990410f9e253c5b2868d0f761c041d583b30502276c841c7b32105410605980a1013e1cac39687630eca27cc36687ea9fdb193c02e805f0e5133d6102831119670f0c67a8a8e81df193c050809f00ba017c077872b196627dc37387670ec61f5c3944f858abe15744744f3f813e026c13f81e904f933c613f827d03d208a2659c0b31e3a27aa63dc5ed16f103be077847113ed03be20287cf0dce) (ReplayFast.packedGroup 6 0x16c00b4bef80b62fba6b1c05b1ac52ec602d8bb0980f016c6034bfd80b62ff259bc05b166d253602d894c95bb016c56e404d80b60132565c05b159501b602d806c9ccf151473350398a92152c55c50318d9e1cec25386aea04b016c02f8013002e005402186aea00318c435c865c9ff31e142ac855b069a084401f4fef8c664282798c05b002e3cc27ebc05b043e3f6433d850120f53f3e11b8a6e9f7f1ddc5414f39962e018a6fbc05b20fd00860108ac89b3f03841b38d9e92c71d044b14bb980b6005c79c4b35834a37da211c405081629546cb8a46854b08dc35d8631040a198447b88ff15d22a644338b47214a1a4c1ad835f166a097c19a83390a260634152842302d235a45dc4fb98ef21e0c3588daf05d6091a7d8c01b0032125403582289f5f278c40a4f8d8206069a7c2c05b002a004c00b890e9a171e246854f7f86e61f944b84f698f061e040d18f689eeb00741494f538f121b543564f3f86560ca44924f2982ea0732779c149074d3b6e35c8a329d631ba44fd485d90ba2152756c23704720822753c40b0fa92a5e35f8a969d2f016c3af853f166e1f22748c05b04e60132744c377096d39964a78a909c8b04040414e139a361e745644e0f848209ea701c40b1bf7237c6f6c94f0fa9349615e83a09a472b243ce8f709a3f1cb484f4d118a82166c3114ceb8dca166c2624ccd8632289a665ca41040a285265bca2913fe3d445134ca380b6004c7dc45a98b5229642e68a62993b30cc2db418581960612634c17907ed312e2a28d610ee2127c24e888f157d2f0e188854501f6032c556888d175621444e34b9180b6005400b801312552d062558b078996133427e849495b3012c13f49fb809609f24fbc2eb00bf016c02f49b78d7626da1dac32f07692046188881093df1c3c7fc46b380b605c403646af8d661aba4f5c5471ee9278e3b6905a93bf009c56c49db80763fba0dbc095036d265e4c58eac93031c747d749338d762602474c4611c89200e31c8c6888d71aec7a941ad8e7a419a063c03b1f7d02de3258e1281671ec484240a188ba3f3a04fc05b002a004c00b89208137016c00a8013002e24ca040c80300ff016c0098017002a26ea03ec05b1785017e00a8ef280bb362c530405b818e27bc36d805b13f6017c040807f00fa017477080c713de11ac1888ca313ee1e4c497892d176a2c944ed8d11132e020403f807d00ba3b8406389ef03f219d4400833480bf33ac04d8ceb00be277a04ecbb51ab5017e050809f035a1f7c3b4405d80be017405b89de80bf33ac4fb805d13be031c4f780b316823444248848513c6017c2d18c9d0a8a23a41b3879304322c1c5c8409b80b627ea02fc9f713c601744ef80b313d6027404d8b410f26168c496836701ae2e6c02f81248f7b1af46a8405d989627dc02e8951173e1ef4651c05b199627ea625cb1700b91ef606389ef0d6e1b7c3de49db816632dc4f5405d818e27bc02e8ca313f5017602e87730ef21ddc66689f7016627ac03f807d010233ac62589e30a8a1e4c4978b331126344423b856d0b8603047348d1f069e0eac1ef8c3d13b616fc1fd83191d11347e06389ef016627ac33a87c707be30744ed4d11818e27bc2358d1080bb017462589e280bb33ac06389ef08d60174688c1ad0ced017605989eb199a27dc3c9892d153224bc59985451a2227ec06389ef08d601fc03e805d010211dc242856d193a170c0608e690f5e1e1c7c28219069e0f7c4ed829507f63a440fb4ceb818e33aa688c0c713de328e36d805b80b61c2406389ef08d619dc651849113c5342639687d2999b031c4f78d2513c6332c65189fa9997031c68f89ee9897031c4f7849108d606b47074b91818e27bc235867b1f1a0d324cbc1ad0cf117a61e18cee898f0ca43c340e9803203a20d6c0c713de1c2438d805b13f502de1b487e51995024636c8afa80bf03c46c5405b835a031c4f784c7016627ac03f807d00b602044cb8ee100be1e4c497892d16ca2c942e38e690bd203a47b080b70f7613cc1d589db0f6602441d18a818bce0fe43e845e980fa01fc04080b313d6171c73485571501017e2f4805f018e27bc5c8821311d2156c06c8a809723020403f807d132e3b8402f80c713de027c04d8b911896031c4f7812106e2348c4ef879107860c444978bb51db52e4604e809b00fa2a042ad810720712a060638eeb13dd27ce07289d386d60d324cbc0c713de124406389ef00be087c23590248bd3031c4f7848b00be11ac2f4821f204917a606389ef091615642bd85750036016c80044f387721eea048c7b31a21017e06389ef016627ac03f807d0102017c4e980910d6e13cc4f98d0913ee12446668497094a138c3c9892d173617a42e3857b1cd2265c70185b6932f02cc03e805d0102017c3d9860f150216e24b0c405209913ce06389ef0d7a131e69289f68123274c05989eb132e02444b08d0913ee13cc4f982370f2224bc49a892d16ca2dc44838a99098e1a4c3dd876d0c7a273c2ed85dd17222052263c791125a2e6c54c8935120e08dc26349cf85520a9412f44c7892e031c4f780b313d6265c050809b012225844d98491098e165c4e787a101f617d41af83610eda0c6c18e90930d2135de4968b251719356636486ac93af07cc12344f39a1227dc3c8892f16ca1eec05989eb075617742ed89f713a6))) (q (ReplayFast.packedGroup 6 0x44fe23b86b70d9e34fc88e4f4183de19a489c801509223d0289cc1a5033a44f27a0c6e50cd2022417482e509823d0489f847722713d062ab80191e8244be3bd912e9ea33a647a8513f85da022433485570032130425880b70ee63d062bb911109ed19a60f786691e82191c339913b002a053c0d2913d987a16e289dc32905d244de14881f69e8319a40f7801d08ee1254619806b09623d0436786e5034a0054148807d06521ecc89b8bed227607dc374822aa2771ecc3c087c7073216fa89bc6b707f244742f38d3e9e830ca43d983f90b7216dc0a7839d0f021ddc00a807d05da07dc05b81f90dca41025dbca1f14ea2bcc66c8d508cd3007400c8bb70ef61e043348495186601a47a085b6976f1b6c5db512d948a28ec59e8a00976f07bc25884c1003a11dc24a8c33226201a4896806b003200540a982ed0b7244dc2df8777016e183c89c86eb04562edc20c513983f20fe48205137802a0bb41fc87730dca005405b81f9208144d63f48764a0831adc8205133970223da896d12d226306940ce85b98b721df42de512d802a01f489682e5225f1dfc0fb512d8032005403e815305ca16fc3c281f683df07bc895c08b011a107a888c17102a5441688281e5148944163c781e5125a2cac52150a1898215da5fbc31317ed25f64be878e9fff18e452e4fcf9f9e28725f3c54514751a768828a5a83df02343d9832903de3ffc1ce869d0c8e19cc36e86c522211a7637287b303de3ffc1cc87c72142148435b86070bce0fe43e88951173e1a740fc879117cd448653b8e0114fd1a762ab87b308ee1adc890864b0d3944a621b84330ec93fd61b38ff497cf29dc53f8a711fde2f9c5e450a183de1ecc7ff839902920e742ab86b70b6e1374367806d0f8e0fe423b912306120b0c0fc90a12239448e046808b083944863e383f9223a1e64497892d17662c948908af314f944863e78e01072d447653b8a7b14fe2bcc87dcbe71c0142867318791125e24b45d98b250cc20e5c3e750419cc644a41cb8b1f12b50e5e3968a7483df1b9436d83290f66023400e84770d6e1254619806900d613f436786e903de1e0482086070a5216d41cb822b03d62fb41d383d322410e5e2f383290706023400c83f9072e1f1c88e9122872f0ca41cb9110a08300743d98c330d6e11dc24a806909fa1b3c37481ef0f02398c26083f9214216f487d839d0e561d1c311904103f244a63e7895111f62e7c330878f14ed4106731832907f207dc1169041120e1a4488fd11f14f907be3d985bf0b6e0e642f381eea24f29ec5108a75224b081458f41ef86520e0c00c83f90f8e448c3c581ef2239448e15287d112a223ec5cf878f1c0229da890c30d0fd61d9288fca6f0bae297288ec08d01160d3c0758fc10839446e1b690b4a2330db41a442a594f227244fc8a7d144a28dc18882a4a22f17cc53951158be629ba889c64b15a9398e3198e62a22309240fb510f9a6229f234ec3290f661e1c2df869d073a07da886c5f314e1442e3e88be70cb944262f98a6ca20f1e2c3c351058bae29b2881c633163d42863d9910309ba4282881c7b30b7a0e643e35101951e43fe52490fd8bae293287dc5b70aae125427e84b10a553ca6834858f0a821fa457b8f290c4943e611b8c6ea1ef2ae41ad4ef39bee3bca87ac2e9083902ee0cd80bb020d43ce53e90f18b9a299a581c6b916064292877c6db17bd2ace2af8ab2a1db087c1b28350a1d71f843e250e9846a439e39886909f531fa47d450e586161b4413e4cd591aa221c66a44f78aae3ffc7b144758902132427b8474a17301b41f290b89c1f084470750e38a8218a2870c6dd1fad437e2c78a82a1bb0c8440450db8f060d3286cc6430d561ad43658246a1af086c1a850d58c861b2c3564e79826639e2869c2e9048d434636786aea147190c85150cf890615d2866c8770595432e30d857484eb0bfc13a50c98b9a2952863c3c308513e7e4fb86b09c2f1f0470b8f9ea18b1cec39e8ca285771d9c3af82bb0619430e42c8814a18301b42498574a17f192c324803ea17b164c2bb50bb84320d3242ec3010ec50b3e0eb82cf053a21720f9c1f303da09e20c2c0fb19c220442eb85d90baa06141038ed89e471cd4791503d8a8a40f43c750b981c20d2a3adc75b0e9e0b0a1f2c3e707ca01b26b7c3c3001e109c19a8f13049e217611e885d04151a2620286890c7635ba630c3c3114a25144a88b9d08522a3c153906102ce318285bcbbb06693f463168fd10c4535be1e183110f9e25444a78957103e22245b2880706b60d745478f13066e00440b584f51add33e63c48cf88427084c33d4d318e5a34c43f650b584220d22859c7c50f82385e390800c8eb31d641f783f11c2d1d663be90b116da1f1a313c7590c4d42c63c280e7069d42be1eb83d500d942b61d58ceea1471b2404050a18f8e427e1f183e100d9425e3e287c107c62db2849c4d31545385e3c0806d16da385a674c34919d20d3a842c7dd20cd2b3e3198c850e162b3a6aac8091aa934ce1568d3285470aa41515081863608bc80c507f929e224c6c6507da0fa287c35e8a74a0fb1ae435f8a20a0eb29e435f8a2480b7016c83a507b80b641ea839c05b210141b602d9072a0cf016c836505b80b641f2006c05b00192db602d8b6c9b13016c6c44e1980b6386200ac05b0029004e02d8012802f) (q (ReplayFast.packedGroup 6 0x19cc3d98bed213a1b6c24a86e9097a01a419191bd20be1fa41e981cb22fa0e84075860706a2112c89a82e70e7d46f635b909d1f833f048ddd11d0f1e24bc49a8bb3120e3804899517794ba286468f8a48a23b294c202911c9f83398c4c389ed14ee29d452d8a1f123a3f041cb81d50f1e24d46a18e67120e181405490e913b6200a89bc14f0c1216e27e0ca7722ee296a7acd13700292a7619183d31f822a72339c3230f6613e46198df70ce60e84679914f02a21acc14784348c1b02343064cdd88163374548464d8aae19347ac84f6a373022c7a051b794ea2884528899f146502f637280bca307460c53e51b5869e0d241b780eaa36728648d8c2371ae946468aa9191144d02f636d80bc879f29bc51f83cf149946be3038622a35b164c84851ab82ce10ba8d4c92d164a1f34396911ea34f1f4439691a0a34b03041a751a3948e28fc2eb8a3aa343290c1ff8a508337068c0cd85b8a33b18248ce85b8a33f333468d8c89147d46760c98628a337038c85e51998be628fa8cbc09b1ee23e128caca4921fa29528c9ca59145e2dcc5044f439e8628aa8c8c3c31471463e584896ea31b03ec504518b9cda27a2896d12d144d46264448894a30f430c10449bb82d625f205bc07f016e26ea8c2c3fb1491460e2eb8a6ea303374c521517b94c228dc5b98a10a2e7083c0fb516584360d22883c4f3145d3d762918c3c9d67101451c4e8d8386417a702c3b9072533366448a4c8c9b16dc64e85be852b0c4466640bd88ee1adc05e87810efa1e142ab855f092a30cc034806b0d9e1ba48b9894d0f821f7414a85b90bce19346f78951173e3a343c7823714450a560a9808901060a54124864d03ee07e47028f5d144538167319165163e3d3a326c64d14e229ec5f9c5f31a6119363c78935120e1fb452191151d66294205ed17b17e613048c084950f5e30cc2df80691c0a1b3c32680bd220d46063d784f715ee32760cf8f4097e71ebc64e49ab8d9e1ba44d58a77144629fc53d8bf31c0145fe0e5905e8fff2c943ff4caf995e38028bbc54512f926ae3c7892f0d6a2ecc4d5901b8816291a4d5c40b22ed04be09789ab203545f626084bd0c4545ee23b86b70d9e1ba48b9ce6322e61e3c4978935125a241c5928a9922520c646e989e722f315fc46f51779c0229028b7c6cf0dd245cc3c7892f126a2ecc48391331c021a727a7d16f14813ca62bb80df212241bc7a78f28a2eb291c1ff8a54a2e72914205911ca2e3081451b50a18026054a64ecc9d0b6e3d3c8505103840a440a8b7c3fb149d32de65b8a2ea2db181c295516b85ca0b7c161516994f6459e68f8a52a2cb398c58f8bb697e72fcc6a8516395e644528b0c41d22a306948a8515f946e355c508514f8646453a8aec1a119452ff63ed8bfca2b71514530515995e629728abc0fb140143b61f290eca2ab0ee41d98a28a2a70f941a5415b8e16056a882c017002a004c88251518116067461e85c0a29f37dc1a7514d833a020c2af85baa143155c85085baa297123c036514999b22bca8a3c7b3156610d42db51438026148484ec7b30abe42726b7c0111add45063b984f6a27f2bcc521831307723b94279513394fa354451251299486354450a41ef8db607ba890ca45146a0c4c1c74f2181b602fa4b3cf2112cd442e5f387a114013936495801f0bae24a2669c31319a52c2e52f8a4514f628d418985450cd318e47268af288632c2c4b9441f95e629420f7c1ef07f21adc21885572252107c3d984f702a20e643e384350b6e448420a85e708ee442c33451218862107c3d981ef09ee054489491330839442e3038017221519a62418dc0886b30f42338086883f10c4894841f0f5e19a427b441f886244a42ab83f90832107c8909141227e16443f385771e8213dc3b987a7097a10d289fc5e7227d4506894841f011a183a665cccb144d44e62ab85b91e8215da885cb91123a18cc385910aa267120c0424f519ea23dc2894c08b227144862188557011a022461e85b921433d04850511186d60d2a334cf410aae4282218c43118664444890866922621f7c20e51218f661f02888c1ef08621b941fc84770d6e44442f386b4a2231ecc61984770d6e2acc2db855d1256249c882c91d0f1e41065618e008cd310c43d98c3303de0fe417282df0cd216fc0a883990292410404250fb91123162820c477090201b416181f90dca1b3c82046b5a2661f444a88b9f0f22448221bc01f0bae3f32218c431086e067420f4437886230cc2dc81a5083d10c6619843103de19a435a85b6886b10dc21a4f41816a444235ac08905be0bb404684bd083244d430746698aba157c0424435886a18b2218c6e50ef612c417482ed0ee61ad416f84bd07f210c433491350d6e1ba488246698d6e11dc3d786e9223a1e44497892d17662ed459287cf072e38045238a3714aa267c512443188321dec25882e905da1dcc35a87af0efe1ba435b847707f244742188e6305da12f48948349176e07e458f443185be0bb41f2843109fa1d920f7c1ef227200547a086690c8e19cc89d46699e8207bc3349139002a1ecc27b83990f8e155c61e85b70bce0524194838305be0b941fc84772282444c8a186b70dce43ea8a2ca4f078628c287dc2a50fa243ec5db5143891a01b410a82c2a2833d043d9866909ee0e643e3855703de30f42db85e707f2) (ReplayFast.packedGroup 6 0x16740b7c19302de0732063c83d0f5e301c36d86b70f2224d448387ed125a2c94579872d1a86200c5b8892f0d1a2ecc73185a5176e44fc0638405142d031e4f782d50a223e242059029040a031a41ec6db107a29f453c8a251ed644a611b8b02907b1b6c35b883c9e871fa4834483d8f2244a44978bb3107a28845198a75158f08147f7483d8f2224d4483892f0d1a2d943d98e630e5a350c41e85e7017a32143858ffb07561c043c28f42818f031c330870d10d622ec22d8fdd09b62b1a7fdc68d1ff62b4a8ddc72d148546be25f8952a35314ac2f983cea34f18ec3474ab7976a2d942798ab715d545c6073857aa2df0ee4189838c961f08d458751678c0a1f5289bc1b1154544a63c8892f126a24b45cf8b65120e2c948949137146644fe6a88a12a26f102c89f512787aa0ad41d051258d1a1bfa88ec23706c1440e444904c957708dc6a8831115764062350c32b0d4142e66fb83a2a0df1adc613506b8aba16ec2db814909be01b27fdc4d10b6d3d0e14083a09b1f26646c782229e630d9c85c4f2d80263cc20f7c41503dd0be66b4887105f13c6e67983a705ca0a4a73bcb85132d363e15e83a49aff200c53d4d3b8aba005c0a785c098df32f46074c33a2120a925c3ca53078628d24ddc23714310f868a7832305620f824d5c309215e0b0a493d0af0749249653d8a7722ce288a490c5992121246e3038609002d23e619187868eb70c8c1e983690c4f0e8416d844e83df0c0c22940a58dca0294233855d03de16dc3d7801d228e11dc35b86270db6120c8b747478e16348a313c0a50036119c2ae81ef20de13042dac6270c4907be05284670aba006c0f785b50f5e16fc26a8f2d0f8d1ad63d08a088ce731bc50245b5814a07bc24284770bce1adc4d5452ba34e1f320f7c0a5090207ba258ca2b040a28620f7c0a50f66119c2ae85bf029212c40f743e19bee0e820f7c0a508ce1ecc2ae84d50b7e0f8436781ee897b101452942a596f2293a0f7c14903de121435b847707560a9424090ae854b179c15241ef83de12f43d9832307420a042428e6308ee1adc2958a7f14f629dc700870b0e5a23dc56687008a571ecc19183a10902179c35b806d051a005c303848323521e3a25ec6e9090a398c2f3801d08ee1adc1138481090601b43ad828d002e181c49043e18d9e0294233855d0f6616fc26a814903de0f84191848100da37dc1d0828d055e146c00b43e1814a119c2ae87b30b7e135424281490bce11dc35b84bd09021ba403683e1003a089c2958017051a0bf4161452b8bce14a47d1891b2239146e28d85290ec90a963a386b51a861cb48b640bd98ae287a052c6e50dd2029405e87b3054a1b3c36d86730d6e1f1c2f38477075614ac51a8a2314ee23e453d452b8f2224bc5d98e631a8646ec74f8661040a3c42052c6e90db619cc05e87b3014a0a9477185bf029213542f386cf0b6a0ca473181ef08ee1adc29583a11baa266414781f51eb201b4303848d124347048de91a91c2a1e3c73b8a708a57179c23b83e1875646ec48d8caf14fd0a9636780bd0b6a0ca436d80a50f660e0c33981ef08ee1adc29586e9051e0e841d583e107aa0a9248dc791125e2ecc73191bb1c02385433042a5976e32bc152474794fe32bc53b45b58d9e029405e86b7228e179c771909d124e34ec490452b8f6616dc2dd84f9029201b2258c4b100d9130e0a783a889630f843e3422b8652192c7ac82450029066e14781f6814b1b942af85570a8602f43d9867308ee1adc36d8495097a30cc258806900d613a426084c301da1b3c2da87c10f8e0eac1ec86e9210a1d1c731822b12360754492878f125e24b449b8bb317362eac478852b029e066c2dc85e71ff6462c0938967170e2edc8bb916d163e19744dd897d1f0616142c382ab014a127454f452b8aae24942af80ed03a214aa492ca2314ee28d453d910d11f30814396906b1b1d14ae3c7892d164a14ac5178e9f191114ae2ab878f126a241c4978b33125a398c2a19127124a14ac47c80f1024e2edc8bb8d7f16e608144fe49258f0a1e0478d8f589237249c492891d2206246a2dac1ef017a1b6c3678557092a01ac33986e90456130403484b1186612f42a184770d6e398c8928f43226e16d27a1ce63237a470470a8e0111ee20247a18331195d38568b88a248b6b1e143c085b507ee1fa48d78e14a24b1ba42af84770d6e249c492891d224a246a8b6c40514a116d689b87850f021ecc1d18dd50b6a3d64311874722d94716346870091f3179c47c46738dca19ca5dbca4f080a2eda339c4c10ce5470e19183d31fe944163858a4ea083124c8a74673817a1ecc5f686730aae07bc35b857701ce037c82086c506461ecc23b848d1bee01b41d08cf3051e0a340a789271256021c88250418ce6155c2bb80df01ce02f43d98bed03de11dc35b8491091a0c8c6fb806d07420a3c493891d125624848208ad68ce71304339517d869e04841a446738dca1b3c3394fc183f21992339c6db017a07bc33986b722fa1ba47e051bb94ee0e5c6a14fc18f662fb423b909d092a01ac0348fc1153a1ecc5f68477237646f270ac0151eb2385416e8764a38346f458f91bf94be29fc2eb8a70a37b1a7453c517d8db6125403580bd0f662fb40f7867308ee1adc374917d1f83427419187b3044a07ac1d083d31f8145f623b80bd03de)))) (q (q (ReplayFast.packedGroup 6 0x48f61d987bb128a222465a4edd87660c4c76e4e479c8e221a3f7c7ef247a3e963f18fa4a47b166c3f7523b8c62221c445888911be241c4a8854f0aa22a145e98d85157148e61ff8edc9f373d5c7cd838ea46f0c647f191b0a46b2b4c52d52339dee2542918c82d18c13b760658c15982a31823f7cedd14e629bc3f7921d0f3a47ea916c31911be221c4064f518a8a3c567b88e5b129d3b7688f87ef1dba291c5308a79222e29543188edf8a8a39ec7b84edd8fde175c90d4ac58b7604c45624af98b423d42562c5d71492461418c8c0f07663b723f7cf41158a0dcc91687ef14e629b451f8a2f143a3f3c4d7840b16ba38a23f7c7ef0bae3c52562cf410fca488c3d68ac514e629b452c8a3f14de28bc7a183b90c62151440488790b4230fc5044ac5a23e488c3f287ad1e822be43bb87730b760a5409885a11ace3b7c4c989c913f2298453c911720362b1276fc5d71dbe28aa57cd22315f13b7e8d183130bae0ee43f7830b08aa0fe476f4f418fca488c57d83690eee1dcc3d685bb0b6e48cc9188f40a46703ac8f7923187ca13ec29e84dd0ebe1da4170873e81d702d40b880ea9e8347bc08e8f41033a1142917c6bb1fdd47565368a1d1a3e29327a8ca61140a3d44524519d94da29645178a1d0d76475278ad01b052a264c4e489f914f2445c562c63118951fbe0f28a3a8b7b05cc0bb8ccf0b7a145c31444ff998e1ebc78a8b37158a13fc8ce87ee9eef293c5208a3114b629b47bb8a0aa45b0794521520d8f5e1f6466387c1001a13ec27f919d241948ae3d787d7216548a60f28a269583291c5308a731422295451b91751581489e2ab85910ae9489615b82b9069d48060099200a4471b940634f518be63d42097c0e506de1664097522199b60d828e7d1cf11b9487e0f48040a43b1cb48cf521b94c2292451d8a5b0e5a1c2c7095219881628ea90bc895071d485618c8e669f0f13c47c35213946218c45195211862638f2096c197034204b28a9c36522a5483e182844ca41b01a43f7520ba36229ea904ca3b137638a2903cee107723e127d7c49d1f5d481653685d714f1480e15f914ea403005400b891c86af1a4c1ab8808a3ff293c53691f71415428652a8a7323ee284265dd0a1002e32ea8fec72b15a547ee8d1869d0e1647e656490fea3ef06d468151f5839218a28f9c37108a947c68aa87baa3df1de41a551ed8ede26da0c0c181037147ae444880ca3d30d4c46f51e7989e293a453c8a715e547960a88086a3c7165c2ba50898be642228f0c631195909d62ce836b01c2071c25b423f847e09d22f2c05911ce17928efc40518c147760ba8177069502ae05580d0a3b71f7c3e48457038a2ec28ecc5972121437675f90dd1541475e3e2874f0f8d066e194819a9deb069477a51d5862218c41028d511d7a240a8e9c2e50745474618988088fdf16dc3f785bca39f223c1b043eb8e460fac3e44fcd802e3f328e6d0af082a114a75ecbb3176a3af28e5c01901d5031e37480c6a39304c46695169875a109a7a1ca3f062628ba78cc16705953bce5138f71145135fe199856c950f27bc5438fc899b30f6c10d83230691263638b8f18924b1fa45a7450b86e2072c22b425186463bcc03640c784a2253436d80c7124909460638a230db629dc35b85a514fe09442f3898d0aae45a466c8a450a163d0c0f2450b8bce142c8864cd98b4a09442f38a7b0e5a1ecc7fd89031aa1094653d872d13ea263c12887cd19b235fa4c6ca5f0db629dc53f8a230d6e263c4e289f514f61c2c3188d5112062ecc6768e0108f611e42f0898c821f032408751c7829e30ea8e0cc6100cb101c032452f80b21fcc463852e950b1cdc24f868e8a5f2a242978a84a36f11ac5438968a133025404b842c9773004c5dc506f8a7a140a7c4c00d0f8d230e30b88c30a5d3ca62fb85f9151217743f94efd846a1ce48524ec99272201c1e38ec89d032ecc38a84f12001232e17a88ca98b7155c2c78574913b1fcc1e88efd151116d61588c5a80cb1784032450b8aae163c79485b488f711ec38a865c818f031c36d86b70a16288453a8f8920de227453e90990fa225445cf833e913b262c4e089f1065e2ecc5b28fef1c02321410184f102da30943fd889d189a1f343e887331e463a0420483cc9f1329d435b85a50f2224bc7c491b714f9385e3ee8e16a36f1ebc85987dd222942664a6916c9f13262c4e089f117662d943468fef1c02321415484f102da016462688c117d62b4c3028f2297d71434823450b8d6e1cb47c4909917d6350a128c7cd129e1a345b2895111f63fbc7008c8515a613c4154816d0a1609448234beba36e25345f58a16a36f27444b58a250f2224bc49a892d17662d944838b251fde380464288031a2a2bcc15484f102da3f126f1cbb316ca378a84cc72d22513e2636d872d1cc61adc3c88935120e02f2794cf290ae93a0e3f48db2907b0f0421440c78db620f473186b7018e28845198a7520520814384870f0f2202944978bb51f1229744a68a3314421e444978bb514ea08148db8e8314853e263d78fb70f8e030484c4e8394a21e444968b25125e2ed45d9898b138227c47c4873323821f442048e83019a0f0419e51c18e661e4449c8807125a2c944978bb3131627044f887cb23823e5474151c1805e17e42148a6f075644fe3ee87c89f13350c84291148327) (q (ReplayFast.packedGroup 6 0x36867538da09e2b20bc0674ea78a2e179c6d9c40b0632151441689510fa12be657c92449b4b46cc5174da189fe28ac915851714c229242f38f7112a222248c291b11b42286227fc4ff0fde297c53d8a451b4a36cc31c80c70c12181c79685e70a8a396c4a783031b321cac7534db38fde13fc5228a5f0a8a29ec2f386391e2a294a6d2c7ef14f618e43f78a5f22c61fbc52f8a4509fe29ec5298313138a27d44c785e707f6312a3f7c4ff0fde36cc6d286391485369630391011b4925c61b989709b4b36942f3863914a229f48d08d230fa2253c44992478de645ba8cec59b0fc61b943d68541185a1da433c8015056e09c411146898d1240626d9c4ff0fde181c30485e71b663e14880919ca4732544911c31110594676197919d0f5e1f643e087c505820fcc0bb87d9232d48369068950a33b28e45238c2d0e122a3c49f8b250a5536ce3f78db3129a46728d4c3790f5946763ec87af0f8a0cbc3e082c107e605dc8cbc59b1f5536ce27f87ef0c12181c2f38db322031f0c37290eb8b3615047bf8f51809a422a6d9c6130b4a3d442a28313065e36cc40488df127e253c8f891970e1230b63f186e50a8230b27cdcc3f14153d461898a4913c225ec53083ad07fe348c7b884f5129e2d944498f9a8fdf1fbc6d28639223d33463f283730616252c30781a519a13b965fe8e629b4b373c73147ef89fe1fbc52e8da5129a460a6d2ca5d0a8a290c2f38f1514a11fbe27f87ef129a468c3e1832f129a179c9248da5141229cc1dc88109b4b0c4c2eb899313f2272480d8c4a91a7004c00b88d29b43168402586eb1c4a183c0d181991b4935de1bb8da091a7005400f47ef91a60cbc14a87ee91a713fc46985e71aed36ce7a88a549aef0c4c9198dee95f3151463c48d391a6298457c87d7065e46723d5c7d70f552be61978f6c91a71edc8d187b7065e491c8fd81e50db248e41bb8ee50f6e0c4c92391fb065e440438481e50bce29243968af911da331c469854302621dd43b985bf1dc619da585c54f093a358227fc51714f618e45858d770a2e29146d987e109fd3aee25f882a89ff13fc75d4db3862629fc1dc8a5f0a8a202443c87e91b6630fc5074265989a09945504b0b8a2e2c2c52943fd87fa334a585c517148a0cbc1ff8b0a9aef145c52f91631aed2f7629e8bdc9aef0cbc6bb4df98e6a37e27f0c3111fc1367e30983b487cf0f9c6cf506b8f6641aa411c317104530ae3f090eb18562cda87bc35d01fe03f487b489da1322272773c5151dcd14be736852e8d1300e434449018d7e2402830c09720c138ce24f8e3285f3025c17c4627882a189a78dc3231e35367e0338d9ea29b1ae468a4fdb86463f6a3adc4150eb53bf635d8efc935701ac4d54d3b8f6634ea1f0c06b07c1450e0d2914c9eb30ca47ac50e98c7243a27dcc01d1f713a5e3f48e96994f0c4465348238a96208a128c7b304a138161898e04a237450c64b4e75864a446a6acc6431ab133ae2a08cea887b10f473a43eb8fbe0faa5f5c4eb17d51a863d986a097fb1ebc5fe50bb864a42ea7bac08d1ee92fb63d88beca08f13ac82349818c86260279fc3231e7d458e53885d7129a29fa56cc37115b135f604a8097085d35de28b8d7d1486291451f8bcf9aee1e4a398c73104762f3a6bed2230a2e458c5288a29062618e46be5163a3521e4c4968b2507fe458c7b851a98a2e29ec51a8545062618e446f894f2351488e28b8a5f14921e4c4968b2507fe4562906c295105946ce2eb8a369da7175c5084d7d9cce294a663c3ff1a363b4c66947efa366290a2dec7af241a331c3e082c109fe35f42de83f28a2f1fbc4a6922b0fae1ebc28b8cc70f8235f42de8bb09b9f1f5c6e74d8989761da228bc7ef129a48ac3eb85171b9e2fd46c48e63052a46744b989d9148628ec4d48a390be61014625519d97ea07926c4d19d14dd145e3f787d72446373c3eb87af0f8236243e28bb10e421ddc2ae81730f4a12542dc8ccf11a2147c28b8e910991493e19b91d110f1493666d89e6a4972afc10f827f04f60bfc125505ba36228727a0c4fb0ced32ae2a88caa957f086482d47ef957e3d043f75189a31228223f7cabf1a221fba744c5a11d111fbe3f7911ea49329645159219140a307466d8d568fdf0a543f791b3947e2f9c8c4c5f311d91fbe91187ef157e462464cc5a1193146260f291558fca2da4185837316d61dd43bb85b70b7623446b38c3d08ae19dc0b98bee9dbb167c76e4abfa47e2afa76ec3770f592b161ff8edc957f2b145238a7d14c229542a2911722ea3dc44a88889119e161424e849f13f227244c98319157d2b16562911e95f32be452c4ac5a346488c3f78ac522aa46cc2d0836f0f521dd43bb87790ee63f5c2dd81310bae293450e83b31b1a46248d851b3a4461fbc5629155248a175c52685450c7248b28aaca3b14b229241ff8bc912a222248aa85a106de1ea43ba87791fae46ca8aad18514752b168d1922303ca48e42d083770f521ddc3b98ac51dcb0a548aa92470f76175c2a28a4d07f618e44168ee4a48f24fc90ecb2524392b165628a58a4733db492285d71e8645544c189b913d2293491c8a2ea48b175c5044f6d94b229245158a051d330ffc7b68e991791490e1b78be0a4830ddc5f05185a30a29645248a051e8e2e8465a4d118fce344291fc59b1f491fde3f3859f0fed) (ReplayFast.packedGroup 6 0xcac5f84c6798ce2fba1cccdf7073213ec2dc4dc79b8e1f4284ec4052209416e18682af05720e82640c7771901234e16f87668523325c148828d20d60212407c09b1722234c491880f1dc10bee17d91cc9f9f00bc2144faf8cf60afc33b4e0b83ca3e126f3c987137a27b45514b4986e61f945a44d97849609f269accdb1bdd326651f905b1499312e32384c697fb474c1d34bf38ed21d7c170830c97c31eec5e2c70b0d392ace180827c954b2e2c8b687d093770b8c17483a0919328fc52c8a4d141228bc1d68c3e907f4524401475b8c2e2f145c544eb85820fda1b1c4890ced0946275825106d21e341b1832307a60d2c3d987e50eb6365c559883f074e1f0c075483f954a16d2275c251129a447c128894d15661e341b1838309d6011452c8a5b143226ec35d8bf289d7398c2a2883f145e260c4f48a6d14e61cb41888e3d10561dc4404888711aa12fc5a388c90f862b4c8c98a0909d603ec3d08c3f155a379c7de858907923f1241fc5d7146e29e44c991170f8627e45088185862215143d088d511ba2ed441f8184956709443c683630f662acc6cb83d30432088436c80910fca1dd43ad8f1b2436054438e8c370cee1d7c24480870e7d2ace1288bfd17c22acc52e8a59145626ec1888b8d0be62544476888919ae26cc5d24ab38db215145598a6f145e3f3c1888e3d110e03dc07d8c9914112ace2eb8ab297c3094436c8cd119324552559c54514fa28dc88b83110c72213c42887a10d25278e69a8b8a8e4f0dd45f0425184a2278c393917714b51c9e4f18251189648ac2d2911f0e4e47524f1c251189648ac731878d06c60c8c4f18a5d12f6278452c8a4914b61cb45308c890e1625444a785db0bba23ec5b2868d0f7625a491a83ab102a446441381f90142198a4f1cc4b2456447c625922b0a8a0944731878d06c616943938983137227a45268a6d14e61014396870b0f9e19a44a7831d06362d9434687bb0bc225a437f85df07562054268909d1cea1fd422c8e4c8e4f398c39385d70a8a29544c991171392303c7b58e3311da25444a788cf0d1a17542c286ff093a136c4f188bc8e4f4814385854514aa264c88b89f91392303c476870f0e1a25444a788cf0b0a17647d74725863a1fd21a2c0bf24860412128c78d06c6312c39283230f661b6439390f704a21e043228647156605441a28fdf0e3e08841ed914322d6446a559c6470c8a39321a2c3230f662acc0a88e0b1e360d1405f42518f6648c4924801d04322b7403483dd029209446798291083a022c2719130a49348c48d9921aa463019c1108adca43737dc3d9806d02923c6a87bc72718961b643c683630f662afc90d91b30c8a43dc247853d043e41b47038ab30085486e1918df720e60d2c11080eb1e3546ce38e8d908e4f1e341b18c4b0e4e1c7436c8d910eea490a880c53d099143de839871d091e35b2393c36f0e4d373e370836d1fad1c9e1918df720e60d2c11080e100d91c961ef87b317da2db43928727029209444a18fdb052210740d2808b199d333633e80a50cf1312e6668c4b220229bc6e785d714f9333639690f712a2333487b89511635458e7ef8292a1ef44042a290f722c628a28d3c49d234d43de8808c4b21ee28bc6e791b2a1ef312c44491010a8a43dc4c189b913d2373c539868986221a2477250f79b9e23345bb88cf111215142eb89f9222e43da906ca0923630c4461f51638c72488a880c78d06c6312c52e8a2b149229648808951171944063968a591b9e29846449101197a2862880cdcf14c232244a78b650bb61774547864f22021c4c12689e112f61e343f9890d0d8544066e78a611912253c5b285db0bba2a3c3468cd70be627844bd83830b4a1c4c40c805910de230431c8d3110062a147ee849d09dd43de2c2849f093a0c4420290f6a1fb16846414ea7893a11f2625c78d06c6312c73dc7d720cd31a61958b351fbe31a405f4c4b989636945154c4b9cf629e453e8631189539ee753869d223e15143188e7b130626e44f48a4d1dcb0c4420292309cf717cc73d4ea794ba3a9c52d4bd18dca2f4276fcb25171539ee87e83c31cf62e2a753ca5914921cb41e18c891cf71e746424c4b94fa298452a8993139227e488b84050622312a57cc7b3029e16ea48bc59b0dbe1eb228bc517122e181c8804917922e289c28b86070dca368248bc91715f2145c30386d91b431f8c2cd85410f5a016c8454c138b36304a57cc5170bce2be452e85451cc639fa57cc9170c723a9c915921a922f28cc31c8a290a2e0ffc51585450bce3a7c90687d486c7245c1b1894d237d245e1b18a4514a6443453d8a5f0a8a38cc7b889511112233c2c2849d07fe29ec4fa898f22c5160610f8abf04f709fc13d82dd049513fe0da8cb51922340a1b1c4ff1b420d8c772911f1b4213fc31c83638a2e179c1b18a5d0a8a290c73d918086c73b7c91591a306c648ac28b85e70a8a160463c86938f8628422c0c5170bce1f0c57c43638a2e179c90c87d112a2233c1b187c3122d0d8e28b85e724321f444a88cd711120c643498a5b0db233444dd8ba50b020d8a349c5e724321f444a88cd711120c643728cd1143226ec35d83630b021a4a76fc517144e07943738cd09b4313fc6d08a3314ba48ac8c14da18c72145c2f38da114ba290c76f8a509b4313fc6d08a272456468a8b1c31921ed))) (q (q (ReplayFast.packedGroup 6 0x3a528f2c4970d5d478e178842ea3a741f43c84cbba0ca32ea8e6c243236b012c13c51af8d9e031a8cec88701ed464e025908a8b8317045184bd594f22f5453e4ca19422328451b516b86fa09da109c6e3042513fe27f8a4ea2c71b243218fae96a70dc45a9415380d2137c04181529f6f155c8f18fb6a0e308648384adf81422b7c82351558aa2237a8a4c63314f117067a785c08be3127c2f84fb78aae16ec7b08fb6961718ec5855131860e086c13f42178c8e085c33c510781ca0d42561cad71586400287bc30704fe0afc3b150eb86d63f5a844ca79146e40a45125065829a16ea161c305089a09a4161500b8c92192c04146718ce202927dccd7514993e7e8838a3e951b192454680169f37190c2458c4b0f0e0cac8124f8d94ee1c2c53f4edd894a131274ac2430d5d39360d984289af30c8c8a783db05620e9a0e8c1d11a893356060857683a307440ba857699a316642ab9090999f25145b288cf19aa386a634ca3f247a28225acc59516b12f461b68cd897430d745d090c689ff29b450584ff14812c0636f8b00927b0c9c56a45bd8fb216f244ec51f08da2fc2408d0f71491126624c8a3088830dbc7bd4245894a36ba040c7b304e6020412286490c9611040a781a51619110613982450c9602043c4881108822d24307860d048e40c2220c8111cf609cc122864b0f0602043d9844102a21834263481184e60bd6366878905e9187e8d78706898f107446b424581021ecc1398789101e1b3473d87e5127a2bec30f8609029e069426387851f1a1e9459a83a9048a0dd41d590af05021cac40891b3159e1a72263c2730f66203c30f8089010218240a781a50d9a334444e8789098e2c32408c81114c12c3604480830656235a44ec6cd0f1200748324865986a005230fc80f04e61b343f28789010224f4307893d0c3e005444e461f8e7a0c0c6148dad0c3e4732407c0810bce1ecc13987890d9a39ec49e880f003a0ca461a80150c12053c0d28b35075209141d581eb03e21cac358849710ca150c3e6894f16ca39345f087bb0e123ba2432c7b304e63e7c4328b0c9237101452a480f84e61ecc3c486cd1f1a3e7c73d8081101e053c48d902517a211b426a4bd18f6609cc040880f0112053c73d87890d9a3e347cf86090bce1aac358872b045a091c2df84d11dc63ee43e68951129e22245b2868d17a248d45f085d7228a29345688a2e97a328dc4b08a54901f1e24366893d15962f4481280130732203a5e8c7890d9a24f400b860f0e7a0b743f186190ecd24f629285290d55246e0d181a518d1235e8b183a8913b182448d801320490b7617082dd0d59186630c861d0f450e6617182e70d5902061398789073202022e0cd57141516163fb87e70b3613344b8804c8933296c7a88f9a87331b3417ac7e32015074e3f38984810309cc73d8081192e1102040c2730d9a1e242e08c3503a6022c04041d384e61e2436685c1186a0ca473d81d307f21ecc1c18acb082e053c57c854311ae12642c2889d127a37dc1ed839909d214f418682f513f71a9c3b142f587560cbc0ea87890d5a1cac17a493d865200643d983a703d635e48da489d8f6627ea2c2c01906da08445e84499865e0ca40ea86cd07061e24355893d0d621cac0f481f1074e0eac6fb83dd09d22b7417ac7cf12a2253c4ab88cf16ca201c5f0911714e6264c4fc89c914c2289452a805d0bb2161421380fd05e60bd444e8c4d09322a8246bc5c103a639ec19482730f121b34565841715f2150c0a783f90f66333c1d3828103d607c435886ad092e1cac46b90891c9a175c76e8a4891af1b343c486ad0e561ac424b8e9511ae1f3c726894f0e1618cc8e24e958d9a1e2435686b118163a54259874504f1333e667886580d22192844ca4d143a29cc5178cbd0f9d235e52788d714d9170613986cd0f661e247c690890e76147c35585c109524792844c1d304e61e243668af915953ee63668789181619dc13487410f493e362ae855f20492b2e5f8807d15961ab260cc6ff235e1f3a0e9ce7b192e09cc3668789088230640e940818e760202726d11714e629544758584888319243258e4c83a7325c13986cd0f661e240e987e51f720ca461a8015029e0e8c3d2837508823e320e9ce7b192e09cc36687b30f123ee41948c35002a053c7ef83a3075207ac0e98d7980d2333a0e9c3f717a20dbc08181d3034d2f465e88d789f73325c13986cd0f1240942ae8fb8a04b010402186b09f731ecc2db85bb029e2fc423680429f4b0ca48894a8d89522a327cfc32315a921ee3ed887a9023445c5088811146d3d461888a309e833e7c05b44c3894a3ee2122c7b30d5a09140f884c320493b7652c88d78be6235c8444d1194b644247be4bf18d6227dc355451f8a46147c35549fb8b72333c27c8f408fdf1bac1bb89fa8a2f1f8c3738edc84e709443c682730fde145a139c25104e61f0c37290eb0c0e3442469c7e70b3625c43fb8f50901f1ecc5f8427384a2166c3f186e50a82203c1398da10c0e3e92407c8d30c12065c315427384a2166c37287e30f461de43ba87ad210a15043d99149247e181c304908b22621b945fa8273101e1d9c3b482e71fe613ac1d051498fc61ecc91f86070c1246745f78149232e05dc1d148d38466234c20e5131a352048c8cb511b8c721c0288cc23718f943de4888a0297e3) (ReplayFast.packedGroup 6 0xc9449444fd94da29cc3d984b78e1631a2240c72b0f9e2544385863311f622246ee866304a60d82236ca6d14e61e0c325869f00861d8c38580df244a31a4112914e889329b45398b07099a132c24687490e161aac3578c690ef61e0c32582471bee26ea17fc311075a0bfa222c6070a6a188a1a8cb79080a43ec4a843058f6630ea17fcf0718b90bae5488eb30f9d0b0e5178d2b14990ac68b2806c84971c6c877422983f20cf2086c31111ee23fc54c8867168e03dc130810d067108763f28ba6838b209c004847c837f1ec43e0412d8c82237a092c3c31829045e23681078a3e138a076c42708520bcc89b40d5894a121426440b980da2db46c8404180960dc4222803f0616439456c824100be06fc02080d500ce0afc15882bd043a0b0c22b812d0342105c3ef87e90b2e049407680b91f62041c35384b521ed041e00d8295034a0fe42648749020e3834317877b197638ac3e88951105a15142d48a60820f1dcc8a1811881ab012c01f830b06e2439456c8241008206fc036822901aa487c25284850992041c8f98457034205e409241078ea6344a06ac37101aa4a2a020c06900d614f4114848f17de27ec264403f86e2012c01f81c5020e1b5c2228e0f022e01b418590e515b2092c02f81bf024a035c02084a5243d092e29e85310e76365a083c10707d20dc418591da823316a47284107820e165c2ce85a106e2012c08c84970d4a0c2c758822d237e092c52d8d7b14b909ee56b8b2117a5092e125827b24aa447c2eb86b914f109ee4968b9b1a221ae488f424b8f1e24d44968907173634445e9911e8233071413d8119011a092a0e2c03f06e203840e28dda84f70224125c6e9061608fe1b8804b24b609f208cc3710096046406b80131d120bfc374827d13ee14f494741198dd2012c1b8811900830dc4025913100da0dc4025830b0a7a3ac426484810081041e1b8804b020e08fc125827b049608fc01f8b53037e012c1b8812b01ca1b5c5f88445002e2c1a13dc6e92116132c27e913100d9092e374803f16a6012c1b8812b01ae041c11f81bf0232010c252908b04f6086c29e806c847f00fc02583710256035c374837100960c2c29b827d15b213340f484a300810466108823f0029045e10d83050dd22b62083c37101c2071425b403f8dd200fa080ccc51e0100fe080803f06e2012c083808b037e492c42f8117003a2d0208bc03f06e2041c0df84b70202012c0d0827b068e2fe2083c10106e2012c08b8119020e00641258b42823300fc86b810106e2012c17f8ad904fa08442244101807e0dc402586d7088a040465184a721ae045e06b810682031b5c1b8804b1c1e00fc08081a1037e020c25b84a501c2133426584fd07ca483c036403f86e2012c17586d71c1e045c045811907ca00fc1a8411780960dc417586d7088a045c2cb8ca3217e1b5c2228ca3094e43b4083801b092a14dc26450bf85d61b5c025803f0a61111612182ff04f90d460808083094a440208cc11705d61b5c22283710096383c08c835122a6328c08081a1010642fc22684a504ce1ac2298c4a70a62132201fc11705d61b5c1b8804b1c1e1204280803f25160c2c8628e20a1db43b42478d1ca51f13246cbc5010ec51a96371924a85d704641b8804b06161ba47588ad903d2365c1f2837100961ba429e86a504221324280830b0ec609f4175824a9b2f365c8a9c08d01120bfc13e807d0899435e1b8804b096e133426581c509fa3a261f290d700d91a961b8804b061609f456c81e90893092c0468089251d11161b8804b16860dc43bc834d042247bc8a987750eee012c1338449096e3a2412186a50d5211d4222928b00be14c426485011c4111261b891ef08922fd43c583710ef2454c1a6826723de11243528daca51f12ac946c01b020d3a26744878a888b0dc4025803f243e376c222827ca51704040df8ddaa5130c5c0618338a50f2ecc7f781ff13de2d943198c851f0e0cc41e588df102a3ad44724d138c86344a942c51d0a5218aa7dfc2dd0ec50b7e2ca8fbe85b70c3416d82df07414a0e6c4867705c212ec3af4d899b1219da940c76f063a0c6c2c485f513b532563c48c94a4ff16542ba527d8f8a1d043e3527b880a203493cc88918c149de3ee9068965310145945275845a1aba939cb170f99317e2098c5e97e3190c365836b1fae1de45f84db38c6636ca723ca4f1c8e280a938c59b1609372629a8dc8a4df1b2c7ec4dd9940246c45134a9d87a6376454e526d8e221c4c40a526b837210b2934c59d0c452d7e46f8b5f06b5499e3198a4ea3e706fc8f95265903e33ba0a9c5bb0b6e004c0a984e29c8f0c647238aaca4c729345048a6d0632391c65a52618e3e1d8a92fc6430d8a1aaa64ccc9914dd49760f8824684c708dc131525b95b249660f4824a9903053c64052578c66357a91ac815189a1fd491a80fd1f7949565378ad714d9269e32589a6a4a729bc51792518c72357a018c03b006e00c291acd69154203f45ff5205863248d27c2cf8524023b842a29204a4930a2c382523fa3ee2812821cadd043a01b22fac5f520850ebe1d787f288ab1b1c3218bf087eb113c22a90af07ca0b040bb83f4a30b28ec8c28a60a47b175c50e4e1f94be296c70f8a60a46b18cc7334c6998d229ca7dccfb9147d486e49786331cbd481631991d091fb23f43c94e958dae)) (q (ReplayFast.packedGroup 6 0x235c098881b10460304061801f12461f342fd85f311e63f342c98af696fb2c9440e44ef96a6237c2a684ef151210447de857f0fa92d4e2a78f5a89df22ec34688df09de15440ef87f0874b322439585f31bd6004c00a801711c600cc021805f0f1a1e2c34086af0d6e1e3c2eb892d003e2e6c7fa89230f42386c2a78e6e83a316640258c8317ea0ddc3bb81d101160224845875d1d62496413f410182021e4a1cfc3a50efe0e7a010c0211c452d0e02684ce96831dbc19b4b31884622244a88bc896431dcc3bc90b8922f422c712862280b71e242cd86df0a821f8c6d08917011a0da402d82bb15b3149c266472f89ae1cbc37f49718fce166c4b84ad58ab2122c2bd415b8d7e056a4fdc36519b119c6338922693233f547f449658b222bda494cd0d141513fe143838c875f0ec41d743418682284225bca4d141232d451f4341896e2952122c44105ea09141b68c95068213fc040811889ff1e245ac44fd89fe303a25bd11709fe2de21a0c6cd0f122bec01682f5048a0db464a834116b246148d185d70a8a284452a911710090d063c48a4d14120d0425b85e716f2336c4dd44b7941203ec0f08a6309fa29cc5368965111225445bc84b7064624a24b2c0fb03c2298c65a880d137628fc1878929992e02045e88f0320d6444c494434181f6101446e88cf111e254465a836100c61f3c5bc8a3f045a298c39585e7192e1ab435786490c96010a122c74712ca0bd4366878915f627ec697836f048a0d045088a2514aa06d42029117170203ec5e488a1106e25442168113111209541b0434193f60914697836f0d9a1e2457d82f50b8e0d047158a07149603b43e884ff92a2222446789ba86831d1c4fd82451a5e016c1b78bbf0d9a1e2457d82f5005a155c2bb85750182037c1a08483086a192c88987b315aa125c27f8449179217cc4a888cf1322386c50149918be6264456c83b314012b665e48951107647da56ac6ab0e92133221ac557086a3704041914722712a7e3bd864c90cf192443342458d9a00b412249fb8b2a1d1a4ddcda9101926463858dc690cf119480b47478e8e1e7e0408e7b05ea04623a3c2f5005a1b343c48afb0e8e11043cf922b1c56219c49e8a4d100a28fa49ec867089238dc7238e2b1009219e2248a011416281c18c88118c6642523cfc6cd0f122bec01682f50e8e11048c288110f3e3b4a408c6cd0f122bec01682f50e8e1104407d263147d1e7e22485f317951d1e236922b0e8e1d4e2a28a588e8f456c5f385451492296c2f987468d4b10149334233874e0e840ce82328d3f0fe41d084488a6b2a5452b81e115fe1f3a224c40b1d65108e714915706c10d16532870b14d5068e54a836081db1014525402d8d9a1e2401682191dd203b492f87410f46166c3c480ed24be1b340168abf0c86086477487410f461c6c395871d0e120dbc192867b15f611240d183450182108c2f987cd12a220ec46788110bae48fa211c423222e42845c08836868b0d3c8a783ab230a0bac4ab88070bae0d120d1c573069e453c17583ab129e255c5b28807034503b629a87e301d914d632186cd005a086433d8789095e1e8a076c02d04323ba438e871b0e121b3455f836f0c862b74192878915f61e7c3a08d59045a03b40738577069e453c78183ab1bde25444a7895711122d944038fb903471eec1a240ed8c86373c0d18a1d01da29ca0d1c1a3101e04620d1d1850346102c714888912a2175c88b8dee805b00b43c486cd048d11b62a28d9a848f12142528d1d0a69065652a85cd149100b632186cd0f1240941938dcf005a1e8c29a85950b3612bc73987890d9a190c81283271b9e00b429a87a50f4648c48d9806d01b612bc25384b518160d0c16e8013027e091c236819502f50b7616e8c288a6b190c80a925e868b284452a8ca5148d091e2af8118805b1b343218789204a00b45be83270f0e157c0d041a39476175c52341a18fc61f5c08c402d8fae190c3668789204a0c9c6e792310efa0d14044853500d204fc23681a10346091c356802d052612040a187b48a6b190c36692310a690d1632186cd24620d1429acbef1b2201b222ac78924be1cec22a43458d9a190c3c4902501b61df43eb8327068a0dbc08280bf028a051c3da434581b61df41938789069605cc1a2448187ba0e7a236c327027e3c82224c78924be1b34321844915f62934358822d0e7a1cac2028247157e0dbc50480fb24421f3a224cd730e823f62122c46d0f120914224446d8f121e8c3f1901d14e61ea41b78a0901f60da45268405166228744f489b913061cac3e78951129e255c44488cf16ca201c8408aad06c2232c3b7831d045a11b453684490902321422c816d1ee511b63218c730d6111263c487a30fc6407453987a906de282407d8369149a10145988a1d13d226e44c18a6d08921cac24087cf12a2253c385863311122d9460c9081155a25a4642816d09e2117418e8a9e88931e243d187e3203a29cc3d48369149a2cc450e805b06de03b429a87810c9624a406f857908da1122076ca0901f6293420289e91372260c3c48a59132222944a888cb16f22e5c6c28e2b010228fc1d985df01d911b650e8a73080a282407d8a6d08ee1204256848d0a6a192c23680430e121ca406f920318d114d650480fb080a1e24356822d06c222244a88b791e0638ac27e893d15aa) (ReplayFast.packedGroup 6 0x2c9454c8a910e562d7a352c54d1672236c3be89dd135a25dc2fd869907061ec452a8d5d12a2018c6c2902d02a61ccc41087ef11be1a942e38a4d21be06523f7c31b063a1fd426c81888d3317ec34acb171bdd100e2ce804b08051a4638d8c048b03018c57f81e08a5b0704312445b8fe238bc22d856c886b0dac02586e3043e43ac55f858118161de4193848520490e9601b803901ed054e3e682d90fa104361b88b7e81870da43f387ac813f14042ba409b941a29742968a6e80bf15d42bb85010d65010e1d3803397fa005e0f58dd6802b0f7c6d34013821a3cb43c9892d164a004c02f8015002e1a4404f892b021a3cb434a8b910f2624bc5d98435177200cc04d80b72402030c348809f0c86005400b801300861b147a040b78d7e2b1a04dc033021a3cb434a8b910f2624bc5d98691013e10d45dc8015002e004c021805f0e561abc35b86c5158e247203fc71307921eea019c10d1e5a1a545c88793125a2c9403f87d10d22027c3e7872b0c0a005400b80130086017c35786b7016e0e0c4978b65176610d45dc88e300663c8c44d86c5123a32147f7816d04060f3203fc09b016e3b841e980171e7e0434796869517221e4c4968b25125e1a4404f801500260fe403f872b0f9a179c1d287750eee1dcc34c83a1205a23cc149923102a50e9634a8b91021a3cb43c9892d164a01fc39587cd0bce0fe405b872b0026005400b8691013e10d402183a50d9e405a1d2c10d1e5a1e4c4978691013e005c00a80130ef61e0432187ef02a73fec48e407f80263b8400a801707f2026c05b83d31e7e0e0c0868f2d0d2a2e443c9892f16ca2ecc348809f0086238c44f805f0d5e1adc0a9807f21b218bc3bd891d07420a4c642829902da3e1c81f41538d22027c00a80170026010c02f86af1dc20fe4208809b016e0f4c79f810d1e5a1a545c88793125a2c943b983a515260e847e687ef1be605240528c5b153902de00b80150026243c2058017002600540868f2d0f2624b45928691013e010c3e787d10e56179c2fd88f3160e02dc3bb877302a52c1e00b80150ef61e040a9475d86720cd40b482ad1db11a5634a810d1e5a004c00b80150eba026c3c9892d164a1f3c205895f121d1a560098017002a1a4404f804300be1a523aec01300be005400b8691013e1d744968b251257010c58d86958e564342288cbe90e6e144434a49238b1e3f9a348c10d1e5a10d45dc86bd0f1e24d44838435177204343de8f2c831b24b454c8237126a241c35e86910eda0d7c1ad818d0c761a5477d8b7101f603f44ed8aa11f022c3a475c6cb0c861ac23f7c017002a004c7708f3f11ae055403383dd1a0110d63ae892d164a007c04d8405086a007c04d84050eba24b45928015002e004c021805f0da234a4357475d821a1e4c79644cb855e09e200fc4cb003e3f3408688131e59132e00a80170026010c02f872b0e5a027c36886ae886b2bcc04f44038a821ba4266403d86161ba46cc401f821a3cb400a80170026010c01e805f0f2624b4592801f08061b5c357872b0f9a179c18587e90a8231b483487690a021252201c30b0fd215043748c7e803f1b8c0868f2d0f2624b4592892f176a005400b801300862df42fd88f31c86007c1858017002a004c01e805f04fa09e41b2837103f23b84491812f86223382086c015002e004c021803d174e1b943ae85950996043421a88f2821b005c00a80130eba1b9401e80430b2a132c2488ba71f9a043404d840318f625444678d0d0b8e248c495812f0fae419c705475d802a005c0098043007a2e9c086809b1f9a007c3ae85a10a5a248a3aec015002e004c00f8043007a2e9c7e686e5160e115413988ea88071b9400a80170026010c01e805f0806248c2d08bf50fde1d742664403802a005c0098403003e010c01e8ba71f9a0434296809a91d7170c734452d81f623ac6c54403802a005c0098043007a2e9c7e686e5021a026c2ca84cd0a5a10142f984fd124606d45c0840289fb1b9487e878903a110de188927a82af17cc27e410d8dca017c00b8015002600f45a2810d1dc20da43f287ad02ae2e440218ba70b2a10da5a2c6e7168904365e8810d01022f2a086cbb9002a005c0098043007a2fc43c4809f046e1b943e1859509960b7c4918477123a081435d810d1e752fc62ca821c97a32ee4188832f0fca005400b8013121e102c5e88bf11cae248c6ab80fb110e22345da885103c223cc4a68b91240e0cdc06089651c152fc600b8013002a243c2058311065e1dcc3c48c07013e2e4411b920706b6221c5da8aeb135e0cdc0fc920101822e4a5e8cbf10f122f425f8c015002e004c00f890f17720c4419787e500862fc422a86cd123a1e941028375124633847c2887897e3005400b8013003e102c5dc8311013e09cc11b8e6906b6151c908888697a309cc5e5ce69002a005c009801f008600f42e18fcd174f166c5d34125880a0c44092499b85be266a5d3c6e51fcd2df602f8b8b0f9a027c411c72b0d5d206e3fb87e71ec20da43d644ef8d921aba061c92d164a030c30187cc818724b454c8c5f164a0c444978b530026005400b88e3113e00cc061835f06b603f42088a890fe2190446f857f0f99030e4968a9918be2c94188892f16a624e43b987790026005400b88e3113e00cc277876b0c822df454487f101fa31644f383f9121e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xddc1b68965244e1f8c7b091410f450bbe37381431582026c7b5872d131627c44e082ef14de16444b287e31efe03043d68a5106da049474f42ef82861cb4560841905de294220cc5951efd0bbe0a1872d1582108430986e703a2055c5064143958216540a1426f8f0635345b541f3960e1aba0a6c4051451050e56082ef02861cf439d841882870bbc36a87890f46342c3a4814304de1a9c26641438daa2b0417787890f46026c685837309d61d245fa874b160e33dc1a0872b19f61ac435581f30efe050c041814d0d41050e2ab85751eba123425984cb028601b20f9c5570f0e157c0418575096607ca355c6d515820bbc3c487a30136342c1b9874b160e33dc1a0872b19f6067c350c5570aea15dc27b84b301821ecc13c81f9233e0a544a88957103e201c19c8cb689d71b543c48aec85df2b04685837319f61b543c48cf70aae0bbc49d801308321ab4355822d048209b42528083029a13ac3048ce489d7020c04d8341192e12b43b187091fe613ac6f986a1089234ac5988f9e9a5711246958944992f155c2ba493b894e1abc13788c98a6e133220cc8c900250bbe56086d51a160dcc67d8cf70aae02341218e951ea61dec5b58d3d0c1a0c0464b84190aea0bbc259893a9a7b155c4b292271ec23d8a464cb6b0c961e0c3bd8557029a157c0d288c911ae19342ba4ac184e62b041bb8f7a958309cc3c48b49013634f4139808105ea2b026c4c6ad04da1d9a560cf77158247ec4a286331b123db451d4d898a8a20b42eb8f429ac74914502455f8abe419269ec24504e533ee3c49076985f1f644c24b6b8c92192c041490f82f20af41a383f29077185c67d87a0901f0e9c5fe8292900b0ba412447a78f4640ec3d347d79492432452547ab8f62425a2dec4d72125026e372809a893320ec089443f8626213a05ec3970179026e24c87d70ee61e8c2ca87d709321dcc3d185a10fae12643b987a50f621ebc21f900f08da38ac2de83690e8e1124714809b101e1eac500831923111eae23688051c6d16f624c87730fae403c3d887af087e16f43b9900f16d6243a2dece2b08da0a542de884f10a2442c14a884f1756259c404887911be253c4288f8318f227fc50289fd139a28247458eef0bea102c2ea8c4d1e461f522dec6331c95126624c87d7216616f43d28d8917621f141f687a30b420de230ccbc9143916f66c48bb10fae1f140bb8d6307da42cc833843f0eee3b5c14a87891cc6112430c44999b122ec43eb87c502ee358c1f690b320ce10fc14a84990f12112473185bd0c3309cc236882d12a2465c6eb45bd8eee3b5a24cc7d719fa16f424c85431b122ec43eb87c507da419c3d590b302e61c8421f8619121d02fe05f808291933da4805461984a216fc2dd852109c6192469e45bd89321f5c3d190670b2211b42de860904e6181c30c85c1960e30bc00944998fae403c6c48bb10fae1f141f690670f561e8c8598295075610fc2ca85c110f223246ec84991cf9170614a8a99101218cc2e044998c6612626eccdd9147538a67238a389c4718cc5184ddb892e49d2487c46d121e388a6ebce2b0f121f543968a5114de31ec5334d09881634226c4c7d70f8134ae4448422887f1f5c38d8dd70e361b643eb87c10ee61e8c6c486d90e3619e43eb87730f4a09c4695843f0f91362638d86d90fae376c3e087731b121e8a711c9ff145228b45138e0b8bf620126edc71b0fae375e3bd87c09a5736246958678917f1434145886f117e01ec3008bea9b9f072c3f484569b831b6c8d944478ec6111c3af4da98e16287a6d3c59d22fd0f9e0e587df07d22d3c1f38da1976236426cdc1cb0b3a18b26cbc5fb1ee136461f48d2f8fc21f22695d283056e0c32193c325064e020a694c7dd17e61f2429f800c81b7036c0414cf986d233e2680c3690ad11f6e3ed8b6886570cac0414cf786ee42aa672d13d0ae9336607d858099772cbc6a78a4a91e71ba44794c0d862233946068aaa99470c8c1d3491f8632247a64ad23916f131fe1e18cf6883b0e9c1d0819d0839037606e808298e715d42bb848d1ec242bc1d14c6da3ba073a634c739081a1f3a62fcdd3147d31763f491f498b718ec7544c158ab6156404187810427124410944cb841e132c8b94bf5894a120c2624bd18cf219dc110849300d92f2e07385769773156c2ac808304323cf2043c6cb010d2e463c2904896ff41744c34b7d882e0e825afc41700252c6e2af855d0105021e3218fd6810b021c158850116360d940428b4584820844368830b04ed2c6e06f855b0af5021604382b10a0213ec04186490ab23412041c08301090fd65cd8b2500c62cbc2c442b186ca38741f282b0810f1e0c3bc8325064e1b5c81284830dae1de419383250f0640943c2808716361b5c1858779064e0c943c190250f0a0d941f284a51a0a1aac44e874107e92c6e3bf8c06810f13ec6824085810e021400943f588ae065c1fa493b927609e2589d0af082e114a587c59f11012c1e39e873b00252a762fd8a6a927b3d548b38a889257129c706491d94820cfc50a490f88da38ac188832f1bde254440f893d119123ce8da916a91c71df42ba8577091a227e073806c8fdf294435e8a168d4b1a9452587b314721fbc5898b251532374c2bf89e68fdf1a9452587b314720c642248b390ee619a446f8a510c66293c3628793125a) (q (ReplayFast.packedGroup 6 0x36a41b78c6f1b752f163db82911f1a39ec3f18bc49cf739ec7b64bbf8b322efa7b6c7b705223e3476b8ac1023139ee3db82911f1a1b343848fa6923b0d1448e85c71e7524763db829105ea3e32148c291220a427448e8ec90f25247658b8291213a1f3c39a8291220a42745cb871117523cb2148c291123a3cea148c2911cf61e4c0e187e90e5624b45928a910f9a3ec42f386290e9b070c3f4874d0a7e2c4a73dc6cf0e12247479d87e91f4d24763db85c7068a184c1488793125a2c9448e84171f7a39ea148c7090d9e061c79d87b705223db248ecfb10632102c79d8793125a2a641bd8fb885231c243678187052224747d84f3d8a6e004a48ecf211c590a4638486cf160e0a4420a80130a6e3dec48e42918e121b3c0c382911cf736ec79d8f2110262cfc3c9892f125a24dc5b28a991cf623c41d28e6d1bf10a463d987090d9e061c583832307a60e84148808d206214dc79e908c8523004c30782909f7b1ecc0a78a929f732e5c3e887110bf217747964fb18e1629023a8c7510f253e16583807d0d5d3e0618280809ef710ec3b14f778ec2250439f4f738e1629d27b6c5c706893da66588f6399b630727adc69d1ea7074c3db8f5305e616447bf804d0fca1c243728541174e234c293875e9eab1adc831907c85e71e347aa851706ee0bcc34e4f559b521edc7c68a751eaa08dc1ba836f1b76293c4f68987137a42745884f558f6e3e341798f539e1e3d0e13984fd8b9a0d12179c59921560bcc3f185170f861eb435b8bb685e742ac1cb85991e7632244a889571112335c40382f31efe13f2179ca7513da261c4de8da9046e15a45d28a4f213a127c24e901921020d8418e87f101fe1fd4544926d05e63f0a560c2730e8e02045608f4183ca16120c3c7e9160e061c583801306061d82096c31b02593cfe58387629e7b0c2c3b14f3b8e1629b2796c7130e16379a790c70b221119ae302866a9e1f1c2c52d4f078e16282a77dc7e907ca114422781c91deb0c240364d19863232da48ec6cf0a6e1d7a480ca15148216145228a4714722474480892f144e2d9407287bb075615dc3c280df042a0d3a5f4c30718c51cde5f487371a3106ee01781ba9dcf1b2c0634ee18622416276ec60108121f425c9c739103926fe32a89be96c716445b14b318f122fc24d4c1f9172516162c28b31147626a476cc591110126a65988a3b0b2a28fc04d8a470b8e28f45988a3b0aae16141228a270d9a1e244b989d913521e8c2bb87e50182049451c4ed78b2a2efa4d1c37313453ace0f482229663158c59886130136468a598c58505ea28fa2c2c5851d652bb636c8aec8b0b3b5c50a8ed9144e3b743f287e3147e11242c28a43046e266c1b78b309dbb2c042c24ed98136291c2c28a431dae285411b8ed90fca2c0616f8b009db325cc4ec89a9147211245884ed79dae0db4513837706e6280451c897313b226a404d8437148d3b5e4cd85849997191404145858136291c759897313b226a46658a3f0b221f8c2c286e71efe145c3d68a3914020db421b8a268b0b332c51f87e31d66164404d8a471486290450a82370dca161476b87ad147211244a88cbd1112289c1b784229daf332c51f87e31d6616445208a430b0a39a46f745858dca150411b86bb12e627643e185850186455c24b8a27052a48ec07b4ccb94823acc76c8a151dae3acc76c8a150b2a17cc04d8a47148629044d4894512a2303c6f78bf10ad21ddc1b48a27052a332c2888fc904bd3b5e52182370d7617cc4b989d91112233c66b8efd1dba1f0c51c8ed7210203fc07e89db17a53b7611b897313b2455c940835e9db31b942ca86131efe074451c815714013b5e5218237089248846f74ed386d225e2759c09b148e09cc51e8ea98b9a28ea73ec5990f511a2e3b6868b06bd391e0ff8e471f8d39ee5928dea8a2b14541668d689ce70c9c1a7401f86161504374803d0ed22ec462e81c90a523bd422982ed003d1d663ac821901bd39be2f085df189a019479187ce9cd3179c8344aa39d0245345514ba988122ea272bc4070f9d39462fc8b8a9c970c5c06283389c8f1dac3b78ebc9aab218411e44ff86321fd43f888211eaa13fa66ec31919b934ae7778ee683a31f0c0e84ba18f6e34aa5b5c31117412c363db91fa848f007412344fd8a2e13f2433c01d10cd1cbe31c872e8297052c5864a8d9636451a2aec3251aa9156e2ab8b6a8ab3155c8ec4481864612020aac55d1519040e2ac8f0e81bf1564081408381be020a0a2c145010504fe09f80828297052c04140d981b2020a06bc0d7010505460a880828207156c04140b5816a020a051c0a30105006e00d8154803300640814e37943638a62e68a189837038c60d4dd988da29ac8af90051421375e5398a55036a28426aac21903ed35362e38a589a7b43cc52e4d2ba3f2468a0a3c1470105342e55f80db069533ee2a28b8486571ecc5fe916086530ca419542298f8e19fc1d5822899cf121476e4ce58ed6159432e4cb78d7e407a64bc08524dd2dae07185768a230c4431886bb19cd097e35d823710c6221c481894f04be416477e851105f12c4693c904c92770c4410286a68e970c441028d548e930c441028d368d671b4c3fb46ab8f122c42353cc610786372a350c1a51595157e2ab85750aee13dc24686b289d71b9c56085910fc61eb456085910dce) (ReplayFast.packedGroup 6 0x2bac19b81f9018e3ba419d85630ace09cc3348d3c86772d94547831311260ffc7ab84f505fe2fdc0b08bb516122064575916f0de6216c0ec820b049a01644738b6511260ffc5fb8161151e13d418983b511be184c2d685e285ff2a7c4ee8f2713c20cec4fa8097012a0ee41ff842b11422c9455b80c105fd2ade5e4806313d225944f24a9f9e4e278419d89f5176a1f94575841913a2081458089ec8ca71b44843433b86762d9428e84f286771e3479389e1176a2d941dc83130706194c4f2855709e61c2455b83b51dce3bac060833b03f2333454f867e956f3c9c4f086531c862792329c54d0626237c3178f2713c2124455b41dd8ca60772793cb6509e6224c5da83b90626102c19b916f0ace3c9a649cc9301ed2a3658d87b31ece2a32558c7b3029e2ac24dfc76d137d183e26a860f0b6d2dee3ac84910af6332c0738b6d16f61f2277ec6371aa70c7c4044ceb8f66053c3048c3a82cb05940b48114985b03642bc4a85857a05e403649059dfa1ce42038904930b166c06149178a76123c26744c389860c9a440c5a10e7f0dbc6a945198ab209ca174c1b5022508ce1d08233083a0ba435641238b362614845405b8dca1f8c2a0851900b601ac2808bf280b7146448b805b0b361b943f187ad0a82465c31181230382071c7128ba7002611946168bef0929146667587e30a82166c37287ad00b61464091862b0a4a245c44082730c22022439f82ba922f016c2cd86e50fc61eb42a0900f0eee245c2bc811f0a31245e3f186e51db2016c2cd87ad0a82245c5d3811f024625943158a85011a02243084a8585764a1439f49179fca023429382ba80b715043f186e50b3601345d384cf08ca2a1402d84951db2245a02dc7e30dca166c576805b23513e8e3c48fa31ab13e9e8f285889f471654541849101be07a46054f7b8c863f627b9c3751cf93db63c1864b0c92020c4d34f658a8e38f27adc639246d2bfe5d48aff19c53d56324864b01053d4e52585c714a93d0e1dc91b09d0b1b1c7424ab5956a2ff42dd85bf0a42004a55ac14f15693cae1e48f2b1fa53cee35e8e3d184d3c8676e8d691e463eb256acad5069939d63d980810f123d92195caa512a209cc7908a5104e6155c49088890aae280c2ca84830aee020c1958cb114710cae3d983230aae12346fb8e7502920cac1d14e75864637dc0368ff71cea0a3c5018a170d3e03ec88e4f218aae49fa693cea10cf619dc0f487411a4d2b5656a83269997191c6654f0f8e362fb25e9c7b307511ea650987a9146a203c519850f8d7a143a445c0fb03c1203e40789ff01f605342c0480f8f5228d45168b5113fe03ec51a880f0e5628a40a6880d06c21dbc1168793125a2e6c2c48497235e1aba3d4c37913fe28a444587890da61ea42cd8157145d222e4ff8a131466222c11b8273145a03ec0a691cf03c1222e5098a33046e01341bc89ff1452266c51886bb029a03ec0ab8361145e222c4838c6517a5203e0a68af48e3f19ec33f877b0c8e19145f7871f07ae05144074f07856a0e7a748c5d3102939ee2a692229cdb0bb48ae4de98a9a41426dcca070196295a6d4c94512a237ac6fc4c7197662b1a632c497174d0bce3f185910f59031e3db82910a3a3e340638f070e160bca60bc7b309ed031e3db851d1f1a305c3f18f3b018e055c8824c178f6e14747c68109018e441414887090bfa055c79d45fd8dca15042cd87690f5a3a4448b40f98a9a17f407c8586978b10246f4451d8f2624b459280c7220a313c28e4b6f88123f3a542c0690a7e3f42052c0a5244d031e5b78dbb0f6e031c7c68a85068a147414887c317e2165478387771efe36a407d823701ee221c444851112a20e5c3e64b6f950a1edc0638f8d06d216542b44a858f6e031c7c68f0f05223d0a1a2c7b7018e3e342f98b6f1e75097e188820504be237c2a18510818f031c79d851d0522398c60b87111e420d143c78935125a24dc4838b2511e217745428153191239b47968397005e1c5c6388616868b031c79d851d05221ae4086c3971025031e38482910fd215047aa87b70ffe1e444968b25021a01345e285e70f1a1f3439591350ebe3e8c18180c7068a1734787858f0c5a3a340e4801300da14946dc4c63838618a23ffc7e906161ffa5e2c4fd0a820a4483e87b70f2224d44838e630a3a24b459287371b521fa43c6870920d23c3c5e28c631cf6350c2e68c649cf71e3438481910c021f3c632c3450e56031c3af4c638a3a1c448748f2c978b41a42f08f0e8fff150463144fd8a8213f228ec2911ee513f618587e918c904363f481cb021a3c3c2c98faa821b072c3f482910e1213f435b907d1eaa0434843851d05da1cfa27ece830f6e13f42f387e90f1a0a4438480c70c12181c00983030f1e1d843ff892c96df1c2c7a9491d86222dbc8d842918f6e0a447c686cd123a39ec88287e5178a3c1c3fb8bbf15812f163db82911f1a1e243668e7b220a2bec6dd8311178a254440f891d028636a47b68f0f1eb608146704e7b978a1edc1488f8d123a050c6d48e7b197a36ea7b6c7b705222cc47c64bc5923a1edc5e2872b05223e3454887cd0b0a020476c8f20923b1edc48e4e7b8f6e0a441228f8c978b1edc1488f8d1cf61f8c79d87e5220a2f140ab8f0698df054405f4bc58f6e0a447c68bc51cf61f8c79d87e5220a1b343c48cf71cfa))) (q (ReplayFast.packedGroup 6 0x27342ca85f304e611b441d445599be2284592806f00e20144039804f00a6089c17fcc4f132d098e04b809304c509761398118844f0974187845513aa0bfc4ee822713ea026c4fc83c316da35f436388a503f2372a113c45513aa0bfc4ee82270d4234f477489f90e122db2350c45513aa0bfc4ee825d061e07e435089f9078642dc6be46a188aa093412e81ed044e1b143c18ea10cea1dfc3e087dd1b45089e22a89d504ba0144039805300e2013c037824d044d0bfe22a89d504ba0144039805300e2013c037824d0d4227d417f82279bce2f1c4fc8d3d03da089a17fc45513aa1a844fa825d0ef21e0c12686c505fe07b475082230cea121415b832913b2405c25683b50fd21da217fc45513aa097469e8c0b13f2121419489d90f260bfc49746a1813627e417a89e904ba1de45f88dce89df024c04a8dcc88ab097412686cf0985097612e845513ea1a840fc805100a601bc0388073009e2c646f3445580a601bc0388073009e097417a809b13d227e47968455013627e43f2824513ba2db44ea44559dae373a12ec6a103f2093404b80930f3211544fa88fd0f2624d44968b71164a097411684ef0e562c1c3e68a91205a179c4ec8c8113c923f612686a10f321b243218e0d0d621cf476344558d92190c3c484550d6202247634799894a129c24b86431b82138c3cc87770ee61e244fa8de511fa278486f89cb231537962f385fb0b6e27923ccc79913ea0bd404d89e913f2316c6e7c5d713c1316e3648ed71f461d0472447998f321a8462d858f1b4727a46b6c5f31c7d316e541855701be27940f48d5913db1cac3a8479993c2151424b86a103f2025c0498793126a24b45b88b25173609742c4822d1ab21cac6d146a18f32275462d89f51ada27e45e386a113d92f1e10286bf016e2f1c76746a198b627d43cc89d51ada27e432186c515ba3ba46058709092227843c9892f16ca0bfc4ec8a8f0f7627741d585cd0bae27944f487b30292150462e83a3156a181c3bb86a09adb1e644ea8c5b13ea34f6028807300a601c4027806f1d3a379c1028b198d7e2c6262dcc5b013627e262dc79913aa1b1c5b689dd05ea27a42eb8b3113c12ebe04089e496db0f0c015c02b1af91b1e039807100de014c02787091e5a190c36386788f331e6412289f496cf026c4fa479980a2014c037807100e6013c62d8de70d7e2db44fc8799067e2d9c49c83ab100e0d240608baf1a79316e3cc80c10126025432186c50f2624dc5d58add022a03844e64baf812602541b38793175e27325b6c79901820144039805300e2013c0378093012a2db46f3833f126e24e45d58807022a273462d834906ce34f64ee8cdf880a426262dc3ab07d235f44ee4b6d8c86030404980950f2624dc5d58115139a03845b68e928f33316c4fc9033069e27741d583ef07e235f44528b9f067e1e644f686b70c8602e262dc34f075637f43848ee9018d0d361b3834c96cf2d9c3c74bf793d217cc8c54b198f222c647674bd59ed62f525f0c003184d2c3e19382b095d70d9c6e74ae786ca2fea545c5d30ba22062473c58f0eee2e8a42ccba300d91f663ec87a487271e243218f9b1d0a19ec38481f9196502760138c4d03f63afc06288df0c7e0802002c58f20bd000e5da8de516ca13cc1dc84f5013a0aac01382ff11260c4c3fd8815108e216454583b5049a000c4738ae7000a07641c68393081e04ea573c09d16ca13cc15583b909ea0bfc0138f348007000c7994a9f8e563662545c613013a2d9427982ab077213d401382ff11262ed4189840b17ee0cdc6f28a8b0ace2a7a473c09d16ca13cc15584f5004e0bfc4738e90956f452c33f4a9f8b5a2392545cb6509e6224c18988df0816491a473cb650ba613cc27a82ff11260c4c47386b311bd26be4e2898f1515239e2d68eb503b23812359c2ab218607722f1c5950231074e0e985e306762ed41dc83130d66239c527833701822a7a473c5e303a63b6419d86b314a22ed41dc83130c62237c2c883370a9a030457b8a4a8d67178c0e98ed90b220bfc4498bb507720c4c7bf8aeb066e030457b86b3135e2a7c5328eab137a239c6c64a9f8b222b9c57648e7976a0cdc053815d1612174410046b3976a0ee41898aeb16120bfc44989a11442286c6c6840b18b645bc14e81d90ba239e22f1c1d306762ed41dc85e3149a1acc5368d5b040a106450e46b38676178c52687e51602074a2f1c1d306760bfc4498b6507721edc18985dd09e61c2427a85e30c9e1b6404e81f9004e0aac33c8d6d10321dec42d83b5049a10641058f5303b2337c27b409d877202722f1cb65018e13ca258d24d1ba5074e5da83b9096209cc2f181d30d66239c2eb87e514da1aac1ba920c91cf2d9432781d307722f82359c1d309622d941dc86b30c9e2f82359cb65077213cc3848273176a296c36386431d49074e2f184b103a609ca2f1c4b106761edc8ca8a4904e62ed41dc8313161e30fc50144b186761edc3eb85a90bc62ed43f388e70d6625e41b984b124e22a7a258c3b906260cdc575832f135e3adc2584a9f8b9a296a473cbb50d662adc52b45e386762ed42f188e714ae299452585a9153e2ade7a18a06953f1b643fb48e78626173452e846d1c79178e2f190f114b9178e189863108da237a19dcb65151e0cec32780c686772d941ff8a8f0e120c4c5da83b90f6e) (q (ReplayFast.packedGroup 6 0xc9c685401f8fc2007a277c9bd0132271435f8f8a888b111401c8037080a0d8224cc0991e5d111604c8b5113890e9632184c31b8248c479842e9984a2d52018c9b10132271458a8030813311144dc809900772e6c54c8039006e00ec2f98c750b19026604b89c10da61e2401a8037106e02644d682e9130a2d8c3fb89a513623e5c4ce42e9813226b404b89c10da61e2417489a509322d82174c9b90be602644d6803b05d226c47be83a511b9126604c87e513590ba64dc85f3012e27043698789007200ec7b98c8b1339026641b8097138200e401b844513720ba44ce8441134a0c441af888d10a20262174c035006e0ba2222c09705ea27021d2c88f07490cee33d867f0f06191c3228bef01b60d3a13dc365178e1b7410f83e50e3a37fa113c3a51349025e04b89b50a9a00e401b803b0bf609ec2c64097844e00e401d8097136209ec0184097812e271401c803b1c8635ec4de4097812e1a04113827312ca03042ab809b13920cec8d687f7134a26b41d28b5d1c9d0cee3f1827312ca16442a09197088a05d44698fd0844f00e401d822704f723644838ba4844f26e404cc5f3006e00ec2c54097812e1b944e240978d6e00e401d86db04f626f204ac0e510be1154025836b03820c9c946812a8127191c3228c2c80e71e546628f8280e30c6c392406f80422e6c78080fd164a33ec3e8815306aa3e3a029c5f3145d0146044841c809f1ba4843402b813629a2011c021004639c40244021844e274401089f50056024c4f28273009e1644375833a809f00ac037807100a201cc0278053132e025404c89e90be61d6a049c499012a02642a68097004227d42cd84ef012627e42e689e1067700844fa822713a23dfc3f182f313ba1e8c1b68777067513be01089f5044e1b9c4e84499804227d411389d1139a126428b89e8893300844fa802b139a126413986a113c9126601089f50b32089c4e883770dce3dfc73e89dd0eee424419dc9d519aa024c4fc83c31afa2eec727409793d217cc41d409380422d9a015c02113ea00ac12289d48057089c4e8802113ea1b543c48093012a025c4ee802b19ee2d8c4e68bf701f61264477402b812e277401589f9044e274401089f50daa278419d89e5010227640e983b90816253c7f08c1d139a1fdc4f4433b805617344fc4097805627e401089f5044e274404a8405218e2dac45188a101f60cec59289cd13b2018c67b8bae8057089c4e8802113ea00ac36a878900c227743ec89e9012a02642f9861718a223d2015c22713a200844fa8097012a0db41bb837313aa27344ee8405062210b48f588a48043368c028805300de01c4039804f0042379c01586b913e2089c4e884ef13f214744ee830b0fd200f43ff872b160e1c240e18c410f2514767d98cde89df42143ee822713a2007c4ee84ef045a27646ba8889114a337a015c05100a601bc0388073009e00846f3822713a2024c04a8791125e24b449b893917662d9454c8bab100e18cc0158cdf13ba0c2c3a6877d0f661ec44f289f90b8e147464289e90cba17341d587e90a1611dc4f0857b139a030408a474d89de089c4e8822d0f2224e44038cdf13ba0c2c4968a9900561d341fc835b06c20c444ea83d31ada03ec4f48aeb13991d363c88939100e337c4ee892d153200ac3a688ad13f11d36277822713a208b4028805300de01c4039804f0042379c3c88935120e1fb44f88241048624e44038cdf13ba24bc4968a9900562c943468b650e9a1cac39d8b070f9a2b4c0a585e709a2169c69d89e48e9b0144029806f00e201cc02780211bce32141d5822713a21b4427782430616368c17fc7e908a61d9c0e18b4a805713bc1168e8f13b1008611389d1012e32044f0874d13ba0bfc384871b0e3a2fbc4fc802b00420f0c4ec89d5043e039c8a742ff8e9a277411389d10dba01cc038806f00a6013c0288c9319be27544508f7b164a0bfa3a6cda31902278411389d10dba1d345f78cdd83920012620c92f125a2d9459287bb18821f3a4b1c72b12c625062f392728e9b1fa411389d1061613bc116908712821da439589f70e9a33744ec4c8199021e4a649c4ef045a337c2029103114932066d1822713a21b74277822d01260254496893715322eac64089dd06161fa45ed8e8f13b2364c85789d50a1627340658114990324e4628c80719bd2d2e29c801291fb15ec249848b001a39ca277cda309de1cac5a588fd13b92d2e2028b4b213113be11389d118a227c4818803d13ba10142774c5191fa2774202909918a222824f9cc15150523f63c989371756089c4e888fd061627ca618c72d162e2a425e3c6e3043e0d243c18c31064d2db60018b38803f1ffc00f8721166d2c666ae872b1a9127ce1b88eb093971cac01e44ef844e274436b8097012a1e4c49b89391756201c277842d139a01044ee48fd812602546e689cc88ab11548d643458fd20c2c497892d16ca2c943e787cd07f23bec22783ab0f760d143ccc6dd17b51b1e0e48da088ab27cc10880de84c71af43c8422788aa27d4037807100a201cc0278053044e265c35e8791126a2dc4037807100a201cc0278053044e265c22a89f50d7a098a350c5c313c1115622a89dd0d422754037807100a201cc0278053044e265c04980950f86273407d823719251a8622a89dd044e0da404a80990dca26143e1856913d2) (ReplayFast.packedGroup 6 0xbcc2c8805b0dca030a179c6e706da0bca091c7e30dca15045d38d990a4e048a038c3a50f12017c2c887770aea11dc2bb80c10d0a01c42a68f6111ba29445148a4f14060c4431880fb0f361dc246ec7770b2215dc7b0878900be15d423b80c10d0a01c42a687e31cd21dcc3bc8f7f009a268451989ff142603ec11b88dd111e0d7c1b0829507f231ca4d0c04d0a9a1e244d28a0d01f626824d2c311009a268407d89fd141608143188be293431e6c46ec8dd18ca16323cdc3110ee61de45a3888f066e0d744f383ab07f20e8c2c240718b22017c3c4877714ca299c5258a2d0f863dfc5978a1b046e01c2342c09b0d0a2a742fd897f024a28b2342c40501361e6c4d087d106a225444a78a2d146625bc9098a3111f622244678b650a9a25a42c6802110b60d843428ead0cc1268653e8a7914d628dc318854d06223f8c62c479b81f61e343cd840501361f444a8899d024a0e944ff499d94fa29e45358a370c6239ea038c511233900c6018807080df00c4037402180422a2a04ec031004202724c2c021135d1ace01086b292cb00c401091de92b300c40108f2084bf00c412f494d806200846d444ff8062008427f45bd804200c42de4515804200c428a493d804200c4551493b804200c449d49018062008458846a7804200c435348f58062008473748bf8062008445f43af80420eba477c021006224f2100c021006208020c6c03100420632472c0310042400a092c03100420492471c02100624a1a3aec0210eb910de0108031086d23660109186918700c40109234916f0084936418580420612456c03119550996018802104c9227e0188e60911b00840188ee48d1300c4010868890bf00c40108ac4907700c486e45e58042179241bc021207d0be601882f8904300c401091c08a5f00c4297406580620084032481b804200c479448198062008473c4817804200c463048158062404a402c03100423c8a3fec02120710f4601083d0831300c401081888ff700c475a47f9806241823fbc0310042277a3fac031004227aa3f9c02113b51fc60108fc48fb300c4717474d80623afa392c021006234aa369c02111c91a9601887f8801700c400546a180621fc2338c03100423902326c0310fe9183e0188aa08abf00c40108a888ab300c401088208a3300840188d6889df00c401087fc89d700c4010881680f700c4010807a888b00843fd432b8042206202cc02100b10bee0108814842f00843f941cf80423132081c021006237e205ac0211571029615f907a80bf1e2413987730ef21ddc3ba81cf12ca489c2c884f70c9a053c052805f05820afc15a83a1042e19c4081881b016a43d40fb4217a44e13ac402819b09060542052c78904e61dcc0e7922709ee16444b280a51036085c275805a842f05c43bb81032182085c05a42498b0e0caa0e8c15713fd073e3c482730b2a073c68081cf0f1209cc2ca87730abe01ac3bb85750aee13dc241864d016a37dc14782150889073e3c4827305be146406386e50b2a1dcc2af809b0eee073c0e887c303ca240412485590ae90926372878904e616543b987790eea023429b91230492416c7ef82fb098a120c0a8828f1a4a066a17dc5370946149c0a88763057e066a0e7c6e50f1209cc2ca87730abe019c035877909de0c243f28f7f009a07942c290af1562073c17d80130a6e2b643b344ef8f1209cc16f8519018e1654277893f164a2a9488a8c4f0b0f17cc52644ef8ee61de43bb87bb0756464427785768a331b9404d878904e6165416f877714fa445c53c8f6b0f9a253c28c8a370a2228940e88f7f0681146628c8d010681156661e860e89df3d8455a4499891a140a22dc6d917de2f42222c7730ef21dd420e913b21050e9628b87c300b50d562948610869b0f4c5be42618b3a41b2113c54d1c1506de3528a528227227c60140cf8b1e238a04cc5fb15f9025e18c8a4480e71ba4262403f948a29ec53b86311cfd00de01b8559004200c401b8da7021210840398793125e24b449b8b33164a2a644788d85007e0dec5a9809714b229842f988130bba176c3998f23036e230a04bc02100622c9454c837b1b0a2e6c7338cfb0a8a2ddc32086390ffa208445b80970fe900fe5cd8b250ede2e1404c8a59007e29ca04cc76f0be62f241aa8586807f0084018831d06361dbc6c28109065e2ddc2eb85e1007e10441aa8d691512162441780cf08b500fe0108031063a1dbc3c6803f02120cbc3e787351e463a1c8d7882f074a033c2b6802100620c7418d8821151201c422d84791a21025e07e8f9c80e7253401bcda7006e38ac08c87df1c5a365471c40378b2e039401b83e5091a15f201dc597006d00e65cd8a9913ce078451e4037806e3fd201ac3270f0a165c01a4037864e1e1401ac0e51a0d00c601889b9093200ec4964031893224b454c8031012e27042c780350c8612443648a830cf6037c10c8226806b1a844d08499126a2dc422289ad006202644e28039006a26f427786bf134a09840fc8073006e1e144ce80e5069901ce24c893516e21a844d084ef134a00c401b91d9133900de35089a1137a126449a8b71006a00e404c89c50d7e098410186130042126449b8bab125e2ecc04c89c50062158c01a803712b201cc08981110ed615340b18f8711c91a860188445135a025c4e08617807a2c1c0e180048a3b)))) (q (q (ReplayFast.packedGroup 6 0x68468f8a6486e71e3401586130ac604621b4c6e515f501862b480710dd62574531807121fa281c1b4856900e20dcc37580608ad315a408c859b0bfa299c1228a2d0ad2046428b8a6b1efe277c52545fd80e215a408c8a6b0fc61b9c59d8a2d0a2e1a044b885fd0e1232ea2b4c9db00e233f44f586130fca15a24f5ca630fc627a60388cfc93cb01c41bb8e7c93b7281c1bb80710f1a35945f249a980e22d621b6c07121f906864ed81a10fca292a0d0c42100e225fc04d8a6b06da286c07681a1005a28b465e89010f9e08b43958d588343299c0d089a906da286c04d8a6b136a27920d0c1a113b511be36f859508dd26a64ed87e31352281a4f2ca2d084225fc0768237120126a6210856886db026c535842100e225fc87e836d145a03b418881250d4e03044d48db886db01c404d836d16b2304c08c49e18f1a00aa4efca0712fe10da4eec5d714ad276e038878d0056403c580811893b30c8c817425f8ede2ba45cd825e824f0704722812693af2cdc69749d5819e1c8c89f49d1850e0a0c2de49cd8bce16e471549c9916a15624e2c059115d11be248846f150526d62cc836f1369270645c81ce823f12444cd8c470dbe11bc2be8c15023d26f6192864b0f0d26e60418576936b039484890bb01bd106e046878713ae106a494c92914c926c60e88a28935f0a2440c42c3941203ec16149ad81ca0dac2cb804b23b23fe409549a58c9234124d0c721091a41ba4ceca710bce17b455385b714d125e6072836b043e2b522bcc4930af1250e038859115d9047e08f804c924f31ec66d9018924301c43d187e30681019e0339261056e2b72469c64300e2349a3c4c77b21dd1dd636d8f1e8dc3038c0bd469382a22a3233ec6450c8e035a2f1cc151dd515e638e867e89ab0844573429182da1b4a090c95115be23ec33140bd817a29d202fc7b30112053c02f801d02420c8c148412180be00740a785570f66048426a8305151a137c1fb909f0e461f1a090c05f003a053c2ab8121151a15d2090c5950241122e88b8a370682246c53c87d10b3225442bc881f01820ce46418e148243017c00e814f01121ecc090829191ae069418241f5a22e0a42090cceb0916048402f814f03ea179c182429192362e220fac1f5162e1f34552872b0ef21e0c2528e0c83eb443453f8f8d097a2e1c6e34121829e0c1420b8fbd00be00740a785570f66066426a8a8d09be15ec2ba83f7215e249c03382af18ee0484226414b8e1a1d7202fc329029e155c3d98af9034a2f4c0a581f50522017c3c344f78b2e15f2148c5570f660ca40458af9034a13542718069029e2f4c0a581f509ee2cd42f3857b0aea1e1c2f183ab091633ac0a78fbd128603943c5834105221eec4a2893f173e2c943c984bd0fa1178e2cb80e889f7384453f448b829e022c2ab87b30bc6122c19486e117a61dd426a84e3029613ec0f58ccc8917122c322801d0d26178c0a780890f66235c191867d07ee30ea33ec7b31f5e3b9c33e43f7803a02242ab87b3052613542bd902709be427c0bc90af07ed1a4e0a780890aae1ecc02f8c4b0d2630ec26a81a5182e15ec37084df00da0a4c0bc90268dc3312c0a54693829e155c3d9869309160ca48a88fde8d27155c3d9805f1896053c2f18fdf0f060c8c7d786e10cfb363c33e82c11e0d178e0d287b3238d157604b880886af1c4c38881ce85cb16cc3fd85c905f50b7e009807d05ca157212fc3570b1101c602f80710136046404d85e30f1201c4539805f04be2954607895111a60b7c4ce45e384be01c402f87890d26260c5318a6f149a153420285e311a6237451746938136097c02f8f530bc6171c46986930b32017c3bb897f145a335409248d38d261ddc490469380e2026c02f811900e2097c04d834100be38ac3c489790ad21a4c4698983145e10dc52648d382ae29444698a2892f301c412f809b0682017c50385c714111a4e02f807104be15a42a680fb1c561e243bb877505be165434285c70aee15d45378a4d01ce120c2468631080a2de4041806d1cfe254410a8585111231240cd4685949e055c536456994c60da60ab8a4a84bf026c2b4825f06d21a4c038809b14e61e2453e854d0622343446a85c314c20b7c71d8a788a231444443456986d215a434248d386221bda342c25f00e21e242e38a6e8ad3017c038825f0a9a0c4471588ec84bf0da4188805f00e238ac3c48a6704be11b4476425f86d2026c02f8a6b00e21e2453384211c56165416f8a650c621f0c7bf8a071436097c11b8ccf1f910da602f856906d228b22f1c07100be026c08c45698d0a0da6038805f01360da42f185688fcf03f43ebc64d0ab11a1604d80710c5728dc2e38a2e8a4b0f047264123975a2972038c09b0d0a1f0c038824d0d0a1e24026859b0fce1b942a08979174e048c4698525089618aa038c68500e2017c4b88e3714490dd61ba89788f5b08dc07d897506be104c208876d06360c743f98ff08d0b017c038846d0d0a1f5c4bd8a49080a026c53088dd0f5a28aa3ebc05f0f1a1f5c015805f01da292c4bf868500e211b453588dd0f5a28b246ec81711121a223ebc07100be2374202809b0fad237646e87ad8b361f8c372805b06da1eb246ec09b00e2017c1d285cd1bb11e6e30781ce8d0b1e248b68685074a2832342c05f0f12336453340c38a32073a038c2df00e2) (q (ReplayFast.packedGroup 6 0x1b24321819d1506165c2ca90df0922302c0fc8bdf0e121c6c4c08bef0ade08640f581e903da00641bf90310e8e26543b987b3022e21943058141073e05dc0d349958af63d8454283a6901f179c71587b31f6d1d1e0f29199036d15be364864317be2fbc0ce849122e23a8225ccb071ab1115e1cc8292833b06743bb8c150922458c3648c0b17723acc6ac872b1b0e266406f87850efa07e43218bdf0e121c6c4c08bef18b621942be858f0b2e3c0c0f281b702820e9c1d483ab215e0fe41a08dc31bd906de5228a27148e280451f89730e8d065e0cb8e26833b1ddc60a849122c61b246058bb91d6635643218bdf0ade12445f7874301c62d0a0cbc7931bfa24bc1d58b650742265208bcd870c861b245658197033a35641fc872b0d6212944cd849118162f7c384878721be2a0c2cb84b90e3626043a08745022e09f44dc857b139a2a146f6845716ca06dc1a08a8f101d26e655f80830af526de3c9892f1666190c10c8c0b0cf211dc384856d1bfa03041d583248427191c10949a981be15d42bb848d01ba01b24d3c0df137109e60258279239a090400980d9024d2486185844f169e421c0cb8b0688df013423748f997de024a373c6e713c9024e2cb809291a73b0490548bd8e363a7436282211a5112d67b28a5e8003001c00084b4880308ec200835a885f10bc2e885cd12f6085a217c97f14ae177c10b4183884e060c217486d94ae17842ef8b6512fe237c35987ba90d7032c6709289067a0c5430783c9039d019649c8807125a2c9403281cf042e1f3c28a884b24d521361e391aa902b281c6588a3c8fcb19f486d47a7818e2a3a3d2c5410b1e1f74316927707d6277c0e48c7700da38244d042298af6030411447558db612442c7854113e62d0a3a3c793125e24dc6fe8813184223c41e487350e66176c29746e581c219f456e450b8616142a226c44d0eaa11422f8c7e90dba0c2c633908682730c5c09c40b58a22294452685f3062202d450b8b8b03a629245288951129e222466b89b7023e293a05ac3110be625dc03890fd140603ec5858b8d12a22224467905301ee1e842f8855101691ad66868a028a2f01c43f18b568a23016c35a8591065e145c28846b583a609cc35a8a5c8db3101448046b583a629240e9897b080a11b446e45a99dba3ed428c45a18c9a22f22adc64b0c92035c4d3451180e21f8c3d341d383a601c480844eb8dca1aaa25ac9c508fd04ee09d88430abd074e2eb81d2874b1bb43e641d38ac6074c13985a883a7158c2d485630ea60ddc04087470b0a28bc0e988d5129e0e94245cf7114990e963e186b482230d746488110843b026c01641858c9a21b2016c48b05ea061488b802c830b08748ad402d830a295410e848b0e8e28dc01683a4830b08742458747146e29840168a7913261f0c508915b05ea29cc88b8afd0309122e0389011043a09721d2d14919290dbe1b781b8843b0874038859517e21b944904393900a073a1bcc8150cc10dbe275884c86a33d8c4f3421d80e243f437280711cfa0dbc51b8311005a16647b9891b144a29e410e8a6b0aae0d4453e851115550d460388e7d06de166401687a31ee61f8c0f28a4714aa246c51b8311043a29ac3d98557222e3e94245835110ce03c419480d918dd08768a49094805b01c41c9821d005a0e9425a81e506f112d6038924116920d021d2cc5b04390de608c8081148d087653e8071043a168487e92430e4e289451b8a55046e0e941888a73124e29ac128855b17de024a10ec6df096a1aac10e859504e60de210ec07104391aae038900c896b01c41a083938b362bb21bcc119023f165408f42e385c64972192c32518890dde1bb82c31c56094404082450b0a2b043f2807116d207921bbc37305850bbe435855e85870b0c71540c5818a03343cd42c38b0e01c41bb858506f20b0c122805303a6221c4a78961152208b439590d505dd0b0e1bc86e706ee161413989e50726014c0e9888705850e4e1bc89a904e50de61bb85850632161c1ff89eb03ca091488a82370e5a31f21bbc5870102155c3d98377222a1b34122805306220de41c9814286f3014c1bc86cd0b0e01c44f584b51f36234a25ac3110786101488480c7127600944e143778b0e101403880810aae017c3d985e70e5a2bcc4a78ffb22121b646258377136a0c8c47c81050c8a332c63743778b0e01c402989f1197a39f41bb89ea86f338ac372807106f2014c3d182450b2a09ca1bcc587080a12d44f586e500e20cbc65e86ab15e644543d28bbf06f11aae0408f40896b161c71589f50b0a0ffc0388d730dca27a41288ac10c862c143558d7713e21f3c395925f096a36224face2b00e233f404049f192a22224161c5f3058527ae2f98a1c8d4b1a946aa47318e621fca0c6c6bd031a1e524f0c367220d024e24890ef0f02024a4efcf45180d276e3c0857692e3238c613495d87fe4252464c32b10ed1bae25388c88bfb31c44974569878a42a46fe41a1975223d2030c02b006e29a2015c02b14c6018451681a11da6292a0d0c02b14c615a42fe4061834229944f08a6b00c2286c0158a630dd62b1c47b8ae905ea1e366a88a668dd7018450d81a114ca1aec2fec2f514cd0dce0388bf080570dcc52b807117e21e340158a6b0bfa28b452581a114ca018450d897f01da24ea2feca4b048a299c2b4c0611436) (ReplayFast.packedGroup 6 0xb4c0158a69007228b4309897f0fd202e43848743027a29ac0d2862918ba070c07a8bef160e1e445328e631bfa32b4533892f1d022a1c5618291066215941c441a58bce0b4c05c872b005629a44b180f51a8504f63a187450fd21c845d88b370392114c31482ed034a14a400940f581720b4c0158a690392070c5f78b07027902e60158a6907b21e442438a6707b215043f48d9b017229ac3ff8a1b05a603d4002906903860d5207aca07007228b46dc8a57126e2eac4968b9b126a241c4978bb5007228b4169872b12fe11b48d389c70bbe178407a820110d5121e1ec802b14d215043f482d30e562c1c0e18db50c510f662a087e90ffe286c169872b005629a435e8a67160e070c4a08628817300ac5348039145a1ffc50d85410fd20fac3e48d9b07560f641f68a070f4a28f452b8313187e2ed44978795067e1adc53280b90ef630aa226c7e91bea275a223c30b0f3110ee188837a85a711343f482d307cb150436d875e85a70f94223844d0be2286c21d8a6b005629a401c8a2d12fe1c245f7815905a602c452b8545049e177c6fe892f125a0f243468481964a2e6c67d81cf042e19ac402855f0f9a1f3c168843885a700ac534843b14d60f943f48447089a2fbc0e484530eae00e45168791125e24b45b28b25173618a403f85e702a62e2c53380191b360b4c503444d94ca113421d8a6b007228b401e8a1b0bfa00ac19f8a68889b00ac53486bf0901111e2a083ab087629ac0158a69007228b42238709089a29945f783d7065a28f2226c44d090300f450d444d887629ac0158a69007228b435f82051321111e1d5843b14d61fa40158a69007228b4309897f0ebe1d9435b830b14361e445f0892f147a2d945da90af0f7613a436d8a65040a3f2482a8cb918422c7c2b586d2887710ec532871b0db63a5a21dc43b0fd20f940158a69007228b43e48709176207243198453061640a450d443b8fd200ac5348039145a0eac1ec8b37147a14fc39084470eca1adc1858a1b040a220a21cc7010e0618fc276850d1382136a1f2c5410fd200ac53483e507f200e451687670d6e1e444968b2515321f442f3862918b2072c59743f7882a2d7a1f2c54107ca179c1fc87d1164e093a1f2c439087618a21e6ca07165e31d43d042d394ae00ac534897f08da338c14bc5e1032d00e60158a69162e00e209eca650d72299a058c02b14d21af435f8a670032299201cc7e900721cac3e687cf1522179c1fc8a3d07a6057409e80b082bb0c2c1b2844e827b1fa40158a6914361af4533854118c62c1a058c039005629a41698791027a02c450d413d86ca0572058c02b14d21e4449a890700721cac3e685e70fd215046318b070f1900e66c283f70a8200ac53482d300721e44496892f16ca0f94575829706460e0c5038935120e1fa42108767226a1c243dd80b114ca364c362878d143502c60b68bb3065e25fc22681f9055220dc1e68f8711361dac3b686370c6a2104307813d01e64694058444d95ca1b3c53343e587560f943dd853f0e1244d221ac715042d0fde0158a6900721e444968037052e0e0c50385410616286c5cd8a99126a241c4978bb30fd225fc1fb875f0d9e1b6c5338a6523da1eb21fbc02b14d200dc503830b14360c24169832f084225fc3848dfd02da0fdc0368bef09d2299441b82031fdd0fde2a081c918ba00142f3846d0f4100e63f482d3005629a435b83f706160c0c50d86bd0d7e299c53280370a82130c3218019009a1d7c6e08a570f262cbc23680d517de0f944968039136e342c0a28df3086612021fbc6b71b310d1621a892c85a729ac1698a65005629a41f39085140e28f41a28a1b07ee10d654c8cb087ef24b419f434587d21b1c49242d38e363642163c27b14350a5e54c881484d7037c24389a68317072c2c98fa907ca00ea0aec72b068904ee10f87e50869034e069831b06b5029e1d68313114a228c40f8893066e0e3466982d30316029c0ae813a82c70eb41898951129e255c40f8b9f1126201c62a83370f220e3466984291e26109c12d8163058e05fc43a424f805639620f6c02b14d20eb419783fb08421e4c497892d12722ed454c880718aa35d421381f9045a093c17888f3143506de23c8655006220220cec02b0f2229a20cbc793125a2e1428c81718bbe073a08bc3110f2624b454c8b2506f624bc5da8b6511be3cac2f0835d0bbe413c3f881008223074c01640dd873e0e8c3b984568033006410984911a3a1b24321819d1506165c2ca90df181607e48b18bdf0e121c6c5f7811704d607b43bc84e501ba38ac0b883a3036e0444305417182e2178a088c297032d037627286c90c862f7c38d81ed033a437c54185950ef209ac00c8bef022e05642488d1d042609342cb8c0b03f2458c3848fb70bc6179c30680c101ba05d414984a502aa0fdc0db860b02221a7c226830b08a609a43a086ae82230a542b787bb09e63e7c1dd85db13fe008c07d81108c17284407d84b089cb1b243218bdf03da1de41358bef1302006410984911a3a0674541859722c6302c2f180dd094a34143058f8509ca06947db460ba2563dd44ca456f970224fa0f6c6c90c862f7c00c8bef042607b2135c6c90c862f7c00c8bef04261dcc0f6c1ed094a03742f141ed80321b242488c0b0c862f7c92f88eb0e8609aa0f5cb072145045e0bc85e28033))) (q (q (ReplayFast.packedGroup 6 0x1c480880f700be026c016870b222a29bc20285c71b8e055c01583c3141a3344519405f843a1014210815512a2255c40f8889100e017c082811f02860c4465e904d161217a478980b904721a241fa820a8287031c3848421128628bc04989b0823f1084202815512a2222402f8105018e03dc03889b516b211ba082c0c703a6101407b808112f629742368689145603dc6ce808100e2490c29a405f884210140aa894f16ca254466b81d301ee050c547805f020a020452b897b14ba3ffc3dd90951b7e30642e983c5063a134a082c421080a05544a78b65151e050c07b8071020a2edc5ac8a30820b03dc08f405f83a603dc0388d9d072e3a7c4a181ad064626d474385c700561ecc2ab805f0f0e312c082864518dd05560e980f70f9e4564552839712860dda0a1c94f16ca074c20280f70f7605b41e281430102367452b897b1ffe30642e884d9212a00c417d4143929e2d943dd83ab151e10840aa8595028506b60738ccb08b5050e35b807102861e8a0aac0f7023e28c20a1c0f706463fdc08f8a0b0fc61a1207bc0f70c3a031c10e40f78f3e00640aa802b0f3e03dc0a1805f0aae1b3403881ad0c92219c44e8d04835b03dc0d6879f00be01c436685570f663e9420d801302a218347c0441b8f66023420d87830c92054426341ad86e61e7a0aac5a50286026c0168bd9048a171c51780f7143a0814188879f19662cc452640f78f3e01c45ac879f134603dc0a1ced90f3d03de36a879f00e203dc3d9855700be050c7cd8643035a39d40aa832881ef1e7c67b809b005a00ac30e80c70bea251446780f7145e34344ff40f78f3e33dc04d802d0056031c2fa80f7045a251446782c30daa01c4188854d105a18bc35884970c2a163207bc02d0056031c2fa894515b6222407b86158c2a463230ec0190f3d185618888cf005624a42a68e528b3f074c10e4581880a08740e9859f152a1602305ca490b8629322fec2e321a60e7a2fac5c70f7628bc1e18a4c8be3145c02d41fb83f61a822d0c313026a20b490b456f835e1024214450d9b7e03b2279c58514891396665843889a71364269879a890f21a445c828b208e1c0a21cc57b11fa124c33a8f88884b085c46241a587861e4c6fe85dd0bb624b45cf8713164a205c10b8bc5080e0d42076c7f3062e4552054c0a91d7100ae01580ed03490a6e1ff87f9084a210c10b829b1e9910be1d9861517110f66665866f20810f363b5865512f90d7e0729110858f13c423e40778b42136a030c68b0b1100e618b864c80570184516802b14d21e4c4968a99164a10ec01c8a6300560b1c5358a690f2624bc5b28061145a17744bf85db00fe01644638217126e23c44968b2506a201dc2fc909a86a30d442fb855e86a324bc4968b65164a040c3e64297852e073a163c2c7005629a4716895f14790b1e01c8e2a844b1b8c3ef871b061608365ee8b370f91079e603877b049502c62cb80b0833b0f4c191834f06960d9411240618072298c0ce895f147a01845978350833b00e4535819d058e298c0f3801913b9079e0ce82c700c22cbc0158a69007229ac3c9892d17362a64592892f16ca1adc5318a650d7e321408c8a1b07560d941378e2b1792204c6ef822d079906760158a6900720cbc2108a6312fe0674532878f125e24b45d98b6515322e6c0f38a6b190a3fbc1ec85db023217741d581f913c220dc597831916a60d7c0eb842e83cf00ac53480390f1e24b45928a6312be307451e419d805629a401c8a63033a28f46128c1c833b06744af8a6a833b193c0158a6900720cbc531897f033a24bc49a892d15322e6c2ed8439049a0d946c9821f147a0c642ee82d716a60cac42d820d085e1904096828908da079c56a82391996325c533442f8bba0b5c0e78319115a10ba21cc02b14d206744968a99143600dc59784390ede11b41af8019046e299a21cc02b14d200dc5038039033a24b45cd8e2b0f4110be2fa85dd05ae230a1fac8ad10a90f6638982a91bf90b5e38983bb1bf90b4e4028a90858f00ac5348a670d721af41638a64852f20143e6424f850e10e20d2c03914c600ac5c78a68834323d41e28f4a813b25a404accfb034101960638ac8807300ac53480950072292c04e8a2d0f2624b45928a9900ca29ac70b90850ee628f417583191aea1cac627822d14ce3564733863314c9019601c8a4b080a00ac53480950f2624e4403892d15322c944978b650ac6184c4bf85e10f9e2de45cb81a5078a36142ef829700ca0b5c4ba41a588521eec2138d33085e1fe204ec09d14d600e40d28a4a813b00e452583c3062200ac53480950ac61e4c6fe892f0bc2177c5da8e4f19de159c155809d10d9025601c8a4b012a299c629824e8163037c86789a8812b1b3c0158a690072292c52b801914ca163c4bf809514360b4c535833f173e15045fa8965145a0c9c385802b14d2286c01c8a4b14d60cfc5cf897f12ca28b44978b6512d22ecc52b80b10c261eec14883ab09e23f0467442d385a649da04ac2d3012a49dc53540958072292c2c7897f01da093c4968b9f164a2a644b287cf145a1cac04a8a07165e20341b0876f045a47941fa4297805629a44bf8545052d0d5606f90cf134d0b4e01c8a4b0bce32fc12741ed8ec218743b141a583da421451e413d8a821b6c3b340f59c2e1dec34840b9878624041888d6e8073) (ReplayFast.packedGroup 6 0x207c34687070b921f1c5f6832b07560924437828b062a076419a40c3836606bc06143918e6a1ccc1c3c64f0836094404084f30e1e1c341fa87b106d217b438487d112ae201c5f682f5060a092429282170abe20042b7408186d20bd404086e6863f0e341ca83af0e4d020617a83ff06d2193c20d870f0e1a0c1438488930e060c7c04086f50b5e1f1c1d5839081030bd41ff83690bda0c14386870f0e060c7c34688db0706193c20d86330e121c1c14382890b9202040e887c7042e116409a83870abe16b4282800d09ce2682381c8db112617b439987350de21bbc2e482170abe04d42d9876f07290c7e3be868d11b60bd41ff838306d217b43878633060a1f4c4ab8807063e1c1c14481d1070e1c0c2d6431f91260bd41ff83690e1e0c1437a85c90b5e0e54190831f09a51c9e09a855e81ef1bc407b88048e074764375cca5048916b617a84f307fe18cc12483130dd6224c1c68cd30de216b46fd46eb85ea13cc1b486e7929e3232371c4d30b651b7e31c800f21cd1b5e3aa85958b2a23e236ac3c5042d1b3607e86a08d9313cc22d854d123d1b1e12886b38b860da225cc07d097109e6189924e82ab190c0aa420f8806129c025854117ea0c1c13c82bf041e1d8c06c8127160d1aae3448e168d27071c312466f949215141c446118da219ba12fc76d04bd10e63ac84388b4b169430845bf8b4a1ed200dc5a50035139e2d284e6805716fc01545b78b6e00aa2ddc5bb005505460a8802a828f051c01544e189c200aa0a4c1490055053e0a7802a89bf137c01546098c1200aa303c6070055137626e802a8d172c6c01545578aae00aa344c7af005519d63d9802a8ce7101446e466f86ca248232ac6d11b11050e0a184f2848f1b3c123461da11209ca30ac58f10b1182e36e9042898b1ae48f040c5804a0312028cb7d00a1098613084c48403009c10040418dae01022fac02911c917c601388d88bd316746e445c580d635e22dcc029113d168e3c782728b3f1b3c37542df8c8e0b7a2cdc0270d650d36191834c8b33190c7b645958b2e306a2c8c6c919cd163639d892a8b0b163c6de458186ca3a2206ac6c901a904ee1b5813a8abb2cfc18241dd855607722adc64324dd14d683a82728a2f16e401545118922165c60a8574805b00b44ad44fb805a234a275c02d1de112d601684b4897b00b488644b1805a2672245c02d09f511be016855c812f00b404b446d805a261201fc02d007d116e0168f6e888300b470f441b805a3e3220cc02d24150fd601684bc870300b45c3437f805a44821bec02d22590dde0168ce886eb00b45534373805a0e021b6c02d14450da60168a70860b00b44c742f5805a294a179c02d0b450bbe016837c85cb00b41bf42c3805a1faa139c02d14fd09760168daa84a300b452f4249805a28d2122c02d141d0876016878a841700b453d41d3805a29da0a1ca431af62902091c6e923250446374804b0b3a422a04dc02d14fe29dc5c38cae8123398c48991d280e300b453f8acf14ed017e18b84d280b70c647f5402d8222016c02f858500e2026c36f86ab005a02440f2402d80be161402d86df0d5601c439387db005a074c1bb8a950961026e088809b024600b417a811103a6017c2c28a59183a253c00182451455048e02d805f0b0a30bc43d8cf903c9026e139846d00b6017c2c2809b09d600b471581d3024639fa088c37300b5020640c81d080b7017c2c2808100b6079402d809b005a074c02f8585010204445158a490006253c1618f708223050c67b809b022200b20a1c09b005a082c0a186e702230204088805b00be16141bb89b1023b04746e9414380b602040a1420b8136016c12e408180e22204105824500b601c4128809b16b20202105c09b04150206016805b06ee0202105c02d0222171c015408180be112469a808083a3171417241ad8e02274437f41558f06156a08ec003129d044602d81110212017c2c2809b005a0ddc2458951111212da088c09b00b6282408e811114de11040a1c05f1e81047602d836d1411044602d802d0d02017c08888871931044602d8a0903a629642cc805f0b0a01c4001873f145d03de09a839080b7016c2cd85168103017c2c2831920963be44f3405f80be026c01681d3022201c40408bf11431020602f809b005a074c07b807101022fc452e4119845e1f5a05ac951129a3222040c119013600b40e9805f062203dc11b80b5010211b47ff88df110e1f0c33940b586e6017e08c805f01ee02d410e4111823a017c0a180810056182c0a18045204604420a1c21d0232017c07b84190169047610e80f7023213ac28841198286046410e81d300be047452482f31451050e08c805b023b046410e81d301ee01c41ba8ed3146628ac2c88b631efe1adc50982371a62179c2fd802b15ee3d841824119813600b40e98071023204745f88a2a823b01c41b4411980be03dc51482490056026c016805f0b8e2932082c11d18d9017e04d810500be020401581190b02145a02fc10501ee017c210859f22ed041608286e7013600b40a1837700be193c0638071080a371c5ac83c303a228ba082c09b005a050c1bb805f0c9e031c0828633084247542028c0f0b8e371c4a885950bb6177401583c3078a23ec2ab857508ee120c34986630cba075401386bb11b1050e21085910be1047e177828a820b)) (q (ReplayFast.packedGroup 6 0x87c1b682190442025c279819904a2013c24988bd04e6122419380db0b9a1a2a249c2f507f6082c20c888912a22bca06dc2f5043e086411084f3012e0664128804f0c8622f413984891b8201b406d8545092603c405f85cd028d122613987091a260bd41b683fb060a1164244806d02b215141ab849301fa03fc3078805045e31f2249c8b300b622243768951152110fe36e867e82f30bd43ee8ed5227e42143bd877d0d1213cc1138b750aee124c4878179001a182c74e8add04920db410586b715750efe61e8516844f164c11382448333013c384858f077e106c0e992770fba3b5489f90850a821dec3be877f16ea18b42bb817909e6123424181990c2a275c0068a85039a2fa415982b905ea092406c836d03ee1da43b2869b09f50efe36b804e876b1f1c1d2c90f0af508061a5834f043e0dca027c04f09ae080412883a504920ed42798369060a1c242eb85c304e61a243e383e905ea0ffc24f8893129e3de21dac3a50492080421f43a5809e135c10083bf06da0ed41d284f287330ca433a801310ca0e6430643a584a20da425e854509ea0e9443c85d9060a1c242eb82730b7a2f0472e82f4874b2c941d28808876b0ed41dfc3bf04021c2412883690bae09cc3ef86c700bd0efe2b7804f03a61c242ad8249049a080417a83f504a20da418284bd0a8a17645e484f5192a25442eb83bf0b364992176c6cb0c861cf412183010d5e1d8c256867685cf1b7433a87691eee1d8417682e7073e0e840a48783186e182a1b1c1510ac219141b1909e8adf135c100820b0722094224fc7b70e1213d42ec87c707560e3415085bc872312f47a4438b86da082c11b8285805a31f2100c4d7009e074c1c58391040213cc00c802d041609cc142827b04920f060018e64850b0db420591188403013c0e98019072209cc1c5804f03a6135c1b4820b005a12f45c68951111208048e18d93048a43e41b64201971a253c4a88cd70e221c4c0e983050e1209242ee8b5311da0d5c45b88ad11c208043618dbe840315445c6895511e2254466b894f0c720c14100823110522e940498285093e14bc12243b18c8e35c208fc2d1023d0e461c5804f03a60e443ef87aa8723013c0e986f50716013c0e984d70e120ec42ab86890f8e0fa459b84930af60e442ab84f302123d842dd85e7171625444448c9e8763135c1b485ed0ded0e2e027838b0d6609121c5c38b04e6013c0e984d706d20f041248f0f09e61bd417a83ff036a229c1d884f50add0f0617a83690dde0f041fa890a8783172427982f50e120f02377c04f03a6228459283f50e31172617a8e9906d115be182856f055a16f22b7c2f507fe0c142de8ca505423d7a1c5c04f03a60da438485c70aae15bc1248491071515be2ab8f1705ea0c1409244d789ae1724122856f05ea013c0e98369060a13d437784f307fe1c0c4508b250e332bcc37a4703836a42a47a38429076216f2377c04f03a6172407b84d7048a15bc1b48f0f04e61ee437786f58032082a377c2f5036a0fd445343c187560f0c2b08272877f0efc1e085bc8dd7175c128467f843e30141ec867e80670d2c1a480eb00651b9e2e182508b931724128804f0d67074c38480928c1b05441d445c98b5e0c4412482730e122fb404b45bd80b2246438c45af8bae0da22d6c689096115be26b804f03a6025c188824907a60c7418d830f06d20c143848bed04e615bc33a85570bba0d5c30784590b5a0e8c01585bb0a420fda2d6c14902a2191c10c8e19051e26aa2b7c3110492025c3848bed04e614962e38368852f1adc362829689af0c441248097087f0da4384825117da175c139440da3960c921c5c57b199643ba1c3c4d10b6d03de1888248809f013c18887090c9e106c07b84f317da09220b9c7cf0e6a05ca019c03319450a5e6a8820a82e72f145cb855e802f022400b8050809f013c359864f009e106c387870d0c660da41828709097a1514416895102e60bd45d485d9052d030e17a8249060a1f3c5cb83750e6a030c41e81ce86eb2f1440287ce82e71f7c02f40f7897a36cc027405f8d121f02027c64f00be106c3ef87090f92301c3d884f30d120dd43ef8369060a1c241d583e904920c4c0b9872b0de2371444b885301ee013c1b640f7840a1bbc37887350e660c4c387870d0c66172410b81cf0816157c07b8135112a074440f8011104905ce2a6870f0e1a0c14189863302e610fc416840d081e214c48a85c90b7a1c1c1c585b282e71f546fd894f0aa6224c1c789af0719020604b8e0280bf193c20d82510e12017c04086890f8e05cc06082f509e60ffc1d58369179225444ab881f100e135c072838689af0eac37582f4896316dc64e802a875f3b8c61e91b90b7505ce17a86890f8e0eac2ab857b0aee05cc27983ff075d05ce3448ee309f23d742dd8f891c4205cc6b543af8aae1a2401584b1026241fc3e840818d121f1c1d58557213e02041c8c1b304890e1e6db82488367165c5d1408185ea0fd404041af91ae04e630685ba81033a6c1b4405f85ea193c20d82510e1e1c341b4870901020e440d785ed080e1f4c4a7868d11b6254427983050b922fb422282fb0492211c2e48633027216ac7e5805f105904e603a8707050a1fec0e88139105906be1c8864f0836094404084f30f620da42f6870f0e1a18cc1828709070e135c3e68951129e) (ReplayFast.packedGroup 6 0x1f7484286ab1c2e13cc3be8227235a2f2c2a08fd080d70da417a8157048a01ac3be91d880d70bd41b48c0f12a223ec0ab824501ca016c03581d3216605e4391874f0f7e1d0401a91d90b2e26b40588aef0f021ddc2be836d03f207a423b86650d5a1aec105417985ea0da40ab824501ca106c7c4406b85ea1c6c0bc8bed06d2025c034877b0d121a44493836d046e1bd2034c71b0eb23e2421c84e50f8e01a403583471c31111e072841b891a13da20bc1cb0b263ea21f2c1910ccd0efe2f7855e8103020427943a9890626921cec7050e021ccc26d42778dd209da1cdc327216a020a1cac785216a037a1c5c64b1a590d762cb8b7486b7179c2db423f8082022c11f42fd8cba199431b82a90be10b962e6812e84ff012c3748cf1057e09fa170c6070b6d08fe374830b011a14dc79f823e855b052401542978a9a40b40a9866b20f2330c4e4428f8aae437a132c67502a216ea11dc77d1da9033e1f780ce8443354c41d41f182a625620ebc4cd0a4e422a0ccc1c3160d03ce615877b1b82275a066c7e9088d016e027870900b60bf4066811b01e61b6c3f48675030a15041f2876905c2004c303812f0a46112c2db8abf0d1503ce12482fd019a013c08d819904a21c240798da7048a46c443f8907030a069c0c3820b0c72151448e41a78dba08ea0c2c7e90c12070c871412f8a72181c31440f385fa03cc209841107f20924066804f00b619d408d8c2b04e61fa4182870907560f2c1ab85190a0a04bc0e581ef0026053c30483a30f0a16ea097c7e9025e004c11081c305ca1142097c303089e0b9417682e681e71c24027805b019a046c17e8675185609cc1248311055a1c4c0cc8251060a06140f883ab07961f3c63e835712a2222466b8f0b06ba03c40d38245025e03cc0eb860e834f1fa40e5850b06da0e2c14b8187029e18240d341f1862219d461582730e261c240c291b103bf369c12241858cea0e0c182887f10f212fc5928a990faa0d6c1ae85e701e20614404863904161b140c3814f0386069e20b81a6830b150c3b5854b0a9216dc26887071fba077c0c2411b819a016c3848bc10835033608d83f500b60664128804f019a421413940cd84920c4417a83050e261c441c088170db2049440f8f0b00220334132411b833209442a2811b0e12013c02d82fd17da09cc389841b06460fd433a8383033209441828df70a7e07c42478d1320e2140c147820b0d16137c3348151063617841d485bb06ae2e64145c869058a0a2a0f8cdf70a7e19d4140839b051e13e401585170f021a2c3048607043207c47ac428f9a26140c105802d09a218e430f8af282371c24027805b05fa2fb4139841b07ea19d40cc8251060a178445b839505020a3c6899071041600b434586390cd22bcc018894f08b21a3408d870709a200aa147c39506460fd433a846702362ff4679912317320efa08dc3230cea0e740a48151029e191c10c8325239637541478f59069245f408d806d0a66181c31244678cea0c1422c864508d2119c2328031180a00ac33482e3029e082c226c6c503e50e5619183f50cea0c141d08051074e448c16f815108b200c4334820b0d8a344c2328f8485fb016c1ca8273210a013a157c2af05fa10721fdc1ef00250e560cc838f8b9a09421bfc4110a310b4e2a08d16855b013c3f480c7060a1c24395802d0d8a061c3b0875f02fa0c2429f880500da05641ab42218dba1fa418581c317b62c4a0afc94f2059036e39583e480b7036c139841b00b6025c279804f0e120ab41bf86c5030e057c37686f308162a444a788930f720e320afc17d060a1dc4416889912a208842058395071a057c169835686ff0ab4279840b012e19a410542ad83320a862a2825084770a5c1b640db80b6013c3f4809709e60664128870901b6074c22d805f0816151c41689510ee22264387870d060a08841ca838d02be04d416981ce81b71edc02d804f0fd2025c279819904a20c14384864f00be102c11d837f048a072c15084f501b50886416895104410a8638482ad05420e3422688930bce37b21bfc4f300b6013c20587090fd21edc02f864f012e0664128830509ea036c15682a1071a364444a8249103e46c211dc72b005a1b1474b42218de22a4206dc5cf0b79016e06d824909e60bd41fd805b083609cc32780031146253c099c27305ea0c1440b8af3103e02e202dc04f0e121f7402f84f305ea036c12483ad07f6025c0cc8251060a1c242a382210266082c31c84b508de168413c882d00b6247c48188790182033444a80f1047608e4677837f071a07e415581310de20b3c3868657018a073c347849b0a310b3e0e986dd076219e43c087830c8a02fa099c221049a0664128854709e60bd406d8249075a0fec04b83050d020e3c72d91d1105a247c4a78879112a33bc1c682ab059e1c34099438f89e60bd406d8249075a0fec04b845b0de63a741c681f924ca2252110c19904a2151c27982f501b609241d683fb012e0db41108f5b04163a740fc8cef10f2224478691d084430db4128854709e60bd41d681d308b61d2a06dc4f305ea0fec04b819904a2013c182870901b6106c0e9845b0fba1aac386870f0a8e20b444a895102660eac3e44133871e0e3409a81330de20a1c0e787d50bfe146206dc4f3012e0664128870901b63ba417a820b0c720fec9198af281b7))))) (q (q (q (ReplayFast.packedGroup 6 0x6b47778248815b003412887dd0e361f0434485470f920eac84284f305ea0c1474e80f503f209246ad8879112222a48e880e31b1a0e34320863f026e0a0c37e84ff0bfe1fd2008c0ed001a094417a845b002200b484284f30fba15149168081048a179c2a09268802303b40e9845b07ea003412882f50d02421404b84f30a8a237c4048771109e221c43c889910a604d43558249075a31644b08eef133e334c1c68011015a0a1c1ac8844826b151404b84f3060a17ec04085cb0e661cd418f82830df616cc2e7813507250a5e224892f125a2c948ac82eb0a8e397c8dd41939db628c2076c0ed210a1c6c3ee87c10d321a220bbc5cb018903d607a88bc81db15043ee80ed02ee398c3c9892f125a099c59290850d1214ac14a85e711be150c0c94267925a2c942fd8aa48327188c31481930b7505de00680ed0496421422482670d3205da134c63314b505de34482950a821f7400687c50f820eac5d881770c5218b42f3859d1bde1ea40b1837c84cf421436785410f26099c4968b250bf637ba133c7dd0d121f143e08bb102ee04bc31486090b8109960a786090b7503b6842844904ca2bd484286ab072e08ec35c80ec84cb385c3bd87730a821f7436782dd04ca2c6415d42659c2e1dec3b985410fba1b3c3bf8b190caa1ab43af87670e42099c83d424b9492293c92b8a288477290c114c5fb1c5907c62a38d1883d3058c49787d11a362ed4449872483ab45b457a41b3885a429c2144181830210b20d7c4ef000e307a0b4c3f50f9d04060e785e501ff17ec0f840ed8bf634fa037c54500dd03a630480128127181407f810080a7472c0758fda806b1a2c132400d8126014c00c820b001a092417a803500b600b431c80e909e60c4c1ff8cc71a3630644a881e5105a134460a85e30b6216b2074c09300a600641058491006a0da400682490f621c6c12586db0f022e344a8881f0451024e01a8093149a03b45e78a508127014c38d8093092243bc3ba877b0f020ed2049c09300a61c6c3d8849121de1b6c3c08793125e2ed41144039862a00e2049c00d006a28bc0498a2701d22c5c64640e98126014c38d86890aae1f1c24883a50ee9024e01a800d145e03b404985ed1d3e49ca049c03500a6003438d80ed146628bc2ab8561075643bc049878306ba03a41fc88a681db006402940e3826a0ff2007c00f0d4903663c9808f811e24ba029c0e3001a00d4029855704763c0c34a4053801a014c12482f501c613cc1d683ff006a0da474d82450476165c0f44053801a00d40718793125e24b45da8b251736014c06c8063205a10c47a7826905b203b451c8313081e20cc2a68cc311be156431888b508c503b616c87cb11b63dc476e88330a9a330c7e3800701da0a5a029c793125a2c94497889301c61a2401a800d1bde179c0298587233216ec1ff91c881c7003401a838301c63c0c0b4824905ea150c22d8c9482d3155c06f81d50eee150c3c9892f125a236c5928b9b170a054c3e887cd0cd63784718855f0ab2001c3cb86a1116a02bc250868711bd038e0b4803506d20bd40718157048905a60b480350f2624b45928063035e06ca003c00708c206220d7c793125a2c94031902d05b21f2c5cd892f11b60e0c2a68b851716153414b8007035d06ce592902d0f960af2076c63101d906be26c818882d300d41af8793125a2c940b483ae81c71ec42cb81b30aee427c071845881d31ec400683cf213e0f8c24681b30af63d8407481ae879f1ec422c8149074505a62ae8793125a2e6c592892f176a158c0a987cd17160a9431987330622361446f8b530abe15642a88831116a1a84250898903fe386c068816906690ebe01a835f075e00340a68bc8875f00d415e435f8f6200342f385bb0292116484f848d101d0d767668a2884d309a452642bd96f22932159c6d104821aba11dc2f5049213cc22d831312b903662fd8ef2806b003401a85930fba421493b85410c5a071c0e08bb1227e0d7411d8ed507e635ac15982bd090642f428d876501b227dc89741759c464252035c14d00c500d62c787dd0a823f44316817502ee3e842bb400d806a0034223806a84d30ffc51f41cd949a1e4c66286b480d700d41ef844900d607343c9892d164a2a645e484b683d3155c1d78576839b00d400683f107de12342c786150a7609ac2ab8fd1003a1efc28184e70a42022c0e6858482f3343450040b1963a1992050c78502f2037a034c0a10e0900d6058803515de0394034835f0b6a165c03591d913b60d543bb877d0aae07a434f927d23ae018c356895120fa308a058c44f08ce01ac23480b10ef61df43bf87730f6235042bb857b069e12bc26083730f2609a449686b1164a0f3a058c44f00d2116493e91d7016215dc2bd8483095e0c9c1a7834b06e6084413486af043a323a058c78501be02c48584469889e01a403586890aae1f143e384590aee15ec384874f0e82120c2578327069e07e40158149028e08440f486af1cc641f48e98cad125a3d3c5958a74805700ac77185ba88cf163c2bb877d1c2d11665d887c6889f01ac3c9892d164a039c21c844917621f1c031868888732ec45f643af8d12155c25883af0ae9106e5268e8716510b8627082e0879f11245aa83ce844f09ac03640cf9c2e033c4ea8e1680d31c6c3c4806882f30d3c058c34b04220dca035c2f500d6) (q (ReplayFast.packedGroup 6 0x36450f8a13143218cc18885470262369c4fe41318196196206cc04f026228c452d80d9210a29020bcc3f70026070c22840d9809e102c06c800d009e1f845058541178504c60279085052a04c206ccda70019013e02780d9001a05e43ef8b7a82f3017c0bc845b001a013c1f480d9180e1dfc00a809709e63fd40bb824482f30364006804f07d2007c60380150efe3fd40bc41bf8a9a34620bcc1bf0bda05e47168a1482f317b47168178837f29b451f8a090c660c640bbc40b1bd1036606c817682f3290454b817881b300343ef804f07d2036438d87c881b3013c00a805f003e036450f8a1d1432395450a40d9871a1afc06c82e90b86486206cca5903e228fa00ac00d0fbe0052027c04f037e079c006404f81b209241b4845b00b6074c188801f06da0c14006805f180e17b43bd87730f6213cc2058c0d0416013c35b86c90a9a08b45a68dfa809f102c2f682050622197c3a488f711fe2c9454c88a9168e2ef43ea8e8f1d160cd439a822f076e013a0dfc0d902ef0da4373805e81b3003406c81e7001a1f7c06c871b037e007c9148177001a1f7c06c871b037e017c00f8d9f1cd505de06c800d0fbe1c6c0df829500be007c50e8a2f14b228fc2a38f3b14de1b143218d1308ee1f043b98177110e235415041778a8e2ccc5da812d1d5615b4745817681b3003460387b101b107462fb87331a8502f673180bc809f154c2aa86a10ce2134c02781d0803f0034112800d003e00344af820d074a036602f838d052a0362106c00d0fbe0fa45a7815d087a2ec4006830b0fbe1ba4106405f8d1200343ef805e874b003422d8c070ef61dcc3d8868909e615342fd809708160e9410586d1010232a436443a58d0200b434485fb0a9a1ec470184f28727091407d831104a2032c2a288df0ee2414407888d5168e0f942058bff13120cdc14f811e87231d9c74a8f3c871b29b47658a4080bf017c5718bb086fb0fdc22943638b1e133a000c0010b710d7e78282ac86bb125c41143298652449a08cc9b30a9e154408c433399fe2822167cdb50b6d0a8e2a886a085433a3c2218de0834f151451541318a9a32da078cebb0e01030e199897c8167031419c86510799014624b8260809f17ac1df403386460dcc0194011a4361e4a006c0b30022003412883690b8602cc17a804f0e36193c00883f5018625444a7881f1112224c15084f3012e014412481e5075a334c6538335066e04c407881f901820b3a028c0b3001a094406189510542025c78584f3009e335c0d38957100e233c44488cd129e0fd4008836905ea0c1438d832f00a20db420c90811166344c23b84bd1f2a26ec2a280fd05450146126855b043e3014105802d0c5e1e0c46f80510dca274a150c04f0166030c4a88cd7034e222440f894f001a094417a835f0492258418882a106da08dc105835d20550a8638d83b10d160d8c150856086bf3c3c02740c3816600441b48c0f05e902ce059869901661e4c4968b25125e2ed4008800d05d60d7c06185ed15490d7e3d8804f0e36004474e81f917da170c3e390ad145d0bae52c8c7b149108f643881b2816702cc31c8689009e004411e835f0f2611243b6871b002224bc4968893164a0bac6f786f923321f1c1d5838c86bf1c6c0088bed0f2624bc4968bb5164a0d741ac423d847a29421aec71b1d3a07e47e983ab0ac10d665148c0f145d0c7e5268b8d14a10a8634483ab19de00ac751423d847a2c5c552423d9a964452061ca4d1a9629ba059c0b3009e030c11e8793125a2c946078d5f145108f6061871b0f2624b459285f317da37ba061c71b002200343c9892f0186357c51740c38ea6237c18c8bed147d02ce0068a49002202be78e8a58809f08f4027801106d20034373404f847a013c00682a080a31dbc17a8305048a06d463e8401036608e43ec8872809f08f4028802d08b6013c124923902d1013e008823d009e116c028820b005a1a240b48951129e20b4346830f012e446c1ef8281074e052421c407786d20c1425e839113c62e3471980af12a2253c467868d0baa3df488d86ff093a078c03b4051847a00341288545047a0044027845b063e0034128801106d2030c006825105ea2de44a8894f119e20b43468f7d092e00441b4800d04a2362c057830f0d021a24182809706360f7c47486cf0e0a1bfc140872b0166014487a86ae8187092417a83f50622237c40488a3129e21e478985d501850c7e11e8011097900e601c88de85bb0f4419590cc857718cc38782ba8547183c78a856c847b0a8c527823d0f260044526800d149225dc49682d9964a37ac03742bb8406197a151c23d198109763fe91e8847b17cc0088a6d149a08f45378e870d722ca211ec01114da08f40088471149908f630286030e6a20143e5807b10c23ecc008800d149a3e5443888490d0218cc52c8a4d13060a8c35f825d1cce06cc496831b03722a6411e8974854718cc3c7892f1766326c0e780298e1e0a8c32f402580520094013908f12dd06b62ae896e826f0c5c2fa8d7f0cc104d610285470c661e5465b892f062a0c5c5d989ef0cc2173c2fa40f5872e40b2076ce9f2059038e35c883e815b296c51d8a190d7e25b2008c0ed07ea003412882f5060a1f7402d80110e3642143e084f3012e1dec3448547015a082c01686391eb60204237882d06da180443c8915180a) (ReplayFast.packedGroup 6 0x40620bbc1650002003430b862a82e7072408b4165801a28c4509833f125a2a644978b6517661afc4b78a370002158c0c981651452420406387bb23e2388c0b9813682cb00340c98a3114260cfc4978b6517661afc4b78a37084203143dd816d02ee079451785db02c905de0068a3714620cfc4978b650f761afc5d9896f0002158c0bb41939462284c19f892d164a01ac0068001026a18aa0bbc61302ed05ce0068a370f2224bc5b289690bb625bc2ee81cf042e24b45928bc50d1a2ecc6ee81d102e62014203848682ef388c09b4165857620da09bc16d0cbe3e1c15486d2826b1b3c2c78da71d1a0134583859f1b320c0c00941318f2602de05b892e824735744b240f7a2921872059c0f704a100060598251000203de00685af04e503ce091823e80df00345398b251bd6264c88b806e816703cc0068001237a000407b8793125e2d945da8131231e04d42f08fc90166237c2b38176816718dc0594135826200043c9892f176a463c0068a730f2624b488b82d8816718d42ef80b28263000418880f7801a3692062c00d1b7628da04dc00d04e63c943314099801a026a020c1230ffd005647d80990cc5000600680410002074c105863104a2092413980c5002a1c5c1e48207066a21fc43c8aaf101215943314015818a000402081d304a203dc00a412386160dc413f40f784161aec1288249001a09cc2f0820b0c620c1477b85451c66254446f883911aa240c33585df042e008c410855f05ea1ce40a987cf0bce0b547418697048a160c7cb40c5800203da00ac249002a074a028c3c9040e264200ac00d0a8a082c3188273060a38cc00a88d51206253c3358d150a320c4477b8809128a23dc7e485e108f6073a024c8030fda2bcc16a87f2802b2ecc5998b651c8e237c7e485e1026d00060008a2b0082296c52e800d0d7229844bd861312e100060208051002a012483e86b70a8229d4000859d00961e4c0eb892f007a02de5b2805e8003003453c8a0b0f26178449785df16662d945da8b731abe18ec31e80008093003453c8a75130e15143c785e1125e2ccc5b28bb51abe18ec31e85df1e56016406288af172900067958000802b014400a859d0a82010402480b70d6e41f435c804b0806048c26781d71c4a128c24a803d0f261404528862512721d8c1e181a9100e478a05bc791125e24b45cf8bb316ca391c6048fc9038604c431880b6826316742a08a210dd2012c2ef8cfb03ae208401e8a50809300340208a7d0c621ae400a805115ae24d4483800d0c262f5424b84030269005602880410092005435c8a0d1316032c1888793167a24bc1e483cb1cc605da00ac0490f2224bc5d98c090029030e3188737127901260068993142229f406586b90c622b5c188892f126e04c475e8bb3176a391c6768bab0a922d043a68205040e1934405804902ca3e1c17d40158f1e24bc5b28fc90bc2391c05b86310bbe005450640b78f1e24bc5b28fc91766178423d81cf0e9a0e2418b85f501862c7a028c041001a28c45198a3703261e3c4968b25126a241c8a6892f1d022d94909896f018e3a7c26287bb0f9e1f3459185e105521fc2027c00d04e60c141fa893b05e9010605b845b00b6094412481d3009e00342a28273060a1674028804b0b3e223402082f480a300342a086cf0a8a09cc182836d040a0c44446882b05ea2abc74186630bce11dc0288d60816f02dc079c0f31455070e35f8205067e24bc5d98b65176a391c7e485e120ae392c0e785f506f106fe3c9892d17362c943358196816f070c06381bf016e261c2a285df0f2637f4497892d07920f2c34685cd090102de0e181bf018e013c05b8403094e01046fe83c3049502de06387931bfa24bc1e18bb31b4e02dc50b41c3801a06fc8a48d5e826b003453c89930a6a289470a8795026a40a4497870d0e1e2ecc5da86610bca15ac0b68cc8837f013c3c981a7001a28dc518896f125e24b45b28b25173633ec3358da7145225a447a417786222ed467688df0bbe26242a4879a81e7003453080c714b609a48148a1908820cb41e18a3b008a292200ac015039d013e02780f30491045e1eb837c81e70c441288545048a074c02d845b0726237c82887cb200d013e340800d009e03cc4bd8a5b04d22814530870b205228641968a3b086e011412540f381e606b492b8a0b0a8a03ec08b40158f2624bc5da8b33019626243a6856d137e0052079c00d14f24524508915b062204c2027c00d146e25bc7118a2b13fe069c02780c701f6177c2f084211bfa1e4c733904f125e0c6418e831b0d1a20dc14f80cf91d21c1204cc5e10be9017e0068a4f0f4e29e2027c00d0f2624dc5d58967125a2c944978b65146e28a45188a2b13fe069c4b48aff19f623d200ac1310bc20c5418b85f4801b013c00680150e3603ca00fc09702ed0056027805f0d56003400f801507ce033c27982450132094200fc04f00be1aac006801507ce033c00f8a5b1482282c04cc5470131007e0df804f00be1aac2a6800d07ce005400f8a1513fa18cc2fd8c78837f013c02f800d07ce0054355833f125a2e6c0df80d99116280202fc05f001a013c06c800d180e1df41f587e10f920fb430a40d999ba2ec202fc0d903a6116c02f82510492151c00f836d001a013c0e1908509e5070e102831323a221e467081de81b3017c006804f003e))) (q (q (ReplayFast.packedGroup 6 0x54c17d81cf104e02443b5876f0a9e22b40ff833508fa1ee4331409197362c943358e7680af01ac02b80250002024409886b90f2224bc5d98c090d721e44497824d0c26158c0b281918d721e444968b25126a241c68a892f1d0218c45d98b65021624e4403817f005e102476488c9036505fe35c86310e6e3454061807b078e21dc78c416591c628a2098c09100d62ce40128a3318d62942085c7170f760aa432f40ed8d721e444968b25126a241c49785d316ca263435c86310e6e24f420582c880e71fa42858417215d010600680010b1e150401e87ff008201cc2be85271fe631dc255409180d6031c0128e630c2600042b180910d721e44497892d17662d945928c0915ca3e1c3dd82a905221ae447180ec8123015c185806b004a00042b1898b14661e4c497892d02162c942fd81530121042e063861316ca1a344718fc90f761adc1488d9909da47f2048ce630a9a0244497894f0f2240b435b8a9e8123031c5b2868d00063f1c46f8fc90ba60c5c2e8808e80d700340128a7d0c621ae451b8791126a24b44838b251a2a003453e8791125a2c9449a8907125e264c7b58bd51a861f3c0c8850c80d31e444968b250b52174c0e7405780ae009430980010ac601ac034408f839e134c434924880d7031c731907d23a640a4497896b11c501a6063802520fa28cc5098e9f0f222c0c6a18091125e24b411a823117662d943468b25200224cc3dd8ad30f9e0e1445f4057801a0094512907d23a624d4483800d14fa18c47b58c56804b01a40478131004a023c03580690002015c08585630f2624bc5b28fc9125a2e6c5d980c71bfa2a3c1e58977149a070c2ed86331bba198c0f381ce8217042c000855701722c1c368817f0b1e150407b86070026090c1808e9518520bbc13e84b32195042e00091910da205fc2c78541089203dc2f380c71b8d03de2ab862502de16ec28b877b0ee6147c61e857480af023c02b80d1801a07d202bc06b011e0094000817f0f2624b454c800d1236457a02ac00d14aa264c523917506260eb40b18d1b1ee22e5c053916916de10a4166851510e20bdc02a80571e263cdc14d40b98cea0992012c00d011e01a43408025130e29e452780f7151e25144a4881f100e101405c4025811e000403580690d02158c0688025001a023c03581f501a3184c03480010ac60344063810b0d7e0592085c791125e2ecc5b2905d151e3f243dd8a1720ae0a42068c00d14aa14d43c8892d164a2a64034892f2292246c1888b7922f23162047c069011e034400680b714da29e44c3879301e72e7c05a40d1811e01ac034810b0f2624bc5b28fc901a2176c3c9892f16ca031c3dd83cb035a085c4968a99164a37ac21d835081a302dc3c9892f16ca000c06387bb1f9224b454c8b250d1a2ecc0d680010ac60a4477084ed09e20c4407980d11411042e04780b7001a1b4488b8793125a2c9454c8b9b0f9a1cac079800d142232846ed8e1a81a32ab43198ad30cc61c1439981ff023d02de30b8000811f003400080690ac6023c53c8a1f026a031c0068a6d14f2261c88488130f2637f4497892d126e0f241e58bb5164a2e6c47881530bb602dc0e78445115a154441a8c0101a214bc28485130216162a05bcb9b164a19ac5c28de6811f023c03580690d0200042b180b7004b031c3c9892f16ca1eec0b68fc9125a2e6c5928bb3004a1afc4b58a1d0386176c0e788b103ce198c3b5863520f1079e0ff865103bb0cc445688de804b1e4c4978bb5176600943c9892f16ca1eec0b68fc9125a2e6c54c8b251766070c0588eed0cba07fc1988a1d0ed618d42ed866b1185070e0b684f105220bec2f988271dfe0b1a05bc00d011e1e4c4978bb503ca01a470a80b70c66187205bc00d1326108438683110eb9023e09a800080d701a4035808f0386003453c9145149e15342fd80b70f22003453c8987049a1a04360890d10ae3d44202888d1b8e077435341c380d6023c0e181d7801a29b42e38a78838727b401e408f811e1e4a0a5d02d00c61f2c2e382bc811f01a4188808e80d70034000806b14f203dc0a591451bf903fe07f81ce82ef171c536414b801a29e42e3813514d903de00680c714f101ae034800100d603dc0a586bf029a04d40b2cd21142d05362e38a1c8297158c3c8892f0b8e2ecc82e88e281ef003407b806b818e00340a580690a6a385452a8791125e24b45da8b2509ea1c3c035800d1dba264c0e788051cae25620a5c06900020534063800d0f2224bc5d98bb5004a108470a8311026a07940a5414d801a031c29a40c58d9e15041b1406b82d605b419e406982ca28c4000806b00d205340628177162e0d620bbc5570da2158c30985410b1e2fd40bb879282ff163c2a085570da2012c10784cf091a466c0364177801a28a44b78a37125e24b47648b65164a25a48f88b790f9e1b4c51385e70e5613a433a80350b6e3c141594069818a00342108a370002185c51785db0bba1e4c6fe892f125a2ecc3468b251bd628c44b780010ac6388c0ba88051156073c154829f00d2198a0baca910e020a7c41b406b801a0594518896f146e05dc514814d018a01ac4a8894f12ae22245b288db0d1a201c4b4802123e221bc43b800d146e174c4b785d105f6073c1268e230326201439a8601036605d40bf854d063a0c6c37141938e021bfc7ee84d90062) (ReplayFast.packedGroup 6 0x4340fa87bd01e9043600780250bae02d2081c7bd142502de3de89fc816b2974054c50f1431009600780b3004a02a451781f11306048c52640a9801e00943c9892d164a02a42eb81f501570c0457940a9945608344bd81a5149101061068003147500960078025008a010492940998f2624b45cd8b250cd624bc5b285e1176a2e4c6af8f2b032d01060078793125a2c9401280450bae013a012c04114de28bc0f88a3f00060092020c00f008228cc6188a2680830a84020805183ea1e4c4968b25052a2bca020c5d700062974012c92f06b21e42007c001001e08c41828249041600941b6804105ea08dc36c4041801e0004124802503ca13cc1b4804104610096126820b06d20c14118864f00a20e0c25e805b005a2e3431c894f16ca17742ed807f004a085c434890d0d86017a012c5dd0bb60092028c4f3046200b41e040418b8e0874028400f8f2624b4592804f001e1e4c49a890700e601040d68a3314263a7c0c6407394de1ef450e40418f2624b4592892f16ca157402040518db612442ab867518963a843c186450e3e05444cc822307aa0e9a020c5dd00fe176c1ad400f80821e4c49b8bab125a2c945cf800f000214444b3831f12ca013e0fa82d51715003e0078041945e3a7c409400f801e07d416a810c8073052433a802a801f00040078793125a2c944978bb5043a1b7424882130616010433a80390f06191438f81510cda203c3e887cd07f21cac1d187630a7a42ba020c5c71d0e1d4201ccc1509221b7433d878703f20c3c19c80c10bc5009603f81ce801f15743c9892f173e000c05a8a3e8003003c0128249046200041c0830504620bd41fa8311102e016c22d882d1a9e15fc6e340018156000405b8134801f0094105800f0492074c1188305062200e417a83f50db21a9c34186570f9e1e745474039804a08c4124800f04160d6427980ab03a61aec1b68631060a1fa401e872b008200e40af400f80e60094118838105ea02ac309824903a60c14000856300a21a041fa804f06221b6409288170d4e23ec44481ff0152016c22d865d11c62234451845f001d01460128073060a08c40e9824905ea0e0408e8025041608c41c082f50156184c12481d3060a00042b1805b005a0264028899111c62b4403881ff1146240c4a786df02050476189800307fe228c4a787d1173a1f3c3538b6f0a2a0b341028207206902de05b80aa808319d4000800520d21ffc02081c90c0e120c246806d07ee0ca2039c0010ac6009412483050156184c0e9823111c6253c443805b00a2116c0b285fb0a9a018c81681530e5600b4399811d09e601cc1b68205158e264469b88f707960c5418b88a909a606220b2c0ab0fd200042b1802504920c1430981d30462238c4a7888710c6016c028845b0842155c0b281e709e602e4583807306da0814563899111ee2b3414884ed0dfe1c1439a87330e9236142a7855105f23e4c236407381561fa40128249000201cc18586d10ca609146d681dd1aae42bc15a83f91c6a0bfa0f3c7e91cd204720b2c20b1cd22e2a081c8bf171502ae0b2802506d209240e98231060a00042b1805b08b602ac4a8894f11f62d9419e8fc90bb6177402c81cf115e079c331831116a611f2055c025000208c41b484bd0492047402d845b03a60c142b181530f9a1ccc0818945128e23ec40f84bf0622361441685c706c61564277807b0a9e154441788c110de19340ff89890cc60cd482383c907961c140558fdd199d040e25e87cd04620da412483051b0a040a0b2c025097a0da412481d304620c1422d8165128a24fc47d8b251fde054c3e681ff0e660c446c288090abe153c151416583a609241188a8708b60c1419e85db0bba073c1b88951129e23ec0b28fee86e308c40e985db04922a1c18285dd06b70d6c0e7411d849204741184363900a207428c435b9bd6040c3e687cf0bee0dfa1acc003110e0f04099c6831d1d0036006813286a300342df4071801a01c21a0c00d09d50cf6006848a866300346eb432d801a0d02180c00d12350656006819485ef00348ad42ef801a4522174c00d22bd0b66006910e85ab003488b42c9801a3daa163c00d0b450b0e0069132854300348d1429b801a465214ac00d203509fe006918284fb00348bd4273801a45d2132c00d0a690176006805c849700347f9423f801a264a11ac00d058508c60068272845f003452a4225801a28da107c00d142108360068a6083eb003453e41f1801a29ca0eec00d0e51070e0068a7881eb0034512406b801a291a02fcb8b1a62253c7ee91c480af1c5c21a4025801a009402b8a75146229e4000806b149e0e5c73180c700be384c4a3893f148212fc59286ff01ea2e2c26885570cea0d6a01cc0c716ca1a342e9807f0dfe174417d84d90b5600e2098c7911a8624bc2d3912480d701ac3f48057004a29d400090690bce043669c8792812339a46a1406b80ae29b4012810c80af01ac048813100ad05960ff81dc82631ae43c8892f0c622ecc5b2810b004a30244968b25126a241c00081310bba394406141318d721e44497856311c5015e02b8a2f01221ae40128791125e2ecc604806b0bba28bc35c86310f2224bc5d98b65021624b45928935120e030c2fc8e9f1a8502460358057004a00042b18a33131629bc88a8793125e24b45d98b65176a2c942ee85db1f92)) (q (ReplayFast.packedGroup 6 0x140e181f50d721e44496805d03ea1ae43f482c901210176592804e800b00040028a4102ca05ba002c00500ba290c9028a5c80bb001431886b90f2224bc49a892d17662d944498907164a3024085914d0e6e017402a893d077a047202ecbe700ba28ea002c0050476000400281170d721e44497892d17662e6c60480ed0316036208bc793125a2c9481680630f96171c62f40058002155c08b91ad000a290c5068165868a1e4a002c1170aae184c35c8791125e24dc5d98e81175630240b28001235a28042c780050aee06a4822418d8002163c1aa4117822e1e4c4968b251862062688a918083070a443dd416f806e282a0b2c0c702c71ae43c8892f176618c45b2810b125a1eec80083bd052211e40e78ce50441057e61c80f4824b0b2468d41238002086c1088226823b05846c64117948625cc51f8a410c621ae43c8892f126a24b45d98b65120e2c9408587371bd6177449e40f39bc60002077ca4312e606445204079865e0002033c5e7020501762f081be805f00bc07740558c0a3aba020c5dd2042030a012cbef156d003e2e68d4c800f0c0479c4001801e0e0c02e8001004a15343c981ad0bf624bc49688db164a2e6c5c2866b00c6054c0f08de1000e03cc2af400f80ba0004020800f08923ce40124041804a1e4c497892d00822a642e68054801f369c0074041808228aa02ac29505d1009612885cd046100362e68a5c800746ec3a84001801e0004012805504620c141248003014e01e417a84370489000e02a82490002003c11884f30006253c45188870c9e102c65882451b4e003202ac001004a003c02a8067000204460a786090d8a190c05c85170eee11cc6e0810680cf01e4033410d84862aca033c6c50c86019c054c7770b1a0432033c541160e19d436286430222013406a8dc100ce01b40a482ad015216ea088cb070cea044400982ed1d2a2fbc38e835e822319d4818860705c2090401a407980f2070430485410b3a1892086c77710ca1a2a059c2b9055d01e658386750d8a190c2a0859d0b2201e43bb8dc100ce01b434982ad0153181c27140798c86163403c40a7830a1fa43628b070152072405340a98fd21b14583807f014f2fbc3af87610a7e3bd203fc7e907ae04bc1fd40798d8a190c25c839880ab00940008055144e00643c9892d17362c9411282d712de28ac0d385e10cd63b140cb4055804a003c03c807f047e08bc035827300aa0eb40b18f711a362ea41898b97014e45a421485150ff22124054820f0f2624bc5da8b531ab63eec0fd40a98c2604247ca81b880ff003c01280792322000400c807e81331824296407f96da25cc51d8117147101e603c80b3041a1fa42a08da7041e0a545e14079967202cc000864f16662d94346800300822ddc2f08be70bbe01fc3c98059037e24b445780790e6a2c943e787cd05a2179c74180a91401009602e809904620c14124820b04a2009417a85450ce5009602e809904160924086800f000200b4012825106da016c3278da7048a0444443831121f104462a2863916661a3471e8b730dfe0c5418b84f108ba16e2081c68d070e1bfa04cc10d00ba003c000809912de28ac1128a33034e1e4c49a892d120e2c945cd85e10cd6040c5148c431be2065a081ca33004a040a04cc05d001e0264088898b03ea294452e83c3022f177c3c98dfd125a2e7c3898cfb10410446088925104190446928861312f629243c983c3125e24d4496893916ca2ed44838b25100e2a3c03f825718862ea427a807b0da621dc0b58167066e0b2c18a83170d7a0122065c5410221026602e800f0002193c04c898b03ea29742a285df0f2624bc4968b3316ca1a345928b9b19f6178403f866b039e01640cb8805115e1f3c1688da7141a02a65b98ae108fe18fc383409980ba0434000800f004a02a43278da70132083c17b80f50592032c35e86390f2a24bc49a8b33176a237c483827d18020c5c8d384f10b710266000800f021a009402e8b3916661e4c49a89070f7a02a45bb8f910131043602e800f0c260434124820b04a213cc08b82310006253c45183b9060a0bd42f0885f07fe346c5b78429172e1ce41b7411784620ee410585450c7209e406581de821b0174007810d022e0894117820d00d609cc3c983ad03d1045e8c8811712de28ac5198a29144e069c1ff87931d9237f44968939164a201c6348d33037d045e3098b6d232228e45f38a4312e628ec2ef87931c6637f4497892d12722e7c2f0882105560a9c5da8b25100e15a463f818318860dba086c613021a08fc11281f5041a0bdc0358313059218e48e8882b10f224b425f8eef0f2a1af407a87ff0e121c0437f828309da1792086cb39021a25bc5158a33144e069c3c985e1125a2c945cd866b18d20b5c0cb410d80062f9c5218973013228ea07ec16f0c4903363de8a1480bb003c36b8000804b0c2c06687e9215e0b9c5f781c9025e045a007c02506d208c400786ea804b00944c181f1145e003c52c8793125e24b45b28b2515322e6c2f0875300fe19ac21d8196804b0094112823f001e08343c9892f125a2c945cd82d505ee017467d81530cd61564188812d01fa2d4c32640f3825a1b32059c0190001009600780250bae28aa012c793035a03ca007c0010032003c0598025021a29bc50e86bd0f2224d44838072821b00943c98935120e) (ReplayFast.packedGroup 6 0xc03087ff0269018616a8e2c80bb15140df4055845a125c2264041881a000201bc0010d1608445c84005800200dc02e854100061b3c0508041098601843848055009a0dcc3c98dfd125e0eac044800501dd022600086cf17de035428e4055814200dc02a8793125a2c9406d4055800201742a080370142000c030859d0e1201545f78591038e03846fe83ab02f60c940a34061814200dc3c9892d164a036c044400596ca031c00280608113000401b8003014202243c9892d164a01041b9804d00ba150436780550c86370406b80d5157e37bc036868b028e179c2dd85170ee6041a044c003006e010405086cf011202b406bc0010c8648c2044c00100ba16740018037008202842a086cf015a190c6e08d131dd216440368219022600040e380d70c4a02241868763160e391409f8129068605ea044c08d01121692089c6930d16051c304860700562c1c00987731f7d02b60568055818e0152020c0a1006e017400186cf02261c2408b87931bfa24bc49683ab16ca2c9454c80410002112468e842301b6121411687d1064e40c42f38201187a03ac28b4117800215042ce813b06d6012c89884cf0a020772089c001014200dc001855b018e1e4c4978b6500830104077c03701420152052c0010a821b3c2ce836b0096100c707859f094a03bc06b81268143000401b805d0a82000c36780190b1e2fd419381170142092c089804d06e6031424680a503b9044e0008113057e0b0457741138002111c03640a18002000c02e8037022e03dc1a88019018e1504367858f17ea0c9c2248125009a0dcc06289230b32123408987630d461e1c2b890370141044e00085410d9e163c5fa8327023a000436781230225049600085410d9e163c5fa8327024a1d8c58381c1026600042c7818d0c4a08542f3812f15dd04ce00081c10b1e111c312806d0bce067c370812f8756371a092c00101ca1504367858f17ea0c9c91290bd02470c340c68777186903de00085410d9e163c5fa83270aae2f2c0c691ad0aea185410a837301ee12341bb907b0c120ae479f411d85720adc1bb41178006017401b84491e7203b208ac0010a821b3c2c78bf5064e0634325824105660e2c3bb88e70aea044c25984ca81df2c1c42e801281db00042a086cf0b1e2fd419384550aae03dc2bb8bcb031a18247aa81230c2a090458381f7060e0ad40f640db832a17346cb8a3a80ab37f40b68793125e2ccc5e6892d164a1a345b280db15920eec52480550a8a065c0a98735049d036e5928a391476027452040ad832a173405640d98b1e15048348fd10c5a06f42d240378002000c02e80690a821b3c3c9892d164a00dc32192311b8201b462e85e70186173490c87d08187000436786432462370403681c90fd206140978b0700260c0c09e40378002000c02e803700d21e4c4968b25126e2eac4b38421018e37f40b683ab0122013406183bb019a05f40c285d1039e201481640cd8d9e2c1c0c38d9904960c0c184806d0026140429840c380f228ec50a8a410bbe056c10188368123000401e8199124901a60008135010a1ffa030c001142a290435f8de280bb000400186cf00ba11240348793125e24b449c8b3316ca2c944038bcd17420184048864324623704036829b02b22e5c1d9835716de0d8a048c793125e2d94586406980ba112400180190f2624bc4968b65164a01840638ac90b0e1f42030d1991bdd017600080030d9e00dc3c9892d164a2a645cd805d02ca3074504405d940246643e687a11c361cac24b92751365015e3ca892f125a237c54c8b9b00c101468708000801b003435e8e2880833aa4002cac90329000e02880570082001400180690dae0032001c04100ae000c31c82970f25000e02e80030cb61e4a001c00300ad017600080410892001451c83191536285c4bc81651405015e02b80410122290c5288a5d03aa1e4c2ef80930e661cd402e82d7132d0246020844910f9015e002828f0082015c034ca4314a246842178a6e80af01043c9921d12590106000804100d607d4002827b02bd010602082290002001413d804100ae01a43f485410f2624b45928a9101b63c445f786bd18ba179c8c040698f2624b45928a99152204cc0c44057800201043c8892d00d21fa454c8b25000a09ec36b854100ae2a4439580db027a2fbc18181c918ba0b9407440698f2224b4592804115221cb40c4405794ba48649044049806e0002020c005009201043c840498002290c35e827b142901060008935120e290c13d80cc800b001402081f500d6070c11786b90f2224b45928124808300140208a750f263d3c5964041800a01044c58a4314a246841d987930c4237f4496893900ba015c59288070ff2109a020c0050c621ae43c8892f126a24b45d98b65120e2c94604810b229a010402480550186178402e8a48809328e45f38a3b0bc22ea40cb40418d721e444968b250c6224d4483892f17662d940858c091d02012407680410e16058a02ec3ff1d9101260008563000a1ae43c8892d164a18c449a89070e6e45344978bb316ca042c6048939100e24dc5d58e81147203bc5d480690ab2030c2ab88270bba05ac4268167147e46b4500811504b209543308ea70285001600281c303ea1ae4318806b047e017417b8795125e24d449688df164a2e6c77e86b9120e0c84335804880bb)))) (q (q (ReplayFast.packedGroup 6 0xe6c000420184020002082c105000108561ec8000842709ac000415d82ba0002108c355000106760ce800084131844000418b83160002103c4d5000108167aa800083ff0b7c00041fb937a00020fbc9d9000107b6192800083d3147400041e784f6000201dc03b00010796573800083c30cec00041df869a00020eecccb0001020e041800083ab09bc00041c797a20002042c085000107062ad8000837f0ac400041bd93f600020dcc581000106de1238000835b01e42f841a78b8a00020d2c079106d06868f78000833f249400041999e3600020cbc3e1000106268e18000830f453c000417f86ee00020becdf7000105ee839800082df3874000416b9b2600020b2ccf30001058e5fd800082bf2fe400040e781ce00020adca93000105561a48000829701e41044147869e00020a1c34b000104fe1918000827b0f6c000413b87ba000209cc3d3000104d61a3800082670854000412f84320002095c21b000104a610f8000824b084400040e586ca0002028c36b000101261b38000808f1ae4398400f8092011c003800f00060274000804700060c8c007805101ea07d435e8263126a241c000832300a20b0a070c0bf0a8a19aa05fcb2514ba15145c281a081671014524405180020dac10f87e500a1011e0008003001e03942ce8541017e011c09d8125016502fe00086db02760c8c32180d70b2237046fb806d01c20c940a285fd2062049c0948e6d1e361df405f41298002190c6e08df70db6035c6ac87731e35049e0008df70646360c5908d58824b012479c84050fdd048e50c86bd14b902ce023800f009216543c8892d164a17348048a48808f0004001800f01ca027433a85410b3a04ec02486db0646011c3c9892d12722c9440381230fdd0276321809c808f0004001800f01ca19d42a0859d0276012436d83230f2224b449c8b25100e048c0008049001e04ec0018791125a2c9433a80e50a82167436d8323008e1f3c3e8872b0bce1a4c5f7876301660b6c0368025068637040aa841e808f0004007813b0b2a1b6c00180e50b3a15040248791024a024c4968cfb142e24d45b88109082214644058871008e3c241a9809d0c5e19ba092c0011272201c4968b25000619d4024800f06462924091c40516f21f3c2f3872b0d262fbc3b182f10166109c1d582da81cb000c024800f01ca16543c9892d164a17341754101943a1af453740e5800219d4191809d0f021914323867d02a202fc7228139098d027600086750db637049188df700da052407083251e35003e04e80e50092070c007826502460c0402480f5067e24b4592822f041a24e4403892f17663e54309823f19360aec0804123813a039410681c3001e03d4037833e81cb012404e81c3001e03d419f892d164a0294180806281a700042ab91ac813b003c04e80d3009217340ca8a1914b60cfc2028b8281a7003c024809d0246003c02480d300061b3c00080e50b3a0c8c22391ad13b637dc8a787770efa16d4119412384ce474a04ec0d3001e02940248793125e2ccc5e6892d164a1a345b28bb30c26031c6fe81230226049459286bf013a285a091c0c7164a01240578123024b293c1e2809482472a6459280ba823b41f43c9892f176630244968b65176e031c731917719ca3e1c656865d021617840db82fa8227286435f8a5a821b101479c41078b8e0292071c5070849034e06980490f2624b4592814a81a7003c05280c71bfa1e4c497892d17662d943468b2515321a7405d86bf247a286205dc0790c6605b4001838320ba37747c3810b00b20cac41b88c110de10145bc8b2917d6034c39a9248814b00042ab91d8801f029400780e30385029600781f1014a01241808930801f003c05280bb0002027c001832308aa173407440bb8002000c1918455013e0934024878f125e24d4496893917662d944838b25100e30242e68a4914b6297476e896902fd003e0528001135a003a052c0a5038602ec071c049013e100c18081f5092e038a05dc001135a028410640af96fe296c1348136814b00040018323015e0dac02586e9013e16742a08275080644c4267806d08ca032c70380a5006a02ec108812b069203041d58001018e1ba4025859d0a82133c23b809f00060c8c22a810701d215142b68bd70f75041e04f8e630dd2012c2ce8541099e11dc20184970f1e24bc5d9865d14ea0e5c59140af80021ba41b5804b226201244d680030cea0c8c08380af018e03bc0868e0f052640dc20e40af800201244d680af1491041e0008079009226b412681070f1e24bc4968bb316ca2a6406385d70d3a17842ef8a4d12d2101406985f11fdd041e0008049135a292452c8c110f2103be34e86b904fd03a652e86b914b5036e0008aa919ea32b2052c60709ba145a04fc6d1022e0292044c73b0a661d8a043cb45000101ae4d6800080c3181c074401d8aae00042c787ff031a027c00e8b0e80231b6c6d8400580020d940434003800a00440018019041a01ac11f83190f26024c7338e2d125e24b43018b2515320dec4f38b530c821f9a008c011000a0224139806b06320bbc84a4011800a070c035806105ee0042030c005011201ac0018061015b03b407b4089800a0224035820d05de4852050c79300df01bc49640898002000c044808500d200140e180f5067e24b4592806b183a07c2044c00500d6) (q (ReplayFast.packedGroup 6 0x241c2eb807280a70024001816b0f2224b45cd80b50052011c68786d70321011e2ab821d02ea08540ee857a805324d4483800f016e2832004c0090386011c1068793125e2ecc64d823f005203d415d805300f2073a029c06f0012014c3c9892d164a201418087ce80f30024029822f0f2624e440383011f2901be0048053045e1e4c4968b25175100a60048053045e011c106800f041e1e4c4968b2500ae070c4978bb319360bbc49c8807126e2eac11f8003070609341808b970fa200a4037851910e2073c0d881b280df08fc0d5818f021e01e202bc4071d85014e0048057038601bc029807d01ea0cfc4968b9b0012003c445820e80fb000c09c809080a71fa43098009008e08340e180030cea014c07a8795125e24dc5d98bab19360aec007820f041a08fc2f281670192340a037c0090386011c106806f058d015e00481f50592015c0e18ad7125e24d45d98907214a0b0c11680e5061609dc0fc84fd15c9015e00481c30c62011c106823f03e20b1c4978935125a241c5928737214a2e2c57985f904b9011e0048057045e01f4023868100060e0c3c8892f125a236c5928b9b1dba15342fd8f391ba22e140a981ae80fb011c004805700fa03dc068407d801e0024023805701da0cb202bc009008e019c07a80690012070c007820f067e24b45928d8517362a6411f81f105aa07443d081530232386a023c00903ea01f400481c3001e083c11f854d01f62b5c02b8935125a0c6c12f831d120e2e6c07c8046810f087c30a407d80120b2403e8b29045d021609c8557005e19d4103815d02a20b841fb407d80120b240fa81c300fa44a407a407d800604e400482c90aae19d409f80e5040e06fc0a1808309be0b3a029c0030272003c09f86d104120394185824b00a6189c0bc81b90e7636b2017c675027e2ff403085ba804f155c09f813901ca081c0df82290432008e26f83a8801301f406380270f1e2aa4497892d17662c945bf816d001217440ca83c501fd002606380270f1e24bc5d98b7f1552008c30980af0bbe05b4001838300fa002404280c715520f143c7892f17662dfc4968b250129008e0638027010d0026013878f125e031c5548bb30d1a09340048613015e177c0b68089078a008c0638aa90f1e24bc5b2816d17662dfc2ef83c5039e24dc5d5892d15322c94346800f080a2e5c05d8a0b005e0d8a004c16d018e2dfc34e8fef0c660aa47c381cf035a22e400481d90739021650b8085149d009e079811d018e01f4007810b0f2224bc5b287bb075624b4592804d004e000c09f80c508ee05fc11281f90161047603e810b004e03dc079c003027e031c03e800f02161e444978b650f760eac1b98143018224dc5d580f323fd042e063807d004e047408586d1001e000c09f858f0a821e445fa892f16ca04540c687bb0e760494120864b07560364273814703361d04073861500da15c428141319736064208ec02700fa03b4085c24d00fa031c3c8892f17662dfc4968b2516ca30cc6ee863309e20712044c07d0f2224b454c8b25125e1a345b28bb3018e02ec527407d80060e0c21080890f1e24bc5d980c715522dfc0b6807d021617342e88a5b010a2862085c00f011201f40268027021603360c280cc82170224063808795521e3c4978b65125a2a64592868d176602ec34e407d801e009c0638aa90f1e24bc0b68bb316fe000c09c842107061b440728045010e17342ef8675034a0a640cc80eb029e05440d08b070c9236bc22b86ad095201f40fb40db8b3e0fda044c02700d2009c03380c70842000c1c1878f155224bc5d98b7f02da02240138067001e01340018139027e036c1fb841501bb1b3c818859f0a6e129c76384c90ae6051a06dc003004e019c33a815b03ee16d417180bd829e1b3c81881f3045612940a840898ba205340bb808585760692033c0030272003c09f86d101ca081c0df81bd061602140ea808904120fdc3f4822701b9009e0338e63018e02f4098810b0f2a37f4656892d0ba2174c1e28027164a03fa033c0db026e019c08e40db826e019c21081d70169019e00186751cc6031c09b800f027e155c05e8795125e24b4592806706e6036a033ce63018e29d41cb80671715042e0858a4e817b04dc2108795126a241c05e810b8f2a24bc5d98c0916ca398c063800307062aa40858f8702da06920c8c00f0bf60cca09bce63018e076c09b824d0f2224bc4968bb316ca2c9460487bb046606440b68ce50bbe042c6568223071106465248a5b032229720edc421000604dc02281d79cc6031c00183830f2224bc2f085df17662d943468c090f760694085829f14ea0e5c88d413783ae031c1268e630ac61e44497892d17662d945928c090f7605b41198f870216197c0d681db10120884309854d026d08ce8f38a748443003c3c8892f176630245b28e630836176c0e28685141507163dd816d0ac6042c110865f05f607140d641d7800604e40728207045208640f281f9043e04fc0b781bd037e031c119861503ad08ce7318003027e19d426f85b70bce1e3c06d892d1dbe29d20ebc78f125e2ecc2e381d715ca29ba098ce63072e04c2114c1bd0339089e6b3815e844b17ec152422383b606b20bac13f0cea155c3c3407980f20b72019c07902e900060198000844301e417e405380a6000210fc3950001086e21f80008433) (ReplayFast.packedGroup 6 0x69c24181508087155c0018675000e001435b820501ce15cc04189a5094a11d4270806d07ee056c0fb814f051a004a017c019000d00961e2805700b9008e001802302d6001c0e087090f2624bc4968a99164a2ccc094871d030e01bc1268043008a17340174023818e00940078023049a1e4c6fe892d126e05b45928a991756259c02285df008e0f140e78b25080a1f3c027cba91009011e00785df0f2624dc5d58967125e1a340638dfd02da001c34080030706293c50181a501f61514319829f025a413c67680ce808b003c0038681140a29240598057175220340d18b9700f60c6c6aa4043801e1e4c49b8bab12ce24b45cd8b251bfa358c87f8157175203ec1e28a590ea62ffc47a40258006008c02285cd004900ae3c985c7026224b2012c00301ca008c33a80030272003c09f8163028603ac02140238046003400380050d6e003c00180250b1e15040c6811517ea192c09282410e76139c0cd80d90e821264029806c804b003c08681cc8047031c0068557000e001435b8003027e03b411a8dfd075600940a78b07004615dc0a181470af612ec13887668047155c0038003040a039c0ba802b02560494036802302a100ae0038003029e2c1c00286b7027e055405e86a904da0e42012c675027e2ff40b28b990b7500360338007800e0014001800d03ea1af407a816b05920c0457a400d808e001401581230b9a00340158047000619d40028123000e04fc2eb81010f2624bc599802f004a051c0f68043029205445f78010804b1504007804d000a1adc001817d027a009438e8917025e00445f9861b006900be00780030cea001435b813f018203ac027802f0086150c76881e0809f04d4012402b8056011c2e68d9d0ea100ae0038047000604a400286b7001e04fc012814703c203040758477000619d400680470f2624bc4968b33164a01cc578802a804b001435b8003027a04ec012400d808e0014003800302d6013c00680030272003c0c2805517de0104008868b02a200ba02ac1c900fd013e0038047000a000c0b581230bae0402008c6450021011e00380050d6e000c03784910dae040400485c70037155c2bd400981ce07745f781c6800f006c0028009000e03a40078793125a24dc5928b9b1756259c0638dfd0a8a33ec33580470d72293c1e288f4808f002400d8793125a2c94002800701d224bc5b2800f0a8a2e6c33589371756259c05f8a508037001483e830b01ca000c09c8009000e03a435b801b0fd236640ae83f70a52148c00780030b9a19d401b85b680370014004800701de03a2004c00503861ae40fa4007800e00140078003018e00242a0858f0f2637f449683ab164a2e6c11986b9141a2a9444585e70aae03f40174009800a1e4c497892d16ca2c9411986b9131629bc5288aa500ae176c4b4881a800f001483e8003027e06f410380e501be05bc30a8793125a2c940278003000a41f409f80e502de06f410380df0c2a1e4c4968b9b000e19d42e38190800f001483e8003027e03940b781bd040e037c30a800f037e06740418793125a2c940f281390332005c6b3801b02be2a0403c4005800a011c3ca892d1736002404480a7000e002400280470112003c107820d0f2a24b45cd80a7164a0c043e7872b0d8a2a64001832d01f622141b0903d0eee02e402a40a7801e083c4458095841a003c107807d05aa2442044c0050f2a24b459281f5015600143ca8935120e0024001816b0585011e004801900060024037800501ea07d402382370bf60b62023c009008e000a03ec0a70005001605780050f2200a64968b9b0b9a01f2002c0050052002400c8009000619d40078791126e2eac4b3892d17362a64592892f16ca1b1405a86130112015c5d480b70bc233ec04a40b7801e28140598a95101a2ca41b0876f01271cac1168fa68113003c4b38b25000604fc5248a0319f61784049836306ae21243dd81bb0756022468140b5801e1e4449b8bab12ce24b459290ff00ae02d415e8a590c0a180c2f08094816b1e444968b2500ae003c49b8bab0012259c4978b6500062f140e885db0abe146405a800107562aa42ee8356816b1b14321812903822b7438481590daa1eea058c00f000604fc362806f1302035c1b9817d00da039c0a1400580520024061802900121b1406b80af000619d409f8005027210840078791126e2eac4b3892d17362c9449a8b71125e2d940588a09143a29643a98d8501f633ec2ef85e10b120d8c1ab81cf092e21243dd81bb139e340c11680c10d5e11340f68d8103bd02c600486c50c86003c3c8892d17362a6459285d70be6204c5e48a05152a1e8470d8ddf045a26ca057c0290032002203ec00f1116281203cc67509be16da014c02900f21e444978b3316ee158c4968b9b164a2d9403e80e10f2224b459280570bc224d4483863915e61cdc20480958a32157c1ab8dfd0bbe1b52044c0c1040101f64968b25126a241c4978a5112ee107c31c87ed0e6e104c12e407980521e444968b2500e600a410e8791125a2c940048003154a179c2fd86750aae05d46258645006901ce059915880df04a436e821b0af22fbc029c0e7030d00a63c884210012000c0b58053126e2eac014806f0fd2184c09c892d17362c9409f85e119f6024c48883630bce21240dd8d030182438c0a181c908962fbc169406f926a))) (q (q (ReplayFast.packedGroup 6 0x1042f380110069002600386db0922002400d400b800213cc006800b05e9003e00086eb00050036000800703ce0db4105823709e6025c2058284800f0004001800f071e00040018005001e17ec2a6800d0706001c17a820b03a618c42b1805b005a2e2c47685d30ba225444a788fb16ca1a344b480210e021bfc02c885b10de078c26c88af00be11f435d814b0cc5003e0008003001a0e0c00382f50416074c318801d04a2016c016801706da1aec8db89050bbe000c00285e100560cac437800f00bd005e00080030416074c003801d05ea003402d802d003e09442a28675027e18c4012824515fe38cc014855f058a101c00b806115e63064345894f09a204945b285170f7603ac1d581468053000412888bb005200ae00180050bbe178410b40298006000402d82f503a618c44b483c5128e24fc03884bf164a0a7437f8b8b17d6026a00bc2c5080e018400b40258002082c00382f5001a007402d81d3005a1ba400f8541027e01440658403009616742f4811707ea05a404586070a4e11943b189571a8a00d417888070352049421583ab02a9007e00082510a8a18c403b401d8002000c0028563000e0bd410581d30c620074309805b005a0fd40b48c19129e13b45b28969030500760018001000e029412282f503a60da425e81b50bba00040018005041618c42ed805b005a2e343ad894f16ca1a344b480e30dfd005e5798103129d003e30286030abd0036000800705ea13cc005c0010006016c0168e12800f00040e9820b000e002c3f4800d001e0db435d801704a217ec016801d048a35446a38910803b00041b681390092072c22883f9190e354200bc0010006082c0e9800700160034007836d0d760e0c318818b048a153411b805b005a35445ad890312120c6c5d9868d111e11ac380872f12ea104c08f400f800204e43f4819f0a16057401681c9048a0fe400782510bf63fb2007c0e5027206f4043400d8002003c1b68007001a09442a384f30416074c318840b046e247a007c001000e0034128800b041617ec000854703a618c44e58080801b0004279800b000e082c0e986310316007c122400b8006000429280078002000c002820b03a618c4003800d04a2003c33a805b005a005c1b686bb1aa2240c4838bb30d1a33b44a9922f1c021bfc38081fd08f20a0400581f711820fe45f587d4802f19d409c813f0fd20394185850b02ba189c01b83f700c21ba446885b6801f00042798097001e0db4000820b046e074c35d840b005a2af2007c00109e6102c04b800d04a2082c0e98631049a016c0168ef70a8a24544a8846f01e237ec37f88f705060a24143860311de215c45d814b208e198a006c001000e1fa40e9820b031609140068675010a016c016836d0d7608dc6a8890312121a34447911b12ea0a041fc81f6801b0004003818b048a1fa410584f3012e39a46848951111243e400e836c800f000400183690dd600041b4842103a6082c003836d0d76354466b89510002001400181d3128a176c48a820b0c62016c016833d0bba00ca003c001000e19d42ab8563027204fc10581d30c62039410381e5037e050c0fc82130432016c0168017020a01e40af85e707f20fdc3e88c190a0a0482003c003000a000404b84f306d2074c10584bd183a2c2c01f8951129e15444448b650bb626342ee81cf0c1e08e4747400580020c12001c2310003003c003800d0002000c10780050d6e0c040588024801b000400183011e7200340008003000e00141328301001e083c35b80ed004b0bdc3c980fb125a2c9454c8b9b0f9e024c1b040238e56376a006c003000200141328301049a003c117833103e21e4c4968939164a201c1ba80570479000e0008007000a1adc001813900460034321816b01ae00646e0820d00da170c0f887e9039207bc01280290ee616340f583f702e605041cf874505c63562014c0050d6e001c00680d70c8600046e0806d0046006410685c303e207243f490e3001a001435b800701ae190c000800302d637040368139001e01340118019041a170c0f8854101aa07a43f481c903de04fc59a85a52062252c219908c804b003400286b7000e035c3218001000605ac6e0806d0272003c0268023003208342e181f10a8203540f487e9039207bc77482d3025e3b1c2198145024d008e0038001001a006404a8851126e0d02006c003000e04e4000800504ca070c006820d01220282000c029000a1adc012800701ae190c6e0806d000605f40158023001e00041b98773036e07a2014c02f005600a43c9402f800a1adc012800701ae190c6e0806d0056003c011804d000619d403e814905e6036c0ad402b805e00960118005018e00ac08980431bfa1e4c497892d02da2ccc5928bcd004a011a021c023000a00ac089800f000e01342eb85cd019a0114002402b80460014007804d000e1adc001813f00560dcc021858f0a8203145fa848d02fa05ec0a180e70ae2020c09986148087010c01180050b8e011653686bf1439010e011802b018e00140038003027e19d407b8dfd0f260eac496817f164a16d4619869f0d7e1862015c023001e01340038003027e04e4034802b0cea010c022814f00a6023406e4053800e000c1fb822b0b6a07da022c0030272001c007804d027e056c5fe80dd07ed010e2ab80030cea0844021819d0af6) (ReplayFast.packedGroup 5 0x7fa008c0030002001400386c501ae190c6e0806d001a150400482f50b3a027434984f30bce016c691400980060004004800d000a030c003400980160e3a002c0010006002c12885cd00020014009824501f600441fa82f50016001c128854515fe074c367800908b6414418e831b002e005400d88050c1e254460c84611f31005e00083f5128a24fc44488cf164a0d842c4802302d10056001800512d217840b840138006000400582510a8a0424006801105ea074c00386cf0a82167404f80c708b6005c0098781013202a2009c00100060db42a080070d9e002c12885450c260bd42ef85e1003202e423b847904c2129c2528013058a007400f8951129e2d94676812d12d2005200fc001000a000c1fa82f5172e2ea400d8559039e00c47fe8968803b07e43fb822b014500660008003000a0fd417a82510bbe178400c865d0cc6094c101825b0056073c425801b12a2255c444880703020d8200dc00105ea013c0b440198002000c1fa82f511ee23fc592880702d22e5c5d488cb0e6a00ac2af40178002000c22d84f3012e3ff40324011802200340038017009a033200bc00d000e00f40c28b068023369c006c0010006002c2d782508017001c00c800100220fd4006800b19b20912006c011001a02b4003401180220036000800b048a0da4006815705e90036000800306d2171c000800b048a001c07d84bd06d21b3c0068945127e333c4678b25045a162c1ae8c88801b00040018005000e003401383690aae10841c185db067a17740d28299002e006c03680e7007215ea00dc0070d9e002c0268675027204fc246853d0a6213241fb86a902ca0e842da80bc802f19d42ab817503f608140ce400d8002000c002800b048a074c2b184f3001a184c00b82f507660ffc65a888711122d944498951159225a46c680630e2a05843694017801a00460348006801b00041b484f300163da4122400b8002000c002800b05ea074c035836d001a034c008838307ea40244a8894f11122d94346908112d20084437805b08b642542e985d1063a0bec0e7808f032601d4402401180020034069800b05ea074c27983ff012e2042006c0030002041c1b4400b8002000c0c484f30816062c00484bd1b8e0eac01d40098002046a003c003000200241c780030002002400385c70dae0da2004c0010416002c33a800904a21514006805b005a000400180050c720bd4128813f07060fd40b48669129e177c2f0831b16ca1a343dd870107560f1414081cf05161072007c17d0cea05940a480eb032e01b2006c0010012002c003820b0002003c1b48001027209446d38245030a03ec02a89e317de)) (q (ReplayFast.packedGroup 1 0x9442e680030002001400386c501ae003400582510a8a002417a86431b8201b4008824501f6016c00b87bb15920eac27986750292003c08881992246) (ReplayFast.packedGroup 0 0x180010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458692 : (runProg 6 (evenMask 217) (s2458692,get4 s2458692 0) p2458692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h43 h44 h46 h53 h58 h59 h61 h63 h64 h91 h100 h107 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458692 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z4018,Z856,Z856⟩,(R u27 Z1539 27),(R u63 Z2398 63)⟩,⟨⟨(R u71 Z303 71),Z3569,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1004,(R u100 Z1720 100),Z2594⟩,⟨⟨Z501,Z3784,Z501,Z501⟩,(R u120 Z1196 120),(R u70 Z1950 70),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u7 Z691 7),Z3922,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1426 u91 91),(R u43 Z2185 43),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨Z889,Z4042,Z889,Z889⟩,Z1587,Z2471⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3614,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1067 6),(R Z1769 u36 36),Z2633⟩,⟨⟨Z569,Z3835,Z569,Z569⟩,(R u57 Z1235 57),(R u71 Z1999 71),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z729 71),Z3945,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1476,(R u100 Z2269 100),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z4083,Z928,Z928⟩,Z1625,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,(R u70 Z1103 70),(R u100 Z1839 100),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨Z609,Z3874,Z609,Z609⟩,Z1298,(R u120 (R u100 Z2054 100) 120),(R u120 Z2887 120)⟩,⟨⟨Z772,Z3967,Z772,Z772⟩,Z1493,Z2328,(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3505,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z975 u28 28),Z4121,(R Z975 u28 28),(R Z975 u28 28)⟩,(R u1 Z1653 1),(R Z2565 u58 58)⟩,⟨⟨Z459,Z3735,Z459,Z459⟩,(R u71 Z1146 71),Z1889,Z2688⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3900,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2112 u107 107),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z806 1),Z3993,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R u46 Z2348 46),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z4024,Z866,Z866⟩,(R u63 Z1544 63),Z2412⟩,⟨⟨(R u71 Z311 71),Z3575,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u53 Z1022 53),Z1725,Z2607⟩,⟨⟨Z527,Z3792,Z527,Z527⟩,(R u120 Z1204 120),(R u7 Z1968 7),Z2753⟩,⟨⟨(R u7 Z700 7),Z3926,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1439,(R (R (R u43 Z2194 43) u44 44) u59 59),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3401,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z4050,Z896,Z896⟩,(R (R Z1610 u28 28) u64 64),(R Z2485 u110 110)⟩,⟨⟨(R u1 Z376 1),Z3620,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1074 6),Z1784,Z2640⟩,⟨⟨Z576,Z3841,Z576,Z576⟩,(R u121 Z1260 121),(R u71 Z2004 71),(R Z2804 u117 117)⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,Z1480,(R u46 Z2280 46),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3469,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z949 u91 91),Z4091,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1629,(R u121 Z2528 121)⟩,⟨⟨Z434,Z3707,Z434,Z434⟩,(R u7 Z1116 7),(R u100 Z1848 100),(R u100 Z2676 100)⟩,⟨⟨Z616,Z3879,Z616,Z616⟩,(R Z1317 u122 122),(R u57 Z2072 57),(R u120 Z2893 120)⟩,⟨⟨Z781,Z3975,Z781,Z781⟩,Z1499,(R u46 Z2333 46),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3517,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z4137,Z979,Z979⟩,(R u65 Z1675 65),Z2570⟩,⟨⟨Z468,Z3756,Z468,Z468⟩,(R u71 Z1153 71),Z1905,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u6 Z650 6),Z3904,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1414,Z2126,(R u120 Z2911 120)⟩,⟨⟨(R u65 Z821 65),Z3999,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,(R u43 Z2383 43),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z4030,Z873,Z873⟩,(R u63 (R u27 Z1552 27) 63),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z315,Z3589,Z315,Z315⟩,Z1041,(R u100 Z1733 100),(R Z2616 u59 59)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3801,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1976 7),(R u53 Z2761 53)⟩,⟨⟨(R u7 Z706 7),Z3934,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1452 u61 61),Z2261,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3413,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z4056,Z902,Z902⟩,Z1617,(R u57 Z2490 57)⟩,⟨⟨Z391,Z3642,Z391,Z391⟩,(R u70 Z1089 70),(R u100 Z1828 100),Z2644⟩,⟨⟨Z580,Z3860,Z580,Z580⟩,Z1274,(R u100 Z2038 100),(R u53 Z2819 53)⟩,⟨⟨Z751,Z3957,Z751,Z751⟩,Z1484,Z2294,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3481,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z4096,Z954,Z954⟩,Z1636,Z2545⟩,⟨⟨Z443,Z3713,Z443,Z443⟩,(R u7 Z1124 7),Z1852,(R u120 Z2680 120)⟩,⟨⟨Z625,Z3883,Z625,Z625⟩,(R Z1321 u122 122),(R u57 (R u43 Z2080 43) 57),(R u120 Z2898 120)⟩,⟨⟨Z789,Z3981,Z789,Z789⟩,Z1506,(R u46 Z2337 46),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,Z4144,Z988,Z988⟩,(R u65 Z1682 65),Z2579⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,Z1163,(R u46 (R u6 Z1923 6) 46),(R u53 Z2704 53)⟩,⟨⟨(R u70 Z664 70),Z3908,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,Z2152,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4003,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,(R u43 Z2387 43),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z4037,Z880,Z880⟩,(R (R Z1582 u91 91) u127 127),Z2466⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3596,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1057,(R u43 Z1757 43),Z2625⟩,⟨⟨Z560,Z3817,Z560,Z560⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1991 71),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z721 71),Z3941,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,Z2265,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3433,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z913 27),Z4077,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1621,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u65 Z403 65),Z3661,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1097 70),(R u100 Z1834 100),Z2649⟩,⟨⟨(R Z601 u5 5),Z3864,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1293 u28 28) u58 58),(R u120 Z2045 120),(R u63 Z2824 63)⟩,⟨⟨Z761,Z3963,Z761,Z761⟩,Z1488,(R Z2324 u110 110),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3491,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z4115,Z963,Z963⟩,Z1640,Z2557⟩,⟨⟨Z451,Z3721,Z451,Z451⟩,(R u7 Z1130 7),(R u53 Z1869 53),(R u120 Z2684 120)⟩,⟨⟨Z633,Z3895,Z633,Z633⟩,(R u27 Z1339 27),(R u121 Z2098 121),(R u120 Z2902 120)⟩,⟨⟨(R u1 Z798 1),Z3987,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,(R u46 Z2342 46),Z3302⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3563,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4151,Z1000,Z1000⟩,Z1701,(R Z2589 u122 122)⟩,⟨⟨(R u43 Z481 43),Z3776,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1187 u56 56),(R u70 Z1938 70),(R u53 Z2713 53)⟩,⟨⟨(R u70 Z676 70),Z3914,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1422 u91 91),(R Z2167 u122 122),(R u121 Z2938 121)⟩,⟨⟨Z845,Z4011,Z845,Z845⟩,Z1534,(R u63 Z2392 63),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3335,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z4019,Z858,Z858⟩,(R u27 Z1540 27),(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨(R u71 Z308 71),Z3570,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u53 Z1013 53),(R u100 Z1721 100),Z2601⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3786,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u120 Z1198 120),(R Z1952 u110 110),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u7 Z694 7),Z3923,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R u43 Z2188 43),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3386,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z4045,Z892,Z892⟩,Z1589,(R Z2482 u110 110)⟩,⟨⟨Z368,Z3615,Z368,Z368⟩,(R u6 Z1069 6),(R u100 Z1773 100),Z2637⟩,⟨⟨Z570,Z3837,Z570,Z570⟩,(R u121 Z1249 121),(R u71 Z2000 71),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1477,(R Z2272 u107 107),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z4084,Z931,Z931⟩,Z1626,(R u121 Z2516 121)⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,Z1105,(R u100 Z1841 100),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z610,Z3875,Z610,Z610⟩,Z1306,Z2064,(R u120 Z2888 120)⟩,⟨⟨Z775,Z3968,Z775,Z775⟩,Z1494,(R u46 Z2330 46),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3509,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z976 u28 28),Z4132,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u1 Z1656 1),(R Z2566 u58 58)⟩,⟨⟨Z460,Z3739,Z460,Z460⟩,(R u71 Z1148 71),(R (R Z1901 u69 69) u117 117),(R u100 Z2689 100)⟩,⟨⟨(R u6 Z644 6),Z3901,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1348 27) u59 59),Z2117,(R u120 Z2908 120)⟩,⟨⟨(R u1 Z809 1),Z3994,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1517,(R u46 Z2351 46),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z4025,Z868,Z868⟩,(R u63 (R u27 Z1547 27) 63),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R u71 Z312 71),Z3577,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1025 u5 5),Z1727,Z2610⟩,⟨⟨Z528,Z3793,Z528,Z528⟩,(R u120 Z1207 120),(R u7 Z1971 7),(R u53 Z2758 53)⟩,⟨⟨(R u7 Z701 7),Z3927,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1442,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3050 u91 91) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3403,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z4052,Z897,Z897⟩,(R Z1611 u64 64),Z2486⟩,⟨⟨(R u1 Z377 1),Z3632,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1076 6),(R Z1798 u107 107),Z2641⟩,⟨⟨Z577,Z3854,Z577,Z577⟩,(R u121 Z1261 121),Z2005,Z2806⟩,⟨⟨Z745,Z3952,Z745,Z745⟩,Z1481,(R u46 Z2281 46),Z3103⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3470,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z950 u91 91),Z4093,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1630,(R u121 Z2529 121)⟩,⟨⟨Z437,Z3708,Z437,Z437⟩,(R u7 Z1118 7),(R u100 Z1849 100),Z2677⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,(R Z1318 u122 122),(R u57 Z2074 57),(R u120 Z2894 120)⟩,⟨⟨Z784,Z3976,Z784,Z784⟩,Z1500,(R u46 Z2334 46),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3519,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z4138,Z980,Z980⟩,(R u65 Z1676 65),Z2573⟩,⟨⟨Z469,Z3758,Z469,Z469⟩,(R u71 Z1155 71),(R u6 Z1912 6),(R u100 Z2693 100)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3905,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1415,(R u46 Z2135 46),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z824 65),Z4000,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2384,(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z4032,Z875,Z875⟩,(R u63 (R u27 Z1553 27) 63),Z2435⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3591,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1053 u69 69) u117 117),Z1736,(R Z2618 u59 59)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3803,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 Z1223 57),(R u7 Z1977 7),(R u53 Z2762 53)⟩,⟨⟨(R u71 Z714 71),Z3935,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),Z2262,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3415,Z88,Z88⟩,⟨(R u27 Z903 27),Z4057,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1618,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u65 Z396 65),Z3644,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1091 70),(R u100 Z1829 100),Z2645⟩,⟨⟨Z590,Z3861,Z590,Z590⟩,Z1277,(R u120 Z2040 120),(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨Z755,Z3958,Z755,Z755⟩,Z1485,(R Z2302 u61 61),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3483,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z955,Z4099,Z955,Z955⟩,Z1637,Z2548⟩,⟨⟨Z446,Z3716,Z446,Z446⟩,(R u7 Z1126 7),(R u53 Z1860 53),(R u100 Z2681 100)⟩,⟨⟨(R Z627 u69 69),Z3884,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1333 27),(R u57 Z2081 57),(R u120 Z2899 120)⟩,⟨⟨Z791,Z3982,Z791,Z791⟩,Z1508,(R u46 Z2339 46),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3546,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z994,Z4145,Z994,Z994⟩,(R u65 Z1684 65),Z2583⟩,⟨⟨(R u27 Z477 27),Z3763,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1168,(R u6 Z1924 6),(R u53 Z2707 53)⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,Z2158,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z832 65),Z4004,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1528,(R u63 (R u43 Z2388 43) 63),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z4039,Z882,Z882⟩,(R (R Z1583 u91 91) u127 127),Z2467⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3598,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1060 6),Z1758,Z2627⟩,⟨⟨Z565,Z3823,Z565,Z565⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1993 71),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z723 71),Z3942,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R u100 Z2266 100),Z3083⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3434,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z916 27),Z4079,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1622,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z405 65),Z3663,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1099 70),(R u100 Z1836 100),Z2651⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1294 u58 58),(R u100 Z2048 100),(R u120 Z2838 120)⟩,⟨⟨Z763,Z3964,Z763,Z763⟩,Z1490,(R Z2325 u110 110),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3495,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z964,Z4116,Z964,Z964⟩,(R u1 Z1644 1),Z2560⟩,⟨⟨Z453,Z3722,Z453,Z453⟩,(R u71 Z1139 71),(R Z1874 u5 5),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u6 Z635 6),Z3896,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 Z2100 121),(R u120 Z2903 120)⟩,⟨⟨(R u1 Z800 1),Z3988,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,(R u46 Z2343 46),Z3303⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3564,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4155,Z1001,Z1001⟩,Z1710,(R Z2591 u122 122)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3778,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1191,(R u70 Z1941 70),(R u53 Z2716 53)⟩,⟨⟨(R Z682 u110 110),Z3917,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1423 u91 91),(R (R Z2168 u110 110) u122 122),(R u121 Z2939 121)⟩,⟨⟨Z847,Z4012,Z847,Z847⟩,(R u27 Z1535 27),(R u63 (R u43 Z2394 43) 63),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z4021,Z860,Z860⟩,(R u63 (R u27 Z1541 27) 63),(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R u71 Z309 71),Z3572,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u53 Z1017 53),(R u100 Z1722 100),Z2604⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3787,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1200,Z1958,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u7 Z695 7),Z3924,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1430,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3388,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z4046,Z894,Z894⟩,Z1601,(R Z2483 u110 110)⟩,⟨⟨(R u1 Z370 1),Z3616,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1071 6),(R u100 Z1775 100),Z2638⟩,⟨⟨Z574,Z3839,Z574,Z574⟩,(R u121 Z1251 121),(R u71 Z2002 71),Z2796⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1478,Z2276,(R Z3100 u122 122)⟩⟩,⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨Z937,Z4087,Z937,Z937⟩,Z1627,(R u121 Z2522 121)⟩,⟨⟨Z431,Z3690,Z431,Z431⟩,Z1110,(R u100 Z1846 100),(R u120 Z2674 120)⟩,⟨⟨Z612,Z3876,Z612,Z612⟩,Z1307,(R u57 (R u43 Z2067 43) 57),(R u120 Z2889 120)⟩,⟨⟨Z777,Z3973,Z777,Z777⟩,Z1496,(R u46 Z2331 46),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3512,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z977 u28 28),Z4133,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u65 Z1670 65),(R Z2567 u58 58)⟩,⟨⟨Z463,Z3746,Z463,Z463⟩,(R u71 Z1150 71),(R (R Z1902 u69 69) u117 117),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u6 Z647 6),Z3902,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1412,(R u46 Z2122 46),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z811 1),Z3997,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1518,(R u46 Z2353 46),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z4026,Z871,Z871⟩,(R u63 Z1549 63),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R u71 Z313 71),Z3578,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1032,(R u100 Z1730 100),Z2613⟩,⟨⟨Z529,Z3794,Z529,Z529⟩,Z1210,(R u7 Z1973 7),(R u53 Z2759 53)⟩,⟨⟨(R u7 Z703 7),Z3928,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1450 u61 61),(R (R u43 Z2196 43) u59 59),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3410,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4054,Z898,Z898⟩,(R (R Z1612 u28 28) u64 64),(R Z2487 u110 110)⟩,⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1077 6),(R u100 Z1826 100),Z2642⟩,⟨⟨Z578,Z3858,Z578,Z578⟩,(R Z1263 u91 91),Z2011,(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨Z746,Z3953,Z746,Z746⟩,Z1482,(R u46 Z2283 46),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z188,Z3472,Z188,Z188⟩,⟨Z951,Z4094,Z951,Z951⟩,Z1634,(R Z2537 u117 117)⟩,⟨⟨Z440,Z3710,Z440,Z440⟩,(R u7 Z1120 7),(R u100 Z1850 100),(R u120 Z2678 120)⟩,⟨⟨Z619,Z3881,Z619,Z619⟩,(R Z1319 u122 122),(R u57 (R u43 Z2076 43) 57),(R u120 Z2895 120)⟩,⟨⟨Z786,Z3979,Z786,Z786⟩,Z1502,(R u46 Z2335 46),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3521,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z4140,Z982,Z982⟩,(R u65 Z1679 65),Z2574⟩,⟨⟨Z472,Z3759,Z472,Z472⟩,(R u71 Z1156 71),(R u46 (R u6 Z1914 6) 46),(R u53 Z2701 53)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3906,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1416,(R (R Z2141 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z826 65),Z4001,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1523,(R u63 Z2385 63),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z4034,Z876,Z876⟩,Z1562,(R u46 Z2439 46)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3593,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1054 u69 69) u117 117),Z1744,(R Z2619 u59 59)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3805,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 Z1225 57),(R u7 Z1978 7),Z2770⟩,⟨⟨(R u71 Z717 71),Z3936,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u61 61),(R u100 Z2263 100),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3417,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z4060,Z905,Z905⟩,Z1619,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z399 65),Z3645,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1093 70),(R u100 Z1830 100),Z2646⟩,⟨⟨Z596,Z3862,Z596,Z596⟩,(R (R Z1291 u28 28) u58 58),(R u100 Z2042 100),(R u63 (R u53 Z2821 53) 63)⟩,⟨⟨Z758,Z3961,Z758,Z758⟩,Z1486,Z2315,(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3488,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z957,Z4100,Z957,Z957⟩,Z1638,Z2551⟩,⟨⟨Z448,Z3718,Z448,Z448⟩,(R u7 Z1127 7),(R u53 Z1864 53),Z2682⟩,⟨⟨(R Z628 u69 69),Z3885,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1334 27),(R u57 Z2083 57),(R u120 Z2900 120)⟩,⟨⟨Z792,Z3983,Z792,Z792⟩,Z1509,(R u46 Z2340 46),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3548,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4147,Z998,Z998⟩,Z1687,Z2586⟩,⟨⟨(R u43 Z478 43),Z3764,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1174,(R u46 (R u6 Z1925 6) 46),(R u53 Z2710 53)⟩,⟨⟨(R u70 Z670 70),Z3912,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,(R (R Z2164 u110 110) u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z837 65),Z4009,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1532,(R u43 Z2389 43),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z4040,Z884,Z884⟩,(R (R Z1585 u91 91) u127 127),Z2469⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3602,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1063 6),(R u43 Z1760 43),Z2629⟩,⟨⟨Z566,Z3830,Z566,Z566⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1994 71),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z726 71),Z3943,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u100 Z2267 100),Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3437,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z4081,Z921,Z921⟩,Z1623,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z411 65),Z3665,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1100 70),(R u100 Z1837 100),Z2656⟩,⟨⟨(R Z604 u5 5),Z3868,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1295 u28 28) u58 58),(R u120 (R u100 Z2049 100) 120),(R u120 Z2839 120)⟩,⟨⟨Z769,Z3965,Z769,Z769⟩,Z1491,(R Z2326 u110 110),Z3186⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3498,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z972 u28 28),Z4117,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u1 Z1647 1),(R Z2562 u58 58)⟩,⟨⟨Z454,Z3724,Z454,Z454⟩,(R u71 Z1142 71),Z1880,(R u120 Z2686 120)⟩,⟨⟨(R u6 Z638 6),Z3897,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 Z2107 121),(R u120 Z2905 120)⟩,⟨⟨(R u1 Z802 1),Z3989,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,(R u46 Z2345 46),(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3566,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4156,Z1002,Z1002⟩,(R Z1715 u36 36),(R Z2592 u122 122)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3780,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u120 Z1193 120),(R u70 Z1944 70),(R u53 Z2719 53)⟩,⟨⟨Z686,Z3918,Z686,Z686⟩,(R Z1424 u91 91),(R (R Z2169 u110 110) u122 122),(R u121 Z2940 121)⟩,⟨⟨Z849,Z4015,Z849,Z849⟩,Z1537,(R u43 Z2395 43),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z4023,Z863,Z863⟩,(R u63 Z1543 63),Z2410⟩,⟨⟨(R u71 Z310 71),Z3574,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u53 Z1019 53),Z1724,Z2606⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3789,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u120 Z1202 120),(R u7 Z1962 7),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u7 Z697 7),Z3925,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1436,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3390,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z4049,Z895,Z895⟩,(R (R Z1609 u28 28) u64 64),(R Z2484 u110 110)⟩,⟨⟨(R u1 Z373 1),Z3619,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1073 6),(R u100 Z1778 100),Z2639⟩,⟨⟨Z575,Z3840,Z575,Z575⟩,(R u121 Z1252 121),(R u71 Z2003 71),Z2797⟩,⟨⟨Z735,Z3948,Z735,Z735⟩,Z1479,(R u46 Z2278 46),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3446,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z945 u91 91),Z4088,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1628,(R u121 Z2523 121)⟩,⟨⟨Z433,Z3696,Z433,Z433⟩,(R u7 Z1113 7),(R u100 Z1847 100),Z2675⟩,⟨⟨Z613,Z3877,Z613,Z613⟩,Z1312,(R u57 Z2070 57),(R u120 Z2890 120)⟩,⟨⟨Z778,Z3974,Z778,Z778⟩,Z1497,(R u46 Z2332 46),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3515,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z4134,Z978,Z978⟩,(R u65 Z1673 65),Z2568⟩,⟨⟨Z466,Z3749,Z466,Z466⟩,(R u71 Z1152 71),(R (R Z1904 u69 69) u117 117),(R u120 Z2691 120)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3903,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1413,(R u46 Z2124 46),(R u120 Z2910 120)⟩,⟨⟨Z814,Z3998,Z814,Z814⟩,Z1519,Z2382,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z4029,Z872,Z872⟩,(R u63 Z1550 63),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3579,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1035,(R u100 Z1731 100),(R Z2615 u59 59)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3795,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1216,(R u7 Z1974 7),(R u53 Z2760 53)⟩,⟨⟨(R u7 Z704 7),Z3933,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1451 u61 61),(R u100 Z2260 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3412,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z900 27),Z4055,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R Z1613 u28 28) u64 64),Z2488⟩,⟨⟨(R u1 Z382 1),Z3641,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1086 70),(R u100 Z1827 100),Z2643⟩,⟨⟨Z579,Z3859,Z579,Z579⟩,Z1269,(R (R Z2034 u36 36) u56 56),(R u53 Z2818 53)⟩,⟨⟨Z749,Z3954,Z749,Z749⟩,Z1483,(R u46 Z2285 46),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3479,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z4095,Z952,Z952⟩,Z1635,Z2541⟩,⟨⟨Z442,Z3712,Z442,Z442⟩,(R u7 Z1122 7),(R u100 Z1851 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z622,Z3882,Z622,Z622⟩,(R Z1320 u122 122),(R u57 (R u43 Z2078 43) 57),(R u120 Z2896 120)⟩,⟨⟨Z787,Z3980,Z787,Z787⟩,Z1505,(R u46 Z2336 46),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3524,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z985,Z4141,Z985,Z985⟩,(R u65 Z1681 65),Z2577⟩,⟨⟨Z473,Z3760,Z473,Z473⟩,Z1158,(R u6 Z1915 6),(R u53 Z2703 53)⟩,⟨⟨(R u70 Z661 70),Z3907,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,Z2147,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z828 65),Z4002,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2386,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z4035,Z878,Z878⟩,Z1563,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3595,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1055 u69 69) u117 117),Z1746,(R Z2620 u59 59)⟩,⟨⟨Z557,Z3806,Z557,Z557⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z2771⟩,⟨⟨(R u71 Z720 71),Z3940,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,(R u100 Z2264 100),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3432,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z907 27),Z4061,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1620,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z402 65),Z3651,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1095 70),(R u100 Z1832 100),Z2647⟩,⟨⟨Z599,Z3863,Z599,Z599⟩,(R (R Z1292 u28 28) u58 58),(R u120 (R u100 Z2043 100) 120),(R u63 Z2823 63)⟩,⟨⟨Z760,Z3962,Z760,Z760⟩,Z1487,(R Z2323 u110 110),Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3489,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z958,Z4114,Z958,Z958⟩,Z1639,Z2554⟩,⟨⟨Z450,Z3719,Z450,Z450⟩,(R u7 Z1129 7),(R u53 Z1866 53),(R u100 Z2683 100)⟩,⟨⟨(R Z632 u69 69),Z3886,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1336 27),(R u121 Z2096 121),(R u120 Z2901 120)⟩,⟨⟨(R u1 Z795 1),Z3984,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R u46 Z2341 46),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3550,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4150,Z999,Z999⟩,Z1693,(R Z2588 u122 122)⟩,⟨⟨(R u27 Z480 27),Z3775,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1186 u56 56),(R u70 Z1935 70),(R u53 Z2712 53)⟩,⟨⟨(R u70 Z673 70),Z3913,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,(R (R Z2166 u110 110) u122 122),(R u121 Z2937 121)⟩,⟨⟨Z840,Z4010,Z840,Z840⟩,Z1533,(R u63 Z2390 63),Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z4041,Z886,Z886⟩,(R (R Z1586 u91 91) u127 127),Z2470⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3613,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1065 6),(R u43 Z1763 43),Z2632⟩,⟨⟨Z567,Z3833,Z567,Z567⟩,(R u57 Z1234 57),(R u71 Z1997 71),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z727 71),Z3944,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1475,Z2268,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3439,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z4082,Z925,Z925⟩,Z1624,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z417,Z3668,Z417,Z417⟩,(R u70 Z1102 70),(R u100 Z1838 100),Z2662⟩,⟨⟨Z607,Z3873,Z607,Z607⟩,Z1296,(R u120 Z2051 120),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z771,Z3966,Z771,Z771⟩,Z1492,(R Z2327 u110 110),Z3199⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3501,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u28 28),Z4120,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u1 Z1649 1),(R Z2563 u58 58)⟩,⟨⟨Z457,Z3733,Z457,Z457⟩,(R u71 Z1144 71),Z1883,(R u100 Z2687 100)⟩,⟨⟨(R u6 Z641 6),Z3898,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 Z2109 121),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z804 1),Z3990,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,(R u46 Z2346 46),(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3568,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4165,Z1003,Z1003⟩,(R Z1716 u36 36),(R Z2593 u122 122)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3783,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1194,(R u70 Z1947 70),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u7 Z688 7),Z3921,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1425 u91 91),(R u43 Z2183 43),(R u121 Z2941 121)⟩,⟨⟨Z854,Z4016,Z854,Z854⟩,(R u63 Z1538 63),(R u63 Z2396 63),Z3331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458692 ok2458692)
