import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2473764 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 68727060930661) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 14630469649) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 414377900465750036)) (node (node (lf 1695879) (lf 136904768684216) (lf 1695879) (lf 1695879)) (node (lf 1044936280432214152) (lf 12483067962) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 864796144030826654) (lf 122610245066907)) (node (node (lf 47832447049751) (lf 3162407) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446957) (lf 136354877866086) (lf 62126769446957) (lf 62126769446957)) (lf 116561924366468) (lf 6376054815)) (node (node (lf 981886983952621714) (lf 15033475168) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642841239) (lf 14832771277) (lf 486445941139210276))) (node (node (node (lf 1089541) (lf 1957999) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 98966247473176) (lf 12013887651) (lf 12013887651)) (lf 95509714830349899919622172) (lf 51682885648406)) (node (node (lf 1812111379) (lf 1153060608667254972) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 138551351017536) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171361) (lf 51133398294557)) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840787) (lf 963883583311200390) (lf 53332622934048)) (node (node (lf 10805813397) (lf 10200743943) (lf 10805813397) (lf 10805813397)) (lf 66524816023605) (lf 14966972619) (lf 131407143297191))) (node (node (node (lf 1368199) (lf 131407411994799) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 102266661453876) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971869) (lf 123709622509781)) (node (node (lf 1220629) (lf 3326211) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 128657088397396) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 119309428007063) (lf 3318163) (lf 119309428007063) (lf 119309428007063)) (lf 33538930286629) (lf 58829979639883) (lf 141302345474209)) (node (node (lf 14966595743) (lf 14630469639) (lf 14966595743) (lf 14966595743)) (lf 12416622745) (lf 1008921229322190992) (lf 66528037642313))) (node (node (node (lf 1679493) (lf 1859795) (lf 1679493) (lf 1679493)) (node (lf 12416508069) (lf 116560447045686) (lf 12416508069) (lf 12416508069)) (lf 34638576148511) (lf 52233044189259)) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 14630649946) (lf 4228243495) (lf 4228243495)) (lf 46734143692867) (lf 9298154428528259072156)) (node (node (lf 50031738707987) (lf 12080685108) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571348) (lf 1679437) (lf 7181459491)) (node (node (lf 87045020344130017658339344) (lf 10200743953) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559979) (lf 14295916739) (lf 129207851638955)))) (node (node (node (node (lf 548899) (lf 68727060930605) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 819217) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 117112149942421)) (node (node (lf 927837191354318982) (lf 8389492796) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 136351925076026) (lf 58827831894059) (lf 58827831894059)) (lf 35737953509409) (lf 8191345281055680184474)) (node (node (lf 118207768879251) (lf 3162411) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953460911) (lf 138554169589866) (lf 12953460911) (lf 12953460911)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 4093878299) (lf 15436128358) (lf 4093878299) (lf 4093878299)) (lf 855785096552530070) (lf 15906611405) (lf 495453140528414790))) (node (node (node (lf 565253) (lf 7584211047) (lf 565253) (lf 565253)) (node (lf 55528894275619) (lf 10201137176) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 119311441748167)) (node (node (lf 3422773267) (lf 141304224555201) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 15033172040) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 68725987057749)) (node (node (lf 31337759301653) (lf 3342661) (lf 31337759301653) (lf 31337759301653)) (lf 12148170899) (lf 44535120453701) (lf 123710025212121)) (node (node (lf 14832345237) (lf 12214255623) (lf 14832345237) (lf 14832345237)) (lf 12416639157) (lf 16040845519) (lf 1071984270166769830))) (node (node (node (lf 684626317392527492) (lf 131407076245678) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419427) (lf 117659824472116) (lf 11745419427) (lf 11745419427)) (lf 9298023808193998979228) (lf 123709622509721)) (node (node (lf 29139004497941) (lf 3227913) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 119861129461846) (lf 15906250925) (lf 15906250925)) (lf 6644392003) (lf 139103053766813)) (node (node (lf 119307280490633) (lf 3252619) (lf 119307280490633) (lf 119307280490633)) (lf 270246767524986900) (lf 120410416455883) (lf 9445746397716005126304)) (node (node (lf 12819095703) (lf 819207) (lf 12819095703) (lf 12819095703)) (lf 16711688377) (lf 5839167571) (lf 59930565173323))) (node (node (node (lf 918828892453732484) (lf 2039929) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15637880999) (lf 12214632502) (lf 15637880999) (lf 15637880999)) (lf 4228309039) (lf 423388948615282762)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (lf 55531042021443) (lf 53332690034767)) (node (node (lf 120407194837147) (lf 12483338298) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 7315497035) (lf 15772442819)) (node (node (lf 123705863954585) (lf 12214255633) (lf 123705863954585) (lf 123705863954585)) (lf 103916399583387) (lf 14430134419) (lf 1062978719843958954)))) (node (node (node (node (lf 1597573) (lf 110016824881924623630434348) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 15704342545) (lf 6644129827) (lf 6644129827)) (lf 35738221977645) (lf 121510330671253)) (node (node (lf 401425) (lf 141304224653533) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 117660629778496) (lf 96218878664867) (lf 96218878664867)) (lf 292768064398032928) (lf 999919527894007962)) (node (node (lf 100615985488019) (lf 3309867) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 56630687883331) (lf 1008928926708973774)) (node (node (lf 6241394717) (lf 1089648) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 5436465223) (lf 495452590436827174))) (node (node (node (lf 1613957) (lf 7584210991) (lf 1613957) (lf 1613957)) (node (lf 11611185315) (lf 123155503644696) (lf 11611185315) (lf 11611185315)) (lf 139100906021037) (lf 122609976631495)) (node (node (lf 12013707411) (lf 141303889002688) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 917576) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 68725718556749)) (node (node (lf 252215324504653832) (lf 3162443) (lf 252215324504653832) (lf 252215324504653832)) (lf 12550824099) (lf 468418346611163204) (lf 123710025179345)) (node (node (lf 2214846491) (lf 12885426183) (lf 2214846491) (lf 2214846491)) (lf 106115288719513) (lf 62127843434569) (lf 66527500755045))) (node (node (node (lf 630789) (lf 508967238281003056) (lf 630789) (lf 630789)) (node (lf 15503581351) (lf 126455917625396) (lf 15503581351) (lf 15503581351)) (lf 35738356244511) (lf 136903762026649)) (node (node (lf 83417800140907063963435012) (lf 3260685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 128657222615126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235326147) (lf 139103322218701)) (node (node (lf 7969822190145161576596) (lf 1089543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447603) (lf 129207314784459) (lf 6913040483)) (node (node (lf 1318945) (lf 15704342535) (lf 1318945) (lf 1318945)) (lf 33539064487979) (lf 6107619411) (lf 131407546245347))) (node (node (node (lf 385055) (lf 8121024568) (lf 385055) (lf 385055)) (node (lf 15637880997) (lf 136351656640566) (lf 15637880997) (lf 15637880997)) (lf 106115691405471) (lf 423388398255423514)) (node (node (lf 7822230220957885309060) (lf 3162395) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 138553498501216) (lf 12819226795) (lf 12819226795)) (lf 55531042086981) (lf 6510338135)) (node (node (lf 102815008776339) (lf 1089608) (lf 102815008776339) (lf 102815008776339)) (lf 279253966913945622) (lf 7315497029) (lf 59930162520101)) (node (node (lf 123708011454621) (lf 12885426193) (lf 123708011454621) (lf 123708011454621)) (lf 102816351084699) (lf 1744981) (lf 68727060930667)))) (node (node (node (node (lf 1335443) (lf 138554371817676) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 16643981329) (lf 15235063971) (lf 15235063971)) (lf 68723839311901) (lf 990909030104334484)) (node (node (lf 1450129) (lf 140754468831452) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 126456722931776) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 68725987057755)) (node (node (lf 6715326495144419672198) (lf 3244337) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 118211393151171) (lf 1004422578034032798)) (node (node (lf 10805813403) (lf 16912523388) (lf 10805813403) (lf 10805813403)) (lf 35737953558553) (lf 14027448519) (lf 131407277777063))) (node (node (node (lf 319495) (lf 7449960495) (lf 319495) (lf 319495)) (node (lf 810742502000967812) (lf 10201464856) (lf 810742502000967812) (lf 810742502000967812)) (lf 139101174472885) (lf 999917878962176150)) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 7315234853) (lf 119860995244116) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 123709890978005)) (node (node (lf 101715094462613) (lf 3342673) (lf 101715094462613) (lf 101715094462613)) (lf 31339638579237) (lf 468418346611146760) (lf 141302345490593)) (node (node (lf 6375596059) (lf 14227767303) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 62128917192781) (lf 66527500755017))) (node (node (node (lf 1417361) (lf 811091) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 138550545711156) (lf 127005875298467) (lf 127005875298467)) (lf 4362592311) (lf 1117012018962530456)) (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (lf 14161633475) (lf 9298167940976811344076)) (node (node (lf 1269787) (lf 1187973) (lf 1269787) (lf 1269787)) (lf 99517816152213) (lf 129207314768067) (lf 7181492323)) (node (node (lf 35736342732825) (lf 16643981319) (lf 35736342732825) (lf 35736342732825)) (lf 279256166205571098) (lf 6107586579) (lf 130307900334251))) (node (node (node (lf 1433745) (lf 136904835801273) (lf 1433745) (lf 1433745)) (node (lf 1044936280432230564) (lf 116560715481146) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 105015911309471) (lf 121510733439179)) (node (node (lf 30238650343447) (lf 3178789) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 16643981412) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 6376087639)) (node (node (lf 837756402579759250) (lf 14362386518) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091751) (lf 13758980293) (lf 486445941139456068)) (node (node (lf 8265006124671624773776) (lf 14227767313) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 846779546229620890) (lf 51132995510293) (lf 59930565189709))))) (node (node (node (node (node (lf 286727) (lf 62129722662989) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 14630920282) (lf 2885984291) (lf 2885984291)) (lf 35738222026781) (lf 50583239688212)) (node (node (lf 1433759) (lf 1153058409375531192) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (lf 860289795624386718) (lf 122610245001371)) (node (node (lf 84022336846697872777953286) (lf 3211559) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215908654132681342992) (lf 138553901154406) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1630279) (lf 123710025195735)) (node (node (lf 1286173) (lf 819205) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 15906513101) (lf 1892455))) (node (node (node (lf 73733) (lf 62129856929895) (lf 73733) (lf 73733)) (node (lf 15235113123) (lf 100065759117336) (lf 15235113123) (lf 15235113123)) (lf 106115557187765) (lf 47834259308566)) (node (node (lf 3422724115) (lf 7449862207) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 14227767368) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 68725718605901)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (lf 12282405043) (lf 1035941177349128326) (lf 436900847076114464)) (node (node (lf 12684894365) (lf 10201653272) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 16040714443) (lf 1071984270166999238))) (node (node (node (lf 1630343) (lf 131407344877774) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 105565196386356) (lf 56628540203047) (lf 56628540203047)) (lf 7084401006900703232156) (lf 136903762043093)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 14227996756) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 88520954912905) (lf 3309933) (lf 88520954912905) (lf 88520954912905)) (lf 33538930286613) (lf 58829979607107) (lf 9445746397716005191888)) (node (node (lf 10671579287) (lf 14630838362) (lf 10671579287) (lf 10671579287)) (lf 16711622837) (lf 123159329751184) (lf 16712016103))) (node (node (node (lf 1417373) (lf 1859763) (lf 1417373) (lf 1417373)) (node (lf 11208532105) (lf 117659958689846) (lf 11208532105) (lf 11208532105)) (lf 4228341815) (lf 51133398278219)) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 136354072559706) (lf 7449468967) (lf 7449468967)) (lf 55530236715075) (lf 9298167940976408625308)) (node (node (lf 10404224882845128286226) (lf 12214255621) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828761849185206420) (lf 5436448843) (lf 15772475619)) (node (node (lf 87046200935750735069642768) (lf 10201735192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559963) (lf 14295916691) (lf 1071986469458690250)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792429645) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422871587) (lf 1187940) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 121510599237829)) (node (node (lf 1187857) (lf 8389361724) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 138550948364346) (lf 58827831861283) (lf 58827831861283)) (lf 292768064666533936) (lf 999920078253867162)) (node (node (lf 100615985504407) (lf 3195179) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460909) (lf 16643981424) (lf 12953460909) (lf 12953460909)) (lf 56630151028807) (lf 123710025162911)) (node (node (lf 6241361947) (lf 15704342533) (lf 6241361947) (lf 6241361947)) (lf 828762948696850582) (lf 8707854109071898132676) (lf 495453140528414758))) (node (node (node (lf 1122437) (lf 62129856897103) (lf 1122437) (lf 1122437)) (node (lf 55528894341157) (lf 116558433779736) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 122610110881991)) (node (node (lf 5570256915) (lf 141303956119745) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 819272) (lf 3288703019) (lf 3288703019)) (lf 141300197630113) (lf 53332555767837)) (node (node (lf 18143619768329) (lf 3162439) (lf 18143619768329) (lf 18143619768329)) (lf 12550856883) (lf 57729259987013) (lf 123710025212113)) (node (node (lf 14832607389) (lf 12214919222) (lf 14832607389) (lf 14832607389)) (lf 101717107974297) (lf 8781650092566125297862) (lf 1071983720075411622))) (node (node (node (lf 237585) (lf 62129722499121) (lf 237585) (lf 237585)) (node (lf 12282290339) (lf 119858847760436) (lf 12282290339) (lf 12282290339)) (lf 1564735) (lf 136903762043033)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 123159664394326) (lf 12684992677) (lf 12684992677)) (lf 13356277955) (lf 123709890928845)) (node (node (lf 119309428007061) (lf 3187075) (lf 119309428007061) (lf 119309428007061)) (lf 252230719546621972) (lf 129206509478091) (lf 9445746397715736690848)) (node (node (lf 14966579351) (lf 1106020) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 6107603027) (lf 59930565173291))) (node (node (node (lf 253969) (lf 991336) (lf 253969) (lf 253969)) (node (lf 15637733513) (lf 126456051843126) (lf 15637733513) (lf 15637733513)) (lf 4228309023) (lf 423388948615282714)) (node (node (lf 7822122132367603810436) (lf 3162391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 128657893703776) (lf 12819243183) (lf 12819243183)) (lf 46734412161093) (lf 6510338139)) (node (node (lf 102814874558611) (lf 12885426181) (lf 102814874558611) (lf 102814874558611)) (lf 31339772698647) (lf 5436448837) (lf 15772442787)) (node (node (lf 123708011454623) (lf 12215001142) (lf 123708011454623) (lf 123708011454623)) (lf 105015911276715) (lf 14698569923) (lf 1071985919098699946)))) (node (node (node (node (lf 1204359) (lf 110016824868412175078228012) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 15704662122) (lf 11208532131) (lf 11208532131)) (lf 35738221977629) (lf 990910679573217476)) (node (node (lf 663569) (lf 141304224653501) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 119859653066816) (lf 102816082665643) (lf 102816082665643)) (lf 292766964886405152) (lf 1810525)) (node (node (lf 118208171532435) (lf 3326251) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 56630687948871) (lf 1008928926708973726)) (node (node (lf 4093878293) (lf 16643981317) (lf 4093878293) (lf 4093878293)) (lf 35737953558581) (lf 5302214727) (lf 128108608643271))) (node (node (node (lf 1105927) (lf 7449960551) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 10201366552) (lf 12148056227) (lf 12148056227)) (lf 139100906021021) (lf 122609976631447)) (node (node (lf 14161191059) (lf 3162371) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 16643981384) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595480224) (lf 68725718556701)) (node (node (lf 252219172996694024) (lf 3244363) (lf 252219172996694024) (lf 252219172996694024)) (lf 12550824083) (lf 360328107062231048) (lf 141302345490649)) (node (node (lf 2214846487) (lf 12886007872) (lf 2214846487) (lf 2214846487)) (lf 136902151184567) (lf 62128917192783) (lf 57731273498697))) (node (node (node (lf 630829) (lf 508967238280806448) (lf 630829) (lf 630829)) (node (lf 15503646887) (lf 128654940913716) (lf 15503646887) (lf 15503646887)) (lf 4362592315) (lf 136904298930329)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 14362214486) (lf 1433647) (lf 1433647)) (lf 13624729795) (lf 139103322218653)) (node (node (lf 7969822186296669536392) (lf 1106053) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973740181) (lf 120410416439491) (lf 7181475939)) (node (node (lf 35736342749209) (lf 15704580202) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487963) (lf 5839151171) (lf 131407546245323))) (node (node (node (lf 647199) (lf 141303956185305) (lf 647199) (lf 647199)) (node (lf 15637717129) (lf 138550679928886) (lf 15637717129) (lf 15637717129)) (lf 106115691372719) (lf 122610379350227)) (node (node (lf 1237015) (lf 3244315) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 15435874404) (lf 16040452267) (lf 16040452267)) (lf 97926090784102505085681668) (lf 53332690001951)) (node (node (lf 120407194820755) (lf 14227767301) (lf 120407194820755) (lf 120407194820755)) (lf 252231819058266134) (lf 7315628109) (lf 55531981545509)) (node (node (lf 123708011454617) (lf 12886089792) (lf 123708011454617) (lf 123708011454617)) (lf 855787295844221098) (lf 51132995625029) (lf 62129722712141)))) (node (node (node (node (lf 1597587) (lf 138554371817644) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 16644186232) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 990910679573102740)) (node (node (lf 1712273) (lf 140754468831420) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 128655746220096) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 53332555816989)) (node (node (lf 7895918115861830975622) (lf 3309873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 127007486173379) (lf 1843297)) (node (node (lf 10537361557) (lf 1187847) (lf 10537361557) (lf 10537361557)) (lf 66524816023607) (lf 14966989007) (lf 128108608413863))) (node (node (node (lf 581639) (lf 7449927759) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 139101174472877) (lf 972895731106496662)) (node (node (lf 12013756563) (lf 3227907) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 123159530176596) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 119307280507029) (lf 3342675) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834789) (lf 1663051) (lf 123709890961617)) (node (node (lf 10805829787) (lf 14228185172) (lf 10805829787) (lf 10805829787)) (lf 12953526453) (lf 62128917192777) (lf 66528037642341))) (node (node (node (lf 1679505) (lf 811059) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (lf 4362592303) (lf 1117015867454570648)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 14630551642) (lf 7449485359) (lf 7449485359)) (lf 15235375299) (lf 8265136760400524181660)) (node (node (lf 32437673631771) (lf 10200743941) (lf 32437673631771) (lf 32437673631771)) (lf 103916265447573) (lf 981897982156300482) (lf 6913024067)) (node (node (lf 53328528777241) (lf 16644104312) (lf 53328528777241) (lf 53328528777241)) (lf 270248416591036442) (lf 102157552558725185994768402) (lf 130307900137643))) (node (node (node (lf 1695889) (lf 140754200363224) (lf 1695889) (lf 1695889)) (node (lf 1044931881714614408) (lf 117660227125306) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 864796144299327662) (lf 121510733439131)) (node (node (lf 47830836387863) (lf 3195173) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 16912449636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 112163408068740) (lf 6376087631)) (node (node (lf 981871590655615122) (lf 14630469637) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 14832738507) (lf 486445941139456036)) (node (node (lf 8265006124671624741008) (lf 14228267092) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 855786745484361882) (lf 50583239802948) (lf 59930565189677))))) (node (node (node (node (node (lf 286739) (lf 62129722662957) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 15033171985) (lf 3422855203) (lf 3422855203)) (lf 68723839311931) (lf 121510599237843)) (node (node (lf 1695903) (lf 2072701) (lf 1695903) (lf 1695903)) (node (lf 32438747504683) (lf 128655343566906) (lf 32438747504683) (lf 32438747504683)) (lf 1581121) (lf 120410684874907)) (node (node (lf 84023517438318590189256710) (lf 3227943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702701) (lf 15704391786) (lf 11879702701) (lf 11879702701)) (lf 47833655337027) (lf 123710025195727)) (node (node (lf 2214830107) (lf 1089636) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 14832738501) (lf 57731273482279))) (node (node (node (lf 172037) (lf 7584211051) (lf 172037) (lf 172037)) (node (lf 8338730055520019054755) (lf 102264782405656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187757) (lf 51682885550102)) (node (node (lf 1812127763) (lf 141304224751841) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 14362001480) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 68725718605853)) (node (node (lf 18143619768341) (lf 3227973) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 1035945575395639430) (lf 53332622835744)) (node (node (lf 14832378013) (lf 12080021511) (lf 14832378013) (lf 14832378013)) (lf 66524816023577) (lf 14966972615) (lf 1071984270166999206))) (node (node (node (lf 1122313) (lf 131407344877742) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 12080185396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9298023808194401632412) (lf 119311441764505)) (node (node (lf 46730922074131) (lf 3178761) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 136353669906516) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 121510733455517)) (node (node (lf 101715631349909) (lf 3342701) (lf 101715631349909) (lf 101715631349909)) (lf 31339638464533) (lf 12175256455500821782594) (lf 8302034753247350751392)) (node (node (lf 12819095707) (lf 15033171975) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 123159329734800) (lf 16644907238))) (node (node (node (lf 1679517) (lf 1728691) (lf 1679517) (lf 1679517)) (node (lf 15637733541) (lf 119858981978166) (lf 15637733541) (lf 15637733541)) (lf 4228341807) (lf 51133398278171)) (node (node (lf 117110136316053) (lf 3195157) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 138553095848026) (lf 7449600047) (lf 7449600047)) (lf 46734412128323) (lf 1826911)) (node (node (lf 10404368998033204142098) (lf 12214902838) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 5167996997) (lf 15504007363)) (node (node (lf 106113677910173) (lf 12080021521) (lf 106113677910173) (lf 106113677910173)) (lf 103916399648939) (lf 14698602707) (lf 1071986469458690218)))) (node (node (node (node (lf 1204357) (lf 68726792429613) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 15435874321) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 121510599237781)) (node (node (lf 139273) (lf 68726725247036) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 12885491776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292768064666533920) (lf 999920078253801626)) (node (node (lf 118208171548823) (lf 3244331) (lf 118208171548823) (lf 118208171548823)) (node (lf 864788446912544912) (lf 16912449648) (lf 864788446912544912) (lf 864788446912544912)) (lf 56630687899719) (lf 122610245099727)) (node (node (lf 2214830101) (lf 15704563818) (lf 2214830101) (lf 2214830101)) (lf 855785096552431766) (lf 1695823) (lf 468430992672604198))) (node (node (node (lf 1220741) (lf 62129856897071) (lf 1220741) (lf 1220741)) (node (lf 10773132750418740527108) (lf 117657945423896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 103916399665309) (lf 122610110881943)) (node (node (lf 10134659219) (lf 141304157634784) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 15435874376) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 68725987057741)) (node (node (lf 31338296188949) (lf 3227975) (lf 31338296188949) (lf 31338296188949)) (lf 12282388643) (lf 57729796874311) (lf 141302345490653)) (node (node (lf 8117414157133615939732) (lf 12482723847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297269) (lf 1712209) (lf 1908841))) (node (node (node (lf 368657) (lf 62129454063665) (lf 368657) (lf 368657)) (node (lf 15503515811) (lf 123157382692916) (lf 15503515811) (lf 15503515811)) (lf 35738356244535) (lf 136904298930389)) (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 14362116182) (lf 15906218149) (lf 15906218149)) (lf 13624713411) (lf 139103322218709)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270245118056103956) (lf 120410282221763) (lf 9445746396616225063072)) (node (node (lf 14966841503) (lf 15435874311) (lf 14966841503) (lf 14966841503)) (lf 16711622809) (lf 5704933443) (lf 495455339820105802))) (node (node (node (lf 385041) (lf 8121024568) (lf 385041) (lf 385041)) (node (lf 11879620745) (lf 128655075131446) (lf 11879620745) (lf 11879620745)) (lf 106115691405495) (lf 423388948615217178)) (node (node (lf 7822230218758660702340) (lf 3211543) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 15033303136) (lf 16040468655) (lf 16040468655)) (lf 55530505183301) (lf 53332690034719)) (node (node (lf 120407060603027) (lf 12885991488) (lf 120407060603027) (lf 120407060603027)) (lf 30239992635415) (lf 6241787981) (lf 1053968771877191842)) (node (node (lf 106113677893785) (lf 12482723857) (lf 106113677893785) (lf 106113677893785)) (lf 105015911276699) (lf 14698569875) (lf 1941613)))) (node (node (node (node (lf 1335431) (lf 139104127639757) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 917521) (lf 11476967587) (lf 11476967587)) (lf 68723839311925) (lf 990910679573217428)) (node (node (lf 1187977) (lf 141304224522429) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 123158187999296) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421881) (lf 53332555817045)) (node (node (lf 118209782145171) (lf 3178801) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 98530627489893313900199942) (lf 1008928926708908190)) (node (node (lf 6241361941) (lf 16644087928) (lf 6241361941) (lf 6241361941)) (lf 31339772813337) (lf 7449862223) (lf 128108608643239))) (node (node (node (lf 73735) (lf 61030076833871) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 126454038577176) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 122609976533143)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 16912449608) (lf 7315267629) (lf 7315267629)) (lf 9445602264933327044768) (lf 105180088500219139439820828)) (node (node (lf 252219172996677640) (lf 3260747) (lf 252219172996677640) (lf 252219172996677640)) (lf 6863008549520194945170) (lf 468414498119122952) (lf 123710025179297)) (node (node (lf 2080595991) (lf 589831) (lf 2080595991) (lf 2080595991)) (lf 12416639129) (lf 53331750395977) (lf 66528037642343))) (node (node (node (lf 9887797121271134814212) (lf 508967238012370992) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 12080513076) (lf 100617059360931) (lf 100617059360931)) (lf 35738356211759) (lf 1117015867454570708)) (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 136353804124246) (lf 3288719403) (lf 3288719403)) (lf 14161600707) (lf 139103053717709)) (node (node (lf 7969822190145161576584) (lf 1187845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995749) (lf 129206509461699) (lf 6778806339)) (node (node (lf 53328528793625) (lf 917511) (lf 53328528793625) (lf 53328528793625)) (lf 279256166205636650) (lf 5839151123) (lf 131407546245291))) (node (node (node (lf 9961593105864873607174) (lf 141303956185273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15637815433) (lf 105565599039546) (lf 15637815433) (lf 15637815433)) (lf 106115691372703) (lf 122610379350219)) (node (node (lf 30238247673875) (lf 3277083) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 15704342628) (lf 12819226791) (lf 12819226791)) (lf 97926681079912863791333380) (lf 6510338127)) (node (node (lf 120409073901723) (lf 14228168788) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913847318) (lf 3984911095072614334532) (lf 57731139018789)) (node (node (lf 7084274890716363292816) (lf 589841) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844221082) (lf 51132995624981) (lf 62129722712109)))) (node (node (node (node (lf 1597603) (lf 130307833036972) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 16912449553) (lf 12013854883) (lf 12013854883)) (lf 68723570810909) (lf 1761367)) (node (node (lf 1204243) (lf 140754468700348) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 12885819456) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744817) (lf 51133398294605)) (node (node (lf 7896026202252887867526) (lf 3195197) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405331) (lf 127008023044291) (lf 53332690051105)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 16040730831) (lf 131407143526599))) (node (node (node (lf 1122439) (lf 7449927727) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 138548666662936) (lf 30239724199971) (lf 30239724199971)) (lf 139101174472861) (lf 999917878962077846)) (node (node (lf 14161240211) (lf 3260675) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 14227898452) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 119307817394327) (lf 3277149) (lf 119307817394327) (lf 119307817394327)) (lf 33538661834773) (lf 50033081294923) (lf 141302345474265)) (node (node (lf 10805829783) (lf 14362001415) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 101553901283135817486237712) (lf 62129454227529))) (node (node (node (lf 1286277) (lf 679987) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4362592287) (lf 1117015867454554264)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (lf 8338874188302428700867) (lf 9298167940976811344028)) (node (node (lf 50031738724379) (lf 10201636888) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 1053955576194228418) (lf 6913024035)) (node (node (lf 53330676293661) (lf 16912449543) (lf 53330676293661) (lf 53330676293661)) (lf 279255615845777434) (lf 14430150867) (lf 131407411962027))) (node (node (node (lf 1302663) (lf 140754200363192) (lf 1302663) (lf 1302663)) (node (lf 1044936279761125512) (lf 119859250413626) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 864796144299327646) (lf 121510733373595)) (node (node (lf 47832447000599) (lf 3227941) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (lf 116561454579844) (lf 6376087583)) (node (node (lf 981886983952629915) (lf 14630821978) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107859607) (lf 15906480331) (lf 468429893160960036)) (node (node (lf 8265006124671490523280) (lf 14362001425) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1548349) (lf 50583239802900) (lf 68726792478797))))) (node (node (node (node (node (lf 548883) (lf 68727060930637) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 15033573472) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 119311307530437)) (node (node (lf 1695919) (lf 8389492828) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 12483166266) (lf 58827831877675) (lf 58827831877675)) (lf 35738222010401) (lf 999920078253867210)) (node (node (lf 100615582834835) (lf 3309863) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783085) (lf 136355146301546) (lf 106114751783085) (lf 106114751783085)) (lf 56629748359235) (lf 123710025195679)) (node (node (lf 1946378261) (lf 15435874309) (lf 1946378261) (lf 1946378261)) (lf 855785096552530086) (lf 15906480325) (lf 61029808365607))) (node (node (node (lf 303109) (lf 62129856929839) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 423386199232135190)) (node (node (lf 5570224147) (lf 141304224751809) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 14630469704) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728433) (lf 53332555767885)) (node (node (lf 13745439023113) (lf 3293509) (lf 13745439023113) (lf 13745439023113)) (lf 12148170915) (lf 1035945575865442438) (lf 53332488618016)) (node (node (lf 12684861589) (lf 12080701492) (lf 12684861589) (lf 12684861589)) (lf 106115288719541) (lf 16040714439) (lf 1044962122311188646))) (node (node (node (lf 9739988966106397196292) (lf 131407344681134) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 116560312827956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9298010295745849426076) (lf 136904298930391)) (node (node (lf 46732801122323) (lf 3211529) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 138552693194836) (lf 12685025453) (lf 12685025453)) (lf 6644359235) (lf 139103053766861)) (node (node (lf 119307817394325) (lf 3285391) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986916) (lf 12175328513094859710530) (lf 9445746397716005191840)) (node (node (lf 14966579355) (lf 15033491552) (lf 14966579355) (lf 14966579355)) (lf 12953526425) (lf 1728595) (lf 1925227))) (node (node (node (lf 1679533) (lf 15168323762) (lf 1679533) (lf 1679533)) (node (lf 15637815463) (lf 123157516910646) (lf 15637815463) (lf 15637815463)) (lf 4228341791) (lf 50033349713947)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 15033204832) (lf 11879702699) (lf 11879702699)) (lf 55530505150531) (lf 53332690034775)) (node (node (lf 102815008792731) (lf 12482723845) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 6241755211) (lf 15504007331)) (node (node (lf 106113677910169) (lf 12080783412) (lf 106113677910169) (lf 106113677910169)) (lf 103916399648923) (lf 14430134467) (lf 1071986469458493610)))) (node (node (node (node (lf 1335429) (lf 110016382146554406048989228) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 15436226662) (lf 3422904355) (lf 3422904355)) (lf 68723570860061) (lf 119311307415701)) (node (node (lf 270353) (lf 68726725247036) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 116561118134336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 292768064666468384) (lf 990912328639266970)) (node (node (lf 118209782161559) (lf 3260715) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466419) (lf 138555109113976) (lf 1466419) (lf 1466419)) (lf 47834057990211) (lf 122610245099679)) (node (node (lf 4093911069) (lf 917509) (lf 4093911069) (lf 4093911069)) (lf 855784546461073558) (lf 5436465227) (lf 495453140528185382))) (node (node (node (lf 1351813) (lf 7584211023) (lf 1351813) (lf 1351813)) (node (lf 10773348923200854310916) (lf 119856968712216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139100906021045) (lf 119311441649815)) (node (node (lf 10403094675) (lf 141304157438144) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 15704342600) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545776) (lf 68725987057693)) (node (node (lf 252219172996694036) (lf 3342663) (lf 252219172996694036) (lf 252219172996694036)) (lf 12282388627) (lf 44535120453641) (lf 123710025212065)) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (lf 12953526455) (lf 53331750412361) (lf 62129454243941))) (node (node (node (lf 630801) (lf 508967238281003088) (lf 630801) (lf 630801)) (node (lf 12282355879) (lf 12080414772) (lf 12282355879) (lf 12282355879)) (lf 35738356244527) (lf 123709622493337)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 126458199326806) (lf 15906349229) (lf 15906349229)) (lf 14161584323) (lf 123709890928797)) (node (node (lf 7969714099905612644488) (lf 1105925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524872212) (lf 129206375243971) (lf 1859683)) (node (node (lf 8191210140627843104918) (lf 15436144742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 5704933395) (lf 495455339820105770))) (node (node (node (lf 647185) (lf 991288) (lf 647185) (lf 647185)) (node (lf 15637815461) (lf 12214730806) (lf 15637815461) (lf 15637815461)) (lf 106115691405487) (lf 414381199000682522)) (node (node (lf 7822230220957683957892) (lf 3277079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (lf 55531042054213) (lf 53332690001999)) (node (node (lf 120409073885339) (lf 589829) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913945638) (lf 6241755205) (lf 59930162520133)) (node (node (lf 123705863938201) (lf 12483436602) (lf 123705863938201) (lf 123705863938201)) (lf 105015911211163) (lf 8043744303020015894674) (lf 62129722712165)))) (node (node (node (node (lf 1597575) (lf 139104127639725) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 1187952) (lf 12013838499) (lf 12013838499)) (lf 68723839311917) (lf 972894631594852500)) (node (node (lf 1319057) (lf 139104127525053) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 12885721152) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744829) (lf 53332555817037)) (node (node (lf 118209782210711) (lf 3211569) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 98531217785703672605851654) (lf 1008928926440472734)) (node (node (lf 6241624093) (lf 16912449541) (lf 6241624093) (lf 6241624093)) (lf 66524279136309) (lf 14027448523) (lf 131407277777095))) (node (node (node (lf 188423) (lf 7449960527) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 128653061865496) (lf 12148121765) (lf 12148121765)) (lf 106115557138589) (lf 999917878962176198)) (node (node (lf 12013723795) (lf 3195139) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 117661971955796) (lf 4094009381) (lf 4094009381)) (lf 9445602263833815416992) (lf 105181121531399715726917660)) (node (node (lf 88520954929301) (lf 3342667) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 468418346611163144) (lf 141302345490641)) (node (node (lf 4228112411) (lf 1105992) (lf 4228112411) (lf 4228112411)) (lf 16711622839) (lf 62127843418185) (lf 62129454243913))) (node (node (node (lf 1286289) (lf 508966138500743216) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211743) (lf 1008925627905638552)) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 138552827412566) (lf 3288719399) (lf 3288719399)) (lf 15235342531) (lf 139103053717661)) (node (node (lf 7969822190145161560200) (lf 1089553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996995733) (lf 129207314800843) (lf 6778806307)) (node (node (lf 53330676293663) (lf 1106032) (lf 53330676293663) (lf 53330676293663)) (lf 279256166205636634) (lf 6107586627) (lf 130307900334283))) (node (node (node (lf 1302673) (lf 141303956054201) (lf 1302673) (lf 1302673)) (node (lf 828759099600830600) (lf 12482838586) (lf 828759099600830600) (lf 828759099600830600)) (lf 105015911309487) (lf 122610379350171)) (node (node (lf 47830433718291) (lf 3277089) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 917604) (lf 16040452263) (lf 16040452263)) (lf 97926681115943859833552900) (lf 6510338079)) (node (node (lf 120409073868947) (lf 14362001413) (lf 120409073868947) (lf 120409073868947)) (lf 279253416822489110) (lf 14027432139) (lf 59930162274341)) (node (node (lf 8264866511433774596240) (lf 1187912) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 46734814781461) (lf 68726792478821)))) (node (node (node (node (lf 873787397950718084) (lf 138554371571884) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235080355) (lf 16912621692) (lf 15235080355) (lf 15235080355)) (lf 95507501207548606221221916) (lf 51682885648454)) (node (node (lf 1543675923) (lf 139104060407996) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 136352327729216) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744801) (lf 68725718605909)) (node (node (lf 7896026205551489900678) (lf 3277117) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959840803) (lf 127008023109831) (lf 53332622934096)) (node (node (lf 14832345243) (lf 1187975) (lf 14832345243) (lf 14832345243)) (lf 35737953542169) (lf 13893198023) (lf 127008828350631))) (node (node (node (lf 1237127) (lf 131407411994831) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 100067638165556) (lf 56628003266595) (lf 56628003266595)) (lf 139100905971885) (lf 999917328870719638)) (node (node (lf 7748434236364146507923) (lf 3293443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 126458065109076) (lf 11611234469) (lf 11611234469)) (lf 5570601027) (lf 123709890977949)) (node (node (lf 119307280507017) (lf 3342685) (lf 119307280507017) (lf 119307280507017)) (lf 29140480991253) (lf 58829979623499) (lf 123709890961569)) (node (node (lf 12819112095) (lf 14362402902) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 114912791199888) (lf 66527500738633))) (node (node (node (lf 1417349) (lf 6577340466) (lf 1417349) (lf 1417349)) (node (lf 11879637157) (lf 12214403126) (lf 11879637157) (lf 11879637157)) (lf 34638576148527) (lf 1794139)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 128657491050586) (lf 4228243499) (lf 4228243499)) (lf 1613893) (lf 9298167940976811278492)) (node (node (lf 50031738740763) (lf 12080021509) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571364) (lf 1053962173398221003) (lf 7181459523)) (node (node (lf 53330676293657) (lf 16912539772) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559987) (lf 14698586323) (lf 131407411765419))) (node (node (node (lf 1433735) (lf 140754200232120) (lf 1433735) (lf 1433735)) (node (lf 1044936280432230536) (lf 123157785346106) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 864796144299262110) (lf 122610245066955)) (node (node (lf 47832446984211) (lf 3309861) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446959) (lf 15435956326) (lf 62126769446959) (lf 62126769446959)) (lf 954875284410613892) (lf 6376054863)) (node (node (lf 981886983818403986) (lf 15033171973) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642841255) (lf 14027432133) (lf 486444291670442020)) (node (node (lf 1335331) (lf 14362484822) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 46734747664404) (lf 68726792478765))))))
set_option maxRecDepth 524288 in
private def p2473764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30425e0c963178221dc61181df12d6229c61c8c1f132d2f064b18c2303be25ac45383b3132e30e44b38be912be2f044404be9804e2e6a5ebc8630fc92f061d98be1173a0c8c24b826506bd2e962f28c2a826b25dc0798135174a2f044b5839110fa1eb45ff8bd697830e441cc8963178221f44c387ad178e260a5d2cba50c8e190c4bf897317d230544b54be9805200945f44c15974a191c4bf896f0732258c5e08987131e304e01480230b761edc29c4ba5805200945d2896b1156229c4bf899718520e445d8c0290046177431d8c2711012e964aa894f00420e641cf896312be301c5ce824f04962cc431d86390b4a0734044413592ee04d45d88ba497e30d2c5dcc85d0bfd2ec6323897f0c8625cc5f8896b005200943018027004a1a4c3548997113a0ff421c8c14974b04d45d2896b185a257c5d9896306222ec25d2c0f312ee04d45dc887b0f5a177431d85030052008c5d24beb8996148a09ac97701e600a4012813518a2191c321887712fe25cc5f5844b08a611644b38c1312c531464bb80f300520094628896b1156229c4bf89971852263c455897f0052008c2ee863b0a0625bc2dd853298a304d422580f308a611644b3896317eb0cac5dbc3b7071104d64bb80f30052009409a896b1156229c4bf8997131e2edc3218c28976f00a4012896f185216ec01480230bba18ec2818532826b25dc0128023176e191c09a897e976f25dc0798bb7177325cc5f88bb912fd2fc60128023026b077c09a4bcb875a22025dcc029004a2fd25dbc97701e6253c01280230bba2e4431d85030b4a25bc09a81df12fe1cb430984cb0a462f2c4b18bf1176e2ee44b34bcb8052008c29a87ad1795313e0bb83fa989b10e444e4bf192aa253c010825b04b22fc40444c4b85ea11fa624c7ed1111310e205834c98833104621896a988f20a4622c7510f11310e1c88ba990fa1eb4014802317fe2ea44c34c41872200a4011839f12be2e74129887d130e1eb45d44c3f8c9a30f6606897298771d4441487af0f1530e62368c12986f094c3d24c3584a6261c43587b912dd30ce17a808898631a643904c2f875a21fa616c3bf10fd2fd62ff8bf50b8e25ec615c7030c712ec60138025176221fa614cbe712e5309e3d6850317491e46419879091e3252c4784c2587fa1232611c025004604d2610c32b08520fd260fc967131e009c5cd895f173a009c12989871306200460ec7af172d306e2ac868e98331c142ab868c982f10bc1fa4c15869e257a609c32b0711302e01380251815304660689730c9a22043d68253130e260c4b7850d181f1d443c64c0d805200946044c0b882a0d3a604c5c90bfd301e19183ad07113016202888a98071c342ab8690980313e43094bff8f862ff61e4887c97f7191c5fcc8ab10f52fce321888097830edc5e04bb9879e009c012848503be25fc5dc8647129e00841918b9d075a0e2412d825917e52fde321887e9783094c3e1838b178214745964bf5805200945d14bb99772257a5f9c47f17e32cc4385863897df0efc43e4bed8bba18ea5f5c96b17d3229c4cb8be78d52180a5f2c31106952f8e372863897c30c8c1d3838897bf1c3c31f4bdd887601a25edc32307520e2a5ecc7c317af260c5e3898697ab229c43f4bd3914a21fa5e8c5bb0a712f3e5da895e979b0f0c4404bcb83be25fc323888110f60f0c452895f132e10545c74bc98eb220cc3c44bc78ea200a4013877c978b1a644454bc38a161e225e0c94f00422efe197832d003d24164a48904977b229c5ddc3b310f92ee6189834a976f0cac1c78955129e11e423b8088976b009c012834a97670ecc43f4bb1877e0d2c4af4baf8a26187c2ca8788975b140c30f492d929224b25d5c75910bd2ea64b7850d0a692e9e1d38b9e974b14d44b74ba38b9617fa5d0c5cb12e52e7e21c84b6973b0c8c1d6838a921f23d44a3890e97370c4c2058346973313bc3be4b978ea21dea5cac1ab0dbe15ec2c487e89727172c42f4b738af62dca5c8c5dd0c8618e25c7c311069212340928370971b0b541464b8b9262252c4914b7d8b4e2df25c4c2a30fd52e1e3a987ef0f9d2e161268b838f861e9a5c0c7530fee1f325bfc7f716792df617c808896f71d9c00f4b7990462ba25bbc57d0d1d2dd63108a3101fa299a5b9c57d11312dc643283e70d152dbe14983f696db040407f8b6896d728c40668a4c96d309041218b37966e002a5b3c0c10bf92d961fa81cd0d152d8e0bb868a96c303f41b84b5f8ec6219a5a3c00b04562d1a5aec6c700d12d6e2198b4296b30cc4199801e96af1f943f582cf0afa01a25aac8d916a7015445cc8b911992d46411878a916722cc0054b4f8ed215643f44b4d8ed21dac00f4b4b819e2d260058b4780aa22cc4a588ca968b1eec3bd4b43902e20540344b41864a108c1fa4b2d90c62cb259fc801167b10544444b3b89de2aa259cc55309b92cde03a88b7129a236259ac8d900e92cce26884cd0fc52cc62f385e9003d2cbe087863a965b094c3d34b2b8f7621b2594c0df0c2d2c9e1198362964b039430b4b2394de2c861cd886e963f1ed44354b1d8742297258dc0e701ca01a44f189eb073227ca58ccb1714ba0e8451f4b17872e0e6c5214b15962a2be458087af16152c5658a8af30f6a2bda58ac7b10f762bfa589c179001a01a2588c02d015e066c0bc807700d1) (q (ReplayFast.packedGroup 6 0x35c26b9c5d10c4135c634989f71a4e285a663c463198d35be3dc8a0e9adb01dc4cf80e501be04626b5c7f1110d35a600d81771999359e07983709acb21942ac8b4f07e21a426a8c097012a0f143288d509ac7089c3bd4d618ba233fa6afc3e50fd135764008a169ab701dc4cf8139015a04626abc6931aad35662dd8829109d355e50f88871a92285a6aac8490fc5354e19283f49aa303940ab4b9f973e285a6a7c099012e344425b4d4b8fda221a5cfcb9f143e1a4c6a54d4d8816222a6a5c8871a9320045054d4788da27ba6a2c097012a043c6a1c3b902a92e7e5cf807b00ee1b0c36687149a83208c69fc7590f11307e60f89e29a7b0c441a34d3b82b219aa67bc50319ed34e606f83649a6f025c04a839107360e944f589e3021e19140aa4d359a32219a5cfcb9f142d34ce3ee83fa9a63192c5f84ca590d632945054b9f973e281c37286931a5934be3f687789a5b349c4fb4d2b83be1c82694c0cd0695349e2dd871e973f27ec34987290e5a2e7c50d887f0786279c50583cd13c627dc692c0cd1a4713bc3014d1f8622217a684ccfd141530fe2778780973f27ec68487031406172c5cf89e70e5230fc4f98d1f18f627aa68fc6931a3e31d44f14d1f812e025408783b102a92e7e684872d0e52347c69189eb10de026404b839107362e7c4f94d23812e02545d389f3194e307c4f1810f02a9348602b8959021e04540754ba78132025c5d34d1f9a12016c02b86e30e061b82684c07b00ee1c5c3948d089a3b172467e4d198032006c3b64d0d8b9231c25bdc99f12b21d945bd4d0993f627fc6868a1b1a121a4c68c89e310d621bc3d68cdb141e346e3d88a0a9a33025c04a814f1a2f030466e4d0d80f601dc686872d0e2d3436686887e9a2b33fc4f54d1187fa222a686cd0913fe27ec3728693012e0254686872d1a22278c0a780c113f633744ff4d119a2231dc4f34d138a1a27da688c5c9185e0f144f58d0f99fe278a686c07b00ee1c5a685c5c90dca1882684c9fb0dca03cc683c9ff1a0b17243104d03818203341b089e69a0302f40bd4cff81fa188267ec4ef0bf533ee3fb877a99f317242fd4cf790421e2267ac099012a33ce1db8c6099e317b40bc4cef94261dd43a98cee99db1d4c6764cef942e33b63f7877a99d70edc1c54ce98b92339e27785fe99cb286c4fb8ce38f7e21aa670c3c310f9337e378871e99bb17242fe48cb80aa151449888ca99b7026404a8391073a31e266cc2590f55335e6528a1a99ab1a542fe4cd38d7a2272668c5cb0bf9333e0ef8c10999b15743484ccb8b921aa42fe4cc9909e16ec4fb4cc786320dc2662c3ad06460d7a661c5bb10ad1ec63d8886a99831eb44354cbf89da1de265ec5d3116532ee07e8cb9889a0dc265bc6a9110d32d60ef8cb388a61232658c6ab195f17342e78b488ff31d4c3fc84f10ef132b63fb888899230c6442f4775844e026404a8c91141e1dd450d87c304f60a0411d825307220f241e189eb13e6279c1888ca09957190c4fb84ef13f532a63de89f6994311641b74775844e284c04c80950eea32841408ca7872221ba652c7bf13ed328e3a987ef0f761de2650c7530f5a1de43f78a16993f325413b4c9d83b2032409748b7929a22da64dc5bb193320944274b5596aa01d264bc5030c451dd63ba886a992b0e444384c9381fa0dca648ca130ea6285c3f788230f5e1de464587af13ee13bc4fd864d140e323e2dd884e991b0c441b84c8b90d6286a644c0c90691321e3d989f6981303346044c8590661e2a641c1df0e4932061ff848c98ff094c1c74c7d9196015263dc39710dd31e613f825313d531de2e48c75819a17f2639c317116522d63de8778916722d44594c718a1a187a637c415111531b6066834898d713bc3bc4c038bca300a634c287051619ac334815d02c2150c29f8b489263252c4984c67899a15e427f4c658bbe1a2a631c0b702313186129827e97bb10f45ee4c5f875e0e1a62ecae70c8e2b3262dcaa90c8e2a9262cc58509fd315e04b809b13fe281c323874a98ab2b343d78ace98a710f444e4c519132226c21d8b5c9887179434886870c7e02d4364817896bb1b245ae4c4188720d825f6c64517d930fe1d0886e987b08dc61ac30b050130ae125838a985309641c54c278e7205525f8c3c510fd2f963b187a297b308ec1c54bc18c9622025d8c99317620e445e0813512b622043258c2912ed2ec64c98bb1026a256c6148be517b12ec64c98c2712be04d44ad80f312ee192c5f28bb112e600a4013802517e12f9609a895b184e257c013802507722f944b14c27984e2f0409a895b078a2204614c6511879309e4bb813512b60f143258bd8923b253448e48e18a1a1e2209ac13513262384611c3a310dd238609a899311c2258c611896b01e6257c19183a7186a0e2a611c1351326307e1d2886e96632cc44334c0b861212b25d4c32508460d7a470c13513260e7443748c380ea230c470413581e604d407e89631752302c6204c1588160f5a605c391004e0094605895f073e25ac4538c39132e259c1898c42982316ec3924c0b973a094c4c38029004625bc28685350f66260a5ecc88117831eb45ec4ba9826a03f44b180f31782302c608896b07662ea2608cc2303be30fc4bf4c0b92c62fa61db887e9783258c5e0897f115622944b589971816257c5ce83ad0476) (ReplayFast.packedGroup 6 0x2cc656189fb12ea2a8c5988e35079238dc5638abd1c722aec71ec64710fd38ee3bc8529188d38e62dd8e2e9c6f10a444d889d095e12c41648589034a01a271acb311546229c4558ac3158e2aec2dd8e309c67200455e4e31957a38be400884e966320844dd8975158620a44128abf15821f0c3b187a30f4a14741268b59166138b63a88abc923712ec48d4927918e22de45b800a9237214442783030ad6246c2798941124d22e618180551172245a5ebcbd707e538ae02a84f3119e24964a4892485b30b6416b836e9c530a841f94e2781820d22712c85d19fd388e3f68801158e3886214889a9c3f1fbc5604e1d815e066c0774e1b842a08e2704cb591c12007a70cc699110d385e07e8a2a9c2b08ec13c4e13857e0fca708c821104a2f945604e0f872e21b2706c2410eba1e2a705c2a307e5382605783f48f6b0ccc3da4e078dca18da702c5e510cd380e0dd819903ed38064358ac49bff14345514dfd87fa22226fdc801111137e61d7832b070e094c55f8aa31bf21edc5614df9875e0cac1c3823b04a62afc55e8df3158537de2aa84dc9beb174455c481b87f60fcc0ce8b5690332064033881a9a6b02f469a492b929624aa6f9c75110521e2a6f8c253070d37be18c846307ad37b612c838e9bd70194031881c9bd3177c361889d18ca379e34382cf033a2dcc034447d839207345c8447b88fa020c23d47b98f7221aa6f2c0fd0c45378e42d87889a030cac43383f307f211e46804de188f22df26efc6d70daa01a26eec6d10da601a26edc4a3092e0e1a6ecc06500ce110a6ebc1cd08fd37562dd88230f6e1fc44274dd386c60d7c0d380ea9ba311d408583889b9f2a142028a9a9b9b1d446354c33808230ca6e5c02d0062185a6e4c5cb19f9371e189831114b537162ee86430c29370e0e4863e9b831a2c34684d90ab936fe3a8875315f936ee0ce868e91af252c46b4da9899a15726d3c02d006218626d1c313068d36863d78dba9ae31fdc4434c87990e283a6abc23b0f1934b63d787789a1317246844d218cf2219a5a6cccd140e1dd43498b4c999b27dc3ba852b0d7227ec2e486931a11310e1f88866977f1a4c4434b4d942e1bc46964b118de234aa3bac52b173e01dc4ac899f13fe17946528a1b1aae2c443258bbf0c7e2d344338c6318861dd46d08a0e8eeb14ac6ab89ff194a286c588864b0bca2d34433899f173e2efc31f807718c625646218a130eb21dd25bdc8230f992d364ff8b9f194a286c2958bbf162233345cf852b13fe17946ab8ca514362efc31f8b7b141e218c3a780f3162227dc32589e30d8627ec4ac899f169a04540568a0b13d61ecc6d48b99044e34844f38311072a0dc2690c9ff194a286c2958b110c96278c6ab86bd140e0d941b183fd08720e444f98d0383be1232666c5e50c7e2dec507874f0eeb27dc5058cab0f661dd43be4b7b80f6016c5bd87631b5d2efe29589ff1aae329450d8503162227dc35e8a07142e16ec5058cab0f7a14c2588c52b13fe17945cf8ca5143618dc281863912b2267c5888115177e219c3a78b4d14262dec6668a0f10f620cc3d68788999b27fc5cf8ca5143614ac2f28639162204546ab8637177e219c35e8a070d8627ec6a289e31a4203cc44a88a713e6077c666837b06c2340c4f3839f025d2efe6d18dc1177d333603b805712b2267c03d805b10c6369c66683f302f12c465cf852b13fe329450d8d570bca18dc28186390d86025c04a807900ee016402b8959133e016c4f58db913e6120422c8dbf112a285c6b888810f5a2c44433874f0f2636ac3c48a0e962302dc631815701de0c941938b11003e370626986909ae327ac079839106e227ac188831913ce27bc1e28d709b7f2e7c29589ff0bca329450d8d570d8627ec31b85030d7a281c43d87ad142e27dc5058dbd8b7636ee27785309b73229c6dbc3c910fd333666688669b6b1f843484ccd969a135c6664db3915e21fa6d3c07900b225644cf8da69b63037c1b04daf803602d46664dad8fc20fea6d5c829104a283c3b18a129b53218c295807900b225644cf844b08c611644f789f308520fd41f981771b4f088c5a682a69b4b02ec0bc4bbf92b2267c5df4da380ee015c195832f02f1310e2f2863f022a0cac1968c430ab2007a6d0c07900f6219c1c18d9f908e1eaa6cec01b0a3a046431f4d9b8646219a6ccc7511b2f20046354d958656219a6c0c3c7095935c603b899f0232318c3dac0b507e91b860ef87268a572e7c04d809700ae016c2958d710db61b843a58d811152285c50d87b513e5364e6528a1a9b230cd44334d8f879212da6c6c3111b1717446c4c75110bd361e3d78c469ae3355c3668d709b0b1eec4354c799002221a3dac099012a21ac43787ad0f6a0e441cd8c79141d360e3758d269b0322943a54d7f8f6e23826bec50d0b7614c26bdc32510cd35e63e0886a98af0ca44334ba78bba18da295cb9f00ae016c6b8871b0e7a14ac4ff8c570c82192450d86e113c62e9c437452b9ae2280c34985d10a56286c32689fb1aef34244fb45ef803200742f7452b94061be42954d758ea61dea6a7c37116da0dba46dc8db00e914ae4378d7114061a4c6a786cd13f627dc2e885fb0c3e14ac4354ba7874a0e741d189f313d62e9c4f34d4f872235c439e805700b61a4c50f86e10c9e353c4f183a513e535c65018a070dd6))) (q (q (ReplayFast.packedGroup 6 0x5e273fcdbf1cfb1fdc3bc4e7b929e250473cc7530ef1397e72f8b050fee2bda73bc7110b521c5404181cb10921e5c31d4e758b522124739c0830e2d39c6017802d06c539be3b58713864e219a388c713010a1c42736c08100fa1c5a735c5e11cd31da44334e678396046a732c1cb0241398e3b287a296f32de45754e61864e219c10c835e9cbf1fc44008af49cbb2b9c34c8ada9cb728bc07e8a649cb31da43b5801e9ca7394436f86129ca3185c0d486129c370ca42f18866938f2e7c36089c69b3b04541c44c21899a13e44e549df9a9a221c4008a4e93b70cd401f80410719275e032817893a700bc0168366939f010c02087aa93971f8c4d9881e938f19d436289b300d1270e2ef85590aa219d44dfc4fb0c2526ee2ac84dc93671f8c16187ea935f0c4472949ab8bce367200fc991003d269e4bc89b2934725d44d7499f92da26aa4cec965134d26664cc89a2931b26044cf497d932a26724a7c98d129d25364b8894c929725844a5494992ba25224a3c989128d25064c28940927725a449d493592fa24d24dbc46d184102264ac808892432564490491392ae244a01ec02b007900ce4a88032921700844854953805e386a173c2e71ca101260158048808f023401a80468113254c0444017802e022200ac0150111004e0098088803f275c00f49b3937e007a4d7c9bb003d26ae4d9801e934f26ac00f49a393be007a4cfc9c7003d26764ed801e929f274c00f494d936e007a4a5c9a7003d25264d1801e928f273c00f49419396007a49dc9af003d24d64e1801e9243267c00f4913933a007a03fc07f003d01f603e801e8087010c00f40418082007a01ec03d003d00ce019801e9217253c00f40818102007a01fc03f003d015649080548017248400549099242244a03ac94100e922fe4a088be91a3251c46848c1928e230245ec947117924064a389349177252445d48fd929223f2473c94911cd23264a488c891f7253448548eb929a23ea472c94d11c9237e4a5890891bb252c48048d5929623aa2edc93b0bb501d646f807491a3237403a405591aa0152467c8cf00a9230646880548017230400548bf917e002a45ec8bd001522ee45d800a97131dac5c44e578ea62e4a5c7c395171d37b63d98dcc96db00dc5b64b6980722da269ac0bb1a6936be2f68dae9b331edc6cc4d9d802e36726b4c5ed1ad12c6e0168b1a993b0e7c64e47918eb21e426f0c0431bc137461968dec87630ec46e84c17864a305a082c0370209078604781e083c7023c0f140d3804a034a181c091060508b6013822c845f009c1174103806e040a123c039048d091601c82448a2b00ec28a45178076145a27ac02909e913ce01484f2970b1d9c5c240478046011a2dec0930b79034601280d09c370afc70d4e21914e388272ac3bf1751394604c8e509a8b192c6a24beb80862faa67ac7c319e931660188c5898c700fc63145c38136170a290c0430a41149602185248a4f010c29345238086148a27ec03109f9171604d85c48b83026c2e045bf813616fa074c02d01d103b601680ec81d700b407540ef805a03ba0fac09703e907ee04b81fa83fb025c0fe4049807a01225c6c2ab171907de04b81f696fb010c5be4119807e046208dc03f0235047e01f811e823b00fc08e4121807e0482078c02d01e10c3604c830c83f3025c0fc425d8082097227fc03109fd13ee01884fa8a0300c42804239805e08e2701c0971c0538760168e1c9b5315e46d44c678062319a64bc37506e208ec42e8c970f51394e42d831b045a1dea728c2bd0619393e1958df09c9b077c1cf848c9c9706ac3718e2380ce1122708c5570d0d23666938aa2817b02f446c8aa317fe2af46718ac49be7147c3d548d9957e2b0c55180bd157a388c3a887af105237ca05ec0bd157a2b1443588d91545246e2ab8763107e1f8a05ec8ab157602f456188a7158e246c3e189bb13f611bc2388089157a200455187bd0b76213c5618821104a384456085030b3e147c2d28763156e1fac3f186f107de0a6c40f861f0b1217443468ab89237246c55e4e3b8aae16aa48dcabf12361ec45624df39c76213a48dcabf017a11b4530848513f225cc45388ab15862b1c55d891b1579311e1ca8b60923720a43d78df30ea220045cb8c470486213c3bc8889056e16ec48d4e4989961e9a723c6f10e4923663de8ac2919b1f6c3474837833212c2172ce39106e01d446c894d119a391c17240bd817a2b0a723c7ff0ffa015205ec0bd15461ef455e4e45838e0fd2721cb431135390614d83f291af235c03a4e3f85860a9a69fc50d1a7d13de29b8539097613da71cc6af083a222a172c889110e107420d86ad00a90b8e17282e306dd38de0ca834891a701544a088d29c631be42e8861e9c1321643bc40bd817a38026fcc7f111112cc634c8ab8817b0f2405e887d16622adc55187c3157a2afc5618b598a1a311a05ecaa3114e22ac5618ac7157616ec7188b31156e2a8c5618df914c20f244dd8975104220a44128abf15821f0c3b187a30f4a140c11d8251049a38245238e3514562d6405e4e35862203f41ca837296b322ac55d86f113f625d42138b5707ca219c2e3861e817b1d8c4558abb158616ec4dd89fb12ea02f43b1851b09a602243f181e70fda12b417e8856817b2d6400f83f5017a219a704c423064a0d8443384d51c11) (ReplayFast.packedGroup 6 0x40e604b809b0e9540de6c38abe9f4300ec01b86229273015449c4409862610247d050358ea640ce3f78778a06315442df502f819a17fa816c50d0f12216430f502ba04e40a463e86ad100e221a814c6af081e222a7efc32d1fbd3ff62dd8d270b6a1c943578ffca04f1034812c8091111408e3099021899a407e2bc84faa03b3f6c30c501b8a1a14c280cc8c9119d405e2dc8571109d40562e585faa02714148035011813e0412807c6450c2940362ef86c30c293eb61088faca01729bc51c8ae11f3e2b4a7d4cfa9157140262ee85df1d6120ee41d8bc2a00f174c30f4ea181263a827cec3ff0626172430f8fa51a0a217c26381b5042222dc45d88ed11e6040c1c98f9ca00b08ec61d500381e63412800ca8f15261bac34a8fff9a4e2a326a1c10f0c96350a7fec1d516a93fee6e28fdb18c93f967f286869ff31d3c3c54ff78bda0cbc4334feb8d363faa7facb070ea62be27f9c5bb1a4e06443924ff188c62d823f9c5b70fe6213a7f7c32d1fdb1dac4334feb82ba19aa7f4cfdb0d1d3f9e38b8fe5838e1a3a0f0c1e111a223da7f1c7250ada1c827f0c25b0f553f7e12a83869fbb2b445f28ace9fb7066c05780e89fb3066c30c4edd807600d476e89b49c6f0c4c2048e369faf3a843924fd587fe0f5a644c313081232227e9c65d0c713f46049808f0e4d3f3e2068889055e0f527e6cfbf1bdd3f2e2d785090a6d3f262298fc7880a340a7e2c9e70026005c00a894a96631aa45984fc38bba185a7e0c6991a993efe0da80a502c93ef649e818b07ad24f635a88c112793eee00a897c9dbf3b7c06945b58d5a16d27d9c6451f653ee604f85d50c413ede4198b009f6b16bc3924fb3821e0e245f6838d065a0cbc30984cb00813ec60608dc49f5f190c3288a2c9f5b1f2c1474fab804a008c09a81309f5329845158f9f156d3e9e08781529f4b175405286209f4723d40b24fa1819e0d327cfc5e50c963c9a7cec3131ea60d2406381648dff1bfc3104f9b8a123e6637f861e9f2f1aa46a64f498d86226444e85df1e92379a7cac7630f553e4e52a882914a13e46529882514a93e3e3ab8755116d3e363788d049f172bb44128aea9f13114c7bd4f878b9a173c45b4f858de23e0e2e48cfe9f03074417e84b69eff086c1524be381e62f8a7becc53168631427bdc3ff1c993de62f28f7704b218fc3868f4e9eef096428f8f4e9eeb130442f4f738b9e031c2fe44e58b9a13942fd4f718d2633727b7c9eb13c635144ff4f6d90522a62487c165121e0a3a7b5caf7104a2bd27b4c5c90c3e00ec7624f679536209454e4f658ea62b42629c6c918a53d8e44d889907fa10ec5a6834916ba03347b0c9791d9e25727afcedb1d7e1c827aec5cd1eb71d7c42f4f598ed60a643f24f5787fe075c2464f558b92217a7a9c31308123d4606783489e9f005c00980409e9b200c2dc884e9e9310f45ee8b730b0e1a3c7a486189e972c344148b029bcf227444c8de70d1537a62d08da89b771b0c44e8899059e177c6d38de91b76069c0348b730d1e3d260578e809b770b3c2ef86c31b4e18642c384fb00d213346dd4f47948a349c52a4eb58d3a3ad27a2cae910522bb27a1c6950b9631d27a0c6ab0d4e2d4a79fc34b0bef21642fb877c9e7b180c79c84eb18f93cee3498d269e7317342e788b29e6f1a9c2da4ecf8c963b3a79acd2714713cce2e5869519f93cc62ec88ba90232044797c0551289326e3f78c9a9e5b190c43d4f2b941a27345aa4f298bba1914793c10f0c713c963af8f238bae217a790c3ff06913c7e32286129e3b1a5c2da4f1b874221b22dac5b50e3d3c6608783889e2f21ac5804f1590d62c1a789c5d90bae057c59b4f11960a16ec5574f0f926231f2762c5c91d8a217a786c86b15dd3c2e4358ae29e132b4c783cd2715493c1645e88ee9e07172430f4f0195d23bfe6388aa899ab033466a4efd8d2a349a77dcc7115693be66388a449def0f2c4414ef587260d22779c5a70a413bc667f8a6e9ddf2abc4b889f71dad3bb62e8885e9dd7265450d8ed7160d3ba606988bd11d13b9e3288ee5877221fa771c16116913b863288ece9dbf239c4674edd8b7614da76dc093011e1c9276cc75310bd3b5e76386d70daa2d0c5ee889a9dab19ac75e86689407280c00b8013002a24d2762c61f1d8a1c7a769c4f5001624a2762c4c70b2217f42fd80c70a5215ac7624ed18626217a766cc0d0b923b32767c3cb10fd3b3634a86690b263aea75ec61f0c423af40da885f02c60c54765c8bb11e53b260d980a5030a058a75ec7510eae3af2763c899113a10f45a14ec589ea248c49588b30eba145a761c5290e3d3b0632b887e9d771d5c3aa8751007617ec66e84ef018e3aea75fc1e1118223da75ec03b0b263aee28b892f801624ba75cc5fb09de2a9275bc6a71d6b13c42fd4eb395762ae43738ab69d633abc56c86f915953abe37586f115913ab618c836e9d570a543f34ea98c2e132c31d4ea795de1a645714ea59d12135c31d4ea3889a1014245481b8546206a750c5b90b662d5274fc97d133e2c844ce4e9d81ce10dc1b04e9b81fa189274cca6d0fee29a274bc1c702f53a560e081f69d270bcc17b82249d23095c3d54e8f810e1684746c7eb13660a92745c5a50b421372744c043007e18ea743c59b0b853a160ef8722990b1d646424e8388a6118c52e4e81838e)) (q (ReplayFast.packedGroup 6 0xd4485f8975001a003c0088b13133243944528981019a229c4b681df003e0e7c4b885bb10ca04bc5f18724a1cf007c4c287bd129943961a890e510f6191c4c08011001a003c325894910fa42fc4ba8985019a2c4c4cc897109de0f244b683b712ca180c349889d07fa116472650e5930a25c41a890bf12ea13bc3d6800d001e004458989990f86251c3a890e3129203343bc87ed11321a4c30150e38c9643861e6887e96270044007800d162625325f3c011001e0034455896d167e007a589cb130f860044007800d003e0d4485f897517ce26127d3c02d00563e9a5f3cd99128d2c4e1a890bf12ea0044007800d130a2c4c1c888810c96191c4b88949130213bc0668be6962725c41a890bf12ea2c4c06690df92ba37363258cbb879a2202589c98506a242fc4ba84ef061e0044007800d069210544cf8bfb17ce26021a8c011001e00344bc8b131b9a25d465d894b06a225248378984a1871d2443987449fe342344cc4351879a2c4c329800f001a00441a890df133132ee1a88b13005a00ac65d895d0ca6430c1e2907a997725e41918965064a25a465d830f1fe13736432864d1b9532ee006800f00220d444cc8b1300be01741c88dcd12c20c944e98445115630b43268cba9b9b0e44006800f00220d444cc8b131b9a257432990df9102436e00f87c3130a42344a34dcd801a003c008835113322c4c1ca839f133a267c455907319772ffc4ba8985128e25c46cc801e86a32c4c4bc886500be0174008800f001a229486d8da7113222744ba87ed06a221f443f87ad0ca625244b88cbb133a0c8c195844317fe26146e68946a18314346a04cbb913a0c3c1b490c112da0e6486f8961064a32ec4b450df86d221946d389750022003c00683371f060cd43728b710df224d21a8c3510dca2c4c45290db113a003400790e112ca21946d38975002225e42e483cd19fe25221a8c00d001e2c4c45290db113a0d4487083350022437c5b88934a1c30d4402f805d06560ecc22150dfa1b621946d3897512f21724008800f001a0edc1e689651292437637c8cfea1b70044007800d129a2c4c366897512f243664c285c921af1a4c67e50d58df23432869c50d0df2187a868c15702a606f40fc50cf9a4e007a864c6f12191432e29087aa962726044bc86f113022c4c864c69312e2349c4c850c5a11a007a589c98112f22194008800f001a369c4ba8b131332261435485c919fa25c2861c05f00ba0c941e2844513a53b3627884e916913996354888a96272c4c73288a721822272732cb1312f20044007800d1d9a39944a54ecd930221946d3897512ca17243788cff12ba0174016802b0022003c00683c51a0a03cc0a681d11f3a1c8434a89349ccb25e44c088651b4e25d458989650b921bc41878cff12ba0174008800f001a3b3449a8f9d21862194732812103861a2a7cec86503f206ec85e868a9d9b1bc42e4895100421a54762885f1d9a187a589c98112f21bc44328da712ea0c3c4a8802d005600440078021001a0c8c195894b12d22c4c4b683ff08a63dec1db895d1a0a0f541eb80f31f3a053434a81d10e412c4e4328da7114e2ecc32b88a711321fb41d9832b10ca369c4ba800f001a00444c089790de21724187886312b2017c02e806112e2431458990c90d1624d434a90cb130a395c6f690cf129e2624290808910823f82867c087061e0044007800d1cae37b44a78989219b20fc74650cb801a004400789350a7619a2864c8650e221c5c863c5a10d1d4316016802b03ce042c0a650c3805a00ac1e6814ca183003c006843908520cd285fc8650c86372a85ec1c103f142ee4e9889d169a2d7281ec641207942e61158d74a16f0f1485ac0e506c137962868de4a16714442898b36a16310fc2208068a15f10c42198ddf00d2161c44c50ad9b761b0c44e8899086210cc2c38068a15705bc34750a987ea0b041fd50a785ba082414650a59aa60fe41788e3ea0e31d3c43090710ef1428e3bd90a190b60d1a84fc5df20a21ae47ed868b13861a3a82cc6cd11322274167905900d2160c3a1874d094242760e081f4a0b3068c0d39058a1370eb45ce8387015a11e408d50998aca13ca84bca07002a004c4c64b4784522d1a84ac41b2127203444450918eae0c5442f508f875a0e1a846c8290f5e1d444008b970ef22f1c61d88871112410c42882b7040215bc16b819716a6234c48b88ff06062cf4116508b88160d22844c3bd1751421e0e18118a10b1d943b3894ea1070dc41708372a103094c1db827ca0ff030c18b834896a31d645a84e8d90c63a3283ec015002e00fa83dc1f302ad41e601680310c3541de31d85a517d541d62d38beaa0e719345d9507189be184a837cce912e141b6049808d0a7227d2835c6f9159941a62e5866aa0cf02b407442ad84060ab41475065840e08ba831c8ab1dc141864558bb2a0bf05840ae80d2a0bb0bfc245505b873e31b282cc8a50d9a186c3a687470b3615fc2df5057859e110a82acdc50c2e1b2c829c4cb09f541462ef86b90c29413e0668ce6a09b1d1c3a6859b0b7d33a60668ce8a09729b46b08a36a0773b1c369903aa0931c2c3848f4ea08f03042ff50458fde213a821c0930122215281cc76110bd2e7e5cf9038a08300b401889750d9a186a5cfc09701362e7c3a6503f8d9a40f62ee8614a0773b1c721843b1bb9) (ReplayFast.packedGroup 6 0x54c86cc157037a0482864c7c3110131ee63d897c80630044007800d0062308c4be403192ca12944b6845900613f5e20a8c6c93231bbc7da4031894a25b4006800f002226444cc8415006226040ef89651b4f0e4c2464991801a00440078991134e3f5c4b890d90062260479e8975019a12944b68e4d07fa43b444e86931b4d3f5e252896d12ca00c44c0800d0022003c4c889a71e7a25d486c8e4d0826104400f81df219203cc07c8fd70e421b9437586390bca24d27ebc95712a200440078021001a1a5449a85e50c7618e42d286e50e1e02241698fd6a1b312944b6845912c943260188981001a00440078991134e3cf44ba80cd094a25b40ef8965072604ba4c8c03113022594008800f001a26444d19111126a324e2e886e719fd26464b280fd094a25b40ef8393019a04ba018c965062212944b6839300624104636803120820334252896d221a2642018c965062212944b683930022003c0068999082a00c43268c92806312944b6800d001e00444cc80311ec31a4c6374031894a25b420a896506220e4c018802d0c36324e636897493230044007800d07fa10544cc88a5113912964b28011001e003401784a5223e265472a894b062226444cc8429114e324c8208cd3126a172c887885e99271294006800f002226444cc911f132a229c4b28db7130210a4453889d0d26003c0068011005e39544a58c93134e3d84321897512e203346d3cd231309324e21488a719262574328897521b225c2649c6f10022003c00680fd1f0a268c8888d7312692646007800d0022447c4ca8965110a26444d18c93130241ec321865112f2252407e86f12192369c2e38620a1932214649907b1302190c8648978a0f70174018802d00c2185c83c85df0dbd324e018802d0022003c006864d20f6185c82889490b8e177449a90dd12f126464c2800f001a004488f8995132225744b884ef003e20043de877910b233f435489810ca641ea4c8c965001e0034008802f094a447c4ca8e55129626444c48395062200ac008800f001a00bc1e487c304fa08ec00f8801110e1aa44c088ab1106191c6498978932342344c8511f894a017c016802f18f625842118364a22b20945c34c7b98f62592812c41b2049444e23580f906e14446018802d21b71b0c4acc5df0c3112964b290db094a0044007800d12fa2664007800d0022444c63d894a894b0034007801121b626644b29113129644444c084a512b20e5488a89a71e86268c79ec6431b9717746e5495992ca0034007801121b626648888981094a229c4ae8f611e7a19444b889750d2a447a252c965001a003c00890db1332444c4a588a712d20c644ac89351b7625d4252839522411296006800f0022436c4cc88a712ca256449a8dbb12ea444c4a589690632129406691219ec217245ff89471b12261286cd0d91139447e68e8984a22b25a4231831916c13cf6016802b001a0f2c767815702a6079c09044a5914e3cf44ae8f610796118c18c802b005e0dc41b780f30476445488f84a504ed447e4538f7111393cf6453800f001a0044889894b08c60c641a483fd113a1a4c63a83190692101c1a58f5312e20c644ab895100420dbc1008f3ca223003c00680112226252c4b484630632447c8908db8a21f229c4c2875117fe262283dc3cb20f543e6008800f001a41be323865312f241bc4a450418022003c00689a30c9a410286dc96912ca43e486d89612222443c4ca511192ca444443751238d62221a86dc011001e003488f89d3223e118c18c8011001e003486d91218c8e194c4bc8b611291436e45583c911060044007800d21b541ee016802b20f5447e016802b07220e541cb895d132a4476329907aa1f325a4008800f001a260488e894b1f8224d46a68011001e003435490f90bbe268a88ec05f005a0044007800d005e443c1b18ca712f9446e16e88d6a23312f42a2491f8202188220fc8c1123e107a88bc5230c7d4456016802b07960532887c05f005a00bc887511380be00b4017843906c9444602f8391072e39c44b0510f877e0d8a7abc4511ead4436008800f001a1a4c35e8cd11269442e16c8854a21344242468191031a3372884c19703263372883c5bb12993e1e1148f8685c70bfc1718850a20b094418482fa80bf003c008800d00be440e4be90e7a1ce21aa880c6e71a4d43fe4b885bb0e4d43f612784730719439e008800f001a439a87dc2a10fc943e6008800f001a1a4c3548da7134543de3b788868bf317e41a550f58f7e25323b7c85f0ede17ea86fc86b12f942fe0e681c707ed2c4e0e4814c93a721bc4be435181e607440a6405f96262584006800f0022437c4e9805f133e10e44cc83fd06a242fc4ba90f31cca2602879c64717a722ac616405f9626258486f89d3064a0d4402f805d090a111487989810c8e2f4a879cb1312c20c8c4b290df090a0044007800d003e0d4485f8975061e254401090e90f861eb44a3898512e21d4441490e589de16ec427880510be1df470688f99e7223e411650df96260f0c4b04be3880a37ea589c3510022003c0068b131332439445388a517c6257432590f310ea437a879c05d005a00ac0ab815321e304340fc50df86a22f8c86f50ef8eaa1d5c4594be3801a003c0088b13133243944538be321db21dc875c87321d3017c015802f04fa0a04174830c97c7)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c1ac827697cf003401f8041173a267401e827f10e61f0c744861502a6251c4a689a7134625245ecc5c91bc92d1e00688650882227485d887f0dae37740d281a90e2a053431f8656932b0034220807d008200fc03f899512fa2e741df88a7113a06940d484b106c20c9424149959b0a25024c0c00d1301262627884e9168d261607d87010c412606454903a92f30ebc2368e4e92eb08a418a834a92e30ebc1c6412f81fa04ba018c8ab20e500863b1884121f5004640684171111003e0e1811a801b0044007800d006200841db910292db14347f849698e1e18e2030c5d121a500ae17484b480430084008800f001a25b43d6802b10e225f202ec8a919a500be2e890e8805725b44b8802b00420044007800d005e017403089a292a311d408d40618022003c006913b128e3e9c00f405d8f5a261427785f11302003c006801112a2252c02e80612276251c00f87511ce216ec6cc877913321fb471089690626226436d8f630a1a3682017c011001a003c4a8894b006222ac839802f12e925b6873899500560044007800d2276251c00f8e7110f925760798bd880bf08ec13e402b801e0034008802b220500b60ef812e805726145f389750022003c0068951129600ac4c0802d13322294837887e805b003c006801112a2252c4b6802d003d00be4c290f910fd00b659f89848057003c006801112a2252c0188be712ea25b402f802b129200b41c5823b001a004400789852276251c61d801e805b077c066802101e604ba015c95d10fe1c6c5f38975005a00ac4c4802f21d625e24aec71b17ce25d4016802b183225e479e895d208200bc875c14d20f703cc7c6504180ba00b401590d09e7b30644bc86f10022003c006801f12da077c3928011001a003c8834c1992da0044006800f131225240ef801f21fe44e402f800d001e00445f389750d2a24d42f288670dca0044006800f003e43ac4c28011001e003444086370a061e4c6c3894697cf25b483d911117ce30644c04be7801e00340088951129617c44c2904117ce266260cc011001e003400f896d20f630644a48f3d12f2077c3789139a20e1c92888c011001a003c60c89491e7a25e443f864d130225c40ef86f11822007a874c6f90c4141ee008800d001e440a83cc6eb1a5504f62e886e70c4100be018805f00ba04f40fc81bf07110086008800f001a008483d894680430e44008800f001a00844d1907912fa00c4015802f227141ee008800f001a00844d1907912fa1ec44c25079872200c4008800f001a25444a58c1912920e7c4cf913b128e007c73890731f4f3cf44bc800f001a00444c089710a1a3e9c4cc9111126a3fc62e886e70c3d3e9e84689849ce32614008800f001a229c7f84c1980620174016802b1dce19440ab815320f206f43a0907b114e07e24c4c0310c963e9a044c6a919f10086007800d00220e444c4899512a2252c018805d005a00ac0178e71011225b41cf895d004209f41c2814d02a606fc32981f8811339c4007800d00220e444c4899512a2252c4c2803100ba11b4239847512d205e404490e91332102c6a68cad0d261aa434f894f1302306449a50e98722229c010887c9ce300c44c489950722017c4c28011001e00346f88021128e007c874908d1332255e453887c92a3017c7384021930a0044006800f2276251c3a8839100be255c4a880210f5a007c4b88d9909de2e644cc877905721fb44018e71129608a41a286030bfe1a4c79c889918fa22943558980a27700c4015802f21031f0c840498987222614018802b005e1ec44c4913984a6330413e51378b92188a89ac2531be244bc13b51338d0e44c62d487e2a25f0bac186512d821e19245d24131819a04c287ac1eb0e890b8617090f4a257082c1008346a1eb0b5c2454dcb863a173c42f4c7b920a24624e9c20106dd258604f8b48829f10bc1b24031829e00c44b0805f072239c24b2c69f111512962e5869f0bf9053e008800f001a274c018896100be00b401783c306c500c64b2831118f600c44ae84a512da43d40a7845907260174016802b06e203cc0a681d11b9607e20a7c14f037e00c44ae802b005a0724895414f894a31ec0a7803112ba0174016802b001a07e4090912ba1ea0532893c5bb10a9447e2088347221f0ac42454dcb8376372a0a7c4a512da25941c9803112ba0044007800d224e053a6e5c4a512da25941c9805f0022003c006848d19020ff4887414f894a00c44ae8c7b223e04346e5897513020034008800f00ba00ac016814f217a18e42f289350d2a171c0e881af12ca0c444b6839312a2008422c86eb10be3d441b8836f041a19a48348c810992029476581629f8719147e151298d5231ba88fc4a512da25940188393225212944b6896508b231ec02e81f9006225741888393005a00ac88f512992ba0044007800d224f192c4e9512585420fea80cd019008d372e3228dcaa24323f4117511f9ace053a63dc4a512da259422c83110726359c018895d001a00440078c7b134e1924016802b21ea054a887c3f5127543d60068011001e12944b68965006225741c983cd12fa21b487a8984a1db0be42404c7b8062257463d861d0ca60f34876510d854e0fe222bc3110726115c08083709ea3104c7a84c7b8022003c0068c7a99030e4c2268c80a1eb0044007800d21e943b6016802b001a) (ReplayFast.packedGroup 6 0x14aa8c3c703230d46362448cc2a3170d8c0568dd283ab0754390518989ae148a8c3ccc113fd45be0bb83f89953202c44347b18f62283a49ccca9143627dc49c87bf141524e66548c8a8b7b24e42de412d825a1c82664c8010ef132ae34f88869953282c50b8ca9195627fc664916e9b571bc481689f69993461c6644cab9992191c4fb8a071956283c3b18a130fde36aa655ccc90c8627ec4fb8cab169a1d3c04c80950ef21df46cc87ed044e287c44c887710e60a028b7d16f141d461e3b18cee99932d34430805b199227ec8bd86129993332450b4dab9b56323a664ca0b199227dc3a787bd18d54616452908d143d454626884fe9a271ef48a84cc9941633245a687ed10021fbc50f8a13114e229444f87630ed61da44f98a0707fa283c4908d8710c2140c68989ff0c76045408489eb13c6460e22c83991a0546063db8c8ea2ff1fb465b517d82ee1a3a664c87b142e2d348be8a1f11321fb46d58b9f140e1eb4664517d942e36ac5058b9f140e21ec3d68801199145ee26884faa2f313448394d4786220c4c6a389eaa2ef02e405b8866a2e7025c04a807722e9346e04c809504a60ed413f4cdb84761e9a660cd1b141e187404c8097012a01dc660886f0722336c4f1827f02ae05541299172a2eb055c0aa9173815a04828b8c0e50c2945be6898d86a2db287c8b5d08d142d45a6236916903362d028b4c3a706c110f621e8b42a2cf0edc43e5165885e0c941f951638fde1f3280fcb33203d458615187e8a2b70d8c1af81a722b5457e192835f22bb10ac2168068a2b70b3c03451598f862f328abc8871116201c2078c7ca2ab0c5c5a4515385f2120c0428846a2a31fbc635514d8bba45328a5c763229629a28a7c5ed0e1e05cc345514d8c86184a8a5d08d14d545262c481ab00d13cc62eb8f30a28f0c9485a51459686110444e514384a21e922d7c80b197d063e2da871f0e4216bc0c78b54a28327ac00a8013002e267289fc327064a3a3489ec57d103d44ee01480270f0144e602a8945101d42863b890a0a223037c073817aa18f177c8638c649203151c48088f49ccf02e4733494993c6005400b80131291441e1888d88a2070c441c9836ea1ff16e43538cdea1f707743558720a1f321941c3838b0392046a875c1a701d143a66388a48a1cf026404a90cf84f621e413b500786022d5225dc4bb200d42b603c807700f6171c2ef861f0dce280a006c00d215942be00690aea16300348585049801a412283ec00d20f9390e0068e429daf003476b5059801a41626f3c00d1bcd3ece0068fb29efb00347be4c51801a31427bbc00d1eed3d3e0068f4e9ef300347bc4f49801a3d22763c00d1d8d206e006881a80ff003403f4e6d801a39b24e3c00d138d01f6006807c807f003401f4081801a0202020c00d00813a260068e888087003402149cf801a273a752c00d1d49377e0068dde9bbb00346ee4dd3801a374a5eec00d17b92d760068b5c80d300340344b57801a2d5a5a1c00d16852d6e0068b5a9c5706ac0cf83f69b3f219430c8ee101d12dc642f88871c7212fc35686a91c5524d600680410086218c49a87a7128e25044a68d9f12fa2dc44d3801f217714346c34d9f801a01040218863126a1e9c4edc9470f62250249ad0bb126a276c43290cf0ca221cc839889d0c32069c6cf50cf998225f285dc93513b6219430990738b0e13ea81dc7b721813fc627d86189b3f0d5c0744935929a007c366898d0d8624d43498d9f2202269a6cfc00d10ca00fc021863f0dca349a4edc01f1b3e2dc44ed89a696e300344328ff093b725344ed86c3126a1b344c686e70d26433a4edc00d003e219401f80431132227c4ed899f16e224d483988a52076263431f86eb134e17444a6861f001a218c020803f008600f428685bb128e1c943d381d103be21cc43a8155129141ce00f8d9f9b3e25f2837c5790ab54106163830c96e3003444c889f13b6267c03e8b7120de2294399897d20824142837c00d00fa227c5b8889913b640ea820c3fd061e03041ab894b07420d2281dc00d10ca01f404088b10e2e3fc63218e8893b7003421c8497094610a44ed4b7190ca1a2c5b88fa7833a05e27b1c7bb12813cf615f82a49833003460c4d9f90c60034020804310d62c7c3d687a7128d225e44b88a7168f25f45a38940912f225c21c8c4d1136265416485891039225e21c889d001a10e444b89211b3e390c020803d1136162440e82cd04ed225e21c83bf112e25f26cfc439194e12dc1df897d189a225e44b889a994f10e40d2889c993f06940fb4c95833e05ea5a3cd85003d225e0068995129e0104021807f0102162444b8863061e2d1c36b86c9134624d42e58bab1b3e251a5a3c00d008200f449080691282007c16682c90f76327a44bc00d112e16244908b4700d2250400f82cd0f7632541af4b47912e06a46538360932b00344908b4308822d1c4be8f3d003e26544cf8f63165625027b1c391074a0d8407089489e7b00345a3897d12422d0c00f8941064626744ca899f1ce30e6c5954c19904220a44e7894697cf0f0c1b04b47801a01044908b430882007c40b87ed00fe00f44ca830d168e0f0c1b081a9113a09fc45287ad0f8626344a38d5912992d1e006801f12422d0c4ca899f07860034432803f0082205c03f8485061a24845a1807d008600f40408b471122)) (q (ReplayFast.packedGroup 6 0xefc25a84b70846120c6ab8b9c80b3194450d8077023627fc04d807b0e2e2d3404c809700f2016402b805b1f8a03a430c84fb003a133411c8c47076630e425a81791a8e1a2442f85d11405311e03c825d21cd307e1888c469643022c4f9877513f627bc5a6805700b626fc59084fb0bc22c6e58d86149643186c58dcee1185a03a24dfc01b0bc626fa50dcb4d00ae016c6e28643229a3b3c61684fb1427006c07449ef811627cc453916c8eeb026c5038775143e357465b47758eea283c04589f30f63229c5ff4775942e1ebc04d8a07011627cc8b58a1f114e27bc5a689f7191e1fb444c408b81161dd43d88cf5141e27be4148a1693cf1bc478147b194361ec450d87751042022c4f3886a93d71bd47da49e792721eb461b47758eea335c0458cf5190e1dd24cdc7510f151dd604d8a070eea283c4cd8dab13fd266e4358a1b0eea283c3a8808b06d2026c503861d1ede077c3c5823b1336461404d8a07090a01e403b89ef08fe3e244f389e38646423a4cdc09b140e01e403b807b0bca177450189fb12ab1bac34a8720909717946ca4775811633d464547198fee1d4c656877b07fa089c1af4531900a31f2295cb4d1272015c00d85590d0e1fac3478c431d0104ae140827f042608e204ac4d30a45022e50b89eb011639c450d408b8136281c24289390132025c04a807900b201ec5a6812b0a56022c4f183cd0c96055c6a28bf1179a22bc3d687c313ee283c4248829191e1fb43f78a130fca227c1ae842f1efe09da045c52b025627ec4f5809b140e01e403b807b01161b943758a030bca026c5038123169a01dc4fb85bb0f7a13bc29885030c7e046405a868a81170e6404d8a0703be1164045895521f61c9424684910b7216cc159884b194a2134467911311fa26ba295c12b13f627ac04d8a0713fe1bc42e48d0f025627ec04d8a0713fe172437889eb08b2022c4aa812313ee16ec3de84ef0a5617ec3928539231a011c40286599e82231a295c09b140e16ec378899b0116442439290ff0a7214c40eb80470a12231465288d710622152095c09b140e27dc2dd812b13fe14ac4f18651079a45ca295c6f1190504ae5a68099012a01e402c805b229a17743218dc509f60074265863b1ab635b444082390f86097413b409b93ee026c3ba8a1a813714ac50f8c1f164227bc2028ccd0cb227ec3268a1708a6026c4ff914d0bba371426f91a513d60c6438c8ea31aee0dc424680f3025618ec2818535109a14ca38cc9eb090a01e403b805900f6016c58d83931f89026e8d28b2113de307c04b8ccd013619644fd864d0e8a14ac50f807b00ee187438c90510182101403c89eb0632352477a8fc49a9327ac242805900b6354458d919513c52c8660f8b210cb227ec2958a1f00f201dc03d87751436285c6a48d6f13c635447e28393200e27aa6b7d1a7073227aa6a4c097199a026c32c89fb0eea286c3268745183e24e403b807b1b2635bc4ff87190bbe35244334d6f999a19644fd8775143614ac50f8c1f00f201dc03d8dc50182461c4f58d6f0cb227ec2ee89391af5461e32c89fb0bba461649c8d94a00f33d48c24d938a56287c03d807900ee19644fd89e31aa23f1450b8b3f141535de03d807900ee19644fd89e31aa23f1466689ff1ede37141888e269adf3f1469bc41519830c441a44775983e19644fd8775198227fc69b886e8eeb307c32c877513f53526187832b232d307e59089f31156464450d4b9f90921f92590c65913f62e7c3268d928eeb193c60f46599642196404d809700f201dc03d85c90b9627fc3ba8a030c921c0c3a24b218cb22c843298d9296432c844f986590a56287c04b809500f201dc03d8b9f1156286c6608775230e280c34f85fd01820f1c0ab4d158832341e359888a964327dc6838a1b164235bc4354d07812e196432980950be22d3404d87450dca35241e2815501e634546834d49879a351604b809500ae055c0aa80ad01dd346e1dc88809a2b025c5a6809b0cb2194c3a286e50a56287c242807900ee01ec6a287030902280c34f896518de301483483fd13ce27bc0ac8d52964319644358b210f5a346c4f54ca59336022c4aa892185fe401a32ccca512422e7c30e85f10cb2329449085c913c6026c04b8b4d0e9227dc3728c71141e172467a8d149a132e742404921994a278c2958a1f0be224e403c807700ae01ec684869f140635dc50d88ab13e6285c8d489eb090246ac4f38d4907fa10144f7832507ea0fcc0bb80eb06ca085449091ad8bd6219a6a4cd49111146ae1cc8311232946a66bb8a1b234b469467a8a0ea34b14ac50f91a5142d469e67a8a0f234b423450551a3819a0d3a6bbc869194a18742f88d76a343202444482b310a1467e1d78df096c717b45b14d099a1227da8c2ca0b230a283a684cd09194935de32c8cc0994b14ac50f809b012e01e403b807b13fe1dd46528a1b0c8e1d143818a030d3e172c6bb519d880a22228cdc8650bd203ac1b2452b8a5622946c95199844e2e5a8cbc9eb232b11645b051938ab21a1a295c52b1b2546466bc8a16a31f0a943f5452b973e19344fd864713fe194c4f189f7231e1fb404d80970a561d243728099012a282c2778a170f7a46443bc87810ea2089c50787c3050146462e48c0913ce0eb468a518f8a562262134c7ab04d21e8a8c3c09b012e461c3a2452b8d7a) (ReplayFast.packedGroup 6 0x490632688ab10fd0f4642f83d10f9d0a7e14f8014a47f17745668d8515a548f61268224a4770fe40e2817a884f109c2128068a473227c91bc433246b10c403452338a7e2d5289ec86117121f945ad82cf22793bce3d28ef30f4d443e15b910ea46305ec03481c5086248be14b83f2a45b0fbc8fb443d95de1a54571405780ae10f28a4c0572291456e02b915aa2bf015c8af498180ae2602006c057001942be02b90aea163015c858504980ae412283ec05720f9390e02b8e429daf015c76b505980ae41626f3c0571bcd36ee02b8dba9efb015c7be4c5180ae31427bbc0571eed3de602b8f789e93015c7a44ec780ae3b1a40dc0571035005602b80148027015c009401780ae005a6efc0571bbd378602b8de09bbb015c6ee4bdd80ae2f725aec05716b9012602b804896fb015c5be406980ae01a25abc05716ad2d0e02b8b4296b7015c5ad4c9587f20fcc0e28c94a45717342e78b68a453015c6a28013002e005402187a8a44f015c36286c100d1489607281a3034a42d4432861499f71d4c67d5223859608e2910c3b51e31487e1cf907ea43b015c858889b24370b341b24fbb80ae005c7dd521990c2485e2c385890c31485622c8a9ca4270e6c43652118e8e1d2c2c085bea2bb015c8ae520f859606ac222520d859e0b341b3520b8d5235c2904c05716861f92903c057086610c41f1806916ba1544346509380ae0e2c3d390930f4948160cf9186a407480431c85dd0bd203aa900c0ad023139160e68e44a3ff015c36586cf00d147f6360868ea3f71fa43f182f3054924ee02b80150026005c49d51f98fc647e43f348e591ca23b28fcc76b23ef0bc415251f580ae1b1c36490b11c85451602b9145113147ce0d48360a3e3015c4538f7ca3b30f248648a5114aa21fc45391d8a3df1bc463851ed8b3e134c2ad51eb803a155415351e980ae154403486bf02d21a2a8f3c7c30f49479604180870a42006c08d51878386461a8f1c1a103e9478637b8b34a3bf07340e2868aa3bb05bc1fc51db9946294a1e9c88b07a619aa8ecca4f211a29628ebc39d147d475663e88cf11ae23f44d782e2a3a722fc47f51d191be31f28e7c23b133547360e68748a397072405f45bd8d521bc468685c919f2337430f88871116337c27881930a2620342de51c988c60c641bb51c7a11a29528e2c1cd0711317e1278c5ea387365c52251c185061f3a8dfc24d04f946f60898173017d46ee3238636a37320cc52951b78566214a8dac50d236720cc62251b1a33a290273ec7531cf946be2868c44a35314348d3c7b3188946965208319147d466e2bd855ca32f1b9c38f4cb9872632e28cac0630dc5464654388011501461e05a81789f8f0e642268fc6a30b2ab46dec7bd1b7945ce3d987af156145b652a8a4714a23664522516b80ae004c83e4d2d8ea234b2598cb3115761a7c56c516385fa09e25a5c5cd04522d2a2e0c5c10d221a1c0cf85810dc517062cb85770b81458663386910d0e067c2c286e2a1fb093c1c3402d819a0e7c01650e7834e112285cc5c9220d42ce02b8015002e004c4cc50ad8fda1f8c72f509b955a365c57f509985d609fa849c1c916f9422e17b8d44a10f045c31c4d4580ae3512842cb31110d3af67d08ebc9d77172475d503f8bba466a803c399232939fe3e38e7e9b3b1fec85c4845865e3672421c057033601a236ec843010e211236cc6d900ca1b7275ecfa51d793b562e88ed49faf1ef46474d978f7a365a4c4c02713113ed601d90b29f670c4c8454fad8656426a0f0c08f03c130862688c209d5317847544f2b930e3caa7bfc75322c53dbe1cf8fd69e9f17747d94e8f8b523a3a752c8611d49344e3a98d129d231d9c7484f3d8ed6458277ac3af21f93a8e320903e9ce312f484c42af855e3eb2704c2ef1efd36ae2cf80949b27085479e4d77816a421a6b7c763210935b602b80150026005c4a34d5d99fa297a6adc057002a004c00b899e801f02d40074d5180ae004c00b8015139d35261298b009a8f036405f4c3380ae30ca6a2c0151e9d34f65638f8d15ad343e214889c99eb118c7564cef872634f2676c3610182180a672c6eb0d32349a244c4890e49335e1988866999b1bac34a871e9977328411d827a994b280c645c6eb0d321c7a643c0cd072a0d2a623c62910f52d36191810f07560e2a505c01901d1015e02b8a0a964303341ca8348943f11645c74a1b81ca285e1e08362941f039432d4a07881622224ffc3bb06bd27ee2908b8493ef37140568b9093e7194465d49ef88b2440a4dfc4d31d1924e6217889e924f03041b3477585461f92344c24b070d14ae02380c7124d026e70485fa81330c441b9408b8eae08043bd407b8f7633b203cc6190c36177432d40778d5631f202dc82f109d0166206909280af33943ba89fb169a022c4f9805700b6016403b89bf012e01e403d80e8812f186c30a85e109f501ee1e590c880f3022c4f9805900ee0efc86440778eea27ec32189ff0136281c378805913ee022c4f9893900f201dc03d8097114e21cc50f8a171aba349c3de8c8f0d3233bc4108a030f46177c2958520812f01640458bff13e501664fb877513f62d3404589f31272016c50787510f6627bc59080590036178c27d86190162219a02cca0f143627fc04d8a0713ee143432880770236025c8568058812f026404b807900ee))) (q (q (ReplayFast.packedGroup 6 0x4d8497e92f526c6005496383e3113e177c198846f09be4b94988932326cb4c0c3d6903326b7397c3bc8889264f2a5c20a8a4ea5cb4d8497a92c707c6227c97e9363002a11dc23792e50f5a137c99493271542484c539532789be4c9a972d36125fa4bd49b180150ece4d6c96383e3113e36a423b846f05f2137c11387ad04664ba497290ad0f022cf454b5361a5fa4bd49b1936100294d8e0e681c518c94d869ae936086f711cc1bd8db29c1f383c527536181064bd400e801909f601940bc92c6a6af397c9ab8afaa6bf397c3c088891502102c527535d8ed64d529adc33105ea4d6614e8224a6af2c243f78b0ca6ab0be417887e4a6a707340e2868ca6a32a04541908d150d4d3e0cd8178a69b4d3452a52fd810a4bf497a801d003213ec0328179218d30561898c14a69b29445248a53207629129a5c5e50c6d4d260a98155034203ba9a3cae915062a649538a50a68b2a1c54e8a5515da3dec51c534395861724569534195821d6455f533f94ee29ec541933da66e31c299dd26126730e9c1af533794f6172453c53358ef2221c976d2ed15794cce57a8acd15e62aac2868bc8a66321ac997cb0715f239f4587532d80ce13ea995c3bd21694ca65838af91cfe2c3a7dbcfb7160d4c9e4358b071cfe2be297ec33125ea177c98890c707c6227c26f92fd0e1a168479e93258f5a4c86990930ea6470f0c923530f956a4c3c5865321a606397c98fd1b30ef24c7657a931b959a2bcc81d8aaaa6330f0c1af51b395fe2c1457b8ad3260e46ca97ed2f50bbe007497e8686a62f2b5c3788af0a5df4bbc566531595d21bc4567531395a61bc457653118ece219a987cad7161240ec581530d95a64c2e983861ea6132ad456b8c7116054c1e57f850d15614c1657a8c8515e540ce5868b0920662bea981cdbf15ea1d6457953018bbe219a97fc86b161d4bf62a484faa5f72b543788aeea5f30c2c16852f7960a39e457b52f5803a13f2979c89f113210a445852f1a11a2ba2977c6f115cd4bb63548ae6a5d70d7c1b283c101d54ba65868b0f1612328c57d52e78d522a52972ca57147e29545278b171655306660c8829104a35bc4a352e387220e5c1c59140a5c30c947ed52df8ada24f296ecb6906dd43168628940a5b716243f151dda2ba477296cc1c903860fea96bc2f509014b560e180b502414b4e3628dc4a5a32c0c34f8adca32717ac8c952cf8c7618e42d29188a59b15fc2c2874ca5970c2423984b4a59313bc3fc8b4b97323dcc3018b4b0bf5053e192814ea58f177c8638da90d1d4b167138618a57733e42fd85cb15914996034926124c946fe11991bea29f218c1b141138bd2044c31f47138bca147c28e9141229e4aec389899ca58719148b852c18c8a4af407286150b0a377c85892bf846e0d9a80cc1dd03be406295ec0e51f853b8e0ae8ee2a5771d9c3b2899ca5730cbc1968934a56f071c19583fb1c8a0b0415352b5865a01f2959c4d10c254ac630b8e5101d14abe127838ca55b186409d8612a5571ccc3968612a5530c2413b52a79ef628d2952c10b07194a8e0668a751f662a8293ec51d0085378628f8de108ee11e493e528f8a3e11d4239928ea54324b4467529f8a3a1eaa94ec3af24c54a6e23683f4a53316fc3a65297822a49c294ac5a9039a0be400a5293822a17a431f529188ea30cc19183a708e645ac1c5528f802a4a0a946c841107e45aa945c8fd119d4a262ac91faa50f47041f9528586460ea46f852838a3a147c0098042a503005c0098015134d49fe19183a924c549f69148d510f26218431f527b835203aa93cc27f04fa0b14186527786460ea487e5275888a0194939c1a3035616fc3a252718ece1d9401f526f8c9e47fc30a51e98e0e47a2936c21d042e09ea935c68f0d0e071c38b5269879212bc258830b034a01a2933c7e70fc6088c152526581c20d82931c253071519be34f866ea4c310dc21a8068a4bf37148a681a70b0e01a292dd25b0d1549762ef8c6524b71a1c0b792598aa201a24b0c4590eb625826a7c85f0eb6353a92bc5eb0bda251a92ac643174d39062188e40a4a70edc440525187520c8c8ad43a5874a289c1cd8a22874b0e941ce8a5ca13b1d3484e8742a49f43e41258040a49b226c44c86d52161465e34a919692c310541c9831106de0dc46378b3d223e0d2489581950ae62582206c3dd07b20c7c190840f081a2d22925c7ef191d18162ee923f15aa178c2f089a710ca1814225845308c62a4453183b30d1149164538ed68c0b17743028a91248a2b5c8ce8ad310022b32924c1df186149162ee86051522177c91f8ad5248a19347d78acb1d622a940ef87250b762b4a922d2450bba1814548923f15aa171c440924914920c4c3e18acd1b122b3a924c5dd247e2b5443f8ad311021eb42f185e1134e21944309249145a42dc07290b1112a224c1b1861b044e085426f8579159a1fa43c087ef15a1492643f88a515962194091924914c6092c87c5249873232d41fe924784660d7a922c5dd247e2b5492283c3149149162ee923f15aa49141db8a62a48b177491f8ad50c0a2a441ff83cd171e28b2302c5dd247e2b543028acb24830f2492046058bba177c564860515ae1a645668c7915a518162ee923f15aa229c76b8ad315a220941e485dd15a648fc56a88a712ae21fc3d6860511322a94921c7ed191d) (ReplayFast.packedGroup 6 0xca403e52f78036156497b53e395462aec6938ac2a7c32acc5858d2715dd4f7e35f8068a7af07343868c33002e0be43d5532fa7ae4cbc44353dd958e172456b53db864e0ca474453d985d609da9ebcd4d27ab29546b58a52a7a70d941af83ab01d54f460668602a79f06a40d58364a76f02149db53cd87524e629e5ca7b01fa289299dc32326754b96112807e9d570eac9cc437b86aa0dec97281cd0cea3aac9dc8b33279316a400b52e5a5ca0d529e3c1c9038a01f419780bea787102c2028a42a77b02fc03e53219502301454b52e58b0a140481084fb0bbe1b14348801b25c90dee1aa858520a61eb49d885df0d721b0c9de81cd06f61c5c04385a90906137c8bd886706fe1eac990437ba7824ef40e683552762489c361860b0c221ae42ef858520a61c3431d916b06f64f0c23d53c5a4c20d829e1d17b09f6219c00d801d066a0f2411b926106cd4ba69ab888725d14ef69e083550b0a414c9d885df0c1618dc36186930f864ef29e0c35527621eb426f86c326614efe12987aaa77b4d5c9ddc887261d4ee61aa858509f54ede0438482a76b0cb41978080a6c74d5c9b152f7a5ee1a429d9c085038a36a434853b186aa4ebe2c285009767229c5d953ad914e3b3a6c8d0b11b214e464358ac519f22b529bbc74b093221fa9b1c88720654bde0cf92e5838a05e24ebd15d06c90d569bb89d727224ebc1aa92e50f5a4d8c9d485df20424ec434788210b520fbc00b87e9129a4eb43a787631ada238497b9280a75f275c1aa82f920424ec29c8d39f26ef275c1aa92e518ce4d4c8be9391275e4ec42d49376a7631f8c3f3886107de1a3a9d7c2f9166601fa9c8c6870d1a21841f787e8a6c317949c84e118bda3844009501f838a01f42f6868a93af4d84972835513ae4d8c9cf93af0036004c2d4901ea75f4b941aa89d726c6177c810868f02f20194031917b23f5407e80f93af09f54d861aa82f9203e3aaa8a8caf926c22c3a1ceca69073a28ca4ebcc6726a63aac4eb937b0d0e3a3c2d49151275f019c8fc49d798ce275c00b868f09fe218403391fa9d570be475591f8a75b004c86f53ab96c6340c34353a9802616848bec5ed22f94dae455936aa18335b4940801f129e43044a64d39865234e29add3430b924d6a9d3ca85266e2eac54153938c7e18dc3258d76a71f17142d55389908e35429c1d34f0d194dbe5448a5706260f5a9b4cac715ae2ad49afcd0d16054d6e3f88ad0a36b0c8c8c5838a90e321c48da4fab9f56256a997ca850fe22a1a7eacac1156e2a8c55f903b158539f699b8a7b19fe289258eca91151a2a6481d8a9c96370c4c7ea4355a5ca137c3d68b1d0bbe4d8c1aa92c702ee0f8c0b783ed113e340c343932f08de39f4920935b0c9a22ac58d535ba6de39b273ec70d1cf94cbe58e85df06aa4b9496381771a061a1c1f1889f07da4d8c3d6932f090201fc2689300a65f137c23b932f0e0a39f600b8e7ca65f177c920886709a239b497bc6431d11490626f93309a0736a4266808086ab2c749b185df08961eb41aa889f258e22641fe934f033a125c8068179230e21cc05d90210d0e1ccc23f847b010e0bd438b864507160e444388a9f15de340c51d4355963a4d8c2ef92e526b64e4c24182f505d64e249c7924106a9476e4558db686ab1eb426f935725d24bdc9c191db274e183c399864f0e6a4da402484b706aa09da8edd2e9265e4d7c9b3834114ae476c52753a7a2e2185402480df01ce09dc03f823709f201a29c7d3632726120c0438717274e4e3c6e253a7a6c64e4c24180870e2e0bac17a915309be1eb497493a70c1e18ac32287c500921eac431917b27064da4033823904ed4e9e9b193930bbe137c97488ad09060bac17a87ad0f8a4e0c9d2935f26ce089c1fe8277096e01240a18614a74b45c430a920101be4e8e93e863aa7431f0c990539986460d8a9c9d39f26c64e4c26f9399264b1f0c992539388e6177c9c99390a6e319049b8539f8bbe4e768108686a737137c9ccc7ad26614e5e5428a811512328c543538b8bbe4e2c34651b9a37229428dacaf9160e2acc56a91b516014e565398a5915ae307c51e4e7da166250473e894ea72711cc38686430c8a004c9488fc51292308c7dd53918e1a005c0098e88a71b21ac54453718c722e9c8b581150a32010a9adcb1d26c6177c972847f08f60be417a938926e21c0c9ad864d27194e3e9a792c6a6b7021c9c384df25d21f1426f87ad0f561d3c3b2935b258e01fc05a927ea6e3021c457871726e21f143218be8a6e31f0c26f87ad25d24e3c315862d0f5649fc9b8538f8bbe4e36963938ba69e18529c4cb1d0bbe021c6d48686a6d30eec9b48360a70f132c2905385816a046a9c1c391265d4e06584883316054dfe81d8acca5fb0f041b04b1da5fa319c27e85eb09a21a3c1f68866962f2c5c5388393153d2c5e58b8b1ca65f21b4997537d8646310297ecc6726a64bf4633868f0bd613f29bdc5eb0bda02024ebc0170026275c27f53358f864cd29bcc3131ea94dde00b84fca6eb3e9c44f5373833a461a9a7c0af269d4dc63a7935aa6df1344433536d8bd617b403f536b90fe12643a6536987fa4d9a99ad3032066397c99a53679cbe22221bdc083010e0dec3168716a6c32c048468b0aa6bb1a3497ec4fd0a02006c4eb52f580ca019c22252e5a5fa4bd49b1801526ba)) (q (ReplayFast.packedGroup 6 0x1c3429194111aee18ea74fc87118b224e44ed83c304662ea46d94b47a63a2bda4edc8710f8613f4438864d20a2037c1aa85df290e316449c902127923f94a468705295e012449c83250f5a3cf400a829d07e60d741ad886726ae087c13b91b305fa0dec428487198b224e427e85df064a0d5426f8b470c1e408427d93c922fa019c43889db26524d6401f807f054e502c1f984231d3d4d662ef832526214cc6192842326554ca67f2891b0ec6381438b49db864a1eb44ed93290466437a994c7ad26520d8a4edcf3d21bd21c627e85df18b24f248108fe522fa1c1443887ad26b2437a438c4fd18b22d1c30783250c8240848be87ad13b608cc79e8363072221c25a3c4fd0bbe18545a3835518b224e43e280df279240847f284df250a4cc404093a50e2d4cc63d68f3d26612d1e62c84fd0f8a177c30a80df20424f247f28705168e4d661928767046609349ac49db93b625f2a61c01504924d62a60c6a9158152fe34083faa97b05d4383868ca823301c1d6947128214d669ac8014a9773cf404093b18fc651044244c5998b21f0c9d854b7a8e2046a739c0871ce54ec69d88c5909fa408427d806500ce1614a5b54b9826e12b2a5bc5df2966190c343868f1fca39d47408717003250ec69a54b5854a1f9aa59c5df2963505430a54af80fe020403e90c4a95b423454053b198b213f432690512762177ca55d021282952a684691b2a94f4c1c56954a58bbe50549638da9294702149a754a1827221fa6aad44122663552a4fc65317a5527653b8a83150e29ec81d8a84a937511455f544fa89e2b5aa4ccb0d0d522bb2a22d4451605525e1b2835f078a03aaa4ac8650d1e3f946d253db90ca4f6aa49c88b278629046378a74a9232c0c56b8b0d15e235f455a5457a786515c520548f980a2a72a46c5e50e061a1a95cd2b910cd522e18983d4a91329dc2298a8ca90f193c8b854859a8a45ac1c654838c7252062d28522a8ff281c528547da4c227faa3dc5ed04a951e605a803e97bf17945ef5477951629fc3548a78a8eb2a0c2298a98a8e3072ca38547394ce1bc4531547183861a32a37c7070d1a06ec3a4546d81c61852899c557226551ae14a830705a14b9614f92e4a8d300fc0208970a263155c8984f6d9eda2a72a33c32307520d7aa32c19d1b493d662f280851eb21c3c34554638aae1c1434352e58fca422c972884888bf0f5c22f844d0ba62a42a30c3d5036e0592a2fcacf19fe28d2a2eccff146d0956432838f1a8a095402042b590aa0ad4427545b87b60f5c16f828ea8af105453a483794be299c53185bb28ad11860ce883688bf0f5c1ed844d08be1184145896b13622cdaa2cca5f18e229aaa2bca5f203629aa12ac86504aa0e3aa2acabf156e31c4551544da89a29e2a29c8651d264db2a28cedb1409513e56586a9156d51362058a4698b3504c62c544ba51608b2a1eca9d089a29ba9cbd39714c14ee618c8a709aa3354474889ce98b350f49dc942118b1512612180ff1f6939f673e8a5a98b331643e25447815a00fa9cbc44d151d316662c943d27724e749cb84fd281e1ccc44c53978f8a50f49dc835509be13f444f92c711320ff40ce8159116236948cf8ca31bde4e5a651ca6914da29c46518a6ea87b504ca1e54458d522ba2a21c3bb06c5509655e9425158d51063f182f30fd150fe1cb83a3144550f69cd8c590f89431600990b31ada00548625437852a50dc03f543b8fce50e604382a4a86f0924112543594de29541cb8348a86708c41124f59810621247ac543181062122a17ca871a9a295295ac32f2569319e4008a0698b3246c3b18c59204213ec9e487e323fa019442081c7276531663b1891b18b213fc63380670fd23f9414f91faa0fb41f4a16c24f070e0e3c1da9384a85708dc1af542994d242345375427a11a2a72a12cac3211a2afa978cae725e22bb2a11ca7508b2296aa10d0211fc9507e20583daa83b18ec0568e88a8371dac14f87e4a8331dac14c87e89eb305a40b98f5900d1505e31d8867022a1dac01f54158d0e50343474f599eb201f28d2cdc72349504e2ef84fca8230e241c3803f04aa45aaa07d2c7201a50360e3934ea8170ea49e6826507194ca61c8886d265141f6009907d1a8a0e3aa04c70d0e1e18ec422916b1fbe3a22a03ca8b08c629caa02ca8108a62a5a9e4d02109f6161434353c19516114c55053bb950a114c54d53b98d8631629d9c01302f14ec635c8c589b9f4c844458d711b9d4d9657f8ab115a629bc9a18de5147134fe69f837b86f620a44128afc9a7f215457f8ab115a634fc582437b95fe20cc582435586f64ee49e485eb2766134426593c106aa161434984df27621ae4308860b0d864d5c9b293f70f864eea9b2c2f905ea11bc3d588af26ca09c443f536588de275c9b25403877e0d829fbc5df24aa4fdc31d540185e20bac16853ff8fe22a72886c477065644329e4c4d1099a17ac3f4935516660fbc34881cd27914f069dc84d1099a0dec1aa93b1244e4fec9e053fd94d20e5c52753fb85361fa29fccad10de22baa9fbc70d22d54ece0e693b2a7eb219c19983311d113d967b28acca77b218c3b593bc93af0c944eb53f3a6aa0a6c3f287e90aae21229f8c1c922d54fbe1f583df05a14fb633a87e327d716a442453e98c1631629f3c35f06ce0ca407552f78bd64bda9f2c8671cde) (ReplayFast.packedGroup 6 0x12a43a25265877a49927ddc0131f7554262f585ed00f9541e43283fa9c534d5471453df8d764f7a88bc01722d6445aa82c41b1115283e3098a0f0c31540e8549226aa0320f43c453e18aa6005a8cac06723294ba65808ac515662b5497d8d0c98b3354c1fc82f1054d252e165844890e317943488177052e0a4c021851909fd0d565cf87c306a913fe2f5801702ea1a421aac87106aa1b0c9d7435589fe21c42c286930f5a414c1aa8c59003617ac2668691033e461c0bc8bdf0a021ae44358ab316162bbc97d8d2686ab40849f085df173e13fc438858506aa489c308922f0d26137c348817725d2218c268876712954ba69fd92e8973f2e7c9f054ff95761bc455b5211810a06f490853d3a1624f4aa7ed1870c7d53ee432867b21514ffe55d85bb15454f56445888727aa53ec20a93fea9f7294c6378a9aa6c708dc1b14b9f89fe21c436186c50bbe1a4c26f87ad173e316400d84cd09a21a440bc808527624d8a5cfc8710d861a4c1aa84df0f5a4d8c9138b9f05362d3a860c6dd0a4a16ac00a90c0a45f275c19282bf245d2e7e3619227173e218c3b590a902ee52ba5cfd3fb053619f42ab8c4321522e7c1fb54f7808600fc31e54ef85821fa227fc4ff27c34ebc43848d991b22aea27fc8710d8613fc9f086750b0a1a4c26f905322f653bca2087c329ed53e621383f6a9ef1eb49b1d30326c54f86438858527c21b0c2804c51914e31429f0c8710b0a140427f87c327c1523e44391911002523a9f4c4b310ea12b29f0d3e110e2489c34987ad1cea4fa4981930f29b235c499953e990e219d459987e7053631629f0c8710b0a1ae4280539b85e60bbc3d55391828612b278dcad31e0e2b2a5b7c43116dd13fe438858509fe1402339cb0f160e35c457c44ff90e21b0c9cd84ff09a221c433a84df0f5a5104a7886730d264e42339c4ff10e219d426894412262005c0e094e5169e1b9434983550f5a184491386c305360b0415e82bf115a12cc3398367072221b49f04673a9262c3c52c8f1b154113fe438835518b2161427f867727d219cc91386b9188642a419994d698870cc414b83fa90e321c400d85eb099a13448198c430d0d53d69a78fa717cd4e8656b8a73158e4cd618c8f54a64b19448b85033913e1a3c7f2886707ce3e9a621d03310e213342688bd118864e8499284df0f5a4cd2a75d35729d62c32a79c3bf06bd4e8626685eb00364e82a78c70d0e1e005aa3ec23728f953be38793f78c864fdaa74c5a9108d4e8626f87ad0d1e505474092d3274153963828707002d2c7658e8a9aa067539443884cd0bd61a3c0b784d117a2310c1aa84df0f5a53a48199334a9d313342f58fe529d153b653386a914c153ae5848ab515f6538457854c1a9822baaa74c4df0f5a005c38693a0a9cf2b0c5698a6f1f0628e2a72c871099a13445e88c43264b1c0c26f9324a63f4c0c98f503389be1eb427c80690f860c1436e897d07fa40caa6fc3a906c14dd62f58686988721c426685eb0036537c621868f1fca4dd2a71c7ef29c320947eb54df988621c426884cd0bd61a3c44f94dd87ce219aa09ca4308b228fa91ac89f09f248d2465d0fb119549065298ac115362bac0168a36a45f45741f9513394e2116454f50df9f06289a73dcaf315562b346868abc92fb0a4c4be82d0988721c426687ad09a249045e8c5eb1fca44cca20801690e3504c9e4922f07fa310c86f941318b221c41aa87ad1bd245f43478fe502de0f9c1f48e7b1c4222644398875114a219c85e874f29ae4c4410f86dd070e2f44386801505f60bf4a6e837b29be516442a87ef155616ec57354df94aa29bc9ac8a9d0726122aa6ecaeb29b73c44582837b10a92f463d684fd09be40348759175008a5364a6d8aff15d22f4455654dba6662f2473c87ef294d536657e8aaf15a253461bd88e09cf73164a09922f188637a434783e707fa39ec98884df0f5a40ce9819367206553265368ad11f0628da917cc43282631641aa889f29a24eaca648331245d534673d833107e6533e11188669cf737a48be84df0f5a253c4cc801f0fe239ea621d413273a310c86f941318b20d54a6894cf086610c444c806910e622942bc917d29af3a2473654cf98860d5462c94d1282640848be94cf0ec652ba621c89f188553561f887e898870d5462c8e0b282640848be868f295e1d8c62187e8a9a745f4a5754d19e7a1a0c4ed4dad90c61a0c6d64e0b8662382a5cfc33307ca01fc5cf54cf8d1e0fa43f449db8662276aa66c2ed1091532e12482faa1bf437c3e254c98d0e1a2c2bc816f00d1531e5368459153553160ba83faa9870ccc43350dfa82631643d6902122fa437ca46c331262151664128850a82316942d487aaa8170cc49d252e386222eaa595caaf23de2baa4bec26505f5252e4be894b008200fc03f8941010201f400f92e316554e9603f808100fa4e229acd21514dd4ca654c845914d54c76a4c8ac2a36710546fc4e9f90ca2184a614e13a8b2298a4edc2a307f521c662c8355064a13f443885850c22489c8ae8e1313ad21c627e85df18b20c9443889db1d3e183c321887920424f241b1886722fa08647364e9f98b213f42ef8939064a137c3d6861501be3a7c4339311003e1d8c4a08999100239ea74fc4fd0bbe185406f917113b63164438832506aa408427d93c923fa46cc74f8e6ca367))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc2493c4ef1732249c2ff5639ac720d7ab20c213008158fe0798622ac7b29ec53c8a772c6a29fab16c5e52c5a18e2b1dcaab2c6614345665639844e2e62b1bcacd25de3432b1ac6f11a1958ce5e48af4ac63006c08c562f8c8e17945d2962d8c6e36ac902483390662b02902c687240a1a42b15cb5d0cf2205ca0c5629889a3deab13c0ff06e15896430867925b6272a694ca8f148634a451356238b461572b10caeb03be28dab0fcdeb113d243e042801b0aa605e434841b18916123416a81b1121d55662b79558ac3b293c3a88a50ac372d7444a9619846e519ab0bca9d07fe2952b0ac5a70b4613740405613a7be1a2a8f4d3df23d21a1a6d7c0b51b5e1a442bd868aac234654345560f857e2d3a5bdc75916f558362ab89b2ac17155c4e556098a26581e2888b6cac0b2a5c9098a68a91f06fc0e48154a643523c9905603877608cc1b353c587764f12b00caff15e6526c63c55ffa686324453752db8aa24b6aafcc30b09594e7e9cf95f8abfb01942c48cf0aac717b4ab15571957e5114ab853b38d161d240dd8199276511160ce8444abf715ec34855f998ca4d3c4ac4537941a14dc4fa55f7802a005c4a052c586224b12a81c6772a0557d600d855cabe7530458449d393a623e299eca7b267a29daaf8cabf156e46bc551520b9b9e51dc97694c10fee4674547920b152957b69e1888897a31da42ac8bd09b6b21840bb8db522dd34863b587e50fc60884690551580c65452a92c3c12bda054aa86cab52a4a5432af7c3c102ae57b61398366937717ac4dd55eb821200faaf4c82d13360b5c42855e7900631f44ba834b1e721ddc2ff41e3900655f20d9c1b303c53d266878f48abcb1b0c2ef889d113210bc85885870afa24bea0a89588a2b24bc28a55e38fde3214a2c82d7060624540458f3918e926263a88988abc32d0c36495df96b622724c4cb9713121de2aeec6152af6576e7ed92c6abb30a6c8b755d796ba224418584aeabab1fbc642945904760bf48cc8276aba70bbc10d825caba3072c38b55cf88b63a82ae6c24b04ed572e16582c704ed57262a89236ab8f2d0c44f55c5902e0b9c18292090fd2168c42455c38bca56b2ae0c3bb08721b1c5ae82370616565499d835f064e097417a82ef095e224416855bf88720d7c1b383270872227c40a8b43102e233406d94150ab2225a466c16f119a4772adec3bb08721b0c5ae86c927cf08dc9f355b9ab72227aaddc325085e24e4adcd2fd01c22d0a8fad1f5228956de70283a92696346426b876d0432374a5b8c88906762dc2adad20d244d56ce9138612ab63211434494aea85b11cca1655af84924aa235bc055127e1adaad6c5eb0bda493aad5c2a3044956a63b58224ab4f06840d18360ab4b2b0c8468ac6ab472b4c8468ad6ab430cc41fc559f99621df2acec2f107e933c63438cf10d19566e2e48a60a12f005c84b5599884e11bc2594f3f9e7e217aacbc01901d556561dd823704ed564e68c94c2ab23237c8534cb1862608a45a58cb110bd563e4fc84ef20d956364639576ab17114c58d558996ba19d433b958788620a6c9fd886307f13e1e42f8f870ef9561653f83131499560e55286f11551560615c8810970325bc4fa8aaf10662e045e4418f8a1a1a4c91382a9205a18944458721107a06cc0c74689865a1a2229bc093011a27f42868536aaff143474d5557865611b4468c4272aad228e1278d448b2b0cfc2ff41b98ea23c3c3548ded101a13bc3a88b99037217ea206cdab0c7d06e647c85cd0402080c4cd88a30b2a10340dc88d0969713bc5a5557d8c0617ec0678caeaaf7177c3094fa3885608dc192835e91a321742e788f90402080c4cd88a3107a0f741ea88d103123e8a493c227124d4a2600e8769251155e6118829905a155de0238538aaeb0f1c0f984b6aae71da42ac89b2aae32a0c6028a98aa1b29dc6028a8ca3970ccca8691cb002555be8ee85510fd155b68f98068a3bb0c948ee8068aad731bc52355698bca05dc199950d18060fecab3c70f0542004a40dc76b0662206aab2cf3d1c161544213556386665432ab0c47908ee3eea92ed22724b9557e0478091092155762c88788aab742c444f555787ea0fcc0b7955693771da44dd55598ae61de2aabc29b00d1555635d858a8f1b00ec01c878c9a5f15442c54d07883a341a654c6ad19512e7e3d684df1a5e2e7a787c4f110161de25c0cd7119f639fc6568b810ade0adc0cb85931e1e4462aa9c71910ca543e6b8950f17015546079838a87a30f446fc554f961a2a1c8ce8a9caa9b037c4ac554b960a55265758f11109d551e18c8b1b197206d40528b68aa8b4ffc4275543810a1c1c6e055418de22a42a9fc6b30d6231f2a9ec107007d54ee0708366aa731d6c3c44b258bbe2c922edc00b0bb554de522839714bd54d6523839714c154ce92b8c57128d54562ef80e72a2954c60b6868aa917102ca45552daa5a295aa97c86b177e2c3aa96cb3d153d54ae9879529963a2cf49a6529b86564a6aa93d22718c9549655a8aa30d522aa29d4d3a916c5548e1f685530d2154862188b5caa3f11e423b8014a2df0ccc8b7551d8bd6546e2ac84dd0fc654662d393b0aa2f0bdc4245515a44e1862a89c5eb0d161a1c0b7854d00d15446349888aaa1f1a4c29d8686aa1b05dc5b190a907ea1a4491393df035615ec371550b8e86) (q (ReplayFast.packedGroup 6 0x42ec56b418f83721cfc8d294ad06fe1f143d68d21031e2aac5348acd276a118c1b58d9f90b223820c7d08d14de29540c7840b18ca243e0ac8dee8e7f0dfc3e287ad1a421cfc5558acd25de4ed4816473f8f8a0dfc69083b7295a06e439f908d121e2952690c5df0d723e04a10939e921f2a744578aed1dce28e41cf8fc88e7f1eb4018873f211a063e569898f13aa28545589313031e2bb239fc5df18ca4e7c7f2847502d205cc0e190210712184c4398d9e86ff1f141bf962f0e7e5334690942c86ff1cfc3d69653285a1aec1bf473faa9e1f140dc87ad0e7e4d5c48785e52376191c281906126fe2becb2acab5286e469a9bfd5ed295947a62778ab0921f4dfc5ac473faa9e1cfc8f4890f27bd4dfe1bd961315ea2bdc9bf8aaaac27568c8468ab1260e469a8f4d54f0e7e47a41bfc50106fd553e3d696530bca53348b0837f0e7d533633c931d29d6423497654a9a63a50baa16c1b90f8a1eb471d965316b246943d6943b285a4ecaa1dd4ad211a2af45558a69159a4ed42e4846306d714345348a091392260c7cd836aa85b1eb45698ac315ee2ac42779365203607cc2d690c29c77179434586871b564e4a39fd1930f8a06e43d68e3b0e76594c39f8b5927674ecc8468abd15562b342e4911b8a1a31c47cd870122354ecea56934315ee29547fcc7511da11cfe1db88ab1dca56b48f4868b28c616fc9d9808328591cee8c985e50d0e219c6d5876b0c7e4a4c01f437f8f8a1eb4349837f26ae19e4b17888716b119e69ab888729d50dfe34981b90f8a1eb41bf8d212c5e3fe41e4837f1a424f7c3d681b90d261f14b178ff9061622ac33c873b0ed621fc329873f009212dc25a95cb05ea0972a1bc829161950c68469364a76b20a457b47418ca605443a0887ea70b1a444d980bb02f24ad604294308e771f149ef830b1156219c43f86530e7e012425b84b5059e572c9aa873b04b919e69ef869310c221942f685eb2c4a19e4a57882104625064a1b82c9059e21249db92b529262bec9b1cab5235e2b5a95ac8ab095d34863e2869303721eb48ca96532c5a21e4439864b1a424ad4a49934f95162bc451e8aa114b24f047bd533b8ed61794902863f2312169ca1d52b5a6164a243b594af2c5a192c95a85571b5615ec0898069193e43140d592cb861212da95ad62d0c96179490286910c7e067c7019189088e4edc2584d21ac5a192c024930b25121794433873b295e47ec05b840c8e77088410b8d21043a1fa42d194cd04ed0dfe3e2869303721eb41db837f0e7658bc7fcd49316b32c3457d8ab516b22b5a71dc32d065e52ba487c86110ca17b42f594af04960a64a19473ba32a594c98585e5251256c439d876b295e4a4c6d591890b4e47e239dc86726aa4ad49da911686ff1f141db87ad26764f7cb1786bf11560c2c43f8ee50e761cfc02495ad259612d425b890f08ea572c29290c504760dfc71d886710423fe28b6d16d149d4cee3e283b70f5a4654b2985e526164a24ad8847508e6445c2ab920523f2169c31f530b8b12207a5c0c3271cc2219c10f95ca83731f140dc87ad24ea5924981865f26664c3c1bd8b8111c2568a93ac7c50786177c93a902127920d5434384f9103e184490652758f8a59241e185df2a2a243c93a8e6f295d49d6aa6832901be4d8c913490f9376243c29350e5895a22ba7c0c5df0d72193430947f1950e2c143ac95fe87a31fc41e84b51973a08ec5a84f7195a63c3e9a193132615399655d8ab71a9f1bc4816478f95a64d0c55891ef15d9188e01f8b9c83731f1431185e503722c3457d8ac710522ad43c791a70a0646eca75478f8f8a2ad457d8751161a20a44ee899715160cdc3d6878f2c5e29cc578831921c906e631194ad03722bdc41487c515560f0c57b87ad2c5e58b457392ed10e6222c2dd8c0507fa21543938f81152d06e60dc9357211a56946f68ab083731f141e194ad0c461eb432f962f2c5a192c3c7908d0ea20cdc4c789d5142a2b0c558931d14de2bb451c84ef1bda118c18c8f0f0372399440683fd081e249c63e8f390c061c84120812506ed1e3e3e285e51cde0c8c4338769295e4a4c08a8dab0a462e74348808504ca4d3c9e646238c462b5c57d8b0d0f5a20a48d78ab48c471eb431193330c461eb4a544623acaa3dc455e8acd0b922a045048af71392260c3e287ad10522aac2868c711f361c0488d933b14d2118c18c836b9a9e188c1b5878ea23720a45408a091392260c54b9405080a46746028de31012201c3598c7d0f1e446c1ea4f718ea252b484695ff2cb21f141e187512caa1eb45698ac326862ac498389272c7e3dc432993851cb2217c6f188212a9e1fb493a538586460f0c08380d7173a09941b15275a5ea1f94b0582c124e93dc619183c3009256b473788670ed24e149e3901f01823dc29c2c3c32b5a11fc1278b9d2b964e14b09563fac7e301ab2cd4ad0f8a595499d9657a11a4f163a895fea67722ac1e183231dca56b473788670ed252bc8f4933b278a08dc06d8068a3d3019403385510d7647a467856558f5a594eb258afb158e524655a84ef29215946079823b173a29caafbc0132bed593e11380c1273152b6a568a86ac97592cb1bcaab2c6e2af2b26caf715ea4bb46b5564bab465694846898f142a16f457656498c8658b2b23c6f11d3559168d2885e9dcb194c77256438ca6) (ReplayFast.packedGroup 6 0xc641cc8b609f7b3f3c7de4f5996062c343d7864b2921365e3db8aaa8b8317041e49571079232249e083c907860edc1e69601211a57f22e0cc890b8222bc9844c89a5e22bc22e0c5c106fd2d2e6cb885919f917068f9933b1516265c4ee8a1d158e2bec586943714b21d443d783132ca252a451e80cd0b8229cc1ca885f1e7e25d4644822b1e9a32ba2e0cac7151659442f28b0d15f628744ee899729d62ad47eb91610b821fb440288031696464c3438d2f2b62155c7ac847321652d2e3498b4aaca34de456b533ba3e64cea4efc9df285d52a60938bc0a677569435494ad13be52a28f9d1f32c962a2c5638afb15ae2c343a885c910be34f461d83192ca147cea6691f31c760c8c39d51f38bca39bc8ca930b251252bc1948867267615ec371926123e55696ad28abca7832a2c55093c1078629647bd83cd147939fe3d98e7eac8343e4b205571aae22c0ab2ec28b11f1596e3d98b98acb30b2c03456418646111634588672ca6453c1b08237088943e619185ed0bd643e4b208dd2aca702bc0cd80eaac930eb4b244b67861e21745b3564986460d840d480eb00364a4c08a88450a462e7417a808508fd2d9e5b38360ac7f2a346928a26ac6f2b5c98b8d0d1569567e63b8a24aaa725ac4f885bca93f30145475309824e21f20c7d3172611049e3e2818f024e177c6dd86c310e61854632861303360d545a194a49b8329ec5658a911ef628b26d0c50d0b76368243cca4f0fde294a2cbc19d0346370434685970e91049e3e2818f024e21e445286bd19a62264167900b1bb2110c40e946f833a068c884c68d0e92155c2df500b99a61af46298bdd16e6160ca378cf090f3402c093818f0f8a197c884861d1c7658b43498b5d10f221cc3258049293e5804afe955326524d1a953ca5115d24a9c54c5553ab3e554c53f8a4d14622a542319608ac6b29e45238a8f272e28acb04c3ff171d58069ac9344a93f2d743638c5117ba0c2c16695d704ee466625b93b7037e30ca884d00b024e46940c787c50f5a34848cc8a83130e27345068abf15e629ac5288ae9159e2ab423185c91efa3e6c54c885f07fe0e4c75b9109223e115c85091d4a3334694690901b2c6d348657f8ac315ee1d44690500b8f8a063c1db91990f8a0edc8058369024e063c32f949f0c3a17947cf962d10e6379c3498b5d2a9e567cafeca971502293c5738f891465567eacf8a832b8329445748a35153251d47bd559f9f52554c5548a4d1a4a28c2aa9c0492aa629dc522948914523dec546555390523f5c3f6889b200a572a7d4ca79148e2aec5478f891f51553e5ae86c90d8e0edc6288bdd0616575c25b847503ed527ea4f9547ac6e2bcaa4fc7c5076e402c093818f0f5a527c5418abf14a22ba45679315155a172427785bb1efa2a64a3a8f7b146a0d462ff83510a713df662888a71efa1fb41bd8fd6a93f1eb480dc751105257c49f39547293e4f4c402880309de16ec80d8a7b12ee27f44de959eaa8f2924a6cd6351489527ea4f95f0a7cf4f9c554549f8ea24f4c7eb93e7a35e2b2a9e9ca7726f22a92805c12715862bdc8058a54a333229435e962f2331402e57f8751150e0c4c55887c506d2063c32f8d210c3a1794b16900b10e603346f392518d26348a690cf5515a5049e0c787c50f5a51fc0938d21078649449e28abf15e62ba45358aad159e4c5427785bb0b9217fc29c945f06a33e3439280c1008a0d429e2c337278a4f9a690c127150e2bfc57b875124a257fa093c7c5031e51fc3d683ad1a422bfc55f8af315d24f4c5568acf262a13bc2dd85c90bfe14e47c6872501820114079812703a2053451a547f914a1af46698899216215f42c1946f2bf94f9e9f39332a8430f0c62888a7189a56f4ae08b5d17e2052490653c5a78a0cdc8fa88a52c6e4f9e414883714f646bc53b483790521d4429b878d2be21e243c58bc7106e560c5528a5f2c12341241bc4ef173220dc3bc82b904020c6447c885ea78b2a1c9e28af6a4a31f141e1818f1c7658b436386c916ba192c85893e69a431f141e1818f0f5a4f4ca108d21211e229435e91999dca56b46f3508f86f64c0c19b933329b22d44079963d0fde44ec3c695f10f162e1c689808b050e2e5cac18aa511f21882690d42127a61f140c791f5114a586c8c984fd2c6e063c3e287ad0ea247d4b0d88a51a420c8c414878b04762e7484781c908fe021c2e1942d0fda20548cc9250a85b34bcaad5421a7a61f141e1942115ed4f4e19187c5031e1794b168e0510e647d46f38d190d8e1b245ae823727a550863a887c5031e2b0c55883230f5a4d0c56993072c7258fc85884410d8e4ed45b988a51ee14ed69a98cf0a4eb0b3490693b506bd348619183ad18a2229c626858922b60b345ae418f831e2c0c57f8a8315e62004a3f818f16062bcc69087c50f5a0f0c93a8afd06f6554a9dac0b101d53f2655f949b1a3934860c78d211f9229429cfcd1315593f260c78af3031e2c0c5418c6715fd34863e2818f1606348457e837b0f5a2bcc1e195529a433f240c787c51a4258bc5674d21831e2afc5798a8316063f2455684ef15fe20043d68d1d0ef21a4c3a78d2123261f140c783c32a66527c00c832726ff08cc6e94fc9831e0dfa690d19d15310dfeb008b02831f1f141bf9649031d1cfe226954686d708a40d8418f831e06e65868afb156a))) (q (q (ReplayFast.packedGroup 6 0xaec247478fa34a59c474194311b82172442f8751268d165e85c8a86812b02542cb864b2c59165e2e08597114a1fc41bd8e150f1e406e5798b2b95d22bfc57e968315591e3e3c7837b16562b445658acd2d062a92595c78f1faa1724595903b15561ebc8474e15a69a38545418abf159e0c4c2e491989c2b17042cb88a5269a38549818fd527a61edc80d963a9c2b2a1c1898e148fe31fc45418abf159e29ac2e4924186324666981885e8fe317042cb88a523323d743f85199a34a4e9c2cb85c1114a466270ad34317562c1225ed1f301fa3e3454a4095897a025470a85e50d161a1cb298e3b075a0c8c9cc8e050466402e26d876c9c2b025425e8e15075a0c8c87c868b0d0e219cb2984db0eda08641b14e158b82165c4528095260612f4453812706f659c480580672ab64bc416682c92bfe385454b8a69146647cc5664e15a4822b3c61d83c31c2949062e49240a01717042cb88a726060dec452900b07fa3bc497892c90b924cd4920d2412cdd4cd65348a3325de33fa920c7af20864902964ca911596298c5168399196949066c3803b0f5e2f1c2e485130a22217c18c831f0642288c53688b7130a1fbcaf48b349de34d0c5698a3926263bc2805c5c1012a12f444f8deb16225254346965317cd025625e85c10b2e229c92085e50d161a1c69a900b00c6461c0bc863f010a0252920c5c10b2e22944539303097a5a041db95ad0d161a1c69a900b00c6461c0bc81c507120c3c9d394312482290c9bc8a90a0172c4444f819d08852c462be881c897b17042cb88a5024e1a4c5ae8895201612f41e2961b17820f145888a83266e2a145d58237061e0d7a588d3031faa2c44567933514d52c461e28b111ebb4f146cbc7af1b2d2c4657f8ac326862c145b38baa897b402c2cb85c1112a2d7434988a5114e049c25e85e52c920dec58895e315012c461bd8e8316223d749648af3273e2bf2964d68b2592597454b52c9a6060cdc154968525915a2eb2e8ae6ad0b077c39385bb1556597661d8d870476140c31b8877009208dc13e52c99446256c4d08a3714660c643f78b870f5e217cb2e877a9ebb0dec55f8ac1157a1ebc5b4c7ef2a892c469818aed131e285457f8ac3153a28e45828a6f03be0c641cc8f5d1b961c841b791130dea2da225ec8950d921a4c45288a710d25a14b38837b259212f45885685875a0c8c87c886706c2346407544bd9d06581c567897713fa26f462a8ad11522298c5168acd1336361c3f78f7f06320e64120837101f203d4121809b0b2612f459b5607ac0e2a54b3fd35114cd581e2e486f11f1a337c76d87210c3e2ec42d9943b03be33fc52e543b946a288c51987af2c0e266a588cabb156e2a3c5888a2aa5932bb454e8a39262634aa805d00b0b82165c452930325923e7c9a68d211faa5a242e48ed115065a1c5404d21950e0c4c69052c98b82165c45288a72bfa402c1b48b5d05521a4c32f943b0c3a0dec96495e394fe5a1454352c986f642e49818fa92b3e4b2452688791fae2912acfca9515365a0c54652c986260ffc229905b268e27844ad89a1146e28a43d792c8a877567cafe9431217250ec5248a4d14422c44521543ba6060c4c920896b1362289c54d8a990f5e578a920c4532cfd42e654e84532689402e2e08597114a049c80583cd178246645418a79150229ec52090b914b5466698191a510be57fcb458fd4a01717042cb88a52606229c92045978b82049c2cb91672331165e35e947f19a62264167900b1bb2165c2215199a33217040938de710f621f444c889d059e179440e943b1bb20f1432b543b8796195a8ccc12728764662b45c5c92d132b3c5669687a2e6406a8ccc12719c21704093968716ba314416482cd0d8e2f741e495d7233209e2b43d30324835804afe968106f6490453f9685950a29dcb41c7ef1fad49061bd85e52c023a0c9a38d870a064e4c31f869101e614ec7bf9240ad034694b3894311d0659fe7aa8dc0ab3f29e453d959f148159c653f8a7b266e59c26e0cdc1149159f647881649c2f385c55b567bac1229ca659c1df073e32cab3cc8ab17dd59de3a7967590be34445b35673957e39965618e65154532f62ea8cbcace3296c51286f119fd59be535931528bd399641487b71cc95366a6c8a4cacdb4c54b35cd27155959a698e8d4caccf35345245665882a0d2268dc6531a35598e3299661879a220ab2fd30907322882b2bca5b23562892b20c22706cd23be4778102ac5f301454855b181ae0d82ab8d4411b261fa2a1dc3cd10f950c655d8a8f148e4ece7c48a2aa6cb06940e75351a3e628c288dc6930bf517062e0911b26a217948dd850315f659545815351a23606e60dc8b02a237446cb1785c099730c6465c511b8b82049c88d88ab26a22bcc5dd8aab15ee1edc5408a69063250ea9a8d351157e170488d8aad09de049c9b28ef79156194c77b5365959e2afc4558127146a30245f78a50a6a3170488d88ab024e2eec2e0911b1156049c8b9935111060efc1e591a528764d929a8c6532861446ea12935115e62bdc56685c915561edc88d5351a6a24ecc57f8be315314ece2e081272cae45ccab883b72766220439e86532c8155c609393b329530eb443e53c1a11a4d0a99dc1bd03e9017e113805e97b32f6455551f3889a47ca984c393072a289a978ca8f14564e5c5308ab723e7) (ReplayFast.packedGroup 6 0x22244008af29f7b1d4442c8fbd1599348642d87050dca0cdc69086bd114a334c44c83fd059e376422181a326f22afc54c905b146a194c94c5379914a1d4455e85bf0e9a194cac3875110b23ef66388aaa9a43216c38287070e36197c7de8d21130e28346b68a9916060b4ca3a8c05233a1ac43598fcf2916234c48882ae9a43197c372871b1f7a1d446908acc92c32584650533da94a502c372933d281651fc382831327824de48f88fd51eaa56b65528ad32b2b2b34abdcd1315a14de645286bd1132227416783fd066e376422181a32af616fc3a6865326f2561e1898a9120b628b2abdcab7158620a46bf8aa2a7830c4cad293c11eaa2b5a9e0d5a527824de456653c186264f0442f554f952e416c5194fbd86262a3c4fc8973158e0ffc6028453233a15cc7de547fa8161b9432f947f10b2216caa789cd15d22afc4c38acf150655eca998a9907fe51d487d8f8d0c3e0f5c1ea84c71f4a3efc1088ecaaaf7553c55f8a83288a3534581554f8ea21b9473d4efb90b23beaa99d1f1260551fea3f94a5959e2afc2e48ed1150552263478d351f4d513e0098017289d51fea0586e5267a399419b93792d122b4aa3dc8232d0551be0098017002a2532a32cd0d1561517e88f9018a8a70e7c511544f802a268a774c39319de0d241148ee8a877006c00e8334a8632214a27962ea83f31f446788b311fa031c117834c88a3114458d540b812a2c04a05940f8ea22be2a05c09527af2b149eb8a88a813033c35585fca7af4de456a53bd900a08ac5cb4b71804e2dc2172c83905c9455e8139156a70b1af49c2537da6fa4d2a918c019246141664529058a1f3179487c535b86664d6a99ac6c326694d863879360a033023c80c52b7839a4ada9d3c8172b0d4b2628e92c8a54f1da49534f7987823de2337c5cb0cdd45266769148a17310b485c52dd86e2040407f92dca3ab44ec8ea539f900a579a8d7c7bd235d117e42e845e9b2348dc6c848cd919a01a28e5c1772395258601c8960a70b229caa7537d8bca5022918d23102fd416632690589f33144c7cc49afa27626ba9b9c7af2bd14dc667695d691f3009c47c535b90c6502a62cc32518b14cd6a07906ea64717749b850c5802e431280cc023203144f6151913ca56f020c95b521d80ce4872852c325214948be033922ea5ef1844a5252c98eca4f5a960c5f126b5407e0e6901ea54f21849de525f8bd651ea7bcc5dd2581096e12d8f78a3fb0c2caca51eb8f060dea8f0c313283d466697b9192a2d30c9c9915149859e497a66cc76719b1351e2f18d46a233177c8fe50b9864645a2653c49f194d3dde12d8f76a11f1214b2f506f8d8655ea58bc337162d3ea643094529f430e9c9be4f71810e47aa7aec5652231399e1f394648c6718cc7334e15899a41ba676c2cf229117065a98c7d166a170445949d3a02e13d23c7c08f0122124a39dc6f303ae1c822e0c82d047e1e2a247c82d05c21e2a206c82b16690d46050945a812b170404a91f1091e10341a885e51cde47d4b1688770e7638ec5ae8895112238543c78f5d0d26192c67689d29ebb263411b832906bd33b671d86932c5a21dc3258f5d155a2bcca9984ef10c633b27aec5e5024e3d7454b968514653d762f281272cb9274e55d8a8f14564ffc370478f8b8202542478351081a1cecb16864b066e47c45438ac315ee1e3c51c473ba3ea0c8cb0d873a8f1f2ac42778a9d08a62bfc8b9875113aa263c71d8a6f0d262d7418c83990bf60aa44e98b98881b170404a848f06a217948f8962d0c9657f42cb878f150629e453f8a25148229dc41480cd09de3f5c30187ed0d261a1c345889f26e610323c7c5c1012a123c1a8962d0c9647c4ae0878f06d2170404a91f1091e0d44b16864b0b2e57f430e865f1f5232bc4f58a95149a56145188c1387fe416a4f5c8291fae20142dd87af182632c44d289e5148628840ef88550e4e1c944f582ff1e82478270ac5e50ed2464c2ac92891c0a1b249c24cb190521d447eb8803100a13bc3d78c13173241b476e8cb0995f52245548a8d148a3dec514478f8b8202548f8848f06a258b432585972bfa187432f8e3b1d061a4c5ae82a9254e469441487510f5e217c5e38c3b0f1a410c3c7883709de2e643bc8201100655f447c483795522a345228f8914511e3eb1a8fa8891f47c445286bd28fe334c44c8dd928de2d0a1a8c5c1012a47c4093878f1ee220dc5418abf15d22b3c98a8aad15e6123c2dd85c90f7a13bc1e28350906f170404a91f1024e1e3c8fa963d091e20dcb0d8323232656e427e889321621104a16855119e202142e148379eba3dc225ec4bd0f6e4f1225ecaab22e620da247c5c1012a47c47b881270f1e21a425e848e8f1f1e3c0918caf2d1238544c389cd157e2ba45289315155a2bcc2e485bb09de1ef4295d0910bfe14e4809852a9c2b5a24b438abd25de34866868aaa995f348452a478f8cae57f4929878e891f123c3f8cabf159e4c5453585c928bd12f62e0809523ea0eb419190f92c361a2c34396530aa242c41b0448f90523a0c978848f12ee27f44de8a911596298c62a8acd25920c647068f4d0ea210042018caf10bd123e4149607091e289c25e8a5c891f59fc2e48fa110521bc47c690ff0d563b6c30f8bb10a261444a1d81df23e6261407b8a690ea21ebc42f831f1f6a22ec17f95e9119e)) (q (ReplayFast.packedGroup 6 0x12f4289842f26060c9498c8227046e2d7449c95130fda1b9473d8fd50b92187c3bd93070f5e426e3de8aac9a1321a425e8513064a3424289862310d212f42178325263208dc5ae952118b224e42c3857d02ea160c84d86872a3639b284dc869097a05d42f5936d24ae1a0400f89410f5e43027acc17710c236d4ab686909ba711e40888c069a1317b4433462390d212f428986230e9e21843b4876b119a22bca1283c310fe195c7ac964b21362bca466c325085e2334aec8e41008201fc03e803f1a1123365ae8939102a2332311c869097a144c3118019226222bcaa3942510d212f419283c306c6374c0608bf11912332c7accf5915f5551e28982330c4544c621791688c4721a425e8513064a188ca9c955322620d7c1b283c52ca60fe46a9829b05421204aa3808500fa407c42480db25b601a2898d15d08561544aa394af0bda05dc5bb869122624ec2aa9c869097a0c941e182372a8e52bc2f6817716ee55bcaa991310e2e4ec4722956d8aa245725bbc81f26162ddaaa9c1770bda0c9492d95630d220f842a8956caa8f15642f593ed103e4c2c2c391931fca546e7458716a7db17ac2ac8d552a3651049f69160aa730c94311842f2a72053c1af83c52ca6219c8d68c170bda4db403e8480aa730c94311842f064a0f0c11b836116ba56ec49c9653102a233460b85eb26da407c24046239fee46b40208622aa672c3455a903b161154868ae806902de3162a6cc67d07ed449e3db9126a94b0c54769547fa1520a9aa0fc45505fe1242787c5bb1e1d4f9e19583869e1f248442a49618a2254e229bc3110726258468f4493873e077c392884d09261244208841308ba573a289c869097a14dc5288a49148e29345278a550b921bc430f85110a26257c4f28f8d187603cc11d8b6d289228fa29bd5470a6e2a4454c8a9d283e2a5437885c90c3e144428988691e1e12f27e4c6ab03b61c82787c9f112d63e3461d80f316da08eca248a5c8a6f507c7e4853712ee27f44de8acf15962b4c4148f0f1fae1fb4401880509de16ec3d78751173236f429c82290a0e55f434986ab1e82227c63e88c707fa22cc90f80469e1f2a9429bd41f1e1e14dc9f3546583ae1c929f3cae90de227344c38aad0b7614ae3de852a975f0c044028cc28a5713bc2e48c090a5514de78785370f5e20a49f34537a83e3c3c43484bd0f5e1d442e48bc70a6e2ebc6d08f8d1b0e30ec079851104762db452f9449865633aaa18d46515fd507e55f8abd15861ebc41495f0a81f0c4422c839325b94f5e17f8850a38f2264a90889a9f933f248aaca51149e471c52c4fc999123f2456b8b03158e2a844cb89dd143a455457d53c58ab213fa965c5590fd5455658685c9262e43ec30f85110f5e1d44848885f277a3adc8aa4fc9991250943548fc918de2a5a7e4d2cb159e3f2455652cba11a4b2cad1533fa32a4c2a974c3331c8a42a487380bea5cb0e4c22b910306e2512430f52cba252554a8d6c7692359490604181750d161a442bd8e4b232a1b8c1fc81a92396400c2ae801d054d400e2ac82a300f900ae04a87070e0a00aca1083bf11561b948629003157e2b3c5798b0314d62bfc2e4880119fe222451a83fd03e64b2a801d42128163be4ad285c91f7a324277cd42914e500ae1df88ab20c20c8c94883870e6a00aca424a0d949228345284dff812a1b9499f8e651bfe2afc5678a990b923be458186bd114a400c8a2924114d53be6579919d10022bfa6ffce65012a1b946ff8ef90d7a229444c91450fda4c0c1bd9003278a26f45488acd15a62b4453187af06322eaca2c8b971c1a0c0447c5003914a1af444e90b116e6451404a8707075a3b9487c94889df3502c04a8dff0e0a1c1c77c874f10b61d443ad875d26062a5c57d8a0913062724602919d08a61a4c35886b30fda2f447e788cf117602744a0832704664b9277ccdff0b92025438287070dca400c77c52afa84e2a5a801d0c524ee0bd48018b9c9df357fc6488a73211a29a26ffcab7157a2b0c6ff8d86897b12f49744d3d850209f4174825c9a172d7444a823706be0a0413e8327060a097225ed2af097a34f442c885b2a66342c55f9445160643dc5794d0ba55e12f46858d3c9ccb02543728e6514a134f669e8a5128420dfa69ec0950dca3be499f942127ae503c5788b0d1a7a03cc5ce823b18762beaa07d4212c954f5ea1093d72817568c56653d7812a1b94b3993c58b9231c499ecc9114bd3be604a86e51ccb29245238a0d8b923be225ec0950dca4abc32f84bd10b239944e68ae9157e261c5068acf15062a645288aff1ce6375c7c6861f21fe43ec07984c7180e29ac07f8af31f9b1d5c87788bb18fa23cc2008fcc9ccb12f4685c75110b22b3457391ef155512f604a92af097a2ba455f8acf150629442e48e731bae3e340798c07192229aa25ec4bd012a1b9499f44bd812a4abc7328e731bae12f46858a4915a6278c414823b0f161edc5524d0b812a39cc6eb94d9180e03cc68544bda55e399499e84bd14922b4c62a93c4897b4abc73293d7267a12f4aff53d78b9259129e0ca3319fe29a29bcc8e301a14cf6b1b94311eaa0c6452e94ed18094b9e8ce92e7110d4abe6908b01281e34849eb5299876a4aba690d40b0dca51fc99e8d21267d345620a8b3d1a2a31bc8128573283d34863728d212a663ef4581840b15fe) (ReplayFast.packedGroup 6 0x2912a48ca9715ce2bdc5198d91999e2aaa621c18f0c961794ac98e3b0d8e1b245ae8d91246e03ac2818c429b234c0c1bd94911b21433eacf8a9c9b232bcc57b8aab0f6e25f2621c64b00924e4c31f8119010607241fb8c43245e254c173825d219d15262f28d95076e38746c8854929371c34387862d1a8a51226c8c62f2312135ca24824b010115261db8e1d0bca3654195864b009218fc08b916b1772152426d92370102092c111927907f221cc33e8de697731a1c2d586c70b89083e425818f0bca083c6c88bb90dca1c3c08c863b0a06124e1bd9401179a0dec981849329232cac8b9878889272bcc4c189c9152e2b9c57b8a4f1466124c3c45401a6061eb43c4901a9773179431c8bb91aee0464348868b010a466a9a5ca99190a2a6a943c7ed11264a1a87ecaeb160a2abc6678a369b23063c195820f10960edc44087ad1c3a3e749a585031b222afc5e48ac09f3b1c34387801526c13876195847721f936461bd934b25ae56dc281869312fa36445e48b2a9b23294c5578d25146d25f6b198af28dc3526c536420f90964c0c1e7818f0bca197c1e68bc10f5a1b841bd944512fa0c942178e6110ce4c647448ea5044e08dc25c80f316ba548449c85610fda3644aa587cf293611641078af7172e2bfa107c851109e0c042c78545126e24248538b8d041e0dda4bec84b031e0f345e0837b288a1b843d690e10dba17944be88631c3a007426d84d109ae3a9431b80f329e23a1ca008f9d0fda552ca4d84592a2d50065ae8677112a0a4c1fc4f9d913e162c91b4e1d90c60deca2287ad0dba17943b6821904463e74386870f002a462431d80f3292238745ae8677112a2244a0090a89c3b51143d6868f1c3a05bc0fc815704ea532c22583e3113e1fb4aa5949b2a2f32345288a4d29b32954522947b149d526e5348a6b14ce29bca3d8a5ea9234c0c29d86831b220fec9f7887908963232a22ca9d2b3e2a5a43cc87914a932361c98c8ca7df29a453687ef14dd3e762f286370c724b5c291810d112a021c24083f292fb0dec0c783cd17821b843d690e12606179443383311d1225f438794f127de1fb46f588911b22552c0778f9d0a761f3c0ab868f050609d413583ed05f54fbe1e68ccb0d922d7433b80ef03f22dbc18293ef04e6055a6c8c37b0f9a552a4bec5e506623a2431b863925ae134c28c810d22d61b1c5ae8d9111221a4418283ed12f950a61888a20a2ff2ba4819d66b15fd3d665378d2714bd332e819889f0a9a48da5dcc5e50c6e18e42698b779aee1a42425c18f0bca212c1928e6f10ce46b446694af2ad205dc7ac8c030e1e4e7c00990ed054245bc8ae842b0aa22ddc3f3484b831e2ee4a128ccb10952ee60c78bb9110a3224354917f0ed21daca5794291b6a392c5b1542982ee300c387888b00260ff4150916ea73f11dc23c90c4a5af179431b8dab0d0d45fe5dc8885031e17948bf8cd725ad4db6176827ea5af1794a6194aea2ff2214644917f27d944c616784489857043c615507b8b0e1402665d0c10c9617945bc8e05235a1dac744810902ee41ec31c8c032ace45ba5dcc18f1996212c6448afb15422c0c52c8997143a27745868a3d286e03341cf8ab509de3f5c30186ab17724e7a425c84b218357848e3507b912a48dc2a8917c9097063c83d876b0ed2179402484fd109621dc74481771806170c8c491310c7618dc8b781cb054245aa425c76b0ed2218c42585e5218205dc60185c3226245bc6da83f512a60b9c38792d704ed44c644a9237112634ba860ce89008201fc4399278a0f7212c2f2886706622de44398877009234f44a9823900c6205c9fd95c52412155ca8b827e90970cac42583b7235a1dac7be884502ee045423c8c031f3f30cc1c54f7d807e01041c54ccb8246332c57d8b0314b2265c50e89dd161a1d443d79437156a322432cc4ef0b763f5c4018805173214e411480470cb255f2665c64b0bca43845bc8e05235a1dac744810902ee18ec601852296f3179419883331d1215645bc8b43112242aa5bccbd12b123592370c64b0bca3e7c087884b0e1a462431d46238b761b82289d4d927f5063e0c78acd15962b3c2898ad32b463df455245bd896e11c464f44bd8ea21eccb1c418f831e144c1df8869097a0c942118361018250842de9425293633722dec513031e5084a128c89077e21a425e832508460d840608ccb0a26063ca10942515f62c343d79490831f16f431193571912509465b818e8c4716f43118ae915ce2bb45bc91af1551188e2898869097a229c6878c5116ba0b241e488a71a1e1a4c21484b703a21bc439045bd8a2647c46449425031e21a425e907b0d5217242de8a5115e629ac18890f68b7b50a43118af7142a263c2de46238de21aa484689831392188c527507ba3e232241d9907b1871063e0c7942498ab155c9bd868e831f17240c7462386223b12289c623159e2adc8608ad10a262b5c56687f72261144e3118acf21822b443ac8869097a144c192842f15a62b3462a87ef1ac64c62860c623159e144c43484bd2182502a898cded1549430689895390ed2269c2f688cc9a13342457b4dd5863a22ea684caf315ce2bec5558dd515e9188e3118513218234242898869226212f2684c6230a263424860d425260643041e185c92cea063a860d4251912511435495329a13188c684876d10d2)))) (q (q (q (ReplayFast.packedGroup 6 0x45c236884527ce0cac78c85e50ff238743448d4528d2154c28c86910d0e05bc9c286e30b0216142d589bb0db9342e08783b91f3e3c62684c47f2909310e5818d0915f5304eace83f893d7136c26b89ea975f3a24084863a96ef222c44495f30fee4bb24f5c5e527261a42451caf1147a2a848c18a7290970cc47f647f9876e38747ce83b71c3a526a370c5e50c6e18e46d58b768cb30c447b745db94e631bc51f44c58f5e410c5e38f4d0b76449c69384ef056a14e439282d70d56406445c4493878a2f02244ca7f15762a545188c1314990e067268a2a841f122432f818f041e02543728381092601242a4870d0e1e4314a128c89115e1794a8689eb098a39bc1e1887f10fa18ac1bf87ad09de1d445cc8b9f044e26ec03f832906be0d8c97a81a7018201a430195cb200a5262262c9eb2c0219643de85da892722bc30e81230c960f345f88883191215243d687c7098912261c0820f012a1b942448c4309261b841bd87f92035124e10780950dca0e04244849300923a1c0c785e5109639bc8fa83c310e6342c69e822713d62ebc4518aff156234263a8965a91470cdc4518d09153234666678aac9a1345cc3a88b970efa1fb426f942c914728d48b988a293d72bdc4f58a3290232a3c515839914c1124e2448381031e083c04a870f0dca179440884930a0618ec08c8c631a323812657ccaf14ed32e687e8a9a902312241c0820f1022310e53f8ae9157625fc5028a9515ce2bb45338a31155245cc3a88399063220ec42f8c3b222648aa408c20f091202547438381031e1c3c372884b179a20445d7c989151d20464088a9915fe2ab46678a3490231eb43e38885175e2a1c57b8a9d287a28544c78a6f156228e43a881df073213bc5cc87791f923f8c8878810975f1eb419b8829114627ac3a88baf14ea26c452e8a8d19223f5c61d8805048223e45cc4baf93d617940ef8d870a0618ec3908d7718c61a4c3478e050fae32e24f5cd91152d228e4148a251342288c5198baf1451212e425963514c1212eafe96010cb245cc2ed465998862a622edc65914ea176c5464659909627ac6574489841e02541c086e5031e179430e865f0246192c1e68bc10f5a228c370837b20365004281863b01e6196419b87fb09122da65738aed1552344c57547fb957a2b0c5b48ac089130dec70693030f1a51142448a8715ee2ac4582831909de2e6442f8e790ff623e2244c37b1c1a4c0c3c6884b0632331c6848f6d155616ec24491269edb1fbc5c38b97050e23e442f4d099e221224a6d465986f6406c3708659288a342422c8c8d14993cbe5478c8d148d3426a228459191a5362451c7ad024622142f2861d0cbe1f1c32c83371cde228a65cc3552859228e3d688a314fe2ba455d89c515ce2bb45338aa90ea230ec2778c9104821df43bc880511f1228e3d688a314ea2a3c54c89b1153a29745468f6d152e2ebe27785bb1336213c3a88241100a324447c877c91471eb44518abf15e62bfc55684ef0b761c9429c8f37175e4062451c7ad0bca228c55e8ac327fe20a442787ed1b0e0d54281863b137604244d148a38f8e1eb44518af7142a263c558875109de2e643bc8f3721f65602451c7c70f5a179441488a30ea2361c281863b021200fc5cf89ba9147410c4c18aab0b763cdc87d884f056a3cbc409484b905229dc4518a808cb3131453f8ae912fe281454a8ae715da299c5548a4d0ea230ec6c3883b0a0e1cfa262c4c514ea2a3c54c8a9d151a2a5c2edccb11485131632c8abf12e626e455e8ac314c2291c53c875118763b44120958b1b0e131405585da8cb3469432c8af328ea2bfc5358aad14a20e4c27785bb0e4a14e479b945e8cb3469432c8a8715ee50f4b0b8a1513aa263c5378ab114aa1d441c984ef10763e1c8818f5705c22cd232cd1a51052212c8218659148a293c451c4ef0b763cdc29c82b520321c9232cc45310520ffcac583d50cb2320465c8cef1c1a0e4c0ee80a5221e06c232cc82914d226a44b1865914bd212e4148967135a27b453b8a41150219663a8865887030e04457818f041e0254387870d076e43142a4824f109618b443f4381876e0e040c7820f012a1c3c38686e51a12192c316804921321eb44518bdb97b630cc6035099a19e093c84c838ca19f351493c4d09876e083c1c0818f012a1c3c37285e51f3a220443f824f26061eb41bd901b0f12140c31d8115021e228cb0d8323236a219c119876d29ea136c34748a380920dec80d95fd0b2e433caea90fc8703063c10780950e1e1c341db83810c5a228c425c38b071a218c196832f08fe0bc417c92cb00fd0e061db818f041e025438685e51f3a2204127884b070239bc1918bdb235a04547be4381abfa165c8cd8d0907022ba28cdc381153134261c08c43a8ea28d45a4ca511ef62a0a1c0c7ad0bca20a43a88b9f0f12140c4dd863b282e0e049be484b821e4a6431d82f105f236ac8c487ea841f083c425854896571a448cd868a8a933424a66837b1655083e425818f0bca564c1078549031e1b841bd901b0c96310c37287f88a93212c0c785e52b26083c36e85488ff30dec02493032922433c8b987890f1a383487e87f9157626265618a2b27fe320a3fcd4511b961fe45768d1315511fe68b987f9178e43ec4c48ab109de2e64283877905722d224c4d1730fde51ecaea89890786) (ReplayFast.packedGroup 6 0x63c10c87050e0e088c45581b90e5e1aec35e93df218a0c1cacc41b9831e0864382870704461ce445586e51a1e4314a128bf508de06e46c785c904ea33fc2de427591563bdc1e581f30ca645d413a84b48e7322ac830846d07661cd425a93e705d25212111c18f04321c1c38286e504461a4c33b86bd27be43140dc87391116378c1fe832518251ce6195939f2151088e0c782190e0a1c1c37282231a5e2d1c862942526ae2fd49878d8f2a52251c2e4832507fa304c67f816f02ee16f4a4b83c50ca62fc4440873904e645d25a3c2190dca34bc111818f114a1d245a38fd52992539c6898aa514be3e0c5144d2f84321b94111818f17b250940dc8de31b1e17245fa8cff0b7a0f1432983250e0e46b427e8bf10e6e1ce4440917504e64c648af83fd1a5e1fb44a34de397ea50946c785c922da0c4442f8fbd153209565798b3f15fd088e0c782190e0e1c141118255218a4e7c9ab81b924ee54a212ac2230432063c452889d11323b9491b857d04a936d619583b7289230cc1c442558656063c383870504aa1a3c1f1907c84470cac0c782190e0a46b45ec939f044636b43b594d297b32294860494791124da212ac5eb0bda18cc92f951f128d088e0c782190e0e1c141958d951fee46b434082548433063c2a4822326ae06e45df818f043223442a494250372088c45583c910fa1eb46da8bf526064d5c5ec8af318d62ab25eccd8f0b7a0decb098bd89b6b570c61c800f0d15234645587498ca64382293c04905011266acd8a62844708640c78549044606e434986bb27be109caec84990e9221843b585268e93352c9f94499a7be576470594fb0a4d088e0c78549037208644558b63232652bc198822317ea2344225847108de43142ab868d17120f8c410859d0e9207cc24c96530b7a0d846c78c1f148a293c8d48a509b1f502c56748d196c6464ca578331031e50940dc88d12aca382c2c183fd0846542c32985bd22da2c861888b208b7b28d451c908d1465088e23683b30d1108662de818f0a9206e41118d8f26ae4d9c44383fd0d262d8ca95821922d2378a10cc32516c61a2c343816f292e219c10c900a9b1f06e46c7886110ca17ac2f694af054636d487684810fd644f43428c129b6b17b42f5886113b6382c34283fd189252ea6c7c1b91096149c1998b6310ce1a4c6888db48a4f52bc3b4855923261aec28089cb137658542934223831e15240dc8ef926ae088c2f585ed295e54ac801936684473be40c7854926ae06e42de8d95044611dca9583ad26ce221c1fe86931cc21a1c9f0876c8447365477c9593031e152419581b9200a52bc111821f07f60e3c6c793e6a00b4d5c26d8bbf0d0d3be6195818f0a9206e48d68e9510c217b4a578ef9273e155ca5d87ed1f922224801c3fd22d13f268b68b3d1f3f4abc54c4ef98bda52bc43089db1c1605bc34294bb2262092c4f14e95865646b442594af02ee558c3488557273d378e2f585c724ae253c4a6801f134e47ac5d5850d0f6e378a6c7c3b9001d251e4a7894d003e251c81d89a684ab219412a951f076e3df212ac9db007e0952658d357110d16f60c785490b7a05d45fa81b91962397c9819367110e0ff43498b63297a1a2caa1854d0b8e2194032807d07f20854a4b885f062245b2658c085010621240c7854911f22ebc6588d8f2c4a1aec35f93df10960a6ca57916f239645740784d8f91f205d45b193530d16407c8018865227a0fe2658c18f0a922ebc47c81b9010a020c424865319621a4cb1293df10960a6ca578d1122dd32c60df808526a640c43a24bf59df229aa5accb5916052ebe47c81752ac6276c03e48f9810602149e245bd82ea0cac23c8bf507f642a4ab183f502164f7ca8994b700fa400c10d954313c601942244549914a1af466991c71a1e10cc91b858316e61d243a194bd0ca607d21bfca8f2ad62b1a107c0852481063e1bf818f0b7a0254387820f0bca15244538c5118a63b3c74a88f916ba33b41648d8e91f3227421d8b1129110dfe10791f11f92063c2de80950e1e1c342f29425218a0f241bf8e6f175e23e443183291f3e52ba47cc3091cde0cdc64491ad10ce52bc3a788f90d52222c44383fd0fda0d841af80db046e3a5403484ad0aa20be48fc48f996062a2c4ee8a7315f62c3455a9437192245cc7eb899b100a090447c8c42975f0dfc10791f1031e16f404a870d0c962ebc4318f9f27b50dfe10791f10b7a4554644942519621aa41bf8d4d295932c65818a8b15f62c346588ab4975f17948d688670a461dac5d74fed996e29327efca5914e628f4a03839506dd3f2610791f1031e16f404a870f0e1a0ecc8628473108a3f7ca5791ad0ed23e7e2ac93ed267e52547cec0651f0f018c40f4f6d85ee1faa419c833157d38ee4c589d114222d526c8c983139228245aa4b7787fa2dda601c043007e18fa4bec37b12fa406c8d38bc9155d1fe691183f28b7b063c10785bd0ff2300c2a44c8794b229cc1888a5914e6321c51e4c03831e083c387870d0b7a02f42f2884b1912431423782a12ad252bc3b48559169e1fac3f68821196e2bec5868fd715691fe60c7820f0b7a15240c7820f0b7a1794425818f0bca45843fc820f1c764cfc6c894af2ad205dc238846f1806445a6c8c9eb2a3916f61e488a718a210a46878ecf16ba4dc418585bc8ff3063c10783b31872)) (q (ReplayFast.packedGroup 6 0x388a107ca9514ce440c52641b98056083c043867b10c21d943b38763010205dc5b186910af606e48ca86e3054e06ac8b741b9841e19ec430802b0ece1d9404081770d22167c2d18b630af61d8c0438085037248dc8b78e3f1c4212043e1868584a61ea233dc20f037200ac601801d0662392c89e846d23f2171c8cd84fd10322ddc8c18e55046a084c10a83f923ba1a1433d91c6a30719e4a7595f329da59343a98d1f2305466e2ab919aa3f3300c8e5c331262200aa8e1c753104a1f328cdc83f1711392e601833110ce44f43da867b1c9544f60dc8c030056083c0438085090209643e1900aa1fb168c2cf8cd89c970cc43638b5d246e35a614b83f8980706e4601820e9acb146c26e4c03a6f6496c43395230101083e015820f10c21d8c8fc90fd02ee176eafd8d68841f00ac3e181b9041e0cc400e8d650056445c2388c030bca4abc015911702ea11c4a8f833108960a8c1fc85db26a633b43f445db915e00ac43e83910bca00742a8915d0a421e9c11d85db06de216c7d4831114aa291c8e18a588bb7297453994ed0bb5300e6bd9240841f06e4015820f08e211bc6019388841f00ac3e1820e9807359460185eb0bda179403e919a980700ac6b281b91c9605d40bb83ef1806464c99f8b4e9c9700ac6b281b90d221a2c2bd8559267e1b8c9aa81a9239601f4601cc032279083e6b281b90056445c72582f7041e4bd62f585ed24ad083e0ba802b1af6083c34884d326b5392e0ba88f900fa17b47255117a07630cc5be87a49c9700ac6bd868b0d22392c2bd85590dc6495c0d483331826472a6b2c02b222e00ac3e18d64a40f0be44234d65805606e46b283311c0a00749889207255f148417b525f904a3dfa903c331240e58ac151889f07f205bc5a14d65a4b61f0c6b2525b8bda530a6b2d2570bd6219c91583ed0d921a446b284d305ed495e02080430f4d48ae343868b02ea40ec2698042a18b2bac8628b049673146c59c51f9929a00aa66bccd729d635c4b2651eb961257cc44351c78b1616742cc87aa96ef2ddca754cd799ae2b028cdc5eb227a00aa66bcaeb13ce2b423dac8a71a1d06e601581b90bca466c3da9563267e45848e391eb1236335a8f5c02b037217943da9563238e45848cd933f23d6335e66b9195274a49f426e857b0dc638ac9cd82a6a3d7558c2f28baf00422ee600b801518051ed601581b923361794363923723d6147c31f87b5238e2ee28f5c6c70bca47ac3b18d69238d47ae36385131c0a35a4198927d0f860bda8cdc5e516c61a2c8cd91c78eca1d9c601519b90ce3654198927d272506e601581b92336218c3b28767010205dcab18b6321522d728d3d08f1941466e0dc802b23361a4c8d38679177300ac8d38087010a1b1c5ae850129f6219c198833326b6585428d93e11771469e48d8513267d466e0dc919b010e02142f593e10d0d466e01581b916c602043e1852aa307293452a8a451f225a0a7d4ca4f062229a2295c24d201506e6015852b2ac6253429581b9267e1a4c33c956300562ebc010801722790bde3d387a305ee211a0dcc1b90a42134c9ba41b98b8614ac8c188192ac600ac0dc85eb0d1605d400b87398f8609443d341b980564d6c9d284fd10ce4184423873903723ea40b7868507e6162cb2c5183aac600ac5d79193227945b640d8841002944f62908d511082513ca379097250242ccafb86a91a39445e3b190fd0d8e35a44a650fd80562d8c4a650df9586209456050c5955e36f457a50618f56354410d94c48a271b1c91b8b5d0d922d0c14d85129f932a3c5488a9514ba3e14513498d8ea63d52295c02b0a561d8c4a68d690d8e2d8a4a6c7670eca35bc00f898d1282538c4a6452b80561f0c83086930d921b1c5ae850129f6219c187833106660c947e48d650a562d74269867d0f462dbc423452b80561f0c27f84dd04a2140c3d28821218a42642958ab715764ffc66f452b8a562b2c68e8aa88a57437c2958a52a1bf1d4cb418f55154914ae568898b0a5542664c19099149d431656993432626187a295c9d1155e3c44378852aa1332af45668ae725de3da283ecabd159a4bbc7814d6596863592830c7c316c640c42f586870d16134c0ba903b8f4e422c3d150318f8614845c28fc8a037168c2cf87a2a0171e942d387a69f93148402087a69d2b423ca294db590e245ac6da49eb9cca4c9a438c3b71c39025603386bb24b500ae0c7802b0e06191c04a88ab1d9e41843704095831e00ac38180950bca46ec438832510ce135c0c78703012a0c942f291bb0c8e4b5c6d586bb0d7e4f7c348915d02ee525c11a804290e300ac0c78703012a15242f291bb0a06191c96b869310e24f549c0900a90e3063c0158703012a17948dd8dab0d2205dc32392d727be21c42a4850310963a54a5789eb169e1fac3f688211f92402e55a8b03234e2bea802c5bd1479400e3ac87ce9f7b15342c54ef9982645bc198807e9ccb509c54c42239bfe2cf41118a3e9bff2a4486f8a5c989f0ccc6274de3a3522bd2697c3fd2a21348659e8a4696ff0b3411c4b4781fa289a4a3cabd16fe291a39cc1b92a0e1a2a397c083010e0bcc84583fb07e609ec0b7894a84eb441c523422394423e0c5244219954229cc22c939483732d8c14e82932a2601fa015c18f10d206e46908dff1cca00aca108a8115062a1c8468a8a8373) (ReplayFast.packedGroup 6 0x41ba60dc5df0d86579444e800d21d6186260cc37920361a42601c84122852f6612983b7212637c25bcc8a510f52dde520965714e9253680d84d320751aee3e18253076e479c92b92f50f4e2df4269838d0d7648123fcd07b06a91cde2778e788e6b37fc54746bb90fa1ccc440468390821faa33cc043008201fc92b87a90ec6211a174ca8f1546333c51540efab4e07e204ac02b012a03bc3b287670ec60ba40ba81cd04310ba634182e9005603bc3b18863012a19e4386894d02ee004c60987b116ed19e6015868305d203bc3b187670eca02547398e6d27521a4c33c8c51085238fc8b746838a920ba22edc7c300550ba601587c305d10bce5b9917c85d300ac07787670eca218c430809505e60ba43ce85a5008648a438b81770c6a18ac60980bf11020d6c0d383cd01e10ba601580ef0ec61d9c3b28863012a0ba404385a901021ea40bb872904a61202179c02b01de1d8c3b38765012a1c0c382852105d30ba461992070f510ba617492290f5201fc1778c4e85d353a41798c4f00fd0866041807d06661ca2077c09505d205d40e680ef13b6542404a82e9039a05d407789db005608643d8870f0e0e176c43383330ff239b22edc09505d21c3c10c802b0f621c1c04286e50d06140c29084d31fca1a4c2ed4683812a0ba43878219039a05d407789db00561ec40e587a3017a1a0c03e8333189e02fc72287df01820ff47f286931116337456b46838ab21cdc26e45db817a176c5868afb156a36f457845db96de31e483e40ef812a0ba40e681750e1e020c10c802b01de1ca443285da81df021400e852101dd176e0158219012a0ba40e687b103821c1c04185db16ee42fc9f482bd054d176e04a82e90e1e00ac04181cd02ea1ca49ad82190f62021438382f70a06134c7f2869319ad0ba610c809500561a0c17485eb0bda17942a48e6d23361c5a2a4c29300550ba601580950d060ba43e183792076176c38b42e980561f0c3829117207645b4382854905d11a0e01587c3012a00ac1bc9389222e088c3418865297d1a0e015948d005602541bc91172712088c62782d120760864021837f09a622ac34184b30e6a21ea341c219084e1aeca6e868e8d032a8422c8a728a2729644f78aa086f316942d487a284330254015837924b6086400e8331262238143408c19010607344ed88470a42418210cc02b0432496c04a85130bd617949d28bd91cd9144e015821924b60de404a868302ea073403e85130f862de2289c51318352de610c809506f21a0c38787070056496c03e8867061e35ec37282f70a06134c7f286930d8e48dc85f828321322dbc88a90c515812dbe56993430c3d1a0e015886724b60254601868317b2430438b887316f11a0e015809524b6219c9d293891c961c5c93e92c927361a0c5b783f716ba348491b4683a4b619dc3418ccb20f61372725c8a50d7a334c91b8e671a4315343474c03a4ae0dfc81d88a50d7a134c6698e670d1d08661bc80950056086443285eb0bca1a046018c19010607341fd89db0436211c8654c19802a0a741fd82f90a423a42601c21900561f0c97a42198056523401587c304311fe62ac8fe5267e1f8c1aa87971375176e315851d27e90dfe38b927d2075086610c8379012a00ac2ed837f0e2e40ec88b956924f90dfe2ed8219005635ec04a81751806495c2ac8fe50d261c3c372837f0ff2140c7818f1a9807072c0e692e88ff315644dd8737a75e3f92397c8871116200499345db84320de404a802b05ee176c0418e730446445c627927c8bb700ac1bc8095271205d40e685db26b61ca6a3f83fa8bb74d5c26994eb177e3f9210cc02b06f20254383903b222e0ba410c854990820a843f58c4f0ab2010a174c70729ca004c92b4219805602543838379271221c410c42d185da0ba43d2422385de0bcc3d24219812a1c0c40c935700561c1c1bc9389222e40ec6bd86e504a2479c17682f3189e010c26584d30a920c3c2ed868f02de0f9c168887d2cc60e440248219044609ea168c7030dca1ccc39b88812aaa0e441e6806904320b44111c2271a52088c69045db8e521cb443d454985e61fe43974379812a00ac2d285a903731f0c3d14095837200ac149802b012a1d8c0dc85490ece1d9443083790bb635bc00f899912823064a8743798372152401580950ece1d944308085010e02040bb956316c61a4424085a30b3e1f0c3d4837910fa1cf444046bf98062b3204ac02b0f861afc015852b01291d0628f91ba8d7f00ac04a937b03721afc2a4874110320d5459c935b10cd1d060dc802b012a4dec80d86870d221aec0bb80810a36140628084dc8d7f466c2ab883f2c1a4dec9ef8686852722ac5ff40ef8662007400c808308e2211c830409580561f0c149802b0bca03bc00e8095255d0a4e8e580ef80561f0c04a81b900564bd417b8d7b0bb649f4021922b09a61aec35f84ff0d2203bc0419117052622ac2139268852706e42a4935700564f7c149869325ea35ec72583f306564b543a0888704311d061e687409c97020c725472f85da1cbc13c83cd0091392e73388668dc72ac44128aae812b025437185e5003a0064818802a9c472b345278c0394d2307c51946e3a396025601587c30372152401592f5012a1b8c88b956324ae156400b884113951b8e01592f511f2530c03e45db82ee176c5b1467b80ca))) (q (q (ReplayFast.packedGroup 6 0x2b9aa95c311172554a64529523913622642188ddc8ebf43bc3af880eaa43424418a9039101d547654e839319814936676924caa131f0c43e54318dce50c26edc323077242dc77380e50ca2286c440826504e60e1c6ed950902ad546e3b195178f862f62a86c3b90ba21b9c30e950721924c32a85d0c904a6498c3e1813f24f15426a4780eeaa0f197c3288ab1158613bc34a92baa9f7593c2ff507da03615727b6ce091ed926365628af915aa26345834b6f96de361483e54f584fe09f41858238a9db0ca41b054e790c6219426e54dd81ae225aa6dc8011c3153668468ae0a11304340878109078e179c01f82332b5e422424154d3878e038409b93bea4b7533492d85fca99b172c2e48ac8a5d708cc193843925d54efe93095f900d14cd6128830904fd4b165708aed027a2b4a92dcb310d2a2b9291ec08701060c2413f8c330959489693092bf00d1048600d8120a42733ec1148d9d0ea635c465695590676107442f88cf1e6224f28eec2272ae21d3c3be515f9132160c3a650a781ce0f14328922502ad415e21c88a7113531ee452889b11322ee636890b0920f18e40868bb88ddf0c941b0915f01ce0b34034450f84020b5c158824718f60c0a03ac2471206241c45b80750ba61bbc287861e9e93218c9df4e6d8c8a2cba707c643229a2c8e81094b2843b0874432886320161e9442087d31fca00524d7d60f2511242611d87a891871c3431582f682b7056c1f48b0714e22c3c57c875311861c0c35e88a90a8a2b546268ac50b92347c52b48c3960e2c2c4128af915de5a0c559454591521af47a443e987d22bdc92d886a87d31f04435415b87d2197c58a89af1326276450c8b0714e22c2c54f8af91602208c3f78bc9133651648e182430602164c2618b87109e158c2a289371212230c02a90a702b6100c6f749af87d22c5443548cb920e091a1f4cb230f82383c1f488cb0e0621ac4c989d9158a2c1c5388a9f15aa1d4c3f790350b9251646e5885f09d20c044d748cb8f82232c707d60515f1232e3728f150cbe1fbc435899314322bbc5628a9f104a40d4a2c91c30602213c27884e90b1e232a651d44f15890fa61f48e0f266a328c39988b099471b0c82b43e987d22c8e5858b2315390fa61f48e0f0d72177c65195e52592227483790db246e193c5b98fe89947177c95584df0f82328c736903515f2484c54b4e6d960e484c54d43e98bbe22c41f48b0b161a2a74537839b0d865794964889d14aa0ff496243e987d2383e5878a731542490490943e99162177c36195e525924bcc44e906f21b61fb41fe923701822dcc7f2868f22fa0f9c1f48fdb0c8a39cc8ee8e6d0ece383c113923c9c1f1f0470794cd1aea5522707ca691c1e2be2a66cf91162e0d3a8e9c39914751ff63fe87ff119d253e00b8013002a253a891c807224526be4d7831b23a54f0e9e18a40a92f1f0c67053cfa79e525aa65c4d30a4153265618abd28162a8ca62c7bd109d3dfe5608ac31efe2af2595c17516553cbe7978a60a98746549859288a30b2bfc8c28af2a72f4e5ca5f4bb980262ee28abc16504060f6a813d0272a7e455aa3fc82d28fd52fe55d8a8f148e3dec51554bd94da0c6454254bb94de0e5c52a549b956a5a0c57d46ff919e31f445d86ff01fe420aa4cc8b3117631f44798287080e52260b283daa90b0afc15347f586021fd4428547f8486266a89bc03b006e44dc4de46ff91ae22cc07f86fea86f50dc542547ba87a2a6aa34c1df1451406680c85388a571d9c295545f8f822c2ca29caf724b71efc55847c18f82496c559544f956613bc57c4b3b95762cec573543f8a0636f23e0c7bb0f8150f65468d13152d50de53b8d131501247e379891ea84f17b4a13440188022d4aa13c7630fca48244489530896b1d8c3e18c02888f12bc25a842724c20b3c0d18446a8431d4c648533f8b761424661933f0e49502e9ff8ac29f4f22747d38898a8032ba455d8aa91a1a2b2a9f9caa51a262b329f6cb6915754f8655d8cdd15954ea69d48690a7bf0e7c7d953db95f631145814b19962e2c6452b51d7a87e475c51053d596122c345bd8b02a78b097413c53a98b3e134c595539f961a29542058a869ebb39c45c58f5ca437556c858921a8ad715bc2b5871ea7132c243a98afaa70b376444f537d8eca1d9c03f537594ee2a048d48a7aa6e32bfc5288a8318ce2bca9b6c5df0d163f6c4ac5369959646a4573535b997a217a9a8c85d07ad378e57e8ad11bc62aba99fc1d712414ba60728366a0af226444e95e51f4f37ac82b4d359a6a3e9cb0f8e80a59342bc44e52af82e62caa3e0c7c11555496e3de8af8a4832c343dd8afaa4571d943b3807ca40b2aac8fccc8f15cd44f689e87a8a3bb1d9459c8016860f109418384ac9b03079c6c051cb960e2be43fb8b0ea38f2aac6938ae6a33709443d4518383ba12324ebc32513ae10ac15f83f8a2db2a5454b8fd71519450e2698e62a27b1d942904e3f961a38fc54e51158eca219a862c32d262143061299278a0e341c43498d70a13307e40d081a50c29418600d801d066a39aa7e3d0cf21164db217dc295060a0bea72ac0d90c2d2c9632885df22e203941e295b50ca20f1459283551101392e533935114fd38fe51c8a6f15da3f1c5434dffa0421f9c690d02122f21faa66bc65121c1332e1e18fa2989f45e41aa400d801a) (ReplayFast.packedGroup 6 0x29142f8871b145232bc04a8f43154d1d0e191832718c649f474b41578c860f1485380e52b46054c0ab88a721e103be1e283231a863c640df80ee8cdf2ae45729533169515c63e1832324fe4a5c5ec412d8b961a54437812d0bf907d63a1874b034a07d2270c541106a1f3219ecced03561da42c284cd29de01a2003c5cb12ca221c2fd82bb032615c463e88c100aa23a4494894509c2001c068833d2a421d7c42f4007800e028c87b84f489c3172c2fd857109de1384407952101a2028c050885f0f9219baa90c5fb0ae23dcca9088b29a9f20a43db8d4e9b3f31c43db88291b3d568e2ee8651214e2c9495e91712b3f161436f559d8b0a1852acdc64d20a1566603186deab131d8c6bd5587992628ca200c403080156063758ae4a45734ac5154e259c4a28f2725ce4b152938965508e2514e548a63b3922b26fa02049145353a96e4d4c603556f95962b5c34c8ac8934f269c565462da4c61a2c347862d0b425742ab6c8610bd617b492b824d1de5269e3498ad70d322b24a898b63134d389698b8e24aad729eca6bc6f11c494e2e2ef8d0329ae01f49d5938a933f0c9443393110eca267a712ce25200d41e651e8aa120f22b92ab4cabb167617ea75ccacd1d722adaab3cacb0b922aeaab2c3f907e60714876542388960fcc7414df59bea533455b4e839d06508a74cce9914e5558e72d8ac8aaa712942ff951d956a13bc57d54c794ca11645494df5a99a37d2a0cca2d159634ac54853c795421a7c547488d8c3e223456b53058e16191c31c46078c0e183c9e34fb3948a3ecc53b517fa0ee2fac0429200a1cf42a487383f4a17b1b349644fe994ce1bac5324e97839618da4fbc0b7106f190c44083c90f3f22bc79643838476328219acc7d21de1de2130c349082a102c53a40b78c861774ab288a7114a0aa44408dcd179a0e441db833504c21a4c36a86c3112a02dc43187650ece45ec30b80c1288e50745c8851f0dca1c5472291a507061e7c5108a271e4228923cfd305106e1e7c6938a4d26962a523cfca552c2e547205bc6430bba219c05b83790e2a072c31d851d09f6185c05892b0816f190c2ee92551722147405b84fb256109861548dcd2aca190c44083b7114a0cd40248bcd114e17748a68dc520423fa41308e490996147c27d806500ce03a44fb80b10e2a020c186827b0f3e219a736d1a5070632841b7846314e939262ee863b0c6e072caa9426184c2375c27d917b1c91375e032806701d2006411c4b49aaaa480219ac2a91b9a190c5e68881076e0cd21c1c38314cd21e66098480870728fc5118a5d1f12296a19ac6432902558c83b42a9aaca229445386430bba21d43e182a91ef20cd40878f291cda41dc2d28e5120de42f438a8d4308fa09ac1c643358f5a229445386430bba0cd46ef914d1b8a41dc07180d901e601a42c384f91d1221e44259384866b1eb445288a70c86177419a863b0c6e03cc084810d070621e61bd8b49170235a443c8a97149e25f45344d69949a2a544be8a6697034d6454e8a55191a29ba43cc879191d2d265228a8d14be25f622c8c8c90f321e43f793ef298e323454d438380c62d0c1c1835520dd0e0e0318b431d2e1c542d093a707050cd603387ad114a190c2ee85031b56414c72a914d11220cd44be941927f6135c744499b8f122bfc5748aad24962bf22e0c3311ad10cd60339053229a22443218dab0a061eb445385dd07060dec19a801d0a4616945c880f313364c0c2e0499b95362f2454c45c18f124ca45288c8d14d50cd6744833509ae219a1c1c5dd20c2506474442a98f86559443a87ad114a190c2ee82a9229a520483786931bbe2254448942b10c617045c8863b0dca39dc2818dab0fc64c0c1bd83828b830aa48a68ddf0f86190ca40956510ea2254a158863046e519c2ee8049170241bc72887ad114a229c63180830396097492a82770a065714981869306f60e0c3c48add0dd62ba21c1c78922fd0aa63e1956510ea41dcab182a906460e0c6ef889528550e0e32185dd2aca229c43a87c320ee045408b83830c6e0c8c4528dc501ce170485887f3a85601a22e0c3230b0e13e41aa89391efa1c5434480871bad0e0e82984cb17d6010c36a8587010e1a2449c847e85531f0c83b9563022a0aa492a905300ca1b540748dc48553177432190211fd21f0c83b9563022e137cab288750f5a229445386e51cee1c54043858d0706185434986d51bbe224427d917b0552219c59984b91b2a0c3cab585c1146628e481a8a368b830dec981899b00722d24ab49305106e559c012839f1f120ffcac580c301921e3c56c8aed15d6057c3f985c0aad72a6c54b9035153955a698288372696559e52a8d2714994d2e1cf8f20a60b29fc53b8d27150d266e982934b13362d221c1c115009203a4032806309f645ec186801d047209dc1c18866969351d45a48ae89fd340343618fe8a0ef190c2ee9076aacb190c2ee8f2d10fe335c3e183c3076e5204ab19077a0ee2e42ab1c6430bba554caaac08503962fac92a5553a402046430a801b0daa13eaa40c5dd0c2e4ac4056801b1722520431d4cf7937633dcab94e558ca2178c72a4531900614c2aa4c89d102e3772aa3c64d16f1550e283850b166d54fe5cb885101160ac4a25443d887a2b12a9ccabd15b61a54573553396622b945788695158d54c65278adb1e86)) (q (ReplayFast.packedGroup 6 0xdb63f88eb11bea2dd41b68ab914c2325670b802e86db0db4532869519b90db67c28a33145e28e461d87511dda0db401749998bce18e2177cc95129e24e46ad82ef1272389440e858720de2662712cb43102a039c04b4e1f81ce2d0a177cbaf114e0b9c0778325085e21dc439835f0dde012410a8815054e0bbc13f4d5b975e250464a894f1272229c45280ef064a10bc8b283f9038a356c1b086ef222220542be85870bbe1a1c8a6906f0dca39cc38b8873090253a42d28e6110ce3df47d68e630e9e08ec1bd8d191ada524268cca3515fe34645744d6da2e61e2a6adc32507f2071443b8d450bc2177c88890730c35351630986150b0e210a64ac94f12722ebc192842f00ce018c16186ef133a21dc2ef906f22f6219a4a7c0ef064a10bc4a78ccb1bbd253e4a780eb17cd2ebe217889d192a2ebc684c6c301293256217889b113a16241928019129e390c03490a5015e48725d7c42f113622742c48325192a0b0c034894f83522f9a077c325085e0f148a3835f06c2025407080d7133a0afc03480ef1136162444e40ef864a10bc1e2836101c2451c04a80d7133a0d7c10a82bf114e03bc6848083054e2d0c49c8693114a2ebc06093e1064a10bc1e2836101c2451c04a80d7133a0d7c10a82bf114e03bc6848083054e2d0c49c8693114a2ebc6fa8eb1129d3426192817b182612046a94ca5810201fc03e8012975f0c941e2836101ae03848a380950c963294040807d175d329619285e710ce3a943b4810d02f631624cec325085e26724cfc5bb232d03be45283c5085e451c453832506be0d8407780e10182267c9f0869312722d0c9f6499f885e22944538325078a0d7c0779147012a267c5708ad32a1a2bda4cfc3c5085e451c04a88a5114e0c941af80ef1bea3ac44a788a5064a10bc1e2836101c2451c04a86932a7224e45a1899f1572280e56f8d13154d267e45283c5085e451c04a9539133e1a543de8aa2933f0c9421783c506c20384452899f0d261a5449c87ed1686268e86f9544933f1bac4cf40ef892609cc077499f864a10bc1e2836101ae0d7c1138095129e171c42c85cb1bea2af4325877b1cc2219c19a87691d11253e192842f078a0d8406088a50e3e17f4a054949a91e12024a0c8a7153a229454a8941129e2a4c4a48693133224e24ced23b22c92666192842f078645a4a1583610dde037c0738815214a05ec04181c5054e45924a7c42f114e229454a8a9d12820c9436185df12720f0c05b83610dde037c40a899f1639252645388a5152a1bac7ff8a9c9283025480049139de613543d3490b94da344c53448a3892603bc1358b4c912f2aac3f78aae866b387c55e404385920c3200bc0172a4500f615e827a8067004c4518fba802f2d6caa44013802a004c00b8043212e00cc7e2803d13322294a4b8017002a004c0219097007a266445280331f8a0cd433cc3c310fd00f644280331f8a19e400b8015002600f41e190cf0f8652ba019c033250219e46ad8043212e005c00a8013007a45ac48588a52166225c8a083111eb6401c0608949079a194c0a9490b912e450419b8043212e00540098017007a45ac4858949079a335c3299348921719e46ad84590066307c94048978cf23422228c15f08a119e633c804323b6425a33cc6790f860cd233cc017002a004c33c833580664a0400a80170026010c84b864d13461724a378d6d0056434c5014043a8de00cc94080150026005c00f80431a9e35b2021c0150026005c0214033866a1f0c0198647212e005400b80131c4a268c0158a030d2a192c4a4946f003e188c6ad890b1332225c7a18fc49217005c0198647002a004c712801f212e51bc2dd802b19490cd60198647212e51bc00a8017002638944d183350056280c2e5869519fa57da393c6950e4d0cd60098015002e19e2021c7c30cf100ce00b8013002a3a242f2804322d618f438a803323b6356a019c01700260054744916b10ca35140198ceb133900ce00a8013002e3a242e38e25134651bc19a80330d2633f44a04335802e004c00a8e890bca010c8b5863d0e2a19e45bc94ae806751bc0098015002e010c8b5863d08b23a242f287150f5a57dc00b8013002a3a242f28a030b8e38944d1801f1226242c01984ef1a2617ec2ff894f0d3e1a8434e8999114a451443f88991f8a0e443f68311223e031c19a4f638d2a17ea712c6431c4934261db8017002a004c7be832b1a113d6e1c98d369c4b17747444c258d9a18525d7c71529ed228e4358017002a004c7b1801e8dc3018c14d92088a7b174c7ad45139f96404c59b40a7814e144c015809522b24d3a289caf12a6641e2053c0a708230f0c6d940a7814e2c0c3e188af10f5029e05380f9915e4382053cafb0ea21e0c5398a5915422bc451e8e2503be17749a783cf0a26090412180a7175e228cac983fd256243dc26586e10a45029e1888459143a27744cb8ae52b02217c4be8b8f014e3cc407c8411082623cc46d88cf02c61a5c29e866c975f1e0c5398a5915420e4c22c8baf184a45ba5d7c47d0e1e2eba8b7c5dd21ee1b8485982a122de4ac408c90768dc3169437045138a2629ca87bc6370c761c3c3868d7722d6318c60950f18c2e16146e24e9781e625f2712c71b1a87389456b494592a60b9c13b4835aa3a4054572480f8c6a072c81d47c98c961d7e3e1887a8e97) (ReplayFast.packedGroup 6 0x161c2be85830b1224d403f881508720d7c85a823300fa1d942f084dd0c26012428d927d0fe6017499a803300f6283c0f5c8a717dd01ee45481eb239a12c202ec503077610e41af8227216a1eb43e1865b00ba01ec5668f650ef5273e4128b0a80f745bc7188adb15be01ec570407f888e15142c38589126a0eec03f801d049a08cc3b38a1b044a20643ea91e710ce177c2ee924f0f3524d606f85e30c311fce948928480ff1fcc03ec07d00fd1fce22385e122291e6e1f4916e8ddf1f04a29454587763a7493087f2888f151422389cf1031151622389cf0776255c3778deb0a8a207491282cd01ca1e6a2a2c57d0b1215123cdcc3510391bbe1dd85871bd6207491282cd01ca4592223c323064a0eec3d687c3088e161c829879b0dde37ac91292f701ca183c724917c8ddf387c377479b8b0e13ec40c881f18421bbc3cc80e5009247f2223c7c306520c9c4328863088e019c2be85890c3203941ac80490a8a20642af94e727ca01fe040807f0065157e40c83bb0f361e5c13b8309227d1516194832710ca218c49a8c4d09ba22a493e8a0e888f1f0c1948323064a0c9c43283bb24c2111c40c8deb103a221449a92250616039402491fd0f36539c90b855f0a8a056cade8a0f29fa319290bc085276e12b425788a903ed111e93087c30f5a0ca419383bb0fda1bbc07380e5168601a4024830b23fa09443cd80411376539c2aa80332a5e111c4328613242e19044564447896e06fc2235217864645f6435916f94762b8c5388ad522231be46b049cf8dde0d6419380e71686039406f87630776495c8b289cf222145ae3e987a2a2cb161c888c069186b012461a49cf8ec6300c43280670afa44fc26e87a1009209f2377c763139e444460186ef242e34828a0c5870c31444643285e30bc2510c11992569a430eec906881e8ddf273c1dd920d0ec62d0c02b88151bbe31041b396030dde219419489351b2618642658d210f4e20fc12f908b03ca432e0d681c50959273e1dd920d219644444e78b4300ae20546ef8fa106ce06b4377826f095a071424149cfa1960eec90687632616207c4e78587107e18640198e1b10ca1784a21823300f9432e1dd920d0ec6021c420825122824c2c40f85870c3217842ee90caa28348343b188151bbe310443287ab20a61862888c7c322220eec019883f139e2d0c02b8ca718820664b018d53065224d42aa8e8c939f0eec90687632616207c89f85872886186411985e30bc2273a888c3bb241a07ac0f281e716864894985858700f143de2bb87e2a19f05a434750b3884e11c425950978c96220a83ccac50d3e2b8a824d0490c7d40064548bdd09613ffe5418a9914d647cc51a4fdd95c22b4c51c8aed161a1b9c92447bb957a1eec5614fcb89a20074033858723f53f162ef914d1b8a219c8108fbba82a4b843474fad97562a62712ce25152d3e160728f7d8c9e309276fc58503561b7a0c9c229000a25d41a381931dbd3a961d48fa31bbe24e2722ce090fd538966718a8c86ff1a1c7f2873306fd24be913892e9b8f00bc54949a9806e00e404c89a89ab71b3444e4ccd819a1292652c5bb199931666e38346975f0edc5364999930222944a783fd002e371c4cc4bad8c8e2de24ccd05b164229724a7c89d0da6390a4a0d54f157924b69e08acc897b0efc5ea42ef8b0e184a077c42f064a0bbc4cc80ee86db13ec30b4113810e1202077c94f175e24b43c188cd05de006445388a501de0c942178ca50182594c05980db015a0fe46098c591ab601a45a189390af6160443387dd06da12f424080851c8a462408944bd885e03bc5d788a5114e0bbc466892d1282329406080b3015a0064b298c5901b62d0c49c8693064a0fe46ad80690af6160443387dd06da18741d68b9d06be08ec1328bcd097a2eb43758dd395c228bc5edc623154d12f65738abb097a316a5d6cbad15da30ec5734bad8e3e1c84a0581df0c0628cc5bac4ef14510db63c18eb10e2237d45ba836d1ba62f6c5d685aa98b30c9421783f918b2018c6ad492d925a0c9417785e910ce233400c8baf114a03bc21780b7194a0304b2980db07f2356c62c8b430ec624e455f8add1c2f1a4c6684d5b80ce0b0c36d8938994b0c942178be6925b23341778baf114e22940778325085e24b44cc8b7595922b2c7588b74983b0eb41b04b75956e1a54a0c492d975e229446682ef01de10bc4a0892d129d2336177801b00322ebc45380950bbe34245b1917d2a9a23346f4494f85de0c942178c17015e2f9a496ceb1013a0c941e78c1d125a0eb41b0894f1f5924b66fa8b751bea24b45178ab91f0a299260ec3251333037c5f3494f9bea253c5188ae90c4233fc079927f14cd253e6fa83cf125a28bc55c8add1f0a29941c2927e925b187c31080f30fe2385c55f927f14c11fc687d8695232e1cec33586690e4216440b184c303be23cc51c892d2202145a177cbaf114e22940778325085e253c49c87ed05de02541e1835f06c2030407596531bd60fe46098d530f8e1f643ea82a30fb632943f884791b6a36542f384d51f5a1c442d5823b04ca094c2d6899915ba2afc7ee919715d126664cc8c1d15c22bb48cb8ac2983b30ec55e8ae7232e2b6a4cccad318762b323f8c227012a120472281c9133221cc43385e709aa398c3f84999844e43244cc87f18fe20db45698c1d1599)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f9406d413b87760104040876302761e941af84d30a3600743b1807f07760c943f589b31d1a19542af8309272104ee02084d3003a09444ff83251d19010604080d700ba41ec3b183bb027620fc3cd87ab049a01042aa94e706bd04ee04080d700ba01fc83d876307761eec3d187ab0f5a1f0c128824d04ce09ac020813b0066523c4dd81e7096e22b43248e011bea4bfc43587428f77020402e807f20f61fb441087d3108200cc3b183bb0f760d7c43294e727c91eee06b80c10ec608cc1ac807d10ce46b42e387bb01b63bdca9985fd29911eee3e180da888f11c41f940818ec60eec1b3808103ce111c3cd865d907e210401944478102079c0f983bb00fe3e74912857d241a4c2cb01805d0fda111c043883f0a36169489f807d1c222f9ca9988870159111eb0183bb0066197418484b5115a12ba040c3bb00fe3e74912857d06ce4834985805d20f61d8c3f68447061209bc12f826d0f4a402c0a68821006651c406d911d0101111e1dd94ed088d1e6e3d182650f551d0e57c907919fa2aca32ec7630caa1a0c0194447877612b4b01844706c119568fb82f10a0311c4019444780fa1d8c192949529ce47dc3f588210f2e020477b80db815a221c1f49078815b2c3c920886a810354cc4438835299101fe1dd843900fe02b404088151686205c0f680e124ca0d9cb018fa1064a0ca403e80db112206b422384ad245a071424181810ab21a0a223c30904de09b46b281c30299036e25b84b1061209bc1368b131ac902061dd807f015a01ec21c805d010222a406d920d06ce0d84b018fa1162241ec43283290dde539c223927d04e6195486c952481b70eec03f80ad00f610e402e87ed01c2035c97580db0a0221941af822707d22c2c57c8b070f8235d2280d07b088f05a4433830f07d226320b4d27d0f46585417b40db80ba01fc070907b01ae4bac03e8081112222a41dd80ad00f610e406d816924fa179c26e857d277e534c0a3863a82d310e403d83bb0f5a1fb40b4886506be089c78a886b1aea2be20b4c07f077602b4433805d00f60c3c3d6886b131904ee12882671b0200ca06dc0d700fa036c07083bb093e04ec5d4835f22a64edc43281430caa05a43d5826b291e30ca0b4c30f0a06134c4c694951d622dba0a1d27d0f56300c619413b877609cc1ac813b02aa05a432a413b877604ec0e491752112219a06dc3bb0646094c93f92850fe6043c43380f321264dec3d6886b15aa00bc5714081877601fc056843901020c8c129927f250a3e84a338137212609bc25b408180fe10e41dd8deb01020c946268589244a01a418584b7095e050c0f393b7186647f2040c3bb087202041af40ad90c61d943b394dd188102061668081103901fe21c83bb00fe02b406d443d8f4a402c42340db80f6017406d807f08720eec21e920d06ce0d847d08863189a1624ade8ddd244a069425b826f1b0910f603f805d24f6313206dc05d01b6094c93f92851f424a3c3f9811524e203ac3d5883f1bd5036e03f807b087201741dd80db0a0210f432e894f0102111a280c07f087201741dd8c4d0b1249ec1b383612c064894431927d034a1e9c12f84b681b701fc21c83bb015b0ca4620835f01b60b3403480818b12313203fc07b00ba0eec454807f0cba02b4040843d0032006c19485e91882219c3c9941c887b10e41dd843d0a020d7c119807d24fa179c31d450190ca0c9c9d1443d88720eec08c81c9037a12b4137835f10ca1d0a040c439064649fca3387f3022a08cc040927102d3179c43340ad82d249fc9428fa1015a25420b4c07b0f3601fc44888a900f610e4442805d077605a41b3835f2ca6219434595bf02b505a6166823304ca05a41cec5ed0bd601f20b4c891110a05a43438b110ab21f6c3e99427132905a6739815b0ec6219ca088329006601f42ac8fe4825b299434a8a6680ff10e402e83bb00fe05a42808e61025a218c19183290dde49f417b808506f226aa096c4390776398444888a900f601743f68c4106be219c0609653044e0b343a78765214a2c44a239415253a3f4c372812d087a2b8c6688ac4825b0e743bd8b450f762b8451c812d15d914061dd88650bd231046f580ea82d3224421c83bb0ec62d0c0b480db0a020d7c43382330bce2652280cb43112205a406d8763102a01744328327132a49f43d187d30a01300e0e68dc282d31d8c6018b4308720eec1b383612c060c94194899524fa35943d381e504be432a03fc891115201ec21c805d077601fc3b18b43180630d41b383612c063e841928329132a35940f281ad038a05a42568d859d6245bc12f87a70a062dba61ac05d00f601fc44888a9077630d4432832306b256fc8b78ef11b0a0e761ce886e9acb1d8c019894d219930d603f8b4301b61d8c03d843907760d7c433823325ea265426a87a704a61e6a03fc07f087201741dd84479bd649d440e407f8b0e15f440a844700fe218c4328d650ddd01fe0338447010e205429582a70afa0194454805d00f622441dd87ed188203ac056929d00fd111e02e88150afa019c03288a911221fb422346ef90c60c9c19493a4888f1fcc03d83bb009246fc99a82a7006601fc431886505ee3f942818eb116de45ba03fc43918820d7cb2980eb044e0fe40598867282a1d3c758916f0dde1dec57b9539238d01ee3e181ea80bb0eec3f684470a8a) (q (ReplayFast.packedGroup 6 0x217c18784ef0e7645543be8601044e030450b46d98db213043da809501b62ac455386db956a130ea6d8aaa81b7130c37580db04cd1b6604a86d90dd6292c57080ef154e19bc13346d9812a3d1c07783c3115e542426184f595622ad4555908d1559130e2618d270a29130e570866f15b5130604a86930db203bc2608a55149a292c3758d20898313d404a84c315b2172c26086930db60f343258bc1155243243d68ae716762ba43a8873b90be2e6419f86008db713d42618a31019a025470b8ad8898713d404a86db0d26130c39d89010b96236463a8a3892032a4c6958a2e91b3025434986db09ea130c39d85cb18ea38023f8d10d07e91cee3758ae1145e1bac2b5cbdb1525130e27a84c1012a1a4c1e6864b178243243d684c304ce1bac4bd8a0113822b84553856b15b9130e04a87ad098625ec50089c115c22a9c56e8adb0ad720a427787511fae2014401957d1732080461d44c38c3a130c28acab11b922bda261c5cb0cd2349c4da896f15562ab43a88d872122217c2c984c3062e145227ac09515722b0c3498abb0dd62362260c0950db21b6c07786931d6237d4260873b1d263ac46c284f5159631dc51844f59daa0f3c63b8c0d1ee6502467c91370c3e41a43348a39144e12ec2b587f11d863af427a94a517551cee5108a4d1a56290a260c0950db23ac40778693098229542c8cd211499130604a8eb10d2613049f180951bea3ac436d8693079e3b2c7ac8f090b22263c54e89d51d3a2b822c8cd27151a26d44b78aa71d3a297a2c7c3f907e6071424044c1898202546fa86db0d260cac43889010b1e3ac439d859115c22ac40308afe8e773ac478d45919e021cec2c88adc8e7734344da896f1a0a2eac0798317062a512467c90ff047612ec61d8ed2898302546fa8eb10db61a4c260832b10e2163c4808d750e762a445468d0d153135d604a8ae115da50c45694901879a542a39dceb1079e1cec78d89011a1a2a9a480c4f51dfd1cee5748add159e16468808aac8b1f35d456144c1812a3ac434993e3012a37d475886db0d260f3c76584c114de29745328a6309eb43ec67c8f73097641a433490ff0b1d13061e780950d261b6c6fa8ecb1d620c44260897b14022a4c5708ac9072643ec22c8cf90c3e12ec69390ff0e3e447c2c8940f2542145a260c123062202546fa8eb10db61a4c2608977137a2a441c9897d10be41a43348ca1014a06d408284c9041a3c12260c311079e025434986db1bea3b2c7588c0d19f23dcca0484c1136219a42b2802f152e040427784f489830f3c04a86930db637d47658eb128123dcc67c831110be41a433484c10aca163e39d871f02c6163c4804ecb9d6227144bf8ad9152a299c565897d06220e4c6508eed020203fc1068f5120d219a40b184c91d953b5663a8a2c9d3b0c4480a90fb12fa3b1427480ff09de3b52749ca8f24562aea708ce1f1c221d2a70fd531146538467088a551dfa292a708c4ef27a23cd2700cd27145113d642f90690982058c47989251176424427a4dc3951a349c54a4d85949631d45174d7595462ae455d9101156d334655d86eb1571313652a8a21149a290c3118a448db7025436c8693079210a471088a70b122ffc36d81a5096e0bf46268cd115b22b844149127154d334604a86930db203bc05e88a717fe38842c4842924d211b462685cb19a22934533831110be1d445734cd18dd602f466880950d261b640778f431e8d34866938a4499a302f42e580950d261b6407788a717fe38842c4842924d211b46268cd11442288c188885f0ea228ca668c0bd012a1a4c36c88a717fe38842c4842924d211b46268ecf1d62172c0778e1319a254ac5228d0d149133463a88e7a989b2ba456e8c3595fe1bacb3540dd81ba01f25b7c42707e92d160158abf18ee1a4c3da92d096530cac236828316262c0c57f87ef1bfa0fca589c42907e527fe8c98b6300f927ae8469307181d267e20a89ea932b37d4a00925b28a9263655d8ab92816322a4a8c2a32b4108c63ad8f22807b08c401e9432915b1c2c87a42578ece095c74987a4901f1d9428e86370e12203a446c4fb165201f2407c63b101e18da3ddc0e70d9e18523d0c825146d1d0e2d487148cab0de481d40ad8ec6021c41f918e808301043e180ad22d219543a187630afa47b48b54743808202b48b483bb0f8622045f788ab0ec601743a185870f422194194807d09ba147432b47a180ca1d8c5f380eb0166315a3a1c041015a01fc02e83bb1a421d0c1af82cd103d1d0e1948f8701d519563e184b50ec601fc02e809525ea315c433807d1aca15647f2858924f63482056c7c300821d8c03f805d07761fb421b926119da108c2be80ad292a219c2f6937f25e902b63e18bef07fa22ac056455f8dd62aa2133cae70dd62b6a056d533111220d456340418ec601fc02e87ed1f3a01041fe926119da108c2be80ad0f86373477b82671bea3ac4a99855f10421e8c281888c8abf54cca64855f11162c3455a8ae5133e2bc22afc88b15ad099e3e18763292a55b443340ad80820ff403f80ac829344ec4c140ad989202b2040cb0d15c2129456140418776020406b804100fa0c9c923413b95b6036e570866f154d0106020808109aa036c1ac8b5e81b7010428d84d309aa020403f805d07761fb409d88410f2e1e84019827d04f205241858bcd2616) (ReplayFast.packedGroup 6 0x1e0c01e81f50c96355443290e1079a30ac53388a517e907d6088803d0c9617742f281f521c2229455d820515b107d608885c71aaa17746cb878303fe4554a1283110f06252c414839308b20dbc01c885f179e1d443ad90431a2a2bea088c03d0c96048c2ee85e521c23c6c1e68af314a22ba456e8abf15fe2ab445588a50e762a649688c6e807b177401e81111576092452641118bca1774088803d03ea095c86f85e90d2654cc4538ec684af3344a058aa327c62b0c3499533114e22643f694c5157907d62f285dd04ae044401e863315c228bc55381f50d2654cc4538ec715be209494746338bca177470082568c633d0c51442919aaa2e1431490c884af29545258a47194a2912088c03d0bba17940888a4314aa28845258a4d148e1c9c5224111807a17742f285c704ae1d2c0888291151e28aca058cd119050a4614884ef205e28ba2f4ccd127c50a4634a86eb1c21095e01e85dd1576092651880cd0b8e2cec2ff41f5819a171c2fe403d8c8e476c3238861007a18c438581f5175a195444083b704ad07d601e87090e1600cc31986471aaa219443087c3049233ac12b88a510fe09c41128e9f053e0a446ee8fa6807b00f44a286470bd2179c12b88a503ea18f4908811884af2fd480291550bba50942f285c71296116412b494b9f3e2a8212bc0cd171e267caa98ae4807b251432385dd0bca17a46aa886510c2493c3e18bad11020e4412691e7007a481c423822304ae089c4a583f318b100f66aa89450c8e1f0c440824d10c217744328049007a0e445d685e9249e179425a830d04f6089c10a894b0b1e3166a11927118b228f452c967b1515252e33d9273129531668d28c59252e4a847b78a4a98b3291c20a8c58a5431a7ca49524f810a493a4a2c945188721944309516928b01242ee8d5510ca218494888a5076e092c4a28225284a089c9508c4315694a868aa9425200a03347cf899f073e0d3a94bca2117362892948c64717d107d62918599010a07d2947d68315b53a568478e95147d4a065478c75144d49d65508a3d14e629645789629151549c65478a272546290a934cd55053e3612932cdcf161a2c24a4d8af0a4af09348f3524f8a3e046431e4c479aaa1f0c6238b84a2a729548a98a4ea45b48b455f474b8e962a8a924c6370c76072c73b87150b421f8a393c5bb03be1c9a920d08f2612290a91dcae1147248ce7a18a549c031a547a18a390dd63802916ca3515ba2ba466a8a50935753a44238085135548ae9cb8a78a43b150491952178a42134c00e8e8d1cd53f863b182f11fc2532c34150598c9a416443f520d95762a8c55c8abf12da2ada8e6cadd0b962afa8e3caa70b962a8a8d7cadb0b962af28d1ca2b0b9628ba724c6370c7639240e592010c2d466e53185d114c937067418dc0a31f1744a10518b9db22b027b1c5cb1ec545f652585cb148d45d6a2e8a6c817f02fc03e4e1f9db228da484c5031211044670f8abc807f044401f4b45968a28d28b7d1a51b1145ae56786f915b941ae8358adaa2cb28845258a4921ba28fa596c7c31659053e192842f029e0fe4057819b1339454e5228d13148d44fe1a285fe96eb2dd45155125878254ea63dcc7b19da45125a8c0f316a144768a2894f19da31ea886c459148543d63788a48a1b32294b3146e78dce3432866c81b1aa9432ea348a8ca12734ac54e5089864e0ca403e4fd581c20eac1b04f8781e600ba7acc5a90e2d198631181df0cc21c927a3c061156d3c8e260889e9e371f0c6e64ef99df2304c1108f15866601f2782c3b525493c0600e87671de53b964528ee49dff229444c4efd8f5e20acaae884e9dab1d443ab82469da728e45378ecba2222b4a6fdc88b0d3e2b846fd8ada822702140894ec3949632ac52344e7916e139c5a94e9d864a0fe2749c8611c2f1f942d187e89be720fc6f94d8590c2179c2f28d758fca1fac2be855a9aab17a42f3807c98e710548d14c698b0a185a5edc47722492f0607181ab0c29285e6109573244e4532499c70d0e1e18ac7e3919b00651e36042808708fd13c68108d5486770254758420b965a498a054c75109d213c401485cb187620a46c3885f0f1a082c8348669208602a42c988bb121a24cc2a387ef28b22e1c6348b8c8673082c3d787510d3a1a8424788cf1d9a24143be944b06760ce2247c7af277a2014a9f43398416512c1888339091e0912102cae70ea2172c42f87af138a25fc2f88b3b155234b43be880510060814ab442658f8621cc1328a17177345145dc894e942f4c0c326802b01de285c5ed8bc114ca43545354bdb8c3a3f525e0d3030c3a37d4648949c942f18746fa890114bd09963e1864d0056194c43983c306d20c8c5e0918b04ca2f6c50b8aaa97831f0c30e864d10e60c8c1b4802b1bea1eb41e1838b04ca4c641b190b101821b448a2837b178239ecaf88ce7142d2f0637c837b15c22f045534bdb8c3a1f0c0158df5078646d45ce823701e637748a286210df20dec5708bc195ba46bc56d4a178f862ac45568aa714be30ec017823b01e62e72480c0ef192229da46cc7510b96217c3d78bc70f1a13bc5cc8779100a200c6e48205840a1a543508a052896233c6c383170a0e22ea39dd0c90b961ef427788a5132e28744ee8a3d160620a43a8885f0ef21df49ed8205100a200c283873b0d4214c4639944a8e77))) (q (q (ReplayFast.packedGroup 6 0x2d45ae821f00561d2c21f879510c656c460d4795816a2d743a5843f043e00ac1e687a91cc2219c62b86ef275e1e54325927d0c6e19d4a734795843e02d45ae874b087e1a4c35e83cd125a1e541b3437f954a2b34565837f15a11e56060879519ba56b2496c74b016a08dc5ae47a990ca17ac2f693cf046a01f23a5c0b50d7a1a4c10f809502f21e543a58aeb1e22337c5684795956e502c66f8aba8e971d2c5438af7268629543a98ed08e971d2c5738aab25de349a3a5c8250ea61d2c9e98a448e975a0c27795670bf50dfea718ad281d729bc4be8a54816b087c04a80b501d62294329887f17e20f2c7d340eb816a087c015809501d60ee43ca90c50e963fdc43386330f86094c864807d165a402c269837e8f2b087c05a80eb02f20ee4015809510c221942f585ed00fa09641c5838702161e5487e878d2822229c62993b48f2b14849038d508e970ee443187651836041c1c4838b203e1e5417a895708fd05e678d802a81d702d410f802b1e36087c075934304b617240bc8ad084b72a8c19a8abd0f7a268a0bcc5c927e503ae10f8095016a00ac31988a70cbe1ea412d821f016a00ac31980950cbe229c3d480eb0e961f0cab68ed915ee260c4e48a0915ce2af45558acd25de16ec4f38f8d19221c7c2818505020203fc3a787610d561a9c17b949922a6021460c8c5118ae05e23d4c9d11422262c54d8aeb150a2bd45368ac1155e3c4456886f113ce13bc648871f0a0a1aac35385ff0c423ee47e6474ba97a03ac18c825b94fe2a1c54094e314ed03ae5348a6f14ce538c52f40b5843e00ac12d915907861f0c2ed809501d63164452801b0dde02d42f680490cae24cc343868b0a7605640578be707fa24b43a590df1efd1d2ea1b8def1216297a05ac5ed0036006404a83ad0e9602d43e1862d17991d2e6038b9d203e312a12dcc59114a176c07585ed043e00ac3d4868f1fca1a1c05d80b50e9633c412d8cea99e3195c641c3b721911d2e372821f012a3a0c9a295fd27da1d2ca718cb88f53176c62c88a5043e025407585ed003600ac64196230aba16842cf868b016a18fc3e187a904a6087c01580951f921f0c3d4823b1d2a39b2641c57d2709316610f802b0bb60254a4b8fa696c757fc54349a393462b0a2edc21f0f6200aa075c21f00561ec410f802b1836176c04a80eb1f4e22945b18deb113e0674346868f0bca17ac739807d29d2495a5b1c21f012a03ac7d388a50056306c2ed8b6298371d943b3807c96c7087c01587c3012a5254702886716c64bd4295824d108e479a075c5db043e00ac04a8c5101d652544a68c1a98a301946f5955a983701f42f5911496c7020c7398cf08cab170c042859b19e1176e10f802b012a195444f8c510bb60d5c032854d1bb22c9e075899b80fa1bbc4a6c3c3164d176e10f85da8cab087c015857d0f860d5e1ab9143245241f222fc51d1cc50d5e2d188472c46020c9be894c843f117c8378651009219546dd88730d86087c44f85df21b650542be881d059a21dc1648280843f117c837865100921b0c2ef865521b650546dd887710e6229c449835d13365534aad83570a9a219c03e821f04f9266e36185df282a3f6c6418dd9218e57d21aec1a705960d74221445f8caa1b0c96385df20423f943438d350d86177c32a92f7201a40843438dbb114a37147f287170b4a16a4453878d0b1a1b949638651001e21dc439815909be266c1bc8e630e9e218c8bc917b24520e2444f809d07fa37648a7822708be2a145688a3723e629b222fd45108be2d8c496ca871bde29ba22fc92d1502117c5344b638fde1dfa4cdc6551b76229445388cd953a2a6c36dca951ece2a342dd8a970fde531232ac6c3119a0bcc45280b70db6195483790db0ca2320a32ac6c30f6a195454d8a9d09be2a5c81a87bd1519195605b899b15ea2c14568865515fa42ec55746558d86177c5b186510c264b1c0ba900d01b2266ca468d6f00fa19549d54b6385e622944cd8aeb119a306cb10864315a23c44723499b85e6229446686c30bbe2d8c57b87531a12306c32188730db62b4c64190db258e40840ba86871ce61c5ca7485a518b22bfc1bd930722e6266a684c0b716c62bdc2ef8ad31a12523457f837b23522ac2684cb6315a60bcc45286c30bbe194430992c702ea403407180d909be233452a8af7142a263c3da807d275612e426892350e2e36543f6858d14de4d641c983111cf24b743d6837915fd306e36185df2bb92d8e17988a5119a1b0c5b186430ca2306c86d8c830db71b0c00c86da990703a4875961e98370bcc5b188730ca2190c45286c30f6a177c26f92c702ee05d481086870dca39cc38b94e90b4a306c62cd48d1cc601f260dcc1b29212d8e36185df0c26137c5b180b72636306e3f790351a5a426a5b1c6c30bbe184c963817505e622940bb948d27564e2c3b2865589961f0c32a49458f6e40b236dc5df02ee0ccc5b190c71ce61c5c8ef872885e7342404a800d113a194491b82f3183518ce1e6950884af191c56441f59fd2349a09dcaab04ce349a06dc111007a17742f293ad01b62b0c55c8ac729b62af206dc71b0276036c36d8ab081b71c6ca9980da822300f4088878303ea3b3c9d688ab191107d608885c703ea095c52a85e9a20e2bda12bc1f514de092601e8d5510ca0ee4615420595da3b9453741f58222) (ReplayFast.packedGroup 6 0x4d5c981825b04bf2bec05a85f10cbe2c3458187af27022c2481a8efd04bd0b462818d8684bf4f5442785bb1eb903a612d80b50f8617b4317864d009203a467083c3237e4d5c40c88af266a097c14085db05a20ca46d842d1858e08dc91385df00fa1d2c168895909961a1ca74879a85a3489c2ef80e70c1e01a459c85c31f79097e2ef830b094e489c163843d04be0d7c69c83670dde1d2c7dd42c790c636c460d426198c2127494240e984b617b431780490c861f0c07483c90472094c3e1825b0c5e190c2f6804901d20f2411c823b04c20a041138643016a4d5c32682c7060a0b441ab85270f7a28a45528e3514bd149e5198acd1c6a29a21abca3915a638d453742d186ae0b445828cfb15ed0d5e5558cfb155d0b4632682d1104a33ec8fc42d18c8619345758a3715a229b41688738858f4d5c57d9389161a2ad43de877a84c3096c31786430f8617b402480e9079208e411d80b526ae0bf41638b0915f62c341308ab4858f02d49ab864d060a0b1c1688a31072a299a168c2d1072a28dc5198a2929c228e2182ca551f22293c5228fd714990b1e32685f1058e2bb4575897f140a27145548ae70f7a484a163c643016a4d5c16882c7146e28cc514826114710b465368a6914be538453742c7813203f45668ad1154a2b4c130c7bd28b108e678094f481d3096c2f6862f0092193432187c3016a1aec78081191a863c04024935704c209ec4a992230472019c03180e910c60b1c2c78e3f06ae149c59e8a8d152a3d9c7eb40e99a863bcc3d3801b099603a44ac869319610b1e7398d4322f62efc9b6426184c20c3404382ed227a0b42130c2e726ae350c3a08067060a0b1c21e886322f6163c8d2835704c203044ac86931b9d04663e183b702311aee317825b0bda08ec12986bb0e8349045118a3f073e297235dc0b50d7629cc74c8a3f167a297235dc6430c9a1aec8868311234e289c548873981fa026235dc36f0622290c5108a4929ae2932317c25b0bda1f0c05a9159219221ec1e4862d115d087e2ef821f0d22340c958462dab363e0435c95da8bdb19442aec3cd219114ae1e6844486131794325810d12d1096e184800f079a00ac3e1825b088b194c864425b812a02d4457909704b50c26007802b1e3602d4007802b0f863bdc04a825ba9d659349ab825b0ea647aa12dc30904b62b0a184c37f196e17247c58a7f15da0f4457541738f860edc0b4d0c5009204668408c61058a08e2007c119001e02d49ab8169012a05cc1ab85270a560c24222452babda29e2293ca97233a2a02222ca25233a289a184c0cd088a13bc1844445951a0e7c7d94357a362290a184c0cd18122a449ef8a7a82e74d5c57d9389158e2c3455a951d1169046600781190bda05a401581730c8e1c0c5d287411b5d05ce05a809524164d3a007c11900561f0c1e481730526003c1848527079217b400d801902d200ac3e18095016a08e40338063232a1574078949500924cd48de8032801f05cc1e481190bda00640b4802b0f86025405a852b04a60cbc94e82792192003c11c91950c590c260b983c9023217b400c816900561f0c05a870d0a3e1d04949939300920a04b08823882e70f2408c85ed003205a40158095016a0c243d488ab095612740b988631be214ac22294eb00664a0c38693930d761a2a0b9c1190bda05a401587c3012a02d41ab852b2192230c39c82f7006618bc0b981ce8e7302d4a75802b012a147c80d93930d1a1aee349932e888b1c3c10f43578f860cbc5ec421f8bda006c04292ae823302540158119088a007410f86bb0e72306c8f3823b02d2469405a8fdf012a046400e802b088a087c35d87c3016a4d5c0b488472bda0d5a423c8ab17f91ce60158119088a007410f86bb012a05a48d28c1b016a4d5c3e1873904a20b44024827f04f60e441e482271d0634a49ca9367167a4f0a39cc02b0f861d2c2f58c1b012a5394423808516724ebc9ae46bb8056306c3e180950d7630dc0428083108d111600e8c1b0f8649f422f87390f4e094c4d5421f816a00ac0b480950cae53ac6418445043d14ae10f844527122b1c545965114b111169ab944d088a102c7f64445944a2904a3b933718e904660158c1b0f8601f4295824d0f4a211c1768083023202d401587c30a5609343d2884705da20840b48095009253ac936827f17b20f2491592650b2e57f449994c0823300ac03e824d0f8611143238ba5009204641db827e888b00ac3e18c1b00fa14ac818435796ee29ea0b4c02b0f8645642228c1b119a05a4461865682d311141ab802b02d21a3493d899b0bd61a421abc02b0f860d5c3a58065164d05a601584452ca6266c2f5801d119a306c8ac87c3016a45840b48656919b0f0c01591590f863384399873d0c8e0124ab691bf00fa1a1c3a5c54d06ad11161e1802b22b21f0c6708095016a17b419486db0e661cf445584448db702d4a75935727da221c65b825b2639176e1fe888929d5087e9ab821f1cfa4d9c9c493a0843f222498b40b5843e02d45ae874b0bb610fc11b83c326320d9c194927a8bb7176c05a86bd0e96087c04a95fd0b2e1b6c542893314f11b6e46685db016a1af43a5821f012a57f42cb86db125a52fc499cd13195d24b65758a371ef6294a466c5db016a1af446646dba776114c36d47a997fe00aa3cac4b7095e06fc64f474b879a)) (q (ReplayFast.packedGroup 6 0x41c07283c50ca22ac40448aff09be0424432832710fe45c45e6807d0b0a07e41b38895067a2c345828e7f15ed07e611b8273214e01a2084c0e5078a194450d90b5129a08dc03e84cf09f22f0403441078ca2006400d85e31caa45c42c2888c81b719440fc8e5501b6295407283230c2e007e2f0894d003d036e0fc865102122b4c77380db0772220408382a9115d041e0fc865102122b4c2ee8e51077222041b48bd5020d042604b8ab101122bfc28681f90ca20ee444087ad1dce2a741838ee517920424582430795fe2ac457688af20de25b4570420581ca3aaa0fcc089088a2b4c32883b911023b9c1b48ab103f208141838ae10dde224c1aa430792da2bfa0fccaf7011211145698ab115fe07e41bd91a883f3022432883b91102025c1838a9d161a408457b844515a614ac6ca81f8888b043c83b41f9888a1b9437c81f88a5739648bd80d92b3911165588aff0a1a1ecc5438c05088a1a4ca588ae0888b17443a88eed061e189c4ae89ea860f2c340448aff15ee1d4455887b30b8e21942ee85e30bbe17843048ad309f6007c4a6850d00ca19ec1258a5519d63b445e4810b295a2c140bd8950821302243a48b0d0ca22ac457f8f811caa2b8472c80db15a6143437c85d1021221942f0801f049633ac07986268213184c3498c051b2a52b206dc5dd25563c9a04bcaf70ca22ac40448aff088a2c34421830700ca018c07181ed012e1a4c36291ff03562b8457695ef12da35c45698b0501b604247e18e590a55210e1e5874b8ca2220239cd0210e7111160448aff15ee1d4455887b3114e4eb476b94d115a50c1e04483cb15fe2bdc3a88651060e03949989225150e23446ed8a6f1922171c634917086673bb4570430794aa041c8318aed06660c1c2228ae10bbe219c72c8c4f1ca9111652a8af701122bfc2228d8d15a5111604480db021239644334109821241dc72a4333961a06649ab8e1915c10c1e044865114aa041c831844510ca218c18383330c2614ae810852b0e73308483987e28a5739dc83a863686671b7c2bd85890fc6546492443078112194452a810720c611145868307273e5444707430790ca218c1e5865110960ccc74485590a564b5c30a86130d1e53c483b84f910860fb409b83068a57156434992271a964fea222c86515da2bfc57b875115621ecc569832911c2441c41085d115c2111442583330e7201f2222c863024e270c4e39494820f2c340448aff15ee1d4455887b30ca229bc0188aed088a041c196832b065e007c543852b15a60ca44708fc110422b8439ccc212ae656ca295c32d10c600c4328810f1e4e2cbc83b8ef526c239dc269914d215a2efa083ca6f020e219a222c5c70bba47bc5694107961a022457f8ab115ee1ecc32881071cb22c149ab9070820f0ec41e58e55020e351c6278c3902f907e60938ae082ab040c2188b5b1bbe2262081c89d0dae390a044c08914aa0f142228af70c6605544398f1b01122bb42f6934315864c4c5588ad3024627544c784ef2a0e33e42ff8ae10d564c7404a80b5150e1d8c4f385030f461e9c7c68fb9107e034484588e3035e23548778c91020505560448a55078a4322044c5ed0c6605544538b0d1e3622ac5768ad3158602248f48af682ab2bdc29585ed1585054e1c4815502a6523c07181f88ddf194405a86c3201a038cae3452ba3d23c6c56985c90be22a7419b8633024628544ea898f0bf617fc0ca80c70a562c344528aed1d6e1a545708095150e0c4cb0b845313ce2ac4282909110be3e3445e83d7036a3f34477452b8c66221429588ae81d703cc07546ed882a0d1a31acc6f1eb61a4c7d841438772043c0a18865185235520a1c3b90c963c9c597851f0c6a07340a188631a1518d642286348287192c597851f1e4e07346858b7d065a0cbc0a146bb886e12b231ad27d0c6a3742317c1cd222d145634a85148c5b089c84045dba3562b4a24ec9231252237c46b88b300aa2e3437685d91fd5097e07290d0833303a412d80b5103206643d68355016a3e04644935704be0ca46c78bbf22990ca69ab930306f613d44708c8f15fd066612d8199079a0f0c31680b501d206641db83c322aa0f341e4825b26ae20dc6a18b3d1295066605a825b26ae03a424e8c89106e363c0cc915504be21f4457832909ea176c57b8d4f15e5176e1bd930323522bf49b88b290f9d097e05a8c8926ae4c0c12f4329816a363c64493570bbe4c3c1bd86f109ea221c349936708360ca4328861309be4c7c2418af723522bfa241cd4f0f7a2bca194cbf5062240141ca80fd176a26a48418e9b1db64c1c182c5091ff9066605a80e904b6127441b8d8f19120c148b48329110652a43288bf5200a0664a6b8b1c86530c148b480b504b6127441b881901d222bc5e68b2503323314191823706c21514913860f01be01f42a68fbd296e4d4c7438c392705066602488190bbe34f411b9227033224d430c951500fa01a42a68fbd1d0e170ca8994a30d1906665fa90050bbe137c307902106c21a1c3478fe506520c943728e731d02066424184ad05fa363c07e935706f613d4312931f260e14b4429449d84b619344404357933e2222182c0b501d2096c18288191f020d5424e8d8f06ae2bec9c08b030a4f46a427a449d8d7219343818dcd179a3fea182c30506af02d41fe935711110c1605a80e91912) (ReplayFast.packedGroup 6 0x5192407c7bd0b76248478788571062235c298462d819629fc316869322b20f0c3e194970ca61ccc4528049151646fc34f8a7d03320e743b191930ddb4224433462d81961f0c5208a7f019618b453d8647175a203c545869f14fa2e940798bfb14ea1bb452d8e8319191bb606580df022a1d9c5ec462d8c5a29d44558bff019518b63768653144a1724520839f0c5a2a2c452887d076e296c8d28c6d07fa334c86e8a7c8c5b2894242804916ee2904065862d13d51bb62e4861d1482032c4b389ed135a2de454586b30d622fe453a8caf1a36296c74191a518b20e4c68f86ed047608043a78ef308ae12e488f86fe995f494c5bb4c9f822a41da62cca5b14ea3a0c8814be98c4629da541c103249a4512480c3b71b6523667f78643173e04545c8870d0a451956ab58a2481972a0c5438829295a2a2c06580b726e9032e0158a7d019629fc53c86950b962a0467e8a76891f1bac34a85cb0f5e02a42fd40cb8196296c0158a8314fa29e453b90d514f6191ca568a8b114a2fa2065ca83005629f432a8a8114f224045128a790b962a043a8896713da26b454394ad0f5e20a454588d914ea217c6e58c3b1c1a0ce42fe85fb0196123c766490186d22a0c2e5916e91b32a0454387af14f2172c3a883bf0872249c4804655950619545418c5914fa327c5438829150232bc05b8a7711b229e2657d3751505327e5418a87105252b454588a521c64dd262cca830056195449dc6510d862c8c8374655a95a2a2a2f5cb250055133e0668ba2843b08a462c909080ef29f4545943714ee2a043de85f112ce27b434984cf14820fa4544802b0bd630fc11587c3096a274432a8a7f0d4e087403b4655914a518c6f38707127508765408a4114ee1ef42f58c3f04561a4c4b389ed1e8208722f5c6931502259c4f687ed100a3bfc53f86ab1e8214c410ec8c70439133e3498a7d286e2a2c53b8a810f7a17c48fa84cf0fda2f4427e8655114a4e32267d437151629f48fa869314ee2a043de84ef0be234b461f8a83044e0fa454488a514fe133c00e85eb17a246b42ac9193102e41ec0568fe50e2e1474a7344cfa11217c427e91f50e361954449886b26322a2210ec5f1005650dc3b18a7715021ef42778967135a327c3f688170ef243bc3e184b513a2133c49d88671fca08742ac809c993f0cbca1b889f17a20ff452085f100561d8c53a8a770b762a043de84ef0f8627442788e831c9a55da32ad55b285a01942a8865498eb153c8fd4c73a322221a0eac6f703a9316642c885d1e7d315e7c7877b0ef208a427347938f264622629c1cb251916662df85990e122e9a628c6491e4d312e3218716985703b44334c2995e216ec5864c1b806e3f32247c053091d30668748a508db31c6c36c45e9910a17a2603c5f124b52ff66068eba97b700746b24bc98de218925cfc0df282d2ce66aa9048925f177c49743e990d20fa2596c7511ad91226ac2848896530c44b134b2783321f12508c8651f7527ae1cf8c7289c31d6427049d18bca55b24e3c32d185508660b8821893571ebc9de49a99aaa50724d1c39d275507e62ef81f8929b0c9c4a6499f86463f52407c5e7101d26763d7947e933717ac59c498b8bbe43e22f1c32b17b50cbe8f880b481db178419740df865a03b203ec0df00f905ae0b5807c82e305c403e4115822a01f206ac0d500f9036606c807c81af035c03e417782ee01f205dc0bb00f902c6058807c816702cc03e432f8bc601f2057c0af00f903b6197807c817302e403e409d813a01f200dc01b01d905fe00d817e82f7006c0bd41818036060208ec01b0239006600c817e92d300640bd411b8032046a4aed3c715251aee1dd86ba926b20a48c0493395d22aa4496c0611595248e5708add154e353c56448ef800e28e2423ca291462211c79a48e183e2413232ccb0d000e295451c8a6f153a196456148d5837e06b2466ca930b962a3a461cfdd153922d68bb811c911b386c735807c91072afc429d2d1110d211e51886eb145d211656b8b0315ca018455a47b9800e18267698ae08bd351dc8ce92e7151d14ae9cd868289e33fdc7f7807c899f155c41f8e45201512c62ab80ac888b2114344807c866720a498b8ad7156a3bec6bf416d82da01f200ac015053e1a0a183c3311e290afe0d48ddf0d86037c15f899c82131bac33540eb88da10a468780eb1135041e42c88870be61de2075c589096212bc0d282c900d1036e38d9312811310e403f889a803f2ac40038b0b0f722bfa003c08915fe2ac400f802b15c2001c325865302122b4a003c0070112007c0158ae115862ac487088a515da3d8c2778af6800f022400f802b15c22b0c586869f0b96048c50a89d5131e001c2fe409791563b3a00fc08915fe041c0758ae1003e2bdc3a88b9e803f194406d8a6f003e295404b8a9d01d62b841838333115e5982199c65101d62b842ef81f9020e022480680b50d862d0c06c8e5909e10c1e82880c11eb62c34452800c85531a6463740eb812e041c00f80db01122a745378a5506222bfc0758ad30ba2362457b40eb81d641da0fcc0e30d8a1852084c96d15d9041e00f8a550ca2041c3098af701122bfc3a8869301b629bc1888109161a02dc837833315a5042600f8a55012e31bc54e410781b629bc00f8a5501122bfc2e385e8803f194407281070212185c432801e8213)))) (q (q (q (ReplayFast.packedGroup 6 0x9ee2ee80970c8e1014291827b0e5a1b2c3678b9124aa419c829861684f7101429188a51156177404b80490c8e453481e80c11fb618d426584fb00ca019c6eb867b1416511c83b930525061f0c64184b504a21d049ab827b225e0b9c1fb8077234a57b452c8f21154118d604b8405207a148c45288ab0bba191c8dd863b0e121c2c019920124a6030443a87c31c3a4554802807706264d2c4a545238bba025c3238635237618ec38592910a46480452046ed9426282c4d446358c8e21fc37683b70c691bb62ee864720a918d679680970c6a1f0c8bf46358c8e3cb420280970f865202202c647080a19e2291c5dd0c8e46ec31d870b06db4804b18836c880b191c2ee87bb012e012420291bb0c761c24385872d255600cc81e9201075a093c93b82eb04ee08dc119806909f20452202c647179a191c2ee8097009221d420292ab0c2e184c8ff852316ee0c8ca1595cb049e092c99145238c8e17743dd8b9101e647fc4528bd3240602143c98523200a332c03b8bf512960e6466345238bba14743764405812e414c26586cb0afe101438487c30a45101632385dd0f762f4c5c8933b2185025e323863517e2025c2ee9171257a1cb4365905324a9025e31a84930f86025c04a8635064a191c5f888a5078a001c091942509ea1cec2028adb0d3e37ec44383fd1cbe45a497e8d551cd2035a202c095000e42344008882812f01dc5be86470c6a2fc445283c5284a00ac04b80070246252c27a84050e7722943238afb0e762b92202c4051bf52df631a87c3092518d631a882d914a1d2231ac0971b9a1f0c38d8111105a2fac8aa894b17ea0e4c1888bb508b2001c3238b7d167e557c31a8af297d7191c5bb8c510e1236d231acc6f0a6e18d47ad85f528492df64a58afb1606361c281863b0bf203cc5fa8681191920b66e680970f86455438d8111000e01dc4168afb1542265c50e8ab516065954281850b0a0e17e461d873f17e920b603b8dcd012e1f0c8aa83cd0c8e438438d8111000e515c6368bf516ee043c2fc8c51105a36ac384826b17d61e4c019838d25562df417890ad0fd6312a636c00712962cf44008635005637ec55e4c27834e0fda416cc270c711036416840c98b30be49f84145828a457a625d19d28f62a3a602c69f180903162e484ef204e1de42ff80c521dd30de3e18c3697f31d8c1958d95004203b479e82a321fa547c01992d91ba123ee47d891697b32cf451f4b9d9cbe2cf25bbc70b210d2a2e2c2917a950f0eac85a4a8190ba31c253fc175168129f62d2859f0d0d29ee08b8c7e94f3336408a83850eca1eaa53bc7090e1600ca53ac70f0e1a00ca520c6cb1b89289618d9038935b11cc23a8032838726b40e18968935b51e40e1817a8e571cac9c3861292cf190428f86368ee731f4298822b0f0115b602985730ada315cac645f98c922cba065c7730bf101de065807714b6259c48dc143188605ce2b881728ebf1f0c5ec8d1b065a0c8c024811880ef032c3e180768c5b0f248644077950218b44d68a250ebe29e403b8a7712363494520491b950e1d7c53c807703d62d2c545462d8c5a29d44d68a2506d21d7c53c891b14f64f2ca6b8a7f114a29f44a7899918f6290253ec0b5005e29f248dc9ad175a29fc53a891b150d26b64b38f1b0195259e3af8a7900ee29ec53b8d1d1501246e48d8a248ebf2ddc3af89ad151629044b38a74935b032c3e18b7714ea26b451280b714f6551c53f94d714b60edc54380cb173a4322278c76309e12fa64529058973b2ddc53a89ad144a01dc3268be914fd2dde06587b10c592a163268bf8935b17b4065496780ee31ba3afc3c30ebd246e03b8be88ebf032c53b8a870ebe29fc2dd807722b2190c66f8a7a8c5b01dc316475f80ee193443f88a50c5906461d6832304b20642316cc73151506461c38b9d0237072408d4077819601dc53c81910c9a320c31646559eee0e3a316c19100ee29e434980cb14b618b445288ab15163a0c53a865514823d6c060903d191a17b49e546ef9cde01f232ac191019601dc53c864d22b118b6065807714f20644326875e896319345e985dd229a1eec84e857f0b3106460c88a86847b1944509419194fe01dc53c86930196064411e86ad0d2e2a2c53e85df016a1d8c31688170caa296c7f792b90962464c2ac94b31fca312a32aca7f032208f434b8a7d00ee29e43568a8b1b7618b444986ef144a02d40658763065e29d434994d71f8a29ea316c07714f2032c53f8191047a1ab4545869714fa177c05a876310ce0cbc53a869317a2037c52d8a7f01961f0c2f689f70ca9064603b8a790d26032c0c186af0d3606440cb8a8b14fa177c19780b514ea1d8c5a1886717a2037c8448a5b1d06369c520430589e2464c2ac83791fcd08f63168a7514fe01dc53c80cb07921f0c5ff85ed13ee255c0248a8b0d3229f411e826104a608e211ec0cb0f860f242f68049266a255c5458a7713ee29ec5128a7f12ce27b44d68a5b27960c1402e823d1042209454287631236485c3d1423d8b761bc480986250c42142442e85d516ee233c7fe88bb08d208f41bb4b77901246dc444430594b64f2c53d8a7f0de228944b389ed135a29048d283952106189481283048c5b29dc03b8a79019617b403b8a7914fe16ec0658a2503be1f0c4fb8e4714f501de31686950d5201dc54349eb8dee) (ReplayFast.packedGroup 6 0x4fd23d0c13920ed12964b286db09490db62ee864324aa18ec0e5836c8dc7036430a4685838a25a22edc325111a0a8c5ab89508a5f1f943f485a30ab50bd61f995650b1e0bd43d2400d801a00aa296c3f308f211dc01940f781f603dc59b44b7914e0efc21c84af096e06fc65381f68a270b1463082ed21810dee5658a6715b230745264375990630dc12982c50cae218c09f8cea86a70ee43a542c5a10230dc12983b718c2218c1c382c5225d0b6e2ee86431b8a2a2c30b40818f4223bc0408b0d016a31cc16d8a6f1d961e840408b0d11b22eb47c580b518e60d4c86f86950dd623bc003909303d648ea1a9c7a101022c3446c8bad13ed0b6e1bd8c8306a63e443d08081161a02d463988d905b6551c7c586eb11de2ef47b381df160a20e450a898f13aa190c3928ad3258a1b8c2e88e31130a03dc296852f0a2642447b543538f42020458680b518e60dec46c82db1796190c56982e5805e03cc93f42db91b21e840408b0d177a02d463988ef21be0b6ca5488a51f161a54375909285b73e443d08081161a02d463990df0b9623bc46c809919aa3e2a04cc8a522cd020604c90df0f4223bc16d8f91019a22140cc808085b71e8447782db14de0b9456980fd01323dac1a98095005e31ca1a9cb050ea62d8a172cf6b0132437c1bd86e309de06641e190c918e6085c80a42db86f615c446c837b10421a143d0800706f6026456982db11b20eb4a5490df0a06279c57688ab0092148404390c085b70dec4108765186d02663d0800706f6236416d8f67150a0b9404c83bf17de01241a9826114dd0d4e3d088ef15a603f40cc92c481331e8446c837b11de0b6c7b38a8505ca2b4c9898f91013229bc1a985031c620664570435386f623644108684813320841ca80fd0132242431242e591b20b6c7b38a851f161e8458288ef142a263c4ea8bf307220ecc1df8a6f1f220c4488982e485b722143d088d9090a176c43d88af05b609ec56942db8f42121416d8f9111b2176c5e5935914de0dec440839111de208407e835318e6174437c83751212189a1a9c885090a0dec46c85db10f622bc44082db1f22566c1a988c318fe1e4a461c8d90bb61e8416d8f91179629bc4408391198e01da2edc2db1f22121444287a111de2364321864d15a63e2c45794d7295229ba16dc485110a1e8400388d91776190c32688c3115e176c16d887c97771e84477839f082a12145828839142a263c1bd878311b222041db8a6f26b23d6c88180c92256091c59e89050ff925567188ad28f432eec86f88250f422c2463d869f12a931ee41287a119622c225ddc8d9104a2eec575864d11020f0c63d4c7f8eca1d9c03e4c7b91b220945dd8aeb150a3d9c7c888250f422e745844bbb904a1e845848f11191625560cc8ade8f43236405a8bbb0f42551c7c5895518e61bac4128cb892ab0dec2f687a1a1be02d463988d90f4243647c586950dd6349c37147a1816a31cc86f8bbb1ece20943d088a51f1658844aa47a18f42437c5dd8f67104a0dec46c887d18f62b44a4b8baf23563e4263dc8d910f62eec7b380b518e6191c7c587270dc52eee05a8c73104a2364453895703d62eec1e58f910f4231ec86f8c7f15a22fec7a18f8a98ff172c37c917498f723644538bbb12ae0f2c05a8c732a8e3cb4758904b15a1051632688a510fe1b3485e8d5b20b2186c0a2923698e72b844128ade98db53ec3be4c4b91de2b845768ad3192629ba60ec5d11a3d1e566ef8ced05921e525f8c69f18f12c8e3268bd291b31f0c1bd425f878a1944853825e8faf177c7f787d706562e2c5af91ad0d86489c3608177161a0a6caab83f90bb610ac8aa47d791de1f5c34986b90d86489c3608aed1646037c46c9313212651f4a178b0c91b3177c3eb86930d862c8c27888d896472c347358323273e222a3ebc5df1fde001c3eb8e6b0ed2464c2ac94951d1e3f9450892d32b361c5a3ebc5df01be219c59187d7282a256490c84fa96472c8c5f580df0bbe3fbc003914d0c32505403e94470aae4db438b83b723892fae2ef84f11fde408427d93c9193e019c73a8e7329692e2e19591ad17152c8e7c0864d16452e2e2ef8d951fde27fc0bb85e30d1e431c019901f1b592df645280169663191c2f391bb0c761c2cb1846db81822df213ecb8b0a8d085e32186470c96003e44286931662003c0c785e502e6012498e82170db62cc210bcb31012a01dc0c787c30bca1a4c3b184b51c0a29d4345943b0176085c12692ed04fa20041e495ec801f063c3e180490786525c457933514ea003c8c98763170342247024b7d87fa1b3a5b2cb6518261a2c34785a100652d960ba8b64910700c4585864f15a648fc4414a4190ca184a441c10f16ee3ca477a87090065176e19b8007012a176c3268f810d72566c7ed909f258d176e04a85df153a105447785db1b2a29bc9ac8b8e8bb72bb444288af153a23bc00388630bb6220c52045db9ec20cdc0038fdb012a177c4778dc50c32176c5378c4f22cd290604a85df1ec23194863868f1b8a1864ae88717254e36a2441c415066e22147ed90e70896393216dc07706260cdc54e88ef072259941db8a6f1702049464042b1909e215c15882db11710d46069800506a11e4e98080948e7703f42818cdb23911b3e1918c1c8c6b1a64a824523812a01da202cae1246623ba173cd4d00ed)) (q (ReplayFast.packedGroup 6 0xe8e1dd8ba887130c2c0344351914a21f21a2c77b1112089c1fe9318855f0f3407290b522e22c9430b8bc12b3d0ab6372939d26d908be4579496836f15647f28bda83171564183412989be186a055c1291a0e02aa094c1290816078c001888b0d26281c1578313079e02ac0c58e3707ae47841c883a3162e0e842258203144e2a3c4d88f4f15220e24a0240ab8006281c205888b0ae60abc15c80271a520c4c460862f11ea217c0db846708a626c423280ab000a455a0dbc40b11160abca458c15040619940554003800604a60f18129161502ae1578a070572102c44585731a52009c4698911119e23f446088f5062608bc656945b0156059403881b70559000e503840b111615cc1ed82af004e04a46948313066e27542328ae106a22bb42fa85f11a0e000c317834510be50d489693428beb04a457689d5066e281c205888b0ae60abc15c80271a520c4c561893d032a062ca1a91e11106080c57b83898572009c656877128b6217c48885d50ba622fa1a8c12913aa11945708885066e281c205888b0ae61a4c15782b90fda0f6c09180271a520c4c38d8f971c724c7446088cf11a631f42ef88e911fa244457b8229195a4d9c69a835117a250d406f810f07110f6e09481e31616308c51c4003862634a415780270816222c50385730c5e217c15c88d312221c6c1a485f5127a1194332800313720f6ca2d4465855e281c15c840b111615cc0138d290d4a1ffc46742df822a02fa157c31308160d340128da30252078c6948b0b13aa281c44583a30ae6065472f8af70fee1f1c46088d318fa23a448883510bea031c405412983c634a42058313140e222c6fc90250ae60abc2f884650cbe1a9416f8da3069a009406088c111a623a44888351074604a475387fd005e2b5216fc465081637e4812888b140e15cc69486a5004e234c48882df0cca23fc1898d1510bd119623281e3140e200457c42af9a52078c6028993158a409c46f88f11a0e2e6c205888b140e0c4c44782af069930165cd8465940e2004812840b1bf2222c232888f0316478416f820322422432447c027140e2004205888b0ae640946fc8d2906262304469862f11ea23fc488885f045e0b7c055820328c11196205888b140e15cc8128df91a520c4c6d1834d074600940ca88c111a623d4474891106a20abe2fa80c710be223c2328467055e5222447d48b182a223c1574b9b8816078c4458a070ae640946fc8d290626197c4b286a520f225cc4dc88c111a6233c47489110ffe368c1a683a306a11ffe205888b0d4a281c2b98d29062630143ff42ad855a522a16fc40b06260f5c8f082df05591ffe317885e8ffb1a4c81e907887b7281c2f887ff081632b444585730e3634a41898bb5173638dc49e87fd11fa0f6c001822e87b715cc694840b06260f6c602885e87b71d843ff83da966f2af434f8ada8e631d44566472b8e621caa3e5c9d913262cda1edcf250f960f6a602c6651e62080c8f043db9dc60f6a405d0ef10bd1fde84a880915ed18be15c928b1a290de61bc862e83c7078c40588ab0fee2fae3268db691cf0e5466341e38fee34a42058a07111615cc0f18c67212a32b49b38aed11de263c5e286af15c2234c46087d7122223d45378def08c60e54a458b9b20fe0ab4447c07102c9078e0f18a9715ce223c205888511161abc1e78bc50d26281c3f687f71a522b6c579898315ee4d9c6fc902520562f4447888df11ce2fac27a914d1a9e363a473c40b14d237bc2318fbf291647241208243051d223e205888511161a4c50387ed0fee0cdc5738bc515b64d9c2ef8bd109e229a423187c3108620dc71147f78fee223c4738f9715cd239e3fb8c67110a59a2447cabd18ce2b0a3fbc80b0a921fda405c1e3152e319c54e47f79016102c4478c6708162b0c473898f13aa1a7c3fb488f92ca2af2406c3cb0ca621fa405cadb18ce2b823fbc88f0fee202c4068d2908160c4c76890910eaa1dc4771945b08124742473c5cb1585078e6378453182a062c59e857329160c4c7e78d290816078c01280a111a6233c63e88ff1222239c4788d391a8e2cfc6a58da3073e034c60285f502ca01c4157885e9a97080c1174d479586416c4774d39967a31bc2b98453182a062c1898fcf1a52102ca4581e3004a233c47388d311fe31f405080c10d2617c46e280d3073e2e6c1018d35845e345440089d526b62b4a0f1c349069a0e7c013820311de234c59f81e29a532854503880114113496027804b00da01bc026806b1b22338c4fa475f8ec61d7a68ac77120c912fe25f8f749a1322a476b4d03846e0c8c1b18d019cd601f24d1c39d134637a434746e98b661ba438f4cfb86460e9c4c58b5e83c723fc117409b83c6026a66ed5df113133561ce81ab034e433c2ac80be99731ae40ba870718c932de06c8616996300743b5852e995f1b0c44f4389875e3bd41c48a75135a29f431f4ca7873a05dc34795c916c9325ea638a652ac6325a63dd1f30a4531ce8468ae4986f41ac8b586f917df53645724853a11a20044294bcb9912099c5dd86eb2b02423456e4bbb95c21bac5764b63880a2bb25abca39153a29bc8f98ad2897733e460690ff09763dcca528ec495170e7443349098dae377c218832b053639ac2968d0107f23a4c3b580af0c2d236618388669187178430a861301c62d0c91a48398ec6) (ReplayFast.packedGroup 6 0x28ac55b8de515450ae62778b990ef20ae45004b6d88b2459460f8a2f21aa28a25aac33918752d4e3168c70966f2b5c7ad8a488f972b3c56e9111146918b661b8d8e806b00d4316404b80961f2a59ac04b22712c5e0258ebe8137012c01a809a897700d425d456d806a012c2b64a1d80964b7a07bc035009603da158c04b05611dce0258772818b012c01a80c4881b00d4025840c893b00d4025849c9437012c01a921c901f00d4025880e9433012c01a8c568803012c2004339806a012c19c4531809614c2273c04b006a139a0c9c04b0325285601a804b2a85282601a804b1d9901d601a804b00e92816025803524252806025944a8dff00d402586fe93fb012c01a933e93f3012c81349f5806a32f24f8c04b25c927b601a8ee893d3012c60d48b9809622e229bc04b0a6d248601a804b12411ade02586b6883f012c20f49e580962dc239fc04b0e7d278601a804b1dc5277601a90ee93b3012c01a91d493ab00d479849cd809640aa4e4c04b1f69271e01a8f38938b00d47c7493d809624f20f0c03503c1270601a8ea0917f00d445f400b806a002a45ec035117922de01a88b6937f00d40258f12917700d445d48b3806a22ca4dec03500962cd246dc0350096236a46bc04b006a235a460c04b1181234e02588d280ab012c02a48cf8096233a4dcc04b16a526d60258c7c9363012c5b649a59912252c6c794d720092686a6b8a2092bb550454a495783c601da4aaca8d29ae28a249bd57f235228ca489cd2715fe55fc47747c98df219a23c7ca49152231bc56b45e98bd2221a397ce5f110d199679e857b1961046e1c5811b070d18960e38f588a6b4ee454441318ea2324201dd0cd1af500e60f3810d02a100de0e1863a806b00d44ec878f139100d64da8039006e26f401a803b02621be437889c1138a3e0426f853513aa1ef44e44131806e18944de4039806e26f433289b8806f244c3e489a1007227343978035006e525c3e18c4702e626947968741026226e2489c039139a1cbc5ff47c9807227343e4872f93aa27244da87bd0e5e272445288ab0c8e27544ee89b1100200e44e69159167a26923fec70918a11fde1da89c68f1f338c4da4039939200e401d8c0f0f6626d2006c02b0c9a22940064625806e00ec312472f9dba2712332c61d226d18b618d8dd48a672adc34a8aca8a471e3423f82f91fc1144e87a8a4c85db0a8c14d817102ce153c03442c581060214296858e8127257434f8ac914ca28bc1cc8c96812347b44e5408f8ec61e8cb0594cb1395023649b854680df078c291806d8e5e257459f8b3680d7254c5bf87e4809f3574534404d8656546a011c04b004600d45aa404b93ea0b145008d251432024401582ed1f02137c04789fd00d601b4026806f0096013c795808d0126143429942ed811e0bb44fe42c5811e27f4035806d009a01bc025804f01220b1479542ed940a1bc4a2842c580c227d2047c06b00da0134037804b009e02446928a19011e0b144f882ed07860f341db89e513c227a41888513143a02dc6c889f90056280464087fd13da28145be8e571c75144e6928a1905da0f0c4f28391058a1fda176c2c51a4a286417685130beb02dc3218db28a270bb450280911a4a28644fc802b14021a547e842ed8a26349450c806b00da0134037804b009e024479588a505da2872289cd25143201ac036804d00de012c027809117ee27d46c889f9005628047998e3d14090bb66c8908d14290b161628a1d142a01ac036804d00de012c02780911e56423450442c59a4a28641e4806f00da01ac027804b009a02dc1978bd51b2227e4500864713ea3ccc50240919a4a28643e18091143a0b144f28bcd0cca349450c82c513ca28543e18bcd00de01b4035804f009601344fa8d910f7a17d2162cd2514321f0c17689e9076e320c12995090a26194c455804919e60b1493c45139a4a286417689e9190602443328a1c85db024450e8d2514321f0c28989f107920bb4542866521910bb60488a1d1a4a28644fc82ed140202540f189ec85db0bb44fe851313e2024450e8d2514321f0c049869f18ee278477b91971409144e048851314390bb60488a1d1a4a28643e182ed140a191c6418bcd13ca18b44fc85ed150a1d043fb462d9a4a28641768a050c8e320c4f487c3179a27940488a1d0be218b434f8a01174a02540798bfb1d0632344f8462d9a4a28643e182ed140a191c5e689e5012228745fd8c6f13e10bb60488a1d1a4a286438d86651a4a2864176862d13e10bb60488a1d1a4a28643e182ed19062f344f489e50a270e4c3c742ed890a1c6c50e8d251432190c4fc822f22522792048cd25143202443e1835112ae0bb448989f885db27c45028d2514321f0c2f689f713c227f402494d70a2627a2162c2ed0589244e50a806f00da01ac027804b009a36444fa84ef0f7a41b2048cd2514320244047839107920edc4f889e908b2124247ec8611225237e0b580689017220c405488f937e037a441ca1b046603b2405c0e5143608dc93747ff864610e499c47fd9e8627e23fbc9f10f1f10543c74771887253ca332ca0528a23f44378821713f9118623081c28c5f200466145f593ea1934ac7459f8ec614743d5863718a618ea26ac7630f564a341c540ad90ce355426a85210b3e26cc056446792aa2b82232d57928d64f121edd0890a89))) (q (q (ReplayFast.packedGroup 6 0x1ddc158402383be16ec53283950f661d440918e5b135655644c88725283e327409986f30045248e43e866f0246525c3e18bff02d23cb46d68a9290fb048c43e8a4b0786012469189230f864a141308c6105d64302491c66f12462b6c56e80b717dd348e091807b0d26348c6c88ac9169345345a48dc49b23348c337861d1245348e532812310fa292c1e18aa70cde1f0c5f98ac92ac6348c57280ef114e01dc8f98a929a472b6c57087bd0f862004647882101021d8c6d487a290fb048c19b8d2315ba05a453287c310fa2b243378d9915260f2402482399b2208e20b4c7c3076e310c0b44d2390fa34765648ae118e72b6c85d8aa690fb01ec34980b70c86371457280c110fa2b742b5c56b15c121f664190c914ca0f247ad8a928cdf2b6c56c864d0cde22944558ae115ca2a4c400908d15ba45646d3466f8c9a21fc1e483b707862a4c5328a4b04f60c448038ac880f72b6c03d8ab9154e2b8443e87c315ba19bc56c827b18e519be43e87c315ba01ec55c866f154e2b6c5708d1d15260f245fb8c729a3b01ec55c866f19ae374a639d0bb159121f603d8ab90cde335c5178f2d10f621f4564864d07920edc56c8d99152519be03d8ab915b62b846d58ae5114a02dc4538ad915923ac45498d2b145e17b455390bb15b915ae8468ada86a316ec758871e80f70d4456c807b145e2b6c5708aa709de15ac56e8f1b257515ae56d84ef1b422b2432585fb0b8e36f469385031c0d0d4603d8a2f0ca60d4445290e086a301ec5178ae10ca60f3456d8ae5211a432456e425795c2194c56d964322b222946398adc80f7348c52583c30cde2b9403d8ad9114a0d4443f826504ad01ee6918a4b0cde2b945708d1d00f615aa6d6cac91b33535c5324d1d9a46292c3378ae515c22b6c56e8aa710523f5c3f690570c462a4a337caa715c22b6c6cc88850be219bc56d86471a3a2b226cccd2314962b6c8ac8ae11b322b72691c0cd15b6348c5534dab95b631e45704d9789a6365a6d4c5031791369e59e8a4a9b2f14649d84d91847638d26c6d4e7060d35fe2f78e6e9adf236c482824485132f7497c428785120a1c50d47ff8dca1a34758426f8ffe09bc25b4d6d914e3b82680c0fd200e371a5a4cb4920ed0b5e61d82b505ae449a196ce6f1a01046e196811a9acb555483b4d5d8b0a3546829836c9a970c941518c2a928702dca53481391a6250c4094d398fde378a69ad0bf0e290b5e16b88b89a5303946ef88950781349607686188cc316ec3304d158bba403a679c0672b3133568bd86d50c290c9e1939310999f08cc9e64a8786462a1a1e0c3c1257d32f603e8614997320fc3f54c1b983628ca656c89128da2d0a64bc6c324d5302e5168a91199e2a92595cadb2b0e29a24d0c9a1148529fe1ea82830fd1268651f89a11491273e5188acb14ce03f46b449a390ca220a200c401137924f651487bd11dd23e607685dd04b223f2394c0ed0ceb0934780437d81be0df405f467381c606b21d1c1cb18c50af6144828b01ed087e04089ce8433021c1d789ad1815079e195821f0065070611983a2837b065c49e415b8bbe020c0ba8cb9043200740de82bd02b60c9439481cd039211e4632952727521a4c36186c113ae1834072863d0e5e350a0adc2bd043200740ba81c1110a1b0c05a8c65256e056a0e0c2bd037a086400e8cb902ea020c2ef81c10ce629fc95b81e70cea268c30946758d2623e20f3c219003a0af40ba808314fe070433992b7037a32e42ef86511a8619d40f38fe48ceb0af410c80850bbe19d46d48619192e018c5094a7f810605d415e81c10ce606f465c82190bbe3194348869309b6365447cc72f1a8603e632880f88ce7177c53a93a924a907060e082bd8432177c47c85590ed23f94913829b27f60b3c85f41c1843200740ba808303820cac10fc4790e5107060de81c083cf1a4c39741c183822c6443741c1961e472ca9641bd8432007465c81750bbe11c453f8b2b03824ea415e81e7037a087c31f81990cb50e5e5838a53072e29b215ec47114fe05d40e08c650d8253e4a9382bd16561b0c04285df0d2236a42128693043200740e790b3095a0e440a0821f10ee19ca0a0c1410272185a0e0cb2b08e229fc10c801d02ea177c0e08cad1fca268c2a686190c26325c21394f900c60af4509814b095932b659581c108e205d434986c3244e1b0421294f9057a12b41c883c90ce721bc3394b2b88e208640ba85df0ab23f9488c9227053653e210cc175165631943618cb9060e549c8548471043211e40e485df1096219c05f87630c1a036431c89a517e92cae10c83070bbe07340e59503195a3f9210cc5df060e021459581cd02ea0feca678218939f273c5834cad82ea0fd4854855113b633540344c97803a020c2ef9227054e3f9430c90bf0a9a48dc0d38427089131f68e7838a98af0a8cad44c53873a05dc3474c478ce219b44ea869b119d2d962ef8b64986f07740eb8c23acfa26d260dca9729ae2b9a60ac651145228c44ad86990ba2247c71c86351e3a3d7a5fec8691d6237d460286211762217c00394552802187c60a869522021ba45228bfd1ed1305656e8c71154d30167588acb15922adc34a8f0892ab3ffc56748f592aa2a9245ec8bd11e92fee2099182975329242e88a4a974b38b455f47318e622b3a5cdcd1d15e52dfe45989b496e3) (ReplayFast.packedGroup 6 0x1c6c1998309161a2bec5a486c105a20db2184c65113e6335c2f68ab50f5a2c0c1d88a7306121aec57888af066612142ee82af14b21ddc0cc8e6b1c0a313c230477786222bec58187511e962c344cb802310be26ac4ce8e0d13aa1ddc8934309876229cc57d85ed16061d444f98f4b161a335c3d68ab5132e0c3c35d8af1115e30a424283090046217c4ce8e0d13aa449c15a877792320c0a184c9f3156a17b43d686bb16060ccc578886315f63d2c586865103320c246228503174e4fdc4e1924328810ec62f689f3161a2c0c3d6865115f60ec44328b590e930b4459743b18bda2c0c66b86510d7622bc19983b10bba3c9c59785a51a151aee2f689f30f5a025c5ac463d839a30ca308c793005e008a28cc1131ae913fe0f0872486670ccc586405f947a29cc52c8395190e017c75644a795e200ac25344ab95e2129ea9995811a4d126e2ad87e683db3d4c4da418f9d620664001c1ed01b63ac404a8077031e000a21dcc4309e1063e9898eb125de20046fe818e877b025413641eda5de3ac437285df077a1d8c4339313100207b48448bbf232507b697780db03da01dc001c0030a2507b675886e5012a49742ef829b03da0ef698a908d262507b63b188d90ab232e434184fe831f4bbc06d83bf110a1b9404a81ed04da063c84487ad06be560c1138c3f29fd07b69779313211a07b20c7c18f012a0efc3b1826d21120d7c4338a8b042623f2136d4c3232509768ca92888443031c0678b7e81b7036c44288ae83db03a498a414f917e232a06dc14f01b625740c0d19d00ed053e06d814f12ba1b9475880950bbe06049fc884b177e27fa0c0d313030246cc67090f483033ac49898825012a177c372950f15cd036e06d8aed10022b9a06dc0db10021bc4566414f829e1bc444287c31b1d053e44287c31911007e9228ed71a12007c21c814f044222445a18815102e039c7d0825d265644941de8f7903da19cc1ed886525aa18640a684cd04da1aec9db81c5192e060212ec0e70f8a012403c917909f6132c266801d0bc218541dd85450cb610ec255827f1eda097221dc1ad247a35dc74693eb0c7d0afe1de92e885332aa49b48ae88443007c21c889f195e0a6468492451e1a1a4c43582211615053e21c8d091dae4914192818b08764bcc6ef829b1c82053c24d82bf188110ee19288150a89062e2ef86c32b8e05bc855818b16c9007e9228ed71a120a6400f84a710d601245778b0b15662c0457186eb0b7620a46938693191e21543f682fd113e10ec25187c50255129e00f8049248a0a6468486c3094e227c3f6886b15de2c2c5598d591601129e76b92450f8a0f1e21d84a7094604aa00fc01f00720f1c5799245163e2be21e3d24505323c5c14c9245078e2c7c55943c7a48a42ec4358ad485334914a2f42219566360c57140398bba3b5c6848645195a1ddc1108ddf0daa1b0c44a803905364fec29791ed0aaa34d45d342219dae17746568d09248a4bcc01cc5dd0eee00e444f86130c2a2f7427c857901b21fa4110886680730f1c2ee87770e92342476b8ddf0daa0a6444a830b0072184406c82950a3200cc38a9355288257e48f681370c7914666c0847520c10a5628c8df680730f1c2ee8fc300720a542658b2f20c10a56af5852f052a00cc74786388eef1da43b580d919aa32da3a4c6c303f252ccae3855117b91bce21c807f113d1b6e36a8ddf0d8648dc91885c085331b546ef86c3053232c2337c8610c2915ae1da953d071511863b58cb6857305ec05742b190462dec8018f4d10a21274738425780463c2a099c3b3187211b4230929a819320bc4de40938db6222a011c023154d01ee8628118804704cc549809315b22b840118ab900f61a9c3558adb12f60324097c6f50dee203a064c1331526024c56c80c90f8604bc6e68a2f03be3044570412f80462ae40498ad915c216ec56d8133152601ec35386ab12f62b246fa89eb1f36203a049c0c90f86024c0118ab915b622945bc90d90c8e33845178aa7025e2b22064c09315c22b7412b82b116f2191c06442b195b22a9c0998a9301262b840118ab900f61a9c355825715b62b743d787510d2625ec85d882915923f5c6e687ed0a6228bc44f83fd173236f461d82010a0e0ac212bc09315c22b6c56e87af0ea204cc5498023157201ec349897b154e13bc12b8ad90b761aac35388291fae1fb44028531113e233c1fe88c9173236f429c8c3b0402141c02382b18572487c459425795ba095c553809315c2008c55c8adb114a1d2443f8a2f076e0f0c52589991a262b7a12bcaa710e6024c56d8023157213bc570807b0d2622640edc7ed1a5904ce0498ae100462ae403d869315b6229c7638a028127008c03d953302662b741498ae515b62b84400802300f654cc0998add0f862ae435986b112f62a4c0ed8a4b04ae45645178217159237d45538049130a1ef47cd8921187e214411388212102024a0edca9315c22b6c59f8ae4826715ac572412f99d2292a011c023145e2b842f68add154e2b6c85d908d159202dc572402390fa248c56e8023078604ba011c92315ba21f401183b7025f2fdc68e40c998e62b22011ca4b15b62a9c4918add0f661d44337812300f61a4c4bd8a6515c216ec5a48ac9004626acaac8d7d09be138c09780c10186032430c89b501da07fc459412f872a0c44097834b03b6)) (q (ReplayFast.packedGroup 6 0xeb651b8a2b1a2628ca1aac2f300be229452a8ab1223a0d5456183ad0c8e19e21d6c8ef016a008c2e58b0515a61be467f8a6f075a52a43d68af709de1d4c6364355914a447405a882d0d9a19342588c2f0f710bce16b809900be20b445282f320b201dc1ff8313090a20b44a0807706aa02d4011846126060c4cac5885f0b96199c92f8ac088c302d40118313090a20b445284611dda1d4ca848a371a022eba230c461156e1f0c5d644618f862eb4abd8aa486ab01dc1aa8461099e1d7c1ff8313105a003401194cd09d62a948278a2c89d73bb43a8905b1469133e03b8337090a20b44cc8741144628b42e484cf001a2db451a44cf914a253c1898337090a20b402487c3096a19d48209223197511861aa8485105a2a8c55b84610ebe4bc2230c00d157e0ec6030802286ab20b4452864710fe0d541db8a2b07fe114c5c78a6086ab20b45d683ff0626416c3e1800d146a468c7fc42f385ae026403b83ff0626017c4168be91a8d026616b848500be20b445280ef16fa54a417981450fda008c04c84610e820ccc1aa8af711de2ac41d88ac286ab0c445e7835515ea2abc51b8ac1076313bc267435588b23234188911f06aa2af45158aa323862e3c88987bd0a8214fc20989d886ab0c4479285cb1ea2217c3a9876114662aac07a835516fd026602f88a505e6008c5be871b0656026427583b1114a0bcc0118145076e542443f8abf0c8e3d1a275c08115560edca84887f155a316c01784a781e631f21d8c05f114a0bcc01180990e360ec41db950910fe2bcc0308c5c876322941b495290fda2df4635875326062ebca8440998f5a026216bc05f114a0b5c5be9529028a1fb41d88133151a2a7454d8a970f7a1cdc547413385e610a409943b1aa521fb45be814501de11841d88311066511865378a6d14d2297c53087bd0e6d0ec645282f3004605141d885cb017a23321d8c8a505e6008c5be814501de11841d88a531cae293a1d8c14516fa118445282f300460ec445284a687632294416871b152e0ec462e8db6894f2e4c72b930317fe2a6a230cabd08c22a3a1d8ca971466343c3498c7685af017c45282d7094e017c16b83b1065e008c27585d1159913ae02f82d70762017c452832f00462aac56690d309572ffc57943b1865e008c4c0807707622c8cb3c90f3077e10e43d68df509d612ac18783190ee2298452f93ef0abb089c61f44eb964643ccb3c87ad17a610e41df8981064609945528f652c722ada255c7ad09562a947b28927156d12ae41686f91db245d21d8c8a517d60cbc03b88a50762291c18984611bea129e3238db688c326048c543b1930220b41d88a3714722dd449e903487630cbc0118981114a0ec45228aaf0626172c5ff843b97562ab21d8c32f0046172c4c084ef205e0cce8a98a5285af20b44528a2705ae003405a8dbb23ea2a3c521875f13310b5e03b82d706662a5a1aac69d09d616dc29f85748667229488e8a9b00462a74199943d151d0cce452911d15361d4c13d864d152230bc2e88c9114b90b5e4168a8d1486289c5f488cd151e413c54b429382e20fd2130c82117ca0202068c6a10bfa061c33540a79f72277202fcab5014e2b1c1498ad705ae098401185cb00be03443af8b5316050a4e1498261156a029c04b80d08527029c56382610046172ca8e8a3d052640bc52c43098496315a149c2d700be0c8ca8d805f075a2ad40538ac704c2008c2e5951d15f62c0c3a8829285af2c240538ac72a3a2ad457d8b0d0f7a40d2149c7b318d90986053805f0433025401583b704b610ec12987c32a12546c3b1875f096a09b45ed88af03960de44b8405f956a029c149805f01a312ac586405f814e034410c82930cae09843e1804904b602544e884b514ea017c117927480bf029c12d876310ce0254a0380770f862b1c1e483bd2112017a149c26101a2086453980a70c8e0b5c572809500ee0c241498aa0861328f48f98ad685af28f41848a7284c3034410c8a73014e2ad401582610c8e0ccc56b4261814e129c58640d184322ad40538ac70ca6192c56b931726be0864329864b262e029c9ee8ad715e2048c5398ac72a3a2ad457d8997161a30a43de919715ca025403b8261192203fc4ee85ff1d6e3fcc471877301a1086616b855d04310b5e16b82198432029c563802b0046172c57d8b030ea22a845398997161a3d2c42f8dcb16aa20d2199c023222228f216bc2d722b22962184d11115ad0b5e5398a3d04321a0455080a705ae0254b04807685af029c5638a3d019a547416b4219956a086458642d79746008a10cc3c9014e432443f88ab094d029e053821904731f0c13d8836843308643268ad7014e0c2451e87c322b2320c5428a5914e61a0460f421995ae029c1848a3d15e21f0c10c8bff0792012433a811914e603f413082d104722962168c32508460b1c308426194e61f0c03b802f17922b94281819923921d8c66d411987921f0c130811884330c2445791671a85029e168821906122114321827b1202029a168c21900462bec5868b030f5e3d2c4cb8485156a211413d8af118522f2c693869b0d2e0b5a10ccafb161a2c0c3d78f4b0432322413d936284332c0c184871b06660b440fbc6430bbe06644fb89011fde0ec464f83551aca13e482991491f3a07dc10c93f68763190c8a694810d820c8c2a242d19606) (ReplayFast.packedGroup 6 0x34ac52e445587922f545fa417982f2194424c84a510ea12ac51f845514ba2f548648bf4895705e453480e50932129443a87ad0ca243244a68a6f14d603b43a891710c2e34a426f8cc914e511562428499094a21d40bc8651219229a45378a5f14d60864533845514e602dc85d8a62894b27cc0bc449999ae05e2230cb3f14d105e6530800f001a0f340bc887f0c96297ca398a631a1a18cc53541f583ea297a0bcca61001e29bc0068a6714be16ec0bc812d1fd21c7a0bcca61001e297c53988a714ba29a4537800d02f2299c53085bb12c651cc53184991f361c7c35386ab13d6203a0faca61001e29bc0068a67005604b40fa4455910a2fd4400871b14ba2214457949717b10ac65bd84e10a860ac21dec5590ec6464c4ac8e8f099614ac01943b186462d7a1d6cba113a90d56121845506dd086610c800c855309544428f9f082a0cdc007890106aa01bc2ee85df00460aa44e7435584aa22147cf8415001e36cc480839100de0d540c78f6116910d560078f9f082a01bc6378693169218540608d37069229ac52f8a8114c501be0378a2a85e700cc38a8639240235dc30a86171dbe304a173ca91151a2a644b68a9484b70a8c705867b196109567cf821984aa08645ce888509ea09ec6c7825b17ea0ec435c8f812b36177c5c594aa84b709ec326833705ce1ae484f825b000e42344c142e7910a363c43480230ba225f45d8853684db09ec6c7425d88ba123212dcf5b0a6e03042e386148433003c062c885284901be50f8a60809f406ca65400f801e013c3b18e5f0be2096c062404f80de0f0c2f8802b0046172c037869f2cee003e007804f115617c410c87a900de003c8798acd155622ac011806109550866007806f009e43cc10c80230d3e17c46fa8cab100233f45584219809e17c42a4800e809f01bc2f8800f009e191c10c802322b200aa10cc69f00de013c4b2932107fa35ec8b48d54818b32ac011404f809e097402785f1110a0862027c06f0be2003c136804f0ca60f1406290c90055031601180c517e22b3216bc09f06e10316011869f001e194c03783c511021be499083250d3e259483483fd02b20d7c6098d5304e62522027c5f1018a008c6fa869f1d72013c01780fd14662dd495d40c58be2025403b826d018a29a45f18a5c818b17c404a807704da0b5c54b8a27151a25ac54888010f7a031216bc5f1012a01dc1368319233a20045199007159909b62f8800714722a74537860918f62b4a132d11704460fda12ec023094a01ba04bc8610c7618e4384918880df025c024806f0be2221410c807b004616f48aa85cb019a554a04bc06f110a17c40078653012e0864641802309ea363c34f8061173501be007806f11562034007806f115617c444283c917fe21fc01584f522aa191c0118d8f0d3e0b9c0308b4480df01bc52788850be219644008ec3012a57b403b406f910a17c40378658843701ac3f18043050104ee5958acc8127424c477400f801e04ec0c780930be200ac12e41819a4e2a9425d8a448127024c10d800f0d52060212ec25d0045060644283b72a1222bc4bc81428127024c09d821b001e22142f886a9110e222c3f683fd0d9e331406085fd180e171c9608095135e13c2049c13b0be200ac0c7821b001e22143548093132904ee00785f1027600ac0c0413b843615c409d414393be01da09dc21b001e17c4124813b02e600ac01181430c6229120a1c00f0be200ac01186eb0d52349c202413b843622142f8800f0d52050c003817910a604ea0c3c023080a211c3758f431a410286050818702c5086e007821b0301097635485151a4e130a020c02b0ec602543e189d10082219c844825d17a1086e13285f1012a01dc10d800f110a1aa4443872f1002277c003804904da3bc2132c5f1012a01dc015800f110a1aa455581e30e5e293c3b18af71a4e1b940c783bd1701086e00786a9043606060c08022843717c404a932083031aa439787c71116221c15d85cb0dd619a43358569031206046e494db1561060655589831a4e2cd2053c21b1ae9003e16b8aed001e17c40bc8acb0be2025403b8ae715521ef459d897f0c3a063c2e488010ef217fc05389f8801f06041798a4d04ca008c2f8800f2ace221402493ed04db025401583bf0ec638143e19335211229d4136400f8be20994011802b05e62934518818115522b9c67e8b6919f6299c0078acb031e33fa179c5f105e6333451842f3804602544ab41818be22b9c54a8aed04ca2004011809503010b5e01182658d3e172c5548cfd15cd068e28a81df0d2a1c9c2af872080f7310c03d4099834207f2006c05f114a20b416b809905e60d5482c8077114a1c6c0068a45223a02d45578023238e068c5568759267a30bca548c5b0f5a2d4401741a3914a525a006c82d04ca291c52787bd09de0eb452485c9001a008c8b28061206a29443af8a52802b2484245400d905a288424288a50d7a003405a8cd31dfe37645a1819d03461184884839d0ec61c14383867f002911866f3868f0dca156467f84f1147d0eb641688a5007a0eb401186bd0e06379a1d6c8a50c8e21fc5d685cb0f860edcb0e964484cb0eb44528c2f0c8e52a42308265156d11864528c2f0c8e4474aca88a52952099461743ad914a447405a8077090a20b41e1887f0c8e37d4978890b0632217c1d68d011ec9))))) (q (q (q (ReplayFast.packedGroup 6 0x2214006920c809b0edc04a80230656013448d926301e600bc15c8ab684d737d4a2a418780be003c05e8871076e061ca1287c32182346c024418780be003c05e83b7115e5424a124181910a00349f680810266008c0c08abd151e25cc5618ac1157e0cd43d78c8f190a516481a93730602022c158418180461bac442800d01de09ac34a84051a4e06040c38aab0492192c3a442b992360606007805f01de0f3c00688690be2008c2e58eb106fe00bc5d880d127da145434a818119f23724335866909d23af4522426b801e003457486eb001e003412ecae90d2a40ca099c8a7026509164c187af178d075e0eb825c83cf0094013834e82a700742f08c2b09a20526309823d0c3103de05a8885001a3ac407b88a70e221b74040832b0d26225436b86d50a9230ac3b684d709b60524609938f03cd0526011815902f619ac16285d105062b4c5688b87159903de05a832b026603dc6ef86d70a9210c4615889b0eda0b0c1fc82c502f503de05a8885001a0b5c773871100460cac077889925921fb46f584690571001634981490fda227c1fe8885001a1ed432f80ef009a11e475882b9000a20a441788311f262bcc5568acf0ba2054c71840058ae60a6434d8005155625bc5228aa5155a14c43a885d112c2217c84883171165001614c83690be216ec42a800515e62a645288acf05fe17447cd901301ed00162dd8855056a25145488a4912ee2b3439882ff136a2304596883b11ba235c474824508ba001418a82291c9a034c1a641498292221400686930f6a197c0778129009a11e415c8eb104d62b2c5528d59159d09ae19585d11c62129c414882f10623e4c5798aad02a7141407bc3b7130e0cac848862101e603dca248a3506a619441358152894f213c14c85bb15562ab401783b7094d0ae632f82b908cd11e61958e6b0bba45344258c9e8573140c983925515a504a6442800d0f6a197c0948af717762a7455888ef15da2c140ef8e790e4a137c294914d08cd04a615c889f086648dc21880810656221400687b501de02dc438954b109e41042d681290bda4c0c99987cd206a14ec26f858a82530edc0248169025619fc9998873025240d215cc08106562214006865f01de37ac319954b057205a4999903509be11a215cc633112637ac040832b0bda194498193330f9e4a1c81a828308f2137c1fc861b0d0a0ae2319c5dd229a36548bd84f920e50526442800d0d261ed407783cf19ba226444e92c90fda37ac1fe91490292013c1958ee705ae18cc2258169076e19fc3448d248c6711a452a8a9d11de393457644698102214417e804902d20edc981867f26661dec30c82272b9a03b216bc7ad22cd052632f808106d20b5c2348c4b029218cc71189cf0f7a23d20a4c1492a962144902875323862e1c3bd86630a86080c42f8b8d006a2432234c45922da485216bc08106d24c0c33c845908d211ac9949413242a2a5c4b58a910f5e361c70682d68cf3197c1b48c4b0cf2020466b934d0f9623d435f87af191d19fe5058a130eda30aa33cd30306f5199e03b8a888b47150c29f8b7e899f38a43f487e50b1e168c2964413904e4f5a1c7c41306910df63b5877485af272418b84ce8297043c0a58d551ba2378466c414b821e0cac793863f0a3a378478c838f1ba2052c1be81711eed028e05182d68cb3200c40281dd186e14c41ee8209116518c63ad87871166213c2dc89b48c2305544488bd70536377a304c317117515d63b182531be626b48cf897101be045c946929e8ae3108c19283bb06c1152636b86da8a6f382c4ed81c7033a25a2295c5a9256a1c52255c3230ec656246aa8259054637cc29641b3895606ca280c047116e231a275c75513d11386032864f01c6186c46184fa899f175442f44af85f207342d4803285db0a8414d82ed0066152c7b888de8713160c87b41f191522f7480084af03e20e22237c46f0a0112c623684b08987336453c8b3889632f8485c81c3168112ae46088f6894b0394405886524de10d41e0425781da3004154402395b6008c57182570f7e2a9a24cc5fb0c060304b2085f688c31dec22ac34111110c6e045831b06dd10460458246877b003c02f422384460fda153c711039d088e11182a6855303b465e41f582b62f44183817707f6431c1508032811f0554361808f060e329a0c5d089111905e63a88c0f2a0235ba096ca110779013e5378a5f0552299c0bc8a2303ea013c53987b114ba077c09694731821023e361818b11262f42027c12d0552299c0fa87c3110a003c5308a691002297c39487bd1c32323c01188210102452c3d1808f009e4b6c53e926a825b29bc15481f50f8627dc530800f14e604b43d88a5c825b0aa40fa87c313ee29840078a7314ce05e45118411147e0f0c1488a5f0c461a4c09680b5096a29d438993930d1510461548a6702f2288c24281f50f8627dc5308a69019a297c2778603025a025452d8e831ef50aa60fa87c3001a003c530864d150a45645378a5d08c228fa0fac1f514ce00344428bf483eb07d45318a6b14be353c53741f585521a4c0fa817916910aa638d82a914de297c20894731a4d10460fa864308a90aa62528a730e3607d40bc8499031e190c1548411147d12660bc84991445129638d81f502f2288c05b9473094a466c1978498894b07d405b871b28e607d405b8e128933) (q (ReplayFast.packedGroup 6 0x14ec26986690ba22ea45488393194206ae11d8b82830305140028e6b061e1da425c804f2b8e227c3f68673139e388c0d581810fd620847eb88f4830314ec0c0866885e706fc84c865103f506ae0c181ad0ce603043a089cf1c462f3c1b889a10d2e0d244ba834b056e233c45d80ff01ea28b207bc1531cd60fac3b4821901da023c0218023000a017c17987eb0fd243b43f68085037e073407b88870d26184c27c85bf03560e02179c05f02a639ac10c808f0086008c26680f714821a4c16bc53b00460b5c5248ba90f910b5e6378a9718f22a7207bc00500be0f3c326865100061d044e786991342506431a80f682a70864076808f00860c1c46c82d70fc20fe4179815307fa03b446c874f000a013c0a28155246e22542bc81330c321d041bd80c119822682179c30701da236416b87e107f2054c0aa9237112a15e48a642d785ae03b446c8307043200140898153274e377c179803303924a9c06e8b432b8e0f843f342f385e2304c5ad87e682a70864002811301da23643b1874f060e023c021805f06a6054c216864308fa0bca216c02306f61a641a789a082a70c1c076800501b204cc05f8cf30392054c43c4353830a017a16bc0ed11b21d8c10c8005256a43b210cc0ed011e010c0118005248a017c16b88d904321d3c1fe8497092a21fc5fb864d178a0dea16bd24500be11bc02180231cd61da42aa83eb0fd61fa465c84af0b3a1fb470c8c890c9a22ac9bb4219800a013c021924508e211bc076808f060e23641fc874f0ec60a6c3ec87e1043202fc16b835305b6047a1a9c65120c613ec72942d781da096c08f865118d204ca12dc64321e1086601180dd288e01a410c859b0b4a096c8ff860d13521c4212dc58b0c1e26a49b5871084332e440b4d155183a363a047c3251cd6023c211940312a202cc377408f8086008c077805f000a023c43085c701da17746a5895107fa457421685db252a43b40df81690cca3cf429d85770356000c33486991cba22244008aec835719343a241699892017a047c3251cd600144258d7b0dde02fc0e4808f21da05a41f08be682d33a743f3921922b9023e3f08e9d22ba15ec2bc8618808700142ef815b1096023c240804305e23a748ae85512231023e2ef846f18aa155c36092270d22109c14d84af07f2218cb0640438bbe212c047805f02b60014089848121da010c632868f0ab22364099876302d2061612a915482d3056c0028b490e2d010e2ef884b011e017c34992272ae6344477c40058656010c00285df02d239ac5c584f11fde1b0c35c86c1244e05dc02f9557053622bc7cf8c8921520fe4773844b07fa45748028e4d22a905a60cc800482a706ac2244031a262096a002c0430062017c0778129000904ce07686510dc504a62f6816881ef1bac2e886690cd600bc7d587210e3e0614764856311e226d2002c1290062017c099800d0046010c19580050c86194475880f702aa054c34988951bbe0a6c1fc81590cd606062e8941882a7010c018805f065604a4002864301ee39ac61580ed02a6571c44f80dd22f218620a9c043000a190c018805f025203dc0aa887310ee1944024813301de21c416b40f780860cac61580ef0eda03dc0a984332c3d0016018805f00860cac0948c2b01da02dc002876d01ee4aca002c043076e22043d6887f0062017c05b800d0e2204a41958c2b01da008c73580050432185406c818084331b54448917b12110606021832b1cd60edc44087ad016e30ac3a780ed026603bc30a861301ba511cae38bb728920ff422583e1047637fc41082990f16313454c8e4d146904a60948c43291904a61258043065600c402f8549001a008c05b83b71d621c441c3811b2a3e0d4c77380070f5a04a47f782a3000a171c69d81808253017c0218081025234e4999403188d2086401888850046322434c83b3187211b4021832b0e5e39ac44583fd1c1651e494d4469843200c4442802300862f2c4a58c89115e1a647738d2b0b7910565658405827a50621a7cc6f1f3d08664bc802300620d3c10c83819c322224526841515290c061958b5e843300c444284b1045d00c6021864d1906010c018888500462bcc27a827b00c2363a018c885060200c410c434f80861fb45fc8e5e8433010c3268023190618b46c785d1261900c601880430c9a2214195908d1002320c55682190f7a455466591ff069e4c0c1a2434f865639ac154823306110c0613d80428063010c018864d1906399215ccf451052101456142b195a62b2c2998f06830f2d8c56141819d262d6c1fc412b9546188c515404d8ed21f640b583f8808702541db8871030e22140778133001a1304026818119ba0ae443982b11b9a012416b95c7113e018c021812a85af10c4820812a8563061c442800d0982013404a8eb10302337415c8873056204cc0778871076e0cac32b82d7065604fc93c83851c820c3409542b9830e2214006804d056202540c080ef00460cac15c8eb105ae03cc49980230d2a00bc78442d7804633ac11d8e7b28021a542028c3b20650ae607782491b2a212c3b4811529062e7a158c04d157e061c442800d157603bc5238ac302662a3c26083b7012a0cac0c0882919ba0ac44408abd0f5a2a8c5968c7d191e46a411d87ed156e4f9c44f810f08960ff41c042b1910a00346688abb10e60ac46e689888563) (ReplayFast.packedGroup 6 0x70c06ec863060e13349fd4037808617743218099006e10c414d8067000a03748548863060e4fec5a7833d09a61b7c31d863716620504396887e81bb010c2ee8643013200dc212843108560a6c033884b07ce39ac0e28839030100de14d83f307ee218c18393fb169e134c01b40998bba212c321806b00861f4408f87d50fa645246158d7b11b20fdc048806916860b2402f80990d2603746c686170a3a3f6c13d8cf322aa19dc5c8834f028252e206ec6430bba132c13d86370cee33ca04cc6430bba184c6e284cb1fb609ec31d8139026e439443f409180c638ac6a2406b8086001440d80ed01220a6c15082cd004603744318325060e01ac32180990fda047c0348e51099618dc1b68a7701c634540fe8ddf14ee0e0402f411f8b120bba04cc7e31666153c728806880d7024406e83f1060e218c021881b059a0a8414d80ed000a01ac3f18b330a9e155403480131ca2193432888b50e22073c0d281a10c3101ae04880dd07e20f9418388630086206c16682a101da001403580130436132c04c81450c222d0c38886190396068445a81ce81330374183821b09960244150806b0026047c1f888630086206c16680ed000a05c430c86130c9a194445a8099054d05c606e83070436132c04882a100d6004c1f888630086206c166829b01da00148ff858902e201a432881a50619086e04887db01ba0c1c43194e704361ce2186c8b5054d0b6e61889ce8437037418380910fb60a6ca7384f900d20a840358013023e0fc41f2832510c6010c40d82cd01da00140a281550c221c440e588b50092073c0d0861510ee21cc10d41cb8ca2230a035c06b0fda037418380910536010c40d80ed0396132c30c86931bbe221c02f41cb81221f6c06e830710c6010c40d82cd29ce13e40e588850e71072e0068711271d01ae04887db023e03741f28307064a218c021881b059a0a8414d80ed000a0b6c0a281550c222d0c40a830d0e2201ac071938f0996146c02486132ba6072a16dc0910fb61fb408f80dd060e0c9402f8c211b1a146c1ab42d7966e2a4208fc09101ba0fc4183832510c6010c40d82cd05420a6c0768005248a047c38881fd0ca222d416b8a1300ca06840e780330aaa272a16bc00501ba218c021881b01da024414d82cd060e047c0fe8651116a1c441f882a105ae186416d87e30a9e1554034936500250b6e021881b01da0b5c30c80910536491498542d781ba0c1c9228c2083fb491461081718c26394c2c4857b0fc5047e922864d23fe308430940dd8086206c04882cd054203b40028e6b18561d8c3f0817107ea0b5c099811f0552184c30a917b0afe511c5a4852501ba19ec16d83e10e2222ac96640dd8086206c6158763000a0b5c73581330122047c5a4852501da1854a2380dd0c2645ec2bf81710fc20b341508145248a1c440fe83e18b56073c009411f8086206c73582d7026605c41fa8091000a30ac3b195d30542012408f80ef02aa49148208953039721dc13b411f8086206c04882cd18561d8c73581710e9e03b408f80bf0dde072c873437b8c9a03f460a8a208397190c1bd411f8c9a190c02f80030086206c04882cd004630ac3b180051cd60b5c09981710e9e0a6c079811f03960dec6b989a708290f7e445805e86f700140118043009e2d040b442db894212a443f42d78086024414d8ddf00be05c469783f482e30244021881b18561d8c3f080ed1cd60b34150829b02d602bc0b880690066096c16d91ff0b020b5a16dc043103630ac3b180ed1cd602bc048829b02d601a412d82a102e200cc3f082cd0cde1864326857f05af149438885aa859b0a8414d815b24ba489c01985a1218e314c1f891ac8123010c40d8091038a218c9658306838b39ac0bb83fa8123010c40d81c50122070e73580af07f5024604881c50086206c0768863064a0c1c3f584cd0c2619445098fdb184d02460e280430d2638ac16d8069059a0b3c5a183f307ee017c36f8863064a070c7ed87eb0122418c5f682d6859b206c5eb87e522ba48dc21388630ed202bc87341c5859a071416dc5890af61f9a0e2c043059a38ac40d80ed038a491421386df07e619341838c210c2d0b36021881b01da0bca0e2c043103603b40e288d92412308430c86170c9a1b7a0e2c04300d248bc40d80ed10c61d8c72082f303030d4c36f4043800a010c1f683ef038a39ac0c080ed02ee02bc0b582db21da0bcc1668b430daa044c24d42cd800a0b6c08982cc85e737fc30c42cd85b6001402183ef07da39ac0c080ed02ee02bc0b581c521da017c615876307c60bcc3f387ed243201a4166836506af0d5c8aa42f38ab638542bd861885b7010c1f6818118561d8c3a78e6b02ee008c05783e3000a013c922940305b605a20c0c04307da39ac1f7884b0ed6177c34280650a5e06049228f9c84333ac4338418180860fbc42585df07da39ac3b581c5000a03de87685188087010c425876b054603dc1be93551d26212442585dd003a27ea0a9ce19191103de021895116b61fb41fe888900bd023e1518ced0cc9010e0478043000a03b410c81531cd61da41f580f70c8611f487687eb099a134c2aa914d1ca2185c92a863b0dda1c5439694a081ef054c73583eb07be0c3c3b4821901da023c02180230896001402780f7028a05547588c4b02260bcc0c0869311224d543f287e91092))) (q (q (ReplayFast.packedGroup 6 0x13418384b9061e219400180950046001402788a71686060c5ad87ed01de1f4c3ea80af1a6a018c05992b5012200dc37e8503030e023c81b8abc8167147405940638006025402683070fa6008c7588063016741eca7340af861e219404285a90b4e20fc01b803c809b229c5ad8005009a1f54ab2404d80622d6c5a1801b10ce355445380ef000602540028013022601ac0b583f48037218c026401391222d0c0c18b5b0fda00c4001801b0542004c0d78167015e0c1c46c83f501662352057c8a701de0254002806b1aaa219c18780910a3a06e2048c02301221bac668826715d202662e58d888123013c0c3808f12e62aec5238a8f157a2afc1c983550f5e26ac15c89c1109d023e0c380230b96217cb0e825d00461d741228751152e2b9ca9c845912fa0e4c650866b223e02943c2863080d712e4011804f1d6201ac01e83111f52291c5268a51091e2952035c1b900c7140c021ce31056100f67588df5009e2ff43a0922d1f5630140b886211f3226c200dc003012a008c0028891114e2d0c5ad80ef1aea34d43f5853b09b2134c433801b07ee05649c98df50431006e1878095000a0fb401e81bf180606b400d81b917f900f61878c330f5600dc5fe81fb003606b201bc6370c7e192c631403180060254002801d0ed60a8c0188b5b1686382c4a8819f02ce1ed407b40318006025442585ef01de008c01886eb022100c6001809500460a8c79e853b10963a4c1be85ef0b8e1dac077867102b2276c9aa88491e3600f2001c04300c6171c2ef802301da382c4ed819d02b200c40018b43201201ac79e40038062010c03180ed13b6177c705815907fa008c2e3803700be312479e800300d714ec33840318086018c07689db0bbe382c0ce89690376023c29b864d028a1d143a388ab006245742c185771e7900c64ed8e0b033a00c2031c06b0086212c04c8063060e23640b580af02ee1d8c3ee83f3012203740a291ff084a48bc1a940dd8d260ff406e86d507bd037691b86de8123212c04c806311b21d8c0578037000a013c099866f0c9a024407785711349024642580630266026405788d90cde012401b817700d6008c02183070fba0fcc00287630e9e013c911816902aa21dc4398d3c80c702640218e6b0ed20fc403187e9099a02447158fd88123026473583f10ed2018c3f484cd0a76212c0e1832502b202440a48023006e1a4c758866c8123026473583f10ed2018c3f484cd064a193430b80c10302284a031c043013239ac1f880631c562d0c3f68bbf00bd018e73583250132018c30c8613033608f2031c7ed013239ac1f38325109600dc035804309f2018c5a180690592024430a80c11426037408e884320c64fa40dd813702f5047608e88ae81bb39ac19290e114250246735832501320f9c425803700d6010c32686511c06024425980dd02b604de7ac89fe81bb017c1c08022812321dc872406380d61f4c3f6809907e20c9401b8821008600140278063215602443268651103e49144e7813b11ea3f5c625409980d6010c0a08e6b064a02643ea83f7059e33b45ad80dd09f2207a06ec6190c26069c11e4099808601ac0a08e6b109602640d280dd0c2e18640d4864d0ca204da0d4c1a902a9037627c80dd00d104de0e1802300be00dc00180050ed222d4735806b00861a4c30586df0a9e51046c68503026e07447188721159506ae30a861709f21b7a0d2c84b008601ac0a081c3004602647358325061e12e401b80050182284c32881810356017c00181a5038a0a6c15087df00d2158427c8d8d0c261a4c2d385030396210c3cb88488397013c2e8805f10d2221c445885f05764c9c313866b0eae2ec407f818916fd07163b483f70fd22e54266861283870b345a741a5808619440d281ab82aa230c0d4c8951bbe0a6c1fb41a5804600dc565805f000e536c56641819cd604760a28325000a013c08e81a5072606020d2c11d028a00341928005009e34dc0c0c5ed22a90476831800d064a290c2f682548133010c03581411cd60c941878769109600dc002804f00ca02640d381a901c606841fb81f5113e22d415087df023a132c307813702724ec42df874d11561d040d5817199420dcc5a38a90827316a42ce8744826f017c0018821009e1c440e78013107e1f2c6c7893709e90476021806b028239ac01b8d8d1ca2169c32682a700650266021806b0282026426687df1c56186204cc037000a010c03581410ed2026432888b50c9a212c3f482cd004639ac1f29441064a013c3888eb1023a227c0d6805f03a204dc0f282da826f017c328864d002607ec41f84851b1e04861bd802e823b182c0d28d8d039e169c00940999096010c03581410ed21fa4166944100c600dc002804f0c2a1a4c6ef91ff034a017c00180990e22073c009883f1b1e322448984f4813339ac19280230ed200dc00280f302420474042809911021f0c9d84099879600bc3c7403780d6010c00285dd109600dc04c816b028102662ee86431ca2018c03284cb06da18ec31b81f901c649bc0868742806f02642ee884b00d6010c01b806904b604dc09c8141860e34cc46c41398bba212c04c803700d2096c09b806b1cd61da427c854f064a45346c682952882446450991ff0a3a00cc086852b172104de0578e6b0ed2153ca6a403781321774425864300860a6c01b86131b8a) (ReplayFast.packedGroup 6 0x13c55f80c501de09d2062c0b300265092059c0b3006a004c0488003010203140a285271b1d0316062803500060204059809101ae1ebc06e8acb191e2a9206ec0350166000c0cc80d70f5e031401180131b7e037402f80f7064a0d12082c883055d03de242838081bb00d40018199004617440098dbf000a013c07780dd1a3e293206ec0ef006a000c0cc80230ba2035c0628081016600140279181220e291206bc091000a013c5698aed29ae23ba062c0030332008c0028091009e1fb49ab9529018a2b4c9898d6111dd031601a800326ae1fb4a9480b301221fbc0628ad08167004c0598ae9012200d40018afd15fe1fbc0408acf000a013ca6b8a3513e62ab43d68c8e816700d4001801315fa2bfc3f78dbf090a1934006814504aa455419280b3068900d60488acd006a004c5794035806a017c00680c581de000c0488013269a000c05a80230ba20244002804f08b23ac44348311220632341208bb113e100d601a80031cbd02be47a8aa8806b000c01a809100264cca01ac00f000a013c00980910006221c4448197082e02bc04a8833157225cc5608ab726821f3435185431dda00d446740af9112105c443819707fa2cf4002804f090a02440578325216e02cc3268c1b159902ce3d68bcc815f004c0488003079e46e45288a531492257c3ac90030f9a29142b3850d136a56443c840918006024405b827b01430664011800300be397c00981528123004c0478091018a0032048c08f157a004c55f8aa30f66000c04087fa811f0014027800f00be000c07780950046172c00993031a3e0cca01ec03d1461021618889ec80df008c8358acd1ac228ca01ec18f1ac22b2a009c003002600f4074802301de017c8ac864d0c861f0c6708e5f078617b4002804f115e38645658a3101fa0b42026c00300be063c011804d15a22b4cab78d6a809b0014090804e807b004c01e87c307922fcc00280030f62017c542818f219212142f6804f01d21cbc01181212add00f601e804d002609ec00987c30f3d01b632185dd04b6354430b40638e3e1c842dd90ca809b001402680030026020403180230c9a00f402f85ed009e397c39788890d260ff4036874f10c619bc0608fdb05ae0fe41418c1d0f9e294a036c0050006004c01e805f1cbe22241fe87c300da219407682f5049a0a7421e406d800a0134001801300c600f402f8e5f11120ff43978693004619342f687410f86013c30a861301823f6c16b85d10df201bc8f1806d0996398c09c903a80df021404182f7087a140c11d862702e203f4a14406d8f8601b4043826480db1f0c0018005087a1204126932d0445018e00180e8809b000c074803d00be000c0118e5f070100f600985ed028a02dc002804f0e82000c04080b5139e26841888171004604ec01e85d11926387a01ec311176a2b445698a91145a2e1c92f8459223e2fec88982dd143500de6058ad2802b020451988ef146e5a0c51440138026003c02f87b10006020400694450f86004c007805f0f62000c00693ed012a003c02f80ef001a001402780230b960f3c43486950dd634ac026803d1b9a2882009c0950046000c002804f12e62b0405e8a8f0026017c00680ef157602045618a4706220e4c22c8ca1223e2fec55e83350ea6470c5c38d1f0a7e08241d688ce802702f454780031582251c44280bd012a008c002804f22b208bc006800f0c8e0052001c013001a003c5be8003284a004c006800f000602f404a8b7d006e291c0368ac2806f004c006800f000600140278095004656241e19159052200563298c95156d004e001801300be003c05e80148063239408240158026017c0078003151e2aec4b98095004654cc3e38005009e0f3c6688e19111631bc1fe84170832291c19280151bea35fc55b866b0cd2324c0ac856914560fd460989b5078a1204478893106c206bc06b8163097203fc2a385930c4d00560098003012a54cc02f800f151e31bc5238abb115e2b0c698812a8027000c0098f23002a000c01b8063006235540098e2101de0ff4219808f11b21d8c0378d552bd60282037c09500460014048815920d2291c0378a8e8143192c9674091860e00146aa809501e202fc0798d69012223349408a4281230014027845912fa1b64797408fa46e1da42a78d5f10cd005600980031e46001402780131c42000c04a80230dd62a5422c80ef149a0e4c188897f0dfa1bec5dd8cd107fa48dc2b08f510029018e01b861d002638840778003012a008c002804f0d26227c1fe92370ac201ac22c8063157629344bf8d6916421a841888393223e06cc246406388b21a6c34a8973148e3cbc1888393223e2e3c1a481d7137223b48084037802638840778003012a001401b80630d26227c1fe801b8046013c0358459003629344e7820f062233bc1c98bfd079a08ec113848b0f86458a00dc0230a66013c6fa806b0c4203fc080886917621a54523831119de0e4c68f89ef0036081c170807480d72a3c34a8a9480c700dc00180131c4203bc026c0951bea008c002804f079e21a40c38dc30b2200f6188839312fa347c6508bb1041a19ac33480a5036a132445d88f301420e3c0b1403780060cea00dc7830036008a009c0030026130466e401b846200f2009c03116b62d0c00d80ef0006025400288a7009a21941838037002601ac83d8294806f)) (q (ReplayFast.packedGroup 6 0x194413540a7802a17ac01180131146376c049cdf501421bac00394551cf61a542479032802b005404987c3104202043b1800304c2117c3d2851f2112381405380ac81c3311c34b866c8127005404980b7012603840038015009223bc54e80a10026000c03b8ac307861f0c1488173009e3a0c18c839903460dbc011823b016a12d493c40e1802a3c6c0704095816a0cd404a889681c3024c07080b5004603e40508013288a1bac077806303be1a5451540e1802a012407c80a1000601dc3b183c30f860a440b984b510ce013c7419279061e422411d851d17b60dbc40891c901e618fc5ef86e501c2008a088c637074618ea07cc015016e024a06ec7cf050e1f3206bc39903be507c2008cb4815f0e640ef91130e4a3f8ca0f8cb50b66100200ac015015e2adc04987c301422b4c0098aa50cea16ec566837f09de1ef43b184b501ba0ac401189d11516422438f869301ad03763b187c30cea525c1e186e51d5e2a2c84491930d26225424c40af81261f0c00a80a10bda19d405786e51d5e03a43618763111a464c84440af806e0282049c0150142004c02f800f01262adc0c785ed006d024e3e1805f001e004c0018077115e21ec7968217293d0056009800300ee0054057809300be54cc007949e81270054057802301421bc406e8ac30d2a024a06ec01501ba02bc01180a10de20ba4070c69500c5037600a80130c3a001c0578df500460284378800300ee21a406e804f1d063244718802f0e9e131c2818bb101fe040407787c30f4e098411d8cf501c20bdc2c69445090e03dc2dc869719bd03de18c8def07aa084445d89e1050a236a070c0af00460054009861d0006037401780f301421bc4003807701de07443e18e310a0637d40278c910e9e11ec38880f701c2219a07bc1d1000601dc00988fd0f4608ec41f908b19ea073c0ac866b1bde121c03540e1878a000c84491590f8612d43d38bdb01c205340e7826302fe11041b340ef8e4a1c8434a93fe81c303840a3817f039d037605782e5004502be00a80af000e000c00980dd00be003c71985e881bb02843788013002a02bc06e85c7073a187c2818b8481bb02d43b191f50c3a219c84480dd096a035c3498b5d112a4f8c68b83c081bb02d42ac87630ff226ec4cd879724d626cc5ae40af802a0f0c009861d01de03740578ef081bb262c06e40ef802a0f0c30e8013115e3b0206ec3b1016902be30e80150cbe0284378800300ee013c9788735181a17246828f8321fe43ec64880ff09d628ca00ac0150026177c00185ed01421bc430e807703321d8c1d8832710ce013c8448b57017a1a4c69380ae817b15642ef8fe50259005600a804f0046174400185ed01421bc430e807716ae04ec6498feb144e256c47a8f1d1f36247c4074015802a02ce191951a802b17b405980f324fe02cc02780fd002a0282059c023027a0286050812300262a540018077016602f40628abb001e017c02480dd0f86246c0278319073203e407785cb004603dc05a40f980262a5405080b3024602f406280dd1236013c1cc800300ee0c643e1804915ce1d4c57580f7896a0e0c93c40ef802602cc54a80bd018a037448d804f0006324403b40dd95762bb4001807715ce25fc574802b1e8a1d4401185cb10be55a461d83210671031600985f4817b028409183c30006004c05980bd00be02dc24440bd8026000c03b83c301562932059c0bd002602ca05ec013000601dc05e805f015608bc52640bd80262b2c00187c30142048c05e80b50046392c1db802f1c6203cc281820a817b12d40098acb0142048c00180491c961f0c1db90c08143004c51880bd0bda2cec57380a11596000c03b8a9508a6559c55d87c3079a25fc9f68cf90bfe1d8c25a8693032a03144e8830510ce035c8448ef30476083a06bc003036d031600180770f86008c7588e31005e3ee428180f304161e9c027823b192227bc4ee9378817b004c05080b39e8a0a62050c0a1002628c400180771e3602dc574802b15762b9c01187510b96217c18c95851146013a050c0131462017c00780f915750256652802280270034007800300ee004c5478ac317c62af2048c00d009b000c4ab40138026013413d800d000601dc0f18a48809b1934006888522b209b2009c64d0006004c2ef90510d7252ac7c04013800601dc00688850c9a004c8ac894b004600d644284f51c6201849838be315e5004e326800d000601dc0098129219217b40278e83234a0e440f18b611441004e0068885030900163218bf721c60f0c0028d5d2901001632185dd0c2a45343d08b488007001402780a1062200d400980910006013404a8df501663eb454d40b38166013426080bd0f6a0ef2026c0b301420cdc01a80910006031432880d70332013206bc0c50ca202cc01a80910026000c05a802305ce0f2445387b50f2a3882062c0c500be000c05a8023006a02446dc8a910ba2004c54c8a9b000a013c97180a0818b02cc01a80910026000c4428f9f079222046448d8f0f5a0ca2059c0a10026003412a800f11562fac05e40a18142003401a80b3110a004c4a540b38142003400788d10166291c32691d8816700340078013000a02440278b23012a37d45b88abe8143000c0488013014203bc9a640a180060282047c215290900d601a80b3011d00d60598095012237d401a8013000a) (ReplayFast.packedGroup 6 0x2fec00d803f0be227b42e987551da1006e01a804f00860e4c0018077089a02841ff848b05fa32040e881e700ea368c11584570016469465082e1196623bc5fd89c10de208ec66380f3044e0d24060800500260f340a882790ca21f0c38f802b003501d601a804f0142010c1c9800300ee0ffc2268005001646940098acd15ee4bbc4c18cc71942040407f83d505c208245558d9f00e900fe1c983ff05c2331c07f8101089a02d42e4803e8087002c021807b149d010e0058043149d01ee01a804f0016001452480130a262954050908f148a16ec3de90bb14a217b43928a47231a13bc79b88052031010e01a804f0016001452480130a2629544af800300ee11348d280a11342328466380ff148a16ec85d8d270f7a404c7f9872514a217b4523869513ce3cdc32c89fc807f27c403a4005800601dc00280430f0600ac0118035009e002c8d280a1007e1bac00388291b9a08c43d681210f16217c3c491c7235e23348be850b178e1cfa021c0050142010c0158abf00461a5461a4043800a002c0018035009e028400980771d063c6c3a095fd297e010c4b58a43151a289c27780cd2c7e17fc59089750d4e271c20381ec8087000c03b80130142002c01a804f234a00147418f1b0b2e52fcafe804312be29145108623015e1aac353812e8087000c03b80130142002c01a91a5000a3a0c78d8741297e57f41ff8f7b16ea24f47b1802303321f1c10e83491ea2447c58d83d5018e06c2002c013000a010c03d8a98808700143c18f9f0125001601a801300861e0c05b88af0009024e05b805e8087002c009804314a201ee3e189f68087002c0018035234a013c03b83ff07260d2406085dd0c8600d4027825b0c2e13ec74b8ea8806f02ac02f4035806a002c1248043014217c403d802b00461a5401b864b000e3c9c37290331a4e1d245554037806a0edc01b807b923600d2021c035008601ec48d8abe80f7010c01a8003012a51d403d83b9018901ee005801300064d1a021c3b7006a002c12480a1000601dc0628ac3148e2a3c7c48a2b0c961d2455e4035802600d4021802b1bea01ec55b8eb3154631c455f407b806a010c015802301421a5403d8007002659b401a80430056008c050869500f6001c009809306a22a92049c035008600ac01180a100f6001c05686f10dce1a5424784ba80f700d4009800300ee010c01580231bea02b418980a110d23ac405a80930d2a101442f8bb10ea23da4a0c4043806a004c005800301ae0ee43e1825319060dd403d813f014e0e34281879d0b4e14841bc92072332008c758804281af00d40098cf0816b4ecc54740ad8026002c2898a49006a291c05089e70a063e340798a0d014f0edc3e1820a806b002c0098095014e00d45248a550a2629143db8f93205900d600580a1000601dc01a8a9d11de585c6594035800601dc18980a7012a0284009803519ae27cc3d688af1276008c12280ad12da362c55540ad90522a445528731159a562c41d8f4d02be05744074035814e025400580a1006a035c01186c30bbe02d415680ac816b000c03b80b50141035e001807701421bac05680b594523e2454640a7812a002c57f8a51011a024c04ac00b0251024e001807701422a647c48a34811b0284009800319ae17b454c8987262a2b3c5568af30b7622bc38f893b004638c434b869b13d61424407406b93c20382031c0ab148d00d6009800b0006017ca2b807701422404321818f009a290c4af8a5114422914524845323de14344b6885d0baa2f2407d90291f9e0f5c2da8c22802b0cd4647400b802a018c01580350016124c049400b8f5a00d400380a1011a16ec005806300d6020404a884e811b0054031802b238e002c9818035000601dc0538c91009d01ae040805f26ae003c6478aa280c700d41e2801304be1d2c32880e5164a09cc4a680f9020a0d9c0769089178206aa01ac015078600d401bc0c5007d00d6005801500c602840098081163a0664011803f006e2ab45588aab154a13d444b9173006900de01b80611a31018e050801301b63abc05a805e806b4c0c19b800300ee1bc42e8861f12861434288896f155e2aac776831f064222fc47f877b0fea08b2005c015006a002c01fc02b00460284009803f0dd61a540358a2b1586077c077403f814200ac01186eb002600fc0318514807f2b0c9ff871e806b00d405b8035001600540508013011a0c8c73580d7007e346454c403f8142005401a800b15060234001801307860c8c73580d70256012441480ad155630ec8b98c7d00c608ec349811b13c60aa40768d0300fa00fc3c691f710e63f1c179412b92861f5c23340d78dca3abc80493c90dde436a056c829128a302a046c00300ee0054050804f11ea2d5c4aa88290f6e023449b8c0a811b0284009800300ee1bc437a86f712ba4bbc4bb8a2d1e9a035a01ac05f002602340c7800300ee002c00a80a1134a252c6c784f5009e00d401187d71a9e3462046c08d07862fda046c013115d002e001807700261f1c00a80a10bd6008c37580a7009e02b400380f90126124c3d681211922175c2ec85cb238e46bc8e68973281620a44ce8e0d10760ad47a689bf001602340704121974a1a546939033023b1d4455540f981ca335c4a68d2901da4c92049c093004502b605080150bd6008c37583c50026017c6d9800f0c96)))) (q (q (q (ReplayFast.packedGroup 6 0x2bfc2dd801b164a2c9c579880103ee39bc036807d109e208450b401b801a004c57f8005002a001c5918ae90c8612f402f800f006e002a009c0150026001a007c007000a00541df80030dca006c007864317e61bac0119159024d006e003800f002a0014591800d15d2004e3219158801f001400a80071646063c0078eb0801b1e0c0028015000e2c8c1df800300ee004c0068faf185a12f44408d8f0c0a4014072815704b609cc93082be801b004c4778005002a001c591800b001a008c5928d4f1461004e00988590b8e048c3c18005002a001c591800b0036010401a803f00be322402180230bb2175c34c8d27002a001400380230d32002c1df8bf30f5a20ec4c78af70b5e000c03b8059205200ac4da883d116608fc5964043800a00541df800717e61eb45918783033207dc0368b490dde357467b922680831e0c00a8005000e2c8c00585d10a1a008c19781991912353c3eb9647009d00fe01a8d8e806f349c34c80228027001400a80070f06004c09180351b1e2c8c02f801b0016322401b81f700461a646938af70ea2217c00183d300ed00de0918783000e002c0018077009e2d243498d2702622bda01ac005002a001c59183bf0016491445381eb096e2fdc3d682fd15a62b2c2dd8d3e8037001400a800716460efc00d832f114e2fdc758401b8dca001400a800716460efc001805f031e2fcc0938bca8027002c30e8005002a001c591806118e2008c0c7800f865e017a006c0610015001e00d800d000a00541df800b001e0cbc0f58439275a008c6fa87ad000e3ac43e18013124e1d4412e4013800a003c006832f00364eb4758953900262b9a003c01b000a003c9d6800700162af455b90bb0f622afa007c01b000e017c0078abd1002002c3de800d28162aec00a8005109e0204020908480370034002801b001e017c19780352a722b9c1338012806b0054002801b001e017c0f5832f0046172c00587ad0872229c1df89270ea200d43758695292e40ca01ac005001a1ec4574402b800601dc81489b903aa26f200dc00d28162b0c00a80050036017c0f584b70f5a0bf442b87ed20ad006e006898d005622140068015000a0104074400d801a003c4428005002a59e43e19424802b005400287b10036017c0078042803700d400a8005000601dc2f687c302521ec4542804f234a017c00d874f0ec64d9c42f80e908162ea201ac093110a08e400a401b831e0054001807701562924510873b1d35005600a8003000a0cbc02f807703c6455200ac023006a1bac00d8035006e00fc0058005114e2b0c00a8f3b1d8d0056561800b157e2af43d980810029010e0268a46806f00dc01a80230016000c03b804300be3f045248a51175247ba021c043009e00dc01180350e36002c00292451ada312c04085bb0f9601843db8ad1109e1fbc0374043800a010c5de87ad001600d401b9245269a0204011800300ee4ccc9818ed10ba22b4c9258ad0808700dc02f803500461a64005800300ee010c0228d4f2ccd0116001807701562952021c00300ee02ac5284037800a190c01b8bb3007f008c01a805f0d32000c0a14037806a190c0118005000601dc01b8d6d00be3f048ec40378c8652045a490771aca1614b1884fa806b006c01a80371576190c0028043007e2ecc6444043800a35b4644403f800601dc02784630c8656145268a3129020e546b39076806f09ec00d800300ee018c00640358046002c01a809114922ea437c8c18806b008c005892d15d1006e011800b000a003c2e5805f001a229c00d8aed15d21edc01a8acb0a1a35045758ec721ae2b9a01ac00b001e003402f801b000a229c01185cb1d9e2dac6738ae68037008c34a86eb00263ccc00540138016349c57b400b800a000c03b800b1546003c02f832f238e004c522801b155a0474768401b80162a8c007803500bd004e002800b1546003c02f81eb00261f0c5564013800a002c551800f00be07ac3d68439077e00345548ab1065e008c2af8695238e20a42fd8b670cd21ba405484bf0aca274c5d5827c8017002c5528643000a004c25e84f500162a940028013077e1f0c5f94013800601dc52280050026229c01b401380162a9400283c917ed002e002800300ee002c554800d1646004a005c00500161c6c001807700360cbc4538d6d1dde2ef4011826f0ba22914189843b006b1ec4002401b801613d400283b30c3a17b43e195090cea012408c401381562912005c005001635b42f684f48017013c001807706321bc40028a29156225bc07e813d00460cbc02f84631792472431085d50ba6273481488f1125627d412082090a2e0f740398164800b006c0028a910026289c01a804f01fa002c521800311ce01da009c00500362a4454e800b1486000c03b80ab00be2a340098a8f127602340308022802700d402780a1000a006c548800300ee004c54e800b14862a342dd895d0e4a3fcc741812312d646942e490ff123e3e6c58b81e1080e0a141ea401b800a006c5698035009e010c1c9800b00064694650823b00ee331c079807507fe368c114822b044e11341a480a30182079c05080131b822e3c1e68f5717f6320424582e1202227040e882fd11da053413c8aa509ce01143d685388037010c03a8035009e0e4c001807707fe368c114844d001646941a480a31942079c05086f11966) (ReplayFast.packedGroup 6 0xfc02181bd01660c4403a87ed072226f413381e110be174c2ea88b704521dea0f0c12311b624144de804300ea121405a89c51daa2d0c40a80ff0306078414381f108960dda143c077018a1c92133c0d7024e02cc026803f00be01d409087ed0b7616dc03b81f31152099c0a9864f023a02bc3bc80b51686060c61f822b137106f6059804d00be01d43f6804f04fa42544438889068210743c08c3f09da06f44dc8c8f1986245c418830284fb013c03a827b0d461a9484a8889136a0d04017877b01fe277213dc887009d09e602782759c3201da139c11f17b909260f98249103103560d980d4849322a4133881d0b06092206ac16f12a206b40c080d504df061c01141539bba22a412481530b0601a2136c46f043509ae2c185be84cf0c2c167957484cb010c48f84fe84c706443f1426182de06ea12fc19104bb06640df425b830a06fa12ac063024f52ec6bc8126849322a46ee874c848b05bc0114241832a08340118867113e067c733423f8d4217ea106c195041908f6817803c847305dc0dd42318e1618a43a2422f809a33f40204223803a1d9428e8d5509b908865ee86d11131086e05586668433094c4b84217832a24e210ac3950079038602780e10ccd0846021820fa22200f2106c181037d082e2ee8f1e84133e2403b42078366081a084c85d0211081e0d28068811f020c0478144816f10bc60b965329bd00b62f88077007a02dc079802c834701d44de804b137208a4204418f8346063c01941fb8b961a540fd41fd913622640d28bdc83f733f402641f980ee01cc0fbcf7b020a00f20fac1bf281a008a0f6c0730356227c1fe81730c324084011819d230e06ac0b9802302b2199c22981eb00c649fc04841eb835605cc487802283cf1d9c3b280d883cb00fc03180d71981000e01b80032351078e7f5815d26a105c6036805f0fde00aa05cc11b01720e2a009c85900250146028817082d30b540b441d58bba3922000c3150001058e28e81628197216c06541cb80ce486a003c37d000d04ce3848132838b197c38a40198cbe00620e1c65f12d105ee32f817a82fb197c0be40238d1e008a0dfc687004506ee345802282ef05dc011416d82da008a0dcc553004506de3608022836b1b1401141b38d92008a0d8c67d004505be0b7802282eb05d401141ab8d86008a0d4c54d00450696363802283471c3c011419f8e0e008a0ccc7050045065e3818022832b1af401141938d72008a0c8c5570045063e3868022830f156401141858aa2008a0c0c39d004505fe2f2802282e7177c011401390b6004a0b8c56f0ad905a6155849c82cb208c64740018002064a0b1c7691b2d056e89d8a1881a3172c0684135826a0af20abc59b0e55054e03288e082a316642e2414d80ce0a22012c0250441052606f856a828f179c2cf4145888e0b12014c0291411009e0138a008287019c4eb414188e6317a09fc331061104ee3b4829482731d9494f4137865614b2099c5dd12cd04c63b18df2825f15e47e5412d87764892095c7630d0504161da810482530a8c1764127aa6e0132090d3fd00550476a9a804081f703ec1d08e24820b043c3fb8d55020903be910863d01dd04663468022820b094c931838d10c6037c28e929f095e18fa07dca4519c6293a07cc10f0fee355462885f914ee093c94c80ef05e20be443180df09a61faa077c10f076a0e2a052d1a501ae199c03b803f00e6018c1ff897d194202441ea8bfb091602941558209036103a63548b4a81c302ac01f400380063eda06dc003072d035e0018b18818b000c97d4079800601e205ec0030a6902de0018fd28097000c02540b580063fd2059c00328bd02be0018ca2815b000ca2740a980061f02053c0032ac102860019132812b000c507409380064542048c00326dd023600192f28103000c6a4407b80063baa03bc00315dd01d6001899280e7000c54f406f800622c2036c003160d018e0018a7080bf000c585404f80062c3a026c00315650116001865a8087000c56a404180062b1201fc00314ad00f60018a3a806f000c580403580061f12015c00315f1006e0018b14802b338c52f40138eaa1d5c37f400f80060e9453891d3153d00360018a7119222a22005c3070525001e3f282ed0fc500160018cff15a9000e015804f000a001c001924500be006c0118015001a17b40098b23007a00d4015804f000a001c0019245001e017c00d802300161a646498d2711dd00d600280070006491400a8b2300be006c011801300162b2c6728ad28057000c00680b30029000e0068015292e000c00d8023000a229c02f93571c31000e0028015000e2c8c5758013159600342f6804915ce000c027819102322ffa001c01b0046000c8c780768037001400a8007001a17b402483bf0332006c91387c31879006e00385df002a000c00685ed0ec6219c19380bd21110036003800d0046177c00d400d8016001400a8007164600345748aff0b762bcc3de802b00be4914040904515f900ae0068af315fe001400a80071646536c574401b801a0014197805f000e002c0098acf15fe00545918ae900062bcc24188010652323c4108e6f0056489c00d90211bfe50e4935402b800e001400a80672ae60f6a00dc007002a54540019259125d004e0068005002a001c59183bf0016190c2ee8bf3097a1eb402f801315d2)) (q (ReplayFast.packedGroup 6 0x13208ec05f0daa00ac08e8173009a02cc0a48165993601b20a4c06700ca571c5a187630852022a08ec1650daa01940ae806d00f6571c5a18497094610a43338149023a018a0a4c7630f06019c040868918ea05220b2c6d50de50576026802b00be1ef464d805e829b06ac0b995c7033604be8108618824f1a4c6c181aa824306440df40e9a112491c03e40dbaae207d41b340d790ca491c07640ab830a1fa2054c023037e071c6d2409b830e1da43f1408384561dea023c0471c2e02aa023c8630ed205dc1fc400b824e002c023807701ae03a4041821511520882045c229030a47ec01181bf038e07c2023c0470016049c026805f010603a406b871b0b76022c020809b01b605cc44f8bdd015201b401c8763030a1f8c0118625037d02a63e3882502e202a442740db824e1c6c00580830116010404d808d0cce017c02685bb04aa03a406b811d01b605c464c87bd0055047602f86eb08c601342dd803f062201d409184850072227c02183fd1fe6174448f8f9b0e4a3c741ea8265050a2c5a04dc00b024e022c020805f009a16ec07480d70d2604840548c9b00da00e466f80428117049c02f804700160134652808b0136035c12a8127009a00fc65281b3034a01a434985f10622020c3b182290156199c231811d050602bc301834307a90476093804d0be216ec12a803f0622020c06b814d2412089c4108121015202bc427876f0bee180a055c29b27f611bc0d894f88117011c005808301ae022c093805f009a026e06d821f2d0600aa045c5f10e36023411485c3113e2f740c2858b025e13f2023c00b024e013402f808301ae00dc02388a900ee02ac333815d023a02344428127007e01d4074812304aa035c242869302ca20a43db85bb056a449c49a808b1ee63834067809b202e1394280853882cb20a43db87c702e2323a0aec127009a00dc3db80d7003e036c0b88164811720a43db8f730bfa216469386f7011502ae093804d0b7600dc41487b7110a095401f831100ea035c2428463109e05c43e3801f1c1a449c15a80ab023a0f741ea81890686026c35390170c05026e45c899d1025011e09380370016013412a808301ae026c1fe8bdd0852199c11080468157213c42a82b502e20b5418187c711f60a3a023c56100be20a43db807500ee16ec6f782b5008e07f204dc12700be00dc414804d0f6e002c01f8075010603a412a80d7042a228403b86930b76213c0b88103023a048405789ab1c1a026a045ce0d0f161e241218a14808f1edc0af815d02c226e4467840d1c1a22ec3ad85070f11002e093804f00be095401f808301d2035c023808b1042087c4148037016604840058649010e086c324837d004235540a9400b809e017c400804304fa002c131408b816602ac07480d7008e07cc093804f00be00fc041812101262004427804f10021a4c38d804d00ea16b41238889083a102c333808b08c202bc0568529016a193c50e80210e8a38c453b8042848f409402740ab824e013c02f8c79024101c6400802a808f049c027803f010603a406b848500ee01c4021804701561bac0bf826700be01342dd80b3048d002e010876306fa1f8c0c88187030a11bc01984270015099e37b86eb0dca017c410821f1052032401b87630fc606440c3818504ce3534333800708de0c1c5b7426780ea1a4c35786ad037626e4003880904c7281c33340ab80be013403b85bb009e01d471c87230d5a1a640559025137102ae02f804d00ee16ec02780ab0cce02cc1238821043e20a40648037035e1d8c01082630065091e717802a819320c4064404780ee013c71c8077009e017c03a8123090a011c38e86f7110e201c4048b16808f013c02f8485204a017c02680770b7601d409180b3008d01c602f804d00ea048c05986f11fe616ec39286f10b764094023cd270b6a26e446786a9162e231c48b892500e2011c181862f09ed08a63b1883f04c507860f087e2842b22a4aba88a1061637720f0c18500d1054e53b8906828f1de43c08757056e009a041c08301d309548eb8215007d022e22a8780810f1c2428f81310c6e09346aa4083811602cc09381210fda035c0418859010e03a401c811f815e1de2074c127009a017c06b808b010e03a403b80b30fda087c64740e983e619240a98248810f020c42c80b3024e00fc09087ed08c2013a041c08b024e013402f803f0242035c1c8811f00ee021c027808301d21914020408781ae049c04580b3009a095401f831102421fb442f80b50072047405781e08107017c03b85bb007e013c40c809301d201042ee8083010e00cc1288147015620e43334087810e147c1148ba68107020c08686390453322c0c741f1848e00ca08fc1f30c9209240a9804f012607c402085dd026608a408f881e848f0a7c095422986160b3c13684ac82a7205c0a941f1809a013c0498cfd0d261a7c0bf81970c6e1d1428f826a83c344fc61f41bd820203fc025408b81ae049c2428255024200fc02181bd01660134188805f00ea1fb402b805b03c211ac380810106ee022c0f88829048e240c46e8267122a215c181850f05661dec1a68fb9138907c606b82550242049c02f804d0166121401f81bd00ae1fb48d4884f048e099c481405b8b62016a02bc7ed1062323c428807705fa0b544548b872aea015c03641e181ae049c24282550242) (ReplayFast.packedGroup 6 0x13401e839f01b217447188eed08a241fc7cd85050eae417402540d9800604dc06c813a800b010c02f804d005600147be817b013b42ec01b4005805602cc021803f00be013401e800500c2174401b8f9b060226146ca817100da1d9c3b2903528b2027427182ff2122012a002c6cd02fa04bc44f8deb0009042e085852282f7079c6ca4169800603ee05980fb10d904de3668003026e05346ec844316860b0444c81dd0c324aac0b4414d834e06740a2c6192042008a09bc6cd020604dc810814d038504de0fa81bf0e661852097c1550d9a05f40e395c681b31b340018fa70e6604bc0d840058656001403385870c323f6c50587f0800b0cac03482c307f204dc0a28fdb1fe205ec002408583aa000c00586cd03a601cc03180a1007e07ac04280d90086345410580e32b8e2d0c2218dd90582077206cc00303a600fc03981d501421b34005806303d6021401f866707fe0c4402f8075016600ac06c85c702e603b46508eed03fe25f46c4875501fe053c85082e281b3389c7be40858c9e1b3446180850086177468a884b01b1021603180730006002c0aa864f0d9a230c01f831100ea048c2f8802b09c2571c5a183fd246e066c776897d0eaa03fc0428349031a12320f5c31100da05c40f5820b09be02cc0f6ce79005507ae036837102e2010c29e805f009a02cc015805b08260c6c0de41dda04245ec3f441d982e6408c0df419b830a066c79e80d882771b340b98613184a3f6c09d41d58d9a074c05081d90c8217743098003007e00f4031807303aa227c1fe8b8e83ab41cc26581d483b3000c01f8063007a307c02141d38006002c437412f837e3f6c09741c782e609140b7902103874aac0dd41b9827618620d8c173037604ec955417d82e61b3491b81b116e642bc80e802282d33f6c0dd4151891612340e981d88277008c6f481ba802b0a5c2e081450385000e001801510dd03762bf8150800b06e412e4003802a01cc0028003150603741fe842f216222544498a83027605a4021804d02fa05cc017806101e649fc01b417d876200dc030818503ea066a0b4c3230bba0cb4751413b8cce0c8c03b813b0086031465a803d040a03941d581690b8e03b431082132aa105a6026802b0762186401b84df20421ecc8ee413b80ee023c65a803c81bb0014001832301ba1b340b495c68007000c366807700e600146ef843f150e00f40ef81ab0d261bac39080768007072c09d80050396071c05a802b087e013402480b302fa010c0b8832307521dec0018227226905f6024842f21620c8c751864106ba0d6c0be8256838f02d401581710166071a0ebc25700d1072e036815d00ed071e6b1946682d3039ca6f400582d204ec01e8005150605a43668063038e039cae3842f2162072c02180fd005e05cc0c281f4839717743208e6f04ad071e3668ea3008603f40178173184a18643999021037d05a600280dd80de2a0a002c06d005601cc02f925f01ba001409dc9a31f090016366853b00c600f409d8043200e217400286e50df205cc0df413b82e201b4015811b8bba190430984df016639e206ec21f0056017c036806300e611645c3925f0a7605c405a8075002a17c403b806f01ba227434981ab1bbe1bac08d803d01ca0f0208dc5430a8214fc0ef8e850cc212444268e79063605a427940dd80ee116403a83fd085e12340eb866703ba03740f5408f8bba4b0a03ec323046605f200ac3e9005601f40268015011e03cc93f803700c2071a08bc5dd01da268c05fc24b0235023e01581cb00fb010c04781ab0bba005419183911ef2012405f842f216201f430c8ccf204213e408a81bf0716093c0c7407d86460d740fa817d035201f205fc5dd002a0c8c433839106c203a444e84d10c261904037408f8bba00540268323072202fc07380e5009204ec6ef8117085e3a94730835f2b8e03a4852808f02f504ee21f9618822f005405f80e706460e4409d835f2b8e03a4113806d02e207cc08b81ed070e1e3423f8c5905d604e413f80370f5a2e5a0f6c23b03da02020f9c32324fe0e2c01b823b03db1ecc642413b802a02fc2ee8323072242c41ae81ed02fa01f409d927f071600dc11d87b3190a39ac036413b8646045c0f9838724ee08ec04080330f66321409d806c83e70e149ec847e82fb092c0be868883db0c8c30784f904ae1114125817d871609dc0e482eb08fd02fe2ee832307224e641b082cb085e42c42208ddf0c2a186427c8ccf088a0454303817d017d072e01781c78c3a00ac1c881ab02e6071c07381cb00be07b40fa853b24be01b4ae38185216107b60738173035610bc7d18217113a03a4034857d09f24aac0df41cb81ca05cc0d58045012a40840fa80231f46351449c41c782e606ac30e804d00560054191839106c2072c30a8619085e42c48108587004606fc44c81c70e663d64739926703da000a00ac00f01ca3de44d182151bbe18648108015008608840f9802f25aa008a110c0f303e5085621f83c0802b005471241f38722003c10a89a31f0a03940f9801500c6199c11083c11bbe01bc44e422187fa42c46f786d502b2186427c908906c608cc05f4215885e451a00ac39b002a29a20f9ce2500e507c63a8882b178507660ec8920836305cc0cd8fdb004606ec2bc92aa833705cc30a86190e6615e40df40d38146034a0c4c0411bda))) (q (q (ReplayFast.packedGroup 6 0x355412c8b4d00321104acb8cce8033355444f8ddd0da608d481f400f8076199c000804100e601d405e806308f6024444f955b07fa110421f85cb00c2003c324808700ca210453b803302a607a40868d550032073a032c7630fca01941c48e0921121eac433926903d208c2030c78306de217c2ff87570eaa0184051814e8123172c88d405181b2009c01d800107d2010440b8b43102a41ec6ee84410b9602b43b180512112147411187d30f3609a4823836680a31d8c4338d55049a08cc098822506ca456c13587d5053e06841188268807706540bf80fb032e05a419381bb030e05b45a1402181b2009c1f4802b00020104056807302c200ec01280078ec60004195809100a20534010837d000e29dc6aa83f5029648dc21980f100ca0b7a048c477014e20fc28f84c30261009601f85cb00c6002c68f83110eaa1d5c2e585ff027e447c012403b8ec60c94217815f1af600ec6aa82a32ac9009e1f4802b00020104056805f009a01cc03a80d90086009c22580a108ba114c22d8667065639046ee80b7007e02742e480b301a61be47cd88d701a204fc3b940518ec60cac5a18b5b1c160fd41f9816702d61f5415080330a3609a4727402787d20134021802b00be027400083e90082013402185c9005602b4059805f00e601d406c80ef1f3601440178e31047e14142ff813f013e009c01f90910225009e0218041005e17242ff809f018233e4349802b027e38c428280f3228a009c44f83fd24fe199c03a80bd00c63bb408080f6804f0cdc3f688930ef230fc3ab8227004e0d9c1c8910e80a30fa400080d900be010405980ad005602ac0288803100a00040208043007e172403a871b110a17fc06786b70bf501463bc809100020134020804301de00fc3b185c90bfe033c028810b10ca037c7f78187048102460488001009a010402180ef032a1fb45a1877903060674028810b10ca09bc06f409180020134020804301de01cc048812e821700fc02680430b9230242ff803d019e014412983b524c6042c1c34091832a2d0c333803f07fe00fc2e48c09007a07bc2ff80c1035a056404840518eaa1d5c01f807500c6002c60f8b29116633e4028877281570654000804d00be010405980ad0056010c07786670ec645140b783fd112642c41148185015651041418033033e04640ac83d882df0654000804d00be010405980ad0056010c09795c70fda05bca3383b1046606020b7c5c900e61de43ab8c3f044e05bc892800f221d05be0c18337044e009c11691250b6e23ac01e884f130a0322077c5c900ea03bc01f80d30df238c40688505212217fc09f8fb9022722cc3b940d38ec606540698113033e06643708137006610cc0b782a118261fac0c3830681df1724192842f19f217fc34980c1113e03bc1b24169832a03ec0c2955a82c3065c069415f885e12aa0aacddd032e05fc07d81bb030a05bc034414d908220fc53d8032816f0cac21780b7133e571a089c841107e044c0cf803281a706543b181130dc2034a089c841107e00cc0ba8119030a1f4c91c403b9af600ec6aa81130546361209fc5cb1d6904de5a181e081a7065409b8185030e48dc03480d3027705bc4a8413797120832097c195113d040e0368171016602b40f640fb832e06540bf81be81df1fb42ae4015913e3774369801481b30004059886b005601b4026805f1a260102069c181047102e618a860880c3113c82e403181b23d2200ec755029d00164018cbe800705bc1fa40018006001400080610bba40240b980fb00ea01cc026803f008600ac333807708a60ffc718850903c62c6c78e815f101e017a000c061003a000c00280b902d201cc026803f005600041c8800b073e00f40828645165e043c79380370a0616940e287b30ea207346ab838c800301342f880030c3a001403b80310cce01cc1b480770dd6114c01f83130be23e2401e8645165e04142818037223e3c747ab87b30ea220ec000817880631bac039866708a600fc1ff806303ca3e244be81e3013e034c7ab803081b33fbc44788668173018400e8003000a02e40b4803d00e600fc1048666817306ac68a820b010b40840fa406180c20014037815480f307640dd81bf0c8a3f6c810807880cb1da42a787e2803b001400180650d2603ec00e406581660014037800300c2040c44c87ed1686060c0a681a7033a186481087ff01f601d4039804d00be010c03b85bb1c621c7c34b89fc80c3001400180fb03950076026805f00ee03146934005810a001400e86cd0c8217743098b2f0996037c3fe80ef1e4d00760018085000a3a8c32085dd16ee478c00e80c102d201cc01f803d0cce0e7c1898f20803b3a8c7ed86cd0c8217743098b770656365406e84d122f61d140328a771416419c37684770bc619543b64005810a000c2f883e900ea01cc01f8043000a2184432817301da0074333831307fe114c125809107aa05841418225044e00ac7768da3069a27741cf88e320bd0076042804300be0134015801d013a05cc43283b51f0e498a00ec0ed003a010c0b9886510c20134030803711f2096405c8271027e08940b8806d016a087c8e0400580060fa40398085000a01cc3338453000600fc1ff831300861b3406c864f1efa184c071902103ea3bb43a780b5168629fa06cc02b000601cc3338453007e0ffc189804300be) (ReplayFast.packedGroup 6 0x46a028c3e9020500ee689804c800b0fa40e583e900a600fc03b8005008200042ba8037005601940bf805f0076043c77a818f00a100ee1f48005008200fc01e80cd00ee014c0008575006e00ac02f8829009a00d40248fd70fda494401d40658ea20fa400085cb0d2a026476881090cce05644db4053801600141f4803f07d2018c188804100ee017c03a802b009a02b40598ca5005a199c10e80391ea621644e385310ef100e642f8eb72812004a002c3e9000200e40328063001600f401587c700f601dc01f805f009a02cc001812707d201dc375805f0b760c4403a805310b217642eb800500f2199c47387250e3e04943318349069625d415b806a80f30c441f4807700be0004214808d2b8e1fb40c1807f0106056a029c3e900ee1bac188805f00ea217c029866711ce3fac07a89dd138a14c403f405386220fa403b805f00ea00042428885079e10a404695c70fda060c03f891d138a01e483f8053084101fe88980c9191d01e64e289b9018608ac1a54061800210e41dd82c701ae39bc379886703161b5436b851d025a18340884045800201845af847508e61974018402183560114010406fa53a3d2410c84750cb9000e0d58173005a000400f80210ec605240228bdd00f2227cae3818f0c56219c830800310823a42032c0010aea007a028c10f0c7e140c02840618002467c129821910ca037c782928d00623d2417d84cb1bbe4ab2028cd87230a2afa018c8650ec600c2025c0011dae007c69486f2808f177463f8866805306ac014402382fe00043b1807f0de64ebc4338023211100ee0008ec7078e227a011c17f030e058c26e4003902e05fc00080bb0162000c01181ad031e1f6c3e9849f220900b60168029800210a401495c702760602016c001085206cc0d28b4300d20a6c1859579008d00a60008429113e571c122818703221f6c183846f1625009e28e8110804b27143bc402182e6184c0428614803b1b3400088a90492226200cc6cd000222a46ad82731131004e2ff8773018e2772007c9810001001e00088a90d9a343c684817303fa356c1678b1117ba07d48a04003803a06ec0d980688003003c1f4802b000600dc01280010082017c003807718761314026400f801e000c00d83e9005600dc01280010082017c003807700e6036403786e50dd61bd437b801902fe00fc0098667003a00840d98260804348dc06c800700de390a00ec1a504b5004e3a8845306260ffc42f85cd0b9e26ac61d83d51e9a0b740d1400f87d2000c01b802b0002010402f800700ee01cc03a80d900de010c06285c9091e187c00c8511007e43ec4d58eb7119e02e46c4400387d200ac0008041000e01dc0fd83e90042001c06c87c700de000c00e803f00e6199c22981f90149000e01483e9004200fc01580010082017c003807700e6036402190fb0b923e3487f909101e6000c00780a108a6004c333400f8cba06bc07985c9007e01d400780130cce2c6c7688fa51f7e1d5445e40138cba20fc0ba80a706563744025400f807e01d4031800b0622347c88f8012800703643b183e900e6003c22580a108a6199c1958002801f001c06c83e9000201040108783004e00fc015876300be01dc039800f05fe122c24883fd07fe07440ef8667007a1b8406a813680530fa4010803f00560364000804100be001c03b80730dca0314375817f005a00ec32e80288077043431f943f009900a600383e900ee1bac062803b004200fc01587830002010403980d90f8e01bc013801d17f6199c014831307fe2c6c0f2911f068e0f54063836a80970fd41fd8181246e1f7c0d280228077001c1f480770dd601cc06c806f08a600743334029807e07dc333402587d200ac000804100be001c03b807301b220844148831006e1d8c0108025089602842298667065607ec0014025800e03641f48037007e00040208077001e07ec1f4803f01b21f1c003806f004a0074052400f806e010c2e489e72122140c00780811f29009e01f803700e6002c1cf8081007a3e5408285030086031478140038dc204dc2198002804b0fa400380d900de00740fc8666804303641f4800700560004020807700de07ec00c401d99ba06cc0d292371c8500668a281b3034a42c47214017862e00a42ca877c802b05d40cf81ba801f172403980750142018c64691031a3e03fc00e400780020fa4020805f009a01cc06c80b30056009c007844b01421174229845b0cce0cac7208ddd02aa02dc01f8007006e20a43a88c451726142c2838315062e012a007c02707d200ac0008041015a02cc02f804d00e601d406c800f006e005401f8019032a05fc0cb81bb02b2562c33381db002d00663a888290b96217c5cc8b2d062e0cfc19c8600802f06540bf80fb02aa065c0dd8121030e10c414d8175006605dc18383f305f2506a00ac3e90056003c01b875100be20a40138001008202b4059804d00e601d406c80150cce34b45cc8005165a361c0f887ed100a089c100823b0a0e05a42e5885f017a0c845a691b5117600f41c888cf0806054200ac325085e005c0ed8217127200546ee873d05363a74267876928f2025a007c02707d200ac0008041015a01cc06c80210cce003c01f8019032a05fc0cb81bb02b22c6a00cc03f0b96009407c823c801f008401383e90056000402080ad00be0364028800f0762)) (q (ReplayFast.packedGroup 6 0x479200bc0070aea005a00ac00707d2029c0254005800e00140168181010500161f480b3002a010405783e9001e00ac02f88870d621acc0028888802b003c01183e90cce00ac00a8be300e5005600381730052009402e80150092007401e806100f201a401b809b0616014c3cc828080bf008c00783e900e1008e1f4805e803f0174011400382e6007c001404f8d4a198c42f8a25063a00442d14047a33a003a01cc03900d601bc327804f24de019c30b833d00f5011602085cb0d3e0fa4117403187d201d2007c3e9001d00b63b18033005a0934ad5402382e600cc0188029010201840428065036e021c046860f0352162c26e81bf02ae008a001c0270006365403281b700890036013808b0601000e0b9800d00fa01fc3b28177037100062ee8033008e000403e876502ee000a02dc7630bba01f4044400380b6000c0b98144808f00cc0b988668003011c0004005800a051a046c0e90001022e08b800081132234000408784ae0002042c5710001020eac4800081030704000407f98fe000203ec327000101ee1e0800080f30f6c000406f90160002035c9a30001019e844800080cb0b1c000405d80ba0002030c5450001016e0a1800080af001420f4053a3fa0002028c7190001013ea438000809b49fc000404ba50a0002022d15d000100fe1d38000807b039c000403981ca000201bc359000100d6191800080670c94000403188460002016c233000100a61dd8000804f0ea400040198002081454380192559002e00080290bba190400591ff0d9610d4a15802707b500a62528000804b000407289a3002b000402e8763003a151409681b50029008e00085810afe0252010c0010752094c93f81050272012403e8114803f05cc00f40178002017419187f30282151441f80670a961f9c6c982a5040a005a005c0010bba19043dd800b02660eec047861300920374456803304a24aa200ac0012112061c00a84370151007e1d88000803b05cc3b18067036e022a00bc001075202fa00ac001030e036a006cd9b0001002e0008237046647fc0eb4005866e000600683e9001e001c000800b000a00fa009ccab008100060598000800f0fa400b400592f2086a001c1b5036e01a2000c86f007e00ac0078001003a01ca000c86f00261c6c01f802b001e01d400185f1004621bc009803f0006005c0038015001e00ac02f8801000a4234242807512f2018c18880010d461a944dc8903004100563b181730326005412f801f0065001e437800680472814036401390de00ac0098073001e00fc00ecb3f00bd004e059886f00ee00fc015800f0006017c00b8007003a01dc007805f211a20042428075212a32a471c8889110e38644da89b907fa1a4c46e801300c60c44010c9170042214416c8302804320c4064841108d60dba009c1730ec611b4195929b1c160fcc0ba812902ee0a8432e81bf0066004c745401f854204ac0c388d8803b01b405a821f1b3a20043bd8e79191e2792000c00104f5006e00082788033000490740178002024a009c0011841003e000804e800f0004070400380020fa40498003000e003600083e90056013c02f803f167e01ca003c3e9001600ac02f8007007d000e0598002800f00040278c6712f2199a001c00107d200ac027805f008200fc03a91231002221c68381070006032c0094005883608ac8514003843a217c84a8d07002d000600283e9005600041f480370086017c85d804c80030fa400381cb000e000c1f4800112f20014021800d001e011443281731f0e4a72007c00500020ebc4bc8253009202fc01080ed16be0ec4a7a8f8712f23bd403787970061003600380050006000405983e912f2199c03b802b008601d402f8041015e17242ff80c11f4200fc189803880070fa400380770056017c059804d02ca0fa402680b300c6001c03b802b000a010c03a805f0002000c091800d023a012c5ee800b001e06ac0b98029113e571c33387ed00ae038c663805b0c32040407f84df004a26f2007c3e902460034025803f0622001402185d110be0fa402f8005008602cc03b804d0b76048c006804b007e0c4400785d11f3600ac3ab8755037a00ba007c831221500361f4807700be01342dd8005016600ac0218075008202bc00685c9194a03fc01686671922277446295768007001c1f4804d00c601dc0028043007a03f4006800307d2017c00081270de5000e00083e900c60014021803d01fa003476b8077027a000a006c3e900ee00140218f8d0081001e1f480b300360fa402680b3000222a400683af01d6199c0158005008600f4007817100da02d410f8019000e174437c87791f361f3c6b984e30269006e0078171016a0064327801c8033047c015400d87d2018c0288001007e22a40028043001e02d400c80070d9a1744687800c8033010c1888f55008100161f48005043e05c4015801900ee017c7eb804c800b0014000801b003e3de4000857500c1006e1f48005003201dc020802307d200ac01b875100be000421c882900360eec02680351fae1fb402983232c71014e0008439113e0eec6528207061608dc232402387d2010400c8077000a017c0268ca50045006602986410bba0062029c00500a20fa400088a9177200ac01b81710311014600088a901110016002800113020fa4015800502e201b402880410d9a) (ReplayFast.packedGroup 4 0x507d2017c011800f00620034000800300c600ac05a800700e6221c027925e800f121405983e9001a00140188023001e001c0158001043e35c49b386a50d46468402b400787d2001402f800f001a008c05a802b0002087c1e888870cc6497a000c3e9000a003c018800d00be008c0018063043e00ac05a800b0cce00cc0008073110e497c2b3801126ce2e1c1fe84190506234c02a858f122224a4169828d00122894101877b0efe1ef42f984f280030fa40068023002e001c1f4800b0cce000400f400b800a003c018805f00460fa400680b50056087c1e8888724be159c9b38059170e103c02a89b5051624fc4e3815d0d69000e02f800f07d2000c009800707d2000c02680f3001600540178042802b003c02f83e9000e005409982748007008c006800707d2002c0018017808200ec015400b80be003c1f4866700160fa4007800d005600d401f80b300a1003600283e900d9002e8ce8072800b0fa4007805f000a004c00383e9000a002c00680630066017c02d8043003600e4107400d800e003c1f4805f001a004a005c3e9001e00140158045000e0fa433380050056017c00b8063008e01cc014801900ee00e400582108033008ca6d800e802f001c01a804d0096094c01381c909aa022c32e80170f1a11fc01093870032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473764 : (runProg 6 (evenMask 217) (s2473764,get4 s2473764 0) p2473764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  intro h44 h58 h59 h61 h63 h64 h84 h100 h114 h120 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u140 := (R Z3432 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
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
  have good : Claims4 f s2473764 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z3997,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),(R (R Z3102 u122 122) u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u84 Z1003 84),(R Z4083 u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R Z1585 u127 127),Z2315⟩,⟨⟨Z493,Z3498,Z493,Z493⟩,⟨Z1178,Z4155,Z1178,Z1178⟩,(R (R Z1745 u100 100) u114 114),(R u63 Z2401 63)⟩,⟨⟨(R Z632 u69 69),Z3924,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1360,(R u70 Z1946 70),(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨Z35,Z2806,Z35,Z35⟩,⟨(R u65 Z835 65),Z4016,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1505,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),(R Z3210 u122 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z4100,Z1045,Z1045⟩,Z1625,Z2336⟩,⟨⟨Z526,Z3613,Z526,Z526⟩,(R u57 Z1235 57),(R Z1794 u100 100),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3943,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1388,(R u71 Z1999 71),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2845,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z4049,Z913,Z913⟩,Z1526,Z2250⟩,⟨⟨Z421,Z3327,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4118,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨Z563,Z3756,Z563,Z563⟩,Z1280,Z1866,Z2477⟩,⟨⟨(R u71 Z721 71),Z3961,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u84 Z1415 84),(R Z2061 u120 120),Z2664⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z2942 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z979 84),Z4066,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1546,Z2278⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,⟨(R u7 Z1127 7),(R Z4136 u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1695,Z2380⟩,⟨⟨Z599,Z3908,Z599,Z599⟩,(R Z1318 u122 122),Z1905,(R u57 Z2506 57)⟩,⟨⟨Z760,Z3979,Z760,Z760⟩,Z1456,(R u121 Z2098 121),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2768,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z804 1),(R Z4001 u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,Z2152⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z4087,Z1019,Z1019⟩,Z1604,Z2324⟩,⟨⟨Z504,Z3517,Z504,Z504⟩,⟨(R u84 Z1194 84),Z4160,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1751,Z2413⟩,⟨⟨(R u6 Z641 6),Z3928,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1371 u123 123),(R u70 Z1951 70),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2811 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z854,(R Z4020 u100 100),Z854,Z854⟩,Z1511,Z2198⟩,⟨⟨(R u1 Z385 1),Z3306,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,(R Z4105 u100 100),Z1057,Z1057⟩,Z1629,Z2341⟩,⟨⟨Z530,Z3641,Z530,Z530⟩,(R u121 Z1252 121),Z1800,Z2462⟩,⟨⟨(R u70 Z677 70),Z3949,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u84 Z1403 84),(R u71 Z2004 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z2857 u120 120) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z925 84),Z4053,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1533,Z2256⟩,⟨⟨Z433,Z3353,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4123,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1659 1),Z2365⟩,⟨⟨Z568,Z3854,Z568,Z568⟩,(R (R Z1292 u58 58) u154 154),Z1880,Z2485⟩,⟨⟨(R u71 Z729 71),(R Z3965 u114 114),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u84 Z1419 84),(R u57 Z2067 57),Z2706⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3052,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z986 84),(R Z4070 u114 114),(R u84 Z986 84),(R u84 Z986 84)⟩,(R u63 Z1552 63),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨(R u71 Z1142 71),Z4141,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1701,Z2384⟩,⟨⟨Z610,Z3912,Z610,Z610⟩,Z1322,(R u6 Z1915 6),(R u121 Z2531 121)⟩,⟨⟨Z772,Z3985,Z772,Z772⟩,Z1462,(R u121 Z2106 121),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2777,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z811 1),Z4005,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1492,Z2161⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3198,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z4092,Z1031,Z1031⟩,(R (R Z1612 u64 64) u160 160),(R Z2328 u125 125)⟩,⟨⟨Z512,Z3524,Z512,Z512⟩,(R u57 Z1220 57),Z1760,(R Z2429 u127 127)⟩,⟨⟨(R u6 Z648 6),(R Z3932 u120 120),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R u7 Z1965 7),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u63 Z2815 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z872 84),Z4024,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1516,Z2207⟩,⟨⟨(R u65 Z402 65),(R (R Z3315 u120 120) u127 127),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),(R (R Z4109 u100 100) u120 120),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,Z2346⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3661,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 Z1260 121),(R (R Z1820 u44 44) u164 164),Z2466⟩,⟨⟨(R u7 Z688 7),Z3953,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1407,Z2017,Z2649⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z2881 u64 64) u184 184),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z931 84),Z4057,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1537,Z2265⟩,⟨⟨Z442,Z3376,Z442,Z442⟩,⟨Z1105,Z4127,Z1105,Z1105⟩,(R u65 Z1676 65),Z2369⟩,⟨⟨Z576,Z3897,Z576,Z576⟩,Z1296,Z1886,(R u57 Z2490 57)⟩,⟨⟨Z739,Z3969,Z739,Z739⟩,Z1433,(R u57 Z2076 57),Z2727⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z992 84),Z4074,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1563,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z473,Z3441,Z473,Z473⟩,⟨(R u71 Z1150 71),Z4145,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1710,(R u63 Z2388 63)⟩,⟨⟨Z618,(R Z3916 u100 100),Z618,Z618⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1924 6),Z2548⟩,⟨⟨Z781,Z3989,Z781,Z781⟩,Z1471,Z2117,Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2800 u114 114) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z828 65),Z4009,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1497,(R Z2168 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z4096,Z1037,Z1037⟩,Z1619,Z2332⟩,⟨⟨Z521,Z3547,Z521,Z521⟩,(R u57 Z1229 57),Z1783,(R Z2434 u127 127)⟩,⟨⟨(R u70 Z661 70),Z3936,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1381,(R u71 Z1991 71),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z2821 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z896 u114 114),(R Z4028 u120 120),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1520,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z409 65),Z3320,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1076 6),Z4114,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,Z2356⟩,⟨⟨Z556,Z3696,Z556,Z556⟩,Z1271,(R (R Z1825 u44 44) u164 164),Z2471⟩,⟨⟨(R u7 Z701 7),Z3957,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,Z2025,Z2655⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2926 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z4061,Z939,Z939⟩,(R u63 Z1541 63),(R Z2273 u100 100)⟩,⟨⟨Z451,Z3384,Z451,Z451⟩,⟨(R u7 Z1118 7),Z4132,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1684 65),Z2376⟩,⟨⟨Z580,Z3902,Z580,Z580⟩,Z1303,Z1895,(R u57 Z2499 57)⟩,⟨⟨Z751,Z3973,Z751,Z751⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2083 57),Z2733⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3098,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u84 Z999 84),Z4079,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1572,Z2307⟩,⟨⟨Z480,Z3488,Z480,Z480⟩,⟨(R u71 Z1156 71),(R Z4150 u114 114),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,(R u63 Z2394 63)⟩,⟨⟨(R Z627 u69 69),Z3920,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1353,(R u70 Z1938 70),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z789,Z3993,Z789,Z789⟩,(R Z1479 u125 125),Z2135,Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2765,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z798 1),Z3998,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1484,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),(R Z3104 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4084,Z1004,Z1004⟩,(R Z1586 u127 127),Z2317⟩,⟨⟨Z495,Z3500,Z495,Z495⟩,⟨(R Z1184 u20 20),Z4156,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1746,Z2409⟩,⟨⟨Z633,(R Z3925 u114 114),Z633,Z633⟩,Z1362,(R u70 Z1947 70),Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2807,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z837 65),Z4017,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1508,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),(R u63 Z3231 63),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,(R Z4102 u100 100),Z1048,Z1048⟩,Z1626,Z2337⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,(R u121 Z1246 121),(R Z1795 u100 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3944,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R u71 Z2000 71),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2853 u120 120) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z4050,Z916,Z916⟩,Z1528,Z2252⟩,⟨⟨Z424,Z3328,Z424,Z424⟩,⟨(R u70 Z1093 70),(R Z4119 u120 120),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨Z564,Z3816,Z564,Z564⟩,Z1281,Z1869,Z2482⟩,⟨⟨(R u71 Z723 71),Z3962,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u84 Z1416 84),(R (R Z2062 u100 100) u120 120),(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2943 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z980 84),Z4067,(R u84 Z980 84),(R u84 Z980 84)⟩,(R u63 Z1547 63),Z2281⟩,⟨⟨Z460,Z3412,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4137,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1696,Z2381⟩,⟨⟨(R Z601 u5 5),Z3909,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1319 u122 122),(R u6 Z1909 6),(R u121 Z2525 121)⟩,⟨⟨Z761,Z3980,Z761,Z761⟩,Z1457,(R u121 Z2100 121),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2770,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z806 1),(R Z4002 u114 114),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,Z2154⟩,⟨⟨Z315,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z315,Z315⟩,⟨Z1022,Z4088,Z1022,Z1022⟩,(R (R Z1609 u64 64) u160 160),(R Z2325 u125 125)⟩,⟨⟨Z506,Z3519,Z506,Z506⟩,⟨(R u84 Z1200 84),(R Z4162 u120 120),(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1752,Z2415⟩,⟨⟨(R u6 Z642 6),Z3929,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1372 u123 123),Z1952,(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2812,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z863,Z4021,Z863,Z863⟩,Z1512,Z2201⟩,⟨⟨(R u1 Z386 1),Z3309,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),(R (R Z4106 u100 100) u114 114),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1633,Z2342⟩,⟨⟨Z532,Z3642,Z532,Z532⟩,(R u121 Z1255 121),Z1802,Z2463⟩,⟨⟨(R u70 Z679 70),Z3950,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1404,Z2005,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2875,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z926 84),Z4054,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1534,Z2259⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨(R u70 Z1100 70),Z4124,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1670 65),Z2366⟩,⟨⟨Z569,Z3866,Z569,Z569⟩,(R (R Z1293 u58 58) u154 154),Z1881,Z2486⟩,⟨⟨(R u71 Z730 71),(R Z3966 u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,(R u57 Z2070 57),Z2707⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z987 84),Z4071,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u63 Z1553 63),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z469,Z3422,Z469,Z469⟩,⟨(R u71 Z1144 71),Z4142,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1704,(R u63 Z2385 63)⟩,⟨⟨Z612,Z3913,Z612,Z612⟩,Z1330,(R u6 Z1918 6),(R u121 Z2532 121)⟩,⟨⟨Z775,Z3986,Z775,Z775⟩,Z1465,(R u121 Z2107 121),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z821 65),Z4006,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1493,(R Z2164 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3199,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z4093,Z1032,Z1032⟩,(R (R Z1613 u64 64) u160 160),Z2329⟩,⟨⟨Z513,Z3525,Z513,Z513⟩,(R u57 Z1223 57),Z1763,(R Z2431 u127 127)⟩,⟨⟨(R u6 Z650 6),Z3933,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1376,(R u7 Z1971 7),Z2623⟩⟩,⟨⟨⟨Z88,(R u63 Z2817 63),Z88,Z88⟩,⟨(R u84 Z873 84),(R Z4025 u114 114),(R u84 Z873 84),(R u84 Z873 84)⟩,Z1517,Z2209⟩,⟨⟨(R u65 Z403 65),Z3317,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),(R Z4110 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1637,Z2348⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3665,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 Z1261 121),(R (R Z1821 u44 44) u164 164),Z2467⟩,⟨⟨(R u7 Z691 7),Z3954,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1408,Z2019,Z2650⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2883 u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z933 84),Z4058,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u63 Z1538 63),Z2268⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨Z1110,(R Z4128 u120 120),Z1110,Z1110⟩,(R u65 Z1679 65),Z2371⟩,⟨⟨Z577,Z3898,Z577,Z577⟩,Z1298,Z1889,(R u57 Z2493 57)⟩,⟨⟨Z745,Z3970,Z745,Z745⟩,Z1434,(R u57 Z2078 57),Z2729⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3095,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u84 Z993 84),Z4075,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1565,Z2303⟩,⟨⟨Z474,Z3445,Z474,Z474⟩,⟨(R u71 Z1152 71),(R Z4147 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1715,Z2389⟩,⟨⟨Z619,Z3917,Z619,Z619⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1925 6),Z2551⟩,⟨⟨Z784,Z3990,Z784,Z784⟩,(R Z1476 u125 125),Z2122,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2801 u114 114) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z830 65),Z4010,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z4097,Z1039,Z1039⟩,Z1620,Z2333⟩,⟨⟨Z522,Z3550,Z522,Z522⟩,(R u57 Z1231 57),Z1784,Z2435⟩,⟨⟨(R u70 Z664 70),Z3940,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1382,(R u71 Z1993 71),Z2630⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z2823 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z4029,Z898,Z898⟩,Z1522,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3321,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z4115,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨Z557,Z3706,Z557,Z557⟩,Z1274,Z1852,Z2472⟩,⟨⟨(R u71 Z714 71),Z3958,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u84 Z1412 84),Z2028,Z2658⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2927 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,Z4063,Z942,Z942⟩,(R u63 Z1543 63),(R Z2274 u100 100)⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u7 Z1120 7),(R Z4133 u114 114),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1685 65),Z2377⟩,⟨⟨Z583,Z3903,Z583,Z583⟩,Z1307,(R Z1900 u69 69),(R u57 Z2502 57)⟩,⟨⟨Z752,Z3974,Z752,Z752⟩,(R (R Z1453 u61 61) u157 157),Z2086,Z2736⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3099 u122 122) u123 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u84 Z1000 84),Z4080,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z1582 u127 127),Z2309⟩,⟨⟨Z481,Z3489,Z481,Z481⟩,⟨Z1158,(R Z4151 u114 114),Z1158,Z1158⟩,(R (R Z1742 u100 100) u114 114),(R u63 Z2396 63)⟩,⟨⟨(R Z628 u69 69),Z3921,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1354,(R u70 Z1940 70),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z790,Z3994,Z790,Z790⟩,(R Z1480 u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2766,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z800 1),Z3999,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1485,Z2144⟩,⟨⟨(R u71 Z312 71),Z3158,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1006,Z4085,Z1006,Z1006⟩,Z1587,Z2320⟩,⟨⟨Z496,Z3501,Z496,Z496⟩,⟨(R u84 Z1190 84),(R Z4158 u120 120),(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1748,Z2410⟩,⟨⟨(R u6 Z635 6),(R Z3926 u114 114),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,(R u70 Z1949 70),Z2598⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u63 Z2808 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z840,Z4018,Z840,Z840⟩,Z1509,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),Z3302,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),(R Z4103 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,Z2339⟩,⟨⟨Z528,Z3635,Z528,Z528⟩,(R u121 Z1249 121),(R Z1796 u100 100),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z674 70),Z3947,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1394,(R u71 Z2002 71),(R Z2642 u123 123)⟩⟩,⟨⟨⟨Z141,(R (R Z2854 u120 120) u127 127),Z141,Z141⟩,⟨(R Z919 u20 20),(R Z4051 u100 100),(R Z919 u20 20),(R Z919 u20 20)⟩,Z1531,Z2253⟩,⟨⟨Z425,Z3351,Z425,Z425⟩,⟨(R u70 Z1095 70),Z4120,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),Z2362⟩,⟨⟨Z565,Z3817,Z565,Z565⟩,Z1283,(R Z1874 u5 5),Z2483⟩,⟨⟨(R u71 Z726 71),Z3963,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,(R (R Z2063 u100 100) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2944 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z981 84),Z4068,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u63 Z1549 63),Z2283⟩,⟨⟨Z463,Z3413,Z463,Z463⟩,⟨(R u7 Z1130 7),Z4138,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1698,Z2382⟩,⟨⟨(R Z602 u5 5),Z3910,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1320 u122 122),(R u6 Z1912 6),(R u121 Z2528 121)⟩,⟨⟨Z768,Z3983,Z768,Z768⟩,Z1459,(R u121 Z2102 121),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z808 1),Z4003,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,Z2156⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),(R Z4090 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1610 u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨Z507,Z3521,Z507,Z507⟩,⟨(R Z1213 u120 120),(R Z4163 u120 120),(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1754,Z2419⟩,⟨⟨(R u6 Z644 6),Z3930,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1373 u123 123),Z1958,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2813,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z866 u20 20),Z4022,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1513,Z2203⟩,⟨⟨(R u65 Z396 65),(R (R Z3311 u120 120) u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),(R Z4107 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,Z2343⟩,⟨⟨Z539,Z3645,Z539,Z539⟩,(R u121 Z1257 121),Z1805,Z2464⟩,⟨⟨Z682,Z3951,Z682,Z682⟩,Z1405,Z2011,Z2647⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2878,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z928 84),Z4055,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1535,Z2261⟩,⟨⟨Z437,Z3373,Z437,Z437⟩,⟨(R u70 Z1102 70),(R Z4125 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1673 65),Z2367⟩,⟨⟨Z574,Z3868,Z574,Z574⟩,(R (R Z1294 u58 58) u154 154),Z1883,Z2487⟩,⟨⟨(R u71 Z732 71),Z3967,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u84 Z1421 84),(R u57 Z2072 57),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z989 84),Z4072,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1561,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z471,Z3424,Z471,Z471⟩,⟨(R u71 Z1146 71),(R Z4143 u120 120),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1705,Z2386⟩,⟨⟨Z613,Z3914,Z613,Z613⟩,Z1336,(R u6 Z1920 6),(R Z2537 u114 114)⟩,⟨⟨Z777,Z3987,Z777,Z777⟩,Z1466,(R u121 Z2109 121),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z824 65),(R Z4007 u120 120),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1494,(R Z2166 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3200,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z4094,Z1034,Z1034⟩,Z1614,Z2330⟩,⟨⟨Z516,Z3545,Z516,Z516⟩,(R u57 Z1225 57),Z1768,(R Z2432 u127 127)⟩,⟨⟨(R u6 Z651 6),Z3934,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1378,(R u7 Z1978 7),Z2624⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z4026,Z876,Z876⟩,Z1518,Z2214⟩,⟨⟨(R u65 Z405 65),Z3318,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),(R Z4111 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1638,Z2351⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3666,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1263,(R (R Z1823 u44 44) u164 164),Z2468⟩,⟨⟨(R u7 Z697 7),(R Z3955 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u84 Z1409 84),Z2022,Z2652⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2884 u64 64) u184 184),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,(R Z4059 u120 120),Z935,Z935⟩,Z1539,(R Z2270 u100 100)⟩,⟨⟨Z448,Z3380,Z448,Z448⟩,⟨(R u7 Z1113 7),Z4129,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1681 65),Z2372⟩,⟨⟨Z578,Z3900,Z578,Z578⟩,Z1300,Z1890,(R u57 Z2496 57)⟩,⟨⟨Z746,(R Z3971 u120 120),Z746,Z746⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2080 57),Z2730⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3096,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u84 Z996 84),Z4077,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1566,Z2304⟩,⟨⟨Z477,Z3446,Z477,Z477⟩,⟨(R u71 Z1153 71),(R Z4148 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1716,(R u63 Z2390 63)⟩,⟨⟨Z622,Z3918,Z622,Z622⟩,(R (R Z1347 u59 59) u155 155),(R Z1926 u166 166),Z2557⟩,⟨⟨Z786,(R Z3991 u100 100),Z786,Z786⟩,(R Z1477 u125 125),Z2124,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2802 u114 114) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z832 65),Z4011,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1500,Z2170⟩,⟨⟨Z368,(R (R Z3207 u122 122) u125 125),Z368,Z368⟩,⟨Z1041,(R Z4098 u120 120),Z1041,Z1041⟩,Z1622,Z2334⟩,⟨⟨Z524,Z3599,Z524,Z524⟩,(R u57 Z1232 57),Z1786,Z2439⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,(R u71 Z1994 71),Z2632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z2824 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4030,Z909,Z909⟩,Z1523,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z412 65),Z3323,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),(R Z4116 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨Z560,Z3746,Z560,Z560⟩,Z1275,Z1854,Z2473⟩,⟨⟨(R u71 Z717 71),Z3959,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,Z2034,Z2659⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2928 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z4064,Z950,Z950⟩,(R u63 Z1544 63),(R Z2275 u100 100)⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u7 Z1122 7),Z4134,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1687,Z2378⟩,⟨⟨Z590,Z3904,Z590,Z590⟩,Z1312,(R Z1901 u69 69),(R u57 Z2503 57)⟩,⟨⟨Z755,Z3975,Z755,Z755⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2093 121),Z2739⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3100 u122 122) u123 123),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u84 Z1001 84),Z4081,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z1583 u127 127),Z2311⟩,⟨⟨Z484,Z3491,Z484,Z484⟩,⟨Z1163,Z4153,Z1163,Z1163⟩,(R (R Z1743 u100 100) u114 114),(R u63 Z2398 63)⟩,⟨⟨(R Z630 u69 69),Z3922,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1356,(R u70 Z1941 70),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z791,Z3995,Z791,Z791⟩,Z1481,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2767,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z802 1),Z4000,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,Z2145⟩,⟨⟨(R u71 Z313 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,(R Z4086 u120 120),Z1013,Z1013⟩,Z1599,(R Z2323 u125 125)⟩,⟨⟨Z503,Z3505,Z503,Z503⟩,⟨Z1191,Z4159,Z1191,Z1191⟩,Z1749,Z2412⟩,⟨⟨(R u6 Z638 6),Z3927,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1370 u123 123),(R u70 Z1950 70),Z2607⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2810,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z845,Z4019,Z845,Z845⟩,Z1510,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z383 1),Z3303,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),(R Z4104 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1628,Z2340⟩,⟨⟨Z529,Z3639,Z529,Z529⟩,(R u121 Z1251 121),(R Z1797 u100 100),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3948,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1402,(R u71 Z2003 71),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z2856 u120 120) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z921 u20 20),Z4052,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1532,Z2255⟩,⟨⟨Z431,Z3352,Z431,Z431⟩,⟨(R u70 Z1097 70),Z4121,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1656 1),Z2363⟩,⟨⟨Z566,Z3823,Z566,Z566⟩,(R (R Z1291 u58 58) u154 154),(R Z1875 u5 5),Z2484⟩,⟨⟨(R u71 Z727 71),Z3964,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u84 Z1418 84),Z2064,Z2700⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z984 84),Z4069,(R u84 Z984 84),(R u84 Z984 84)⟩,(R u63 Z1550 63),Z2294⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨(R u71 Z1139 71),(R Z4140 u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1699,Z2383⟩,⟨⟨Z609,Z3911,Z609,Z609⟩,(R Z1321 u122 122),(R u6 Z1914 6),(R u121 Z2529 121)⟩,⟨⟨Z771,Z3984,Z771,Z771⟩,Z1460,(R u121 Z2104 121),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z809 1),Z4004,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1491,Z2158⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z4091,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1611 u64 64) u160 160),(R Z2327 u125 125)⟩,⟨⟨Z510,Z3522,Z510,Z510⟩,⟨Z1216,Z4165,Z1216,Z1216⟩,Z1757,Z2421⟩,⟨⟨(R u6 Z647 6),(R Z3931 u120 120),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1374 u123 123),(R u7 Z1962 7),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z2814 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z868 u20 20),Z4023,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1514,Z2205⟩,⟨⟨(R u65 Z399 65),(R (R Z3314 u120 120) u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),(R Z4108 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1635,Z2345⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3651,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 Z1258 121),Z1806,Z2465⟩,⟨⟨Z686,Z3952,Z686,Z686⟩,(R u84 Z1406 84),Z2016,Z2648⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z2880 u64 64) u184 184),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z929 84),(R Z4056 u114 114),(R u84 Z929 84),(R u84 Z929 84)⟩,Z1536,Z2262⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨(R u70 Z1103 70),Z4126,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1675 65),Z2368⟩,⟨⟨Z575,Z3896,Z575,Z575⟩,(R (R Z1295 u58 58) u154 154),Z1884,Z2488⟩,⟨⟨Z735,Z3968,Z735,Z735⟩,Z1428,(R u57 Z2074 57),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z990 84),(R Z4073 u120 120),(R u84 Z990 84),(R u84 Z990 84)⟩,Z1562,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z472,Z3427,Z472,Z472⟩,⟨(R u71 Z1148 71),Z4144,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1707,Z2387⟩,⟨⟨Z616,(R Z3915 u100 100),Z616,Z616⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1923 6),Z2547⟩,⟨⟨Z778,Z3988,Z778,Z778⟩,Z1468,Z2112,Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2788,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z826 65),(R Z4008 u120 120),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1496,(R Z2167 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3204,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,(R Z4095 u114 114),Z1035,Z1035⟩,Z1617,Z2331⟩,⟨⟨Z519,Z3546,Z519,Z519⟩,(R u57 Z1226 57),Z1769,(R Z2433 u127 127)⟩,⟨⟨(R u6 Z653 6),Z3935,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1379,(R u71 Z1988 71),Z2626⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z2820 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z882 84),Z4027,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1519,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3319,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z4113,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1639,Z2353⟩,⟨⟨Z554,Z3670,Z554,Z554⟩,Z1269,(R (R Z1824 u44 44) u164 164),Z2469⟩,⟨⟨(R u7 Z700 7),(R Z3956 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u84 Z1410 84),Z2023,Z2653⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z2885 u64 64) u184 184),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z4060,Z937,Z937⟩,Z1540,(R Z2271 u100 100)⟩,⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4130,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1682 65),Z2374⟩,⟨⟨Z579,Z3901,Z579,Z579⟩,Z1301,Z1892,(R u57 Z2497 57)⟩,⟨⟨Z749,(R Z3972 u120 120),Z749,Z749⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2081 57),Z2732⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3097,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u84 Z998 84),(R Z4078 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1571,Z2306⟩,⟨⟨Z478,Z3472,Z478,Z478⟩,⟨(R u71 Z1155 71),(R (R Z4149 u114 114) u120 120),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1718,(R u63 Z2392 63)⟩,⟨⟨Z625,Z3919,Z625,Z625⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1935 70),Z2560⟩,⟨⟨Z787,(R Z3992 u100 100),Z787,Z787⟩,(R Z1478 u125 125),Z2126,Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2805 u114 114) u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z834 65),Z4012,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1502,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),(R (R Z3209 u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z4099,Z1043,Z1043⟩,Z1623,Z2335⟩,⟨⟨Z525,Z3602,Z525,Z525⟩,(R u57 Z1234 57),Z1789,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z668 70),Z3942,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1387,(R u71 Z1997 71),Z2636⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2844,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z4048,Z911,Z911⟩,Z1525,(R Z2222 u123 123)⟩,⟨⟨Z417,Z3325,Z417,Z417⟩,⟨(R u70 Z1089 70),Z4117,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1649 1),Z2359⟩,⟨⟨Z562,Z3749,Z562,Z562⟩,Z1277,Z1860,Z2474⟩,⟨⟨(R u71 Z720 71),Z3960,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R (R Z2060 u100 100) u120 120),Z2661⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z978 84),(R Z4065 u100 100),(R u84 Z978 84),(R u84 Z978 84)⟩,Z1545,Z2276⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,⟨(R u7 Z1124 7),Z4135,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1693,Z2379⟩,⟨⟨Z596,Z3907,Z596,Z596⟩,(R Z1317 u122 122),(R Z1902 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z758,Z3976,Z758,Z758⟩,Z1455,(R u121 Z2096 121),Z2742⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3101 u122 122) u123 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u84 Z1002 84),Z4082,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z1584 u127 127),Z2313⟩,⟨⟨Z490,Z3495,Z490,Z490⟩,⟨Z1172,(R Z4154 u120 120),Z1172,Z1172⟩,(R Z1744 u114 114),(R u63 Z2399 63)⟩,⟨⟨(R Z631 u69 69),Z3923,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1359,(R u70 Z1944 70),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z792,Z3996,Z792,Z792⟩,Z1482,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473764 ok2473764)
