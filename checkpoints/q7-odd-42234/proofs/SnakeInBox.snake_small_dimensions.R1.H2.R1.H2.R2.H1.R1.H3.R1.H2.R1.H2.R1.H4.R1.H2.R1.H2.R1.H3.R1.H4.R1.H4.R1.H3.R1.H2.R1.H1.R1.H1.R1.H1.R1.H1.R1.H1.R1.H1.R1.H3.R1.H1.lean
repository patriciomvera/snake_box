import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 208915598770268) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128323) (lf 139103053766869)) (node (node (lf 117110136348821) (lf 3522835) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686315) (lf 1966192) (lf 11879686315) (lf 11879686315)) (lf 119311039013061) (lf 130307766132933)) (node (node (lf 102814874558611) (lf 3277119) (lf 102814874558611) (lf 102814874558611)) (lf 11363464596172608667668) (lf 100949364644900102929465414) (lf 13355938164705535279146)) (node (node (lf 1335331) (lf 3408231) (lf 1335331) (lf 1335331)) (lf 12550758555) (lf 1540282755446259734) (lf 69826438324327))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 138549740404776) (lf 128105521160359) (lf 128105521160359)) (lf 125907840344261) (lf 8523604055)) (node (node (lf 10256777031044749778962) (lf 3440925) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (lf 58829979623499) (lf 1612345298024710182)) (node (node (lf 2214830101) (lf 3490121) (lf 2214830101) (lf 2214830101)) (lf 1396149973036613654) (lf 5436448841) (lf 62129722712109)) (node (node (lf 29140078338083) (lf 3375473) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021021) (lf 136903762026697) (lf 132507192058031))) (node (node (node (lf 1543675923) (lf 3162371) (lf 1543675923) (lf 1543675923)) (node (lf 32438747504683) (lf 102266795671606) (lf 32438747504683) (lf 32438747504683)) (lf 12027664488512367419458) (lf 1144036915530088654)) (node (node (lf 18143619751945) (lf 3424553) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040583343) (lf 126458467762266) (lf 16040583343) (lf 16040583343)) (lf 1053962173398221003) (lf 136905372803303)) (node (node (lf 14832607389) (lf 3490133) (lf 14832607389) (lf 14832607389)) (lf 66524279136281) (lf 5839151171) (lf 132507057873125)) (node (node (lf 125906229469349) (lf 3473785) (lf 125906229469349) (lf 125906229469349)) (lf 11732412989545260630046) (lf 12765570287955625000986) (lf 62129856946257))) (node (node (node (lf 46731190509587) (lf 3211529) (lf 46731190509587) (lf 46731190509587)) (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 1035945575865442498) (lf 7181492323)) (node (node (lf 7969714099905612644488) (lf 3424565) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499317) (lf 139653412798566) (lf 1499317) (lf 1499317)) (lf 14832771277) (lf 9150666052579048063176)) (node (node (lf 14966595743) (lf 3375457) (lf 14966595743) (lf 14966595743)) (lf 1116994424628740248) (lf 119311307415701) (lf 9298240007368016167116)) (node (node (lf 10847144907794660253730) (lf 3473791) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 4765294659) (lf 8389369947) (lf 8892402629997261095088)))) (node (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (lf 55531042054213) (lf 139103053717709)) (node (node (lf 954862087519248530) (lf 3277077) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879686309) (lf 116561655005256) (lf 11879686309) (lf 11879686309)) (lf 119310502109321) (lf 129757943210180)) (node (node (lf 120407194820755) (lf 3178821) (lf 120407194820755) (lf 120407194820755)) (lf 12685058197) (lf 16040730831) (lf 131407546245291)) (node (node (lf 2886000675) (lf 3539303) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 122609976533143) (lf 69826438324271))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 1474612) (lf 128104447385737) (lf 128104447385737)) (lf 1026932878649893058) (lf 69825364451415)) (node (node (lf 118208171548823) (lf 3277089) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 6241361941) (lf 3244363) (lf 6241361941) (lf 6241361941)) (lf 101717107859607) (lf 12396716465226540220488) (lf 68726792478797)) (node (node (lf 55528357437477) (lf 3482023) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429913260) (lf 1117012018962530504) (lf 131407411994831))) (node (node (node (lf 5570224147) (lf 3227907) (lf 5570224147) (lf 5570224147)) (node (lf 58827831894059) (lf 117659958689846) (lf 58827831894059) (lf 58827831894059)) (lf 118210990497987) (lf 1144036915261587614)) (node (node (lf 10330428900450345582600) (lf 3195179) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62125695688745) (lf 138553095848026) (lf 62125695688745) (lf 62125695688745)) (lf 7315497035) (lf 136904835915945)) (node (node (lf 2214846487) (lf 3424599) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 102157552558725185994768402) (lf 139104127639781)) (node (node (lf 1026919682362613922) (lf 3219847) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200551866551) (lf 122610379350219) (lf 1657386792661942320))) (node (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 1477220814650114056) (lf 7181459491)) (node (node (lf 7969822190145161560200) (lf 3359031) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1532087) (lf 139653681234026) (lf 1532087) (lf 1532087)) (lf 15906611405) (lf 9150666052579047833768)) (node (node (lf 12819095703) (lf 3490145) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 120960776315028) (lf 9298226494919463764140)) (node (node (lf 100617059377319) (lf 98966247473176) (lf 100617059377319) (lf 100617059377319)) (lf 5033746499) (lf 51133398294557) (lf 3080313)))) (node (node (node (node (lf 1122313) (lf 16980353213) (lf 1122313) (lf 1122313)) (node (lf 10920724715757726105608) (lf 116559507521576) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11953940565911115702338) (lf 1135028616763637916)) (node (node (lf 30238650343447) (lf 3277079) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218149) (lf 126457259802696) (lf 15906218149) (lf 15906218149)) (lf 7969930299079227113608) (lf 1062977070777794724)) (node (node (lf 981871590655615122) (lf 3162439) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973625493) (lf 14966972615) (lf 130857723322538)) (node (node (lf 11476967587) (lf 3457387) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 118761685827734) (lf 110621361578709332567638062))) (node (node (node (lf 385055) (lf 17114800369) (lf 385055) (lf 385055)) (node (lf 128105521160329) (lf 119858847760436) (lf 128105521160329) (lf 128105521160329)) (lf 1630279) (lf 105785658223678075989245982)) (node (node (lf 118209782210711) (lf 3195173) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 125358687682646) (lf 11879702695) (lf 11879702695)) (lf 129206375243971) (lf 130857454854310)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (lf 105015642742935) (lf 131955422773452) (lf 62129722662957)) (node (node (lf 10773348923201055662114) (lf 3424627) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1564735) (lf 1117012018828214424) (lf 140203773452495))) (node (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 96218878664867) (lf 128655075131446) (lf 96218878664867) (lf 96218878664867)) (lf 127008023060679) (lf 193520355475488)) (node (node (lf 119309428007063) (lf 3522861) (lf 119309428007063) (lf 119309428007063)) (node (lf 97318524526761) (lf 131956697071716) (lf 97318524526761) (lf 97318524526761)) (lf 6241755205) (lf 132506789388457)) (node (node (lf 4228112411) (lf 3359067) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 46734814781461) (lf 139104127639725)) (node (node (lf 56627600613411) (lf 3441021) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833759) (lf 122060556427466) (lf 16175194345))) (node (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234859) (lf 139650460008506) (lf 7315234859) (lf 7315234859)) (lf 119310502125765) (lf 59930162520101)) (node (node (lf 50031738724379) (lf 3506487) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532051) (lf 138555109113976) (lf 1532051) (lf 1532051)) (lf 5436465223) (lf 61030211084363)) (node (node (lf 1318945) (lf 3309923) (lf 1318945) (lf 1318945)) (lf 1414163272302936090) (lf 52232641470535) (lf 69826572574827)) (node (node (lf 127005338427555) (lf 109961363914776) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 8389369941) (lf 25233924152)))) (node (node (node (node (lf 110512261243017) (lf 210015244632158) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 126455112319016) (lf 92919941079177) (lf 92919941079177)) (lf 117111747289283) (lf 6376087631)) (node (node (lf 47830836371475) (lf 3162395) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719403) (lf 138551887888456) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443753096) (lf 56631493189671)) (node (node (lf 2214830107) (lf 3375433) (lf 2214830107) (lf 2214830107)) (lf 34638307581975) (lf 1712209) (lf 1941613)) (node (node (lf 1400995) (lf 3162479) (lf 1400995) (lf 1400995)) (lf 103916399665325) (lf 119311441764505) (lf 132507192090831))) (node (node (node (lf 1695903) (lf 17047716088) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 131953475846196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 140202699612367)) (node (node (lf 963870386419851410) (lf 3211559) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226795) (lf 136353804124246) (lf 12819226795) (lf 12819226795)) (lf 129207314800843) (lf 132506789404901)) (node (node (lf 12684894365) (lf 3375445) (lf 12684894365) (lf 12684894365)) (lf 31339772813337) (lf 6107603027) (lf 68726792429613)) (node (node (lf 125905692565667) (lf 3375481) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 51133398278219) (lf 8855513644349823500462))) (node (node (node (lf 1269907) (lf 3514795) (lf 1269907) (lf 1269907)) (node (lf 129205167038635) (lf 139650191573046) (lf 129205167038635) (lf 129205167038635)) (lf 127008023109831) (lf 6913040483)) (node (node (lf 119309428007061) (lf 3244337) (lf 119309428007061) (lf 119309428007061)) (node (lf 97318457409704) (lf 128658296356966) (lf 97318457409704) (lf 97318457409704)) (lf 13758980293) (lf 136905372803273)) (node (node (lf 6375858207) (lf 3539291) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 1531270608053633044) (lf 139104396091597)) (node (node (lf 56628003266595) (lf 3359103) (lf 56628003266595) (lf 56628003266595)) (lf 1144019321196232862) (lf 122060489179290) (lf 16175177937))) (node (node (node (lf 117110136283283) (lf 3260687) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009381) (lf 1785946) (lf 4094009381) (lf 4094009381)) (lf 114912455614601) (lf 1603340847750594596)) (node (node (lf 10404368998033204142098) (lf 3440955) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674337476644) (lf 7449731147) (lf 61030076801099)) (node (node (lf 88521357631641) (lf 3457381) (lf 88521357631641) (lf 88521357631641)) (lf 12685107355) (lf 1540282755446358086) (lf 62129856897103)) (node (node (lf 1035923583082487970) (lf 125354526933016) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 111063963566275) (lf 68725718556749) (lf 136904835801273))))) (node (node (node (node (node (lf 548883) (lf 208915598770236) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (lf 55531042021443) (lf 121510733455517)) (node (node (lf 810733705035423890) (lf 3178773) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11611234469) (lf 2031736) (lf 11611234469) (lf 11611234469)) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (lf 12416622757) (lf 14027448523) (lf 13355929156955920744490)) (node (node (lf 2617548835) (lf 3424615) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 12617996332616565440534) (lf 61030076833871))) (node (node (node (lf 630813) (lf 17114718431) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 139649252048936) (lf 128104447402121) (lf 128104447402121)) (lf 125908377215173) (lf 6376054815)) (node (node (lf 87421443301523) (lf 3178785) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (lf 58829979639883) (lf 1612349146650951718)) (node (node (lf 4093911069) (lf 3539273) (lf 4093911069) (lf 4093911069)) (lf 12416639143) (lf 62127843418185) (lf 68726792478821)) (node (node (lf 55528357404707) (lf 3408241) (lf 55528357404707) (lf 55528357404707)) (lf 139100905971885) (lf 119311307448473) (lf 140203907735759))) (node (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 58827026571307) (lf 1490998) (lf 58827026571307) (lf 58827026571307)) (lf 12027736546106405347394) (lf 1004422578034032798)) (node (node (lf 31338296188937) (lf 3457321) (lf 31338296188937) (lf 31338296188937)) (node (lf 8781505959783715651750) (lf 128657491050586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 132506789404873)) (node (node (lf 8117414157133615939732) (lf 3539285) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339638497305) (lf 5839151123) (lf 139104396091627)) (node (node (lf 125906229502117) (lf 3506553) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719070832476190) (lf 12765570287955624935450) (lf 62129856946225))) (node (node (node (lf 46732801122323) (lf 3227913) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 6913024067)) (node (node (lf 7969822190145161576596) (lf 3473717) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1532085) (lf 131957099724906) (lf 1532085) (lf 1532085)) (lf 15906513101) (lf 9150666052579048063144)) (node (node (lf 10671579287) (lf 3408225) (lf 10671579287) (lf 10671579287)) (lf 1116994424628641944) (lf 121510330671253) (lf 9298240007368016167084)) (node (node (lf 10847144912193109418018) (lf 3506559) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 5033730115) (lf 6241869853) (lf 811091)))) (node (node (node (node (lf 1597587) (lf 1711436585126035516) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 102265856147496) (lf 31339370061833) (lf 31339370061833)) (lf 55531042086981) (lf 139103053717661)) (node (node (lf 1237015) (lf 3162391) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 117661166649416) (lf 12685025453) (lf 12685025453)) (lf 128106595131529) (lf 129757943210148)) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (lf 12148056213) (lf 13893198023) (lf 130307900137643)) (node (node (lf 6644129827) (lf 3359083) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 122060287959238) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 140203706269886) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 109963242962996) (lf 101716705222793) (lf 101716705222793)) (lf 1026937276696404162) (lf 69825364451407)) (node (node (lf 118209782161559) (lf 3391779) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449600047) (lf 138552693194836) (lf 7449600047) (lf 7449600047)) (lf 12175328519692063703115) (lf 128108608413863)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (lf 12819292327) (lf 132505178595529) (lf 68726792478765)) (node (node (lf 55528894308389) (lf 3506545) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429913244) (lf 977398781112287384) (lf 131407411994799))) (node (node (node (lf 5570256915) (lf 3260675) (lf 5570256915) (lf 5570256915)) (node (lf 58827831861283) (lf 119858981978166) (lf 58827831861283) (lf 58827831861283)) (lf 127007083520195) (lf 6376104017)) (node (node (lf 101715094462613) (lf 3244331) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695672361) (lf 139652607492186) (lf 62125695672361) (lf 62125695672361)) (lf 5436448837) (lf 128108608430249)) (node (node (lf 4228128799) (lf 3473751) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 1744981) (lf 130307900350669)) (node (node (lf 1026919682631049378) (lf 3375485) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200551866543) (lf 122610379350171) (lf 1657386792527724592))) (node (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703019) (lf 131953878499386) (lf 3288703019) (lf 3288703019)) (lf 1477224663142154248) (lf 106993846205060452603936802)) (node (node (lf 1269787) (lf 3408183) (lf 1269787) (lf 1269787)) (node (lf 1499299) (lf 136355548954736) (lf 1499299) (lf 1499299)) (lf 8707854109071898132676) (lf 9150666052578913616040)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 118761551593620) (lf 9298240007367613317292)) (node (node (lf 127005338443943) (lf 100065759117336) (lf 127005338443943) (lf 127005338443943)) (lf 5570617411) (lf 68725718605901) (lf 25233924152)))) (node (node (node (node (lf 40134926082057) (lf 139104060407996) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145800) (lf 117659019165736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 112713432342723) (lf 1135028616360984732)) (node (node (lf 47830836387863) (lf 3326231) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906349229) (lf 128656283091016) (lf 15906349229) (lf 15906349229)) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 981886983818403986) (lf 3211591) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996881045) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 1351843) (lf 3195245) (lf 1351843) (lf 1351843)) (lf 68723570810909) (lf 122060220711062) (lf 110621361574202983892762670))) (node (node (node (lf 647199) (lf 16980582641) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 125356405981236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 819742003801809042) (lf 3227941) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819243183) (lf 126458199326806) (lf 12819243183) (lf 12819243183)) (lf 129207314784459) (lf 127558852591782)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (lf 855785096552431766) (lf 131955422773448) (lf 68727060930637)) (node (node (lf 95119098552483) (lf 3473779) (lf 95119098552483) (lf 95119098552483)) (lf 34638576148527) (lf 1794139) (lf 140203773452463))) (node (node (node (lf 1220755) (lf 3416479) (lf 1220755) (lf 1220755)) (node (lf 102816082665643) (lf 131953610063926) (lf 102816082665643) (lf 102816082665643)) (lf 118211393151171) (lf 1585318752055590944)) (node (node (lf 119307817394325) (lf 3440943) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030849709) (lf 136354743648356) (lf 132503030849709) (lf 132503030849709)) (lf 7315497029) (lf 136904835899593)) (node (node (lf 6375596059) (lf 3391835) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 51132995510293) (lf 139104396091621)) (node (node (lf 30239724216359) (lf 3473789) (lf 30239724216359) (lf 30239724216359)) (lf 860289795624386718) (lf 122060556427418) (lf 16175194321))) (node (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 1638472) (lf 3288703013) (lf 3288703013)) (lf 128106595147973) (lf 55531981545509)) (node (node (lf 50031738740763) (lf 3522871) (lf 50031738740763) (lf 50031738740763)) (node (lf 837769598329962642) (lf 139654620758136) (lf 837769598329962642) (lf 837769598329962642)) (lf 6376005711) (lf 61030211084331)) (node (node (lf 2214846489) (lf 3375461) (lf 2214846489) (lf 2214846489)) (lf 1414164371814563866) (lf 52232641470487) (lf 62129856929871)) (node (node (lf 127005875298467) (lf 116558433779736) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 6241820701) (lf 16712016089)))) (node (node (node (node (lf 11275534473) (lf 210015244632126) (lf 11275534473) (lf 11275534473)) (node (lf 128104447402149) (lf 128654135607336) (lf 128104447402149) (lf 128104447402149)) (lf 125907840311491) (lf 8523604059)) (node (node (lf 47832446984211) (lf 3195163) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719399) (lf 139651399532616) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 61029808136231)) (node (node (lf 1946378261) (lf 3408201) (lf 1946378261) (lf 1946378261)) (lf 1396149973103861798) (lf 5436465229) (lf 62129722712165)) (node (node (lf 1351717) (lf 3211631) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 136903762043081) (lf 132507192090799))) (node (node (node (lf 1695919) (lf 17047716080) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 136351522422836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 138552827412566) (lf 16040452267) (lf 16040452267)) (lf 129207314768067) (lf 136904835916005)) (node (node (lf 14832378013) (lf 3391829) (lf 14832378013) (lf 14832378013)) (lf 66524279136309) (lf 5704933443) (lf 110016382146554406048989228)) (node (node (lf 125906229436579) (lf 3408249) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 51133398278171) (lf 9372026984762365821102))) (node (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 129204361715875) (lf 1523770) (lf 129204361715875) (lf 129204361715875)) (lf 963883583378350274) (lf 7181475939)) (node (node (lf 101715631349897) (lf 3309873) (lf 101715631349897) (lf 101715631349897)) (node (lf 131953275027628) (lf 131956831289446) (lf 131953275027628) (lf 131953275027628)) (lf 14832738507) (lf 136905372803241)) (node (node (lf 10805829787) (lf 3342685) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 1531274456545656852) (lf 139104396091565)) (node (node (lf 56628540137507) (lf 3383707) (lf 56628540137507) (lf 56628540137507)) (lf 1144019320927797406) (lf 1810525) (lf 16175177905))) (node (node (node (lf 99516339658901) (lf 3293455) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 1867876) (lf 7315234853) (lf 7315234853)) (lf 128107668906183) (lf 1603336999258325028)) (node (node (lf 87421711769747) (lf 3522875) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674337476628) (lf 6375989319) (lf 61030076801067)) (node (node (lf 10805821596) (lf 3506533) (lf 10805821596) (lf 10805821596)) (lf 12819325099) (lf 12617996332616565440534) (lf 62129856897071)) (node (node (lf 1035927981128999074) (lf 126454038577176) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1613893) (lf 68725718556701) (lf 136904768684216))))) (node (node (node (node (node (lf 548899) (lf 208915598639164) (lf 548899) (lf 548899)) (node (lf 31339370061863) (lf 139648178307096) (lf 31339370061863) (lf 31339370061863)) (lf 46734412161093) (lf 139103053766861)) (node (node (lf 954848893111279762) (lf 3195157) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992683) (lf 2064508) (lf 12684992683) (lf 12684992683)) (lf 114912455598217) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (lf 12416622741) (lf 14027448519) (lf 13355938164155175485482)) (node (node (lf 2885984291) (lf 3457383) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 122610110881991) (lf 61030076833839))) (node (node (node (lf 630829) (lf 17114718399) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 100067638165556) (lf 101716705222821) (lf 101716705222821)) (lf 125908377247941) (lf 8523604047)) (node (node (lf 118207768879251) (lf 3211553) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468971) (lf 128657088397396) (lf 7449468971) (lf 7449468971)) (lf 58829979607107) (lf 13208364209366475784230)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (lf 12416639127) (lf 7583965261) (lf 59930565189709)) (node (node (lf 55528894275619) (lf 3441009) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 136903762026649) (lf 140203907735727))) (node (node (node (lf 5570207763) (lf 3195139) (lf 5570207763) (lf 5570207763)) (node (lf 58827831877675) (lf 109963377180726) (lf 58827831877675) (lf 58827831877675)) (lf 12027736550504854511682) (lf 1144036915530088606)) (node (node (lf 10330428896601853558792) (lf 3522857) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1450033) (lf 131956025983066) (lf 1450033) (lf 1450033)) (lf 5436448843) (lf 132506789404841)) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 6107586627) (lf 132507057873101)) (node (node (lf 810742502202319010) (lf 3539321) (lf 810742502202319010) (lf 810742502202319010)) (lf 105015911309487) (lf 12765561280206010400794) (lf 1657386792662171728))) (node (node (node (lf 29139004497941) (lf 3260681) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944578930204834) (lf 125356808634426) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453701) (lf 6913024035)) (node (node (lf 7969822186296669536392) (lf 3506485) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482915) (lf 136355146301546) (lf 1482915) (lf 1482915)) (lf 14832738501) (lf 8855486620552901755048)) (node (node (lf 12819095707) (lf 3440993) (lf 12819095707) (lf 12819095707)) (lf 1116994424494424216) (lf 120960776315076) (lf 8855504637150434525356)) (node (node (lf 96218610196643) (lf 3539327) (lf 96218610196643) (lf 96218610196643)) (lf 5570601027) (lf 51133398294605) (lf 24831082578)))) (node (node (node (node (lf 1597603) (lf 16980484317) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 1376296) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11953868503918762827842) (lf 1135028616763703500)) (node (node (lf 30238247673875) (lf 3211543) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906250925) (lf 119860189937736) (lf 15906250925) (lf 15906250925)) (lf 128107668906121) (lf 127558718357668)) (node (node (lf 120409073868947) (lf 3227973) (lf 120409073868947) (lf 120409073868947)) (lf 103916265447589) (lf 14966972619) (lf 131407411765419)) (node (node (lf 10699552938607316860963) (lf 3391851) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 68723570860077) (lf 999917878962077846) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 17114833145) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 116560312827956) (lf 128105521225897) (lf 128105521225897)) (lf 1026937276964839618) (lf 69825364418639)) (node (node (lf 118208171532435) (lf 3522851) (lf 118208171532435) (lf 118208171532435)) (node (lf 91277957943850287122169894) (lf 139652204838996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 85837127663781805736280084) (lf 3440975) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819292311) (lf 132505178579145) (lf 68727060930661)) (node (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429847708) (lf 1117012018962530456) (lf 140203773485263))) (node (node (node (lf 10109185061857406386195) (lf 3293443) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 10994520702001000833058) (lf 125356540198966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393167559) (lf 6241787937)) (node (node (lf 101715094462601) (lf 3260715) (lf 101715094462601) (lf 101715094462601)) (node (lf 1369121227842879528) (lf 126459138850916) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 6241787981) (lf 136905372803301)) (node (node (lf 6375612447) (lf 3490135) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 51132995625029) (lf 130307900350637)) (node (node (lf 1368103) (lf 3391869) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 121510733373595) (lf 16175194349))) (node (node (node (lf 10182836931263069331474) (lf 3260685) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (lf 1477224663142137864) (lf 1876069)) (node (node (lf 50029859676187) (lf 3424567) (lf 50029859676187) (lf 50029859676187)) (node (lf 1499283) (lf 138554572243056) (lf 1499283) (lf 1499283)) (lf 1695823) (lf 1925227)) (node (node (lf 14966841503) (lf 3195235) (lf 14966841503) (lf 14966841503)) (lf 1414164371881812010) (lf 120960574849172) (lf 1957999)) (node (node (lf 127005875314855) (lf 102264782405656) (lf 127005875314855) (lf 127005875314855)) (lf 6644359235) (lf 68725718605853) (lf 25233924152)))) (node (node (node (node (lf 145138219417609) (lf 2089087) (lf 145138219417609) (lf 145138219417609)) (node (lf 10920724719606218129416) (lf 119858042454056) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 117111478853827) (lf 1826911)) (node (node (lf 47832447000599) (lf 3424537) (lf 47832447000599) (lf 47832447000599)) (node (lf 8707709976289488486564) (lf 131954818023496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262138234951729288) (lf 61029808365639)) (node (node (lf 981886983952621714) (lf 3227975) (lf 981886983952621714) (lf 981886983952621714)) (lf 846777897163456660) (lf 16040845519) (lf 129758144315562)) (node (node (lf 11476983971) (lf 3309933) (lf 11476983971) (lf 11476983971)) (lf 11658617006051033448476) (lf 119311441764553) (lf 132507192090855))) (node (node (node (lf 148439304618014) (lf 139654890193136) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123428) (lf 126455917625396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 140202699612375)) (node (node (lf 963857191877664914) (lf 3309861) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040468655) (lf 128657222615126) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 14832345243) (lf 3162451) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 131955422757064) (lf 68727060930605)) (node (node (lf 99517145063587) (lf 3506547) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148511) (lf 52233044189267) (lf 9372026984762366017742))) (node (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 136351656640566) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 193520355377184)) (node (node (lf 101715094446217) (lf 3178801) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849705) (lf 138553766936676) (lf 132503030849705) (lf 132503030849705)) (lf 7315628109) (lf 136904835899561)) (node (node (lf 4228112407) (lf 3440987) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 1531274456545771588) (lf 132507057823949)) (node (node (lf 56628003282983) (lf 3506557) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196298414) (lf 999920078253801626) (lf 16175194289))) (node (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 1736788) (lf 4094042157) (lf 4094042157)) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 50031738707987) (lf 3359035) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (lf 7449747535) (lf 59930565173323)) (node (node (lf 2214830105) (lf 3391845) (lf 2214830105) (lf 2214830105)) (lf 12819341499) (lf 47834326425623) (lf 62129856929839)) (node (node (lf 127005875364007) (lf 117657945423896) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 8389369933) (lf 16712016057)))) (node (node (node (node (lf 13423018121) (lf 210015244501054) (lf 13423018121) (lf 13423018121)) (node (lf 101716705222823) (lf 131952670539816) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 6376087583)) (node (node (lf 47832447049751) (lf 3244315) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228259887) (lf 117661971955796) (lf 4228259887) (lf 4228259887)) (lf 58829174317131) (lf 1612349146651181126)) (node (node (lf 4093878299) (lf 3424585) (lf 4093878299) (lf 4093878299)) (lf 1396149973103861782) (lf 5436465225) (lf 68727060930667)) (node (node (lf 29139809902627) (lf 3285391) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 119311441666201) (lf 140203907735783))) (node (node (node (lf 13825851550) (lf 17047683312) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034107016) (lf 138550545711156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 18143619768341) (lf 3309863) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 139652339056726) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 128108608659657)) (node (node (lf 12684861589) (lf 3424597) (lf 12684861589) (lf 12684861589)) (lf 31339772715033) (lf 5704933395) (lf 110016824881924623630434348)) (node (node (lf 99517413531813) (lf 3424633) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 50033349713947) (lf 9372026984762097385646))) (node (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (lf 1035941177416278210) (lf 6778806339)) (node (node (lf 119307817394313) (lf 3375413) (lf 119307817394313) (lf 119307817394313)) (node (lf 131953275027624) (lf 136354877866086) (lf 131953275027624) (lf 131953275027624)) (lf 15906480331) (lf 132506789159081)) (node (node (lf 10805829783) (lf 3318163) (lf 10805829783) (lf 10805829783)) (lf 833265998702641304) (lf 121510599237829) (lf 139104127590605)) (node (node (lf 56628540203047) (lf 3408255) (lf 56628540203047) (lf 56628540203047)) (lf 9371806279240076607646) (lf 6241869909) (lf 16175145169))) (node (node (node (lf 117108525703317) (lf 3326223) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315365933) (lf 1884262) (lf 7315365933) (lf 7315365933)) (lf 119310502125705) (lf 13134568224772871192612)) (node (node (lf 102815008792731) (lf 3178813) (lf 102815008792731) (lf 102815008792731)) (lf 1387139475112755220) (lf 7449731143) (lf 13355938164705535475786)) (node (node (lf 10805821592) (lf 3539301) (lf 10805821592) (lf 10805821592)) (lf 12819325083) (lf 1540282755446358038) (lf 69826572574799)) (node (node (lf 1035927981531652258) (lf 128653061865496) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 46734143692867) (lf 105181121517887267174711324) (lf 2072701))))) (node (node (node (node (node (lf 141841429446674) (lf 1711436585126035516) (lf 141841429446674) (lf 141841429446674)) (node (lf 31339370061861) (lf 98967321215016) (lf 31339370061861) (lf 31339370061861)) (lf 55530505183301) (lf 139103053766813)) (node (node (lf 954862087250813074) (lf 3227925) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15906218155) (lf 2080894) (lf 15906218155) (lf 15906218155)) (lf 128107668906181) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3490115) (lf 102815008776339) (lf 102815008776339)) (lf 12685058213) (lf 14966989007) (lf 131407546245323)) (node (node (lf 6644080675) (lf 3506535) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 122610110881943) (lf 69826438324303))) (node (node (node (lf 147339658756124) (lf 17114587327) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716168319113) (lf 102266661453876) (lf 101716168319113) (lf 101716168319113)) (lf 954875284611965122) (lf 8523603999)) (node (node (lf 100615985504407) (lf 3244321) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (lf 105015777091751) (lf 7583965257) (lf 59930565189677)) (node (node (lf 29140078370853) (lf 3457393) (lf 29140078370853) (lf 29140078370853)) (lf 851282596235411612) (lf 136903761928345) (lf 140203773485287))) (node (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 32438747488291) (lf 116560447045686) (lf 32438747488291) (lf 32438747488291)) (lf 113812943986883) (lf 1144036915530023070)) (node (node (lf 10330428900450345598984) (lf 3162411) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 26941189365801) (lf 136354072559706) (lf 26941189365801) (lf 26941189365801)) (lf 5167996997) (lf 136904835915977)) (node (node (lf 2214846491) (lf 3408215) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 6107586579) (lf 132507057873069)) (node (node (lf 1026915284316102818) (lf 3187075) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 105015911309471) (lf 12765570287405265141786) (lf 1657386792662171696))) (node (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064422562) (lf 126456320278586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477224663142154308) (lf 7181459523)) (node (node (lf 7969822190145161576584) (lf 3522869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482899) (lf 138554169589866) (lf 1482899) (lf 1482899)) (lf 15906480325) (lf 9150634525732254580904)) (node (node (lf 14966579355) (lf 3473761) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 990910679573102740) (lf 9298240007368015970476)) (node (node (lf 127004935774371) (lf 92369177608216) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 68725718605909) (lf 2039929)))) (node (node (node (node (lf 13020446866) (lf 16980484285) (lf 13020446866) (lf 13020446866)) (node (lf 10920724719606218145828) (lf 109962437656616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11953940561512800755778) (lf 1135028616763703452)) (node (node (lf 47830433718291) (lf 3227927) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 125357748158536) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769540) (lf 129757741613220)) (node (node (lf 837756402579759250) (lf 3342661) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916265447573) (lf 16040714443) (lf 130857723322570)) (node (node (lf 11208532131) (lf 3441003) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 122060287959190) (lf 110620845065368920025317422))) (node (node (node (lf 13691617436) (lf 17114833137) (lf 13691617436) (lf 13691617436)) (node (lf 128104984289417) (lf 117659824472116) (lf 128104984289417) (lf 128104984289417)) (lf 1026937276964864197) (lf 69825364418591)) (node (node (lf 118209782145171) (lf 3178789) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 119861129461846) (lf 11879702699) (lf 11879702699)) (lf 120410282221763) (lf 130857454854342)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (lf 12282290327) (lf 114912791199944) (lf 62129722662989)) (node (node (lf 10773132750418941878306) (lf 3391859) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1135011022027194524) (lf 1117012018962432152) (lf 140203773485231))) (node (node (node (lf 10134659219) (lf 3326211) (lf 10134659219) (lf 10134659219)) (node (lf 10994736874783114616866) (lf 126456051843126) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486189767) (lf 193520355475536)) (node (node (lf 119307280507017) (lf 3309867) (lf 119307280507017) (lf 119307280507017)) (node (lf 1369155862660497452) (lf 128658162139236) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 7315529805) (lf 132506789388489)) (node (node (lf 2080595991) (lf 3539287) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 51132995624981) (lf 139104127639757)) (node (node (lf 30239321546787) (lf 3416479) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833775) (lf 122610245001371) (lf 132507192107217))) (node (node (node (lf 10182981046451145187346) (lf 3293453) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4094009387) (lf 138550948364346) (lf 4094009387) (lf 4094009387)) (lf 114912455614661) (lf 59930162520133)) (node (node (lf 32437539397651) (lf 3473719) (lf 32437539397651) (lf 32437539397651)) (node (lf 1532067) (lf 139654083887216) (lf 1532067) (lf 1532067)) (lf 5436465227) (lf 61030211084387)) (node (node (lf 8191210140627843104918) (lf 3228003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1414164371881811994) (lf 1761367) (lf 62129856929895)) (node (node (lf 100617059360931) (lf 1245208) (lf 100617059360931) (lf 100617059360931)) (lf 6644392003) (lf 6241820749) (lf 25233924152)))) (node (node (node (node (lf 145140366901257) (lf 69826438225983) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168335525) (lf 125355600674856) (lf 101716168335525) (lf 101716168335525)) (lf 125907571876035) (lf 6376087639)) (node (node (lf 30238650327059) (lf 3490073) (lf 30238650327059) (lf 30238650327059)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 8560262142083443769480) (lf 61029808365607)) (node (node (lf 1286173) (lf 3342663) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 8781650092566125297862) (lf 130857655943338)) (node (node (lf 1368227) (lf 3342701) (lf 1368227) (lf 1368227)) (lf 11658900734477227884572) (lf 136903762043093) (lf 140203907735787))) (node (node (node (lf 1433759) (lf 139654890193136) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 128654940913716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 963870386017198226) (lf 3162407) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11745452199) (lf 131955757547606) (lf 11745452199) (lf 11745452199)) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 10805813397) (lf 3195219) (lf 10805813397) (lf 10805813397)) (lf 31339772813353) (lf 5839167571) (lf 68726792429645)) (node (node (lf 125905424130211) (lf 3252619) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705591) (lf 52233044189259) (lf 9372026984762366017710))) (node (node (node (lf 1237139) (lf 3482023) (lf 1237139) (lf 1237139)) (node (lf 129204227498147) (lf 138550679928886) (lf 129204227498147) (lf 129204227498147)) (lf 127008023044291) (lf 193520221159456)) (node (node (lf 119307280490633) (lf 3211569) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030833321) (lf 139653278580836) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 128108474212521)) (node (node (lf 6375596055) (lf 3490139) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 1531274456545771540) (lf 132507057823917)) (node (node (lf 56628540153895) (lf 3539325) (lf 56628540153895) (lf 56628540153895)) (lf 1144019321196298398) (lf 120960977551514) (lf 16175177961))) (node (node (node (lf 117108525670547) (lf 3244303) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315267629) (lf 1753174) (lf 7315267629) (lf 7315267629)) (lf 119311039013063) (lf 1603340847750594628)) (node (node (lf 10404224882845128286226) (lf 3391803) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661720085) (lf 5302214727) (lf 59930565173291)) (node (node (lf 1297054836638056472) (lf 3424613) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 12685107371) (lf 52232641372183) (lf 69826572574823)) (node (node (lf 819750800968704162) (lf 119856968712216) (lf 819750800968704162) (lf 819750800968704162)) (lf 13624729795) (lf 8389369885) (lf 16711884985)))) (node (node (node (node (lf 13423149193) (lf 1720444884026638398) (lf 13423149193) (lf 13423149193)) (node (lf 101716168335497) (lf 136350717116456) (lf 101716168335497) (lf 101716168335497)) (lf 117111747322053) (lf 6376054863)) (node (node (lf 10256632915856673923090) (lf 3277083) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 58829040083011) (lf 1612349146651181094)) (node (node (lf 6241361947) (lf 3457353) (lf 6241361947) (lf 6241361947)) (lf 1396146674501730326) (lf 7583965263) (lf 62129722712141)) (node (node (lf 55528088969251) (lf 3309935) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 136903762043033) (lf 132507192058063))) (node (node (node (lf 1204243) (lf 16913465584) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 13745439023113) (lf 3408169) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452263) (lf 125358956118106) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 128108608659625)) (node (node (lf 14832345237) (lf 3473749) (lf 14832345237) (lf 14832345237)) (lf 66524279136297) (lf 6107619411) (lf 110016824868412175078228012)) (node (node (lf 125905692598437) (lf 3449251) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 12765570287955625001034) (lf 1974385))) (node (node (node (lf 46730922074131) (lf 3178761) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167022243) (lf 116560715481146) (lf 129205167022243) (lf 129205167022243)) (lf 1035945575865450695) (lf 6778806307)) (node (node (lf 6789122479188201341064) (lf 3391797) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 131953275011240) (lf 138553901154406) (lf 131953275011240) (lf 131953275011240)) (lf 14027432133) (lf 136904835670185)) (node (node (lf 12819112095) (lf 3342687) (lf 12819112095) (lf 12819112095)) (lf 1116994424628740264) (lf 121510599237781) (lf 139104127590573)) (node (node (lf 10846928735012546469922) (lf 3441023) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1597507) (lf 6241869901) (lf 16175145137))) (node (node (node (lf 117110136316053) (lf 3391763) (lf 117110136316053) (lf 117110136316053)) (node (lf 90673421238059478307651620) (lf 1917034) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595147913) (lf 1603340847750348836)) (node (node (lf 120407194837147) (lf 3277117) (lf 120407194837147) (lf 120407194837147)) (lf 1387141674136010772) (lf 7449862223) (lf 13355938164705535475754)) (node (node (lf 10805805208) (lf 3359079) (lf 10805805208) (lf 10805805208)) (lf 105015911211163) (lf 1540278906820018198) (lf 69826572574767)) (node (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 121510733455565) (lf 68726792364093))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd243f74d11928a26e2687c0950af9342668482fa9a1b14dc2aa4d0b86a2326a684c94511b9341e3b888189a0b0ec440e4d0399022e22680c385102533fe29b855699fb05cc32a4cfb990219e267cc7f116ce19e267bc1f30d6d33d632d867899e712fc2ec4cf1897e175a677c7810d3933b63b88ce899d7274442a89770cf133a63108818961b2c344bb4ce78a4e1f12672c5270f95338e3c0869e99c3101c33b4cdf8a82210266ec7231011336e3918cd98be2200266bc5db102533562ed8cd387f615b2668c7191025333e3918802999b075c3504ccb8be6332629d853d1669331e32d8725081619da662c65b19871c6c33b48b9800e22e4422c9c910892cfe59f8034998302542bf4cbf989e119a592c43b0a4e1f144d089db164932f638286ff0992129a65dc06505f5230e03488c299731b2c357486790ce009a65bc00d097d32d64028cb397e61fb2658cb0f137932be29b8cad80d2155a655c4090ced210e1a387ec9083210c4204ca9887615e2653c9c310b2155a652c06905f5328e2048ca18cee25e42aa4c9f806a1e3c43d895d133d0916122824b0b8216fc07880f5094a128459a4925938e24921d5c3f509b210b21d4c3ab00520ea264ec0570165326e0f6823a9933138c26f8688992f1e8464ac1f10d6131de22c8c76992713942134c91801a115c647c6af191b1acc3d081f69917139421640c98686004c0644c898bb217442c980550c0e043a643c58f08ee164a5a3c607168d318622786ae91bf318446f4c858b321642641c6c30d6132065b387e89277156449d885318ff26ec3f44c7d9656207263dcc130fd131e64d4891e98ef1e7c3574c758e321a22639c1cd0d6d31c621886b698df0edc6194c6d978e26ea635c1cd0d6131a64008c67977a272a632c59f0ff5318e344880d0ac931864e788be98bf10ec3108c3318bb2e7c2bc4c5b937e25224a2c9db128931665c58972878300d41e0890190f226744804c5783821b443454c558cc2308621d869c90fb13cc6104851806a214443e4c5387160dba628c5270ca9313e4bf89db1231307660e846c989b24ec4e7896298970fcc22e4c498f162062462c755005d216e42d88c4918326fc4604c47977a25ca622cc411009310e211868898371d6460d4c41961a238261fcb0d127930f63bb8c3b8cb21a7261cc6590d4130de32c87770d3d30d60f686b09867188440e4c3188a21aba595cb2b13b130be3288c2d903230ae5de896098530af401e4c2790aa25925a5cb4b13b130962f086509847189432a8c2189ea206247ec8fd072d307e4e788de983b246c4bac9cf12e9306e3ad802e9833270c44bc96b112d305e3c086a4982b107c2b24c1390aa26f244cc9c71131304636f8bc4981f05b41ed4c0d903a13fc40d4c0b806a03e443a889b9392226a604c72d170d301e25d85d6980b15e427e881890bb21744ec881c98070c4c3474c0193822d7c34f48c38a6e156242bc85711852ffe3198bfd897217625fdc4190ac92fe63af802e97ef21744ec881897eb115c2c94bf393762fc64e789cc97df165c3fd4bed91be214c45f821097d71aec3fd4be9965e23725f3c85313012f9630d881c97c718542c74be18c6e164a5efc76d0d612f765c982f897b712ec2ec4bd985fa239e42d88e697af24ec4298bd593761fb25e9cbbf0fd9216642c894097a315644bcc979135224fa5e7c2fd179b25045e5c96b11c92f2648d8bc7939e24ea5e2c3570ff52f0e5aa88e297831ddc3f8881b177f26e45dec9db13b12eee293846c97731a745dbcb8b13712ed63e48bb3937a26fc4d24bb18c6a164a5d7c5e110092eb621c869c9757196433d4ba9923e26a44e048bb936e22ea5d3c36d11eb217447a4ba588a22e52490c85912412e8e4e087f0974310fc2bc84ff0d392e7e4a489bf13bd2e7622886b2973700d42228b9990ee24564db8914972f176c2df4b958b2a16425c9c7ef16cb2d9446f4b9188a2166c2c848cd913e26744664b8f87160be25c6c33703ae0bf435088dd1717276c4bf4b89881219ea5c3c6590cf12e160a0861109b613a438a4b838b2e163a14cc29904992e06346868b09ce1d5c0174b7f8d1a1a2c273842696fb144c5b64b7b8f662de6289803c96ef097c38b4b758cb61c6c37f4b7383ce1b243594b718cb61c8c37e4b6f9396262e4ed898a96db0b0401e4b6b8cb61c125b4c25307052d9e4ba8b65939e26ea5b1c09d01362c525b0c8ef16bf26a44c24b5d85f22d6e0cd868e96b30f3431f882a96af04342e94b5590ae25e25a9c09506392d462048554969f075c18d4b4d928a2d2e42e893896931a3c34486d503892cce00381ad16652d1e302802e968b0e845914b438e221c5c1498b4189ba00ba59fc875167b009c423c84710d12cee3b7869e908321040034b3989761c5259bc06b166b001c599c0271082271c4334b318fde0c6c4dc8b2f93b623a2594cb2910e52cb64a28b2b90ba26e43f44b29938e24ba593c4310af12c964bf869c96471d443a7802e964312e458fc6390ba12c761db881a963711442c54b19888e2c5e25a83f8962b076c0ee8b13800e00d442289c910e92c4643a8034961f2004586c85513a12c2e1fa870e96130d3c0734b0783ce1aca582c0ab0b212c0e0f686b2960310742b54aff80fe15aa57ec1c10d192bee5218af9867628a257bc131005d) (ReplayFast.packedGroup 6 0x25b4335488192de19aa43fc9710cd5152649b854890f724d42a44501925a14021f8c90707e10ab646982ac84ff234413f418d9156063243cc8ad031904b6450812c809b21fc02648719102013201ac87b006921b643c8034804f21c4013486b90d6009a427c86d004d001e4278006909b2134003484b9096001a424c849000d23a61a088e887871ddc1e14ceb8e5a33aa62cc65918b134761a38d1c9bcb19646f24e898ede315260bc661182d38be1ad8e2e9d0f1b4c6964e35850638d214cc26b0531374626c8dd091d302543f689b913b623a418e4e8585020b6a741c1410c2600b41d74e8193be30ca73fc4b90e2939f622c86b69cf712e43874e7988ca1f1273bc1cd166139d635981cd1ce70c6c691881a9ce312e42e84e6f89721ea438749a98972145a4c8c9a9132139b610c849291c326fc4704e5f8a7e31724c6c1bf0d1521d64e7898c90d3398c3c3803510ea27244348e5f0e561ca40134e6b8e961c3c26c8688939b1fb44e689ba9cd31d143a3802e9ccf04a4402487390e600d2732c4e50d1d1046235846d07c21042731c5f71cc30e4c4024e5f900620041c983910bea009a72ec2ab05520c6a72dc3bf1cb3189c40e4e5780ca0e4c17d4e5582520bea437c02712ba21ba729c6291ca314fc2bc4c7b98f62692727c71d100539362f08a9e934f269c4d489669c97025419c831f1a321602724cbf1128d24764df891d08d5380670087c49c8f022c18f4e458daa1fea721c659154121164228006935f17846b54847859a009c42388d6930b27044d489851376273c4d786590d3a1f94720c3eb088138fe013840d10d624364db890c9c7b0a7414d831a9c77016c17d490b9392242a71cc71b154938de0288131011138d60c881ca9c67006406f4e318eda10c435749d993b21f1a717c0190b4e039a716c5e1100138ae2ed86509c532e7c68749cd939e27344014e278b4e1fea712c7a71055388e1c182ef04c524060ed86650d3d0f0e3bc877b006a24041e14e218c36387e3c0881896532ca401a4e1d84b20e0a70dc4490b21386636f87fa9c2f1c745524e158892162a709c635105538460e682329c1f05c432a4bb7976e1fa2702ce050d3938361fd85190921353e3e2897f9a9e25fa705c6df1a59382625b83f89c0f14fc54f4e058fc615fa701c7c71c03200c6ffcbf11345231621086888ec71d5c46247618ec200b43b14911938e24424c1c9bf13061a7a6fec3b706dd37ee58e8a429bf300ac014876487af05a40b68b8287ab0f5c01b83d49bef10ec3f48d110b0136c64e889650bee36c44024df5877e18bc40e4d519aa22c726f9c45b0a0a144c3f04df18c1618240174def8c3e195427885789bdb00ac01683a69bd70d4c0558deb01ce11fc2c84deb826e05ec0b0858e9bd305b41ec4de78a4e1dbc38e87c49bcb1fac5db86a0994719646514ca18a7232826f1c9af0fc937860db868a96a314e45a84ddf8d9a1a426eec28b074d376e2cb8568978706ac5e18d369bb305a42c94dd78016375600682f29ba7196432d8ad89a2f1f9468b8d0e90e7271c4394bc397860be26e8c3f5097d316634e8c590ced373e3f28d170af126664e389989b9b00d404f8879133a22424bcc55512f219ea6e5c40908ce2f242aa4dc98e462002587c719100125de33b8b0f12ed36de6db869c9b8b1cb46e24dc7987e155249ec9bf127937162048dc38aaa3706587893c90a71f1442989a29b7f31a46834ceb99d620026dec9bf12ed22564df88949b5b36b44f04dbb86ba1fea6dcc72d187a36de6a988009b6b26fc48e4db38b2a2c6a6d8c1230ca136be33087811a5123ce48288f29b5b2d7c34e4dab801601546794da980b2043a6d3c76f0d39369600584570166164a6d1c6590e5a32aa6d0c4090ab5367e0d582fc9b3b10ec6cdc5790d3a36665af894a9b2f2efc40c4d95987a348440e4949900225244e84d9383ce1ac248fc9a9123e11a26c8c6bb0d6125264df89490af1363e29f8ca89b1b0fec6364d8b9a221fc26c4c9e10f92361e4d489a69b0b10ec6c1c52708cd31b63f48c6d0aa9360621d8d7f9a4e355c2bc4bcb83821afc346494192822f2c17d4d7d8e3633d26bdc777087635e662e88189aef1afc344431986321a8a43bc877006935d65f987e89ae71ae43444d7186821fc26b7c03510f2267445481769adb30ac328496992d625a26b5c71d1001359e005810d19e52dbe5b786fe90a7214c6b34d6989762ce41c085d89acf27344004d65883a358e34486a707f135860458580988b311417c4d5f9aae19426aec3770e29356e1c588049ab30e144024d57928a25826aac1d7063d354e5c589ca9aa31f144ecc9d91a9f276c4d04d4d80fe03a26a5cc67100935266338818996332c43f54d478eee351659588189a8719444028d4197e2258a69fc35301cd34f63b786610d3934e602d8d389a7702ac6424d3987f615aa69bc1ab170d21564c188551a6b277c40c4d3384021f1a698c7190ced2e665cc8034937b349c4de87e89a5f1144363859b092d34b62cd87fa9a5701a417e4d2983ae1a7a693c5270c9d2f9e0eb87e50d3e2f9c4d74d258636348e4ef88ed937e23b2690c9df1a3f26fc4c14d1d80d21fbe65387ee9a3702ac0734d19929a25ac4784d17928e273c4d74c278a6e10ec2048579169a15524decc27137934561ac80e89a27)) (q (ReplayFast.packedGroup 6 0x17cc2f78b3c9f4f0d147bb4bcf85fa1f8c2a8867a93cb06740d38cc883f316442c7845708a6191c01b81f89287177429c834300d232b449c8943120a239c2e0836b05f50b1e0348bcf195909fe1f789dd120e279412286690942128c37a88451082219c5888387034e0b1c13f44ef87de196c32f8845000e229449581770ca6131427784a89f4b14ec29e88409f4729ec35d8a7c9f43151c4244f9f8cf62c442698b3c9f3b004c43b846b08da24547cdc3e108893e6629387710f893e5e0d58f929f2b11943274f9392ea307c33d8d3905f93e462cc8f8f8156163a7c6c6671f1715144964f8982ee195a7c3c1d503a22c4a7c2c5990ac9365e6cb87ea9f07177c7c0c5210c9d3dfe6d98ba5186214540b586469efb0d143f64f7b8d1a1a2414881c49ef332642974f77870e069c17c4f758c9e177c2084f73922224227b8c5470a8a03cc5894f6f94e6149c5404f6d95c6149c5494f358a6e277c4f1893d18b63cd44564f6b938625a43274c2d8eee30b46934f69909622427b3c1f7001a063c5bf4f659aae349a7b1c5371af53d865cf88189ebf3ac41db83371ebb075c6924d9d8cc236727adc6cd0d153d6635d86d315213d5e07c806f110e22727aac3b706393d4e33087811ea324b44ee88189e9f144c22d4f4d8d761aba7a5c41d07f13cee1a2881d07720eec40c87e30fda26e44e1894512d215e42be83ed0d2a13f479e8877033a3cec4404f498a0a14ba7a3c2c90f913cee42486f91e751c9633c8b110e4a2cf27a2c3bb07722cfa7a1c53f125a277440e87e511a6234445588dd12c2373c79e857c9e832124465824e9e4f03d459a49298cb6197c32e86590a7e277c4ee8dbd18b6241c2bc85c10b7e03d44948f269e7f221c4354f3d82aa0ee440c84fd10da21cc44488a91e7e170432880f11e793cfe2f185df10ce0e1c17f82f900820d0c0374f3d86d605dc1a182f89e77011c2e34f398772206427e8b9908853cb64838f2d0b7d3cde5588617157d3cd64b485791e4a193a799c40f000e243a792c3ed09e2155c2aa806308ca132c7924f318aa60bfa797c9051316091437f4f019e0203da796c5791e5224b2795c149008e046407b4f298cb2197c78a4f2789ee3c542548407099219fa792c40f12122444420866508853c8e1dc8dcc9e43223c43b4f1f85d607e278eceb11e3724b44ee4f138cbe197432c855519fe10240318f129e3305dc78bc84f11513c5627b8f138886001c48b4f11978e307c49682fd05f2197432f806b00c60e1c42088671e1f17bc786c40b0aa924a642489289e1728c430b8a2e9e132a7c30b8a9c9e0f22940bb4f05914605da781c5390bba193c328887d10da22a40bb8119024217042ab893d12a93c0644d8b109dff14fc2be4efd8ca2308c2f78b3e9df728341a28a289df33be419f834514493be6503833b14113bd677a8ef78c3618845574ef5957a185c5654ef384aa1c4a778c56b07e61642777c5e1158d3bb631e8eeb8c7e00f2774c5070a22125a773c5250a3e2cfa240c481090e1f82772c0950b013b8e7718a09069227aa771c341067e279a770c3490026085276fc763005e10943474edd83e21ada76dca5514da3ac45794ed984be39a43884ed79cd21c3a76ac03b0a1a3b4e38b895104c13b4636186ae9d9f144428683f89d9b27fc4fd8de713e13b2e4f68eb113d514ce28385329d9314442304ce38cc2338a763cec314b53b161db8a429d873ac45214eb99d723b06574872315ad3afe7588a531a0e294275ec76f0df93aee0b3810e9d732ba47598ad69d6f374c75ac7230ced3ace32d86769d3f3a7c571872315a13a6e4d88e9a9d630edc40e4eaf8a4e004c2354ead8c821454323803702d61ef435385908c8b00dc32446418c8a00e43204eab8fa21f5c3874ea982d602d2753cd19063d3a9620a84909d4705ac05c4ea1862a0b940e34e9f8e3a1cb45674e9d821e175a74dc41d097615b438789510bae1d2c57b4e99949a26cc5124e9793ee02545254e958bc22aba749c00d033212f438b4e919d1e18442b24e8f8ad604fc2b249b18bfe26c2746c07f01c53a2e1fa8419137d3a166ad88010e5a28ca6f5c6b10d6e11ec3754de387161cb44d989db9882200a4e7c02b021d272632c89c783ae24b435085758aea0c7a4dfc70f12a21daa4dbc711136b1a3c4a6c191129926ce0d58b8e936317243018951005d26b625d84b30b9210a42b2499d8b42264e36387fa92e3168c3fd80ab1bd62e5407284750ad525be175896d85da003a4b5c41d12bb12ec1fc49578b42254e36987fa92a31c3c1438716929b0a0c0e2493783522e1a481c2af1d09009e4818026800f240c00348939206224a01ac95d006921364ae884c90db2674436484f933a213a425c99d109521964ce8864910326dc4404849936e2122459c9b71165223e4db888e910f26dc4434863936e218a335c9c90cd515264e48548926b27244c949279392249a464c9c9119122c64e488b0910b2724442487b938e21ea463c9c7118d22de4e388b69117271c44548ad937e22b2496c9cf1bc506364e7818c809b273c0264907939e254a47bc9cf11ed22ae4ed88aa920b276c4a8427f920a09fa43cc90510f121c6482887091f7241447d43f192d60fc2469c96b12ad23464b5894c8fcb26d43f248ad93621f92455c9ad0fc922864d987e48cd7) (ReplayFast.packedGroup 6 0x41461f9800ea09f165c2d289f4a09b18947ec887d0bea3c6432a504b8dee093a824c3b9077621b4588889f1ab617d41c588031cc60ee41dd8b3d10d2069c138873904ee0dc407c804b0002000c455866b0d2e083a823c9d120853f5e7eb89d0a08b108c348504393be23e46ad85f51cc60ee41dd838b05f23ddc81a819d167a21bc1b88b11119e18941278869103140e61dc83bb207141062118564a07f0be47bb903d833a2cd281dc543008e15f281cc7ed1376307c7bb8b3d162218948175037883a159281acf7705f6213c0219033913e03e2817c9df12ca22948178b10a0632e4c7d3502f90fa05dc32a502d82961942815c1771bdd40a64e889cb11c222b447a836f06da062c37d824f0042069c07c806305fd2e9e7bb8271174e2372813d02114ed409637d824ea04701ac17f50218b3e3e3a80fc2ff0aae0674326501d8a7a018c2ab501b96be2282602c62d1809406627e8578a02f18b462e8c48880310047ecc6251fb1100643984011621405632d8a36a02721cc5888fa90c9a1fbc2aa840b0806219c0308844a0231b0c618500f90e62c447d4900f0c9a1fba807c06700be100643384011089403632f865d1089402e3108984a0133ea4656864d8a7614f442240c991ca225c42c88e318f22d54034801308123fbc064864d08d9401e7a6845716fd40160eb8e72a00706541304f2387763c8a5f1c8eb13ba0c7440e808b17c53c466198f1113b93f9e3f689bb183e3ddc0f189c312d226e45de819d1fd63f9c1dd83b9102e3bf2800c06b00c6219c435884110c63ffe0e8801704213ff629b8abc9ff703e41b74ff581563fd27fccff30b263fde319803c9feb167422885909fe7116401e4fdb90a221dc48b888f013e018c22184090ab13bf67ed81771df908363f689bb183e0bf403480631eee078c4e1896913722ef44e0885711ee206c40e86270c4a3fb47f288731622217c45188d510ce226c7d4817701f2195c1b985210a4a062400b82cf04193fc607585d29fdf10242aa87e317113fb614f82a9041d21fe496855907ce21fa7f2c7ed13762f1c7f24feb8fda26e45de881d0c4a189c40d89bb183e078c47b8bc7033a3fac47b8bc7034e06740d585ef1f5227944378b11125a1e243c682a510fe0f9c1b682f70ab13fae7ef8feb0a7615541f3892c9fd7212c424889f10ee03e415283729fd321cc58888671f52102c2ad4fe78fda26ec60f81e313722ef45e388191036189c31283b91fcb21cc43b8b1110ce3ea42008fdf10913f8e3f689bb183e3ddc0f189c312d22f1c40d8dfb077221cc43b8b111146219c7d484011fbe21240ce82fd00d23f864f781770156195c2c785210b3a29ca7efc53d00c61fba200c53b080215527eec31d1cba3c840504fdb914622944398fa91fb321f43274fd798261fb45414fd5881219fa7e9cc1b16463f327e8c77714f93f3e53d8fa30d9a1ddc5404fcd94fe1dc45404fcb8b3612627e2c7c70f8a0b247734fc38a76199c4564faf964637ae12b8710930b14dc2be4549812a279a24fc5371159078e1c4806b05f501365558a2115e2261431086250c4e18541a287ed1376307c7d389b9165e270463c885711ee013440b81e30712080e17d811b06dd078e3b68abb183e288457883451556080c17e81e314ae0c7418d8e5d008207340eb8b1115be221459e8db30d6e01bc54c8431017e127a0f1cc1f05fa1db455d8aab0b663e44501805d03c62b9c17582ed1f8a003c56f84bb0eee1c3c3a08aec83c72aec555878903c62c44002866907d7152449642038eda28845788345033606741f58a57063639740e681d704062c4456f8b3d1b661adc54c8431093f148423543eb94423f2c0f1cf9114060c5c3c087710f122b7c43980351b66235445e8a99059e078c0098212809b2aec5108af115560d143f689bb183e3e9c4e1896913722ef44e08b5f10ae21d447b85b310362c741dc8a57162221cc01a8f9111aa22f4501804d05f20bec0ce805d00ca3f0c4228b3d093e199c49686fd07d6135438f84cf0d3a0b3c32b81e30182084a026cabb163a295c5558f911406206c1dc8b1114422bc460f8fa710ea0d142d9838906d60da459e804d05fa01746f58ae705d60bb400783df09763d2c422854908ae24b43328ade9bd737ac3338fae809b2c7452b819b05ee01347e5cae705d60bb4007841d09763d2c346868f08ae11243a086e8809b2c7452b88751bd61f8c33386611f5e2b7c01f804d01163f262c982eb1f8f115c0074deb8dfe132438249858c422aec31286270c2a288457883450fda26ec60f8fa713722cbc4e0885712ea2b540d58fb3071226143b688170e4a3e7c56f8fc514ae0c7418d8e5d0116073401a858f1bd6267c3df878e9f8b36cc54c8f9105d60bb4501800f0026115c770cc730421261655d89b9177a270442b8d8710362c741dc8a57162221cc4288b3d11aa245c7c88fb9059e280c7708a99130a36cc56f4fc3913623241278371008603e27e0c7411f753efe3a6868e9f7b004c2364fbb8d721a2a7dcc72f0a4a1f127cfc1ab0cb234dc3c68f9e8e4b196c3c487249f6f05dc3294fb58e9237427d9c1ab17b9256e0d5867e8bfb009c4ad85fc98170a946054f5780863d5a7d8c50d1ba13ebe334884516220ee43c4881a9e1b17947864fad8f2a1aba788c1ab1e213eae1f985929f53))) (q (q (ReplayFast.packedGroup 6 0xfae49883470fda26ec4e08c7910ae186c0969031210e206c1f58a789f37004c2358f9b08d90fae1a38c1f197623dc30a83670c0241b42e980eb06e60dbc1c28813054a185430085d10ba625d431086250c4e0fac588908b11922adc3b88ab5049e12ec591818111b7040c00743eb854a25d431086250c4e186c2a5859511b61dc458888c9049e0004002818b07d5236e5398013068e188431286270c2a2c4443b803521162cf448a88db0a424214167846b08da294c10983e103ae1112843d031068e1fb44dd8c1f138231e430d8a79068e32ec30a836720da188453b8595210d42263df883ca10f185430085d3076e18945398a431e8a421605d80130a4211ac236843107f6164c2b680af0262020a598c1d7166141b630085650ad2174c2e8805b0262014408783f509b20bec01c8385097e3c0e59188129263188431286270c2a04b44988a21106a280c55d83451efa1efc7c889bb1372295c47b8b2f076e2c7472e8fdd063a0c6c01a8049008e075c4cf892d06e61bec3c74931a0da186c53c85db1e0618542e980eb0ba218841b389311426279c3f68f910b3226ec50485650ad223dc6fe83f509b201f403a8385021e204c01c8b23097d3c0e1a28f7d1376307c72a89b9165e270463c88f712ea40c430a85db0ba603ac32586210c4a189c2a5908510360dbc1b98385054a204c5888877110a232459e891509a2422c7818771049e00040ce806f05f93c0e781908906363f7423381d700061112836c61b14f2188430a90871442280c55d83451efa3e442cc89b914ae2cbc1db906ca10f185430085d30ba203ac31086250c4e185484389311426279c3f68f910b3226ec4dc89c3141215a42b288f7165e25a458e8e5d1bfa01f426c886d070a0e241c3802f1152204c3ad8f891439421e1a28f7d1376270c4b489b9165e23dc4ba90310c4218943138615210e206c1b78373070a0e241528813162221b459e88a902ee3e2432b85212112422e3a9874314f629fc0d58724a1133c0c55b8a95063636cc0eb8adaa10f1884842c61520fb0edc7fcca4313de3f9e7c88a769e0727bc5298f91156d302e35e8c3090ff0bec1b7836d00c6054c605412d825a08345068fe714ea20744a1907d158e17cc2f7887e9dfb249c29c8f0312ca258c49e88ad120e15542df83e7098e12a2106c61b14f104b6096820d141a3bf47fc8a74a1071d244094ff98be617bc541887f80d20d0c40e83b907762064421903113762f1c60f82fd035606747fc886f18921e1c4f2887e9dfb3bf453a4e5587123952840c1771dce195277ec5f31dfa2a0a83dc8190eee20741dd88dd11ca251445589690af219541f685271e713bf640e83b9077640c477e420d841a28327f5cc131fc33bec3f64edb9f522c42106cfeb14ea2a0c31285b320623ea483a820c825b0d9c096907b1d623b6c5048a4721023f8283dc6270c4a188483d8a1f1422282477c87ed076e2c747ef89bb13722f1c60f8b2f1fba0c6c72e8069195a2c4417e81830c9941ee7f58a750b662a0c762820c825b04b483d8a0d210329d483ec81d07720eec83e8a82a0ff067417e507d90863fe44e189691fb141ee7f58a0ca01f1d243474feb9fd629d265dc38919753fae2d9900f1fd62a0a335c8c9113606ac0ce824f0c9a40241b9893901f222ac001866a9fd701a41a188431376307c7f582fca01f0ee431286271ff22a0a200cbc7183e40747bb82fd033a10027fcc0690686210c81889bb178e307c17e819d201d04b6506812d1fcf29d47f08a829fc702ac19982eb05da07d40078ff908ae2f827f0c81d07720eec8188fe31dfb3df44e189691df904b653a812d0b662a0c106c3451fce0832096d07b025a3f8283dcc131efa2a0a096c6211fc628040968ab89fc70d143f68b6503c504b603583890c2a02ac2c7859d003e3f8c0558593022e0bac176808901be05c409680eb0bb241e61fb800e9fc325947f08a8320630d148184fe18c423f8453b4f899dce3e227f1c335102e189431386151fc62a0a7f0c3b90c4a189c30a907510e62cf44518fe0a0ef0e34401827106d941d61dd83b9162121f643e84fd08d541ce39c8936a0e301dc0a1506f903a0ee41dd88051002193c7ec838d099e2cfa836c31d0116163a835c4d70a5d41a605e865083f302ac19982eb05da07e40074e4d8be23932833cfd90ca23c1643981211e09419630d8fd90c9e2c4459e8845098a15142df505f827603a282dc5e10c36356c633881c996732cc6ad50359622147421b846a974f056430f8b1091bf069c7bb827711be08525c9cb9305f524c677c834720b6279a44ac8e318f2119a063c0c704070e2c10140c78716356c40185f5174e417c40e89df13ba278c44a88e111ee25a417c82fb06de0db459e8867109e067402190351262231c44480310066053c0a3806f049e1c7432a80c7002614a2101ce6313a2272c47088f50405418e7318c411cad418631286270716417c4e889cb11c223d45de82fb06de0db440d805d1815417e31286270716356c40185f5174e2cf44378b11132a417c40d89df13ba238447b903506dd417e1c58789054a1dfc1b6873b11f223844d94f3f9e7e01ba7c0c5f51f0141762c085790092027a82dc6150c423e4450950598082150c2be504d967a41345885057834e0bfa82ac8a5162205dc829c51d0ca9) (ReplayFast.packedGroup 6 0x1fec84c909b05fe0e1440987190d023ed64ad8a7a8bfb16cc2a58367068632ec7bb8fb50b2e168453b8a730c42149c69385fd0f893ed61a180bb0c0215a42b2906d00b6421c17e82fb0bae06ac1c2850d14f63ed44094faf8c02013441983670eda3edc7f38faf13be23844f78a430b4a0cdc2b4805b00fa0bec7e98d009f5f180440e8c330c2a413c2e885d30ad2159426c83f5210e01f403a8af7021e00e40078faf1ba13f9e300836715023f9c3b887770b4a0d4c53f8a7d0ad21fec4ce90310d7601f403a89ad1d76175a7dbc76d0c020134419836701760d0c5408fe70eee290c1ae8a7d133a29cc009852720ae277c4768db506363edc2355057903a30cc30a909514ed3f9e8478a80984701347f389df13c223846c39097150a0d0c19a83bb07620d9c41986011d8a27bc54085a50ad2016c611905721360bfc1c283891026427638c8fc4a1370cd410381ab0f9229ec293895714e5415e1c3905698471db43b88c22a12f01347f389e11b0e277c6da88e1150a0ee41dd88330c023b14540909713de16941a985690aca1fec02d909985f60bf41c281ab10261a0453d50978c023ddc1b380bb19763b9c8478fc50e32204c1c282fb00b615a42b685a107f63ef453950918b424102847c6010eda1dc48474fe787620d9c84b90910c2a188440b89ef1fce37ea848d091150a20643b688331d8e2a041a98d0718471ddc53f8c2314f9425e1b380bb212218543108a8514ee180484acddb210e174a848d09121271804542509190321db45428ec710662a04683908f94fe40c417682eb001e3b5425d85d702ce421c6ed864886d70dac2e850898e821a22026c04d0ffa20e2659c5f119654206347907d929a1c5283dc94d0d1527962f9806b19fd15364f2854d0a4a193a019c9df18b6277429b85791e6a24b47d483ed114a244c0198442a073156c2ac85ef13c940ae35c87530d153c8e2f18f228067278c4b489df18b600cc8154d9f8ca2193c0a481770a4a3c5a208c3430a96278c4b489df1b6a238400985271f063ef4327886b07f6176c486856d0822016c6cf41258a4e349c09286548bfb13542fe404d809a2cac54145238a461c7c3e24f2381e21702026c04d1505256629f8959103a0eec1dc88190efa21b445481770a7e41d449388851a0e3ac4791907b004a0e1c0d382ff00de000c07a90590952251c48385c692b3045c2f1838901e22c8c2e0871112b208fc47d83709e4714fc1dd83b910da22a483a9081167a25944b185df18b6241c2e0857d01ea3c8a611c6011fc640c417682eb1846003a818c601211e1742026c04d10713ede0e68c709e73004c2344e55a10e175a026c04d1419308e76a84bb0c920dae0b385d6809b422402641f99dce3eda096c59903f10136096804d1e720dac6118e5514f13df60d586591f2539561a2881d07720eec7be89bb1386304c60f89691caa40e42ef8f3b8ca23f646b74c23903a0d141dc83bb1d623df44dd89b91386304c60f894512d2395481c8c2310da22a40bb84cd8caa13343284c239486206427684fd184605dc451888b20ba29dc31b907c86d70d1440e83b9108640c44dd89c11386307c4838c7912d232ec8448f3b14f2424483a8b3d0bbe193c26285bf0b860dac7b8819d05f14246320881909da3124323816b1f3e29cc5d28a7c9f3f004c43e4f3b9d6220745218843138625a41a289bb183e32ec4e08c7912ea40c41dc83bb10323cec31b863320fa41d459e8f9f14e614847de84d10c9d3e7e300859520823e7a83ec76d18921e1c83e8a7f0e861c3c847c2ed05d6422e25d800ea0fb2b6c17682eb001e115c01e8fb383ea1ada79dc6011086270c4b489b9128a26ec60f8345103a206453b8f3b09fa1e1c6118581017a0bec17e83850356204c7d9874314fd3ece571908315a13cee53b860110860d144dd8c1f1976270463c9031017641d459e8f3b14e616bc29085651e7b0fec7de4f3ba0ea18041a288431376307c65d89b9128a21d44ba903101760ee41dd8f9f084615b402d908705f60bf42eb838506d2067424d881321063cec38c908b0afa2b8c3f187029e77023c4228541125a0fb42bc4f39868a013440e812d0a963ecc79c907d14f21fb429f89bb1372270c4968c1f120e25144b48f3b0af215f40d58f3c9e730d1440e8819108640c44dd89c11386307c63c8969197629e479c8a73002621f47c18f449e733ac4521854b08c63ce453b8595211b162c2c79085889202bc817c2eb001d3ce642189b9128a26ec4838c1f103a0eec40c853f125a15e479d865d0d2a3ce27d9c34506ce18042e885d3205e210c4dd8c1f20da4224758881d148602ec843856d09b20fd442189c312d20d144dd8c1f197626e44a289c118f225d481883b90776206484285af14ee108c7cf84ed09fa308c25f8581017a0bec17e83850356204c3a18ad09f3f00d44cf8fb315a206ac7cf87250f1d3ece1a2908b14f6204c1c28fb2a10f04c40288082a10b16545398013210a21f47a2502f868a20741dc83bb10320d9c4f787ed206226ec4e089c31826307c63c896920da168c5398e55207240bc84385211146193c43984d109fa119a72ac81d07720eec1c48e5520ce0bea843cb3d02ee148432a404d809a2a0a1f5c1310ad9013630d812d0a960fac0268ac887d70fac50649318a4e1f143e482770599)) (q (ReplayFast.packedGroup 6 0x27544708905177a25a417d8b8f1eee01740ce90648803251448c427f8716356c73188030bea1ce4433420b91f2274482188e311ba215c63c887d209100ce0198a0c825b0394073813702f500ce026812d00662a12103c5370af108163638c30806720cc0198a8114ea29e430d85390bba08144ef89dd13c624f4456890712d232b479185bf0b82349c24d80f501e629cc13f84ef14fe29ec3a486d320f61c52102c5dd0c36207440c8d0707760ee44a1877d1dfa2c42019c4010a9a2a044ef88ed14ea27bc01986150c4229dc810859f0b1e3b14521808b066e0c72019c9ef13c625a44f08d8713be347c62d8db511c223046de89dd088a00cc19a8337148617f41028a730a4e349c3e487c50bb6082c1038719102611b41c28f30840b0cd423185a7040a07e43fd851f14fa1b4c53d8c370cb236540e8892d0a6e14ec3268913088117f64f7877d0efe1ddc53e81f9003e29cc2938d270caa17cc0b88d6f0292261453b80ab0b3e039a0fcc5a7132500ce4f1896913c2361c4ee88f713be316c47688e11eee078c0fc803314e6149c69386550f921f142ed8fa905921c6482a8813028e0e141b7403393be23840f18f7713c2361c68f88ed118236f423185fd14863d7c18e8a7d01162e4453b85371e2200ca0fcc9ef0efa1dfc0fc8971003e29cc293865502e205244c2831d14ee290c69fc0ab0b3e34fa4b8c77714fa169c3638bdf0ff607341a988818636290a222c9ef07620eec1db83b91d8a0d4c4b884451102147c2938b1114e6169c3fd86d30d8e29ec53e8c370cb20744668c64d125922064f7820514e6349c3e485f305962202102c5a70ff61b4c36387c914f629f41028c36888b27bc3be877710da214453e88911152245c7f18a770a6e4174222892d16370fb422149719d8a0ee41dd8f7703c607e43be85fd14e6349c440cfa920a917f64f7835308c6169c3fd86d30d8e29ec53e81ab0cb23ee461e82fd0cf60f8480041f9962221b47d488a903f11536540854d0c2a189c312862114ea27bc53b90210b3e3b146fd8a430b1e1dfc19b808b10e62c445f1831d1146307c4788f7703c625a47d48f888a9b0d9c758881d10323b1c68383b107760ee42fe877d0eee29d44f78a7314fa21cc43b83531fc6228c4478a770a6e11144b2893d18b622b44c2905d013e0fb40008fdb110111162938655024a05da200c343150210044ef89e113c624f44708d8712d23ddc65d8a7500d20bf40cd819d035640e48048a7b07f61114313862516221dfc164854d14e619ae29387c88a9b1b4c84e8690888b01a41a188e1127a0bf481c83fb035629ec0cd82fb070a153465685db0d1a420c7d18f5314fd10061a185b312e2100440e8c3310363034313877f0ee21ddc22288e11b6a3ddc65d8a7514e621cc4338ee71635111647c8a7514e6214458880130a4e245c33588e318f23ef423583fd088919ae034834303c63ddc33582fc964f1c3c46fc80d0ba110061dd83b914ea29cc29388df0c4a205c83a8b270a4e01a41a18965134a1f241658fa90cae05d42008b3d12362c6a46fc52700260d0c40c877d20ea237c593c8e11b6a104458dc4051f79237e2938965134a349c7d482cb11be1f2a4b8c5fd103a30cc40d86150eee29dc53e89598b362c6a2fecec50bfa18543108a771253166c8464653a10a162a2fec8190eda1ddc53e86c70d621abc0f9844b12d904b62fe812d150910461a18cbb1eee2cf2096c04d082204b42a5883313be238454089e312d227846c388ed14f227bc30d85a512523b145218337063a0c6c7af8f770116073453e8959003e29cc2938653035608047d18bdf0f91194e04582fd05f2016c020838901c201bc0b888890ca6177c42749598c36277c62d86c7174a29dc29f8b270d6524a62d2861b1a3e23841a987fb19a225c400f8a730a4e1f243e289290e32016c770895905fd3b860d582011f461a8c21d8431160a29da4b8c5a506a61fec4ce89710da629f453b8a7b0a7e383e32c88ac99a316941a987fb0eee3f3c53e81ab133a007c53985271252016c03e82ff1fa625661c288130bb6349a494ce0f01d104b60268833150210442a5836714f227bc30d881d10323b1c68383b10eda0d4c53f812d12b229da208c04d106602ec1a18ee113be278c47088ed12d232ec7bb8a791502006c208877d0efe1ddc7d78a7d1d8a290c1ae831d133a02445398cd11621104653c861b15020d0c4ef88e11eee32ec494841114e524a64ee83430b4224a436386d31efa29f2494ca8113c2361c4ef8dbd13ba0d0c7a18719125229f46218f7d9efa29ea7a1c7c50a3212641fd84231f6924a653c861b0686277c470854b188629ec0d582f9070a204c7bf85db14ee24a47a14faf8c3620cc540876d0efa1dfc3bb8a7d1846267453985270caa3e0c7bac173167d3b867ba8ee11d893dd6106881c9dc30d0c419854b07760ee453c8a810c3620643b6877d0eee41d453e890b18462674539801319a2149c47188e510ae31e44b4846b1eea10c40d58ee099a3004c3bb8a7d0eda186c1a18cbb1eee2cf47738f8312ca36d47de846b080e10c47e786ae98471fd419186b08bfb2a14611804d106618047d7881b13be27844f18dbd11c223b46c38969150217f44f785a50ad2159402d8fb714860cdc18d82fd05f608041c28cd10f8d3ede1fd85a506a6) (ReplayFast.packedGroup 6 0x1c42888c6010ad919be5f8866f1001443e3ca90108cdf2f1c496866f0aa919d617e86750ab544360ba865699f306ac67c510b82da059c1c15109811605c406f51079f4a22bc0d75105815205ea881c65d0cbe2102064c1ab01920bf2880c239047a0ac416d506388122e2417e87e320c543fe64e803908b943f62f88d5a93b7276c17d4d098a6e01a46848d0ea1f703a4072815d02f5360629b8d80a1f31d0c3874c2b9856349a87bc409035625e287ac6c708b543ce3fb8238a1e33f4c69350efa03a06b40d2806b21db102c2018b34a1d722ac4e54b4d8a6e343c5a68caca1d305ec0ad90df0ba5439e0b88650a1cb1ea476950e38a1a175a870c16507a5437e0b0817a99eb06b467a50dd8e9a1d2c01750db83ae198c18f90d9813621223b4c02b00521da2200c43b00263304200846aa1af10f421f8b12a1ab0e8c1d2802ea1a704142eb49418a6e01a44a08558a1a30fcc23050cf8c3e3b921e1c6591a6e075c4b98b8b165e1a7c18f831b02aa0f0a866c7c517661faa865c2a103120932864c1c10d15431e4ba89a2a0af196c82b8d7ca18b131c20650c3a0ae19da73cc65f11592cce0d28b329b730e44699c7391005245e32f892c853b1cb432c87771a66206414e869d1b72347c4d2864b0f890a763bb8d3310360a7440c86590e5a245c4d289a31b7a2fc45c386771002200c268812b04f242f248bc7771a66206427d8e7910360a740ac86590e5a1f144288917218619dc5aa89d30c962002861c4fb07c218842204d338eee196439689df13ba27846de8d1f17e2361c5c38677186e34cc40088030f8e09e4268829b0256211a85fc8d7059939e63bb86590e5a42fc40c89df13c236f46c38e790ced43062cb858aa17f1ddc3968ce70eee196439689a5134626846de8bf1177a2e1c33b88011006206c13c840702560a7485ecb3d21690a763bb872d054e0a7461b897f0f8d42ee1c585e7179b0bec5e68556a17318f43d8882aa16f058c05950b589f6056458850b3863a0a9c18f44338a8210cc2bf50b183da0d4411c50af80ba0bea856c6d70032125259dc661167542ae20f8c408c5718ac62450a98f2a1ac2853c5910a22312a852c5131895428e2128d72a14314e42e0509f809e020a5b2c06910862d9417d509b830a09b41274d798efa10dc6bc4187830e06c26c5c5371b1615f247cc8f913be426a84ec72d0f89426e1b686f3103542664e589050b7d425e47d89d6a11f2f4c758508d90b21f92842c537142141ee23983f3085141b61c282f8a0d30fdc285845aa0cf347c832cc5b206935f60d58d7ca0c72f342ac50619032341c3bb8ad8a0b733146238d06a0af2d544504bf98eba2fe282ad00d1259413e4d187c4a097217c00b50498cc224b2823c0271265410e2e385bf01ea03c42f28b34a0733f845415035887640c634e87e30af140a636087faa04f1ff441d50239ff2407c43385f50e66200280fc5f7071e20127bac5271a4e3e0432a85f71ee94026486886aa00325946d88f8110cd3fe61c68fe78e6a200a7f1cc5b127a261405e8cfe9a6730dc3968d33170d3f6e49e8c5b12d233fc83489849fa735044004fb78e56200a7dac59d1f1d3ebe33281d10d3d3e262b28f7f87ea3df626c84289ebf174c7abd0870ad936b66d68a289e8710ec2334f118802119a732ce651e213cc629284d30f893c46347868b0fa21b3c58584269dfb14e42aa4ee181d60dc26d6c033150d34e62198970994b108c620c5950ac9308e02080a097ef16642b44b91853a084a4d9c6010ad109fe0c5904a818f169c4a9403380662832026c527141d00ce019838b009a031c13f905b14ea17c46ad89cb11ea2ef41b7881d181a206c0a989cb11ea0db4152836f13a2238401a886d1622233c44f90290a7a193407c819d2045264e345868f0da6109a3bfcc411ab509fe1c583bb077229d476285f11ab627444e589d5127a23845de8969041627bc7ec9075203e419c30a8621204d082e1a18ca48407310417d40c780660e2c3fe804d0a9620ec10586150c36189c310827f0efe250c10180c713a2272c47088f505f63d5c1b74943866e3fe23bfc34320c6186c830427f9d8a29e453b8f9113de42541a185db0c06356c4e888e113662e3c53d819b0d9a2e02105c54b0716082c13f905b103a277c4ee88e117e227bc6ad85a50bb6031c2b4833500b60bfc0d587fb0d9a29ea13fc38b07760ee476289ef0b4a0d4c3fd86cd0d821b6453d8a7d14e606ac32c844510e609fc4e88dbd11c219ec69c82fe888b1e2c21c8dad1891082e2a583430416416c40e89dd17e2031a105c34320c60e2c1dd83b9041629e42f084451ab51046211856a84170d0c1c585b30efe082c40c89df13ba23845f882fb1366356c02d8a7b0bb6255c6ed8a73082229da105c34320c60e2c4a187fb0b2e168453b8a73041627444ea88e118b625a417d8f771f0201747a2903f09fa25c62a085788417004c1a1841111ba23845de820a8823356c2fa801307720eec1a19047082236d481a494387161b047e78a7d17861ce43c587371e891dfe1c587f70fea1dfc17d8b8f1366016c0cd8a7b0ad2180c5c048e3977a230653e887d9c3e29fa3bfc8dd17ee1db42d98ec511c62374473885711ea2ef44eb90491892308c53e45fd9a4e35046ad454d9ab6350432744ef8bc2356a222c9d11396)))) (q (q (q (ReplayFast.packedGroup 6 0x36b290dc659243539963a08e64806720540194cf9868a33e2684c3391a11401e6059006a3fb196c8fe50a38eaa428a4a1c34312853c561f48f149e530fbc7944ed58a2a3b52677c66119dd478e32d91e2a3af1e848eb52598f4e1ada862c3e3218909fe138827ea0070adc80151ab8a16496288dc199223506460c891aaa16f015485b4c6198c200f2959c1c50d1d4ac61a980c6a55f108c2b652ad876e0c6a955d01f1e894aa65e38d0ca54f37442e852a598f61f12951c18f0d654a86293876f1a9e3a2294fc00901052fb60098bed1a553b6e3bd8edaa53b1efc41f4fdb93a23f6c4ea529b8be2370294cc38b13b54a5e034833905f54a5636a928ea5271894624484390862742583c45b160d210e6098842a5230e2c401528f8b4a4a361ad87fa8aeb15d46875133a266262290ec65924394a2e29b8dc4838f06440e35289873a204a943cee70f954a162d18568a507097c3885281887e433a45bc4090be225da0f0c1e1116e2354166527f8cbe060c33c527d801a116a45cc8b903bd49ee4968946a47b196c91e4c838f3a320a93cc78d24ef206c1539260a4eb064c0e54d33871a34ca939c3fb0ced49c66ba8804a4df26ec32c89750ced49b60058082a4d7348440f52699a96206a933c5a52051252631085370be22522932ce491001498e26a84cf0cad498632c869ea4bf186c40c525d831e071a92dc73110cd260e0eb8982a4b30fdc22e4d198c422d4c68c8ee49d1710747454e058876381292bc009021d495640e925382aa15f2928c53718d9493e2fd8804a49b17e420285549e3f3c7c199501989fe4062602c945177a3012925c9df13ba24f45f892090aa949261fd8c74a48f30fc8b44efd8bce3bf2279c4f309fe1f12922c19b170d490e25d85d0a4831afc581523f8d6e1abc11086eaa47b1c6c67d523b82e6194291cc7e916ce19ea5dbcbb71d1148de3918678a46b0e2c17d52338e6e20022f5c5eb1001399e60f8bf10726399c1805231815e164a378c5bf0de22062917c0750b5d411e823852892ef1cb44bb522d8be2370e38e8dc2a457179c40052298fee08ea913c62110a948962f88d6aa44704342eb52219bce17c44d18bf11ad5487e29384090f8a431c33b521d8be2486e2048976a4330cdc5e1521793ba48565f88e2ca42714fc78d9184a423065c0fb520f88b61aba906c3fb0d11482e07480e7009e02e2904c3fb18ea2002903c07f0ad1481624b90d10931480e230920187ee1c3a8ffc2e1148547f638d86fc9efb2c2c7be51fb948229c46d78a68a3f304fc649800b01090e6e1cc839b005d47de31088190af213f422151f585de47ce178800ea3e30f2c3d7882aa3df1b245e251ed90022014399838f10cd40c65c58945206147ae1ab8359003547a60828142a3cf006c24951e591a6278a8f1c71b1955478631b81090ba5477e2cb8564a3bb13a40a0802e9f4315147d051db920e16fc850881d09f2054402182ab20ab41545884f018b8e16fc0a8811f1e01476647082f8a3af1b148eac1eb0d61474e39b8ce0a3a33e0432786510a3a048c59f51cf9b662e948e6c16b0165472e01389970e7547263f58b671989471e29285ef2349471609e8082a3871dbc51b51c1a37e0c6c18e81d7012a27ea8dfcb4f156525c62438c9287c30f844b850ef828204d41c143c3866e0f0a71fd0ef19fd0f965f8892d1002398c1f285f50be238fa6d3c4e7085136763b78d9c997f198421d8cbf1b4d46f63148818a377196c8dcd12b0fd146de2d18082a36b168c07051b389b212f288dc285223546c614582daa35f04cc08751ad84ce0a528d5c28304c146a619d8bdca34b18843274b338816100c59951a38cb2468c0cf8fed2349469e2bf84fb0af9067e5c38937033d46967c38b11041e09dc59e4fed83aa3fb434f51a38352067e0cf8b34a343069417e4bd180d22f423bfc77f171d467e3d59112a0c71b1461a4bd188122f44831519d8876466e29f91998c2e15e28cbc6370b1d46560ea83c0a32720546d6462d8c5a31228c8cc5b2015461e29f9186a31f1e0440d518d8a320b143f0518b87fe197433d51898a32124a8c3c6290af94616314881ca30714fc30b857ca30317c468650b18d9242c28bfc537125945f62e8917b8a2a1c3a8bcc7ad0c7220aa8bbc14b029a20728bac2b305b545ce3e8882aa2e314f4496516f812a26128b6c8ed063945ae2f38804a2d314e42f38556a2cf1fdc06f51658f2e20fa8b1c6c50d61458645981b0a2bf097438b515d85820f6a8adc09d063940f60d3903ca2b305c407051578ee2206a8aac15d0171454e36487faa2a31c64381514f8c2e343a829c61f20a5032603480c8a29b06ac675514b8876392a831c1ab20c545263268b10a28f1dc45ba514583ee1ada8a1c78710e545061df831d02ae207289fc73712b644f626888009fcf0e447f3513b877e024418e51398fda23fe688857e872f0e5c42788fea26f17e44004cb3867632ca89ac3e3094d44ce479831ea05b188c8165131813a15f21cac84f11fe0e52897c63b0ba12e8e5af8ba2a25b1fac895c8ab137144a60eb833f224f30043f551258ede448e3308be69cb30eec72c51218256049c67f511f8b3a163a88ec4031625446e1bb82609c5705c47154d798c5a35e288cc6171a4d445e1c589cca1c7438c2e95115877a397440d511384ba) (ReplayFast.packedGroup 6 0x2ac455b8cc5156950e654e8ab7245a2ad2a1bca4514a629446f38a4ea8673a7ca19543591d626ec3f48a5514021edc55c543397e250c6400942f8be229d2a16ca3b144a28e451b8a3315f24722a15c2e3210d50a613e8b3ea84f00bc2598ed6a84b058c02a80b8a8471c6ca10c65b2185248621d853708ce24843f2541f81d2391400f4ba397464982a0ec6cf1885506e1d983b5162150660ea87850d3d4b0e33092c2a5972e2480e855b259615522bac94711d615d2a0bd0e31ba2175aa0ac56d00b62e4aa09cd0d0aaa14e455752fd836a4bf2a08c5271bfd503e02d80e8a81b079c9e3540b8d5e1adc35f81f6a81301a45125407815a164aa02c7a71861500e35f9401836e2dfa9ffc2e705ca3f1a924cd8718f21f149248466a7fb166490353fb8b324fd403f856909ca37c486a93f9837a0c529fbc58b0b1e1164054803ca7eb01fc9aa53f38d7e1ac2793c0f11e4d4ec622893b0a7e30af40fb53ef8756124a9f6ceed1b654f2e40781429f931af499641f383e63bae31e88231dd60bb40fa82eb279507ce17681f310564f3c7e441f3879e0f4441281f31fe6003c9ea833186621ada9f5c38b2522425c1b753e98bba32b29f3c38b1c9d4c5e2ca9316a7cb20bc56d53e3879e4f861e8803ca7bf15ac7478082a7bb3bb49edc1e906654f66365844b16054f5e1a793d2a79b48c431f93cca7ab00f422993aaa6bb1ec49ae53d387a24f460538332a2c71e748b1500780d2296c8038a84a79f02c49d753cda46218f401e53cba78a003a9e4c34f003e03829e3c6bf0d653e4e7c989baa78b115c35b53c39b6616542838ea496db14540b68b6ca7831eac3d4803ca77f1e7c3d0803ca77b22cc43553bb89764cc20f9c1f3007a1ec473e53b9827e02129dbc7a50f4600f29dac23b04720a2416d53b38f5a20aa60cc34900261fc460c80c4a7631b2c35a53af8f621ecc01e53ad803e039a9d5ceed0b254ea600f85a901c94e9e097817aa74b0f2441553a38f364e8616a87e0a73f065c0c98236a73b0b9c9cdc2e5001d0e5e5a68d2b1a1217c42f985ef035a0e5a9ccc5371b9d450e3c4914291ff14dc47f87e8a72f179c2e253958fbe1f5c14a53938a7217743f753919bb6477c09e84e7005d4e3e2e985d1020a12cc017538d86a60d4400d538b8dbe16841a887faa71327bc1a0c34114854e1e1e79320a70b06dc34648558f02215467153838e961aec7a686b1264e065438b4f4f8d623d3c359538184b600f29bfc64310554df6330912ca6f71adc35886bd08b54de635e8c60a6ef204c9bac3a126e70e7c017537189422cfa9b7c65b199e1c8c5b7536d86fe4cba9b5c7990f3600f29b4c79900794d9e03a9284a6cb09f41ca53638a6e44b29b0c53b0a7a2c529afc1ad170e09f417c535d889e1ad29adcac9230a2bd268dc34f1a354d663a18712a6af180c2ff802ea6ab16642b5535380fe4d4609d8568a46f196c91b534f851e072a9a6c6390c7600f29a5c72324354d266f88766a68f2cbc18f534585260a4418a53438d8e124c24785a700354d065918710a67f162c2c9859d016537fe38e8d6b1bfe1f1299ec50f267717645d885d11fdb04d496a48fd809e02ca473c33703ae19640d5867b12e625f45c58b2f10b6239c93086a106360c7c7f6820f05f20bf427e815504ea049c43988fca6731acc3579337857e07da40fc81f266b3484930526b8eee49ac61b53338bfe175a998c7150e1e0aec130532f85720982996c42320821a243468e8f09d20a44017532b96be27843bb8ce8a65318846bd4d9988763a246cc8580a64f142c1fb84bca64b003425b826290e31b2435840ef967a211403080ef10e12e763658b9ca6470bbc00753218f6620aa96ac16325a94c7e0b69318a63b1ae4358531b8d7a1ac298cc1650ba54c5e226858aa62b1e0451b5313868228922d6c0190b594c4629b912aa61f02b4007530d93a224f468650478be21884613853713be27744f1893d18b62fc44b48d0d19fe15e44008805234a102c093843f0e72411a115c22b00354c2e38685d8a6130edc19053078fc63712051c0a3001d35266a48800a60b36b45135303853a28e2980c5370a7228bc31a8a30a5ff166c8d552fd83ce08e297dc1f50d614be649689dd10414bde6a48dc8a5eb219c463824ca5e71e0462c52f1977a241440e88190b7e0aac27c8c9e9d6b196c75a52ef89b612fa976c6170c9d4bae53e92e9950229ec53a8a7725cf19642f8872d25cb14dc971d0eb10014b865358a651416299c1e18a40a5bf29940d58a0a9d333a6450452dd82d20f4a96dc5d90ba204d408752d98052184a96bc72d15014b5602a810ea5a7200454092d18e5a29ea6c1c4091b054b3e51c8a2d146a368c51552cd8cb219da8e1ca39238628d2965c53b034a2cda964c6231f0d4b1e26b85d90ba204d4270861289af140c26b8530a58b0eac2ec85d1026a139430952c3a03634f2960c17b02fa04dc00c80e4875f04f41d74f118a6e10ec20485271e2232a295fc2b304754af615f803ca57702c42c752b99c9a2002792c7e31e493c4e29b8f1287871cb41e152b785ea4ad285dc1ff232503261a180c8a00f14e485d4b65868e2d92019c2f500653ade35d900699eb1bb475b47b786722d4a3dac72719e9183e3da803b0f6d1836306802b0c1d3cb629f8f2ca08714e482152b583fe)) (q (ReplayFast.packedGroup 6 0x2b749108aeaaa6b54c441c4f3988763ce2a99ca690e3a29aaa98c8272a3954be5528a9d148e2a2455189f31b322a9aa96d221150154aea4d8a611a1e27b2a94ca7f14ee29cc53e8e89150152ee01c8dd12975549e3309362aa4b28e451a8a2b146e488451655239b5a29c2a90ca7f231e29f2a8fc03b07a554765e085d30ba20164a8c54818c2a520241bc8372a370df4a0b548187f65202a8cc3f5001d20de98f88371026505ca8bc1331b51431e57a90c715dd4b7e96f8a26aa2b54442ea5315a62a28d2a89ca59067628faa88d4ef0ad1543ea878568a90351f440e89df1b7a304ca40550fa9de505aa5fcf7f0ba120de41b94bf107554362399506aa1729fca84c78114f952fe98f883707b254241d8861507f620e43608a8514f652fca3f550980764a9aa83c3f308b554164e094d2906f209c41b5503951e29345678acd156236644fc4837906e505c0b294ef0ba213641fa94af085154060e48294a9ff1b248a254fd93ba2072a7dc7e916cf2d9c67a54f983ae2cea41bc83729ef0eac1be85d6a9eb2bec5414837906e0eaca5d83d907562c7c01e54f39b5a297aa78cad7155a2ba454d8af515de196c45b54ed8c2a51f440e89df13ba304c5f887e915522b4c5728cdb15e1273e8d78812906f00dc1d585d7106e174441389cf090e00eca5386490b224b540998812906f0eac2eb85d129da20daa77c05129695116a418ad2906f0eac2eb85d1104e00dc4e7861507620fec41b86c71ba65112916caa915e22ae429b922ca9db00dc4e786d9104e20e205ac055016a52d40744cc395aa2b9c6618aec9d3f3a7c40154eb9b5a296a75cceb915e9273e215842f0016273aa74c48309be10baa72d23929a1538e543861518f952f6015802d0759529e23983f308552f061778bc0a88b529c56a8af515ce2bb440e871b2889529e74f8a87103a277c74ecdbd0cee29ea5e0d4a7297a4c7c01e82b90582538c34284230e2253946e894170ba23a74075813310261fcc5e054c595322b9c56f8abb15da280c6cc8a56978330a401e82b905820034a738edd05d60b9438882b30762209c5e086489b3302546cc4bc18c2a1664a62801d0da208cc19a94e915e22bd456f8bc115d953a6a748aeb15ba2a5c5368af315ca2954293871d0f023542a74c7e9137626e447b8bbd103a29c46298a3ea9cf161422d54e3a98e538aa72c00929c9538e01b94bd0012538c24394e58ad252d4a0b54e3806e003400484290056043ca0b54d99d3e536456a4c1d80263072a70c80314ca0e2c51954df879653761e6803ca97b0bbca5e54db8c2a374ca6094d1103a277c6de86771d3e5366573871b15d9535e54194d5a7121faaa69c7e91505534650b8acd159e29348c794c39a4236baa60ca2315ea2b845748aef14b23ae40eb897317162ceaa5ed4a7297a122c24383fb29821af436b86d30d9e530c6e894c7007a05b4a6393190079533e6d6948314d9533640e881b28c61ddca3254cb93ce2cc44f554c994da297c5b289eca98f0b0415c8710a9870ec474e85d10c2a2db438782e505d6175c0758133025e204ca6194c5a98a20744ef8c132906287c85d8a6ca98b288c5798a3f068a288c5708af316622962a61c16d076218d41af920b225228a4a4e9435293623dc62954c1801a10b41d5802b1d3952fe4b98bbd103a2a1aa5ec00d084e00ac26c8e9d9d3a52ee0b681650ba93a760048e9ca97352cca5bcdad14e22994533829d14d552d6098810ea8b71b3436a8dad14ba29c45308a6714d2516c53554ab946a28bc51f8a39265652aaa59cdad14dd52c66d68a6ca95f121c2b454ad95aa2bb46628ae6997f149c65f497f9d1225fc6f354ab946a28bc51b8e89145552a60cb86b6a94f0bbc01d803905d60f4aa52c0e501ce04dc04454a38cc21a7a659c537157229246598a2ea9432a9c29b8ab6a93b48b4a1c87e913762f1c496949d287a527e5528661154544a65788aed15ce288452b8adf0ede1984894543d8be250f2a4ecaa71472230c4ff549b94c214dc52f5499890e525e239858aa92b198453f54938cee2004a48c5f11541523e5118ae915ea2b5c55e8ae114b2281467a81d7012a0cf49a38972a91b36f468f94892917374ca435489959e2ac45668a8f087633baa43c67b19ea521651b81ab1435520e77c87eaa9031fa45728ad31d6a2bc2a3fccf514fd51f65798af50fd22d9c75c547b90362b3c3c08acca8f31fa456e5477a4722b5aa3acadd14322b340d59238a8e7075c42a545d9532517457650619ba63a7c97990c720c2277c6de8d1f0cee2b3ca38cab1159a3a2454750c795362ba45708eb9218e379a979ce9f15de2b6c5718ad1156e5154979546f95aa2b7c5108a5711ce28f2a36c1d7103d51ae57a8621157551a6a32829d28cf188455854658c422acaa31caef0c422adaa30c2dd0529517e21d8ab4a8bb2bd455d8ae715be516e9958e88a8b32bbc56d885515c53b3676689fca8af10ec539545595b610ec54a4dd39ba62b3c3308acca8a72bd4573885515bd48b65758ae5245a2aa2a28c5f118d9513e310943aa88f2bbc55b8621288d513638d9448a8972b8c50e8ad115d628e4a24c65b19f1511e5778ae315a2196c40e9445988e19daa21c97316aa2ef44e087e915ca455c57954418cb648e2a1fcaed15ea2b9c82d8ad4a87b31b46e18ae4a877) (ReplayFast.packedGroup 6 0x25bc1ee816902be4e7484b86d11069425e00f8dad299e03845058a7114ba27044dc89ed18f22ef40098469186610c42c88a609053324c367883c846350d474c94c70d0a20dc27285db1052525c11886cd0daa264c3009357273a0ec41d482dd052a08fc5148a5b150a563484b48298b9220a4387556b94da356c51d4e7f862a0b9c0424231906e50d4a4b8e7f1d32531c2ed956b0846158c2ae86012ae225bcacc83b107a64b74abc815f01c208c40715599a86a531c41b85db0762007cabc835f25ba0392ab8c837286a525c9ce556b9cfe3a6441b8c930d7a1b5c9ce85db12de0ec41fd8a75299655aca418a82aa9f0cfc5984e7fa86a531c41b949728b615749ab858f02d2015c73f800ea92f002c25d954ea8b7324c4b89496a86b3a6441b943528b6105cacc95710daa1b3430a85db07620f541709523103a278c4b4959eab432a246938aa6ab3f2a04acdcdad1a4e2972ab8d599286a05b4ab88e99286a05b441b86850c6600f415c82b32b362d1c4088294ab3b56745798a9715d630ac40e559d8fd226e45de881d153626f4577559bab3220e2acbc16d0c6630a401e82c10d6d560e5458ab51566488455b556b937626e45e38b2f1a1a46faa2dd43502da20dc74c959708461574acc959b0d7655ac324945b05c2560aab5c63308ba55aaacdd599106e562cacb5599904e50d2a99d5932a662002acbd435106e3a6434284e51926264c36788271079565631a922d293a1fa44dd8bc717e24e74ac9957f9556343455d5435906e55fca1a55939ab628e46b58a36ab232aa45728ab915ba14dc68686612119561e55592511575560e01c9586aaeb298404a89ecaabb2b9c54c8abb15be3a245765435906e3a64a1a896f0d0a4d5c30086032aee0f4c01d82b90566374414a85d907520b9c08754359d321a1441b8c9312e2122c23986cf28695326a5894a79b5a527652f949b18d950d627289930b1652745a3860712de50d4abb83d329de00ecaba5435aaee0ec40bd83d300760ae41598dd1052a17641c290d501d64b5451480e129920dbc47b943497af2f5c686549d89ca264c41f4e17904a145a659c00901720b94070949d293652846598e169d33529c41b8e990b92546c0b683d902da556e31c803c9d3320dcaad955d0c023a64ac1883a9cff095c73f803cab07180436c88389d3320dca53955b2aba105424184e520f63a64ac1958f0dbe1b1c41293570c02176c1d88deb001e0b9c388823f150a28a4970838b212f356c84b836cab1f180441f5579950a296cac688052af22fc4a1a8a3aab1b0e2c514558387a20f3cac187ad0079560e4d4803caadf19644bb4e99906e529caad84830916121cab784e520f60fec3cb8b0b085a158c3009357135237ac41886c30dba0ec49f194c707a64b740af80e1001e0b9ca658e992b05532e77d8a829d3329f453d8a830cb21fac91c94cb137626e496f8c1f165e3a645a991beab07295c56f8af116622882ab9c8ed18261fac50f8add169e2952ab7d4a7106e55bc0b685c90c66546c01e556f906e139483d956f090e162aab7c4e5085e3dfc301855d2b09529eac1957302da55c441b84e520f6529c2ae85912b0655baa1fd4d9287e20044e889cb1b7a2ef440e8eb8ab17180441c555b89ca3dfcaad8428ab1307b435b544f8db220eaa21d443289d561e01d83dcab0b163496a85d8ab07209cab94e9da9b2200474e89d09903320475955818d6e374aab9c8372ae655fe00583f52a9d55ceabb95732af953dea6c94f6aafb25bc1e9557baa0a2d5467a55798fd226ec5f88805150955de01c81652aeb37442ec5573906e529c301803b006e3744ab6cda90bb1529e41b84e50756529c645842f0016121c5e0956d0bb155c6324803b07b155be19683d4aadb209c0b683d902da00ec324956b87aa0cb42c85569a1aa0bcaab3caa12acb4944569556392f62d5442c89c10fd22aa46868ab8aabb0eac645955b8016553e5e085d8a8f7374ca3d551d95562aec9288af0a8f720044e889cb1b7a2ef475c867728f553de4ba8bf11002330a5e0c13502ca043a41bcbc1106e556ca7b94c72a3a107498f955d2a9e003aaaec37d0ba5547641b94f7298e556c5e0951d02da553caae8417001d5576a8e816d2ab620dca6395352ac553dea7b931f2ab65474ab2954f106e2f04aab8f7f16da5572ab2d4c7106d53dea7b955aaac75574ab0c5150079557e36c86c70f795576389837f0bad556e41b94c717825474aacc16d1daa00f2738d3191ce200f2aa9d5352aa6109aaabc415001d3df67be870eaaab17442e98f7f29de52baaa9c02d2661546e160870e906f546c41b55519a42463aaa7c03d0a1a488aaa6cb572a321742a28c53728a14f9e5368ae515e22bac9f38a3a9e732a4c50d8ad9156a3ce44fe554ba31e299c1c588f9252155265738a5715be36bc5105547900a17c45528e4f154d55165748af5155a2a6c577922115c1550e2c9858b0b3e42daa98ca712a622bd2a9bcaa915ca54dc5785541862a53bc2eb51fb94ce47ec505553f8a6a145aa9dd53b14dd54d626c83f5084d54c65748aef27ce28fa8dfca49237e284aa5dd08d1a1920dea5d953107aa0f6401d8dd1106e204c2eb813305da043a41bd531106e54d4a9ec6cd107554ee0198a3caa732ba454d8aef157a2b8421d85370cc21dbc6cd5537952e))) (q (q (ReplayFast.packedGroup 6 0x26ccaaa90d5027a20f41d38823050a4d02af8ce992c394e06b0c94471d32120c1188e6f270257dc3759555090e11ccaf895f30c91587621683ab2c3700ac6d485d6ac335864241883cac33511c74c95af0c7237442eb95171025585e38782bb0e29585619d834713d5584e5338eb1149d58469ab960f8b9200f4b06c7af1de5582e5268a3306760beab04cabb155628f44618a02ac0f05ec8da5605806e1ef2b01ca6b1ab628e2b00c7af2bff095438855fd8212003aafdc72d252157e65af9504abef1b2c73793811efe10a4a87870f26661eac0b3803cabe757cc71255f585ce003aaf9ce6f0c76208c92c8711056e00f2af8ce6f0b1618dc01e93c10e221adc12a9002a70339bc645842d075600b438a836b27024cc2a70c677161a4a42a56d4d90fd226ec4ba8bf1295a19dca7055ef8f6607ac35b55ed9056579c2e8543da9b20fec916943b0fd226ec4ba94ad292219dc75987e315c650f455255eb94fa29ec54295e9853a2a02ad5d5ab282e56fc2b455e78a1e3742a23c483107d385ead594170ad218eca77448389063a6470b94470056579626c95e18bae0dac6d44e179c2e26a42418e99105e204c3e895e1083e578e86a94eaabc30eac3875573aae6277aaefc38b06e15776027800eabb70edc59855d9a7021c42aebc2570e29575607f81092b99120e2418838aba73bec6cb55d1950e573e6748a76ab9b57340174f7d8ba256fc2eb49a99efe1b9c3ca870e8907385c7be84e520f610a424189a90f2e322c9ab95cf0c761724779803cab9f08c48b955cd9bd6003a7becf7d090e385c3cb8eab0e220eac0cc85692b97014c00755c9ab8a15a2ae3c077001d571603c800e9efb385c3cb8f7cab872aec56f8ca9153156f60ed8841200156e67bf8eaaa9170edc5234e17a9163a64ad795b90d86385c54395bd15055706a0b89b32b7f059ca7755bd8c2a238e3f488e3137156ee21e8578ab73522c74c95af1efe10a42eb802b2b6f016475d55b594de0edc52b515581d20b9c8aa80e49d732b5c5748af51d722c346e455b394de2b7c5738a572b631e0458e55af8ba256ac1d555ad83f60994161559d94ca29a496f865b0cf5543e7bf842909ca1742a45ce17107151160d58a3c9c2f20bc70b4e998c02322a70bce99090e25bc239945b0dba08c470b91730c762a141fd959d2a1e176c1ed89d11b7a304c9ce948b288956761fd959cab571744aaa959f80723742aceca7f2af655865698aa1156252449284e999efe10a4215802b09ca4ccc8978da89c2f1b0c3ce8f7f085210ac415802b266618ec6d44837999e29ea1edca7b0737372453f4231906e13941188e172b3e0fd4ab095771d321a1420b841d0d9a1aec17494e52b3a0e6c1ed55a9ab521ddc3b88ad8ab532b6c3c08ae28737559c1cd839f1d0556762ed83b1168e00bc08285d92a8a185440e959993c6556e4b494db950251ee6938a729d3308c4acf95612aee0fd441b947b0c023a64a72883a9d3308c470b959f106e51ec17493572ac255dc41883db0db60acc74c547b8462567cab0957707ea385c41b84e507f610bc36c86df0d8e5394a6d85db07620ba4aad94c129b2374ca3d94f713025522aadc2e9073e0f6ca3e9566a9b70ec45a3802f020a176417494daa9cb51dcad34ff79fee430274cce9928fb0b8cacc53698d9a1b642144e17846220dc272959f07ea0fccab0957726d21a1420b947d168e0e7cab3803d29ca14d441e94771c2d5396acf82312ac255dc9b48685106e51f45a3839f2ace20bca72547dab3e4da420e841704625584abb83f5106e1394a3e955aaacf0ae41598294aacb29fc38e8a80aab7176c1d88613020a176430a94772b3951f69b4883709ca08c4acf83f507e65584abb841d10720f2ca3e803d0a0e50fe2ec81350c254da6118959f2ac255dc1f983f5106e13942ed83b107f64da4ab3855d0c021054a6c85350dc2556cab2943eaac30fd438a94c716160dfc2ec816d2ac1559ea7493692b3e0fcc1fa82312aee20f41e5803d0c72385aa1dd56328762a845538cc5154950eeab1943b2ace49445728cc515d55596acb858aaab70f2c01e86390f62145aa40caa12aca2ac2a3bc3cb2ab54da6acf83f5046220dc9b493572b46567c9b488370c020fcc1fa8231076251dca4095a786fa1762ad2ca4d067628caa3bc7dd28f94da6acf83f5046220dc9b48b4728ee568e12c8714a8ef4da41188837168e139421786dd0d8653a4acf83f307ea0fecabb839f28fa51dca72c2e907b551de1d882b905660f1414a819b1506374ca729476a6d34da496254ed8a2e00f29b4c2312b3e0fd41f994e928fa0fec0b694ed298e4da458554ed876253b2a3ec3cb079a00f431c87a30a2d511e36886dd0851510e3108ab4a87f50fca3e9443288d55de0b69576ab3f47d4118559985de07224d4c6390f5a26a2abcc10d001d55c61e582dd1d31556612c94cf8f2e1c42a2dc6350b1550d69288a76a297294438e8a529d330dec1ba8294905318d4a2d43dd94fa286c5988a50846320dc2728e990d0a50d4a638231299e25c441486bb0daa1b4c4c9801f0ac625bc1ee816902be0f5c9ce80e11b5a29045058a71144e29745338a6113da075c310914aa99f0034aac9496a12f172438785150f7925c62ae8970905308c4a1a8e99298e20dc1d883fb1052108c2b1855d0c02) (ReplayFast.packedGroup 6 0x225629b95828857120cb2e88950d761b1c7bf842908561394a70565d905a120a970d2e1144d55be0d5877ea9c33df43f98568912b2a142418c8b112a20c4ab783fb14b629f45408a2914f6196439694e0aca32c3433b556faade3dfc214802b09ca5782ab7ca8507f659442ed8a7d150255bc53d5651890e15a4a30c2e52b89366652e8a671b3229aa4b8ca9329f2283a44ac48319161b4c36a86cd0d0a08c49ce83a9112a25c4301856326ae51845409651075225bc00f965f05e6016402b85d90c2a18ec31c90df007a0384b00965cacbf007c00481992bae0a5416e8037056a02e40bd882b01c21854b2e54618b9220acaf387af0e1a518244ac48319161b3436a8231273a1b4c1fd87f31129366653089ed14823664534565d94fa290c5398a7713de366453f4895aca215a452d8a85150229f4ac6805b12de28a453b8a0d14e6290c21d8527066e225417d4c8bacb2322c21683ab2bc5596e29b8978acb3120c3698c932a6a1a144c995e380565782897ca5d14de299c52f8a6b225e2982a95c82915455276a958aba9ab350bc54248658be22bb2414c5f115bd120e24188651ab2180464986cf107a21946ac860107f620a454186012bc5356643284830d0a527436786d11926158c54185db1ab1595e4dd965397e25952a4ec83515062194241949d0ac6176c342883f0da2356654287e913762fc46ac96532cab57e4402565385c20c54b0fc2e72c3d5946a2d8e130a2611726c2cadf15762bb46c28a98aad7591caae549d8bb60fec414949d15e22aa455c8d0d127a27449ce956aa93b176ca4e87e92b0e26ec5e38bf11ab64e74b144feb9fd62742b26ca851aea591eab28800abc7176ca1ad43514e9219624188652bc658c635c883cabc72a0c43295e3090658c440996472c9a1094a0b90d502664b5441e86d11df6548c6d687eb14d2297453389c10f0219845af8d9719de308430a84310b262982b26d6472a6a5932b27ca770a6e29d2b26c5d706d6545aaf1d5e309061ae4432883cac9737ec52d55e389062194b1895e30da220f2b24cfd11031578e40996470dd23aac26c95e2ac8f1b5c21095e2ab67552469095b2ac732c74b1c8818ac2729b45728a1f15ba29543c08daf1a422c72ab9d64714ce293c50c9613076e0cfcab95647a8be35163c08d44a8bf29a450d945f14a159165738ab523022a92b1ac51108b92ea65d48fbc9d7f3afcb1a8a68ac8729a46718a66ac8329ac0198a38ac7f29a40198a36ac7b0154007563b94de17c452f56398c422922b1bc1630b253ff67fe8aacac6b341c535563190ca20e2b17c12f1b51576e03e8568a2fb12e48be545f867e576a8bdc4b922f54a9e3108a609fa33f445404cb394ea2a148c08a7690cb32cc4098865254e545c57c4bbbac36150453b4b6595b22a4c7b6945f08cd2be62e985d70c723742432c4831966204c1c2882f0d0a08c41fd85b316422be431d863510465434aec870f0e2257cc26c823f12060a1486a802f2006003c08b813d027200fc176805716ca109c374854b03fe58bc05d8a81150653d43f889c118f221940378b932c6228ba432c9c118f226ec47b888311122264432801517760dc4b19c36d2c5b054407c4b65890e122c2118b6495f32c8437684831966204c1c2882f0cda08c41fd85d31c4a1744075813309b24b5401790d504d2580401e815b0212003c0c0896f2c5a1ba422e81ff17622a0ca7a8a810fe229dc4e08c7915f229746c28a6695f326ec4e08c1f11ee31e476f8af92c620be40d888af118e42bab18ca2b1b0a28d2b17c01d06c208cab16c4870916108c71b8b659452038453a8a8316ca27bab15cab31a1e27ea13bc7c904ee1f12857c37106de0a8c127503fa302297c1c5901f14be2a8c4f98a111ab64a4421e8349215e135481f512f8a4e10ec8c08bc908cd32ce659912f107d58a6517918114594a9e31d8039254d44be31d8039225e174c26c8dd10f2e5752b13c03d02065896b00802eabf3563452d502f9e862b9454b8add15722bacafc8e889e871fa44e08b5f2a5132ce659883e97772eec52e4edf948a29242938f42996740bc241879719662c84aec84230da21a1411891731c2618544b7800f007e0b9c01e9601150a3b7c08b8a83290626ec4dc8bf1183e251453b8a5b2c473becac689cd100a13545148a0d14e634e481f502f907e120c6598423282e53bc2b482312bda18d481785aeac430d7c06f502f8da2007ca778da900b204bc817942501be587e9cd835eac3b10ec666561b86de0dc41d983b504962c4ab0cca451952293a7a1ca451e86293aacac43b0cc2373aaa9caa3153a32a45445117955217c4ac84d559546291c6aa8a109967120c6598b21222e20faa95c5f1153944a6b0b803ca22f1b3c3cb95d92aa532ce241961b2c3208c41fd961d245a1fa44dc89452bda185431c8dd10bae3df46d48059005604bc213848709161b5c9ce9595001e0baca1291291df2038465985f12a56445c516561b8d7a586ab0ec4830d9e586ea9a961b084d586631a85d1293254d2a23c93b025231b29c0c03d1dba003a241c483107a511c74c938106d60eac7bf84871366016c01c8dd10966204c1c2848b21aa18ec2e9815b02c6421c51480e7066a57de5c98a82abe326e4a6a552baa5629029c0d619288e3a6424193810dc2121caf88813083e)) (q (ReplayFast.packedGroup 6 0xba4b0454c18be2291aa1ecae715322aaca1e8ad49b7f2b3ca488dbea9271b248304f5985d20fcc00683fb29fe3d64aa286d329813d661fd968513be27744f18dbd1a3e2fc44b495491eb253646e994929eb30fec20b897115b63d6455188291a4d5826a7f9060a8432b8ca50942115a157ae30a82e312b65a84543495ba9b2277c6de8a7b12b63acc51b55e3abd65302661c3f307f6107420a8419005e567436482d10c1e5a3c1c28cc2ab3b094c372837928fa0a5415a82b10d6d256e759895b14352d9e4e788332cfa0fd4b0489cf0db21b345b395e3085d52364608dad13be36f4ace4b67939e1fcc5b34c47950e431c170948c96cf273cb3e83f52252582436086cd0c2a0fec70b8a87118229fc6238b66a91b2a1ca468a84ac13273c41989cf0d9a5824b3e83f522521b0436d83fb05d20d9c53a82e314f6374ca37948716aa17c44e9839aac1359f41fa85d7020a106401789cf05d20dac41891290db61b341f983fb2c52582454356299fee0b4c129837928fa0a52b04c3670d821b6c36c86cd0c2a0b8cabdd46f291b52344ef88c0a07f196c57349cfacfa0fd44e785d096cf29ec75a8a84939f59f41fa800b16ce40fc2eb836b139d55ce46089df18263f841709572a9a755ec4dc94d2aaf72ef44a288c115362af45708ffd195140fe41f88390c7259f41fa836b007a18d4006912916ce002c2eb8ebb005209940978231207e445aa82d57b14fd445e1fd911715e22b9456987232a0a2d54759511787f61fa44dd8975150a29ecb3994d0a07f1e9400683fb082e107435c86d10b52007c3ef82c3039a07ec19782e10646039c5e4903f222e2bc281fc7e9137627045e38bf1183e2d7cb04965514fa58a4a4e8661207e1a82b49c2d110465a3ab36c71b287b196c3b8921e96cf59f41fa85d716ce0de44095373902610649b95439aa12365a5b3d67d07ea44a42eb810506d60fcc41c86390c6a00f4a1c8b67287a10543709441abde1baa5b3d67d07ea175c0829129107218d41b58639007a50e41f9800b04620fec3d290df16ce1b0c36286b7039a0adc0fa94252d2616a400f82e301120384a658a830fd25104b3656938d8a0fd42eb8105083200bc1bc9668a8831fa44dd89b912ea2cbca208ab1149a27e404a831eacd351f49ca4b67a87218541fd8dd32d4e59a40cd96a508262d9c5788abb15561fa429b89b9128a570a5b3d56116ce2b9456e8a972d262aa25b3c7e916ce5a5ab52c02f04a65a92b53d4390f4a105420c86e7005e0b441bc968ea8730fcc1fd8685082e107420d802f04a65a9ca1c87b306f21adcb54c2b1052950e691687e913762f1cb228bf128721ba4aae94a105a2393c1c28294ad4f094c34296a585a60de414a56a3977a5a8653f8d0715015a7e553886524a22adab4ec2b70d6d5a6e8b789eead3307a4161569795262cb45528ad9156a5a5629b8ca8ad271c8c90e5691946628f4b358a36ad1f094ca288294ad1b290cb45c33f141945f601e81f72cf144a61b5917d22515a1e51c8ab7154e21945298b4d13fd36265748f6d15c656a46c48818a9132ac45688ad72656522274fcad915d22a4c55a8ae32b524cac6104cc39ba65a1cad4881913be27746de8bf11d3e330a5ecc2ef2a9925f64be833717b1557e3de955f0d763dfab44c3810e29574e3cb882aa8eb1e0453f531583ca0b0a91ccdd32ba629ec98a923928ea06ac3c08a1aad0f2b5c574966b15e95a16ad48818ad070414017567d89060bbcb3e49a98d861b144d45681873e204ab3fd223001d59f68f98482a88b488c9915441a8823acc3919444acf72b945678a37143629440d591a893b3341c3b889d8acf3144428a86b6accf07c401e5329821a4c8a473cad7144628fc4738a589e732a4c9948ae297933ce45e4964496df1c745b78e4eaabb3614627955caa5b1b4c366866d1f4629cca968a74aa6f527c3308adb2cce2b7aa28c21b05855116a228a2090cb21945535439aa6e1fa44dd89c1178e31e4b228d85287251445518aa7176e2a22a81d50315a159de31a8838aceb29ecb39c72314fd59c66e994d914f619dc5aa89d31d3e2a12b37c5f1154959b64dd8bc72c8959ae67a8b0d199d59a6ab0867b2472558c55485f115e15586ab08ad4accf20a46e155e5821600f2adac797284d3a6638796170f79322e59d8a7c89070fec241842b21d2322c3fe8e99102656d46f684290dbe1b1c4b78a291b5a29945058a6711ce2902adacc8b21d23a6440983a52bca4352a68ceb314fd51a63108a769917120c64590e9085656d436d946929d5191601d8644a8d31b649b486db09ca00b47bf94bd2cb215843fc8ea0a18f5344ae88a7f1d8e1e04a325061a18e5174979946920c159667be8568ab6b10ac41d55b3853a2992a68d5b313be36f468f91fb14fe33d4a6854e193be3b1aa68ca4d076e5342874c42b090619b436a86d3003e5384b2c8601102610943f987f521aa15a4b2f813d00a600bc874800f0106039c1758deb01162a1c3b68a5b1bf6277c4768a4326123e8c5b2c1d7141925c66da8d1f16ca33bc671897128aa2ada4b8cd1f1b6a3b7c4b881d70876284aa9cd539155934965378adf15da288451e8a572b6a075c3bb8b1d066e3492b32c9dd2cc72fc4b235661940e34a4512565f9efa505c6e8965d807253baa9ec33d1a315386241842b2a79) (ReplayFast.packedGroup 6 0x54626c4c6bb0d8e10ba623c6cd0db210ba5e4c2850e2922568bd84130b96172430a823107f6311c44a86350c6618dc6c486d30dbe1b1c01e8e99179253ac1708a871eb2374cad48a7b14fa5a844ef8dbd1a3e19dc930871b1436075c5284bc997922da45a34bc98bb62f226c4cd89112a18dc319863522f6311c20985cb0b92185427285db046210bc35d86d5007a3a646e18b4716d2425c17095232d0a278c4b4959b2c81425e5438f592d42278c7fbc96928f53d6650e8adb14a6075ca2c4dc38d7655142ed95992d0936262098601112a18d47fb48e7943a2bb45688a6b147227fc0d583430efd22568bd88e7105a239c31d863922f6311c20985c909ca176c1fd9097112a10bc363803d2c2e29ec6e994d90cee25ec5aa885913a6591cabf4bc994f653646e9867716aa274c1b382e305d20e6ca374895882613948bd88e7212e184c0a0813b027e18ec31c8c470b9218542ed83fb0d0a1aec36a86d31326002c006803d2c2e22547ac955d05e60c541ac952f2b06591c5e485371b112256aae801f027604fc30a85db05c60ba475187f301c22f24a979687112a370a84bc8e70c725434118917b188e104c30a85db07f6345484b86c72be6536453d94d112f62d544b489d310023ae284bcc4711ce345420993570ac6180c2ae917b0c7618e411885cb0b92176c1fd90970856105401e960d29b2374c30a94f712c62604ab589d11b7a19dc5478d2715a1425ead19097287b10548fa509785e20ba4751861507f61b9401e825307060e1486f909706b6038a84bd4d91ba65314a8196511015239e623917b082613942ed83fb1fee2d1c300967d0c8a0034a1e842f0dbe1b1c84b88e712f3099c16e94eb21aa0a540cd8dd314f629d4b2d8a7691cf374c3fe861506ce0b8c1748a7d11ce29ec53a8a770a6e3d4ca428978a87b104c7fb86450c02311c8bd86150d761b4c84b95392b5220649b4c9df23b3347ca944ff7988e20ea75cca991a4e2bb270bd4891599345620e967c988f45ec20985cb0b92185427285db04620fec36686d90db61b049b4907b085e007c005855d0c06158c9ab86011062311c31b8ff71de2585c70b8eb905c202cc86f8d149d73523475c4e1786ce0ba412982e328de0e0c1c28a7b100a59acb4889d11436294419b81ab23b1311e209917b0d9a139436c842f0c021b6c360861507f6385c62386150bb60d9c17482e32af63ae28bdd17b0c6a534a91cc2bb2d3945ee209943d247245ec2ed83fb287648e42099505168e50f48bd967d07e618542ed83fb0d0a105ca6986390c7600f4a9b87b30d6e204415b96a8aa6f54dc5548ab915ba2bac6c08a96aa6f54dc9288ab7137a2a2aa9bcaa7154a2a2454e8cbf1545534e41e9239a2f654dc209943d09ca534c21786c30dba2a0c30a8a8707f648e446089df18261facb4591fea9a72a0c35c95050da245ec11884130b962d1ca698cc316d21854ab99537150d2da61cf8b68a9a754dc209943d22f659f427285db29a554de4179504a9a718541fd94d3085e1b0cac887e913722ef44608abd24a22ab2a69c615082e1ae4a695505a87a45ec20985db07f654149168635106948b691695872d3e1fa44dd8bc717e235acb22551d8f024bdaa82d67708261394a1e8613028204ec09f917b2cfa176c1fd9537085e1b0ca8e95052ac154de00583fb0d0a105c36886b90b52007ca8e95372b160b8418a8ea301c20d8aac5d5912a8335d4b2a5537803e16a430a82e305d23a8c1af80e5286a28ec5548ab914aa2d34500543da2f6104c300943d2cf954b654195258fd253c64dd949397e251c61ed8a84a87b107488b5433abde4d32a10d58b082545ee20985c922f6585c01e863b1d5620f270bc4131b7f17247554413acfa002c1fa89cf082617425b3c5a5240d273e40985d706d60de48d7441396ce59f41fa9129139e002c1fd84131b7e18d4a108e17082a1b1c6e994d914f619dc4bd88591965385e57c8ebb005610bc3f98e16a84318ec57c800b1d7604bc8d783f51efa18d400683fb0d0a105c20e94211eb30b8435d86d51eb20d4c3f9941e9eb35574897952507162f247ac96471c9e2192a10c2f30fea55026dfcb671075330e31986370079256e28a87ba882759f41fa85d7020a0dac5b386152252273c11883fb21be256c31c8635007a330c6df84130dbe1b24aae94331302374ca6c9421286227446de893d0cee51c4b2244139b7e53641f9800b07f650f4243848b08261b1c0178dd314f659c41298677070a25ec4ba82e905c651f442c89a3284a022414a80e114fa0b14b4387c70ede5912a1ed4d90dca007c3d986b70fe61fd40fa920b05c628a4a1e8a991556288456a80c9140550f6a188f5993a224f46594dbf87f6105c35d86d505d2007c171955d0fe61fd4905952f17925a1cac1871d0a6e50c46c4d53721d5330e1f9841d082a106401783792d2656724add67d07ea175c0828b670c2a44a44e782311eb2330c6c4895b0dbe1b24a7894d9150229f4a1e829d1b7d256e30a83fb12b61b1c17495e292b70feca7882e312b65a826c4c00d082e1aec36a82e90c1e55140fd838105865a8416289df1b12347ca9695489eb30fd41b5861507f600f428a86332c123d64af586df292557ae30a83f506d600f428a86332c123d641fd95ea9eb31b547ac560987e600341fd841d082a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbc0e254398da206e4a1c82f1104e0f2c1e6800f007a50fe1be84b50bb150e620985cb22e50f161188839078a1a3c8ec885d287a47d242ec6d10fa21c164a68710878b20f45438a8305de0f121eecbbd10ba51948c79442878b1b4441c82310d1e476477d894d038a0a3c40982f10e0a003c30a910b0b963b3c01e8413078a0ec4a1c83dca3b34a240e18b468e0b08c434786d10fba1f440078fe113822d7c77d943f23b23f844dc8bbd0e0947660e28289129a104c174810b23b150fe25a85170862114ca1f8ad928ca50e2a1fccef14fd50f625d83f90e1e144c74c4c6998d2206aa1ad3570ad94ca622483f8a617174c2e88105095e00ba979c5db0936174296cd357236f15b48db8564a3b307ec8d6c2c300792c6658c800e8827253420981c4a2271e6c8895117877a21ca874ce830705425e8d585928f3312e43cc870e9f6f0e447db4faba6ca201274ec3911009385e2b2856d00fe16ba623c78d10e526a643988d5059d265625a800e92f312d401e4895805a4b62382c3b12a4110b6595918e88270a3c1c1423188261394215842d0d7622546c486010d82176c11883fb0e0a38945428e9d14fe250632d8a7a8e0b10ac216841309ca362430086c1107510b62158895082613942ed823107f610b471291730e0a18044a0842f293250ea4a0c42d112a08c42158705082620443008b471c4a20acaf387b122e64c8434286bd0d7e324c16e800d094e46b2382c231112a10b48b9883e894f00f408585d8885b10ac209842d0c021394253842f0d8620f2253d631085510b6215842d222e26a441a44839b7a2592216c895082610b420e8483094e17346e144a7885a10743828482885b10ac35e8e16885725044ca882d1282265444a842b08261394253842f085a526436f8c47075617643038b47001a002c2ed83fb1f56043c01c80371d3225e27d5c8950856104c27284a7085e52644a083ab168e176c1fd95a31ba62ed653a8a770a6e52ea4cac42b094e104c272842f090e41ec2ed83fb132a516c8ec49958856129c1d5841309ca10b444a89410bb2181c005842f090e41ec2ed83fb132a56140878039176a3a64a1d4bb58856129c1d5841309ca10b444a89410bb2002c3038995021e00dc83d842f090e56145a385db1d5610bc36e842d001a0fec6e982672ac62ed486a9395033619eca404bb5a94e56424cac42b094e0eac20984e5112a25042ec8b4729d241ec118839f2b46042c4ca86e30c1e145c01e82d12d1d265621584a70756104c2728895128217640858b47073e10bca74907b0dba1f4484b9668928310ac25388952589129e4ca8bb5105a104c5da842b094e43a420b889507e6265430383f50bb24b542c984e5188e1b54005810f006e0b740068039168e1a1411883fb1d32099c14a838521aa52acab48f1f066a0d4c6d694f314c225044f64e65826a17624cace65094e43a420985db112a10ac1fa83f326762652732c83d0856104c5da84a721d23eac342800d07ea2d1c0058607112a176408780371cca1b4434285db07f6099c97982e129914bce272956927293eae20984a721d20fd45da8607112a176496a8faaa2f73b145434d15803e58825dac4a721d20fd4215889508261394a1f499587f647624b8ca1315662ad452481d72945129e2158895082613944b884a70da654d4416943e894f104c44a8dc30b9a129c20b8705912a4ca42ec44a7a2f6104c5a3839f04d225c43fe8d150d0a19b4215889509ca176c11883fb0b6654d421386e907be1764085838110560a543b682c505a200f427682e306ce2a042538a9128f2149c5da44a795061fa44dd89c1178e21d46c38b5f0f8e1f24267922d18da156c3f1869f094e01ac51444a790de009c46789951256432c39f84a70e0948b62938a88a2f725c468a842b112a104c272823107f645ec243847328b648b4309810521de4c2c415522d8bb648b28ecd435150545ee2158e17912a104c2729535287d25c668a86850856225420984e507f6385c36a86d3132654d41f982e90bb204d401795a32a8629f453b8a8712e218844ef96a0a18f47644e84e17907a3456342842b112a104c27286cf2a6a109c1f985d9026a042c0178d15073e1f743e8909727293456215841309ca1b3ca9a8895287d313e50881d7148d10ae44a841309ca176c11883fb0aba180c2b193570c0245ec70b917310561fd43b68d1520f64304863842b00160fd420a85d90dca4b540878039006e056c3dc80e316720074142828105060c5411981cd25e62aec54c8adf15aa52146278d84a5e729ec53e92612ca62602863d17b112a104c2728d1520f6430470b823122e618042ed943d07f63dfc2ec96891ba653dc830c9812a51385e8bd88950826139468a907b2182431c30086030bb60fec830848300160fd420a85d9021e00e474c8dd328ba4bcc4bb8e16a0c345ec44a841309ca345483d90c1218e18041fd945920c2370c20a9328a8b34d5c8fa82591671431e8bd889508261394366907b21821b6436d8f7f0c02158c301855d0bb60fec2ec9489291a2a1c86382e12a165162a46c01f06ce0ba4085942502f60384171948f14ee1884abd5489a2f61b3436c95b8a90b19646105459a966595463395d0a8431e5c585517b8826563c1189421112a45ca84bc25329d93d664dd8bf107b5370e2ec82ef05e2) (ReplayFast.packedGroup 6 0x2a0a3a2d0730e721d1249bc7371c821d165868cd88aa74d5c9c7444189764ca2002c1570dce110400281d1107218043a18231102635142b6813d005e0e7ca754301a6ae306404094ae83a31d14259852d083e17fc27541a98ba6490ca2e856d2baa52d2002ca7d03a2055c22086e7000a29ec3a182310602118c3df81a914221fa44dd89b9138625d45de89690cb22064624878d125e176c2f785f31a8a34c46d68269141600bc1d0881283531d0c1188a750602118c3f489b9177a20643c687e91376270c4ba8c1f12d206a2180c743096614b430284ea8353312432c87430f7e24bc2ed85ef0be635146988937035209f45d585531df60c04514492f8ca2193c8bb8873125e14a420584cf0ced3ed6259852d09d5351686a8812800b07440ab86e708c61efc0028aa115aa52443f489bb1372270c6098db117e22ef44b48cd9100a2064624864f04fa1e342678d30800b07440ab86e708c61efc0028a1114421fa44dd89c11372270c6098db117e244f45af8bbd12d2336493c8c490e7234c2002c1d102ae1b9c23187bf000a2aac3f489bb138226e44e18c1312ea44f45af8bbd12d236c483981d5189234c2002c7e903a200141a28a8513722ef44dd89c312d22fc4609913d1a8900160e881570dce118c32c87eb137226ec6cb878b177a4d8c4e1896917e2304c542913d000a35120e8c1570dce523c53e8a0d1f6a07443f54fb5867e0d247da41d194ea27045af8659137625d442b81d1004200940d48bab08061894313917123453ed630a8a4313de18847da8a7683a3118c4e08b5f03aa19644dd8bc70c42189431381d1202621da0eac1d50f1a4982a5dc2591bd652ce59c800ea27b2fc44ba8737227a4b32002c659137625d4720907313822d7c5f89233167a219c48980051f4a24b2a55cb47271d493e25984eaa4670e4c9275013922a00127d5c5f5246534c60138b3d12662c4429491770ca910ae1fd8d310855351666c85f11b6241bc7d544419a8a29fa0e8c6272025001600281d108821a82720c40b0e6e19da6a2ca7d02ae1b9c5068d4518fe374c23187e9138226e45af8bbd19c633bc8c7815909f6075443b8915125a13ec2b88e40a91f055c53d54798ada168c84343e58e4625d43da83e5290d517e0d59236a5e721d45f88dc925e62dc20abc157150d517603c856ca86b50d40e18b47210550d61478749037643542599330a60b26ec4e088751b0e3b8c37e86611522339c56d4ee395c63db43e2485d866a436c771442d94d62c74529415782ae20f21e2c99113c1055e0ab94a70ea60f1442e842d0d1e070c0dd8b472662420c25990d4885b10b454152b7a8d22302216c1570ea60f1442e86d105c2296c53e8ec5085a517a42ec1570ea60f1436786d1294e21746d68a6d14ce289c5058a5d14d23bec7f087810cc226ec4e089b91b2e307c5af86270c4a33bc7d79419162210d4422868f033622ac02282fc90bb1d4c42e868e9fe33fc462945f98bf617e443351bf8bb204d486e51958b462bfa86dc07b06293fae331869c9eaf164c23d858e97bb4a445144b5b983e2fc49488b8f0e322d6a18cc43b063238120abc157106923e6a2193571ead055ea3c94a711f21d040ab8feb15ea1b445798741294e288c51f8a7107161a3c1a2819b17b93fae34781c31fd5055ea53815711f21d0434781c328f23fae0dd8f87a662315625d95f498330204a1a4a078206174a0abd4790da252c4a3c88f90e821b3c36894a7140e36b40ab49b787160db2316ca49076e46fa0abca5d14ce282c5138a61068a1fac4e089b916be2ef45978c19062e26dc1a287eb13722ef4316894513822d7c21d8e051036365c351815723293066316843b144e0d145208b31228233341de88770cca436a503d53b291a281c6d689b7144e282c1a287eb13722ef452e83171b2e206c30a8c1913da3e44b1d8fea983318940ac83450fd6270442b801307822e460ea8b90940f520c4dc8bbd1832281c5334c19936e2c7450492b71449281e77c94831376307c4dc8b2f13822d7c5058a271482075c598831f077a281c4dbc76d136d281e6cb869f1f5e1a8c85a8663108a01045ad82fc91f32a1c5428a0728f21b3c36894a705c2584c3f489bb138226e46098bf116be2ef48fd948f18322b6452783b718aa23e44014c5595b226e45de8a4f163a523c19f8b2f2282450c4dd88f717e20edc83b838f260a219c2fa945c9833517c6d7878119de338c8c78a4518aa10e421a83bb14923e1c824853d008a01246278c1927ea27aaa53c6810855523e50c8a1b2b622822982cad9149e1ca48a08b1d2286219a503d4790da21b3ca9194b329624c143f48a071b5a26e45de89c116be26ec5f88c1314ba299c5058a692c860d143c0954b19de365c62a843109f610d430a815914c23e1c2c99049011602ac0228c1913d9281ea4189c113722d7c5de91fb291e28dc51a8a251b5e281aa47d48f256e2862a47d45f0f022c7495b8a08a91b286451a92b714cd3fae7f59654a91356a440d548189d21742a3cc8350fae0f12a2ec9bb13822fc45af88012a91510e9ab85d2a35b46b454c5439887632a43508537189d46b62f88a8883f70b8c118868f28721b44a2186d1129a0f1414481b905e20ba40fd945929be104c8b98167104646b2a2cc995163d50e61e282310d1e0b8c36894392887)) (q (ReplayFast.packedGroup 6 0x56341b6557b9fc226e459789c116be26ec5f88efb0206174c31a8a7705da2a14b2a9491298229f432c936313922842aacc1990e2152ee2ed81a91fc226ec5f88bfd19f952be7f08e71937636fe5f88cfdacaa2a125fec1a9060236fcabd8105000a2ff431d86390f2e33f43884dbf800a36fc01595b49b7f00bc0828dbf17fb00148b98bfd29bd0c06002882f000a225418083a90f2e37ac0e4939504aa4d3460cce7122e50c06aac8004838f096438841a98fae071c11881a906020e660148c1886030014180802d0bfe55ea180c02f05ae0e643cb8301050a2d0a180c1bd1bd60a5412a82e721163b4a0d4c1c70dce07440d48301005d06a600281c70dce08c43cb94af297607443cb856d164251740d48f7d0c7612ec9c754bb800a1e5c6f594bb22f245cc31d960ea977001441394972be952be17894ba838f1f5c0e34c5586aa03a41148314838f315401480050f2e0b8c9dd802b038e57d4994863b2baa174a62ac1c7046252bc00287971bd63154387557b846252bea57802e838f00144178a75112a176c00281c70dce55ec2d882e327761e6422e945b14ee4944abfca73081229eaabdc89506aa0b8c9dd957b027e050409d8315036a08a407480df0b520d2e052800e838f225400287970dba0d2cabf813f02821e64388870f038e172418a836327c645caabfc8952b6a00121a5c6dd000a0b8c1a54b3194862cc4506434b912a4eecabd813f02823a841a5961eaaf72254ada407380e6003a9b6c82726da1762ab9c07d250955ae5af8d870ef6498414d87c69b3f367c4c2556980c62ccaab1cf7d0ad9276638d88551c3e27644ef829b059a36f449e88d524fe3e9465655618cb22e1c5998676aabb14dc7a8554b8ad215948439416aa93174c7ab8055235d491638d968510aa27644ef81cd058a36f49228232aa8b0adc0ca81fcaa77168c2b255398e3629faa9bc75112060b449a087150a1e1ef2a97c80d052939fe0de8e7e800b001441e550b92a2154aa82d34526ad540e6878a58a9ef0cec18e4e159c2a4e72a76cab7053a2aeaa74c04500dd534e3c18b62a993168c90354b590ce498e7d288aa800b001454350339cd24ca2681c65903560cdc6d781571301332e29b8e0e979f016c67f47278a6e291a136ce690f363bca0abc975183e2f3c49640059506055c53d800514f9008e0d28cc9199624b2002c02302ae00146e981ff0b661c9c68187810fd226e45de826d1c3d340e0118a7e8e4f001436e8a7280472a0c6818839000a055c393802314f53fee5a385c92b45008e53e86dd00461d0c1188ffb102615b43ee87d1027a493c01782850e213fee36e8ffb00461fa44dc8bbd0e8620643b6871106ee204a011c743168e18042e487e913722ef4ad1802314f91c9e6818839000a055c53d8a7d0dba498c3938ffb8dda29d43f489b9177a207462487fd0f7e296c83a8885126a52d45394023968e09a42ed86ed0ffa1efc40e8c4914e6296c83a8a75110a24d40114d039a062a0a17bc6591036277c4ee8dbd127a347c47b867b0ab6155493080450a7640cc0c1884b05ee01ac44f8ffa9a07055c41c800514f6185468192638e8608c430085d30ba2204c921856d09661f4457b95d5073e53ba681c6dd0e8608c4a6994650dba498c68152798c422a2a681c7e90cb226e45de89c116be18543a186ed0ffa1efc2e894c914e612cc40d869d24c252146a28a75054e28bc68190b5035a221449a9278a4c71b7493154d38c2a1d0ca6986010ba617442b2856d096616646a29086a9a729f432c87e913822d7c4dd897513722ef453994c910361a749308159054e29d427d84091a0632ac0c1827b162219347d48c6ca9931fa45398659137625d437687fd0f7e13fc3c6862714ea340c655827b10da21445888fa91112265c01154b58fd226ec4ba86591a0632ac13d92799f52008a931c7e914e619644e08b5f13722ef42ed926310361a749308159054e13ec53a84091a0631b40c19148a4c71bb427f878d0c4e2d1c13485db0ffa1efc4368851162222244cb8a75004719643f489c1137625d44e1896918f22f1c2048d03195631b42ad873d0a7a1934011852124c6069423680c100d91c9e3a1901329560e7c16b87269e8b10ec2ed935704d23d144ef89dd13c6316c68f8bf112d240d42c088050ca21e340a491d09e8b10ec32c8445103220747588e590f1a49e4436894712c622447c0865120ba05d47a2527992ea2fc48e99278a95f12cca5753eb88763b92965c1e900794aae8e88804a4f334cc95552778f6a2c346dc50cb87621c649f54ce3881219643128627126e17c490e8ce30e7227446de893d2595338e32c8db92466219c439878d199226044ee9276999310244ba8bc72595311e2ad855500d633221ccc747073122ee3128627203e4aac4338c4710351c9e178927884db26ec4e089b912ea21d45af8bbd19c633bc8c782a709f642d421a815910ee232449388bb197a06240ef83b721961c9c1368678a95f1f7427550338a7a441c0c1818524c2205c3c6837306da21b408e9032a91f36e443353298f324ca29ddc00d27754e3e0079329807a1e6caec5279801e468e0d98257052944f625d8950a02712ec3cc9113094d34c608285d887330e6416b8259037a0a5267ec25d007924ce0138b3d12662c442948cfc97570f842064005800a) (ReplayFast.packedGroup 6 0x39a96bd2d7100156d63988cfb04e61f1a33ac0690ce956762e981631ead5666a50892cab2317fc301859519e73d5ca2d92d5089233caaaaccbb1dcd5506aaa8e64a96b21d453f86fd0ede2a024dacaab2b0e2aea0fdc83f03532a0c0d489b50fae07ea5fecb59007926d6002882f000a2ff40d486cf0c6a185436894a70fae1f444da8a85296a1fa4b4b89c113722d7c4a28a7314ee55041708a7d0cc250e2aa0c7e9137225144dd8bf114e629dcb2a952b2d2a29d2a5ac1a9000a529c36886cf17fa1f5c31a87e9296a542e98c868ea96b26ec5f88efb2caa0c042ed87ff2253505451449b58c6a18ec31c86150e221c3caec84bb0b9226d43f4800f137626e401f803d17e2307c4a2825514e629dcac295b52252045cafa9622936b385c4da4bfd800a20bc5fe548782b600f25fec00517fa45ca5adcb5b14514c660e193571c2d486626d85d89fe31e5c3a08e4097fb2a1400281a9294e1b443eb87d124321b3c72087e913722cbc1d88ff1290e4c6414b83cf296a5304b45831b0be22ff2a5ac7e913762fc453989b9128a27045af8bc714fa2014400827d14fe1ca433094b50fd226e459785d1212e022c8ff968b06394c66a4383b124323fc4170931907a5521e1d89219000a06a4a5386d10fae1f443678e411fe21fa44dd8bf114e626e44a289c116be2f1c2ed8a7d100a200413e8a7f0e521984a438297079e542ca5aca7708763084a1c86a10f06188ca5a8c4eaa171fa44dc8b2f07620b9c8ff8bc12d160c742ec808b212d521e0d486cf24321fa44e08b5f0cc226ec5398bc70da2521c53b843b18421a843c2878305c20f4c6278145296b448459f5487800a24cc988c2e107a53fc63f489bb2a82176cb1d8ff10be228b27f8c8f71fe1486654281a9294e4bd46ba9218a5eb174c2b6816529dd48663eb85db26ae59547dac1c30d1d39967da85d29c83531c5d5c71103221a3a4e4c4b907ca399459049c78972542a3eec38b24311b9e2a1862316290f967348798854b19642f8880513a236f472089cb11ea24f42048b89243a156c39c836f06da046c0c294b4835306a45414249954a2ad498887e8835309241718005105e06a4a488005054a209c31a863b0c72185441787d70fbe1f443ee82490352374c2a587e9137627044dc8b5f165e251437384630dba3bec17489c714fe567477d89c917e225d46e99487199e13440958bf1199e25d491b8279290e0f944358a2f121a2eaa373c9b9128a27045af8dd305d24bd453e86e7151e2ac45268c21087634e46fb878316c61a82373ca8529ea26ec5f8823106ce5644acc85db093613ac2eb86e72d0556e658a86a08dcf1b9c66783852d1e00f297ac9b9128a27045af89bb17e2304c6e98acf15b22b9c51b8a9314a22ad421d8db91a7232a435085432b79372600584be854b09240d48dd30fd229fc53d8005137620bc5428bf112ea33d46e484d117e237242ed8ccf12ea48dc13c812b0e4621d41b392f30ba2126c3818185054a4bd2ad8c44d05e24cfa4e3cacd142e2ac44e38a4cab3b3f844dc8b2f13822d7c4dd8efb14f62fc46e489c995be2aec52b89c91441566eb378ae6ab3328a43f59591137621d45f88975150a1ed453e8cf5199e1c8c5b8923709a20e4c3818785034a4bd2ac8c9bb17e23724542558b95122a2cac3c537115556165338a6114ba526c65455838f4a00f2abdcaa3153a52145444dbf8a862112499c63502d2059484b85d8849306a4002882f2922001441787e913762fc454280051b7e18d430a81a90fae08c46e987bf07b6176ca578e170ada118c8ca8f7d0fd2126c4dd89c312ea21d44b48a7b14b629fc3918cf5246e333c5b8870309a209e41c78a7d13de09243c18932a95f1fa4b3a83009b7f06a4002882f1b7e52463f49471937651465f88a85272b0f6ca48966f19b629d26dfd4511b7e00143eb82310732174ca2e9395021d51462ed81a9000a20bca924dbf800a20bc3eb823103521fa44dd8bf11b7e514454283db2c7652445ee8723146e43f455254518ba615b4a77939582ca45ca9c7c7ff2ce6582a8f8cc5314b5425e7ab90969b7f2fc460cc5db28e106a63eb81a8860326ec5f881c797ba296a0d4c301046206a40028797105e1f740e383a918321b9c6df86390c76209c994938f2026493c01e800f23e200bc03b856ca3e31f7c9ca825528a136fe0e387dd060208c400287971b7e490c2e9924f23e136fe2ed81c7035200143f489bb105e36fa60cc005105e06a40e383a9060208c436e8c190c7218ec99481c9271e404c01e81d1001e4e54017810300ee159c0a185a302f94e5612a9394a71f18ec31c961098330c040e881c7046200143cb8c192486174c8f8d5d51f6b53bc2b64c19800a20bc0d481c70dba176ca5741c7800a0c043cb8c190c7218ec0e382f120264e3a0e3c1c726ad30663cb855323e2096438995d309725372180cfb506021b740d48005105e1fa44dd89b917e225145398c1922e6185431a8a7722525566a179654a2532b7cb4a8aaaa02712ec8944c19800a209c7da882f2026531c60c54bb971e28a2809c797112a556499787109f6b00143cb871104ba4d34177901323e52ff66278aa286030014417800503521b9c5fe94bb1fc226ec5f8830104623ed401793bb11ee1e5cabd800f265218ec3889173047e0ec454296552c76))) (q (q (ReplayFast.packedGroup 6 0x2ac170868f1df63f840cd89bb183e425e53a8a291a5627ba645c1fb035219d412489332cd21db436b8c8b0ba6174424d87e92a2e204c38c9304991707ec64582489b57143c25f493383f600140d48675049236ac49990972b5e4e9ab09c56d07322fe4601cc03102556be2e8849b0ba620ac98f95171b52204c38c868310ba1fc44dd88752b5b59c453f559d801a56b44bc556797f2204c347828f074d4e9e2e985d110564c7ca8f80591b520bcc0158cb6a12f36ac00285d12d3e5a94679c97912dd24ce0fd81a90cea09244998cf29b5707ec12494a7168e1d7c7da8005035207ec33a8249126633cc6d5948313822d7c5408a7d1cf7283452194f914fd36ae303969f2d4a00f4a3c896e99e71b5c7a14933800a384c4998cf30ba61744a7790971b564b5402a951f216e00ac0998e7b097e204c8d5800d0d06516c17980d1062933ce00289331c2618143038c8b0dd23d5c6d5951f19e536ae1968e12991720345a394a7037e1a3a187c6011cc909260d48675061e59a437186e1191636ac2e985d129de126c2878e7b284a5504124833527124e9c7194dab991606a433a830f2cd21b8c37081fb000a176c3008b470c0a181ca59943b07f636ac0de9691066a4e2400c96130f724af415a8232a9674cf46794c8b835219d4187876d1916174424d87e924c726ec43a8a7f150246c68fe8a7a99170c3c3b681a90dc607fc33a81fb000a176c3008b4704d2322ca1d82e10fd227045af89bb12ea26e46e98a7f236252cc5198a35145a498491e871b03065a4c93188aea9671fa44dd8bc7296546c6a5088aa99172d1c99e880d10221ee415d82b519160a5273dcf5725aa0154015933f089212fa645c19b14fe1236540923d14f50c3e0d486e30cea374c37081fb000a5674ab385d12d5e126c3f489bb138221d45af830f1cf629fa124c7e9137621d46e982492b325ac49b196ac861f1744ad795410aca15b401b848d14fe5ad44098313061e46c411981cd19162a02b58cab1156e5ac48fe56b589361c64b38d67115015ac6559876f156d559eace81a90dc607ec5a383a3037a0b8430086751ba60014ab387e9137621d4173882b1782176424d82491cf7566449696ad0a6e2ac473d8ab2ad5b2a8473d8aa2aacf2d1c7098933101a559aacec1a90cea1b840fd80052b3a56bc2e989032d5a5abcb5856b3a6c629dab58d4f52d2109266e98248ad5f174c7ab893325aa5524b5556adad3e01648d7810f2d5737e44094dab8fd226ec5e3943b1ba653d4a598daaaa3f00e4a8f559d83f6181c3028601035219d437080052b3a00ec01b96a529ea33ccb4854b3950229ec53a94b314fd36ae5169363145d33ce7ab8cf30b3a36ac05956a5879e20aaacec1fb000a567401e969f29ea24cc3009690926724cc709569f87a220aaacec1fb0c0e1804002803928f225bca7a83d31c265a42a59ca771c7e48f2a3cc039001612d408785d8a407126c3f489bb10ea29fc53e8a8114f639ee3b791fc96630be4514467583f606a433a86e30e92529c3479435129a1c542598b31174f420c2e9828f026600ba598c1fb035219d437180050e9239eca53868f286a253438887af1fc200f40a289b9128a27045af876d16723bec3748601168e06e4b4f800f12de00fc53b8a5b14fa28345218a75166234a41d98537174d19d60fd8675294e1d24b13868f168e070484183a70266174a33ad20303521b840fd86750ba6490c2e884b30e0e08c44098d4500b246bcace896f29ea5a44481d4790ac919d600292030f5e1eb40d486e103f618045a38751046219d417081bd05ca07f4b4f9691066a4e2400c82e70466240ca59569f9eae5a94056803c919b233407c467583f62d1c3a886010bb6001490187af0f5a1db40d486e110225a7ca7a96910fd627046c389bb183e2f1c1188f57007a02a405696a523460b145408a7b14ea28a44f786750f8d5a7eb4f96a994f65a9e32c8a7cad4b1104007569f83f61fa44e08b5f168e1d44118876d14fa5a764b7869d08622572b4bca47144a32b44f5568f9a8a5a0e259870eacfb28cc32c8a34a40707ec0d486e12cfa0b84901567d800a07ec0d486e10fd226e4597967d2d0653d4b479690ad2728cc51a81af170d5a0e00281fb03521b843f489bb2cfa20acb418a7b14fa29d453b865922fd5a4653d8a7d14ea29dc32c9362a4075a4490185d3248617442598d451646040c9cd5203800a2d1c4068811046237acb49803924062574afa5693837a20acab3d56707a55a46a4c844127395a3e7ab8e1301160ec4b42c31d14855a0e1968f56acfb18042e995412486174407f84b316465752b3bc68f05d636a401481c4ace33af453e566f8a26143c1fc800eacd300e401b87b89cf71eb473d565b8f5e00f2b11c66111554cf6289933caa57176c432952b2b36174438e9622aca74e740c9800f038a042444a85d2aca325bc8dfd243112a46fab22d1bf0e9a3efcb21c283167158c622085951eae15ac747939d007a02a484f56298bb659528dfc4bb248646fc9dd5627837e3efab11c49b1d792e9e3318665108a435c5d38578ac431994420561f889a516ab09c2e505ce2c62b08d5d92c4e003a75ec6611d79583e301935721ba3efc1418710ac1712e44a85609a1ba3902af9c4b9137d57ae21f95e3887a2d8aae9c431187629eaadec15f02d2) (ReplayFast.packedGroup 6 0x10ac33b85650bb628a469b81a5115a15042a1884d000e22f448781df081a1a8426585710a9933ae5428a7b1a4207ec67582a50dca124453b8a5b0e5a19645ee89d113a6347c456956b0a82150c708948514e538464e88dbd1812272c47a876d0ede20ac3fa83b11c2226dc0d281ad1e8138464e88dbd1812066c4e98d871a3e36d439686591456149c672843b08d60b1435080111c2134861528a8099d70a946758aed15aa2a6457a8abb08764cac61e4ceb854a33ac5688a8f15ae2ac4a33960519d24cac83289de99d707ec3ee82a50dca07fc24886591a423d5c2ed935704d23d14396829d12ee3a1451f8abd15360ffc4e889d319d6149c4568d872ad606943e58543108a42fa7a2cab715de2a54a318f449eaf55041b58f7f2ba11f7624882a503f63d5c3ee963b0dbe2a146d1ca7b14524b84540872d1b0b2f744e88dbd1a6e28323eec4911eae0a946c28a8514f607ec36f92e115021cb4b588a5f145a28443ee8a469b0b0a946c28a7b09220a948398da314be44bc52e4da39b4629d2839cab720e62a9a7abc491054a5ad4329c1fb2c763d5c2cd8652ad6b2a1453d8a751502296cb58c72d17ba27446658a769b471cb432c8bdd13a2272c6de8da32b155abe2048a94ad5b174c2e891ab2a855a7e19b8de2ac8359045775677889a112425f8feca9731b7ca5c560595a21ddc56b54b58bb2254402c810f261b00e4b0252cfa59e28ca830c4e90ed5361656a8d85155534ce39687dc892307ec6998491294e57440fd87f51a664d5c24894a703f6070c7df86d311760b941cc86d505c20a948308079001e51e4347845f0e323d2c24d8a8114fe198475e876f131e4c1668f930512e141860e193450d1d12461528d33092207ec36f83572cee5a7ca6c82e707324c34172800f28f2117c1fc849b1ba652d4830569f83f60b9498686df07320b9c96b800eacef3dfca8782310ba210643b5856326894b5e4ae947908bd124669981fb054a1b942d0967725ae1d841188399232a15942b5801b0bfe01e49cd94790a6212441fb85d9178236a4b34882aa5af0b9496b9693882a57d296bc2e50b4215942b585db00f2003ca4b895d105610c43b68a8514f630ec6a992d6ad2356a43b78ae8acef0a9441d55d18fe61592699cd33150956ce09a8da89a6707ec69986d32b665744b1dd43903f557460fd86d3054a2192ad9cd3312ff46fc9ce486590ca29fc539922112fe2a72432cae32942219433090eb2c8d56be523922d1aa155265718a1d14a6530c216553d98ce3362a60c52710a53a7e74f8ab50fc63ce2a1ec68f287a06ecafa4d339a664c360fd930d0dbe50e63f994b2a61b07ec1528edb0dc9474e2048a9a9e231b940fd8edb8b363852690cd2114e134ce6998a849b0b2aec29b865915da2a64204843b0a4e3c446c28dcb0c3e188c48d891912ea2e2c5c48677290a09ec76d512f881244ba8aac72d243941ce54a886508124c3496b4d33854a4baa690d5b314d50a9653e81fb10622a1c54281fb10621b6415288bb0db61b6452d801f1b5a0b844c38a7714e6283421d8ec513de54f4521498780fe0d642d291549177165ca59462d831e003a152c1fb0d9a20c436c87f3296629ec36c86db0c5a36b417082a48c5b298452f8a5d2c765522152c6d90f7e0a945448a8b24f229148238eb0854b196436d82a51176261c4e888ed18b65a4c5098a49067a18b24c3c6db0cb2261c4a38d20930f1b6c32c901f1a6625d449691d3210a59dcae8969113be189ca4e8c5b287122ee32c8981130e2d7c4ba8bf111a225a44f091d32b5e5274a60843b0c423b92152c6590db622ec4e889cb13aa36f462d8d1f177a25a48e98e592d26284c54e8a4903aa41cc1db904d071e0a9245dc6590db622ec4a389811a432774690949d2d271884a1c4d21a03e34cc40087372ced22ee32c86db12ea24b48e9908511765274a60843b18de348466648bba03e34cc45d9690a10b42145095691acee278c4b489df18b623b432c95d10c4e1944a1c81491492075c98456779cb257445048c6f1425574632c81d52ba259c621c8b3e9177407c4c38b5f12d2278472c884f115205dc45d8650a96752cc2c74cc98e8a196449b8ce319922e242228963130227746de865103aa20746d880c9029635baae8c69d0f162cfaad7d01f1a6656b645d906eaad329fc3c095d0a44f489c6104b0d99b62c3475955498c42309aa8bc00b0165522ea458a5ea967162c8d58feca74f2a943c08aaca60b347c6108a72a037406c6664fed8ba23fb42ec52e58e3e219a7dad2432bfa174a645c06b2ad1262e3e38933931626820fdc1fb150519d62f892e484932d1c4068fb483f707ec0d48675049224cc3b6966919164c142e985d109364e9ca8b88130e322fe434182e110ba1fc44dd887514fe549c37e53a7835219d44999669260a174424d81fb0492174c64586e9294e0c3c3b68fe1137626e443a94b3274e59dc38c954914fa3af453f554995b65284b118ae2a967174424d96692a92204c38c95aca60b06a464586e9000a07ec33a8249294e24ccb34830f0eda2d1c30286070ebe4c14a598fb5274f3beca4189c116be25c49d38a7eaa4f198453e54b385c200140fd81a90cea0924a5389332cd20c3c64586e90c0a181c5a3875f260a3bec53f8a77274f29f4a938a74a60b59a4a538f572966)) (q (ReplayFast.packedGroup 6 0xea40ef88032b2203ac6d48103026a0bcc590803d03261ebc34590cb105556460ef85d30bb2176c25c965508c22744247893d07f65642401d1bf03be594c345868d0e3243741fd880301fe050c4e885db127a56466868a76aaf72a0453f8a770cc21c7433a5549892e126486885132977547c41554b9892220c453a85a711f652661729499237e57d2a4cc2e503be50f4a5c82e71b5200ac01481350ece52642e854b98ba6176444a84db0ece0b9ca4cd5190d1150f6b34882b02ca55dc2e985d9112a136c3b38688a5d3525445648fbab1a23ec1d8882b25d250f44f7949922f2596aa4cd54713a2274c49e8991145254aca36ccaf14ed50f60ef966901fe04248df90dd2873003c995c1930d154ba61d8882b0ba6176426d86130a1e04ec69687af007a45560b789d780ae02da47dc8fb2b1a0dbc075915491f723ec4eb92cf8be259528aac5d30bb659544e8893d145229dc65789eea09f0d6c0634da38ba617642ed87072caa1a2c4e8819b11c252ea696c5d30bb2136c25f904f1ba92f462188519091d23361a18bd08aa30ce44f74491950a29f453d8659092215446968a7523d6077c97592c5258e3f2c4664d2d94f629f432c8a750922077c9958d2d119b2a0445b8a728aa312449678a7d03be4ba496292c7119a29ec53e92e90aa229d2466c491259e29f4810835b1b45154619a91550b3612649c68a290be2296c32c958d1ab623344e8872d115a276c2a88976a73319d453b52cf94fa4cac0ef84911a5a52cc2cf8a7522ab29ec2f892cf13a2580c8aa8a72a59f17c46de893d22124b3a995d2eb092320c42484cdd94b629ec53f958d19b94c1e5508b7115491246248883aa4f3127c4ef512fa60e22da49bcaf5157651acaae48cd9472294c4ff960307160ce40348202892329f45428491126e29d42f888cc926f0cd41a6835714ea24dc52d50738b3642dc2c74937950e1d1676285f114f6290c50686590e8a075c49b831b11d623c44768bf112d2277c80f95ac89232a14839849103be29d43fd85f10b36167c897507394fa2a142488a750be249e2248ca7d20e612440ef87fb0b360b84b5644918f7e0b84248507394fa077c99587fb0bb62334839932b26973854a59532ba0e6167c2cd85db265644be53d912f14514cae53d8a85112a41cc2cd8a750bb63e1e539934b243a29fc38c82e51f0d4c161398b86a0e71efc839449194b6124453a507394b6176c53a907305c249e653d8659249f43dc54248cd8b66296c53a83351b5a0d4453d8659119a2a1a897ca75150a59544e8893d221329cc4f780691b4143deb2a89d1115a42fe29b8a76919b2a1476296552b1a27444e588e1115a2ef447a853d231e396440d836d06de28a4a5d878d2136078c466507394ea29f4248ca87150a29ec5218a77208e31ba0fdc65908123a120efc1fb03be124430087f30ad2174c2b2813104622c8cb2f449183f6077c41684909b9710ec2938dcaa0cb28cc38d8a36a09f002c6d585d88923077c0fd84910da650e47abc6d529d61b4c36686d5294e0b847888a8714fa3a7ead48e9f0cc24c144ef96a11bf64a9a788c749287939fe6908a8692432b6c5538ad10cb23c42248c1fb09221b7ca1c8a7b03f6124436f8e7f14fa19646908abd15362ab4204852712413d1654592792ab93d0654e932b2af5124624894ea9cff07ec73f86df0db62a9c5688adb0cb207eca1c8f11956e518ca2a93989cff12440fd8e7f0db25902742d08d0aa939fe0ef81fb10661b92708ca3f1536288c7fe90f68923077c0fd82e11c22124436f83571cfe33ac5338aa315c22b345278a91156651941db84090a4e14dc61989df13c624f46da8c5b12d21564236962b2016195402d8011221133ae0ff8cea8923124453e4e1185c207ec0ef883315b62b4424886590dbe39fc7088a9499d73a1417a8ceb151e2b5ca338aa11ec62ac2675ca870eee3c445308ceb14b93c463bb86591bf6277c62d8d1f2af61a7434f8f1124f22a2c52295eb13093c466de8409171219dc13d8183220e22b2742c83315a22a5432c8e109cff07ec1ab86df03be5ab4a5986050c0e2d1c2cf90d51cfd38464198aa72b322adc4a394632d2936169278d449a431ddc5398a7719d74caca424085810a4d12665d5a92a9122f65438a7b14ee29d495b8ccb13bd21964198a80892307ec0ef88331e220b8452d82a5950e29ec53b8a43141a3f44762862128d9082e29392f3209d0216029808483bf29f4542849103f6077ca53820b054a1b4c43281fb03be22f424894a704161fcc4a1c5650ad64d5c0298fbf03720bca45eca8503f6077ca53820b054a1b4c248865310cb07ecb1d87f30aca176c3eed0c72ca9082e54282a503f6077c36987dd09221b545408a2914b60e2cb1d81fb14ea17c46ad89d113aa24f4470896914e6149c32b8171141a082c4f7801f0fea1fcc074805b19fe0bec19b8a488fbb2a1415281fb03be1b4cb1d88652ca2077a329d64512dd077e24882a503f61f740ef856f0b2e22f4329963b0dbe526498b85650ad65644514935700b62a14b1892e12c021c6494c8943141922f60fd8491054a52e40fd87dd1176077e5428a7b054a12440fd8ceb0dbe2a0439681df25c2361451441df854a12443ee8ceb1502296c0fd83170e5a19642d084630a962f7453b89d113a636f468f956b1812) (ReplayFast.packedGroup 6 0x2b64ac28a90931756644ee449f893e00949a594550c1e46942e985d11e82126c92292d5016200a409988130e320bac196832f12de09944bc82c3058a2a1c54095a914fa29fc4c58ebca48b163c97f8592a31310c48c451a594ee41cc53a91a5292a29f28d2c5371e364ada839d34b150d40864f48a251e8b02548054f41a0e65ab274fd62b149d276645e881302660e9a45ec4dd0ec9127e01294552696077c5a3880d13b222f41ac82e118ca39fc52d8a872b52374c6fd89df14ea3a7c24f8ab29d3f0d645438e2719d63a7a45ec9d9004a20345a381df117a39fe0e1868a917b2764a2a934b117a0b8452d8a872b522a0453a8a7d1bf6277c68f8dbd14f629fc8f18dcb987a10c42c5859b14e522f62ed88bd05c2296cad48a8114ea29dc6fd89e312d2277c68f8c5b0a6e188480591a50af2147c6e58d0f1485372e4fd89eb13f2578c93048bd917a2b824ecc9d9004a20345a3934b03be52624ecce7f0bb64d2ca2a81df1ba6276481083530ff6169c6e595a912423d047a293a70a6e49129d3cab31a422ac2922cf511d0a1024a334dcb955a372c57749d9a69653ac9a5802514f639fc5a382690bb651540ef81ff06a21fec4ec859b150e56a45408dd314ea42fe53f958514e5276653d8a75150e2a0451489ef14fe29dc31089d914f939fe0128b47101a51549a581df274e5264a75835b18ca2a1c52d95a929d60d6c6e98dfb13be27744569599217e006473f8f40a17f56a46fd8dd313ba566485f8aa3153a2a94550862124894e9e9a58025101a2d1c0ef93a72933296c4c68daca74f009430285db269651546e99499274e163c2c5967729654e9e9a594551ba6526453d9569150139fe29b8ab31cfe2ac26e5cad7157a2b847fe8dcb15353d065518aad274e3d045504ccb95de332c56d558b95a228e44ff8a9501922872ab4c59b150e56a4ab48a5f14d22974ac2c71b243d55a6a2a95a9150237ec4ef89dd1a3e21d453e8c3d0862550c2ec849b23fa29faa4cca5b14ea45ec53b8537125a22ac4ee8939299a155c5028069147d51564198024a69720b40124491ab52296c6fd89df11da3d5452140db96c21a8a012c0db004a12443fb934aa49f296c543918f9d8a290ca908f179a463d52248c0db004a12443fb94b28923036c19a80250922077c2cd858f0b16022c2268449231e20ec7f68f17064a015c00781930d161c64383882b07622a1452d8bdd13a223b4b424f179ba23c5c25f518f804a166c2c584490922077c4189249231e2a12924c58f0e821a2c02b8193001d463e2d98ecda49229d206dca5b14fa077c24880250ff6167c74380db1d9a20ec3ee924f05c2260e00e867514fe3b143308781231e277c52189831419493e5438ecd81b61244418949881b7009424881df1d0e16cc53a8ecd1076036c542924994fa2a1c2f8965513a6272c4ea8991177a25a47ec88c114fe189c330878114b62ef440d88ab077214ec5888f69924e19341258cbc9d9b2a140128491106229d47438ecd1ed246feaa38a7c9ed359442484ecd804a12440ef883114ea1fec2cf8e872d5a176c7b48a5b2b1a59544e889d311c2361c7668a289ed3077c8df8b7f03260bcc02c805717fe11745d84ecda86e154417d80691d993c5e26e868899bf150c66f405f8be22f1c5f8892d19fe408c331866500be210247dc68d082e4e72401c4e50d11054e6ad8c3f195d036e0a980da8ceb07041ab82e5047a08e416a81fc81b71d04344868b2a6a41f2012ca8514fa009441d8675004a036c24881df0fba200c5308a710c4255a45cf95849007077c2488675004a0b844bf8a748fbb1d04344868b2a6a070c0dd93308ceb009492741538e821a243459535037e06dc998402591f60b8452d849101b623ec4188a75100602ec2f8965513aa25a44e88c5b127a272c4e9958d062e077c2d987dd14ee1bb42f8866d23020fec344871921ba045c33a802508764924b4a402591ea17c4515958b203a198c332884b000e213444f890f119e103c01284cb215e15340a980f88ceb14dc8c085f114722a54a2a901d2d2a0ff42bf86750c46027c3328f688fbb17c43ee4803892223ec418880314e923ee52d8a7501b620c447d80bb14ee17c45408a73148610ec6c085270c3e188cac8896513a2195c400901f1ff205dc3998f16ab2314dc49e8c5b1a3e22b467f857f0cc619940208b63108a1a8c3bd8b1091f7077c47d80db0b562f144188a75150229dc4f78a731486283429b85270801551e5408a7f244229ca47dca5b14ea036c24881df11f602ec418954714ee17c4b2a89d1127a27544b489d323020fec34490dd022e2a045398d2708764926293861f0c46195c924877b1add551eac690c72a8d23ee53a8491106223eaabdc1bb16fd54ae34494b9aa6a4b1eb0b81910e29036e0ef92c701b651b62d383590ff5036e96382e101b525fe2f88a7714862a1c29b924b18dd036e24880db258e29d44bf89ef14ee14dc53f8a43150e19843108d16a58f036c927c83b0922077c865ca750be24b1c92787410fc61a241fd90caa58f17c4a4a924ea1ef0d6406340db94b620c424880db05c229d49588803aca25634aa389d113a624f44c8952b145251b44fe866121ed036e418849103be29d4a5c8953258e55248f588fb06b6035406d8802a197371cb2a480394524b1cabd91bf2b1a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c94656b58976129ab58c7af04ba4c8cb48c4bb0e2d4bae31c917909721eb458f85d9112a41841bfc37f0e254646542892f25d5309e44a9060925f20cc5428a7710622a1c53a8a7b0f7e1f9c152836714fa17c44979047186640b40aa919112c924be29b85f1202e411c6198ce905560f046198621184e14dc80b8659115a22ac1de896512e624ba713c6d91c4d59de64582f89a6312e469883e4acbf2ab47fe8af51d8217c4971565390622a1aa76d4ed156158ee36a90c8abd357a453d56318be22f1c5f892092301017e0eb8537067a025402f88eb063d0a961528a82a8af07041728f44a5d31d24a1a92ff294e1a3a7abcb470ba53d1611e8239056207f2623c5c9168e2034b06497f83ae0cf404a8ea6854b29f452d82a50cc219643f180250c2a311c4bf8f45145220ec53d8f5725fe2ba446092e913bd3d164bf8a29105a009430a8a770fc6348453a82e1150a2a0452185f11b0229cc87b89ef1a1e017c4a3497f906228a44198a7505c2196453d86cd12fe2a12152ca7d14b6311cb2882a49317592454342a59316311c0128a752c76594c51494570c2a0a947ab92ff15022a1cb2489df1a3e39ea675ca0d29f2290a152c98b188e29d4b1d96530549262e6238a752c76594c514945713160d5c01286451eae070417281fd046a0b6c14690c89317311c0128a752c76594c51494570c2a262c67596311e8a2a1a4c5caef13165922b29c82d28af009430a963b28ae59461708a28a4f749ec2be5457950a5944a2b8a769a83350469354578a6e515c6e75651945229dcb288359018e4baab28ca430a6e345c4f7563b804a20c451482e10c2a58eab22d20d15ad58ee53b8537150e3c6c7615607869e4f6a623cc471505432e56b874915d1356e08181429a43196453d4c47988e356c53e8a5b1a4229da810c7491b963ce60c887109a43581c17a90cb1b5a1f8c33086590c2a20ec81096311a421b54a328f3915d1348656b8d2115a1408617a8dad150e29ec54086d51af629cc8108a7ea197581c32c883305ea36b436d82f514f6432c5425607905a29d430a8a5b14ee2a1432c87e305ea17c4b2a854d13a224f462d8f250af1054e0a989ee9ab7356c53e550398ce3ac2a4ad5031409356eb038a751ab65252b18c5a700321b7c774864902d605847175495950e2a043bb9494ab0b1dbcac24d5b9ab658be4168a84ac271d04a6356079ab658164198a8489c7138c2984d5b94b629d453b85371ab5580e2a0843d1b9d57ae03585f30aad57467878b87167a3ea4ae0c06b0aad2e1e39881ad170d476e29c91da90d31e2443451ed9ff247b2addc0192c0d533640a94ccab5b0924b0955738c0255caad5c7512b45565e22b9596a7f70d549fd53978a724e5aa5cc7bf29714e468ee939090ff13fc43f439786720e5a392c7870e4903be32680eeab3356ac2b254e5879a5392ac8d4c914512fb61a18beca02f10fc80b49038c02240aaafc50f2abd02d60b180b4aae75704a4c541f818e507a9a3c1d7268d42ee17a90ba83b319940ec49c98c72272242ec85d1df155a62b1965ea8070034a0153c3889a4f0aa0cc66128314f269e480e2aabb003499c52ed8bba4bb299dc6352675539e301957284db00a413654b98d265a42a4bd497248551de0b69476a7230a4c9c854b58a724fa29a4c4e9269141fe1a2907ea96707d47f954998c021592a36c2f529e9519e28894e6a64b00ec9925135898e44d28fcc56323f151560ad962ea3670fd48d951dd852647729d3cb3d10ce2c440ec88409ab717c48758d5aa69714dc656864f0cae188c0bb51a590ce3f9442086232b7541ce798840e9b971d243454c47804a2a0a0ecc77b03b21a7a255c77916210fc646883f10af2187c25549938cb246e23c2c78503ba528a490c6211c3d1e663a08798893f010c85742f7a1d65952115d6b31505009652d80252696127c0ef945504564bfc490899305c25ab45a38c4720e645ec53a96ad0bb629f453d87771bf6278c4b489e11b0e277c68f8db51b7a09a42d986591b9630f420485271712349c21c846d0f92189c10482f6988f515454049938b36163c3fd8fed23d6135c1d584988457296c53e899328aa009424f81df2696248411590731502519453d8a7514e619643bb921f0e3225bc92184bb2776181ca5a40238eee196490f872f0e62206c4ef89dd1b7a008c5c44993a8aa009424f81df2696248411590731502519453d96ad1b5a176c5a381ff04d229f43bb86591bf6277c6de893d1a3e22b461b8a7514e610245c4867703061cbc62391068457166c2c7858b0ff63fb422484d70966264c1d58fcb271a03341ae90b70456174c5a38811101a468c7b1c057001d264e3a4899300ae0c940c982f292435154012849f269641cc8d281df28ca248453e8d21a74e348455094671ec62a3aa32c7490d1252e434551a583be4694a3691a520e64d2ca2a8a8105c2296c8bd8f45299a2a8c5599465149e277c29b8c5b2c553d1653a8a770eee37ec4ef8c5b13de3d1452151a5a0e64d2c012849f28aa077ca4c91a52043296c7e887490d12105c1fd896f14ea37ec4ef8a77127a316c81088c313dd46968d294eaa93341cca2a8a7d150229ec3bb865914ea525653b86212ab94bfe3a494350d1546961ad8e26893f4d2c0ef849f234a31941ad835929d53d065668aa315b6) (ReplayFast.packedGroup 6 0x22be5218f5514b5215676389df0cda07fc42a95a914ea29f447089ef14b6290c53f8a29231e425c7628e731f864a5c04681db10820e1c45781b090ab372c0cd91e913bd207e36f842b86b63192011c83b0b0e2fb401286150856207c01190be903f207c42a4c558daa0d5ca2b485583fe2a045438a751d7e278c4b489e11b0e56a453e89ef2d8e29fc53985270a4619ac42a82770536211a011cbed103e00940ff85870c2a008c5438a7514fa2a0417a877714f6196452d8a4314e63b0c7628f1d243e277c93587311b7a076c8838b88903f1b54a32442b97da009429985870c2a230c2cf835b18ca391421596cb2b525b7c5508aa7154a297c38d95ae885707fc01182f505ca207c5708aad15de2a6c56b865918aa25946de8db50856360c218859112ba0d2a62ac5271a4e19542ed81711b0a2c8c407807b18a936161188d84903f296c53a8a7d1502290c5398fd114f63b0c76284090a4e207c6a8865913be076c3988f1d1b7a441c33d569d88621644052800f08562572011ca8714b629d453e8a8114e629ec5148ec50045161e41d858717da5a72965c2ed2949161e46185870b365b922c3c3512596230c5f680250c6e18ccb73859f0b0e0074b7486d5217d5ba601e81e9257e0ccab73c3512596391485f52cb97da230c965859b2d3a5b961a88e18a5972fb4965969d85c253aa965c8c317da009431b863306a25a741ecc58725960ccc17582ed07b20ae41609691001d5a761a888c317da5b9401286150ff629ec5438a8114fa1ddc32c881913be36f468f842b2d395b96012863305c21d24a328e99294e0bac2e4868f16925b8e147908297db2fb441d4e23a16e02cc01b81691c455b5e1318382a5df42dc7fdc5d925de174a5f6cffb17da230c17896d70b3642fe85f96ca9e83374c7a056cbad962ab285fcdd32b5229ec53a90bf15015b6eb6d8a46adc3174428b86050a695b5e7fd8bed11865b5c17496e10c2a18dc059859108622a1c46089df1a3e29ec53e8c3d15015b862c796c9216e02cc2ec85d300724bbab6fd5a91ba65b52aa8d55119dd5b5e53a8ffb17da230cb7082e914f65b7cb6b858b0892003c1728a871a07290c53e8a29141a340c53f56df9ba65b7ab6dcdd32db62942b70cffb17da374c461835b18ca1b7cb6fd6cb2b525b52b6ec81309d64dd2b6dca4d149e294cac28a44adab2a0485f8a7aa0cb419451c56cb9ba62b8456b8aef15365614574541f837e1a428f4c8e1212d2fb653a88c305e20bbc17482e31ff647a4a0f859f0b36021cb6a863702fa5b2c30a87f30d16066c5f656d995b6349c54856d58b365ab430287f31ef6546421385d907e6550a5f6d6d5147e2b8452c8a23153628140eb8beca83f230c7fd91e905c60ba417782f1283e5b5e30a82e9150e5b56521947394fa2834a398a7e939f273c40996cd895e4dd2a0fc00f0b16163cb6483f307ee02a47bd85d10bb2181c71b817b0fea507a8f4c8c305e20ba417186d52d9a167c2cd808723ea5b44b56863702fa5b4c5fc83a123d15b4e344881308364dd2b68c607168e2fe44c656cf8fee4ed2b66c6d505e20bbc1748e45001e0d6c04396c90c6e05f4059859107e61a24b65cbf9101e20348f456c98b16163c1fb9673a16e1762b05c58b235617427fdd0271ff54db615a823aa697139c2174ffb950a0bbc178800f09763fec591880d21a53fee8098ffb1ad124be49795a28407080c402508da11a32b21cbc5371a1e251c60f8396a593313c42a51d98972175a8c8c5d10bb2041430950cbace62a12856cad1159a2b545479221159d3fae17182a49f9f5ae401e48c58eaa2312702c02b00521d9a6b5d2a114e5230e3f382a505c6230a657c02903862e0261bc74923b22dde34782310d15230e4618a76925f17341c148c394fa1f9c152892f118630dc53a8a85195e20c45bb8a810ede29fa657c5370cda2a1c31087811fa23f3c53f8d352c620fec4a391810af224e434a88aa986f1db4419882d195e2bbcad48749186d32be416876d0cda1dbc3bb94b9219630de61b870f0e2254d412c825f1691230e53a87e7054a230c4e889df195e2a142f88ce9150e2ddc53f88311ad62a025bbccb329be1eb4b0584b916ee4db438b4cb3ad6245e4b5d803c995f20b46748a86986f1d2436986891413105c8fa48c394ea24bc3f382a5127a23b462d8d1f145214dc3368eaf14122a1c310900b195215e45398431196628347d788c313de4ac45218337013a075c04d831b077a435a461ccaf1186023c61b4cb394e61b4c0458e0513de3fac2d38833215a0fec6594e05812a5b02504ceaf145220b45428cb30be232bc80e89ef1c0a28344188faf150221044518909141210ecb4a86a30c3e4b22504d01d1d5e14dcaf5866d141241cc29289ab12d24d2a702ceaf209e29cc21d96951c0a1a8c30f96c29fd70d6c00c85a71c5e42b424b92c1084200e42984eaf887a3faa00bc85f10ce005c0d382149b3710ec7574a098cda3ccc7d78901141e4ac45044d358d9a422261bc5ef1e6524be53d8a7714fa24bc5408a7523222a1c7e886210cb214dc6cd843d087e1f9c1528c371a695b1e2f996c582ea194261bcc5b1a3e402c61b96c396c65b061748a42ad7f10ec6c155d192ea2f1cae85191905a4642b5ec03d2d630bc4b5856bb85de5ae601b863b2d6a47cab5bc5a7251b)) (q (ReplayFast.packedGroup 6 0x11248fa4441804620c446180230c6a009441684410fba4bac6e98ecd29b229d453e8f11243a29ca788caed1532561457344419186008c31a8025105a3f0c78896ad0fba00f41e596b11c2653646e98ecd0eda0aec7a090ef0c26136c67184310d3a260468f89a51dc64bcc2208aaa9f8700e45ac96bb2cd13c4646180230c6a0ba40124ecda15a2a823eec8c3004618d4012882d05de0ba4b5688951d9a3c443ee8f871f9d1f7646180230c6a009441696ad112a1f727c3d17906fa2ffa788c82d2d621f763a287dc9d9b230c0118635004a0ba4177882d0daa10ac692801d1d9a3c4401d81fd2d9d3c4601e83cb1c264af415a92289d9b0bbc01c96b92879305e51a8a3f147a4c0c5194b8995be288452b81d728a5260e55192c915491f7617782e3038a1a2ca538b488e8b13a43b3460f947a295c5018465867234aa220cad515da2a6432c921e87b30b540f4823a8047110401286150046230c1ec88330c1e2e243a286cd0fba215453e8c17066a260c2cd924f011616442188a871d8e277c68f84649cf7348c7634c179d0e260e52d8a870d9a260a3a2cc170db2007c5438a7314fa1d142cf83591d8e278c4b489df127a2a1453a85f114f619442048171281e156a60bc85514fa2a1c3a2ca75150a296c52189ef141a0cf43a247dd8d9a1d043ee868b0b360c0c4a94b898c1e008c1ec88331186110401286150db62f1435283570b362a1c53a801d28ae3b1c53989df1b7a0b947a281bd03362e2453e85f11f0e29ea5c4cadf15aa19645c4460f85c20f6622080250c2a008c1ec88330c1d1a9636d842a8c1f2a1c5428ec713ba2fc4aac43d9888216cc1ec860f1066008a1ecc8c30882009401194eb0c6e18cc36d835107b21fea307cecd150911965218a0d14fe075c60b444185c60ba435280231186166c36c87fb106611941ae84410c1e2a145438f110c2a39ea788c59b0db21fec41992c50b1e162c066844d08923f2c29684bf2321183e36c82f105de003c20b8f7a8883230c352859b00461b643fd82e908ca0d74419860f05de110465bc98923e52e360d58b8c931312ec661879b22bd1106962858f08820d2a352c2e3150e1a944c482e914ea11940118a7d1486283453f8cc90d9a530c65b49898d4a1194461859f05d229f45218a0d14fe28a43c08661066e075c6949473131218544798e470b1d332653989ef141a29ec0648a288d4b008c41988c30d4a11941b382e91e2229d42f88a7d14e6283453d8a2903563322788caab15aa2a64204946e9cf729d42f88a7d14f6547453f44659186008c36d84650b3610ac17482ef1cf618dc1788e1b801e02cc70d4e7bad9247ca232ca8705c61192671d5430bb11196174846519c6008a711ca7f19b629ea671ca7d14ea230c36d842b10662a142f88ce313be24f453d91091451338e5218a7314f628a472d921b2212338c39c893d103a312488b90008ceb072c7a24465950e230c01186db085620cc174846508c6166c608860f0cea1854460866d13c625a44ee8bf113be24f453a8a8513de29fc51485f110022014b638cad00d20e44394853b0ab63616013890f081d19d62c5858f2d921134977460f941234d2232ca7d1186008c36d842b10660ba400e86750d4a183c65b89df13c625a46c286151a3e24f42324d858fee349265bc02311861a9465b4d258b16163c8d596728d4b34d43a0953522265a2466185d88c1f008c41988c305d2183c36d842b003a19d465b89df13c624f468f89690d4a5ab430a84659ab251d423246a5a8ea176c23286270c4a29d452189ef14fe28a4656866126c21a7a232c6510c9e29d45218a7313de29fc514851d195a05cc330806926c2156c23286a4996f21f430a80231066230cb5688951d060bc47118593248a0bbc00785d907e604145f6c7630d11183e36d842b003a34d43a0953522260bbc38781fd0b0f1f5411d4023950e008c2c38cb70c1e230c5f680250c6e185476389df13c2278c6de8d8712d22a0453e8777189e296c7628a7b24d636542188d2514e6166c64e85909a4b3ee432c85270cd6349c5c48277053617cc1008846996f2a1c65b8a809997125c24a84df0a6132de53e8bed0b0e008c01286151d8e277ca758d1f196e20eca538f111cf532de41d92ff1cf5183e54388c30b3e008c2c38bed004a185430794eb06b21fec5408ec713be347c6de8a7d1cf60b9465b4c4fa9162a84627926a996f29ec61e86592d39183e5f680250c2a161c76389df1a3e183c01188c30da643dcb20883b196e36b4b1f948d141653e45204cb78c661d246e58e99032607142e496e28c1f2a1c0118bed1186183c37294eb10ab0d64632460f8b0e2fb401180250c2a3b1c53989e11b0e007c29988c30b3e0f5431b885506b220ec3fd94a705ca3c441248ccb0c1e56a429387c50f921c6416288131a8a0e941d184eb02f6567407495dd01cd21562c38bed0046009430a8ec713be29cc4f189691a3e007c46186332c8229d46938cb710aa17c469248558b3e21543fa9464996f36b48fd48558a4e349c2ed865502e203a40738f7d014a0224015813d05e6420c65b40238b0e2fb401286151186008c2cd86df15022a1c76389df11da347c42a8a7b1b0a0cd43fd485597da161c46180230b36304440f8a870dbe009430a8e87066a215441d4d8594fa30f421885910116) (ReplayFast.packedGroup 6 0x1cb487849cf89ca10ba4a4c2ef004a13844e786c1180e20cc66487951f5a10c46b4863705e2003c25d870f0e322a1c4a48a749c2320045424949950a252453b4d7f94921c9c2bc4d699ad200f2664c025139e0b8c41984e11afe00dc178800f19920fdc1b588951d06098c8854cc9804a13844e78d7f021605b431b88330d82301c30a86af19921db42eb849b1f62522ca8e881913ba2fc443a8a851c464c1a6bfd1f30d82301c005959c980f144428a86ae939f0bbc012883b05e2503c270861505c60ba44e780370c6e042c0b6800f180e1eec6bf94ff0d921aec363843107ee0dac2ed860526ea442c11f9147155a38445744c07925e301a6bfc83b05d21384a0789cf0c6e0094178800f006e18543dd82bf0d6210c422583f703ee0dacb6885db0c0a4dd4885823f228e2af47fe8aef1afe2a6a8a3d6a114f6277c4ee8db518b621d4acb9147176b2ed45525597956e52842bc49cf804a1384178959d001e00f43248fc72b2e48e44e78b6907062d1cad79374939f009417885cb0b9e273c1fc95e989ce3622ad7c4af0bad56763248fc728dd35a63d5825d1ad21c5aac2c2b505621ac2a97c2b705761ac2a07c4e1004a00ecb3c85110a2a1abc364940ea9db28cc5588a4d0f6e27e2945cabd147e29643db8a04a46f4a2c539503fa9da2a9a7eac2590e8e1c426b3d2371fa926fe00784bb137d34c60868d6716ad138617784e094133a0c2e944e1804a282436084e10f3e516c35785d908aa55e2270ca091066138401286c116fa05a40858d31076255dc2ec85d305e2176c00783f70d5e2f843b68a75291640fca8ecae915ae196cb2f503f903629dc53d89df13ba14dc456866f207d522e36087cd0d1134c601286c11a620094a458b7ca87f1c6c50e4a0985de282290cc50f0a1633da504c4e114120bc4a1f800e9acf48646b34a09941220eaa45c10b29152df6a378c2916fa1ac2a45c5d91ad312ec8f94a0989c200941778a0885830b043dd43c58cb61bf41e2881a94130bc450482e906fa174c2ec86071ad2003c1fb951d05820af435b4d699ad2003a504c00f1d9a0df430385d91ad20fdc15f44e194120bc401286c109c21e7caf486ae89c30bbc2705079816e370e0bf816e89c320cc17880250d82370c0078ecd19920fdc25385d90f4204143588613056213a427087e09d9b17442e9810b20f251ba6e1c2f11d9a39a4007810517b533264198895004a1b0435986af0f424af4131810b05c643a25dacae329162b3a58cc455162d28260128a09163233245da82f1184e4b14a978e6f1b8554be0128b19176a0bc450492c51992309c7668dc385de22540078fc707f2136c30990ef2472098a5dac025163233245048bb508b2162c2cd959c976b181449782e91ace0bbc8fa8bb51f8e370ca9782be99932d5c2e98bb585d20bbc7e39542963356142ed8025199200ec01c95af0d8e31843d49369089e2824a078b7305e22c641fd8a7f14f6196c5da563f94f629fc38d8a80ab5f3324012958505e256bcaf4c455264556be504959d007600e48fa8979258a0fe2acec025007600e4302842f05de0bc48fa966f08aa25e4b7055859992530c8fa4fd59faa2a4aa61c03b007225e42e84ecd9d9a467c01e4cc9999220ea15fc6b30d5e0afc3dd54758d9207ac3594cc9a8ea009417491f519921b1ca39c44b2ab93326a39892f004a47d417786070c0a359c504947505c60224174801f085e530ca9783f7094e176401b942502f61fcc0708cc8aa5f2d1c49783f90b9a2da4a8ec7bb29fd530ea39892f004a2d1c8fa8a0928ea51f430293752a3a129ca618253056254baa76c7711549384656b865b1c2151ce01294ed0d8e51caa76d4751412007c5ab802505d2174ca3982e30fe60414a1287f501120394664ccc914e951d6a3a80250d9253b449791f50896547435981eb094d24be3029375168e181c5918259125d53b601286c928e5342653a8a77150e28a452189ef0c423422a39c5d10ba651cc8fa5475804a1b2450494750c0e0bbc178800f1ad253b4a8ecb4707ee17343578b690f7553b601286c9094e07aca61c6b10eda529e53a948d94f629fc32d96d4a917360c5494d69964635a2a3ac6c916ae338c2e885d328e70fdc085946f8d664af43574ce388b62dcc0074a09804a1aec50482e905de0bc40078fc70d661abc671955d03d6143c25d87ba941320ec01286bb141200ec9b4945b281e5b442e8545b8a1e142c357540f85d248429b4c6b10a261aca504c02526d21aeca078b4714123c42a29d6d1281f174c0828bf917b21a229b4c0250d764da4a0780250d7618145a382e91e2250f621395072ab9503e5ab85d3020a2fe434586892da6541c31686b2a6d3009435d9303a8065b445ab800f26161d7cb6950d9a1b221aa977c6610dfd4bae25784eaa59323b43db8a28a453277c62d92289a07340c53d526b93be493e62d924594ea48a653b969b1485487e1778f7aa43b4ed40cb81fca4372ac45478acd149a587450b51fb95762aac56a8a99147a28845018537119947a614881caa32302544f7518f801a3dea88bc25921ba1c525a0cf1116821a22393c7271491441e01684dd169142fea768ab2a15b57a453e4fcfab524da440d4f118d1a0a443444ecda3ea230e01b80392d6911061ad8e44804b230c0118635004a11042cd945b0fbb))) (q (q (ReplayFast.packedGroup 6 0xf0e4168a851b46030c1e182ed05d6194c4118e9b001d194e0618d330ca63dbe20e896e9b47030c1e18d331eea1fdc6d18823135a26c4b2c4da3905a030c1a6835110621fdc6d18d332186543c74592430eda176c4738a5b1ede29ecac696cea26759f44bb8a32a187030c7e1c2ed27bd3dd61e180c305d620b44188f750c72208c22f8fc31d1625b27e1c95d12d93dd641880c3078634cc6d18f750ff6430c1708fc2a187543c2ae92429f87030c6998da311f200a496b896e9eeb1b945c581de9b47030c69988310b4a0d4c3fd86e503be18e431d8827104626b401e965903d2481c9ab4d33879232ca666c8f9037e08f41468690971718e431d8827007a07a419982ed1d51060617080c3905a2a1406181810c6a43043ee80c3030218d44188fc3171643042cb960b2356176ca728e130eda2a04539941114fd31661f9950e830306046cc8ccc878720c4b4d4181818620c46668a8114ee100453d872d14fa196452185a106ce29fc178876f05c628a41e19277141a4a349ef83fb082a59ac4bb8c592186003c1c985f5087a150c0c08b34981336f46044ccd818620c4b4d840185de10045c5d6b1007a2c9631c87ad138d250e0bd813726a1100601c96b8818720c441680c303be10042d2819f0ff60d6c5148a8512862e0c45d80cb26aa108c59249438802030c0ef85a50ff60d6c418882d033e28a45428335164a368c53e8a8114b629dc5218a0d14e6563421d85272d36250c1fd8467123624645f88c1f17164d1c81182f905f63334020819d0cc62102592d2e1150229f45218a7b1a662832200c0c303be20c441684010b2e2e0c45d90b71fda174c2ed932d150a135c2cb87fb066a29f45408a7b0cb21cb44bb83fb0ad6126402d91eb2d9510064168a850186077c41884010b421fec19a8da3164a29ecb6a8a7d1502296c32c872d14522f7493992989b47030c0ef8e02964b168406181df1062006c899954909ae17442ff85312a3e45e2200c0c303be20c400e8a8114b6290c5398527164a29ec2008c5526da28a4ac6882b0aa21db4700871d14fe45e43d78da3265600f2200ca73148629dc4f78a7d141a5ad43f18400964b20c45408a7d14e6296c5218a7713de007406186590e5a5ad47ba8b250c46187c3b6877b10e620ac81183b12a0a4b244e8536da6da0594a2181bf2a221d343455511aaee3c429b6d51f07a630a495f82b30fee08dc0df944326ae5442995c0ff0212437499582f2a57b00f495e936caa0b077c1ab92bf006e4ed417281fca57f547c1e98c29257d030e418882d0c2a18e431d8823018616940cf8a851502296c5218a2916b64a3450683371bc6366453d4b5b94b629cc293854d0bb615942b4965907ea01d403e95691efe2d6c007520784aa0b441614d998da6380a5add0dd2bb12bfe03a856a833f1694903807f06b254142d2835915fe08c43fd40c3904618d430a8831105a36640cf89b12122007453e8a8114b627bc53b8a85148629cc293843b1dca251c4a58c5b18f225946cd846708d6195450683fb018631545ad419f94fa2a0452d89ef14ee2a145218a7b0cb21cb47ba8a730b42067c50696d52b1a28a45ee855113b649ce4e8805b1b7a49cc2b5419f8cb2345c2a19603012a075c19e8575063e200480f88eb0bea25d40cf457593a22fc462d85751dc9366631c86350c2a20c44168d992dbe1b54b4e8e038b424cb26ccc82d1062185431a86392dae18eca6c913303fe36642d086df0ff60cd453e8a8114b627bc53f8a8514f628a401e958d0ede276c14b8e011c0649dc0328525108d5b5eb6b96df2daa007462a56df80365b7cb4e56e794fe5b8e3b78a7cadbf16843699091240a17fc29856d7a9b244cc6b596d58b423042899ca7d150227bc53f8a77141a290c04a833d19d6075c89956cf8e5a3802b65ca5b253228a2b64c95d28ba003ab63cf7f0e2d35ae5408d6b14fd5ad653e89ef14ee29cc5069679148553164e88cdc8ff310747bd87f927bd431e8e283829b33185431a8d99298a431c5ee56ad95f215b2b4ed4c52d372a0453f871d1ad729f46b58a769eeb10ec5928ee50ef61de44a38c5b17e225947fc8f74ad131d841185687acf210ec3f18cc0acf310ec0eb833d012a44cc66656738f564752af9c7a92be559a622d946eacbf2dfc7bd81c5005a109ab20d45b07ee51baaf4c0252bd208c2983c4bb25b50f1653f8a7b1f9a0f128fdc7190d12536276ec7ab0e2d359e01289491ace18ec1e68e25105a0bbc504c10b079a18ec01b82e30ba6282444a96d69acf252441882e905e2359a6ddc00d007a116c3d98edc9acf25249838635017200946dd86c70d92007c35d86390c2a00f4b58882d0fe61fd417194a52d0e47ec53f8a7529b229ec6b38b5513a6336a6b3d1e31ace283c0d58a2a9b770bbc1788dbaa2cf0d640fc50e983d63dea6ddc949105a252498386352c8202e431c8025007a1ecc1e5800f0d5e0fdc358952f05c607ac00f90e922ce36ea874d0e90bad459e0828e37281e437c8b3564192924c1c31c8025007a56be3d9800f08961aba983c2f1260e0bbc01286bb05e200944a4948b007a2524012800f163220b4962548b87964c82983c2ef260d503e0828e3702f603826ddc5ab1b754c1e4a48025228f003c7418b7d264200f2741c7b108aa1aba6b4d1dd0fc1352e6a588189993) (ReplayFast.packedGroup 6 0x26747e494d91a6655a44a182ed211519f633e8a64a1171b1c845899c8cfb4b7c33e508b807a51bc35882e700ae11d40f591b506b934ce19a85a10aca15ac2ff805b0a6212648f596cb150931860e485a101861b1c41882ef080234cca45908b00721ec4630508b9a6241e6aab85650bfe003c298844b091d34ce06182ef03921b1c31c863b007a0bc4ad742dda82e15920e4c0c30d26072431a8b832182116422b882d10620b7467187a71c4a4e741eb832d18522df44388a851502296c5218fa3141a5a7c5144ce39fda12fc7fd802b25a90b7606186352182115c22c82ef0802099e698800e8393030c13381c90f4e100467186390c760b7401e950724723d34b634ce38f4e22e67129179292e116c92c86af29520af4a7f42dd8392100406187a70c7218ec4d88dbb0ada3df4029908a8393099c06181c905ba1aec45c8d33083a3f0c8bc8ffb2a0e59a402c86b3006e338c9084fc38c7218ecb344d339e221a349ab8303032615b462cc05305e522e606186bb05de20b417182f1001e1074788868d0d123dec9ab8217252a15b48b18e0501050b764188d3305ba072413380c30fea22e462c950f00160034aae835705e522e60e482dd1a663dfc06186390c76541c45c8fc29a670b747bf81c901861fd4699948b2a1e3dd674184a69a67072416e87f50186333631c863b1a6522e63008761046251ba16ec8311172072413380c3199a52642b2856b0ec24d5c7ba819f06b601d41d482f30332064c14a82dd007600dc6dd4f75999a15ac45c81c904ce030c7ba9179060a4f7c843800b1ff53dd666685650bb6526430a9132917707ac35a48b99062072466694990aca176c45d819f06b62a1454088b914f522ee66681c904ce22ea666c7f7039122ee2b5820b06ae3332105c30506b9072606181c904161aec5f5841d0aba505c02c800f032e4da4a8386b28417072406188311efe3dd43fd882d2d11072606188310392082c35d8f110d124d5c416856d0ece13747be420b8392030c41882671176007483c917904161b248a9914d105a536454091c30eda2a1493b85db0ada174c843830b047a0b1453d87c713464bcc53f527787b6274c939cd872433339c53951c3905605947fd85d921870fdc3574571806e20ac0b28ffb0bb200341fb94fe841720c483c81c90ae24bd4415882d0eda53645408a8514f629cc1058a7e8ae320c445d85db0c02536454090c314ee2a1453d8a7314fe27bc50683db0cb6149c00992e313a215c448e514d8186099c8a691798f6252ea8a6c03d2642451e3f98b7ca0f3185483c94990aca176c899ca8121872a141ed8ff713a941e606188bb0c7218ec6dd8615039241e41cc82e71d76003c41680c30fe65364b2085d70bb62a0454290f114e541e606186390c7636ec30a826705e6002c01e845b01861ecc133882d0fe6536435a81cd14b629dc5428a4313de28a45ee83390ae9072606182ef03921aec5f582e31e2216941788f7b26ae23e441193f328b218ec0f5803c839320c445d90792186030c31c863b22660b8c17880c305de072431d8615269a003c41687f32c8254bcac291471caa15b28a3c76129b2176c9ab8295070a2a14405955b13a944ce411803d21a307ac43850799062099c45d801d21a20b8c06182ef04ce23e4178882d0ec200a40e49571291620ac3d8907900794346061948b0d9220c49da81e705e2003c8688e830c063b32868d147079a41e60859078a1870b8c666c2f127bd22ee06186930b4a067c81491530ff652642b285db150a2a047d188b994fe28a450687f98cb64532133c0c305d6099c3d382ed05d2003c25d895110624d5c4168e8b2ac5099e175826706a60d441a688b905da1fe400748b984ce030c45c88bb0c72541c6664fc38fee5962666d34d0f663eca45dcc5906461fd435948b9869a0d4c3fb8fc284cf030c17588b9003a099c35d82e105da003c20e8f7b17163332133c0c305d2099c7bf956911763dd62ae836b163e1fcc699d50728dd22ee81487fb13665a22133c0c311720ba400e88bb04ce18e431d87f310462d6e97d803c84cf030c17593870fe620b4418876112520b7417083a904ce23e245cc0c30b4a2fac45c426784ce54021e1c3c325b5013677187c5145229ec6be804c925307b49da48bb85da0b849ef48b9818616940cf90290ff620b43b082310ad601d417488b90c2a18e431d8823150a2a045ad8a2891734e1c0c0882b07a2194e96d803d078725e490c800e83034e1c3d886a927a600f2061c0c3030218d449481810c6a030c17488ba8303030c418882d078616849c58d99117234cc1708653066a0d4c3fa938d03020fec69b8b210bb6239c542913314b629ec6d1cde3141934de8688cca8303030c32983530301194e06183c31b3222e417082eb0b421fec329863b1046250c69b8fc3082a25b269bcd37082a122c007807501d134de4d885649173030c1e1938b0b4220c441688b906a60d3469b83fb05d255a42b485db11ce2a146e9897714f522e6418882d0ec2030c1e185a10ff608c42b286530c7218ec2e4803d05d234dc45c8a849a6f030c0c0c2ed078616840c093de917353642d087fb0ec208c42b285db07b6274468f8dbd05d60a5c2b58dd3062e067c03a8a7b14fa003c53b83df07f20bdc21885430d3a1a848e1927f1a6e22e2329c2e903bd)) (q (ReplayFast.packedGroup 6 0x30c0c082b1021a20ac9528bc125ae48bc97083cf0ca54b86415917916f948be00582e1245d4b5e54192d1a9264b2677d8bd4a45f20ac1e99179057a116c35a4bc185620604952810d245e2f02952c039238548be415922f079e07b401e850b0d692f06158882b021a176402c8bc0a45f3f4c1e945fd81860604158810d0ba2126c7bf8e17245e4bd4415876d0f3a17f2583cb07001d48be2e88f7f0ba6030c4179111061e276402d80510072470c01684bf0eda00341fb82f31606013438c906510260e1477c8ae515d61c6c5694ef99df62e4a026d44b207226ec4e089751b0e01320c0c1810d723be466ec601064d2bb657687e919b93be60c091d50562043406185d10ba6016497a8e650ada159441586a923d6003c2d78ef901b24f4a8f5c00d032636ac26e868ea3ab1a0411851738ba6385c73280ff2acd45162e8803b006e37447324181856204340618181105e45cc3eb82311d724bd27e4c03902ca0f447fd85d9001a0fdc8a24e018fd22bb64dd89c117e2361c4008aed19ce2a620c0c0c32b1e06025b8cb7114f5060615885d11efe126c061810d1c2e06042fe876d106f4bd441545fda9b217f43f48a9715d62bc45368a3b0a4e0e2c70045fd9376270443a8d871dc61bf432d8ad119ce2a3a0c0c0c3056217447bf8e170ba60434a4c91112a824bd42d7805101b2276401c882b005a06046ea84be856317f415886b918c10ac62fe882f01863ae42fe863b0c721e7441b803d018620bc7e9810d21e2116c35a82b11f9210a46d384df0fc143c600f800b2c821abc3588f7d0bae0fcc0fa8567021e509470b835f0b5e04bc06f48378bfa20bc06188371d73176ca964837a69a20dc75c8da704613ae631c863b1b7620dc00780c3021a48bcacc4837818617f4417863b021a002c3b4883715051da611894170ed2043a41bc0c30bfa1fa44dd8bf10c7218ec6dd810d1c2e1b14061882f0f3a18ec3ef88271d723ecc54283db038e1ffc41b967a9d73002c1fb86ab0bae0b0c087802904c917f606186150bfa318475c85db0c0243c27e9c7b323a9318631c863b1b76318420e8fc29d7317f431d8639021a3f0ca37964107e6558a2fed34d018618548f585db0c02043487886bf0c7218ec6dd87b31fa6116c0078fb305ce3ae454b8aeb15e229b42fe8a3a9d73520c4dd89c317e225a4a998eb89fa743c420e92a5152e2b945758af11a4e1c747e952a5a1e24a943f489bb17e22004a9987192a1543c6a6c92c9152e2bac8788af0a5931fa44dd8bf110024a9657689bd153147ae31c863b23d600f293bc71b254948be917856ca3d71ecc31c863b1b76043406192772592116c8f59380a593107477c856d1f660fdc7be5277821a49dc06186390dd61d84af7823108b60fdcab152778f6618e431d8dbb021a030cab983232bde3ecc3758ef9001e47ae02980592d593be6005841d1c2e0bca191d46707e60fdc7be9110821b1004086879d1df20c8c8b983cd29160ba4362803d23d6142c90886b6a3d7043477c83232b4e45ca8b6cb1900793be6191810d0c7218ec6dd8ef926ae17248f9879d28ee4d3412982d30fae0b0c11886ab07f13be631d86391b7647cc086882f06461b1435c879d018651dc9a687df0fae08c470b82e9229a173c1fb86b7056e34cc1c18d69070a3be43f4967b282a26ec51e8a3317e2333a8a6c3f90bae1aac1c082c2821b030c08682ef2b1e0bc4a4585d328b25792086c10d05e2030c31d86391b7614cc007958f083a15b42b285af00fa20fc7bacbf910265b34b6e410d8c720c8c06186eb021a5434a19410da69a030c31d86391b76563c7ba800f021a5ab4899d22f0ac93dd606183cb2b1e0c8c37581eb0f6614ccaf783f70bae20fcb6e83810e320b0c1628a830fd227046c38a8119ca29ca666ca3919ca28aa191c323219633347ba50cb883a47d27bad48b2a1e3dfc7ba4ccd999a0c8e191948b21961e7441583cd007a3a0c8fa50cfa8b617421cdc39b1509432e191948b064e18042e985d10216516c01e508ba9b2337654b8aeb29822bc2191c0c30c7218ec1778c6106461e7401e882f104e33747e450798a5e1f827e4ce1723ae34cc8658a7a9ad32b94569872315e134ce5418a7b14fe28a4a248a0c99bb4d5c2ff85cb04a60b4c2978d690705318631d863901863c44346946f263207149a68b7b177707ac9f94323864e0c8ca4c4327818620fa191c0c30b5e20fc3008e170c0218e431d82ef018615b403a8533104600f400796410d625b740f5871928962a0c53d8a7f141a513451441c995a626f454740c38186072419186351b650c8e0e485a101861b1c4168fc9133a0cd44188c61064e1e9c35786b10896113c1918197001e014c17380570ad615a423a89b11c4a0ec4614815f01c22a0454292d114b629dc52189ef17ba02548b689d0864f318406181c9133a1b1c8458bbb0f6245e49ae832710552eee84581c9018616847e486c7105a20c4a6c8c61133a34cc20a8ffb00b21684363899d1f92536469995690ad2176c20a8ffb01d6338c6e8833520f24b6c175819702b60b94359843108ea038452d8a77150a290c53d8a7f13de28a466e958d2d96531432d805d13964b8c62d88f5219e2eea845c1c9018616847e486c7105a20c4a6c8c61133a18e431d88231a661054845800f032e1ac2845c5a10d8e) (q (ReplayFast.packedGroup 6 0x40c4024809d0fc613d4adc4cbf9dbe294a600d6b126992bb60de823680a301440c0c0c3150501460868181197e01440ef8aed0c02030c41f8c01150932fe1718aec98c3149c3b789bd0a4619ac69e8b3b0cae2cf414d8439029a2c42576c0510c02176c4e380c300a218049ab85db021a0c9c0d482e915da318417782f1001e10747884c6195f630867ac87ec980335d45fed3570bb632bc1ed4aeda1260142343c5db138d0cae57d94f10fd901460c0810d0ba2174c8d580510656582c2c9859900aa058c01e90b705d65162195c687065606042e88dd107ea57b44b7951e937f28a42e6c8f723e10cae343818125ea030c195882f1c2e04340d486870b9a06042e98e650ada159402d908701b22a145768afb0fda26ec5f88c1f137e0f6a576cdd327a620ac0e6876d14fa30043f44a1f983e2fc45429493137f4e3c0e341b983721a2a343c32b0302174c08593b706fa0604415432b80a204340c085d12356174c4df960b0b2616640b18cf3216d0a465fc802f10260a3c345405180a206042e8803b1ba200dc73287a5079620aa028c0c3107e00ec0c085d11ba200dc2e9810d22225264732813100a20b8c04185991e8506060618a830302043406181a90c720a442ff852f26ae180c2ed882f269a1e9416987e10ec65492148c0c31506060408680c303520a44417863506561734a0b841d084a18ec31c803d0c7214bc50f87190ec61a1c081800f05ca2a1418087ed066a3bec0f282d50469287e3d287e105a600bc08194388b9b15b42b28f7d0b5e01f45a0432b8522060441780c30c6a18540868a1f07f617341958a7b29f629fa510d26f0fd10cae3f489c113722d7c4a282e10655287e70b85cda95e2a12148c0c315060a447d894172446173420e93228b9b0b8c08282e907f6060408680c3035218ec31c8afb0fda26ec4ba95830b9a14bc017934d05a61f8438c8a7d0ceb4b3453d45cd88324c8a148c181021a030c0d48635052215b42b285af00fa2fb2195cdd315be2aec54c8ae715aa295c21d8df7184234e4a698c38852318d40618e17030204340d4882f0c7618e42b685650b5e01f406c80d7150a0ba452185cd005e17342978afb0fda27045af8dd32b060cac16b823d05221f822e6cafb0fda27045af8dd3005a0bbc33a832ba4360cac3918d3286572b6455a8a932c3a286a0c0c635021a0604300969b15090606193832b0302030c31a810d2ae616bc2e683fb143e2a5c55c8ae515d632fc56e4a1f8c6a26fe0868f428b9b385c2b6807d2acd0cae19381810a6618d406182ef06563ec420e967e865715b42b285af00fa01d47ba800e856301648d796ab1d750606061810d0c6a3d0c5728aeb15a61c6c54b8ab915ca2bac9508adc821b043431a81811c4a0ac4a4b832b137e173435c8ff10aba49224dfc10d03020cac4e48635105e389415894970f4e030ca8789bf0bb6180c9ab85ff1cd214bc3888deb0502003c3f082e70d8a532c4e38ad315e2287c536956f1475271e73887e8937f4bd4712432b821a06041588635065633742e6ce251642174c97a816523aa2df2195c181021a18d471282b1292e543c19542b18f4e18d4a4589c717f906060868635056206043ce86b91c2631dc9528b7c83030ac40868635137e060451093570c0217345e08f111fda15742c745cd821a0ac44df87b1030218d4510860101864d5c2ed876d23aa1a9c99d85930b9a4f3c69681c30d1e1c64576493392661f12510c5d10ba6579c8f580591cca3f1cb1b49bf856204340c08cdd1c2618d42e885d3228a4bd40b2803d23aa516a0c0c0c3107e18040c042b1821a18d4158879d1c2626fc01b92a50d8a3f224dfc10d137e0ac43ce8a2118c20f0e31a803b08b245e491883c298c3384c61486030c6a1adc22b8da91ff5288615889bf021a1e7470986350ba23dfc97a49bf856204343ce863529160ba45ac803d08b2164c2c585991b4a02cc00491f292f32b5451e8cf9144123e60848ffa856323e430080c329b20ac42ed897891f30ac44df810d0c6a17442e98f7f1cca47840b18be10b1e115c00785991b5600b417288f8856326fc08682b10c6a4a946308e832a1e0c3c1934c618c6a4a94061803d107e18048a249bf821a0ac431a80c3137e1ec4698958f05de3b324dfc6352916030c5ac883f007a180486742b18186563c15849798eda2bb2158c10d0c6a17442e98f7f03020ac435396372a810ac631a8836830318d42e985d129162d5c0858979264504360c087a705620434301960f19ba0f94a838c60821b060408689bf1c4a525c3d38b2125ea116c630d1d50d5d26fe0c087a70c7218ec4d88c611d36116c9c091d50bfb014c2b642b183021e9c08682b11c4a525ca87832b1392116c92c86af18520af436287d702ca0f44388944304ae07da195ce2519ba4bd2158c1810f4e043406186390c764d344d882b123ae0c8c8788fc286471e9c75584bb08b6496415b87d70e210ac631c863b1b7606043d389b1269a0434061832308b60ac400584bb137e175c0158eba86475104a3742b188b60fcc19194988303043415881810bfa1e7441592a50d620cac97045fd8bfa0c9a5e0d45b1ba21a247028b408bfb17f40c082b1021a030c30085d122e6516c6e846538f3a20fa2fec0c30bfa18042ed86530eda1e7484594d91c01194e2fe86010bb6) (ReplayFast.packedGroup 6 0x2bfa112ccdd04493dd601c84b925b536fe1b08234844b089408692431b7e3aa4112c0c3044a20fa7acd29914b53aee36b938493d3585498989e89b7f51749cd4c0195f627665148a5b246a2a12112c63b0c7218d4086805101861804a4c91110b4630047be84bb096608944ec8399164635124ecc9d92ace04f484149d980b618544ec887b950621ec53e49d985d6572a43dc7e91372251459789bb183e2bec53d8a5b145246845218a7713de3b9421f87b71a1e10f46df941a844b1e9c029800f007a4e0423d8c94821b060475d810d044a276406180510846107c41f86010ba61744acf887a9d770c9c4ec8225021a18042e8849b2222014497a9195105656b43b682e106124e2440987190fda26ec43a8a7b14fe196c37e49d9818620fc0288ebb0846089408686010ba617446e889d9007200a46d44edf8d7a3c42766c50b07ee3fea75dccdd021a3aa60288e9baa763d7a112c2e30449225e3d8803c844b3374086805116ae174c0828bd9236d04360c0810d0bb61804b26410d821a08941938051084656b21b2c36916a50896193810d00a2108c2b690410b46421c2eb86350c7618e406188271046225c5928365097e002c00682f314fa2a0453f934d044a07a43b78661039a3bec89343658eba1d82112c4230ada41042d190870bae014cab3830f1d5200a425f800d05e6099419982c306ca08b4112868c964b1af4346931b031e2c9244bca8114fe0bc408680512082168c211856d210e175c24d863b10460bbc5928827056208fc8e2881305d21c6444b40c5818a535244bcafb0fe226ec43a96e30e0103164e188971376307c57d86d7046a08ec0cd801114860bf451789e9012a0312158c2f105612c9635e931b21d24de243dcd451bf236a2086c18110460432343c4f722690ac62b2856d0b46421c863410d99ba1a1c17380c3107e043431d887b0562505a43dc0510d0e043431a85b30ada3df417094c92712126c30a87f11376270c4b48a7b14fe296c32d8b2510f5337e1fb8ec890f7196c43a897508c60c2440987190cee1c0c125854b05ca003c49683df099610344848cdf10f52c96496854314ed1346573865b15a9132e26884cb0c9d1e6622583f88d0f0434343879912070164a0b47998186002c31c856d1efa12fc26e883f0ec337b44094687821a18ec028868707f61054ab49417001e15a475d91af08e237e4a5488131ba652b2343c051018615b48db813d1bf2204c41f45ff8dc6479a2b3cfb305e50c3e015841f236d043631d8639021a00f2180c5a30acd0436061883f021a0144944881326ea0e7c1d0841f05e24b62086c7611bf20b8c1e5863900a2043418084bf28890c0620f84dd1206175a086c00b082a4b644818b6880a3030c541830100a20434061830f0f2e06a434385ff164a1d043cc9089195e39aca109611288517fe01c8e710c064d5c2ff8e691bd614bc3f08281167257d2592c30f164a01443cb83011d9a180c9ab8e691d3637ac01d84b91da51a1e028830f0f2e0c04343882a9ce3490c2e885d3096603fc73495d48d0f01441878797021a030c0d48b251dbe39c4180882f02ca1a1c2e94edf8e821e647bc868b0e221f840c882d5129939c67388051061e2c943f489bb17e23a6cb148b209d370c3c592810d018606a401e80510f2e0c0474d882a9d9b490ca878e649d37525c159950f25ea180c2ff8e6920f11d1e2ec944320d61d1c16b87e09ce30c3c696c82f15092c9602883010f2e2c94a6f882a8aa7070c7df430f9a5a154c1874e019a522872187c051060204340ef82e5064e18047da830e9747149c13b866b0cb22e8c7dc869d053659c2699cc4b0d1134b62a98327021a0c040ef80510c02174c2e8830f096603fc7da802f1646204c0dc83851efe0bac57d91288aa701441808553064e33ce30087512d010c3e300830f2486543c2128ba71b9526b6331960292d758b41b8430181860c04541467d9efe10a438984df13590c0653986350c2a25ac180867d07f629dc67991fe99f3073461c496b821a29f233ac71909eb29f43f489bb12ea19d2180c67d07f6014431c84f50f2e043406181a919f220bc31a845f0c761854600896b14fa2a1453987e906021c64994800f14ee33cc1768a4292d7404c4b5871914fa1fa44dd830112ea4b3456a467d80a218e427a8797021a030c0d48cf9105e18d431d8e172d7a19f267cc60326ae17fc2e48e690a5e32fe38982810fc119f63f4845f12ba2a141808719265219f400749ad855e1f8233ed1330ad913d60618a83018620fc30080c30c6a043430a84f51c2e0fec53e8a7314ee1fa44e08c7919e60b8465f44f580a2300441188270c0218e431a8615021a030c27a84b30cfa16bca4c89b3135a420c8ea813d052119f602880c3021a185431a86390c76209c4118c0109ea12cc25d860114fa19f41fd8f7f21061d248ea868b070a57640cd800f05da33e452291a9145519f6888807500fa2c8cae644f58c0259642d78a730c023df488883fb14fa117c67c8a7705d60c5c3f489b9128a27045af8c79137623dc4ba80bb0c023df488883fb0bae03ac21d8df71952119c818808b0fc6150c27a86a1039a0aa41998dcd00b2003c1a781550e1e1c5c4b58719047e0dcc33e4cf98fd2270463c8cbf14ee33ce3f489b9128a27045af8c79087637dc69c8ca908ce))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc460f8c0100b6050c2e796170e32071c5424235820641c2112c0c5044a07bc31a861501860144086848b0f2e42242b6805b1efa01dc25d800f05d6325443d4225aa7601420f7c63b0c725af4062c22505c207bc02882350186043441784230bb60c3c062822503de014411a82e301860434417855d09160ac4af387a50f4617647f694871d1a0cd45428fd717f90ac6062822505c652ec062822503de014411a82e3056255dc41542b1882a3fec3018da8846b07bc9ab8603044a030c028810d091608d43b182b0846b089417080c3021a20bc0288225232a0d940f7c225018a17440f78dd1007200ec11a93112bd907be1128051299203142e985d101860434245882f0732310425387a50f4657945a081ee894f031441b823585c6089602882250846030c086882f1d72089411a810d105e014421183fb0186031424585d10ba6374407584a72bda0ec45428a830bfa1fa44dd89750b9a28dc67a8a328bfb17f47f089bf1375129e06282250ba2374411a951f2bd908d611280c5021a08d4af387a50f46129a11ac051044a030c06293a50cea180c2b183270e0608d49d280c300a2176c211810d105e0c3a381d3a500a21c0c1e5803d262e0bc405c4703a74a0bc470980b88ceb03145ec822581860144086848b044a4d5c78882250bb6030c086882f2a5917f60f6935c8acf0594296cecd0bb10d962ed830e864f0f34415423582f6168c19342259d52031606282e70186014408680c5044a0d9417685db084620bc18783650c06437c086882f018a002431c863b007a002c8f982250ac6157402887a50186015c11a44f5803208da245c6c3035108d620f802f05a6108c8da80e32b76122c23a8485066a0d7c7d987e11ba61c64541823512f10d960628903044b031417380c300a20314112810d0d9e18e431d803d0f4a002c0048615105e13d42ed860326ae47cc3b182d30d221f840df851906ca3dac7f044f5821a014436787a500160024178856d00ee3df43b184bf0d2200b429693a103890d9651d8a6d0a9a2bc2112c10d018a08942ed882f00a2030c7df82ed061d08962fe80c580a2089420a939b01890ac60e18690844b03141cc810d00a208943b1941c844b031402891950186043441782250bb60b841874225818a15b402891950c6a030c086882f05c63df40f7c49b05c229ec54194d5271226ec4dc8bf110ea2cbc53f8a8514b61c8c32d8ccf0e06290c53b836513dd031631d8639007a014406284150846030c086882f0c6a1e9400782b10bb6180c9ab856305a609440f790df044a0c3ea4989bb29ad07be1e781ef05850ac60628051082a003c08687a508460fec061882f0c760ac41778769192a0bac5418a8529aa26ec4ba947f14f50ac60628051082a003c7d885a305de5962112c5a31d46043e07191b500320d7a062c63b0c7200f431c810d00a2043c367932d18861a344628f110b461c649ab856d210e47142eb84bf001a071431c93570ada421c2eb84bf001a030c086882f018a09941128a8305622a12112c7a5079e0892158cafb046b57e44e640c5821a0b54843805b018618d402883cb05d20e0c1b082b7018a2a0a087c051021a043c2e48235018606a431a93570c0620bc86f82b1150608d416985db0f4a4b4418783cf03d2089471a8251050e08dc00787e108f20fe2187c5db061e53c4a6a4477869e00641ec4327ab760d7c071430f8b4615ac02d830f003212546ea8ec885630434087935705a617242e585db0f4a18d4417805101860f2c174825323ea3a8c1c182c30f320fe41c291dd039a06a421887e108ee11e49ef856b01ce016c19a8327056228ec5788d6913b50c9e519820315a90ac66f28ad915be1c8c158430f943e4b22158c9cd15bd08d63cc8c8303e2003a087c10d0f4a18e431a8615105e01440618565236e0c3c2b685a30052016c09885d7097e00341fb810f04ca159c54187a5150a29fc43d83cf044a3bec7f089bb17e2524c0e387ff0e462e4c519422585aa5a62087c5d7093601442b285a3021a1e94061882f07960ac4174823f056e560454194d5137621d453d8a8514fe1c8c381410d80a2089420f810f046a043433a8327001218047da84f48ceb043c0288225083e0434061863b046a20fc27ac07900a218046a290d526ce05f46ad8b22846b014411284152736043e061883f046a043c300848780b2174a239c019240908d6061883f021a18e4087863b007a1ebc004822500a2030c3009367046a121c54184230c020fec57d94d509ea26ec38c8c1f102608c41c284731452122417d805b1365121e176810e88e70d845418afb09ea1c644098385269e3d146798a28846b014402989b308e2121c357410f864e030c0288225084611cc33a841f082a043430085d3021e042c07f800f03be00bc59182eb10260e14145828f032e28841b08235299628a45418cf38fd226ec60f82f914f606ac5064a218c024a14ac8805b28da57da087c4730c02174c112867500a2107c21183fb021a030c087813310261c645104cdda59a29f2087c02f19e6043a33ac051083e1054211810d19ba38943d38b21263e2df483d938088e7030c028810d044a1054239863b0c72208c20a842307f62a0c00786752bb1288653d8a7d14422a0a239c63b0c721e9c9c0934d001e11cc64a4db78e5a19646db4fbf8b46) (ReplayFast.packedGroup 6 0xac6541863514ee0ac43f682e915f50ac606182b100a220bc0fa8a75035226ec4dc89450c6a185429b96312b850ac65418051018620bc0fa86150c6a29d4174832b15f646b4a4e88290fda3444b4a41f580a218d4061863b0c72185416186b923ae51bc21881f5056229d40e4903883eb18d406182c30d721e9435881f500a218e431d946f0862475c30a9507072e1a34181830f14ea0724a6b43978c7218d431d80c305861ae4a379507192e475c7bd42c381860b0c1cb848b192e0b9cad741c9937225140e44397818620bc0288635072e2b4c56a87e917e64e521cbca75072e14ce3f484a7937626e45f8939509a226d21cbca9715e235a42048b0d15c90b0e028863501860b0c53a882f15064b5c7f0949d137626e429b8bf1272a1344455430f803e18d402885a90c7618e4905817b025e04dc015813b2752175c6e48ea285871b147e940c381860c3c1618a80861f014401287b30c7218d435d8f4d061e1ac40fa81eb03e220b47bd950708ea11c4ad7842117d6015c02c805306ba2be4070813b0c250b0e53f80c300a2009431a810f05860b8430a839722ce29dc29b8a7b148627bc241c65b1a2d0e5e53b853714e629ec204942285870b0c1cb44019afa29ea1cbca770a6e28a4506905714f50c3e02880250f66359c31d86390c6a1aec1588f4d1f86541cb2086891e2220b470287452bc10b0e3648fd281870b0c18780c300a218d47f5430f8c6a29dc53f830f15010d963f489c312d226e44a28d0f013a026c5888885121601b449d84cb081d0c3e16180c305c2549c161810f0c2a290c3f489b9128a081c29b857d13822d7c53e8ba12bc62cea16fc43d013a026c9d390d70e62068c67d42c3950629fc31a8a770186043c30a87e9137225144dd82970c7618e429b8207130a10c41708a43013a026c496865b0cce19a4a378a7b108a1af4588843714e50ac635e946f08964e72061ca830c6a29dc061826580a208d653a87e9137229fc29b962314f908be53e8b3b087e10f4b61410f80a229d204cd23d034a1fa44dd89750e36331c3da8cc506ce26e44a28875178e081c4c28c8b13ca2ccc4338099118e24947f4824d0ee6043a061c0c31505071e045857a81871ecc06180510c6a18ec31c8615038e1af498d81f503d607c4a37835f1fc256bc4dc8945164a11d4238805300ae039492241c78fd226e40e394a115c62b44116c65b1155071e30a87e913761ecc53a81c7146e28cc980865b1259071e53f87e9137225140e386cb03d61ad421881c9840e29da0e3ca7b137625d44dc865b1afa421445541818d9622ea061c0510c6a030c0c08f430549060602886350c2a06042ed81c7107e18e431a863b1b7601445a386070c0a437c11681c9150508b63d98fd30d623dec0fa943c8393014431a863b0ebe1ecc2d4861523aa1afc3f4868f003e26e44a68289128a209c16181f506be482c92241c7838e1fa4a1d89b9138625144b4864f1eda074411a81c9045e196c1164235952a3e54acb422f8e360722116c7e9137625d411789bd045a28aa117ca9519562b42116c7e913762f1c0e489bd19f638fc54541d1a45a2a9a0e3ca9715ca2bac5698aa91a4e120c8f14181907e060441381c683031ecc31c86350c7636ec7e981810d5e541c7bd4181818618e431a863b1b761ecc0c08fc303ea002c17941c78c7218d431d8dbb0f66030c0e391d50d7e559c015802904ca0b7c16181f505e6002c02c8cf0838f18e431a863b0f66030c37581eb03031adc22d83f70016175caf091af2d55030e41180c2821f1c043438eb281870f2c31a883f021e030c817410f968e172c5b440c385e218e431a863b1b76030c7e9801f00a216a430a800f0d6259040fa85d70172503c54187e9137204364a29244818720fc1778533018608c49bb92eb23e5031654591e31561030e17883cb101e014400780c517f2030c370802d16d20a3421785cf2299031638c83cb0c6a04142eb838307ee0adc35b8d6a81871c6431a80510b520f2c1b3863b0c2a2fe401786eb0dc222f427382e907f202e48a68431058a08b41178a83294a1fa44e089b91b0e25146bf9597199a1f2c916852715162a3c1cb89f080a307449ab810d018a1e5c3018e691bd644f4afa81d126ae043406287970c0639a46f5913d0bb606040e380c300a220bc2008235001e2a0c415815f07a24b74087826d950a595ca6a410f8b4601d40874235818a030c028810d091606040e8879726ae180c734803d0a5612e465f41d1818a2c840c081c7021a1e5c738803c8303014408680c503a2060430182b0830306040288235018604340e385d3018a490c3cb96a509160b4cb58842307f600dca7781d1061e15a4a6a826d1376040c4ba800f14f64ca438c8cdc85a700dc01d8b7d1c4908d606296b1006e39940e3c63b0c72071c01e4225928603820e3c0c5021a08940e3805101860314086848b05ca5a4c11a426d9cd200bc1698480846b0b94b58863500a215b4a2e96c91efa56bc66f41c7818a04349a681c7044b4d5c2e4826c83df1f6c1578710838f060431d8051021a03141128415061e05f441781ef07520d9411a800f05d6071a1b2c051021a03140e882b0861f4d9ca739033001d089608680c5044a4d5c2e4826d2699089631d8639007a043402880c503a20894158ce692c49071e1d487e91376)) (q (ReplayFast.packedGroup 6 0xac441783cb0bfa0fc40878097061e18d204bc0c30f5e384c15c83b103be1734b528037007657649a08719022e0b9453e8afb0fd626ec4dc8b2f1382361c4ba8297148629ec514831d2a9e4b345c395610816211c04b9286872f0eac26b83970b5a123a187c7af10560ae418794c68c6b00dc983800e8bfb030c41783cb0f5e02640289321057a0ae435b871108621d2453b84510aef2a043f489c118f229d41e7ca731b0629ea1e5ca8114fe1fa415883f1079627045af89bb10ea030c01d81df006e0f3c53e8d3d0862322424d8dd118ea3af21e7c9c116be26ec43a80c3006e29f43b78d3d0862322424d91b087970fc415880370076030c02893210f660f3c15e832319c63fec5d8858f29de10c422885b10aee2a0453a87e9138231e41e58bb48aef4fcc9ce94551a290f2e3f489bb12ea0aee53991e314f50ac604c83cb05621e947098a76856320fc17482b1021e030c171948b105e0f2cb58803700762bec3f689bb1382270c5e38d8716be25a41f88e131a621db415d82b50aee0bbc00781c9054a09a4016839f0ebe4ddc14a85db037e1ba490f83fb18da156c3f1966100d6173c6948a428b9f286c50e8c61141d15de1e58e130eda00ec06196b11a62522c01b8dd30d3a10c499f948c87e3026453b42b18186522c53e42a5968e4c2a0e4c449267d026654182b100a2026406181c903be0fc453a8537054a29f454287e913762f1c26691810e824832294c01928ad13368248a7e891758c463f43f18132043c54285370fd226ec2f8866f14f50cae6e9892c854b026441f41c981860f2c0e487a510550726028809905625ac408782970fd226ec5e38bf1054a566c5738ae3100220140e487330e6a4484311861f167d0a963f489bb17e20cac56d8adf244a2b62117d22514fd06be5c081bf005d06763119130813301442b780c30562043c29b809903be0a940ce85cd14fa29fc3f481a18cc244aa0cec82f150201442b782b1021e14dc04c82a501861fa44dc894513762f1c59789c116be31e44e181df052e00dc2d981af0dda1ebcb528a7d14b629ec52186592d7e3c3c5d08a73045e0bd441583b12a9e28340ce862310a224ac0d0831d066a14a49c441a18c46196429b857701361a841f88b14833b06842f9819c845f290c29b8a2915f65744588941b22b506be53f856f00a20a943f489c116be0a5c0d78a7c81330ac4417810f0a6e0a5c2d996b105c629f45418a8114fe02643f486610ede2edc33689c11372361c5af8945174234f4757822f099a261204cc09914fe1fa44e08b5f035f1dbc59d8a7b0fd227046c389bb178e25d491e871b198e060c3e3820104e60b3442388d713ca22c40d740998fd226ec5e3897515b22b3451a848b0131173601b803b0f5e1d247359601277658447ab452980324afa1f8c40307e1133631188511622243c83992510c9609dc7d4448b95b22b346638ad9159a28d4311861f0f6a279459f439789ae4fba1b2c6d728a50ac62b78297006e00ec061932129161ecc1e782bd021e14dc191937b14f62a0c52187e9137626e44a282b1086215e447f86230c3e026c82a432380160b7c35b430fa682203450342df87ee4b6a158d2592b0224b20cec5370fd226f44dd89c11372270c6368bc716be25144b483e1099633fc4c282071a1e4164328809d087e04846b7819d03b23cca0cec09b087e10f404e8b150fd227045af89bb178e14dc32c8f0f05be1dec93040c3a69a18d453b82b100a2185431c863b01861ebc0ce80251062043c3498537150217c41878431040e251c3378fa32c6229ea187cf4d28de29ec3639236856358bc0ce42358fe64eb20fac6c92ce507262f889bb1372270c6098bc7128a25a46d88cff040e2614327865109e20c3a0d0c7e913722514103843d0a6e27045af8ba1130a0b7c1b2419d821e030cb58863500a207d415282970c2a1fa44dd89b9183e25140e48317079e0b8411a8a7714fa28a429b8207130a10fc218808b05d60c8c158819d1622373486b8d1d1a5606847d4419d8fd226e44a28985011626ec5e389e5040e10fcb4a8537138625a44e08857183e0a5c0a48093099a27bcb038a0d1f4e2cf48d28861033a3ffa191c33527b63bea158c5370fd226e44a2803f20b2003c49d83fb12b908d606196b114b50726028861501865ac431a82a50fd226e44a28297039229dc5218a7d0a6e261404d809d21ae199445541c980a2185431a80c32d62072415241f583ea2a0c0618235086218d430a810f039307243f442358f5e18e431a8fad1da20c8a0fac83f15061fa40878a810c6a29dc0618c47138625a44dc89451376307c3d796b1052e18ec31c8615130a081c21892591f6657bc15b93410e221c5c08b80290e92203c25d85cf24ba4e0442e805305ce050c0b8865514b6290c5068a29013a3ddc77340c3818620c431a8a7703ea18d402882b1046a0a92195c53720910c3e0a480bd1add0ac6541863514ee0b8c06182b10c6a07d40d4830f1fc21fb419a8afb08ee2e2a187c0510c2a030c3df8a750562118c14b89bb1372270c5e3894512d2081c4c2830f0be246043278651099613c4294814916510c3e69680c2856318d453b80510c2a18d40fa82b1054a29d429b87e91372251453982c3995229f2158c2e30c6a07d402882b1054a29d41618a850be2271a161c82f0185) (ReplayFast.packedGroup 6 0x2d7c29b95d3072d129e0618097039e29f223dc0c3012e188a0e7d3e11c4903be03080c3064e01440e787a703be03bc3a492e91b961a2457d819b07f61fb44dd8bc7183e29d468685db210610fe1c28b3081df018441781cf0f4e0c9c087876d01de290a1cbd24312ba176c6c640ef8fd226ec5e38537137225144e08b5f1b0e27140ce8a5b150229f453d843f12023abc93081dd16c619647878b112b6a03ba0e7c32700c2025c06184a7292e043c0e781df08c240845218051018620bc3f489c118f20c9c0ef809721c217641d88a8114fa29ecb5f8a732a9e0e5c50641cf864e018404b81cf0e9240848ea8baa839f018408780c3094e025c19383d302be4b74a4b83b11486051453d87e9137626e45e38b2f128a11ec18d81cf18d511ee9ce8afa839f14dc18d831d16a6073404d89ef0d6e10c422d847b08fe081c36580e10c3e283402d81cf03a644742ac44a7818620aa193c32700c2129c4e4883e894f537c659806086ff1eb41bf4327864e01821bfc4b9163e52ac40682590e250c9e04b80c3064e1eb419dd4df007a230c177800f125e2d5a193c0c3012e0c9c415803d09722c7c2ec880d06fd0bde19d936284cb03e41b8406180c22a0a0d4c6531055018653b87e9021e01840d480c3094e077c4dd805117e258c49ca406180c22a120d4c1a900a2018404b80c3274a20fc3d1822b807a2824085800d1ff506a6028806104ca129c54081a90c7229fc53b8a750a6e14cc53e8a850cc2290c2f882b30e3208ac74282f72d160fec31dc1c10d2118e6253810f14fa29fc330822b05c62bea31aca8514fe29ec6ba8cda894f0994028806114ee2a0453a8a850fd226ec25386b92c61099694e8061950629dc03082648c474f8441545cd905e2a0221fc43f0c690af60ee926080c320bc5408a8300c20af40618051012e29d453b8a7f14b6173431c863b1df628345148a770fda08ac4dd89c10cce19a45e38c1f1b0e27947d38623028a0f44415876d1f8a1c0c38c88411fbe018c2ed8d011df1188e3f689bb178e27944e08d87007a13b43d8937914e6149c3118fe50ceb1dd47a34623938625a44dc89450c4626140a486548c7749042f9864b16f517362e68a748c730b8403045fda48207b42f993d716f517ce0f693f280c320bc5408a830186025c15e91790bfa00f40308afb0c765a32030c10f0186025c15e91790bfa00f40a287ed138226e44e18d87165e25a433a8a7714fe290c29b88ab0cce19a4030831b063a073404d8639109221043b686870c7628340e9871f10ee1c0c28f861f0be6193a343c64b0d0e074c506406194fe1fb44dc8537115619a433389c312d225144e08d87137623dc5e381450cda0ec41d9882b0eda1a1c31d8a0d0e02242438f87030be6511c8908cff20e6046c030812120a6586a38fc72105961f1a381d2e51f891c0643988410136469a343ca7f0fda26e429b88ab0cd2199c4a289c11b0e26ec60f8bc7028a192c5148a0d13ca3e9c7f28fc5234e1c7c86c4675857a296a31dc6bf2da2432431d85d28c971afcb6885d301fe2fe43b082908c7703fc5fc4639812e030c41593f31f9117f62fe8a828c6b187c10345fd80a229d453f8a770b9b29ec29b91ba87e328aca16840914650af617480c3012e014415e83b1079a0fc441293790b9a0b8c5418fe113722cbc1af801f0b5229dc5218a290f6e53dc4f7808b2752482ca52807102f5173635f930287e30af41e68097112e2a0c17182bd07e2025c1d894dd15f61fa422789b9165e1adc0e6888086cb0bbc1b2800e8b5b079c9b442bb857629fa1f8c051018620bc15e8a7506fa174c2ed957f28750f2e2028b3e86cb0144a6189cf22d90c8e380871b14f50af6061882b0f6234c415e832305de1af41718365001e105c90f4323857a030c41587b10eda20bc0288097112e042c2e985d905c63fec76685db10222d1c1ef838304d208fc1e586cb064650ec53a8aeb15c6294ca508ad1143a28e457d87e90fde196c2058c8b1fbe01ac4dd88671082073c0c643cb872e5572191c463287629dc53a8a830a6e2bec3f487ef137627045e38d871e6228a480e806b004e219c4878841061f245c20742bd818620ac3d8876d105e025c15e82ef007a042c8f985d30bb20a941fa880d10221a3c1418382857b030c04b8051007a042c2e985db28760af455396af15a10af6a4682b195522a9491692771541025e0618051012e00946b393210f660ae4418882d05620af416994c70e2e1aec3f98c2709ba1dac2c785d300524b5215ec09701860ac40288025006e1ecc6b39321057a0c8c01d8ce3228e163a158c0c3006e014404b80250f66359c99082bd064600ec15882d321ea4962158c03b00a2025c01287b301864c8415e80371ace0c8c7fd82b10d8e2df2159d39915090ac601b803b1b76072602c800e8133002c0e4409795061fa44dc8b2f13762fc406182b1012e0f2c3d796a5061e026453b8e130762043c1f881df056600dc01d8a8519b21c64994951b0fc218d48358c87011602949c4968487e30b4c3eb94c687971fa4061830f0f4a5a94521830f0562030c1e581df0f4a014404c809714ee384c1d88a7514fa26ec5f883f1150a336438c954f141a17c4864965487e31fa402894708797014404c809714ee0c3c3d28e13057a4c74a48430f907e025e4178a810186))) (q (q (ReplayFast.packedGroup 6 0x1346b38089004a025c06192c522da55f40268051004a025c061889710550226416804c80c32a945538aa103a224cc8fe404d950601840618089009a4cf470980ef03520cb45d841df8eae1f820d4c45312dd03be0618061011203bc026c061009a02240d48e130f4620fa0d4c0c32b4e0bbc25a91f2821f1ae4357404d81120184061804d05d24cf41cb80c300c2022402682e905d600e404b810f19124f344ca410f80c2022402682e9021e10c43f489c114fa2d7c53f8d3d0b99043e01c83c2809b022403080c301de3e1c02640efa67a547c709404d81120184061803903522ec42c5804d0b3a3272026c0610186022402681a90b162ec4045809705de043c417805101de033c06880a5001e516417184b5054a2c5c2ed8afb2dc209a41fd91d50fda1db490e89bb138226e45e38b5f165e35542ad8c6d0fc6077c9f28e0114a5077e57d87ed138625a44e08b5f1b0e29f434f966100d6173c0eb8a5118c229120d4c5130a16569c709410f88b21ec4a05404d81120184061882f00a2013425c837f267610c42268576809b0224061882f0072043c02681a924060bb496d41a985d201360448061018600e404b804d267a0f4c709404d821e022401c806101860134ad880ef80a216c4692404d81120184026859d2c3d0136030882f021e0144b6d87e9138226e463c8b2f035201341d880ef1762022ca7b82e307e103be417843101dd01360448061018620bc08780510fd227045af86e11ba6025c709876d0a263d0434f8bb10b1634a40e680cf01a20b8c9da804d143650fc50b41a9954a2a8c553876f0561043e0448061217211643d88bb106620184061808908b22ec401c809722f2327422c858b176200e4052859d06c9022604b80c3007a022408781a907a2187a0d4c0890352030c04b8061007a043cb5d861f292e05a40b28bb10ba611749ce85db0c4609b20d4c0890186025c030803d021e5aec0288e250f4e073c1d8949702d2057c0b2883f2022163c2ec85d30b6212cc309813f273a14cc68a81cd22c5043e04480c3012e018401e833b0352077c115949702d24c7c5d8858f168e11742388f1100c2030c04b803d045605a4044833b292e06a45d8845d0c460f44417931f168e09a421885db028a15bc40a85b3021e4e749c494d5138625a44dd8c1f150229f430787790ef6296c428895f0c62193c77381e3145108ae061809700c2022419d81a903be00f40288e130bf208ac6e592e928ca1a2431184170842064c4b78ba7001e4cac30380ad1b8508ae0308097007a0eac0588bb1064e025c03081a91c261db4417803d075602c45d8843100a208ac3f443ab83520224061882f00a2018470985f90eda025c19d803d028a18d4a03933b17c2162c25d84d70756022c0548163001e4e742d8938929aa174c2ff89bb138226e45a38811183e361c597826923462a0452d82c50f9229f4521831f03ba27bcaaa8a288c6b06a40308e130eda10c430746238152447a307ca7d1a420c8a2fcc70711bd08ae4e08b5f04560f3e63c80ee84572a8c61d8aa08353030c04b806101120cec417803d00a238943d381cf292e05a498f8bb10c0a20342188451084e4e747208afb0fda2704084cc7914ea03be1e78a808113030c04b8061007a03bc1158e130352077c3dc87cd011202c45d881091a660c9e224896e821301840618097007a02240588bb1086208ac70981a90eda374c1918a7c811301840618097007a08ac70981a90f721f4c3e680ef03be02240288a7502124cec5f0858b2bce02a40b185b129aa174c24989bb0bb6006c5f88c1f0c6a1a44864819b2caa183a084c0510186018404b803d0456022470981a90f7203bc53a87cd03be0c9c2248ce31ff6163c084859d001e535417289bb150a2fc496743279a6618d2191cbb90fd106a603080c3012e00f41158089035108ae0b481650a5a2ec2044c09700c2384c41787b901124f3c5d8810385d60bb47e34089812e018470980c3105e1ee43b680ef007a0144087810319c63fec5d8858f290e042407f84511f8e16c417280891a2a192ca464103812e018470980c3105e1ee43b680ef007a014422b933b17c2162c24d95e70152058c2e985b129aa2d1c76f926281df025c061805129ba08ac0308097018600f408585d91d9a2f8405880c3012e0184709882f007a042c2e9880d0bb2579c7fd82a510220e0c141868f047e3b345f080a909361db4a6a89bb10ea29fc1918a8080c301845414073978e307cb3b855480c30c9c03080c301de01cc41f84b90f5a3dd42ec81031dad122e7fc85f923d901ce039805101de0c9c0618a7714ea188c0ef848b1509188e030832701de01cc04b87a7107e1ae43a08f390d1501ce061809700c201cc07793e10c3f4594415407380a201cc30f42bd8ef60af230fca7714fa29d429b84a7932629ea039c05101de0c9c0308097018638943d3803d0762525c96e815f107e29d453b8537094e3eb4358845b039a14cc5428a4314f617c4474866f13de23ac18d83352d16079c0398e328a672bec3f689b9165e2202253c7a70d861b143eb845b0e22496423dc19503ed03be03080ef0f5a030c1cbc4b9164d03be53b806101860c9c04b80ef072e01440e781df1b9629d43a494650d1210841fd92510bb62e9a1cbc061018603bc087847b0eda129c4b787e91382) (ReplayFast.packedGroup 6 0x3ec45fc875f0f4a01dc32387b9001d20deaee88fd036e16b40f380371b961eec9f943278b2e088c3fd835108560c9c3db84230ed21ffc6ed88298e4623f23ffcdf1101a26323dbc22323be37c4406941e864f165c1118bc508560c9c348c56b00a64f7a193c2230856165c5e287fb06a220cc1938691105a10548fa8b830c2a1a445ca8431150e3b1c4ef8d1f0f6e29ac5328c3d14cd1ede8bd8a7d14f6365454043278b2e088c3fd8351178a10ac19389b30c0242540b588fc864f088c2158597178a1fec1a88691082a0cd441987b7218211d419380290c16376caee88fd0f7300dc16d939e864f1a4420f87b721824c9c20a802f00ae022c4168597001e020c2b4880d2bae0bbc54395a9115e23b44ef88c11bf60c9a3dbc08b105a18540b580b305e22a1c76389df0eaf23b445746918b2e1c043ab8768844720b441985970daa1b7c3fa86c90f6e4fec34880ab1f2234ec3b485111d1e526486f86471a7e0f5c11183328d231a446f891df1bb601f403a802f09ce106400782ef0ec11a4641685970d2216442c580a5015218543dc87ff2b5223044f08d8714e62a0453d953919cd1ffe5778ad715361ffc57047b980522c8c3dc823129311ee60148b230c8e1434ad587b88fff19642938ae929721c6c3e289a5135636f468f89691d661a741fd8f950faf176c8ef4691805a20b42cb8431235641ec34891df293220343eb95a31ba61ffc5778ad715362b84574852729721a7438d8d4e8fff374cad48a7b0ffe083440c47ff93be278468f8d870d3a2b6c5488ad90a4e1f6e38d87c48faf00b483d91df101a46ac218882d150e1ee452d8a7f0fb629f23dccdd72bae003a3dbc6c90dbe1b5441688330b2e1edc8ef87012932176c40682e305c21f5c5c185910c2a3ab421891ab0e1e374c54395a90f711f5e3db91df1be21b242cb86df0e021fd40de82e1003a0b9417194991d1e1b544168833193a00dc0b581fd218208cc21895371ba61f5a3edd17b2aa11f5e2ed8a872b521ee41938dfb13be347c34e861b15811ee676389df13c6347c4b4869d2db11ede36486df0daa1da43ab82e10dbe1b243b486d50eae02bc3db90c120f600ac30480831bb51ede2cb86d50dbe3dfc3d286c90ed21d5c05883fb0fea20b441986151d5a191c01d87b70ad2176c304880d08522c2c3dc8aef15ae2a6c5708ae91a4e1c6c4b287bd9b7a4b323dcca7f14f6416c54047b7815e0074041802b005210a416d800d03960cbc11947a59366180472a47698b2e429c5c147578b2e1c7c391c03902d6312c860471f91fa02cc2b4800b0e07182421447018ad64f7c027800b170658d42c840ada39e2e946d9804f015a26cc3238ee90a2a087c9d846918b4a2bfa343c72f24b5194e48c8945233910e60c78f4e886b10d421c8b128c97178cb6246499c9a2b242ee8aaa8c87209c9ee4639a206199c39d4635922e1cec318c6691259187e1fb860fa8b612fa2ffc16b0b9d17e622584170925173e321804d0c91001602680048b9b14e429b8aae8a67185c29945779c9a20122b8d0bf157914ce4dd89b913862f1c4a289691a1a466c32783fb2311092604083590b4a4d4c074402380461aec346824903760b9c170939d2aba0fdc58c81e18ba20dacace418383060a6c13981e0896b1d24a3284b50a261a9c3de91ab2c2d12d6387871107ee46aca9a86bf0d1e4e744a643f183323a4c38884dd0e2d0f0e7638c672ca90eae520929114490e5e29f914e86ff208c412816e86cb013438b81991da64cbc01d803726fd0cee2c585910c7a18fc02b800f007a1ebc74943318f5a1e9c22e432da1ba1a3c0e181bb2662136c01743278c02186c53142b3ac864eea158c04d0c66161415f422b809a08aa0a5c14b02920c72152c667125908ae3198451057d073e0268a8683532ab48e98ad6832b416c53d4153809a20f207fc551063503be3d796a481871afc8644097837e2e02044c7290e5621aa030c733226d014653f89411159013602880c3012e01340128d670112018471287a7292e03fc7a68153039e438496e80ef1d6e4e742e9858f0336176c2cf8a8514b6290c51485510efd054e0288025089e06a2077c051009a009403087a701fe1aec3588089012e03bc0fb8195031e1c44346871907f629d453b8a8525364602077c051009a009403087a701fe3d346b380c31c4a525c077845b012e0f4c35d86b101125adc0f38a75001e4c7c17385db14ee2a1452d8153145103fe02680c300a2009403087a71c4a20c40448d67012e08ac87092dd01fe174c2c782a50fe61ac207fc051009a359c04b80c3004a018471287a7011220c411590e101fe1b1c35885d3054b225461390030e2108ae0e784b91cde5204af940ff80a20134061802500c21e9c6b388b880c3030c0268051004a20c40448d6700c21aec5e085d10bb203fcad941a980a2009435d8e8326d203bc5bf82ed0c5903fe028804d004a022403086bb1782030c2e885d9112a1d1407f8803005d03be0288d6722f20092030c08900a2013401280c301de0a940d4879d29b21db44ac806100a2013401280c301de0a940d4879d011253644ac822a854b0224026883129b2014453a8a7f14f6196c159426d87ee116a030c5db06d6126ca46806084571db4a468aab154e074442941a990560f4401c8051004a15c48e140ef80a2)) (q (ReplayFast.packedGroup 6 0x50427283f5179200ba31cc41d0ada4774347463597e22f1c29c916b1002155413e812709a6219c42780271112243c4cb873b11ca01b431a863912592396001866f081d1cee5e385390aaa134c483840907fa1cec31a806d008624b437a93968c6b2f1c2aa84d3203a18d442048b185ce0b94171800f083a0cb481b46538ca6366a457cf4d08ae302c35d8eb7031e085cb2f407980f2594a267c0290c2101e6171807887370e5c4fc4079872a0d5c1a68815064e0cd41cd807901721b0440083db0e323eb43ca920127390e6e40a84e113962fc45de8c33102a138453b8a430b2e2f8a1ccc20d150d0e564198a85072a0e6c03c8399017240a42cd8a7507b627446de8a7b14e629fc2048eb487371b044574395906222c41cc8a7510622a1c03c8833150a0bd41cd8939178e24f45de896313a236c43278801100a133c13e906f07290e6e1cd8a770d8202e403c902910660e64542859b2afe23944ee8bf105ca0b9c1ed8fc71f5923962aa853911ca23fe1708ec691cb359c53c439b90662a144188a8700f20e641cd80bb11ca27444e589d5127a2ef44b48fd919d230cc1558a75205a19447828cfe91cb1b0405c807907320e6c8b383db1f5a10c45398a7b14ea081c2048587a552251a1cdc83110660e648ff83170ade0bd45439245073629e462d8d6729c10e668148597106222c44198831150a2a1c3608079106240a4933859705c2267400e839905ea2394328864f10f627745f888051002048c2678a430b0e0d9c9b248e592c22ef443dc2e31d8d0e6617a9029106220cc933859707320b845438a7914ee3bd41cdc53f150a27bc521887b1a1d0e6681486c1106620c403c80b911ca0e643b6879505c60b842708a7b150e206c4ee8bf107350e66173939b0b2e003435786b107e611541cc88ff0b9e0b8cab648ff806e0b840fb48e5a052165c4ce86c111ca23a6861945b241d239605c849b205220cc418876d0f2a239203cc2e100f1239654385972b9e277443a8a7f16e22a1246fca7911731784542485d9d2a2aea03cc6c100f22f1442e8597285e5812457d3ff1f5921764198a8500f21b045e2885d0b4a50ba42eca4305c601e44198d590d820d5c41896d5003a161e4f78a8714ee296c310809518de277c4768c5b26123b940e684310b0e1ad203cc8310bb6217445c86c10ad215941728079115d22f647688809173217454385970b4a27bc5218a0d14ee0cf404a862105c63b1c78b8a5a916351a454348afa0a2323a44bc3f3191d217641883278d820c9c648939c864f225c42e8d67017220cc77a82f5150a27bc53d8a43150e29d453b8a7922ce29cc2049181127224f45de8326912f21746b388331dea0bd405d8a8514862a1c53b8a79248a21ee62d89df064d2176b2780b90d8220cc5438a7709c2188461989df13ba316c5f8857908623eb4521939509a23c7453747b78c52081a3abcffd009a173645c85cd153913868bd8a5a861b3b0457a42df9532102456a40b985ca0b84afa82df08ae57d416f83f317961b0434487cd263a07dc01b81cd0ec61c643468833106210c445780b920520cd41ac830d062219140be875709c22a1453a8cd9148621744e847578c1a21ec0a180eb112e29da16fc6c1021e1d5c3db40b98d8257d445888af0b561fdc418883300162f2c34487b7003e1c643b187cd00f60b8c98e81f7006e191405c80df02e20b7c3248ef50ca2258c4b08bf1177a3b1c57a8cd9155922e62e68e069163105c2258bcb0f6d22be41895f50d8232bc851841d005e1a247478399150e1f342cb85a51dea3d3421882e305c23b1c4ef8c5b14ee15e42c0853f1d2d225e53c86290a7e15e44a389070b822a1444ac5e714e921ee57a8acb14b22ab455e8ffd140a179c9328cc090bb23b462d883713da2984a4d8cc0906f45ec18d47b7991a043a3abc7cd21911d1e36d8bc4864f27444aa8eb10bc214fc2e085bf0447200440284c9023a4d92056c2230c2a2e0c04583272caa176c6ed805b115e2fa405643278eae2742111c5970446016c2b485db0785013e2cb804f0ad215ac272842900160fcc77880b302d6162a027c597064e18548608b83009e4f7c04183f3005610a2193c077150a0c9c47089d111ca25a446e8b2f177a307c54390870b2e1fec19a8a2914862f8c52183bd14f636e45218a73228220dc955432780ee165c3fd833500b60c9c843883b003a2a1c5148a8513de290c53d91a105fa0bec72b819b04f220dc3db896512c625845f88bbd10022064b3a87370ce21db443588ad0e8e3e8453c474785de2ffc65b87468f6f29cc03b8a851f02194443381730f6e0ef48e848378bb617848ef87ff94f23dfc2eb47b78b2e1fec19a881d13be23b418e831b011602340e68b830b22440c42082370a2222b416a8545007a1a4631b8a78864f2a1c111cec713be23844ec40ad94520bec1c58a5a80ef165c41682230ff610ac5e28351064e02b403b87b70c1218042cb87ff180e191c0b5859108ae10a434847ff8b2e43045c1845700ae10a49ef47b98c36349a3dbc077044610ac41685970ff60d4419380ad178a477c6ed871f07e610a4015805301051c7e2c8858b02d61c7a03bc223085620b42cb87fb06a20c9c056801d178a20cc3db8425083a1ffc6ed8837170616442888077037e06dc3d2d5c7005d01de20e8dcb0d16) (ReplayFast.packedGroup 6 0x15aa525c7e30a7e2a3450a89f7149659e45604d959b02196c0198a68919b27bc51488cd14e936362eb85d30a1a375c25f4d81a02a28ca6bfca9d148e527c68b4d7b8b361b1c22889590a2a2fca6bac6c9160535ae2cd86c708a220ec41187fb0b1a4f3c9d780a906b928b651591e31459231636788c49ad310743474a97952e27ca67ac2e519e9356e1aa90da9ab339ac66f4d55945e3c2c310804d147d353e04a89aa9a63185c6c0428d86ae0704061823d051a34c2341c68321b934ce03d905e9a6307048804a3b9476162a284c59b0da634bc2288c0b0a12332a696c00d2af534ae20d868e9a4b186c6164d21a58e516c8d9480f8382030c5fc880f21b50b6616c87e09a3b1d7c73f4d11902a20ea680c5150b9d33d617182e72a324cc2679c7411eb533c636a94571c8a1a34244801c99c71c54963894d26ea0c3c8414cdf8d7651946e5874905c64dd434488132a6a0c3c83e4cdb8d9210aa5a0c6bb168133661a793d0999b00347a74cc78d121a2c963894d198b46cc2878710997f0bbc6594cb7883a003a659d0cb1ef532aea2787fa8d534da43598f4f2a0e463a316c00d001218b4354868a992f27fc5298ab7012a2d4a27ac6dd09e920864e889cb11da2ef4410928a992b1c44287871499231ea473e4c8f8e221c5c26e84bc991b142c38b457f8af215fc30b8e96828301f40a085689917116460390c0917718cc31b8585257a22ec01e4c899eca4672230c5a700321b7ca528e2f00164b0401c8461199522de3f18539158a2b2454688b7157d321e54a8a99151e0a74548430f85c60c3c51443999c160072187cd670c1a20cc53c8a811ace176c3068833061e29d41cc882d150e083429c8c7f190732b44f74c7f92722f1c5de89631a4e29cc40c96490eda08121ccca75061e359c306882d1066176c1ad881f0b3e39148a983991ace2a1c53c8c2b9856592263acadb1522287c5664c2b93be24f46158c6b952a2d445684c2b8a72278c4b489df1a4e2a3c7078a90861f359c306882d05c6176c1878a751dea5b0418b8b4c861f0b8c514835b1ace18344168ef51066176c1878c6b03f231d45538a9d155a2a246158cec98eb1b246b3860d105a3bd440688330bb629dc5408a731a4e25944b08dbd127a2ef48f18d0d1a0e5912635cd670c1a20b441985db14ea5adc77a8c6194ee3184540430f85d20c3a633ca7718c329cc6c08a7c861f29d45218d6714f2359c2ed860d106620b42e68ef5061e251c4b18a770afa194404581711c5e536a187ca77120e2f1c1b38d670bb6183441685cd1dea20341718d0d203a57ac1fd8a8714fe16fc24d84c70e1e568c177876d169226ac53d809d08120c3a5a6ca771452290c5a689ee98bb32b45e3890d92c651ea187c907125a42841f380f7113a24341878848989b2a2454f8a9d0b9a44646ab8ca8934f269c3274c4ba48e48aa623c78d0772206a61ec5e1184f42647164c1d8cc63e2a600d3b5006e4af25ffc4231d7505760ae814297fb112c247c415091d2fce2c8895f0b152fa6603946e964b1e9c5929258885b10b45774bb589ba4c9c5da4be38d5e59bc15f45b18b26163c22885b097b305b46ec4bc9807a59048724b338a7e2cca536caf314022b1c52a8a6d157218a429f8e291d612ee640086292a052ede4dd89b917e22ef4400935b15752ed638386ae976302042b64a2583da1b1485445739552179c56343e5944a289c2b988aa826b2ffc25c86330ba204d43d48e6f12a20f945919060975701345574ba18ff64e347744b938c7a18fc2288181007913d627a8dbe97233df4a1585d697171db473a46f193722ef44dd89070de12dee57d91d08ae72ef45978eb10ae63d525b8cbd31d8d2da600593de96af063c0fb4b53a30a2e7c8c34b338c5231748c249c99b5e2d844e44b31834a00048d082f9024e3cfa594ca87164f013453c4b25a0061c5a47dc6d7038223ea590c0191f1e02ac68d816125812c7e2f087e317e2241c40086f58dea16fa58bc04d162e1c44387932f005a4c9a58bc04d0e961d34993932f0e2d2bfe40a86d503da49042f9936908621db417482ed05d625bc57f8fc707ee1f3453b8b1714f246f43148e5e962f0784406883a961b4d5cab14aff92de0bac36a868b0d1206fc1f9841d07ea4cc49208a75004a29fc53e8a790f02198429c861b1ea12bee40c82ab10392be636b8c4290a7149c2f0885295ef04540be814295eb139c2b24a97881227c2533c5650ad2139c57b4a63905a2a1a530c59708a21b1c6d98a3b9dd2332a510c5dd143f349c6268b508d071a0c86d4a098e5a38b2503ca8f0e362a4a4edce3915412766265855493930cfc0eb92ac89f731243c584fb0d45271e3f18d29102e553a34fc74921010c664dc8b2f03ae0cfc4e08b5f0d3e0c7c18d81550cc61a8c7d7894510ae0c6404a809b21ae21048258b90937f0a3416d49b58e9e5a0a163c5dd0a720b1a4d5d1870c523d824cbc53f0c5235ea4cac1d7066e025475396868a8300a412c9340854b1504152439586ae0e524c9c7fb0db620ea4bcc56b09ca376a4afc58902d651ba4a0d1db10310c9e1ca834d064d24ee2048527183a478a499c59706b2092403f80e5220a03a2497c4511a5e081428482be92333d3499b86b29217040c920490394c20c6c4768e8091cb0d4472246fd89461e0c37e473ba3ba)))) (q (q (q (ReplayFast.packedGroup 6 0x256202ac08500164e7402a493ba2ae29fa438ca810eca29d43ddca7f0ee252323b2caad15d21d945774055810a015402c85d6878b0d448a94055809a020c4a487bb010a002c419802509361d846d584bf0a1a142c2e980550b2653ac36486b503da1384438838510261c641e28a8690e3020c0268d088ec313743b047bb810a020c012804d12920bb417380590bae174c6c68fb100562d023b2ca0515362b5c49d8a2285632a9c55681d1148e40fc6a840858106021402689492bc2020c01287650d7602141588c070ba10ac64198083004a02143b287bb001a0ac400d802b0d7614c44388d2f03262dfa438c0850ba202141b585ce8f771aec007836b0ba22fa460384570b9d0ac604180250d760ac41b585d1180e173a2d6c6bb001a50040db85ad03ce2dcc75d887108ea1eecac282368ecb20cc04287651bf2204c09985d69a0f00ac6fc8d448ecb0214041804d12925782042c833009a020c0128765062612bc042881312924e746f64765809a020c01289490d9253ac0428d45095e4e72042c8330106009402684dd06261b2435d87651bf21fd40428be3810601344bec94929d50c4e18990c30c1d1f6e22b86ae8627143c3dd8dab006e59020cac13d051e0c4c1d3408381061804419804d150229fc5438fcd032a55a4a0b89b31bb61fcc2d08a7714e633b429389df13c2347c6c3952912fa1f6c53d497d8c0210742128f4f0522065c46d4195810620cc0268a871f9a29fc54086012932477c88885a50fe6168453b8f7d13de29cc676849b0a4e277c4ee8db51a3e21d4a948e8923fa29ec34695ad1a0e014c0c98aff05e5020e3008833009a0b8c5408a7f150e25f41788a7719da277c68f8195293244442d287f30b42421c04195290bae00ac177861f17c506563008a7f10662a040268a8712fa29dc31083fb282e0414700819492fb180453f883315020b8c51480770b2e477c6ed8a0d1c0e016c03e8e0105d229ec52181ab12fa35f2703c6012a9538062128bf926ed37ae4d28d8711da391c49f89670aae195c02d9158879728348928a7e85930b241e58fbc9bcb1b54a004a97995a155454b89f89bb3337c6eac9ef068728a41a18a0c99fb274467e4dc98aae155403483fb152e58244fc4da1940632b45554d258c92338e49e8c83990629d266fca7513de28a48038a78998f1c744294b9d8f5a596a516ca39145a28ca552c5dd296a31ac4fc91e313e122ee45d8aa4896b177469240b3844e20cc3a483030d7602cc01284b5105a1fcc5ce874923561a7c852870e973b162c2c8816b1d5a191c286870e896b02cc181883305c620b43f984b505c20cb62c5859105ce4732059c3030d761d244198597105a02cc8ef87011d1e0b8c19640b38d7610743b48057001e0bac0cc80b30e2a1c4401b955e86071d241138dcb173a32642cb87fb0606064cae591f51366331a64cc7490d12372ca32953505c641f25cec7490d12372c20e841b07ea51941718ce2844f1b542158227173a31fe006800b1c16166c22483510b1616440b58e1a973b01dc53a86d5085601dc1588025003a12445ce8c9914512e7603b82b1173912461708c54844f25bc52186d508560ac41cc8d5918fe337c03b8025044e12440cd8b7e9ab31544514449193de28a41638a78844f0ac466f80771066009436a8e0b0b3612443a48dcb0d12089c9638421264e28ea248c83300ee298c0128e0b066a166c2488a7f0116163c30a8a7d1ea614e453c43998daa10ac62a83570731337e03b8a7498ff01dc15886d5085629d403b802505c628a463f8c9994f252d44f74c7f80ee2e760128a7910661774531861b18fe2a0245dc9fd158652d451b44eb93f62b049f48a34856301dc15882f109d6003ca0181e7173913ae158882d05c601dc36a830f085620cc00684570d5e35ec17494751176337c3a4841b1932441c27548bb9b421eec01c8da485631b5403b82b11e9a51d49208d7b28ca3722158c83300ee1b54215845108ae2dfc0cd81c1056211646c8801d18020cd41a89465212e23745de883314ea1db454089ef145229fc1638b2711750ac622880770daa115c5bf9403001e07b435682171c8a356441682f11066290c1588a8714b627747e68b1c9b931db44198a7f1b42162c03b883315020ac44ee882d11753686776895a9a0f29f43368fa3141a004c7de846b07f610c434692a31ef522ee5438d072c96186c4a48a78856320cc2cd8a7314ea0ac40128a7d14f220b42ee8a811a4a2a1a158cbc70b3629cc2cf89ef14ea1a4c15888bb14f252d42ee8a2916a229ec7d18d2d17b70b841738fc7267122ee1588a0d009a252452d8dc905ca36b2158c59b10662f1c2cf801d13de29cc24382b114f1121e3648a75296a17745148b51051a29ea158c6c912ea20cc540859b0b3e007453a82b1051a0d5c97e82e105ce0aec45d8fc7001e550c5ed42b1809a2a1c4a486c914ea166c419859f003a27bc51480691baa3684b688aff28ca0bcc15884869b431b2453a859b10662a044ba8bc70b3e00745398a7b0576368409a96730fee176c01e88bb1f69375636481e7032643ca6e4c04d1292296c0ff8dad05c20b9c7e38dc38fe64ce26dfd5591509128e25193709b77186c54f4daf958214e45514da9951a14e45444d9b957e14e45504a11942a14e4508471f8b16164438f816b11fa) (ReplayFast.packedGroup 6 0x2ac1a982ba8f7701f430185688ee3007c49989868ecb16943fd47619efe3a2c6d3870e89f7196419b8f9683ab075c45f88eb13022774107914103aa13ec4d446ad874a3a82307c5a5004618044d9807d1e0516b636380fe8aeb0c0c01145679292322c8fa845717e514260068457123113463638c31105a35aa1f2c6c708a22e2c61843ab8b3e040c582431382da2df2186c5dd08123282178c07710750a66484890f118e21cc4208027053218742a38f2285bb01fc87d42b18b4232aa10fc0852a1106a62cb8746818b387c677861508624302042c023009a021404180b500a6168400e85970046013406287f70d9206a441d41b98d920d440dc40c580a6020c05a81cd03da28a402680230b2e2a1410e80c514862a1c53f89ef14ee188404a8575063e21a447689df1be908766ac8a42835308ec11c8ccd05ae072a062ca430b2e013454389ef14ee02546748d23063d014e029876d01061b248a98351066a47bc05a8023009a2a1441d879f277e08741f280c50d660c4c7a740c5809a0734062861502ce087c0d485db05b9087e4e58bbd1032281455e857514b106a64008a7f061a4bdc53d40c583ce06a406285d92a324f7a0d4c10b0351087602986c9004601348a9883b0fa6087410f86ad092d0876364808300a6008c026883b0fa62ff46bd87d5277e02d48f786b3043a031400793df08ea4e7a10ec6c90106014c011804d22a620ec3e98bfd277e0d4405a8a850eda47bc30a816705ba176c8fa84e110425952029c08322a60d4419a91ef0d920ac407f86b10d5e07340f3821d0896003c0268023150a20ec029846f0fc21c6417884e109a22f741d5890314e1134627088bd13a1014e00780530ad50ac604183e521a20ac21f2d15306a247bc05a86c9009a013a158c0830d92454c1a8802323de02d40268a8510760cd435886af03ce0874158803908b60c4ea838b688563013401e8c0728b611540078df305e21c646d395150ad6176c02d96551eb2272c51f8d8107ca28ba05ac5a506b6454a041c0250d9202d461a804d12920094041802319b65474270945113ba30cc53b41a9807203146eb8b06816b020c012804d1292008c3b680590f424efc0d480b50b3e02a48cb40b5aa3a592c4ee8bf1272a02d20d4c6c9009a07b466c8b031bd2159a07fcd7b1861020e02c8025035203fc0418959276218dc9df40838106008c53d8a85272a274449e8a2914ea17c488440ff809a25240128083035208ac2708023039a2a149ca89d111da290c07f8a2884571b241a88e0b05d600740dcd0b119360a240e541a9804629ec5429395139629fc32d8a752b0e29da062c00b007223e205ac4d1126e2aaa042c3951075020e012839500b3008c02ac04d1075008e0418023168e015402c8085074602d40de8357062a0b9c9dc40b5810601640428055106600940268949016a1b1c17081a9018902d60418059010a20cc012804d129206e405a40c5809a29d40628764816b0134172939d05c24ce422580b483c30b945ed41b99066020c1158059009a015443841a98456020c02c8085106601344a482e10561016602a80230c0a181c5a388330106009402689490d761d7c34481b92da2006c02c8c0703520afc28483f319250166026805907e651e415f40598c1e003c02c85d883531914603895b057e1ac41f9896f03ed02160e78833010600945f186c90046015453d85db14fe29d44f78a291f9a196ca53808514ee14dc846405580462d1c02a8083004a0b9451182e7273a06a44e781e10b3e3f1c2c585c907f107864198083004a008c5a3805503520b840268a23129202d20d4c6bb1a3903160268a5b035214dc53f80c514d62b420d4ca8b15620c4c55a40558046288c3038b471066020c012804d129207842d680550d761d7c3448c9307e60afc603947880ab29fc0d4805515010c4eb368ab683c3008c511883301060094026894929d6336c36496d1016b06a402687ba80ab1dc4a53402380aa020c012804d1446008c17580b5003e0bb436481ed001e35d49b483f703c102d601182e10046020c01282eb009a252417680b50626174460381e0862720cc3b08312816b008c041802505d60bb40078055144616b41a9804d129257a458c87f3294a17fc2e99455016916b61a980250b3e336c05582bb85c2007c965402380aa288c0418025009a25240118cdb05761aec42a8dd716fe064cb2f42bb809a020c4a480551066288c158ca7f1502031606282bb13b60ac452f40c589c225cc5de9157150d008e02a8a231066020c026894909c2008c0d485ad2942526c49d89df1b7a2ba429b80c515692ba64ed82b0818b14dc06245ad809a20cc041894900aa288c01181a914fe16b4419808300aa288c011804d129206a453f8a7b14d713845a0865b1e3624ea2d6ca5f14d62994b368a5c83532ba43ab81a8804701544198083004a008c1ad804d1292203c2d682f300b2175c3b08d8c835306a45774023809a01545118833010600944a480230f761aec52d8dad1a5a4ce4173939d07ee11540f047bb94b629ec53a87bb16832b8c52994632942196c78e4023809a0154511808310662ba45778757004606a656b81a92845008e02689492a46009435d80231a5a54d499c85d10a22541a511c083004a01344a491672d6e53aa115c8330106009436380858456)) (q (ReplayFast.packedGroup 6 0x48ea31acbc70c6a45a243fc34f0b3a2c820abc7e302ad20de2ca932c8dff19a437f482182d64f022dbcebd0b6e2002405c1e310fd0cee026833a853b0a74823474b801a2f2237ec2f51df119f63cd867c8d2b0c5c41b458d801a225a2bfc7a7104113ae0068de4856b198437e41ef856a07ba26bc7951dad0c9e1ca8326820f1e9c3874101a7b225ba007c101001d03ee07d800e815f041c0074087815e003a038c071001d01d603a800e807f00fc007400b8016021a089c00b022504460058110822b002c08a40b7801602da004c00902211136226859d0b190f4663d8ce681df00ec01b85cf01dd0cc600c8b08813f1c643a0874911f2017c02b82c30dda135c53a8649013e053c40089d1127a0f44827833087a317346aa8cad13ea3554656861713ed053e56486171575027e3248e11150219242e689d1127a027c51e83d1209e368204fca810c9213ac2e6831713aa25a4327851f13a224f42aa89d512d2132c32885571396241462d8a7914ee309c2e0918320b20f847f184a9029e027c449892a89d7274462d8695209e491226bc749150a015c36a842b0e321d2447c805f058629d45148a790a7238b469289d08587015c36a805f11f21d2c3a082b9058610ac2cb870111ca10743b482f121fe0cea161c057252a0b0a23ace491c590b0e02b82c305d20ae402f88f90e921d0438c8a8114ee29e429f861707a625944b18c5b17e2570c2f088068587015c15c88f90e921d045408a7714f214fc30b82c318b625941e9ca73064b22e488c42f393de0e5c53b42ed8c5229e215cc6d51c05096e02d9168814b13ac55140578e821d2441d805f11f21d2402b864905da0c9426b857f0ff60cd45148a852bf231140cd80a51bae2dfa052c2ed09ae0c942bf805f0ff60d743a48a29150a57e438c88f900ae1924403833514ea2814622819b0d1a0fec6868a7713aa25a47ac805b0752183486e874b082e0f4c01d87af097a1c5c12d82b906760bcc4158475014a185487380e087a73bb4405882b07a643840af814290171eb4341c623007915fe19282ed0e9223e402b805f21ba045c3a087190afd135e19282ed0e9223e402b805f21ba045c3a0871909ae15fe2bf868194f2194e29c8a748aff19242bf8a8515021b4c53e801f14f228a453a8a0d148629cc716833703ae149c4e892e31bd61f2c49e86650cc60b2c926901d166915fe542864914f228a47168507987e320a26bc74100be0bb41928a810e9223e402b86490e320bbc8fa8f7b07e60fec20b84d7079229f42838f0907a23704a0945078c92318462643c99dda162a192c2ed0e9223e402b805f064a0f242cf8a7d14ea1fcc26b8dd923ea141c64e93d48a0f1d2447c864921ba1c641778b59079a03f47bd876d0e120fec5428383070a202c4e8893d1a3e15545068a430fc634a226bc8f90e9600ec3d78e932cbe3dec6eb83f522bd0f2619283c887a32b7c5648abb1a622a62198c68314ed0c9602b859b0b4e1b4c3a488f90c92017c38c8a771bb20bbc7bd83fb14ea343449e8a7913a238b454242ed80be0bb436982eb1ef6105c4b642ed864a1d2447c80570c1a017c86e83c90b3e1fdc17482ed07520cc21e4c05711f21d243a08694864b1d2447c80570e820c941e492b10d290f26192874111f2006c53b8a81079229f453c89ef141a194c53943c9864a0bac1e486d300be1d343a08f7b1a6e00ec3d68ed504c220ac38b8b1709ae125a1e4c6d3064a017c3a083c905de3dec69b8ba127650c963a488f900ae183402f90dd05d20bac1d482ed001e0c947bd86d30fea0aec198c08715ee00dc1e880b11e3d0c9634083f30ff60c942c840578662015c02f82eb05da003c20e87f31ef50cc602b90dd05d63a3c1768cb681d332a454640579b3223e486e874b01d2165c7478769083a015c007833b03324c9c198871681d329dc3a490dd11f2017c28385a500fa007c38c857f06ca03a404594250fea32fc1d48903028627442ed8a85100f57e4403490398b6460c53c457fa1ba017c28385a500fa4d42283ca7714e629f451489ef141a2654521436580fa169407042c39d3e58642be8ca9012a27c206ecc5b058629da02fc2e305c2240c3a690dd00be0d5c62a81c119e2391482786d50732037406780d7062a4a5434681332a6a0d94173c7af0f5a0dfc01e405f85ca0b9c00782e111f243743a4871900be020420e856b0ada16942d085970bb62a1453b8a4b0afd017e47c87490e82017c87b801f0a0e1a5653b86490d0729d453c861718c1141e1ac90dd00f6167c63280e902721a0a02fc74911f20b94173800f05c60b84481874b0e821c6400d805f0a0e2a0448e8695082e3f2a48eca810da61a563248a7914fa2a144f78a75141a29cc29c94310a4e214c00992e313a21a5448e4a3f93de283419e8a4280bf29d45408a77141a290c52d8a7d150a017c4f7457f9002274462d8a7314ee29f421d857e9447155453a4a058c92261e49e89d11c21141e29885072a3e4eca4adc62914ed252630d8a14926f461c53b4933992e2b12488d2391db9240e3a08749107523e63a4874100a922f625d841d161921c645e88711acd22f602687490e8220d2438d0dd020a1d349ab88698bae12ec8fa482192a22c923ead40d281513c61038d0d0ca2193c1f0817709e2228c48884428fa719442ed8f028577) (ReplayFast.packedGroup 6 0xec0c888ae91fb23f4504492f85c251cc9ce48fd9812274246bc5690aca01f45919372917f1aec64c449d80fe127245bc597218216440b588fc89f713ec4c048af8e221c5428784bc889b008c53c844d256229ca226ca87089a0894539444d8c3607fc46089df1a3e33ac53e42258da61774543861b05ea07fc24380331032296c4ef82ef127a3dec1fd8d0d04490336228892f057e0334603844c844b07fc1128a7681ab0d5c72240938da6108c5f780d526a9023e049808f1625216e2aa83fb0c71121e24381f114ed121e3d095651f9a073c3d08a79090e29fa3fcc03b006e173ca4547a1940a2a122c3c587040d1a865458abb153a371455844878c2e1a82186c9ef158a0c9210ac3530ec9063e346818f1ef507c67e68a63150a216c3d0876d03e20c3441d8bef009a19246328c0b2c8e274449e883b009a007453c8a7313de121c10a430d83e21e8418687fa86531abc22c858f105605a45be430d90b61e843b6859f040a07c45f787db061a01643fc882d29b219244b791f50652261c10e8a85145222ec7ac8a75154a27da186c85b0f42085e3b687db273907c610b885b0f421db418681f1115e1ac20f8c30d0ff2281402682170c9207c453f885b0eda536419488bf11ae28b44c38a75116e2a5a46bcb9312b122fe50287f9009a0c3453f88d715010ca6324897b16aa21644e98801159228f450194b515550c3650281f110b61db41868c0b06ae2e2a186c3570ff2013450281f1150229fc3b9877510b617ec45f42178f421fe40f8885b0eda1f6c35786b1042e2e0c31f8eed296607ac9ce835c842f1fe442d87a10eda1f6c3588205140a01340f88a8114fe1dcc3ba8329042e57740f3835d13de2a1450682150e3a0c3210bc5970ff2216c3d0876d0fb608143588a05009a07c46ed856b09ca18442148e050d16085c5c5c9ef042b08545394a05905a1fe67e68a8683e33f345318fcd150e1db442d85ad06b6007c1ac8a7f0f421f6c540804d141a1fe47a686b108b207c405496670695259e49c8945230d248ea2f8a1c92370b2c39a8ce48f433f343d0490b8bba31aa3d0ca87105a016453f885b0d761b2454087a111af28343fcc8df14f62a143fc8a288f43216c35d87a10d921dcc3ba88bf941a5364542830d861a178453c430d803e1a4c53d8a7914e6196c1868a090a4e29d44e889d5049236d44b489ef2232349c7cd861d173109261ac824890b75b9c54047a1950229fc36396e28a131aec28446398d761a2228ed5e912de115c4ae4501a73a078425d84572bd20fe224fc7950e2108ae485822a893b31142b544998c720c5214fc7c50f9609cc14f8846892b185c3108b2888d314fc8dc434980de000424f434388461b4c2d08499092a141450242cf882a4e7210aca85141a0854541883f10720d243f486b9009a1e744dd89c114f24c740878bf110ae31e42f081cd0862200438c8b8a842b2a1435d82cf017208541fd8f7b0d1a1a240c787cd1b210b3e5428a811076149c0268a790bc20b3c3b687a71bfe29fa167c04d14f22a0429386bb141a004c7a6843108d631e46da8967064a29dc3ed81e1150a013453c85e123ea33f210ac6bb141a004c05c883114520d0c54387a1086211a448d89231b6a2fc442d82151b220734108819b0d1a1a2c6798b810e322f744008e2d14b6176c53c8105282d085673187bf0eda4efc3ca87cd028a29fc3458fb70336084410a829b059e26a446b851d0c4a140424e8b3c8f4302e451486bb141a043c35987a10f9a073431681f70d16066c10888bf183e2e3c63dc2e914b531864188a808c7318e49ce4c03987e300c5fc80810ada311620e939c980731846228c0298c315b4622c4251a8930fe3058df117f2070c6b4939c98671cc433c4c318bc23a7228dc6190bbe146c327422588a20892613c02d0eba4aca112c6bd0d66065c99c41f18b3e2fac2c7863f1dda208c6c888af03e2572c1124b6196c22d3a47ec8fd2a2e10a42b54bfd827a0e0a143c287070516e643a85b91d7912ae3bd84aa97e70fcc7bd4be39ece1aa24fbc9f700d22a7a3ebc6c918691a862f0853f187a1be4971469d92ea2fc433b880107f61f5a341ceed262e1a0a16ec35505b9123e224848e85531a84154869c809f1b6c0d486a5009d2f6e0d584fb03a92f264dd853f12592efe2f68e60974314fc8964b8b8026084c8c6846a96e71b140f686b496d357e465a4b41906236b2590cd2318dd18d62f38634962f16442c580a917d12c360818b028c5f18bc92a424980fe169412490fa96132efc5f240099612058c0044b09ac7a058c088467f90ce1a1c0d6867e960f1afc0024b0597e248ca57bc15510392bbe1a981f884570b841154ae9915e3642562cd57072d2a6605a91670ee126761a6899d016a169403f801f01ca09246a680a702f529c657d83c094d71694936430386061aa252fc6bb28c90aee2cf82ba94b317746984a4b8da6310a502c4e3188526562f086171abe467248ec351132502b62cb88330d4a1d1c10e80ac9207185c2f38fdb1411183e9638b76851716943dd835b0046183c3009499136659645918195074e08c41458dcb047a00647bf47ef833e009234cc699063d055e0d28157122d13ce2938ce70f9613cc14f88728bf7166c608801b0d8e114451d40678bf6019c3f748978c4e45dc32848938c4e))) (q (q (ReplayFast.packedGroup 6 0xdc4021907702a2201409482f9030e0d1c037888311322ebc07c4187849e2a0a022c05d183e0e2c17f8bf1100a04a494882f9049e23dc1b3854f008a061c134872b04e241dc1b881510b7603e444e888700de0d1c19c8ae515522b1c52a88bd12dd061e022854f02521354427888904c9017660f838b05fe2fc4402812905f2093c02e854f008a061c132c06f068e2a0a0c3cbf10716201494884d5062623dc44188891132213c6dc827120ee2b5c1b883bb0b7603e202ecc1f07160bfc5f8880502524a4426a82f9049e24b40c3834700ba2b4c881948e830f24b45f892912cea1bb460f838b05fe201409484d5030e0be408f8313049e23dc17a827f15a62b5c8e595a504e241dc77d8a2506e22b3402186650cc6212c426889f1112233c1328349a2d601ba13fcbf107162014094929109aa23dc6dc8917109e21bc44f8889119e0d2485785e70771061e540811f849e23dc60f8bf107164a444028e4f1fce1354245854b023e16cc2f6818705f20bfc427886f1112233c1a483471ddd061e08f88f717e20e2c1898e4f1fce201494884d50bda21bc4678b770b7622d417a892d256a061a08fc31305ea4ad42bb827f17e24a44396838b100a3f9c72788f7023d15de1b382f50ffa2fc412783130f7e4a4438c872d071620142ed848b0a9613547f38e4f11ee307c56393e715a652c48098b070d16066c17c82ff0252213c4378889119e0d2419c896f14a9122e5f8824f16960c4c554848b118e22649198af30aee0e2c402929111ee307c85d8acb05fe153c03183b9125a09941b74b4b8aee2fc418992910e5a3f9c1c58e4f100a23dc13f8b4b155a42ec08fcacb023e577c5bb818522c2232a565cbf125221cb41c5880509aa3f9c72788f7109e21bc277889f116a233c49681b116ee012c5654b4b84fe2fc4948872d0716201426a8fe71c9e23dc60f9233091621bc44c88c7116a2ddc1dc82fb068a06c40008acb830a58ca1dccbf124660e2c402929111ee153c031892d01f205445a5427f97e20e2c18987fd0f7e20142ed929109aa1c647f38e4f11ee307c17a836705f20bfc1a38129109e21bc44f8889119e0d242a78063125a2d2c13295311596544c809896e84cb0ee41dd827f04c92d2e4db8c5316aa09fa2bbcbf10716093c1898805252213547f38e4f11ee307c2d9916b0bda15cc556884f10de21ac44488cf217615dc17c82ff068e0d222bbcbf1071620142f6929109aa23dc2bb8b4a9717426c4db4b7787160dbcaef82a321352d2e277892c96271964558467d8a7e29da338d27d03ed15de2dd8fa1030a577a189c04d062513be13d93bd030d08c62bb8231039d0c4e2778a7884c3301c189424f84622fc41c587fd039e237c40240db969e075c06d4231969623dc5f8838b0ffa398c94888050e3213542ed82310cda093c0cd827b1bbe33cc43788b5006607fc0d888df030a3b84a0b424f84622fc41c588050bb62c4c60f82f905fe016c17a856d0ad210742d2896f043908c653d8bf107162ebc53c8bf1252259d41c588050bb61c645a58b13183e0d9c809824f05fe016c2b68ddb0ad208c42d084291efe19f4a87802b005a286c999836b0a2a495c13096c6849f2fc49488719071620142ed90131b721bb426a8e63175e23dc0d2867110de213c467889f215e03ac2e9861516ee290c175803f01f200c41dd824f136d2dde1db8f1d136e012c5bb4b7d86723c5c7584b4b97e22d2cafd8a8096ef426c5aac03101f12d2e5f887fd25221c641c5880516260d9c5408a7b11be393c0e28a7e96272fc43fe82f506ce36fa2bbcbf1071615da564c7fb0ad20cd471d44ef97e213ba0c3c671030d13de1f385bf040e131c79484f7158b103c7b984429587168470c4aaf882a49b42b54aa58c0220ea04bd3570c06025a54bd54d1f62175a51ec6b90009147e28f86190c9d288e1c490ae94370dac2e785d094331fa45d987ca93671a247888766915f1af4002473b8cbe22aa322c5690ad61cec21444b980ea15aa159c00d115d07165bb804d038a20ec30089b3032a204a148c04d0326572c4d9883a838b165c52585a5003a2ddc96384b309720acc026883b0fee1fcc3009435174e0a44409864512de064c88d80290e2207143b68c01039a2a1c10e84e11ce6290a508c79b0e220954a13497d8b4e28b2176ca7705da49124a4cef710310896369805780ae089249dc0cd107524ce51f84e1141a290c53e8fd1200911360c8803b236508963458689129a108420b88ae819b1b4c5438933127625f44b8822514460334514844d143225245088f5314351136540846314ea113453f40cd9d0e1b4c0664a239d0e0ba41ae4225950e1b4c499893b12e23f341128a23142b29d42ee8a78844b24ec369893312e2118c1128a751502177450a8ac3089a28c2112c6d3126624ec4b88a871f9a08924b8cdcb0e9225343448cc50e29089695885a712763bd449986d3150e5a844ef89e3127a316c68f896914ea28b45178aaf142608944b84a2d9a1a0fec3278bd1040d288e77a85cd003620645a5881913be278c62d896914ee193c2bc85190862124c1fd8a2292fb24cca75493b92fa24ce36982e312664bfc0114933a73a0b8436982e3140a43dc00d893b12662a1a49dc59b089228ea499c4e112663bd4935893a940b372c3a4897ba58e1a248d98421082e) (ReplayFast.packedGroup 6 0x16ee3e6862c895f07048f783571796158424c434b869603821eed2c70d1d0ebe0ca868e84c731dc9df8b5a843f108c57c869e82d301f40a1415382d63272068c1a7072246a2029c2e3075e47d4006810b00a61804011836b0ba62a5c257815304c64dd43ad881280a70ebc8fa800d02d2042c01b887100a6185417480d1043e27745f88c19152e159210fc04d150e29fc46096a11032087c1ee40d1a3ea00341d7810b006e014c0268871113e0ba430a8a8702d200e42d085a5150a03441b585db0aba0f6c1fc89cb08be2ef404296a110320f760fb86c117bd03461d791f5007217246e8856d04c600a49364053806e042c1d78871113e0134543816923ea003401c85d30bb214b42ed86031ba20ba40688a852cea0f6c4e580530b4a05fc0b783b118d20f743b684870d821aba029c3db13962ef42ce804d150e2304b5080530d824ce2068ca87016e16940688993107640a42dd946b1711227e661852d218121c60268838875f47d446184bb06d64d5c12c95a30526442a068c0d1019615aa0b4d1f502d221c4143cb39202609649ab4169883a003444f816902160b8c143826328850a1e7888b07050d098e006803726ae098c1b5856d221612bc9ba83ae913f042c01b82ef113e4d5ca21836b219615b48fa84af097600bc131813d2215227e86582ef0216227c1718f110daa0a1e209868f05260a1a44fc04d150e042c1d8816d07ae174c78886bb0da61b34986960f1f9d05a6085816d2886432c788800502da042ca21889f21963c44583856b078e174c171816902be22bc76f8d150aba3b7c2d748af97c2115c8fa489f82160f1c0b685d328860b8c2af85631e22001435e889f160e007c1af95bc913f042c2e9860324da47d244ec72b0e52219a437c5c70b863e842f1886a909b25a451645878b0e29e2410c5e10b0f161c53e47578a7e02548c18c5b0445161e29f8f53012a0e5c23089ab128e19643bb8bf1120e127a230c53f242624b445683bf128e258c4ee83970b0d03a65438ef52c92277c62d85cd14ee15f404588ad13c625a454084612aa615e407485dd2232147c51589df127a3c4c79a40e981d22b02230c46112765aa2230c35b08c11bde517853f1461183641987fd15b6196430646e79c862a8a350cb13156509ce13989a8844725544e889df0b8216fc75882228c1b2b444198ad48bdb2acc5608d4f13f516eeb3a880113962ef495b459d892a29da27fc9df06e7347c62d93eb290a27e2137c9e312d208866938a8084374e7417086b70fb64844110821b0629012638b850d191d00260048590808f23dc58e8eb1076e3d5488a914109fe3f7401a8049008e233c4968dfd06e609bc812458795f636c479d427ba73a168c03f827a8aef1b2c228859d162d153e1ac8beb0d7602e41468bcb2192070440782e301ae54d4273934503f220ec592876689ab41140df8df0893f178471688050b7e170413e84c9023a472a12fc5dd153902be12f8259015e03f4258802e8917407404d896685bf0b7c35043cf925612a21d4c9491ace592a194ce3523d21c420a7c82d009a2a140a78a7883f31a341f98b7e829f1b2402687a70fae07d435881e706520ea405a882d0c920d6c0fc88311502053c73586af264e041c38c8a77102a1d5c218880113a2316c8cc414f902a1d5c02686490f4e1abc218814f0d4201341e78a9f15122a8430b8cc8879f20543ab87a70d5e10c402682df1e6e122c68683cf127d122e204861715190b7e2bc894718b62fc44b28d27151a2824547414f8c922aec0a78aab05be161a1d4c82d150a01341d48a7888fb0ec471243a98f4e1f5c1d48a4288e32fc448385bf093638b438c8106875327bc36487a7105a07d43eb86b103ce0ca40e686af0862013453b88df0c2e0e5c1d4894718b628a45f8896523de0e545408d27141229cc53d847d05190ea630b8e4a86531e9c357804d105a1f6c1028eed1fe638941948b5921c2057c1eb859f14b64e743068649043a2a14ae5958d145233f41d48143040629d449e8dc90a7227da219ceed27ed0ee63b790cc87171c6c866400f801e00ba1b8c30312dd0d2600f8248862716947c88d3f02c2250a181c4150ac90bfe416893a853f1d0424f42919b960a4468e87490d124b1c50284d92a6a37c46a24291986e50d213fc7491b9620cc416829f12e2253413f8b39052224ec45f429f8e921a246e582e325fe348213fc7491b9625c44a6871116721eac13f896f16ad09fe3a486890d6611c4181427b882a15aa138c4570d6e162c410859084cb2fccaae41b191f222bc6214187a6ae286a076c273053e0b3446a892510e612a4076861d0b85061630a94bf1ebd04a625d836b0e9503e621d809506722cbc4a2831f198210cc9f592810dcd01761fb87cd07e6358a022c2f5062601146d6404b9752344a022c0f903fe011447b8bf107162ebc948880504f6135442784ef113e24b402e804b000206144b540f997e2407a02ecbf10716201402288f7136e314c0c285bb009701145f8929104f60e2c40284d510de233c43588b3109e227c47b81b1199e42bc02580f9006205445c54045983e0e2c17f82f9023e23dc5f89291100a1354094805d0cda0114132884f2396227c4448187068e24b437b836d06e20544021834901f109961c58bf1100a17c460f838b05fe23dc5f8929104e2)) (q (ReplayFast.packedGroup 6 0x17043288801100a051c13e8b7a83ab17c44ee8bf10446075453c42238a9620140128d672bf20c9c96941d58be22a1c4ee8bf107b61bb4402880104fa278c4b4890713be24f429c861b0b7e1704264811d03aa2d4453941d5951e349c8e54057950e152c283802514f2186c111805703aa3b0c53b8a7d053a29ea0eac0570a0e152c0128a790a72296c0ea875713a1075602b82310a0e409c2a5802514f214e48b585870f7e2a1c53d8a7d03aa28a41ac8e268b0f088c5a5854f85c628a202bc2230462141c81387bf150e152c0128a790c36015c3778a29245221ea02bd0270db22a1c2a5802514f2186c2f885a721ee29dc4268056844708c428390270db21efc543854b004a29e430d82230cda153c42a858700af015c46045878c3614e44ee8bf1120e29f47a9849e8a9f290c1118e8704620d742838a870a96009453c861b05c63b1c2708a7d13be27bc50688ed0679088e53d850714fa08c4283854f150e152c0128a790c3614e42f886590b0e0bd452188ad0445161e32c85070a96009453c86df1451153e81386d90f7e2a1c2a5802514f2215453e8a7b0cb214e451481d521d645aa0eac6590722290c5068337035624b40ea45078d8e08c4543854b0be2141c49d83270a9e167453b83c30a6e58c46b3924b128e29e440c8e310f6d153e3638451181624642dd86b28a0f1b1c07f86c708c61ff42ce883b0d262a1c2a585f1064e29dc53d83c30a6e359c53c89410f6e10c47d6967507b630f45148c4b13a2018c73c8f148463153c11896b7169508c62a582311ace29e429c85870a0e1c9c4ef875794fa383c53d47278a0e2a1c2a582311ace29e430d854f0b0e592453d8a7d0cb21a9436fc5390be219be84689ee8a0f152c1188d6714f214e42a785870be21ff42bb883b221e141c71142318a9e2a1c2a58a5b0462277433786df0c3629e42d680248dbf3b1c543466f8a9e2a1c87e89d1127a152c11889dd12c6251c17a86df0be2167475887272d2e25f4524454f8b0e152c54396b70eae00946b38a5b0b5a16742a783271451153e2f887ad0a6e153c76589f90cde27723d6cab714922ac4758872d2a79153e2f887ad14a6153c52647ad9d622e7c8b7475794522a1c53c861b2d6e1b7c2f88bc50b3627bc521875714ed161e82790270f7e1bbc543854b0be227bc5218a29064e00941cc859d0b0e29da377c66d150e152c2f88b4b0f5a29e429c861b13de320c0348939127a312c5de890513a2423440c86ef093d2d2e17a85f10b3a2d32112c04d044923e66b388f90c1e54d431c4b378c3635b47584b21826e05fa4d4ca7f1502290c53e89a914192c4e32c8be69283251c62d8bc713be25042ab484d93be21344f14a9f8eda1aba041c0250106289441d41cb86a20bac144823905c2072a196d3ff065923665908f5489f7196427d8d28859b2364166405d986a490402e896e8f5b1b4c07f802488f70adc23d418188a220c486093ed14c2208c0c0801a8e47165c026871929b22a7c3d687af007a3bb439190c123be1c048d584cf05ca0b8c9984a9fa9b21c640268a9f164a2c4a58bc4870eda013454f84cf20c22c5c592c4db0e1d2c5e243876d009a2c4e3b08a96960f2c1c3b0872317392c1e0268a9723be00b426d90610e1e585c3d68eed007a02a45c14af39452047c4d1921895af003422a940a8f3f1e7c415480387ea1a223aac7551005184e01286bb1782359c8648bcb1c0a4e7420d86132bc12b560f1886695a70bbc35d8cb2931f1aec3d38e2505a63d346c88e6b264e1c3c4a8871727064cbc9d281f69193232458845b78e3a263c4e885b69597027c345448983821b245e2828d0d1a12bc24480d49583018c59b4abf90e622720e2c8f9038911762938a9088a74c9c22e85130e1d10362298e088567242420642578c1237c4300825705651f1e3b68c3a85bb00641aa8d3305b917fe55d8ab1156e15c45048baa82c73e4c3f5415b82b6058c07342998ede3af49778fb90f8e0a64862428984720a2411d41619dd217fc2e7816101cd2aae2ed8bd68e7306ac19b82f91786307c39c81d49543268c4d08bf1177a408c72c8872909b24f462d884c83730bac0dc4a9f8ec2477a3b4d1df0ed2376a44fc2eb113d2a5e2cb91df1d1e18423b3c82d1de9153e3968fdb100113ae99a881a81ab1b54275835703820354544801d01ae153c18a939d2c761a34149841b00be1d9a546d2b10b3e239400f831305752a260e086d506ae0a341708f449463089c4198093127527de35d8833186a49040f682e90a260ccca3282c092bf0fe48fa479f807600dc2e7443988721a2a19ec33d169d1b0e8088db3174a1b0c3cf895e91671c7445948298c2a175477a476990521da2391c7230ed112762d2849c8d3f1a7c25449b78eee298a4d4cb6129f10d2613d8348934f442c323409380ee20cc1a18093003525c69c6834292d73ebc42044d58dae13524b3c07f1be2204446747a38c7a4c5a16cc03b0f460b62267c02d099d183e47c860e92531e9c76948cf86aa4fe2461cf4f0f9a359245fc03b006e59a245ec80d2bb62c8a45ac813052a37c2459c527134e339a457c03b24224da244fc1b9271600721cdcabf0736293226ac80d09a921c6685958512511d6e0e68bde8127024c1a1469f924e2c42316c4571e95180e03f8355038212620f3c1e71999) (q (ReplayFast.packedGroup 6 0x20c4051857709a1028e02496b70092167404186c70206459c14e804d14f214e42f880e10f621ecc01e82df2672112c8f980a32bf259544e589051a8617040b881f885bf020c081829d00921b1c07087b10f6600f42ce9167009a29e429c85f105de57e4b2a921114ee27444e586b318b624142188d430af617040b8808b03f303ac1bf40e18f3e0fba024c08318c21efc0a38083053a040c02680e1029e1e9c71286af0d62301c0fc87db1dda54bc02441f98f3e19c2070c5f101c210ac2ce82df14ee58c448640e18f7e121c041829d009a29e42a580e103f221546328ae9084d07e608180830a961e7c16f8f4d1b222d5c0fc40e181061efc2f887b301c205c4219859d0ca2598c4b144338106167c21941c78efe28a2070c0830f661ec401e801f0a96071c2cf88550152038471b837e838f020c3d987b1003e1efc081804d14f214e42f8854b0ffa167416f8be306b20b9499c84312a0e07e48fd88010616274406f8a7718b6071a16fc7bf09f10a760818083104a0a7436396b7032f065c358429d810620c45408825009a29e429c85f1053a127c215859d0d5e10c416f8a772c62251c8cc44cbac62251c10342df8a961ff416f449f853a020c41286b10206065e0cb93f0884f59d44298a7285a70b4c1f7d2110d610a760418831028f1aec27c4103828e040c1d5859d05c20ba457795f9099629ca081c14701060a747758083028e0a741708151009a040c9d2849e82074f3c0818592853b0b842f88613010631842f889d512d2167453b864f0a32194404189d1028e149c0268a790a7224f42aa83fb18b63f8c10389f1086204049a14147862e020c0268a790a7217c4213859d053a20c41f7850913a2274c4e589d5127a316c48289690aae17043288a771502147c02181471fc626146e689fb13f21cb4ab5450987de020c41885f125a50fbe17085090fe6020c14e804d14f214e42f8861313a2156c49e83ee8c270ba4b2a455b8a72152c4e8893d14fa22ec33088ac853b14242d3829d14e515466308082853b109c2ce8083009a29e42a8829c8997020c0268a79053b17c4418916b1a822a02123c5390be245ac6a189d11396275449e890512d2155c2aa85bf0b82147c2658d2700860f8c0a3840f1e66242444c892510e60a742548775048e2dba284c5090aa30ba417095f88a13020c0268a790a7245ac4e588ab0a1219b41188083084e013453c916b13aa25a42ce85f11502349c4e88c5b127a15442ad94b50b7627d49588a8a8b77081c79292ec8ab728bc51586d314591546041804d14f217c4213859d046245ac4ea89691502349c1a6895314e51426b288083009a29e4213859d0a7217c4118916b139624142e085bf13aa25a44e88c5b127a2a0469388ab0d42081c976903b1e523c92213c0831062142421385512dca0b842ad4587950229ec47e8a7c8ab7020c0268a79150229ec53e8a29141a06ac47e4551884e13e2284c4270106166c283c83109f317c45408a7b225e29ca24fcdd503a911663218f8e884f2a341188083009a29e42138e87069a0d4454089ef14520894a5a8a7f127a274491244278106152c3fe842705d2116402682e11bb110b604f842c88b3027c36a82e9085b54ac5654427846246fa1f7c555013e4832118c831010507562a587fd19bd05461d5822a8107409c02b8a870a961ff40a88a79004a359c1938a5b1b5a2bfc0414151a04e1efc54385f10a72186c0a8836703aa2ef4482881915f639642df85c109f203d458888ab0df20fbc97886651089075602b85f113960b84b2a415198f6015e2a5815114f2359c52d8025150e17c402b83271b5a0f0cb2a95f91d8a16744e889cb24d21a9447088f5043a202c51440578a96015c0ea815114f2088c6b38a5b004a1aec54385f10ffa121c118863923f62c3c63489d3076e361c5228a531f322942118c2310b3a152c02b81d502a229e41118487004a1aec6b38a5b150e17c41fd84271b5a564c21589d1139624f45de855b163a50244f54427950e08c4312859d0c2a152c02b81d502a229e41118487004a1aec3fe8bc11ace296c3098d2d0a1224642138c9308b2130c2ea95fd007a0a5c24f842d163a2914528914b15423e6224fc6270c4a17c44ee8bf11002201480f94288463152c02b81d502a229e41118d67150e17c4b328ebe844723e4012415183aa17c429c815104461aec92542238be22a1c0a889dd17e2200430d8539120e16fc264880504fa170408e89e312d2277c68f81d50cda088c11883e3004e243c2078d271f2a2b6c677849e846305444ef893d1df9088e0a889df127a277429c81d50be2155436685f117e248220a8ca870c3614e40ea85f1044605442aa83fb131634d4460415180ae075411185390be2054438c885a82a32a1c30d8afb1032207429c85f11c5a30f44e889cb13aa13e448289690b820544588889b04623ac42ab829d8086046c07b42318d262a1c30d8539148a349c97886f91159088e543861b0a7217c449c893d120a2744400880504fa170408e85bf0992207440c8afb02a213e459f41d580ae29cc53d85f1225e2a1c2a58057046229e46b384e103aa20742ce964b0be2088c4e588f513a2238452d802514862a0436083272bf236b4514880b08561542118c1d5150e17c429c861b14f629cc5a88939178e24f4482896313a2) (ReplayFast.packedGroup 6 0x2e653e87fd1502020c543804d14f2237c086802714ea02e4079897112ad03ce53e87fd1502020c543804d14f2237c08680b9004e29d417a8a73020603cc5468700821b009c53a85a10b2e29cc081c59d191229da05cc7fd01062a1c02688df14f22a0453e802714ea02e42ce8a77191229cc84884230da6292c78882c30e8902e652180ff01062a1c07980b881ff0cd419b8e45141903ce0268a791502009c53a842314e6036c53f81f1198d036e212841d084601341618453067502e60138a75009a1ff446f82f50aca15ac54b84cf00b613a45a4820305de57e2041c7fd1a2101b658091f480d7009c53a4063a8b609b2020c041063901865398a77132e29f2024c3290e1e26fc11e402784622a04031806b00da009c30a823100c201242a584f9013e0b8c216939d01061fcc2c54083a3560fcc1ee406b80da08c4024806b2a8e2b62035c231090e01b402481030106013453c871d244a274c6c3943700d6214c548406b8106013453c922513a2347c036806300c20124081922129f201ac5478399141d01b6013861500c63b6c030402780c20b8c013406b8cb202e2013ca5b0462018417a8083009a29e429c85f10a96009c05d806b1a4e193c28f852501b64ae461e89d113a6272c6de893d132224142ab85550b823c8c1f180f501e601b407f88831112440c420884f034619e206dc5f11a4e01841ac872d14e6031c53d402794b6018c11880490106013453c85390be201ac693864f0a3e149406d89d113a6272c49e8991120a15542df85c11e460f8c07a80f301fe1cb40aa81f10dda12a4495810d004d055629c85f1139624142e080f50b7e274449e855507c63c8c0aa90ed10ce197c4928f2f0951055629c85f1139624142e080f50b7e274449e855507c60e34086892b095209149b7410d8cda17c429c89cb120a16fc4e8893d0aaa0f8c00381a30b0d03fe1f1840f1e662424487892510e6009c254877504861cd437f40db8a4a146452d80630462018402481030be229f4400901f25a63fe45218a730f822cf41cc859b0da6506c00d8a3f141a125c21880da80d714e44b28963127a2fc448385551002591c96985bf07f61c6424d83dc80c729dc07f8083009a29e402482311502018c0358a7b12064b9c4fd406b80c223ec086406381fe0434041804d14f2040c02482310b3a01ac540853902aa018c369809f12f62b2a07fc10d0106013453c80610462167429c85f106b2169c06392d314ee27444ea893d18b625a407f410d809208c42ce810d1501065e5228a91141e44945494155832e05544fd89031599065e526890313d5055697389f9142e25fc1cd410d8be2319a07fd1830aae1944045805b02e2038a035c2e300c1018e53b8a4313de29fca938d1680c328a40418831021a01ac0318083009a29e40cb81d50176167c540844101fe018419b8a0c80c314e42f881f91cc630c4400806114e6551c5068719167a149c45281550aaa155c1fd83fd15821a3c332894d20361c4421882258f5e0f220aac1d712722f1c5978963169e0c7c32b815502ed07e629c85f113a2274c49e88ad1b0e198c3328a73141a493448d8ac10aad07560cb806b0206020c0268a79043a07e40ea89d083f3152c29c85f11cc620045398a8113de320c38c87330a4e4234163893f033613bc63c8f3d0d1d065e086806b00c601240818083009a29e429c85f11d0e0cd40cb835d03fe07544e88e63100227bc84682c715021ccc27741d58106013453c85390be2152c67141979502413c11283cb148504360248a7c81ff040c521406b809229f41188a7b0106013453c85390be22a0432c806a817314e42f8806b8e5a4b8a031c0490106013453c85390ffa167407f80bb00d615443df80b900c628d49738a3280c714e42f8806313a2272c4ea893d18b624144b485bf1a4e22b4070c207203a3ca42dd406394122b3452c8062817317fc35090ea80d729dc0248a7d145203fc05d859d0106013453c80b90106318433680bb0106013453c80638a7217c40318bc717e2241c58285551fce01842df83e31b09018e29c85f1128e258c0318557127a27446d88fe71b3d018e2f889630ca2251c8c18149040e10f403580631b3e05dc1c888a32c42091a05cd19d14b218d44a340a387362ac2024c10d00921b0436384f88093043405c80490a96028c2ce8103010617c40fc87a7032e0382086c0830d76075405c80490a96028c2ce8103009a29e429c85f1045e0fec2aa810d127108be34681bb267210c42658a7681730124051859d020617c43fe822f169a02e4244422f8106053c024854b0146167408185f103f30f6c92789d083ab012405180ff8b3a040c2f88b4c8147028c041814701fe141a0a3c59b08a2162c4118b9281ff028c36480ff0146020c0a786c90092013453c85390be21ff400e8831051a2f040a391f508ae0fe41fd8555127a27441178a80828f040c10e8083009a0752051c0830092006c051804d14f220c40a3848703f21aec1bf41478106012400d80a31062051c04187a70206012400d80a3053a1f6c357946705a50dfe14e8083009a15441bf87a7131e1614357437f8106012400d80a31062121c0268a7905bf29cc6638a7e853b040c02487fb03c20d720fcc7fd0be259d41ed898713a649cc48540a38d8e166c228883114750126041804922ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a441748a87150a0d9c2d2859d030e38b438c87110bc228a43b68a77186204622adc82d0aa32a14294c0ed145114262cb89788a0f2e748ae44f980a60134174915d10d24d5c89e91f4898b02d444f41198c3614fc8de89e311a616fc2e089691356194432781191e56131444c886689df29ec5068a81145235f453f44e389b63a42268c0971451031634e80c484bf2adc5588a9d04be287c54544cb8a72186c6168a2b18ba27c2254c5dd14e912862e69552893f01ac5424489a4fe07c2229c9ab14ed11062b28a6b0ad910f64ef906714ed109e90c8a80880f1fb44dc8bbd034a06ac5068427080e10ce270842d97ca2a1a213c9b9084e10aeb5388aa884f26e45de85450a8e211454384118c362f9440c8a7d0f1641d452d440793722ef40f686c5150e186c5ef8818849f37c4127437f86fe15a214ac2d705290d7629383b8808f0d7486b4001981a011c0008fdc87ff16542084307a73a0c1c69543fd90260e14a0a43ef901a0fba1f8c81307df1c4412c8df087b727946cf43d982420bea1e1ce7719210eb62fa872919610e6e395838d1399047e08f8bd486071e9ca548199191a0fc2127c303049d0e6618195c886ff235c03a435d8a8624b2057c02b084a15b493695ca801f097412c80af007a12b4992800e86230114a7e42dd87f64722169cbfb2b910b0e2d182dd29910ae60488872851b0d5436b852883ab212c45441c7813a0c740ac8d8a8363087466f40fb8d7a310c07d87410e924cb42d088350d7a310c07d8741265a16840d8826d17fe1e9c5da8bbb03aa47d476940fb838e47d435e842304da03ec346844b051a08649e341d584da1af4211868d08960a3410c86b4838f09b42118bcb17fe1af46218edf01f64d24957810118b1061e4e889cb11da2ef440e928a81f71af4621826d0ec64cb42d0842317961d4c8518bff0b4620dc76f868d0e32475c1618101057210c4227844b0c3e275cae380fb23ea061c95785db0276071c3ce864114da05bc4f487ed07622eda0e3c19b263a07340e383b129ea075444041c782de1854a7a8a4305a655d40e38a8485a70c7c47888d10b0229da0eac8eb11e62fc44e2880703a90b0e13686bd08461a34621810f278e1f3c73642b9a77e4de214ed45b09810a6630a8ef526ae3a6a136c6bd125e09b2146c4230d7a310c2fc87990a06138a136c6bd08461a340c98f7a849f15942b4841f0f49091e80991f4848b26ec4838bf10bc238b437a8bc8848720ac388837b0e221c3c7208199235610747b185928463432c5ae422f97de165c380856b06221a32101c8330685068e5c881a283f31b6c94741f19d7a0ad4252829883ab2bc452b8d711405068e25d92430ada3b541f989110079035630190c915fa0b8438c83fb09ce0b8c9ce88fb07ea068c0ea838523ba0a4c1d681330bae07c430180d514f22a140138c651062296c54e8aad148e19245dc41f195522bc456385730a72371c40441d5a1922bf427381a311f6180c0e08d5b1702035454141a383822fe486a8d5a82ab1ebc776410d8bc232c2081cadf108638b207cc4a10bca16fa079c9c312d226e45de889681db020c04b80f314ee03e4b5b80ec81f3009c53a80970b42020c07c8a43106202e2076c2f5004e29d407c87fd10620ac4543835d18fe03b207cc02714ea20c43fe85a105ea24746d68c7a81e7009c53a8097010620c42d0849501e631ec0138a75012e1684041883114fa2a1c3fe82b1066a290c05c8a43092a5adc4f78095135a03e44ef88ed18b644ec18f8d0f2502150c58a40f9804e29d4b5b89ef148612546248afb1032396c43982b914f603e45f88e631f56523a07cc09511d6251c18f869b1dc903ce54387fd05ea0d9c6d6824f123a277476340978106009c53a82f5012e16942cb801d0b3a03cc54380f914f2040c52d8dad049e1b6c4ee8ec72b9e23041a8876d07b20bac4b784bb1da5040e0798a8714e629f40138a75012e165c53b843b0b3a16944f7810327d65b02081c9ef14fa0bd44a78c5b11e6277c624881905d2290c10e91411c9626b434b8b150a86373a07cc0f3150e009c53a80970b2e29dc2ce85a513de29cc53e853f233a26544108c5f202e251c62d8173049e277c53840f39062020a04bc0831062025c543803314b602e4b6040c59302277406240b994fa2a1c0198a5b141a020c3df802714ea0bd40798a7b0e720e4405c40f38d9a32fa05cc33717b5025e5398083004e29d453e82f50ffa1b6c418928f150e24744f7821d1486025c2ed85f50bee1da42ce8a77087603e49f58e4b1a32237462d81dd077e2b244ef839118922cfa04bc02714ea020c36d8831017229e43fe891d14fa040c07980970ac9040e5218a73004e29d436d928f13de2a1c17a821d14f6013c32c859d14ee489c21d80f90f1a34644e58961077e36e495540f3804e29d40418a8705ea1074079859d23ea0f0a079c41d150e03b68fa80ac8173009c53a87fd01061b6c418891d14862a1c94789ef05ea178430d8821078629dc02790cb0e01020e53e87fd1502020c543804d14f2237c08680b914f6161c50486590e5a25dc0d681a5035627444e989cb07f628344708c5b1b0e24140798a730a4e214c672840707fe379c3bd877901d903ce53c87fd11be009c53a96e515865adc521833513de395c1cb92e314ee3e8454b84c310d5) (ReplayFast.packedGroup 6 0x1c1c38c806d005a1db486980fd173a4dac5438ef5022f20644f080b99b0e109a036c049011a47d4171806d0e120e0c14991dd168a02e420c841d0f9a1daa05cc56d0aca04f4535406d811a47d4177806d0172045c2b5856d026e169408c41178832045c01741198b420a1c016859d05d2275c17180490eda02342ed855d0c22133c5a484b12c2e257c289845f0f4e2a1c08c8171185d04ee2b4856b0832184205cc2ef011a01248fa828714f201b417183df005a1db4174926d0b4a04ec542859d0172091c12c870d005e130c20c895f0aca2d2421885db04ca1e5c3d38a8101da28cc6db8a3484cb10c43b68a87148614fc542881913be27746a48d4b18b622b4483827d14f6160c2e0865f0136047459a424787061c545c283f50ac904ee46b8137902238746f840b9805a29da036c08d009247d401682e900da04f409f807d026e0e0c123881313ae097438680b9082a107409d416b863e464453b413b85ce04662ce876d14862a1c320816f26d600f43d488190bda15c427f8c8681730234024802d12be3a3c28985a108be00f43d3847480db023402491f500da0fd438690ef0ad901b6171806d105a041c2a8406d805a0ba4046804900da16944eb8715023229e41bb96170eda2a1c3208ef50172204c0a18a8502e2206422389e28173157409d895f02de2de2036c08d009247d438a81192c2e00a4016876d1d1e15a403683fb082a176c6f8813b0b3a02e41738a870c8205bc9b5803d0f5220641378c8681732a1453c802d00921db404580b9020e1e5c540816b13a236f40b589d313aa361c4b481f9213a1cb4966845c83f32ac488c8a8e82d7282453d40b98eda114c543402d80920ba405c802d23ea165c747802b082a10741fa83f3116e585c2c8858b0f760f2405485150c8d00b68fa82ef017200b4017850900921db420c84b105c6257c2068b492c2e49b42188457007a02a45c1861502aa2a1c40c89df1a3e05a653d8c3b14f900b605c8597005a159408bd1f507ea568a016c08d0b2e02e4004839f04b200b48fa8b390c21002612c838323ea568c59c83f7001102e62cb8049011a05a4384870727220b8c8fa8383017200bc5918e6921ba2a1408b816b12be15ac2248457210e2c1c0768c1682d7165c1f9858b0b96133a08bc5970aca0fcc2c58155107502e601490ef14cd012617482ef022e096412e811914f247d4024859701721c640b4802f1d1e105420e83f30b22162c45b816b00fa2fdc6f883fb150a1d843528e2d22fa29f44e887bd14f505a62748af481731c3c58584b11d1e00ba024c11706ee47d4171825900921c3c58584b107ee00bc74783f1150a1fcc35785288093045c1c091f5011a046412e82e905b600f402483f3017220b41f78b230c8215b41ba813722a902e68fa804907e6045c12e82db007a0e04171808d05de046412c82e902d215b42b285a10b4a117c4eb926d164205bc01586411062053c05c876a82d347d402483f3022e097416d803d07020b8c04682ef0232096417484e904f200bc2d085a50276117c4eb816f0c8220c40a7906101731fcc1324049822e097416d803d0e161c641c0837723ea0b8c04682ef023209641748f4b07f2105420c802f00922a143b081690aba04ec05c89d702de20c432040b9948607e40fb801f0d6e0d940b5882b017228a20b4c45502f205a222aca7913ae11542b48831026e11d6320816e88ab15842ce814302e238b44ea844792d23092024d1f5022e1c2c7a5825907f21064017841507f6097416d803d0e320e04171808d05de04641748a43106620b41f78829150e19041ba89d7003a05bc09b85690fee1fcc024955d14f659244ef8dbd18b619dc96687e32c550dd62d288d685b70b6c8fa82e3022e09641ba844707e611542b68df109a22a121bac1170e1647d408c8f4b07f2105420c83750ffa13e43b04375950a20cc41686412a7d0b6e08b870b070247d417182ef023229e412e825905d2016c23a8833105a0fbc3a48b230e9e0b6c4148641150e0ca403e837507f2145c20a853486eb290c218844707e6115400e85652a8a59243fb89df0466316c729837488eb045c38591f5011a046454284751d163b3c4af882b08aa2a1c04f90ac88eb2a1438c8a7909f211d453b44f990621f64320851688eb10c4288882b150e11d47294375945e2acc5588a130d422e3213cc5651d2213a459241878a7e49ea08cc25d04b2014c9ab803d0702438a08bc1172d2247d208bc119022e023417191f50e2e0fd42b285a524da421c5fe4119811a43bc0c387111646184208bc119022e061e27484db0e25045e046811921de045a08cc5690ada168486596c6822f00bc8fa93411faa3a2c308856c811b0df427c82e923ea0dec04683d70a0e1c5c1fb84b72182537c323408da3ea0dec1ba82e309f229e41d88187105a3bd4543881d13ba241c08b808d0bb620342bd8714811b20b454382e9103a277448389df11da23841ef8a4306ce3c0c841814302d2016c10e808d14520bec17e82790af61c5c3b6811914ed15ee24d85738cfa16fa08bc15f128616940be408d822e050c0b4805b043a53b418e8a290bbe0bec8d082fd04f221ac424809b011a27d20c3c37b09f229e41748a85030e1c5c38a876d0a0e1c641e68a87242e25220c3d1f506f60b8c27c8a79076212c41fa84b729be)) (q (ReplayFast.packedGroup 6 0x186c7a9404f819a013c6b3804900160ba4074883310622a1454380571b76260a074cd6714f2012400582e91486121c53e80e9154e2b8c50e8539224503a653a85390795033602780af844e127a02ac9af1aa653e2028c83305fd013e005859723ea003420e8e8f00a2127494a8f7b0da61b3400f804f00462fe441687f50d1e2a1c02a815b07ae104a02ac04905d2002c514800d14860444096841301160ec4a4489df11da03fc18e404f893a013c54240518b2e47d420e856b1d1e0b8c936404f8a5201260288719009e0124865863880a710e435488bf03ed013e02882e3009e002cb3a8a851066008c243906514f220b4543861b1032277c6de80b915010146028804905c6013c569405185d20144360804f0092002c02a8a7900a60bbc45780cd17de173c133804905d2014402a8a7900a6013c36088af019a2fbc2e78833150a1d949df82e30b1a1ac47af81cd0bb602bc40040cd85d2012402782e300a220cc54286c100161fdc8fa858d0aca306453d89d1141a29fc5148dbd28bd015600582e300a220cc5428055100227446de804f14fe29ec506945f14510156028883311710146028882d0016014401180cd090e0b8c0278a871dea20644ef8dbd09dd014602a8a79019a2a140058a771c5a14fc02889d0819b002c066805914f10336005848705c6013c066882d150a38b44e889d31b7a361c2d692191dc628e44918ad0819b16b4543800b090e186c08b40b9941a100453f40a394e629fc4598a80811b0e5c4f7406d93ce0e5c509404f85c6023403680a30b5a0124364859705d220ec02790a30ace432c74840a3809201b40468a85016a002c0268a79106206041778487014659d4052ce2d0172274a042c5970a1215ac21483f3116d01b60468049001601b40268053010a20ec86591d722da47d2036c0a5009202d4046800b05d2290c5428a792cea38b403689d0815f274447682e9043a05ac52140a594f2012405a82e914860234542859d0d92002c07d81e70146428c418829d150e02940e6821d14fe29dc2f0816b11d62c7c23040a581f6230c98e40a3811a1b2402480b50016432c31c89b309d202ba046c049016a0ba410e86c90016290c419802300ee121c4168a871292277c476816b039a023407d93f3278e4da400e950718021fdc631408d85d2290c4168a87001620cc24380231292277c036cc5b14f2028c53b853f072e22b432d89fc809329d40138a85105a01245438a75004e2a1417188331ace29e429c800b145229fc5408a0d0952186c82b96a114f6278c0668ff680930ba4543800b14ea009c5428833090e0b8c6b38a790092089c1d48ef509520292024ca75004e2a140058833090e0b8c6b38a790a7228a453f84a9291a29ecb5b865b0cdd00b635d8d911cd611ec99387168017002c5428027005a29d2005c02d009220b454382e900da0bbc005883301d203f4409830f01d6277c4f1896923ea04648cf808c8233359c4198a810d0229f469388ad14e61964084ca3114f503f600591f526ea12c46ae40ebac9220648cf876d23ea07dc9e240e994c600b46b3820c811b07dc22b8dc304e101b60168d67142901260168d6714f212a4036802d1ace173400582e3106629e41748049061e204c9ba882d150e02941d496490eda023438740a585d2278c4b48a8114ea2d3469396b714e50236364849b096212b42df890713ba0ea454f8a75169a5adc22d4049905a00b46b38a79150e0ba4521854f009201b42e6800b05de29d453b8a7d141a122c8cf80a5128e27743db83a908621db404640a592ea2f1c483892d1a1a57ac2df83fb07ce131c31c903d14f63fbc4a08f2c809301b40168d6705c60ba4419882d009101b60168d670ecd01263498a79150e029460e89dd2c91002e1778749005a47d4005806d007603a2005d1f507be00b46b3882d05d21d245a282e310661c1c3848049134e002c075845712b24d2c1fc400b85d200b46b3883305c620b48fa83df00921c24383876d14f22a1c40682ef168a2c8c3a787491dea02941d487ab13be00f462d80fd0706057c0a1800b021210c42258e5304bd04261fc934b1b125adc99c40498072145428987a900920292036c74905de00b4036825d23ea03a641682e31066359c17480e901d6115c04640eb94f22a1c30d964913be29d453c85390ead03a61ef8a8714f23bd4052808d0862112c12f8e530212252a052cef50b9a2a1c52180e92c9208744ef893d11da316c0528a7702d615f480b8b6280db00b46b38a79105a2a1c1748a43101a1d245918b4505de0b8c4198c8f134e1c5c24d83f700da0e0c07580fd2a8600f42e68ef5052e171c4aa890718b622b44ee8a810752207453d877d077e29d453b8b112016026c806406d9ace0ba41be806d006e057c5ec8143001603a4046d4ff0d5d01b661486b7009203a40be800b028501262c585930b3e3272016d1f500da02341c081190e2a0fd401690ef07d500b6036838102321c541fa84b109360a1c17180eb088229e401680490eda176c308882d150e3bd42e191e510310466046806d070204648778b2309d21c6401680490eda2a142ed859d0c2235240e7411985c601b408c856d0aca04c453541198e32105408c8b231cd20b8c03680eb005a0124542859d1076013453c87a71c5a272c48285e10b8203b437b41198092) (ReplayFast.packedGroup 6 0x128203dc2e106b201ec54280271076389c3b88a7480f7002c2708a4300f201ec52d8a8706b220cc1a48a81299a00944ef89e314f2173477a893d12d23c7406986a10bba349c5a98cff0ca229cc045805b02e2169c071407b80162a1c1ac807910aa167c170812910762a043728349004a29e430d8ec713ba241c03d8b2301a6177429c85bf09363a6438785151c29034e6278aa280f301e441980d301ca1db424382170d92039c35d8359075604c49a0807b805201ec356413188f64f149ce40e780f220b403c80d301ca085c3b68833090e081405981370d9204c40738a790016296c543861b14ea1774a3d8961177a3ac48ff40e581a601e407282270d7607820b5c86f0bbe170a072c0791066039454041378b2e20cc2fd82e505c2021438f84572b8904c6432807881cf140401140e581a601e40058a5b01ca039c8b38cdb075620b45218a87163a27744f089e3120e361c4b492190262140453c8a750bba186c29c8d2721423c747918a8f01ea440c34341318046276c5038a790bba1ee2073c07901ce034c41985fb01ca529a073c0d300f220cc2fd801d01ca002c52d80e706ae1b24115814f03ea290c54393b5273a2c740e684570e96277c4f188ed12d229d4984808b0b262f8430a8a7901ff1774a3d40e781a601e441985fb01ca140453c882d150e186c53a8a73144229ea072c0d300f220cc03b859702d617ec072813105c21c7c35581e081cb01e44168a8701a620cc0b585fb004629e430d80cd2d462682066d2192a7229ea03cc0cd14ee0b8403c80e50d92007c542802701ce092453a40e7893e165c19640e5950a009c0f0835717de29d206ac0eb150101e68b380d300f217ea069ca77019b04dc24f856f026e034c41980e50d7603542d5882d11f60332072c13714ea04dc2b780d301fe29e42e684950bba29ec4168a8705c2250417640d58ff620b40c040d3826e459c4198a8106b203fc53c84950016296c4168a8705c213847618b3316a627744f18431011623dc4b480e702e2039406982bf09da516c09b856f01fe29e44168a8700160b842708b330862173452d849514863c745a9809d01360fb40058a5b1486459c1ac80ff14f204dc3f3939d2aba0fe406a842f139e4d2c2618813070a37f41b6818b10923c9c120887681a7459c07f8a79105a2a1c09b856f00160b842708b53011612544198a8114b63b0c4f1896901ce05c4599843107aa190417280d281cb1b2411a40d386b2002c9ce80e523de1b240fa86b30e96034c06f816f0432044c1d2831481cf195432885dd2459034e03d80d3022605ba072d16706b2007c99c87f301ca039c03d830902e21f4a07fc2e1026e0134193883b092a0134543800b14b63b0c4f1896913be316c49e81370346008c2b79167009a0c9c172939d0976079c10581f501fe176c5a388112b422f3c467420b8ade4ce445784311436081c2ed95a083cf008c25d95e912ba2c643538a1b12a22d1a0d1c04d150e12540058a5b05c23b0c4ef8c5b0ade04dc24a924483032a1c0058a5b066a0d641a68a432322236209bc079026e0134005816b00b20b949ce8aa509760dac0d1413782d629e409b82e1148601e40c084af0d7609b413f8a81061a29ca0c0c2e1148629e4005816b14b606044168a8718de02344ef418185c2290c53c816b150a178496989d1011b316c0464137826e05ae4ce8a9881471784051413785c204dc8c88a42826f29e48c1894718b62fc44ef8137072a121c53f91bd150e20b454089af150904de1708a792306316c4b2894f11e612540058a5b148628fc7aa8a8714fe27bc4188a81026e29ec601826d07a504de29f84828263165c138939c80f320cc03c8a84825320cc009859b1955046603b85971325045e02289dc81ff002c09440fd9452025cb1740eb890e0b7a074ca75004a12d453c401390662a140138a7514fa03a417088310026290a074c00b1682296a06dc00b14b6290c8e08f550a9229da009c3170016296c00980db147d004e0058a5b150e0c5c00980db8ee236b2009c3170ed2176c4f787bf0016296c1db8a73141a075c19e80131ce623bc478878d0f16215c4b482110426224c13940a5862e029453b804f809a002c2cb8831009e01dc0748769099e036c0429061027e158c308870109b60b9499840db8b2e1b5406d822e81d301dc94a8b06814b20b4418809f950a121c0268a7914fe2a0438e80a4809f002c2cb804f013e036c747856b0d1e064c4588c58809f20c4372882d17de2c1c1058084809329dc2ce8a7f14fa2a04539853f1b39002e0748a850016008c53c804f14ee14fc0248a7d14fe16744168f53150d03362d0893a818b23241264057804e58ba027c04f14f60334005804f00ae20cc542967510622a1c0248dd301d6031453f40eb809229f202bc0cd0b2e002c243805700920ba452182e301d629f451484fb141903ae0278a7a81d30124076854e819b29d40138a85105a012402b804f05c6002c1748d03150d015e0668a29009e015c03b80e90016016453c8a85090e59d42cb8c11014903a606680570b2e1d1c51440cd80ae01dc542804901d9015e53a8d6714f20124005804f1ba614e40138a8510660b8c2438057159e28dc57185dd211a24b43f289fd134621642cf928d1dc62d445034057809229f40138a85105a359c53c8539150e))) (q (q (ReplayFast.packedGroup 6 0x13a024c049009f002c52d80071b59012602080070016296c0248aef04da37544168a85150229ec6d18a288093012435d804d0016013c07787a7060624a441687f31efe09e2027c82d0082121c0058a5b000e2a1454094d915e501264168049009a002c07787a706061abc031892880930104243804d14f22a142ce80a2808320c40058a5b000e36b44198a85004e29d402486c1000e010402e84c480832a1c0058833150a02b4020404990662a1400385288083001c0058a5b0b3a28a408b8ec28027001c542938b09a1001e0098359000e20cc7138a85008201aa003c013009209ec009807900920d6406380071ba6002c52d802514f229d40138539150a20b4543861b1e3a47fa024c0790082009453c84a900f201040128a7900262a04024885500f6009c542882d00c22a1a024c041093e01e40248041004a001c540804f1b520b840cb404f80822a0403c8a7d01d2298a024c6d5000e010424394a68083004c1ac82490eca169403f819f003e08a40718315273a050409d4013800e01e4020801306ae0124028804f00aa016403b809e80b3001c028804f00b201e40208a7914fa29cc53a8681095229fc53d8a810e36328a02fca071529015608c80da80a3012400988330352127a024c01300820074003807900922a1c2ce88c113be316c68f80510db612440948a7680a3001c03c8049150e167446089df1a3e0104a94404f8026010400e82e515110126020800700f2013453c88310091004e027883100f20104027801305c2054a027c04f107601e453e804f150a01e4013804114ea0b84542804d14f2178452180a5092a0374539404f905a002c1708a3f000e01e441984e1135101060208055009e0d344ab8051093d015647d8040809f010402788331b32127a027c04f00360104003805504060bfa02aca43150a20ec0268a791502283402a8a7e809f01e453e404180f229f4170800700be29e40278027150a20cc243853900f2374c0058a5b115a277c02083571c1620b4b1c8a868083017c53c804f0a72001c52180791ba61f9446888a116be22ac4b988ad134a009c5428833090e006c0208a7f150229ec961806d0e361f1433b84310b36383202fc00700f2002c026802500462a1cb6a82b1066a0d3452184e114fe1e045b28e72809f0b842d9800700f2013c1ab96d51c1627cc2e68f091afd013e5068a4303ae002c52d8007009e138453d8a7f1062121c540926101fe1c6c4c085450a8e23dc43a91fd16ea0ad42de83692c35013e51f85b3000e01e40738831135101066e987fd10661e846944007809e29d403c804f004a29e4059805f000e0b8424f808d008103fe53d8b131419010629c85dd0016296c521882d150e138430d8f1d166e207430689df13c624f447689690aae155434a8f550296147c02080bd07ce2c544fd40b380f2013c012805f000e0b8424f808d148629e40058a5b066a29d451f85dd0a72382c4168a871dea3c7453d89410cb258aa02fc079009e009453c80ff0bba14e40c58007003a013c03c802505c2127c0598c55105a3bd402f418b94fa29cc0fd8a7a81ff013c53a40db804a29e4254802514f22a1c30d8c2b14e9023600586d31409013e1708079009e001cb6a80ff1b320234003804f2daa28fc07f8079001620cc4168a8709c2036ca66408d950a054c0268a791062178453b808d13a24b4a046c08d1485054e2ce805e81ff013c2d0800705c20212073c00b09c22a1c5218a3f14f2186c53e8ec71eba2832042d39d1c2a11240a98b94809f001c03c804f1066039c03b80b30dca0b84042830517dd039e02780e7000e20cc41682e101fd060653981378eee10f4b2440ff80162a1c00e8079148631542708a73299a277c5408a7d0eee16741b98a7681cf002c027882d150e20cc003807905c224ca06ecc891501013e0038079009e20ec06e80e70232004a073ca77009e2a1c03c859d1076001c00e80e7092203fc4ef8d1f18b61b6c094c01d14fa27bc5398a7b27d610ec5218cf9039503fe00588fe81cf167403c800705c2017a072c9df18b629dc8ce8a7280bf2a1c00584e1147e017a06dcd2301b50376543800b00f20cd41ab834d002613842ce805f9cf6036a027c079009a29e4418805f069a013c5398a8114ee1674192853f01ba259202fc83100f20394073800b0ff6017c37281bd036a0c2c2b585691efe4184998405f809a002c02f8685258e138c2b240e7833620c40268a7900f21fcc073805f038633d434440e78b0e2a12072ca85009a29e42f0883100f203942cb87f30b3a2b2c96989d113aa316c4b4947b14ee2b6c6c78a9481cb20c4026800700f2002c0728b2101020b84027939d13ae044c1738e8b04f1039624c80e6800f002c1ac800701ca09243b285a500fe1274416827b003e08a4073c315297a1912072c00701a720b424f407b95463c246264007800e127424f8007093a29d403c8a87000e43dc24e822310662a0453c861b2c92278c4b480fe800f002c52d8a870dda01e403d87ef2d6e29e430d82e114863b1c4ef89dd13c2278c62d8d1f120e361c4b480d310662a0407180e51e3a15142a385391b52366c6d781d10eee0af4480844504ee3ee47b88007079e05aa072c6e70bba349c63a8659151d038e4b38b6681a72a1c03c87ef14f2186cb5b8359150a264c013859f0b4a) (ReplayFast.packedGroup 6 0x222c4cc884103b6240461c84fd0f22506c0188e5d06420d04050405988d229da02bc6dd08e5014e46388412136462a028c00727122a0a007c05300a209743cb87410e1e003c1e6803d096e47d2007c05300a21e5c3a092830e1e003c02b90890d1e1b44171841280af1e5c3a0870f009a46cc28693b280ab16742df40538f2e1d043878051009a014c367868b089a4222029c7970e821c3c02a80530026126c417859d009a29e43f489bb1372241c4a28573009a29e442e853f0bc2570a02ac79700a20154415837b0f2e015441596130e821c3c02881910d161a3c7e086cf048654d202ac7410f2e20bc009870f009a29e437686150c7a46cc02a86cf2111015624d87bf0fd226ec4e18bf1120e25a4542866d0bc249c440085c304fa04743278a730a42472a029c10f0d72018a028c741299d013eb3a8e2c808326e44a28efe805b137c240852e804f001c41f40258b464cb2011c5a314e9004e0038a82801708040c140078016296c00380131486008c5148a770b3a00944f7809516fa2a1c0268a79105a460c5428045128d00960118a7700822a040038a29004a004c521800b14b6009c5438c6f13ba011454296b714e600b453a828b00c2265c53c402d8026290c0118a770016296c0138a8718de278c4b48041150200940038a2913ba5adc53985270b3a195409288f713be316c27080bb0a6e471c0ce8d791e3235bc1c3824106d9009e012835b004e29cc56180d2804f0134416802300822a04293859d000e28a40058a5b150a237c2a64025809e009401180130082001c0268a791502009c01680fb0d761aa4416818f150a10742f080530e3248544b18a730093446453b402d8016296c020800700262a045218a29141a29ec19b8de32c5d009e53e80070d26156a012c0d3009d008e003800b14b6008c0138dac8047008c01280ae8047009c012802d0d26008c02080da805b29f40168027009d00b60128023000e002c0098a4314b61b24013802d150a089c66d821d14f629d45148a7313de10240348049127223748848559252e46842f78fa5070e2b52024c01314862a1c0058a5b177a2cbc6fd875b0d2900b6012806a804f034c012c02300822a040128a7d004e01dc54282f1009a29e40a780ea804f009453e80411502001c51480230026290c0058a5b141a0cdc027804d14f201445428de301aa29ec7d1898f0f4e18fc0168be8804b008c0038a290ade004c521800b14b61a4c0528097150a01dc6d640238b5a004c5218025141a001c51480411502008c2cd8a7d01062a140498a7b136e13ea011c0d3004500960208023102a298c0038a85028e020c5144023800e002c52d8dad0046010417840238026002c0038a5b1b5a207c0138025004604240d840278026001c0058a5b14862a1c6d6881f043a13841f240238082002c5408013150e13840128a790c3629f453a87770cb214e497c4013800e002c52d80130046166cb728dad00ae0122011c0490a96008c0128a790bba004c003802714fa0aec02c84cb01fa2a1a013c049004e2a14009822706a2008c020882d00a9008e0038a2900260eac4f78013000e01242a585ad075605443498027150a01b40118a790a723e8c53988cd1419008e28e802280db01b40098049004e2a1403c8a79004625bc09a845728de02c45f04079800e01040248013075605442d6806d2b16009c54285390bba317430d8a6280db004c1d58151009216b40138a8500821aec2ba8a79150201040138a850016152c52f8487000e28a42ee8539000e37542a5800b14b627bc6418a73141a01a41638c5d127e149c5e681a70c3218746c38c790f920e24164404994ea004c03681f3009229f2036c059009229f4020883b002601041d5806d003629842cb800700f2121c03d86bb1ede318a03dca29019a26946de80b880f3165c4b7845704e20cbc2c8405980822a02024c041150201e402c80490d2629d4009846300f6013453c80410b2e01dc4728a850e462c5c429407b86a202ac2cf845880f301641a88013023229d202cc0070016296c6d6804908c61a4c00380fc809329d4024938b14e5012600380490d2601640058a850082004c2cb94b7009a29e42f08a7300f229ec473865912ee0fec7478aaf12dd01e60098215062611fc69d40598082004c2cb80070016296c4728a8d00360d0c07e8dac8093004c03b80508027004c02c802514f21734024804100f22a1c77a8a752c9229f42ee89df115a196479a8a7680f3004c0694059802629d400980790082001c0058027150a01641a98057150e013c36481ed078a1f5c03d81b9019e35d419984310a26116c1d882610582525c53c8ef51666097a03dc3c503da1b241a989f726d2033c05392bc80b301e400985ab078a009c02c4079802601ac542882d150e002c52d80070202464a024c0071451004e0038a2900822a040058079009201b49c58041000e004c03d8a8710760a2c53c8ef701ca592203dc04900da010441680831509004e024938b00f601e4024806d27160104003800b150e004c0468a79004618040e28a73030a04da046ca870082186c0c0407b8016296c0268a79105a2a142ce85e1008a2432036d38b016a0074036407980924e2c030801d14fa01b61a880410d9221c2030c0b514f90176793816a809301240038a2901da01665428051905a)) (q (ReplayFast.packedGroup 6 0x176c25480d38ba229e2008c00714520d1c4f7802314e62a0401680ab0a4e1fa44e18969138231e43498efb066a314469381710bb6034c21891ab08d6004468d80df0b32161471b84a90baa29e2069ca29004629cc54087e9138625a41a38d27005a26e45de869313de001c69d84a914f201344c5402d8fd2270c4b489b9128a27045af8a770b3a37dc81a812518a21dec3bc81491add008e3498a29068e27bc77d800710fe29dc2ce8023000a1b7436b8a79150229ec29f87e9137626e44e18975178e25144b48b870afa022c01685a3066238ac1b8402d94ea12a41ed40239df6001c514834713de21fc19a802d03d2034c04580a7007a167453b869300461fa44dc894501ca460c59440d394523bec003834713de21fc2ce8a7700320cd40698039025a168c53a80e30fd20394543804d14f212a429940e381a628a477d80070a560d1c4f7887f14ee00642ce87e9066a00e409685a314ea14dc4dd89b9178e2514103843109260fec68685590bb612a402d8a7901be22ac0bd812f0cc2476453f40d3805a3bec00381e9007a0734514834713de21fc2ce8a7701c62a043f489c116be2cec53f80d301ca2a1c0268a790a7e0ba450284a681cb351c54040d381a628a2071cefb000e28a41a389ef10fe29dc02b80d38fd226ec5428079800e011463d407787620f1c069402d94523bec003834713de21fc2ce8a77066a01dc23b802d06660ec403c93e3007a2a1c02b83c7150a034e1888a5a80f30cd40038efb14520d1c4f7802d00ee006443f859d14ee00e4295812d0b4601e43f48a750a6e26e44a285790862124c20b896e80f328a41a389ef066a3bec00c8239051249d2016c07708ee21fc349808b014e00f4011c52b165a167453b8985004600b203bc019051208ec43f859d14ee4ed48ba87e90076581c4dc808b128a26142c08a750862168c665407183da0ccc4b78457278a2db42c9406d8bb229e202bcefb000e0cd41a389ef014e015c53e81ed144a1b1458193d3066610c454383b102ca05b4599852d14f1015e4178693000e0d1c4f7856f0b3a051477d8317066a2a1c0388a7300ae168c53a853700da129a038c7e9087626e44a2903120ba1e2c3c68f2080db152c59586d10ade248453f8dcb211206dc03687551cd6106c21084d90eda5194b3f91bd14f101b63688dcb036e42243a980a7035e05e4036946501a64f249ba813f102501b620b80711c65015e36e8477003221fc53b81610b3a1fa44dc89c3128a25a401685190a56195401e8171014e56f40ad816e805b006436e8057092e00e42188d610259007e00f806d14b5007e661879b0c6618dc026836701d21d0c03b95d92026007c84180e521124bfc6e580790e2200b4a3281ef1b5a06fc0ca8139200612043f0896f090a08ec1a580c8803f330c3cd80e90e86007c15b8710803f0134661879b01d21d0c03b90130c6e18ccaec801f136a1c44b4786b7055e38d46d680050fc214bc4b680e2805b330c3cd89b100f200a400f86330c6e576438893bb2b8e48e4157856d0ad2001401687e081d301340574007800e53d2073c0070b6103960038a3c81c7001c27a4005800e001206ec0071c2d036e00393e681ab001c91f40d3800e16a2068c00706c5033e003883c819b001c57240c9800e0d82063c00714a902d60038aea8167001c41a40af800e20e2056c00715e1029600385ae8147001c55c409f800e280204bc0070dd1024e0038adc811b001c3704083800e1baa03dc0070dc5007e003801f150501de5a385c91de501b64c491f4803f001c66186330c6e01b400f910f0892001403b807b0e864e8c237908905aa1e6caec93a30e220ca423c82b7046d01ee003800f107101de8fa800f29d5007e003806d0b0a1624661879b0c6e003c03b91d708ae007c041807b136a1d0c2149113293253cc4b7835f1b5a04b45138a5d1416299406489ec81071e6c14f82b7263901ee66182970c2a003c8fa8dad2a4629bc5138a5d1416299496f896f0fd20d1452089bb138226e44e18c131b2e03444ba8bf11cce31e45de8b2f12d2400489f914110e63e7c8264077800e330c3cd800f00ed01b60038cc30f36003c9ce84bb00d901e67348a1080ef46ac036d0f91071018e5ea803197e2013453c95f9175d003e003882f1506003c02686ed0f7e00c453d8a8511be018c0368a7d05d2001c32c804d14f22054521946d196a32c43f5839307221cdc4dd89c11372219c435892d16be2cbc4cc8fa103b6240461c84fd1cba1e42036c00700c600c43cb806d0c2a16749d28e25148651b41d883c329bd01b60038063009a237c542803106ce29e4036853f0a8e29dc8878a730fd249c44dd89b91386304c1c98391120e4854597896905d2400438c8651148651b444c8107029603dc24d85c280db013446f8a8514f21fa423889ba80d7102463640638a9e00c63df800f006229f402688df14b62a1453c87e913762fc4b2a8baf150a0e3402688df001e29ec3cb8a79137626e45f88e2d0e321cdc0838711093647fc18b80610fc60b9402c939d0fb6115c9e286c5247207da030c9070e761714496865d1e4d00c602688df150a00c493891ff2bf100c653d8659009a29e440a91b914f6196452d80590ade237c54286ed0a8a151c18b92710fd20e3c1c689bb138226e45f88b5f165e38b439b8867167a) (ReplayFast.packedGroup 6 0x2eb20acc15924a5032e30d8d9681731874588405f95222a3c02f92cc80f7374c3f889bb12ea013653d963f0ced00663d180210a62006403d804d28c228a405c8012803316540428029036206bc2c7909f2bba006434180cb0366079416882328363112455780191d4902e67f089bb150225d405c41af9dda0b440d782512b9506be776882710464c54ae541a98c7e3bb43d185952c1a0554aec824e834f10543cc41a39efe15b20cfc6d10c75053e08495b701a503fe07781031db203fa08fcb1510ee4c2444780a08207038c38740db877a1e340ee84ea819b240421a86a2818f1c3c7ea80df005d02d629c87e90bba329a059c7b3177502b606f80d2814755ac244409f81de042204ac53f237a2bec31791f720322e62012c013012a009426a92af08461b5c346819b15fa016c51487ed1376307c17e40958dae108c57e8093800a004a012c093004a02ca049c6d708462bf2012cb2701f6067c0128a29015a068c049809f012a14fc55a8ab7029e1fac4dd85b91961027e07d80250205025604981a301f6067c5148025015a025452182e926fa2b8c08f8a68812b4df455a89fd0fd602544dc912d22722cbc34c409381f6067c5148025015a2c9c0668093016a027c05186610a7e036c17480c7012a412445689470b6e3bfa06dc0fb033e028c29f8093019a198406d41a381f6067c5148025015a2c9c0d1853f034e0334049809f0cc20ce452182e901b743ac06d41a794520d1cb0a89fb13fa27fc17486610e3a296c87592908347028c1a389f4804b1b5c01240ad964e02b455d8ae715be280c29f834726f9040e56c8adb13f61c74081419f8dae20da0cec0ff0209065e22b83f8832b1ae4131419187f635ca0c7c68f05d206fc6f88813032a15b208dc5390b7e4284252840f023640220c5cc4527e90446593860b0c1220448fa803b1ad21074a6f8117129a0e0c6b1811102ce20aa0a6c0c30d723eec016879d0d1206ec0fb810f029a56143f0846f1ef1061e35c858d0d11061640a80cf0da237840c280e501ee061c07c80e9102200bc0df82530529061e084880323e903de07b96d301fd06163688de1030a03bc07f88030d1201e427280d2830b1b44082806d01f203a440184bf1b5600bc28182d703bd031615180c48307107434441818da2309a0bdc6bf131905e639092e482df2c44493865b16d632f41f48cee81cb1a44072803c82db196c12581a503b621e20b5c0d32b7e04220b2cfb11ba2597408241619f6213647bf95e7020a351424081331bb9056e2d18c1482a73e84435415187f6012a0a7c14f156d05363d8810f0a0a05320a7cab50e3a2aea0a6c0c30d7232bc16c41478fda26ec5f888952c8d003623d81f70e221c5c006874f0a1a042a054c08b01520c7c9d78c72828300842ca82ef26ea093c3a883f0827f1e8c2ca93e3049e20ac3a895ff1dd904ee2938c510b6a195a09cc6610f062eb209bc6890d1e1b5c4a640778bba199c3348077128e04dc8c189130136211203bc6690cce2f1c4838cff1a1a01dc85080431e6504de4a389632336147c58d41358bba24b44558187115a251c4b18939013a255479184f0825f416427b412d8a7e0912053c617014d04a63368d94810b1654042403b8f6200ea038cbbb00e104760149116823316cc32341138b66044a088c5b3022104562d98114822f16cc260410b8b6612f2084c5d714f104162e98a7881ff55e453c40fd91b629e207cc60714f103de2e58a7881df041453c40ed821629e2075c60114f103a63028a7881cb18cc53c40e3897629e206fc4b314f102ae00684572671029e2ee85ba80e701cc5e6408584f6021203cc6d1035d01de29c80f8807700ec56b40718be61f5202bc355101d01362ca848e808b17745a8401f869e007a016c79d2639008630490aa80231d3473f40059df6001c19a8a29068e27bc0028a7d03da004454087e913722ef44a2801f14ee16740108a87009a29e42fe853f233629ec2189259004746ec53f4021803e29dc0f68ced14fe008404580a7278231c42c0402183da3414199401f815601c2008c0071df628a40028a7d03da0d1c4f786c520c62c343ce93bf14ee16745438cd900ae01dc542400594521a4c1a389ef000e1fa44dd89b9120e2ef400880050042008c53b80ab1a76164c174802d09360114026801f11822a1a022ca790d0212a42df4023800a008c53987e9137225144e08b5f233a40d40228a790f16073a022c0051452008c53987e9137225145de89c116be0d1c0038317087637dc8ce8ca914f21f8c2a1804d05522a1c57b8dcc8043008c34991ab004100b652d8045150a00b44178a86805b00b44604021800a00443f489b9177a0084542882f150e387c53f802d8e8620643b6870e804328a43f480791375001651480230fd226ec5f88693068e27bc00386150b3a3e4405585932356037c00286131509001601186930c2a28a42ce8007068e27bc0558efb0b2646ac21880110fd227045af882f150e33bc30d8a7f14f21d0c00285d90ba22d1c30282d71e921f843b6936b1876042c3078a7a802328a40118a730fd2270c4b489c116be31e46c389bb0d260d1c4f78efb03fe001c5408527005a02ac00886151f22164c53a84312356360c69e846708d6101400a885f10c2218c49a88a701be195c0a6817709e60084582873e81bf)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce17480050109044e089807b026615b41bc808c8267044c03d83850032016c00281158fda26ec60f82fb1451044e077808d0ada159403e80a481a3034453b40f58fda26e45de895b118103c65d08a1281a300143f689b9128a2ef44dd8c1f0a7e27bc3149187180a29cc53d8d3915f628a48d0808e815704f409987ff0ad902760ad88bd26ed020600c8a2880bf3dfc38a40539f12034a014c569005204f41cf929f049d00a678182ef0052093a024d0870119010684381a280330b8400980410032435430480490372014c41793fd0fe2270c4b489b9128a2cbc4e08d871376241c59380bb09860e7452d8a7714e62a042ce8a430a7e466c2938f2318a2052c21b8d6f1e32397413b405380324354304801300924ff41ce8041150e1fc44dc8bbd0b3a23fa024c2e100324354009804100922c9c02980210109014e00c90d500be1d3c024882f164e18240e8839d070a004c02087f11372270c4a2896900a60ec453d89ef1502290c5398a5b01020ed417282d3013a29f432c91b9015605d409d40ab8a4e1fc44e08b5f1b0e26ec4ba84c301562e8c25587c3260a2cf204ec09d020d02ae2618a190f921cc43b68b3d105612ac2c28a7d0afe0276258939c80a71fc44dc8b2f1382361c4dd88f712ea1bb459384c314862a0453d8a7314b6149c18d836d06de062415080f501e2014c433868704d61f2a02fc049105e006486a860903a2004c53d8a7f2c7e32041848cd2809300641ce801300922a1c2708b0929a90126024801921aa0e7427086090026037ca7180d2809300641ce84e10026010402f8019073a435430481d1019e1d641d28039061215b40b0814e807301242b44019807209ec1708018810b290c3f889b9128a0bca00cc01901d600e400980852be22514040c2f3148501fe0858716803300647818081013a00e200cc03904f60b8400c807f105e2c9c01c80130082027430482e3273a105405b83f90f3210c404287f1138226e45af8945150202ac53e40b7816e2c9a055d19b1a7a2ad200cc07f180620bc01c80d11be218241708113003202aa089cb2705ca571417180b7034d034601c81c305c202aa05bc1170a1a143ca5d40ab80fe004c52195f1128a0bcc593407f807209ec0a1803900fe0276167856c811b04247d8810480ff0b8400994d513722ef40da80eb05c610ca03dc0cf1836204a024c16b02ca159201cc013008201ec61f815d105e00e46f887510c1201fc0e787f1138625a407585db14e60124540407f85c201fc020807b002630fc0ae882f0fe2270c4b489c116be361c305817f003a00e46f8875104ae03ac2ed82e3273a044c04e80ab011a02dc01b814503fa045457680d115020c541418a7d0e221db45398a430a3e29ec32c82bd10e634a446a8930822b0b1414087110eda29cc4e08d870cd62a0205bcc9d173a4f5412a934081574e743d384572682095410d409d814a02dc2b582e7161501fe009804100f630fc0ae87f113822d7c01c8df10ea2095c2af95c505c205f438f843107ee115c387876d02d1017e08a87ec807301ec61f86091be2176c009804102ba20bc01c807f05c206dc04181bb27ea16641fd842907e602ac2c586150fd626ec4e1897512d2088402f403985c2027403d815d105e30fc07585db002601049ce81df0072075e5398a7f150258fc0eb40398c1203ac01c84570aba1c7a0efc7f1138625a40528a810ad629fc16e81f8813b0b8404e41d794fa1dbc1e8409d82ba06ec03d855f23f2004c0208c3f105e1fc44e08b5f0c1203ac38f843103ae2a0404e8a7e83af00e49ce41bb82ba05f6009804100f620bc3f889c312d2176c540859d28f5057603d814381d6004c02082e105c61fac270811593722ef421640dd938625a44dc8bbd137625d430d80f314f629fc40c87250c9627ba01cc197022e00e42868da481ab185c30d8abc80f701ec06a80dd05c2045206ed3fd01ba01ec84188130e32004c02080d527fa1fc44dd89751372251459383fb028633745478ab1233a2b320a1d0831026369c1f98f7f05c615fa08acb271e06020484181d705c606ec2b683f302ba4eac01b817d022a050a06ac07b10261d0c067407b85c201ea04ecd3d14f901ee04e88130e3220bc6018d070026010417181df27fa1fc44dd89c112ea361c0f283fb1b4e0fcc38f856100f603543b68ee31d6629ea0f2c7190ada079453f8a7315020d7453e41e5964e0b94ae2819709ba045ca8f90b883bf204c601801300821c6453d81df07f603720efc7f1137625d4a6841dd8c36230204ec0130082300c53d8a7f1026196c38c87eb137625d433b83fb013a15b20dcc07f0371075e4098f031b4e2ec20e8d0d5073a1d7421283af0ad9073e9fa85991efe10a41f9960d0791072e08387a711d1057685b815d193903562b684e71b4e0fcc01780d52689071677693ab25ba20aa0e1c59505ca0e62020c2e1008106f69b59358837702942b441b9883e0c020dac813013b020460d80ce8083004c02881b127f61674171809d036a2a1c53b81b300822c9a0dbc3a3119d02760db805103624fec2ce82e3058602ec6018a7b150e29dc5218a730366296c593882f013a026c4dd89c300b214fc540890712d240347918f0718a106de02881b127f60b8c00981b5902a13842ce8c7c83671fa400941b1ad1a004a0d7c6590ef2) (ReplayFast.packedGroup 6 0x3400c80050fda26ec01a859d164e26e44a291830a7e15e402082e9164e14fc4838463125a1964527962b0136168c7948b97013901060018b270a7e006400287ed065626ea006c019000a1fb44dc894500062c9c29f859d0af210c401a800d14f62c9c29f8022801b1fe4593804105d21e9c92c8cb90019010671291f5034e12dca6f4035806a004a01cc72f19c100d600c8005000620bc3f589c312d226e44a289bb164e29ec53b8a730b3a2a0429f91831a723144092891700530ba400dc14914ee021452180bb013607540bb4003950e004c00180390032001401480350c3628a453d8bd30b2a2064763876d003629f47e88659080e058a00dcba51b6611447fa80b119ee32e408c808700364f0a01ac035007200a400c800500062f4c30a80eb188210544b78ec6806b00e401480eb0b2a15a40018019020a53bc31190868053006400280030072118c3f689bb13722ef44a2802917ca497c53d82ab14b629dc1dd919b0a7e406449688770cb2245458d4029803200143f689bb183e000c4dc8bbd01d616745148039005220747638a7b006a29f4b2486590e86204c1c28c4914b629dc83a88ab05f226b42a181a5108900d64b780e3034d00a600c859d11823b1c52d81011b59000e5438013003200145e980410c3600e40018595003220643b6803507de01d4014403591821b0cb5040038082006400287ed13722ef45f2925f0556205c4a289bb120e0d9c01c846314f629dc29f8e5302b2245c6028035133e000c37680cf0f7e011c3c7400390fa29fc29f809500060122023c659008d01262528f00808300e400c80eb00a601d40208595188201242b440418072014c020808105d201ba03ac5a302b615a49ba807d00f501be00c80050fda26e44a28bbd1376307c01c84630a962bec40c887d14fe29ec32d878714ee290c6fa892d054a2c4443b8543110a2454422844323420694772806f024e0be2029c0eb019e1d0c40980ff26e9010607580190c2a0414077807b073e4dd420f829880732a1c009803900a601d400c87fd000a186c0208a2914f6296c53981b3006626ec4dc89c3019631f44ba8c1f177a25a43b68f83011a1bb40479649082229f43df8407126a19649af873d19f5023e0f6808e811b0eec4dc8bbd1376307c4ba80cb00665a844608a7f080e007c3da82f901ae0372020c0050c362dc201cc0130032001403a80530fda26e45de80eb0082023401c861501ca296c63e8dad1b2e0ec40f4876d240e023cb248743102602ac1d3408fa78a25ba01cc019000a039430a80eb007216143f689b9177a230440c876d1f650236009801900a601d407580410c2a138463e4053950e004c00c800500a6033c3a187ed13722ef404688190eda0fc40a1937480a7004c00c800517a60ba4029808d10321db457d801900ea001404780bb0a9629fc4608a2914f629ccb5087870cb61fa44dd89c312ea307c4b487b51f062cc404f8bf726aa176c1fd80f30cee21dc7d086f0813f016c03e91f518364f143ed87df0d8a0beca3e847b070a22d2047c08d0032014c17480050fda270c4dc8bbd1032207457d8969137625d453f8a2914f629cc3c38f830f6a27bc521864b077e2cfa046c61b00a72a1c03a801901d6010434880e5011a014c009408d81d6097406781bd0e86037c9bb405381d6014c2b68f7f011a027c1bc807a80a701d400c80eb1452014c7c2807d00f64dd420c91f480a7016c00c80eb0082185400287ed1376307c843808d0212126c1748a7b234229fc00c80050fda26e45de88190f0e196c40e89bb10ea25d407583670f6a290c1df83fd018a4542020c053020a034c2cc804080eb2a1c00980cf011e1d0c05280750032001451487ed137626e44e18c1f177a25a492f8be514e629ec15588171f06101c17c82fd070a049c40985db1be23f640798269167d023e05280190a96004c0028a290fda26ec4dc89c312ea307c5de894512d2256c92f8a7f15f61e1c5398a7b0cb61ed406885db011e02ec7c180f3166221dc7d088aa811f2bec4f78a77126e14fc69c8917011d034603a8019014a004c00287ed13722ef453f8a29137625d453d865b24be1db44ad8ec701ea033c06880d481af04ac39240d58ada0fec33d81ab20c603c2068c075014a006400980050fda26e45de80f51452256c763925f0eda033c02d80d100fa01ec83183850df9029605280d5150d02960758075019e00643a1881301560e9c6ee8285051e017c2b68565014a035c06c8b430fa208f4a7540d5802601d40758039014a033c00c80050fda26ec4dc8975177a03542b683fb1efe023406981670c2a173c68088c11d8e14445b98a7b1b5a04a496f867a81ab006400280eb0072158403e8c1b07fa28a203ac07501aa2a1c00980eb003200145e9925f0eda0fba06aca87002601d40758df104d2176c00c8133017600145e98be524be205c15587ed138625a453f8a7301aa1e1c0798f830ca22c440908b3c81ab00145e98be524be205c3f689c312d229cc08a80f31f0619440918f1880eb033c00c81130e86204c9ba83a1002603fc00287ed137225140a28a9b157a03548ce853f15c21e5417484d7250604f4a4a8f7f00ea15b20a2c0050fda26e45de80ff24be1db40a1d1f5027b12c438740ff81be0424076c0ff01da4daa089c013022629fc53d865b00b1)) (q (ReplayFast.packedGroup 6 0x2c5938019145200143f689b914fa20bc5408527138625a44e08b5f1b0e26ec60f86610036296c45585470a8a1dbc59d813b077219ac2918277053600840bc896b108d00861c483d88037002c53e8019001a28a40028a730fda27045af8139164e26e44a2919d14ee270c4b48d871376307c001882f1502149c3b78b3b1a7a0ee4335852304ee10c438c829b007a176c4de86570c2a18742c58b110b322cf40ba89ee801700640068a29000a29cc3f689c312d226e459789c118f226ec60f8c13164e000c349882f1502002c3a487a700921c44010856f03e608fc52d8a431bae00a40238a0d007638f41d98e5d03a60ab2005c003001a20bc54085270d26006451480050fda270c4b489b9165e270463c8d871376307c5938a7f0046296c00d856f03e6290c0058029141a19d401d8b5d07f6119c025843113de02a4642403b8a4e0e141c488130bb626f428f86570c3a3e746b740298d7e05ec3458df1033641b4409400b8032008c0068003000a2c9c514882f150229fc52d801b03e6375c521856f0fda26ec7c685270d2626e459789c118f2307c38c875f07a228646f8876d0eea1dcc0208a0d00160bf402d8bf70ada05444f7400b8016082418d846b076a2e6a00dc7ed13763e3429389c312d226e44a289c11b0e241c60f8a770b3a01648c1919b024a3e0c62886690862052400d9241141a3ddc33a84a300b9008e53f800d164e0064002800300520ba48fa8023007618b43ae8116805300344178a81164e006400287ed138625a44dc894514ee167469c9183024a314402c86690051011e60f88f716ba109402340498f4e1c4408381cb20d21afc92c894d08f635a44b74047964e1e9c0838711021608fc286847d06d901063af8df117f202cc35f80711dda364c7f9882b2b8e07240af93ca804315046f88020807b204c1c28230807320bc51480210072025c65f40218e92008201cc749164e37c43048259023a589c64a841d021500d66bb8704804728a417491f5083a0ff46bb8110801b00645148a87001a296c019800500061fb44dc8bbd0046186c76388190eda17cc7e887530da2060c4b74023801a296c5438019145200143f689bb183e00cc00180eb019e1d4c3688813070a0be40cd868a801b000c067800d14fa1d4c5438019000a1fa44dc8bbd0046032c710876d14fe0bbc1f89375084a060473540238006033c3a9801914520014075802190264dd421283fc801b000c35c8753030647d2004c2eb0b2a04fc0aa92bb1739000e0098a7b001a00640028009000628a4593854b0046296c53e86590fd601644dd89c1138620bc4ba8c1f11ee241c43a8c1d125a2d7c4b48a8126be00d4376802114e604ec01c81af007a07645988173008d00f67d08f271196288c435403595022d7c6c38a7d0cb229fc0eb963f009a2cec23180a280430bac2ca8021027e11241124023801a00640028009000628a4593854b14fa290c32c87eb00b226ec4e089b9138625d460f8c1d125a2d7c597896926be008c0078dd71502008415e8a73027600e40d7814b008e21dc5988fa08047003453e8019000a000c51480090fd626ec4ba8c1f26be27045af8d8714b62c9c43a8907138a290c2a58a7f02da1e144178a7f14fa196454081d72c7e013423181f080432c9c01085950f46008c085824f0ea206a4b06858f261e00f2011c7a3164e0084085859503320cec38b84310f8d003653d8003001a1e9c00c8005001228a4593802303e61fb44dd89b9183e241c4a28a5b14ee167429f919b122e24b4218865d0afe562424d8a0d0057171c2df8f770bbe3c9a011c003001a003c00c8005001228a45938dd700561f8c2a3853f0a8a008cae58f6314b629dc5408a43174a1fac01a8a73137627044dc89c313de149c4ba8c1f18f22cbc4b48cbb007204ec02081ad186501064338841034a468433d80bd01820fec859831d08d615b485e85db1f2900ae00680190012000c6eb800f0dda1a4c0028a29164e20540158023007e572c7b18ba50fd626ec4dc89c312ea307c5978969006a296c5408a4313de29cc4558cbb22064034343899b07a239743c9851b0a3e335433f4035a6aa1c0c5fb402b801a006400480031bae003c3498005164e1fb44dd89b91386241c4a28969004600fc52d8a770b3a2a04455873b2336460c791865d201a006c4898def18a2110a011c7a7164e0664a5493410e2e00ac285810a801b0064001800d03e600d40118a7a806b20bc001402394522c9c2a580050046151c2a28a8114fe123452191c9034a00d442085250a4e0aca006ca7b14ee006400287ed1372000c593853f045a29fa004c0130006003400485950082050441187dd0b15010601087a3164e045c8fa84150892257a004ca7b000620bc00c80050fd626ec4ba8041138625a44e08b5f001a28a45938a73150229f40eb85270cb206bc5c38009007227bc1748a43057a012459e8b110c3a05cc62840498bc64432004c59905de22f41bf8df10c16204412c800900be537c20684b8808f151c32c8877274e3e8403291a0808329ec001800d05d20064002882f0fd626e45978a29164e29cc5408a430a4e00d43d391f508ae1f6c9e28083039a07ac18f808b275500d654087eb13722cbc4dd897514fe58fc91e91bb1afa1ed41c58a19034a3e8472e82cc801b004c53b8a7b0006) (ReplayFast.packedGroup 6 0x31b405a91b9137627044dc840b0cb219cc4838857128a29f43d3801f280a114400c86cb0afe07340d88a0d0936083c1658060803f14e42ce812f14ed00560008b27000612a2003ca7b14fe000459380090a7246ea000c013150e000406780150dda1efc0018a7509521fa430d8539137626e44e180f3178e241c5de92f112d2006c2aa85bf15f618ac1f1869e800300540678001000e0ba43a1896f0206038c96387d11b95001e0098003019e00540008021000e1d0c0028a5b1b5a1b446f094651b961a2446281bf082e01e407e801f0c2a2a1c8478a42800f1d0c14886cf1d56037ca9a8d450aa6001a000c0010025008606780150e86008400a80cf0e8603b40118029298e303a014d37507060964003881280471d0c076806d01c647d2000c015019e000c00082e914ea2a1c53d8a5b005229f43f489b9177a396462382e1000a008c5144029944a0b846d6402181d203fa00fc021020a001e07c802e80032a1c001801f000a1fb44dc8bbd165e000400384e114ea29ec5218a5b14fa196418d88ab1cb24a4c9b040078002000c00f80050fda26e45de8015019e29d453d8a43145229f400383bd077e008e32c87ed13722ef44dd929302ae45248dc40078e86206c40e876d0c2a040c941819d01f2031a000c003003e00143f689b9177a033c00a86ed0f7e1a4c01184e12c963b1c00386150ade290c52d86270001008e00a80cf0e861e5408191f4803f000c00f82e314ea138453d8a4314b629f43f4865901b631f48dc89b90c4a1884313853b0a7a2cbc9b0811f06824ab200fc0cf002a1d0c3ca81032739005600a8012803717bc4ec4015950e006c06780150ea6000c53a85dd0fd214e44dd89b9178e2ef42aa819103b9006e53f801f00361984004801514fa1f8c0678753205635cc170819b07f600143f689bb178e307c2aa85db087e204a00fca87003e00a400d8661002a033c01580050fda26e45de8ec70c2a29f43a986b91ae631dc6e8802280571984067875318ae29f435c81e0803f0054004801b05c600143f689bb183e2f1c3308a7d003e033a014ca870036198400480cf002a1d4c53e8d7307f600a401587ed29aa0014019c057036100ae27087e3019e1d4c4dd89b9178e23dc5de85552c963b1c2ed86fb254e204c1c2836c8053033c17180050fda26ec5e38c1f003f28a43f18753205635cc0cd83fb05f215541c28cd680372a1c00d8015019e007c01482e1000a1fb44dc8bbd05d2230430a94eb019e00543a986d112de1a2420d880300f203e40694029832a25bc34880b117e9007e004801b05c20014b59401b950e002406780150ea6006c00f8029000a1fb44dd89c113722d7c5de88c1148629f4a9084e1125a06144e38a0c8053005400d80cf0ea6290c53e82e314b6272462b8a0c803f167453b92791181006e00480cf002a1d4c81586b91ae6006c00287ed13722ef400f8c770326374401186150d2203941308ec7277e2eec07b8412804740ac0c9875301a601b407c80e9039201e40c3401f948629dc17b8a288037033c3a98d7307f61ae406181e103621fb44dc8bbd0b3a3b1c53b8aab251100560098a87002a238c0d9801f14f629fc32d800314ea00544dd89b9177a206457d878722fe29dc63d82e1000a006a00fca7b002a06cc5218a7f0cb6000c53a89bb13722ef440c8afb1d8e396c3c38b1105c60014514892d02ae193200ac61b0006189431380151ba629d453f8a7b14fa1e043f48323137627044dc887516be2ef4a519521054e42d400f83c102de092c668401fa6c224b200ac59d0c4e18943108615000629d453f8a7b0cb600540028a290fda26ec4dc8875177a2cbc00f881b0046290c63d88ab20ea14ec7b4402390ea307c32d83bd10da2144588892d112224ac29d864d197a06948d0818908ca308c18f401f94ea00143f689b9165e26ec60f8a2914f629fc32d86270c4a188430a88170f1221b458888910046290c63d88ab0066193400f81a5212d008ea7b91710116008c050401594fe033c00182e305c2296c27080151bf6277c012cc13036500565218a7b14ea1db48a1885f00520d0419f968b00a2005436285770d5e06cc0128a72805300043f6402588622704204891e800326ec4dc8bbd165e3d54000808b004702ec073402181d202b200dca2914ea1fa44dc8bbd1376307c72c803303c6055c00f8fe5035a425a005c5390bd25702003c00713722ef4597964b181a29d453b800b1485006622886b6801b14e4786400b838e397464f400994ea000e0098003003200140068b271452002c21180fb14fa1fac4dd89c1183e241c5af801b0e92087c8078af9026e126c0cd8a0d0e221db47d78021148600241748a770b3a296c29f8eaf005500864dd8c1f01f629f418c82fd14ee016c1ff401b80320014001800d001620bc54080fb14fa1fac4e08b5f164e29fc01286611a7a33ac218805905d632942ca8b951a76021c3058aae80170034001800b105e006c53f8749004225bc20e8183031e025a010c019000600140068b27145229cc3f689b9128a002c53e919d003629fc01c8a770e9220bc5408527138625a459789c118f226ec60f8a431bae008484183fd070a0fec17d846d08ce016c5fb89ef018202fc09d8699115500863a485270bb6095c4de86571ec6072430a817105ce090a00dca73001a))) (q (q (ReplayFast.packedGroup 5 0x47d45b4403385d2018a017cab50bc2185c29f87ed1376304c5f88907242a36c461885bf0992472a015c617025900a644e85eb10cd009e1cd83ad1679006e71685e100362afa011c5991d1e2fb2005c00b002500060008ae680430004013401f80022b7a00cc0011575005e60f90491cae054a006c5e11841002e000800b0f7e009a005c00300121fac4dd8bf115022c9c007804e8013000405740078fda4e4c4dd80690c6900163f486351375000e5428001802600044178009000e0004514800500162c9c00187ed137627044dc8bc7183e241c6c38a75095229f4540853927263f7c2aa83fb001a290c8248a7f0e92403c0cd82f905d2296c1ee88ab070e126c60e86651582410c4228f310c3a12aa006c003000e000451480050fda26ec5e38b2714ea14e425489c312d22a0428f8fdf296a002453e89b9128a2cbc005866d003622ac60e80a70cca211400c4009800220bc349800700020014005866d164e1fb44dd89b913862f1c4a28969001214e400b81f31502003453b4017800600045938007145200143f689bb178e002429c89c312d226e44a28b2f0d26002c33684a914862a04a5a8fdf0aaa003428f83fb002e29fc3188f8d108a006400dc61d0296194200cc88d1622028485940178016001c00087490f4e00d4807400b8026001c0008003000a2c9c0058a7b0fda29d429c842b1371002e593865314522c9c0058a74801b177428f85550c2e466c88c83e100362b12005c0050fda26ec5e3800b1382215c00c84a914f652d49c9804519063f7c2aa800d122e29cc2018073158221042bb8275002e283200cc7ed138625a44dc89451376241c5e3912d003212a42ce8a77008a03842df4019938625a44dc894513762f1c0538ab0802b186405c400780260b8400080070cda2c9c00a800f0e9200640048539003e0b8c14887e9137627044838d870bba02d463683fb07ba403c24d81c11502025c9ce846307be0fdc2df85c5125a18540218099006e07143b68f311e66199453e401f80022c9c0048539000e00543a482e30fd226ec48385dd18da0fec1ee849b00a900663d3810701861c4423d925907ee4e7200ac7e9002a00045938009137629fc29c904914f9005600c8009002a001c00f8bc71376001c3f6803329a9007e1718001164e14e42aa83fb273a065c05b875d09b60c1c40940198032000459380090a72001c53f8a430b3a29dc53e86611a2e56549b189ef14e60a340d8401980022c9c0048539002a001c336869305c620bc53f8a811486296c2ce8a77137a01dc68b8134800f0b8453d82e30002001c0078b270006005453a853900d62a0452d8a730fd2) (ReplayFast.packedGroup 4 0x29f400b8a770a7e133200cc2e10001005e0008009164e1fac4dd80bb031618d453a4005800a27ca006c009001e00240068b2680170bd4000c0010041001e3c2813900350006049801300122c9c00580010f3a00b408781cd0862001c3f689b9128a005c8cd8018802f1fb44dc8945165e26ec593803105d2290c18d83b1105618547288a76800f00043f689bb0006002c35c80090f3a1f6c8fa803080030024514800f00161efc00387ed002e2c9c00c8001003e007629f81a0802f1fb44dd8bf1164e19b40178e2d177e1cac01480170a8e41240158ab2802f3e34420867d0c61001e001800914522c9c3df8007001228a40078b270a9600cc00e8a7f0fda26ec4e089b916be2cbc53e8bf1148638b45df889d0e521cac01a8785002e076c480831f0f060ae200ec023001600240078033019228a459386d1006e007453f87ed137627044dc8bf100622d7c5978e2d177e290c38c808905de060c7a2803f033629cc4f78a7d0cc2307442481db031a0c6c18f86f305460244066403780161b4441b4023800600245148b270f7e001c01180bb001228a40078b270a9629fc53e80359fc226ec5f88c1f1c5a2efc0449049110e3e84a74907f1419008e001800914522c9c3df8023000f001c53a402380161b440118425083a01e403e8bf70bb6)) (q (ReplayFast.packedGroup 3 0x1af43d380111cd64c6c3579003089e112c03f4007802a2c9c00687eb13762fc40034017821a2c9a00ac0cf001b00040028009164e003c00c810d0e320534b3a4005800a0082003c5e125a500160018009001e00140048b2714fa1fac53f801d14ed001600b800d0012003c53e80050032002459387eb13762fc453e89c312d226e459789c116be296c80f8a4314fe001c53940058fd627045af89bb120e2fc45e3866d001e1efc59384630d9e20dca188719000a006c52d8a750bce14e42ab806722d6155413e8a7f141a134c0139419002a046a00dc001164e067c1fd8efd14e9005e0068009001e1efc59387eb1376) (q (ReplayFast.packedGroup 2 0x26ec18a8bc704b5001e001800b150229ec39680068017002400780032cea001e0018009164e38b401289d0800b000c00b800b000200340028009000e004438c965101860054ab24017802e002200ac1070f4e1c4400a847b20d2496200ac00105c204c43884011800a003400380fb002a2c9c0a38001164e) (ReplayFast.packedGroup 1 0x9800305c60002001c001000a000c17080508007001400180192d19000e0018001000e180c0e08a750002002459385e7000a0cd493887e9070a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h96 h105 h112 h113 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z4029,Z952,Z952⟩,Z1698,Z2361⟩,⟨⟨Z466,Z3410,Z466,Z466⟩,⟨(R u70 Z1086 70),(R (R Z4098 u32 32) u96 96),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1836,Z2579⟩,⟨⟨Z612,Z3610,Z612,Z612⟩,(R Z1295 u58 58),Z1979,(R Z2724 u61 61)⟩,⟨⟨Z792,Z3786,Z792,Z792⟩,(R u89 Z1471 89),(R (R Z2195 u44 44) u59 59),Z2817⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3237 u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z4046,Z986,Z986⟩,Z1731,(R u48 Z2388 48)⟩,⟨⟨(R Z496 u3 3),Z3454,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1122 7),Z4116,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1860,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3658,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1348 u25 25) u59 59),(R u48 Z2022 48),Z2757⟩,⟨⟨Z850,Z3826,Z850,Z850⟩,Z1517,Z2263,Z2839⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3317,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1006,Z4063,Z1006,Z1006⟩,(R Z1768 u3 3),(R Z2429 u112 112)⟩,⟨⟨Z538,Z3510,Z538,Z538⟩,⟨(R u71 Z1156 71),Z4134,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1902 u69 69),Z2678⟩,⟨⟨(R u70 Z679 70),Z3713,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1385,(R u57 Z2078 57),Z2780⟩,⟨⟨Z886,Z3862,Z886,Z886⟩,(R Z1555 u32 32),(R Z2299 u61 61),Z2862⟩⟩,⟨⟨⟨Z428,Z3352,Z428,Z428⟩,⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1798 u67 67),(R u57 Z2499 57)⟩,⟨⟨Z575,Z3566,Z575,Z575⟩,⟨(R u121 (R u89 Z1246 89) 121),Z4157,(R u121 (R u89 Z1246 89) 121),(R u121 (R u89 Z1246 89) 121)⟩,(R u70 Z1946 70),Z2694⟩,⟨⟨(R u71 Z721 71),Z3758,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1424 u96 96),Z2158,Z2800⟩,⟨⟨(R Z921 u3 3),Z3884,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u1 Z1644 1),(R u48 Z2332 48),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3183 u58 58) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,Z4033,Z963,Z963⟩,Z1707,Z2372⟩,⟨⟨(R Z472 u66 66),Z3417,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1095 70),Z4102,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1840,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z619,Z3632,Z619,Z619⟩,(R u89 Z1301 89),(R u71 Z1994 71),Z2730⟩,⟨⟨(R u1 Z804 1),Z3792,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,Z2214,Z2821⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,(R (R Z4050 u32 32) u96 96),Z993,Z993⟩,(R Z1742 u66 66),Z2394⟩,⟨⟨Z507,Z3472,Z507,Z507⟩,⟨(R u7 Z1129 7),Z4120,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1875 u5 5),Z2627⟩,⟨⟨(R u6 Z651 6),Z3665,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1356,(R Z2034 u8 8),Z2761⟩,⟨⟨Z858,Z3830,Z858,Z858⟩,(R Z1529 u96 96),(R Z2270 u112 112),Z2844⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3321,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1019,Z4067,Z1019,Z1019⟩,Z1774,(R Z2433 u112 112)⟩,⟨⟨(R Z553 u44 44),Z3519,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1170,Z4138,Z1170,Z1170⟩,(R u6 Z1915 6),Z2682⟩,⟨⟨(R u7 Z691 7),Z3719,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,Z2086,Z2784⟩,⟨⟨(R Z895 u66 66),Z3868,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1573,Z2304,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z437,Z3373,Z437,Z437⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2506 57)⟩,⟨⟨Z579,Z3572,Z579,Z579⟩,⟨(R u121 (R u89 Z1255 89) 121),Z4161,(R u121 (R u89 Z1255 89) 121),(R u121 (R u89 Z1255 89) 121)⟩,(R u70 Z1951 70),Z2698⟩,⟨⟨(R u71 Z729 71),Z3762,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,(R (R Z2166 u105 105) u122 122),Z2804⟩,⟨⟨Z929,Z4016,Z929,Z929⟩,(R u1 Z1653 1),Z2336,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u128 Z3200 128),Z141,Z141⟩,⟨(R Z975 u52 52),Z4037,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1718 u2 2),(R Z2379 u112 112)⟩,⟨⟨Z480,Z3427,Z480,Z480⟩,⟨(R u70 Z1102 70),Z4107,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1847,(R Z2593 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3642,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1309,(R u71 Z2002 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3806,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R (R Z2220 u105 105) u123 123),Z2830⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 Z3295 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z997,Z4054,Z997,Z997⟩,Z1746,Z2408⟩,⟨⟨Z519,Z3489,Z519,Z519⟩,⟨(R u71 Z1142 71),Z4125,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1884,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1365,(R (R Z2061 u72 72) u112 112),Z2766⟩,⟨⟨(R Z868 u2 2),Z3837,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1534,(R Z2275 u112 112),Z2849⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3328,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1031,Z4072,Z1031,Z1031⟩,Z1780,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z563,Z3534,Z563,Z563⟩,⟨Z1190,Z4149,Z1190,Z1190⟩,(R u6 Z1923 6),Z2686⟩,⟨⟨(R u7 Z700 7),Z3733,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,Z2126,Z2788⟩,⟨⟨Z902,Z3876,Z902,Z902⟩,Z1579,(R (R Z2323 u105 105) u125 125),(R u128 Z2890 128)⟩⟩,⟨⟨⟨Z448,Z3380,Z448,Z448⟩,⟨(R u6 Z1067 6),Z4089,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1827,Z2548⟩,⟨⟨Z590,Z3578,Z590,Z590⟩,⟨(R u121 (R u89 Z1261 89) 121),Z4165,(R u121 (R u89 Z1261 89) 121),(R u121 (R u89 Z1261 89) 121)⟩,(R u7 Z1965 7),Z2703⟩,⟨⟨Z739,Z3773,Z739,Z739⟩,(R (R Z1453 u25 25) u61 61),Z2181,Z2808⟩,⟨⟨Z937,Z4020,Z937,Z937⟩,Z1661,(R u48 Z2341 48),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z3232 u59 59) u61 61) u64 64),Z187,Z187⟩,⟨Z980,Z4042,Z980,Z980⟩,Z1724,(R u48 Z2384 48)⟩,⟨⟨Z487,Z3441,Z487,Z487⟩,⟨(R u7 Z1113 7),Z4111,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1851,Z2610⟩,⟨⟨(R u6 Z635 6),Z3652,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1339,Z2011,Z2753⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3818,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1512,Z2253,Z2835⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z4059,Z1001,Z1001⟩,Z1752,Z2422⟩,⟨⟨(R Z526 u67 67),Z3500,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1150 71),Z4129,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1892,Z2674⟩,⟨⟨(R u70 Z673 70),Z3707,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1378,(R u57 Z2070 57),Z2771⟩,⟨⟨Z878,Z3858,Z878,Z878⟩,Z1549,Z2281,Z2855⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z3337,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨Z1039,Z4076,Z1039,Z1039⟩,Z1789,(R u57 Z2490 57)⟩,⟨⟨Z569,Z3547,Z569,Z569⟩,⟨(R (R Z1210 u72 72) u96 96),Z4153,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u70 Z1938 70),Z2690⟩,⟨⟨(R u7 Z706 7),Z3741,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R (R Z2141 u44 44) u58 58),Z2793⟩,⟨⟨Z911,Z3880,Z911,Z911⟩,(R Z1584 u96 96),(R (R Z2328 u105 105) u125 125),(R u128 Z2899 128)⟩⟩,⟨⟨⟨Z457,Z3386,Z457,Z457⟩,⟨(R u6 Z1074 6),(R (R Z4093 u32 32) u96 96),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1832,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3593,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1291 u25 25) u58 58),(R u7 Z1974 7),Z2712⟩,⟨⟨Z766,Z3780,Z766,Z766⟩,(R u89 Z1460 89),(R (R Z2191 u44 44) u59 59),Z2812⟩,⟨⟨(R Z947 u67 67),Z4025,(R Z947 u67 67),(R Z947 u67 67)⟩,(R (R Z1687 u105 105) u113 113),Z2346,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,Z4030,Z954,Z954⟩,Z1701,Z2362⟩,⟨⟨(R Z468 u66 66),Z3412,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1089 70),(R (R Z4099 u32 32) u96 96),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1837,Z2580⟩,⟨⟨Z613,Z3613,Z613,Z613⟩,(R u89 Z1297 89),(R u71 Z1988 71),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3787,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R Z2196 u59 59),Z2818⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3245 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z4047,Z987,Z987⟩,Z1733,(R u48 Z2389 48)⟩,⟨⟨Z501,Z3469,Z501,Z501⟩,⟨(R u7 Z1124 7),Z4117,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1866,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3660,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u89 Z1350 89),Z2023,Z2758⟩,⟨⟨Z852,Z3827,Z852,Z852⟩,Z1525,Z2264,Z2840⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3318,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1008,(R (R Z4064 u32 32) u96 96),Z1008,Z1008⟩,(R Z1769 u3 3),(R Z2430 u112 112)⟩,⟨⟨Z544,Z3512,Z544,Z544⟩,⟨Z1158,Z4135,Z1158,Z1158⟩,Z1905,Z2679⟩,⟨⟨Z682,Z3715,Z682,Z682⟩,Z1389,(R u57 Z2080 57),Z2781⟩,⟨⟨Z889,Z3863,Z889,Z889⟩,(R Z1558 u32 32),(R Z2300 u61 61),Z2863⟩⟩,⟨⟨⟨Z431,Z3353,Z431,Z431⟩,⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,(R u57 Z2502 57)⟩,⟨⟨Z576,Z3568,Z576,Z576⟩,⟨(R u121 (R u89 Z1249 89) 121),Z4158,(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,(R u70 Z1947 70),Z2695⟩,⟨⟨(R u71 Z723 71),Z3759,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1426 u96 96),Z2161,Z2801⟩,⟨⟨(R Z924 u3 3),Z3885,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u1 Z1647 1),(R u48 Z2333 48),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3184 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z968,Z4034,Z968,Z968⟩,Z1710,Z2374⟩,⟨⟨Z474,Z3422,Z474,Z474⟩,⟨(R u70 Z1097 70),Z4103,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1841,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z622,Z3633,Z622,Z622⟩,(R u89 Z1303 89),(R u71 Z1997 71),Z2736⟩,⟨⟨(R u1 Z811 1),Z3801,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R (R Z2217 u105 105) u123 123),Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3263 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z4051,Z994,Z994⟩,(R Z1743 u66 66),Z2396⟩,⟨⟨Z510,Z3479,Z510,Z510⟩,⟨(R u7 Z1130 7),Z4121,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1876 u5 5),Z2630⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u89 Z1359 89),Z2043,Z2762⟩,⟨⟨Z860,Z3831,Z860,Z860⟩,(R Z1530 u96 96),(R Z2271 u112 112),Z2845⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3323,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1022,Z4068,Z1022,Z1022⟩,Z1775,(R u48 Z2437 48)⟩,⟨⟨Z556,Z3521,Z556,Z556⟩,⟨Z1176,Z4139,Z1176,Z1176⟩,(R u6 Z1918 6),Z2683⟩,⟨⟨(R u7 Z694 7),Z3721,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,Z2117,Z2785⟩,⟨⟨(R Z896 u66 66),Z3873,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1575,Z2306,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z440,Z3375,Z440,Z440⟩,⟨(R u6 Z1060 6),Z4086,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1824 u44 44) u52 52),Z2511⟩,⟨⟨Z580,Z3574,Z580,Z580⟩,⟨(R u121 (R u89 Z1257 89) 121),Z4162,(R u121 (R u89 Z1257 89) 121),(R u121 (R u89 Z1257 89) 121)⟩,Z1952,Z2699⟩,⟨⟨(R u71 Z730 71),Z3763,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,(R (R Z2167 u105 105) u122 122),Z2805⟩,⟨⟨Z931,Z4017,Z931,Z931⟩,(R u1 Z1655 1),Z2337,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z3209 u122 122) u125 125),Z161,Z161⟩,⟨(R Z976 u52 52),Z4038,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1720,(R Z2381 u112 112)⟩,⟨⟨Z481,Z3430,Z481,Z481⟩,⟨(R u70 Z1103 70),Z4108,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1848,Z2594⟩,⟨⟨(R Z631 u69 69),Z3644,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1312,(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3811,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1500,(R (R Z2222 u105 105) u123 123),Z2832⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z3301 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4056,Z998,Z998⟩,Z1748,Z2419⟩,⟨⟨(R Z521 u67 67),Z3491,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1144 71),Z4126,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1886,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1373 u123 123),(R (R Z2062 u72 72) u112 112),Z2767⟩,⟨⟨Z872,Z3839,Z872,Z872⟩,Z1545,Z2276,Z2850⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z3331,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨Z1032,Z4073,Z1032,Z1032⟩,Z1783,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z566,Z3539,Z566,Z566⟩,⟨Z1193,Z4150,Z1193,Z1193⟩,(R u6 Z1924 6),Z2687⟩,⟨⟨(R u7 Z701 7),Z3735,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,Z2135,Z2790⟩,⟨⟨Z903,Z3877,Z903,Z903⟩,(R Z1581 u96 96),(R (R Z2325 u105 105) u125 125),(R u128 Z2893 128)⟩⟩,⟨⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R u6 Z1069 6),(R (R Z4090 u32 32) u96 96),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1828,Z2551⟩,⟨⟨Z596,Z3579,Z596,Z596⟩,⟨(R u89 Z1263 89),Z4166,(R u89 Z1263 89),(R u89 Z1263 89)⟩,(R u7 Z1967 7),Z2704⟩,⟨⟨(R u48 Z746 48),Z3775,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1454 u25 25) u61 61),Z2183,Z2809⟩,⟨⟨Z939,Z4021,Z939,Z939⟩,(R u65 Z1670 65),(R u48 Z2342 48),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z981,Z4043,Z981,Z981⟩,Z1725,(R u48 Z2385 48)⟩,⟨⟨Z490,Z3443,Z490,Z490⟩,⟨(R u7 Z1116 7),Z4112,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,Z2613⟩,⟨⟨(R u6 Z638 6),Z3653,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1344 u25 25) u59 59),(R u48 Z2013 48),Z2754⟩,⟨⟨Z845,Z3820,Z845,Z845⟩,Z1513,Z2257,Z2836⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z4060,Z1002,Z1002⟩,Z1754,Z2424⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,⟨(R u71 Z1152 71),Z4130,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1895,Z2675⟩,⟨⟨(R u70 Z674 70),Z3708,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1379,(R u57 Z2072 57),Z2776⟩,⟨⟨Z880,Z3859,Z880,Z880⟩,Z1550,Z2283,Z2856⟩⟩,⟨⟨⟨Z421,Z3339,Z421,Z421⟩,⟨Z1043,(R (R Z4077 u32 32) u96 96),Z1043,Z1043⟩,(R Z1794 u67 67),(R u57 Z2493 57)⟩,⟨⟨Z570,Z3550,Z570,Z570⟩,⟨(R (R Z1213 u72 72) u96 96),Z4154,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u70 Z1940 70),Z2691⟩,⟨⟨(R u71 Z714 71),Z3749,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R (R Z2143 u44 44) u58 58),Z2794⟩,⟨⟨Z913,Z3881,Z913,Z913⟩,(R Z1585 u96 96),Z2329,(R u128 Z2900 128)⟩⟩,⟨⟨⟨Z459,Z3388,Z459,Z459⟩,⟨(R u6 Z1076 6),(R (R Z4095 u32 32) u96 96),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1833,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z607,Z3596,Z607,Z607⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1976 7),Z2713⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3782,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,(R u89 Z1465 89),(R Z2192 u44 44),Z2813⟩,⟨⟨(R Z948 u67 67),Z4026,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1693,Z2348,(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,Z4031,Z956,Z956⟩,Z1704,Z2363⟩,⟨⟨(R Z469 u66 66),Z3413,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1091 70),(R (R Z4100 u32 32) u96 96),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1838,Z2583⟩,⟨⟨Z616,Z3620,Z616,Z616⟩,(R u89 Z1298 89),(R u71 Z1991 71),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3789,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,Z2201,Z2819⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z3246 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z4048,Z988,Z988⟩,Z1736,(R u48 Z2390 48)⟩,⟨⟨Z504,Z3470,Z504,Z504⟩,⟨(R u7 Z1126 7),Z4118,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1869,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u89 Z1351 89),(R u48 Z2025 48),Z2759⟩,⟨⟨Z854,Z3828,Z854,Z854⟩,Z1526,Z2265,Z2841⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3319,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1013,Z4065,Z1013,Z1013⟩,(R Z1772 u3 3),(R Z2431 u112 112)⟩,⟨⟨(R Z551 u44 44),Z3515,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1163,Z4136,Z1163,Z1163⟩,(R u6 Z1909 6),Z2680⟩,⟨⟨Z686,Z3716,Z686,Z686⟩,Z1390,(R u57 Z2081 57),Z2782⟩,⟨⟨(R Z892 u66 66),Z3864,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1571,(R Z2301 u61 61),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z433,Z3355,Z433,Z433⟩,⟨(R Z1055 u69 69),Z4083,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1800,(R u57 Z2503 57)⟩,⟨⟨Z577,Z3569,Z577,Z577⟩,⟨(R u121 (R u89 Z1251 89) 121),Z4159,(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,(R u70 Z1949 70),Z2696⟩,⟨⟨(R u71 Z726 71),Z3760,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1427 u96 96),(R (R Z2164 u105 105) u122 122),Z2802⟩,⟨⟨Z925,Z3886,Z925,Z925⟩,(R u1 Z1649 1),Z2334,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z3198 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,(R (R Z4035 u32 32) u96 96),Z972,Z972⟩,(R Z1715 u2 2),(R Z2376 u112 112)⟩,⟨⟨Z477,Z3424,Z477,Z477⟩,⟨(R u70 Z1099 70),Z4104,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1845,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z625,Z3635,Z625,Z625⟩,Z1306,(R u71 Z1999 71),Z2742⟩,⟨⟨(R Z814 u25 25),Z3803,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1490,(R Z2218 u105 105),Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3291 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4052,Z995,Z995⟩,(R Z1744 u66 66),Z2399⟩,⟨⟨Z513,Z3486,Z513,Z513⟩,⟨Z1132,Z4122,Z1132,Z1132⟩,Z1881,Z2639⟩,⟨⟨Z656,Z3683,Z656,Z656⟩,(R u89 Z1360 89),Z2049,Z2764⟩,⟨⟨Z863,Z3833,Z863,Z863⟩,(R Z1531 u96 96),(R Z2272 u112 112),Z2846⟩⟩,⟨⟨⟨(R Z391 u25 25),Z3325,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R Z1025 u5 5),Z4070,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1777,(R u48 Z2450 48)⟩,⟨⟨Z561,Z3522,Z561,Z561⟩,⟨(R (R Z1184 u8 8) u32 32),Z4147,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u6 Z1920 6),Z2684⟩,⟨⟨(R u7 Z695 7),Z3722,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,Z2122,Z2786⟩,⟨⟨Z898,Z3874,Z898,Z898⟩,Z1576,Z2311,(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3376,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1063 6),Z4087,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1825 u44 44) u52 52),Z2541⟩,⟨⟨Z584,Z3575,Z584,Z584⟩,⟨(R u121 (R u89 Z1258 89) 121),Z4163,(R u121 (R u89 Z1258 89) 121),(R u121 (R u89 Z1258 89) 121)⟩,Z1958,Z2700⟩,⟨⟨(R u71 Z732 71),Z3767,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2168 u105 105) u122 122),Z2806⟩,⟨⟨Z933,Z4018,Z933,Z933⟩,(R u1 Z1656 1),Z2339,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3211,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u52 52),Z4039,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1721,Z2382⟩,⟨⟨Z484,Z3434,Z484,Z484⟩,⟨Z1105,Z4109,Z1105,Z1105⟩,Z1849,Z2606⟩,⟨⟨(R Z632 u69 69),Z3645,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1321 u122 122),(R u71 Z2004 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3816,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1502 u32 32),Z2251,Z2833⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u128 (R Z3311 u112 112) 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z999,Z4057,Z999,Z999⟩,Z1749,Z2420⟩,⟨⟨(R Z522 u67 67),Z3495,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1146 71),Z4127,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3697,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R (R Z2063 u72 72) u112 112),Z2768⟩,⟨⟨Z873,Z3840,Z873,Z873⟩,Z1546,Z2277,Z2853⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3333,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1034,Z4074,Z1034,Z1034⟩,Z1784,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z567,Z3545,Z567,Z567⟩,⟨Z1196,Z4151,Z1196,Z1196⟩,(R u6 Z1925 6),Z2688⟩,⟨⟨(R u7 Z703 7),Z3737,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R (R Z2138 u44 44) u58 58),Z2791⟩,⟨⟨Z905,Z3878,Z905,Z905⟩,(R Z1582 u96 96),(R Z2326 u125 125),(R u128 Z2894 128)⟩⟩,⟨⟨⟨Z451,Z3384,Z451,Z451⟩,⟨(R u6 Z1071 6),(R (R Z4091 u32 32) u96 96),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1829,Z2560⟩,⟨⟨Z599,Z3589,Z599,Z599⟩,⟨Z1269,Z4167,Z1269,Z1269⟩,(R u7 Z1968 7),Z2706⟩,⟨⟨(R u48 Z752 48),Z3776,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u89 Z1455 89),Z2185,Z2810⟩,⟨⟨Z942,Z4022,Z942,Z942⟩,(R u65 Z1673 65),(R u48 Z2343 48),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z982,Z4044,Z982,Z982⟩,Z1727,(R u48 Z2386 48)⟩,⟨⟨Z493,Z3445,Z493,Z493⟩,⟨(R u7 Z1118 7),Z4113,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1855,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3654,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1345 u25 25) u59 59),(R u48 Z2016 48),Z2755⟩,⟨⟨Z847,Z3823,Z847,Z847⟩,Z1514,Z2258,Z2837⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1003,Z4061,Z1003,Z1003⟩,Z1760,Z2425⟩,⟨⟨Z528,Z3505,Z528,Z528⟩,⟨(R u71 Z1153 71),Z4131,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),Z2676⟩,⟨⟨(R u70 Z676 70),Z3710,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1383,(R u57 Z2074 57),Z2777⟩,⟨⟨Z882,Z3860,Z882,Z882⟩,Z1552,Z2294,Z2857⟩⟩,⟨⟨⟨Z424,Z3341,Z424,Z424⟩,⟨Z1045,Z4078,Z1045,Z1045⟩,(R Z1795 u67 67),(R u57 Z2496 57)⟩,⟨⟨Z571,Z3563,Z571,Z571⟩,⟨(R (R Z1214 u72 72) u96 96),Z4155,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u70 Z1941 70),Z2692⟩,⟨⟨(R u71 Z717 71),Z3756,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1422 u96 96),Z2154,Z2796⟩,⟨⟨Z916,Z3882,Z916,Z916⟩,Z1586,(R u48 Z2330 48),(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z460,Z3390,Z460,Z460⟩,⟨(R u6 Z1077 6),(R (R Z4096 u32 32) u96 96),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1834,(R Z2566 u58 58)⟩,⟨⟨Z609,Z3598,Z609,Z609⟩,(R (R Z1293 u25 25) u58 58),(R u7 Z1977 7),(R Z2721 u61 61)⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z3783,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R u89 Z1466 89),(R (R Z2193 u44 44) u59 59),Z2814⟩,⟨⟨(R Z950 u67 67),Z4027,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1695,Z2354,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3182 u61 61) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z962,Z4032,Z962,Z962⟩,Z1705,Z2365⟩,⟨⟨(R Z471 u66 66),Z3415,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1093 70),(R (R Z4101 u32 32) u96 96),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1839,Z2586⟩,⟨⟨Z618,Z3629,Z618,Z618⟩,(R u89 Z1300 89),(R u71 Z1993 71),Z2729⟩,⟨⟨(R u1 Z802 1),Z3791,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,Z2203,Z2820⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u128 Z3247 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z991,Z4049,Z991,Z991⟩,(R Z1741 u66 66),(R u48 Z2392 48)⟩,⟨⟨Z506,Z3471,Z506,Z506⟩,⟨(R u7 Z1127 7),Z4119,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1874 u5 5),Z2626⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1353,(R u48 Z2028 48),Z2760⟩,⟨⟨Z856,Z3829,Z856,Z856⟩,(R Z1528 u96 96),Z2269,Z2843⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3320,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1015,Z4066,Z1015,Z1015⟩,Z1773,(R Z2432 u112 112)⟩,⟨⟨(R Z552 u44 44),Z3517,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1164,Z4137,Z1164,Z1164⟩,(R u6 Z1912 6),Z2681⟩,⟨⟨(R u7 Z688 7),Z3718,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,(R u57 Z2083 57),Z2783⟩,⟨⟨(R Z894 u66 66),Z3866,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1572,(R Z2302 u61 61),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z434,Z3372,Z434,Z434⟩,⟨(R Z1056 u69 69),Z4084,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2505 57)⟩,⟨⟨Z578,Z3570,Z578,Z578⟩,⟨(R u121 (R u89 Z1252 89) 121),Z4160,(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,(R u70 Z1950 70),Z2697⟩,⟨⟨(R u71 Z727 71),Z3761,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,(R Z2165 u105 105),Z2803⟩,⟨⟨Z928,Z4015,Z928,Z928⟩,(R u1 Z1650 1),Z2335,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u128 Z3199 128),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z973 u52 52),Z4036,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1716 u2 2),(R Z2378 u112 112)⟩,⟨⟨Z478,Z3425,Z478,Z478⟩,⟨(R u70 Z1100 70),Z4106,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1846,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3641,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1307,(R u71 Z2000 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3805,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R (R Z2219 u105 105) u123 123),Z2829⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u128 Z3292 128),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z996,Z4053,Z996,Z996⟩,(R Z1745 u66 66),Z2401⟩,⟨⟨Z516,Z3488,Z516,Z516⟩,⟨(R u71 Z1139 71),Z4123,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1883,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u89 Z1362 89),(R (R Z2059 u72 72) u112 112),Z2765⟩,⟨⟨(R Z866 u2 2),Z3835,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1533 u96 96),(R Z2274 u112 112),Z2847⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3327,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1027 u5 5),Z4071,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1778,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z562,Z3524,Z562,Z562⟩,⟨(R (R Z1187 u8 8) u32 32),Z4148,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u6 Z1921 6),Z2685⟩,⟨⟨(R u7 Z697 7),Z3724,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,Z2124,Z2787⟩,⟨⟨Z900,Z3875,Z900,Z900⟩,Z1578,Z2317,Z2888⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3378,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1065 6),Z4088,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1826,Z2547⟩,⟨⟨Z586,Z3577,Z586,Z586⟩,⟨(R u121 (R u89 Z1260 89) 121),Z4164,(R u121 (R u89 Z1260 89) 121),(R u121 (R u89 Z1260 89) 121)⟩,(R u7 Z1962 7),Z2701⟩,⟨⟨Z735,Z3769,Z735,Z735⟩,(R (R Z1451 u25 25) u61 61),Z2170,Z2807⟩,⟨⟨Z935,(R (R Z4019 u32 32) u96 96),Z935,Z935⟩,(R u1 Z1659 1),(R u48 Z2340 48),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3231,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z979,Z4041,Z979,Z979⟩,Z1722,(R u48 Z2383 48)⟩,⟨⟨Z486,Z3437,Z486,Z486⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1850,Z2607⟩,⟨⟨Z633,Z3651,Z633,Z633⟩,Z1322,Z2005,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3817,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,(R Z1505 u32 32),Z2252,Z2834⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u128 (R Z3312 u96 96) 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4058,Z1000,Z1000⟩,Z1751,Z2421⟩,⟨⟨(R Z524 u67 67),Z3498,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1148 71),Z4128,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1890,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3699,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1377,(R u57 Z2067 57),Z2770⟩,⟨⟨Z875,Z3854,Z875,Z875⟩,Z1547,Z2278,Z2854⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z3335,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨Z1037,Z4075,Z1037,Z1037⟩,Z1786,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z568,Z3546,Z568,Z568⟩,⟨Z1202,Z4152,Z1202,Z1202⟩,(R u70 Z1935 70),Z2689⟩,⟨⟨(R u7 Z704 7),Z3739,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R (R Z2140 u44 44) u58 58),Z2792⟩,⟨⟨Z907,Z3879,Z907,Z907⟩,(R Z1583 u96 96),(R (R Z2327 u105 105) u125 125),(R u128 Z2896 128)⟩⟩,⟨⟨⟨Z454,Z3385,Z454,Z454⟩,⟨(R u6 Z1073 6),(R (R Z4092 u32 32) u96 96),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1830,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3591,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1286,(R u7 Z1971 7),Z2707⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3778,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R u89 Z1459 89),Z2188,Z2811⟩,⟨⟨(R Z945 u67 67),Z4023,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u65 Z1679 65),(R u48 Z2345 48),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z3236 u59 59) u64 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z985,Z4045,Z985,Z985⟩,Z1730,(R u48 Z2387 48)⟩,⟨⟨(R Z495 u3 3),Z3446,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1858,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3656,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1346 u25 25) u59 59),(R u48 Z2019 48),Z2756⟩,⟨⟨Z849,Z3824,Z849,Z849⟩,Z1516,Z2259,Z2838⟩⟩,⟨⟨⟨Z368,(R u128 (R (R Z3316 u96 96) u112 112) 128),Z368,Z368⟩,⟨Z1004,Z4062,Z1004,Z1004⟩,Z1763,Z2427⟩,⟨⟨Z529,Z3509,Z529,Z529⟩,⟨(R u71 Z1155 71),Z4133,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),Z2677⟩,⟨⟨(R u70 Z677 70),Z3712,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1384,(R u57 Z2076 57),Z2778⟩,⟨⟨Z884,Z3861,Z884,Z884⟩,Z1553,(R Z2297 u61 61),Z2859⟩⟩,⟨⟨⟨Z425,Z3351,Z425,Z425⟩,⟨Z1048,Z4079,Z1048,Z1048⟩,(R Z1797 u67 67),(R u57 Z2497 57)⟩,⟨⟨Z574,Z3564,Z574,Z574⟩,⟨(R (R Z1215 u72 72) u96 96),Z4156,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u70 Z1944 70),Z2693⟩,⟨⟨(R u71 Z720 71),Z3757,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1423 u96 96),Z2156,Z2797⟩,⟨⟨(R Z919 u3 3),Z3883,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1640,(R u48 Z2331 48),(R u128 Z2903 128)⟩⟩,⟨⟨⟨Z463,Z3403,Z463,Z463⟩,⟨Z1079,(R (R Z4097 u32 32) u96 96),Z1079,Z1079⟩,Z1835,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z610,Z3602,Z610,Z610⟩,(R (R Z1294 u25 25) u58 58),(R u7 Z1978 7),(R Z2722 u61 61)⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z3784,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,Z1468,(R (R Z2194 u44 44) u59 59),Z2815⟩,⟨⟨Z951,Z4028,Z951,Z951⟩,Z1696,Z2360,Z3178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
