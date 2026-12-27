import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 11879686309) (lf 125358956118106) (lf 11879686309) (lf 11879686309)) (lf 12027736546106405347394) (lf 1008928926708973726)) (node (node (lf 10256632915856673923090) (lf 3342663) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 103915996881045) (lf 13758980293) (lf 128108608413863)) (node (node (lf 6241624093) (lf 3441009) (lf 6241624093) (lf 6241624093)) (lf 68723839311931) (lf 1794243) (lf 130307900350637)) (node (node (lf 11208532131) (lf 123157382692916) (lf 11208532131) (lf 11208532131)) (lf 35738356260897) (lf 121510733373595) (lf 1085498367919390896))) (node (node (node (lf 13691617436) (lf 3178789) (lf 13691617436) (lf 13691617436)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 48933166964805) (lf 123710025113761)) (node (node (lf 48932092846101) (lf 3391829) (lf 48932092846101) (lf 48932092846101)) (lf 105015777091735) (lf 6375989323) (lf 132506789404873)) (node (node (lf 6375612447) (lf 3416479) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 1540282755513507910) (lf 1957999)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (lf 869299194305118368) (lf 53332555767837) (lf 1711436585126035516))) (node (node (node (lf 10134659219) (lf 3424565) (lf 10134659219) (lf 10134659219)) (lf 1369155862660497452) (lf 8560262138234951729288) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639157) (lf 1712209) (lf 131407546245323)) (node (node (lf 14966579351) (lf 105563317338136) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401697948) (lf 48934106603593) (lf 132507192090855)) (node (node (lf 32438747488291) (lf 119859653066816) (lf 32438747488291) (lf 32438747488291)) (lf 1663171) (lf 139103322218701) (lf 3187075))) (node (node (node (lf 99516339626131) (lf 3309885) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 981897982156300482) (lf 129757943210148)) (node (node (lf 120407194820755) (lf 3359079) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051482) (lf 123709085556937) (lf 68726792478797)) (node (node (lf 123705863938201) (lf 1736788) (lf 123705863938201) (lf 123705863938201)) (lf 4228309039) (lf 14564368537) (lf 13577312605488510992432)) (node (node (lf 1053937981860438178) (lf 117661971955796) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 53332690001951) (lf 3178765)))) (node (node (node (node (lf 1597603) (lf 3277079) (lf 1597603) (lf 1597603)) (node (lf 15906218149) (lf 138553095848026) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 1843297)) (node (node (lf 118209782161559) (lf 3490121) (lf 118209782161559) (lf 118209782161559)) (lf 103366241058964) (lf 14832771277) (lf 127558852591782)) (node (node (lf 14832345243) (lf 3359091) (lf 14832345243) (lf 14832345243)) (lf 68723570860077) (lf 51132995510293) (lf 132507057823949)) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (lf 11806208975238511067168) (lf 999920078253801626) (lf 24831082546))) (node (node (node (lf 1433759) (lf 3227943) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 99135754527527676485877768) (lf 1013431976714764496)) (node (node (lf 119307280507029) (lf 3359063) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168982) (lf 7449862223) (lf 15638241481)) (node (node (lf 4228112407) (lf 3539325) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 1540282755446259734) (lf 7584211047)) (node (node (lf 1324114368627269666) (lf 116560715481146) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 4765294659) (lf 68725718556701) (lf 16980476092))) (node (node (node (lf 1237139) (lf 3408183) (lf 1237139) (lf 1237139)) (lf 132504104607917) (lf 43435877294147) (lf 1876069)) (node (node (lf 50031738724379) (lf 3440993) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 53331750395977) (lf 130857723322538)) (node (node (lf 35736342749209) (lf 119856968712216) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 48934106505241) (lf 132507192058031)) (node (node (lf 10994736874783114616866) (lf 128655746220096) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042021443) (lf 9298167940976811344076) (lf 3260675))) (node (node (node (lf 117110136348821) (lf 3375425) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 5436448843) (lf 1892455)) (node (node (lf 981871590655615122) (lf 3506535) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559979) (lf 1008921229322191048) (lf 62129722662957)) (node (node (lf 1008894837821505688) (lf 1867876) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115691405487) (lf 8265118743802991411352) (lf 132507192107241)) (node (node (lf 3288703019) (lf 126458065109076) (lf 3288703019) (lf 3288703019)) (lf 1026932878649893058) (lf 6376087631) (lf 3293453)))) (node (node (node (node (lf 1245321) (lf 3490073) (lf 1245321) (lf 1245321)) (node (lf 3288719403) (lf 131956428636256) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 12986944728738600517712)) (node (node (lf 819742003801809042) (lf 3260747) (lf 819742003801809042) (lf 819742003801809042)) (lf 31339772698647) (lf 15906611405) (lf 62129454243941)) (node (node (lf 12684861589) (lf 3506547) (lf 12684861589) (lf 12684861589)) (lf 68723839311925) (lf 1531274456545656852) (lf 139104127590605)) (node (node (lf 1315106069726666786) (lf 109963377180726) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 106115691389105) (lf 53332555816989) (lf 1769656))) (node (node (node (lf 1204243) (lf 3260715) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 119311039013063) (lf 1013431976446263456)) (node (node (lf 101715631349909) (lf 3490135) (lf 101715631349909) (lf 101715631349909)) (lf 1515577) (lf 16040730831) (lf 61030211084387)) (node (node (lf 10805829787) (lf 3441023) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 122610110881943) (lf 7584210991)) (node (node (lf 127005875364007) (lf 125356808634426) (lf 127005875364007) (lf 127005875364007)) (lf 6644359235) (lf 139103322218715) (lf 7449862207))) (node (node (node (lf 46730922074131) (lf 3522871) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 12175256455500821782594) (lf 13134568226422340206628)) (node (node (lf 10404368998033204142098) (lf 3228003) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 864792845495992472) (lf 12396644407632502292552) (lf 1941613)) (node (node (lf 53330676293657) (lf 128653061865496) (lf 53330676293657) (lf 53330676293657)) (lf 4362592311) (lf 53332287234073) (lf 1080995317913796782)) (node (node (lf 102815948431523) (lf 117661166649416) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 9298167940976408625308) (lf 3482023))) (node (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (lf 11363464596172608782372) (lf 5436448837) (lf 56631493189671)) (node (node (lf 1946378261) (lf 3457387) (lf 1946378261) (lf 1946378261)) (lf 104466222637226) (lf 1080987069898653896) (lf 68726792429613)) (node (node (lf 2617548835) (lf 2064508) (lf 2617548835) (lf 2617548835)) (lf 105015911309487) (lf 1558297154291458122) (lf 132507192074417)) (node (node (lf 4094042157) (lf 119861129461846) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 105784551419033653416149022) (lf 3244303)))) (node (node (node (node (lf 147339658756124) (lf 3277083) (lf 147339658756124) (lf 147339658756124)) (node (lf 3154468903) (lf 131956697071716) (lf 3154468903) (lf 3154468903)) (lf 1035945575462789314) (lf 12986944727638820388896)) (node (node (lf 1253401) (lf 3178833) (lf 1253401) (lf 1253401)) (lf 11437233557518980268054) (lf 5436465223) (lf 132506789404901)) (node (node (lf 1302559) (lf 3187075) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 990910679573102740) (lf 8855504637150434525356)) (node (node (lf 125906229502117) (lf 123157516910646) (lf 125906229502117) (lf 125906229502117)) (lf 106115557171361) (lf 68725718605901) (lf 2072701))) (node (node (node (lf 1812127763) (lf 3227955) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 128107668971721) (lf 6778806339)) (node (node (lf 6789122479188201341064) (lf 3440987) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542169) (lf 14966972615) (lf 61030076801099)) (node (node (lf 10671579287) (lf 1245208) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 14430036119) (lf 7449960495)) (node (node (lf 126456052433063) (lf 138550948364346) (lf 126456052433063) (lf 126456052433063)) (lf 13624713411) (lf 139103053766813) (lf 210014103650366))) (node (node (node (lf 46732801187861) (lf 3391803) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 129207314784459) (lf 130307766132901)) (node (node (lf 120407194837147) (lf 3391845) (lf 120407194837147) (lf 120407194837147)) (lf 33539064487979) (lf 123709085573325) (lf 62129722712109)) (node (node (lf 123705863954589) (lf 1490998) (lf 123705863954589) (lf 123705863954589)) (lf 34638576148511) (lf 119311441666201) (lf 1974385)) (node (node (lf 129204361715875) (lf 126457259802696) (lf 129204361715875) (lf 129204361715875)) (lf 112713432342723) (lf 6510338139) (lf 3178761))) (node (node (node (lf 47830836387863) (lf 3227973) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608667668) (lf 7315497029) (lf 13208364209916567142438)) (node (node (lf 4093911069) (lf 3309935) (lf 4093911069) (lf 4093911069)) (lf 104466155389082) (lf 1745043) (lf 132507057873101)) (node (node (lf 3422871587) (lf 109963242962996) (lf 3422871587) (lf 3422871587)) (lf 864796144299262110) (lf 14967087323) (lf 132506789224625)) (node (node (lf 11879686315) (lf 128657222615126) (lf 11879686315) (lf 11879686315)) (lf 56630687899719) (lf 123710025162911) (lf 3490067))))) (node (node (node (node (node (lf 141841429446674) (lf 3326229) (lf 141841429446674) (lf 141841429446674)) (node (lf 12685025453) (lf 126458467762266) (lf 12685025453) (lf 12685025453)) (lf 113812943986883) (lf 1008928926708908190)) (node (node (lf 10256777031044749778962) (lf 3375433) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 103366442524836) (lf 14832738507) (lf 131407143297191)) (node (node (lf 10805813403) (lf 3457393) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 1794195) (lf 139104127639757)) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (lf 11806208975238779568176) (lf 14967070923) (lf 1085498367650955440))) (node (node (node (lf 385055) (lf 3227941) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 131957099724906) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 123709890961617)) (node (node (lf 84628054252200188107210772) (lf 3424597) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107859607) (lf 7449731147) (lf 15638257865)) (node (node (lf 2080595991) (lf 3441021) (lf 2080595991) (lf 2080595991)) (lf 139101174472891) (lf 1540282755513507862) (lf 62129856929895)) (node (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (lf 869299194305052832) (lf 68725987057741) (lf 1711436585126035516))) (node (node (node (lf 10403094675) (lf 3506485) (lf 10403094675) (lf 10403094675)) (lf 106114751783085) (lf 8560262142083443769480) (lf 7181459523)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 53331750412361) (lf 131407546245291)) (node (node (lf 14966841503) (lf 109961363914776) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401632412) (lf 48934106603545) (lf 132507192090831)) (node (node (lf 58827831894059) (lf 123158187999296) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 139103322218653) (lf 3195139))) (node (node (node (lf 117110136283283) (lf 3162431) (lf 117110136283283) (lf 117110136283283)) (lf 92484965266054652776169490) (lf 1053955576194228418) (lf 127558718357668)) (node (node (lf 120409073901723) (lf 3408231) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455803985946) (lf 132505178579145) (lf 68726792478765)) (node (node (lf 123708011454621) (lf 1753174) (lf 123708011454621) (lf 123708011454621)) (lf 4228309023) (lf 15101272265) (lf 13577312605488510795824)) (node (node (lf 1053944579064430763) (lf 119860995244116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377215173) (lf 6510338127) (lf 3195149)))) (node (node (node (node (lf 13020446866) (lf 3375385) (lf 13020446866) (lf 13020446866)) (node (lf 15906349229) (lf 125359358771296) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 53332690051153)) (node (node (lf 100615985488019) (lf 3162443) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163456660) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 10805813397) (lf 3391859) (lf 10805813397) (lf 10805813397)) (lf 68723570860061) (lf 1531274456747122756) (lf 132507057823917)) (node (node (lf 55528894275619) (lf 138550545711156) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421881) (lf 1810525) (lf 15638143161))) (node (node (node (lf 1695903) (lf 3162411) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 114912455614661) (lf 8302034753247350751392)) (node (node (lf 101715631349911) (lf 3408215) (lf 101715631349911) (lf 101715631349911)) (lf 101167352037526) (lf 14027448523) (lf 16175145161)) (node (node (lf 6375596055) (lf 3359103) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 14564384967) (lf 62129856897103)) (node (node (lf 100617059360931) (lf 117660227125306) (lf 100617059360931) (lf 100617059360931)) (lf 5033730115) (lf 105180088500219139439820828) (lf 16980345020))) (node (node (node (lf 1269907) (lf 3424567) (lf 1269907) (lf 1269907)) (lf 105564995961004) (lf 58829979623499) (lf 59930162520133)) (node (node (lf 50031738740763) (lf 3473761) (lf 50031738740763) (lf 50031738740763)) (lf 12953526453) (lf 62127843418185) (lf 1071986469458493610)) (node (node (lf 53330676293663) (lf 123155503644696) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244535) (lf 53332287332425) (lf 131407411994831)) (node (node (lf 96218878664867) (lf 131954281152576) (lf 96218878664867) (lf 96218878664867)) (lf 46734412161093) (lf 8265136760400524181660) (lf 3326211))) (node (node (node (lf 954848893111279762) (lf 3408193) (lf 954848893111279762) (lf 954848893111279762)) (lf 29140480991253) (lf 5167996997) (lf 61029942616135)) (node (node (lf 981886983818403986) (lf 3359083) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559963) (lf 1080978823360118984) (lf 68727060930637)) (node (node (lf 1008911880453079196) (lf 1884262) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115691405471) (lf 1794139) (lf 132507192107217)) (node (node (lf 3020251173) (lf 128657088397396) (lf 3020251173) (lf 3020251173)) (lf 1026937276696404162) (lf 6376087583) (lf 3326221)))) (node (node (node (node (lf 1638537) (lf 3162395) (lf 1638537) (lf 1638537)) (node (lf 3288719399) (lf 138553498501216) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 12986944728738600517664)) (node (node (lf 963857191877664914) (lf 3293515) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638307680279) (lf 8707854109071898132676) (lf 57731273498697)) (node (node (lf 14832345237) (lf 3539315) (lf 14832345237) (lf 14832345237)) (lf 68723839311917) (lf 12544200349672429617172) (lf 139104127590573)) (node (node (lf 99517413499043) (lf 116560447045686) (lf 99517413499043) (lf 99517413499043)) (lf 106115691389089) (lf 51133398294605) (lf 15571026104))) (node (node (node (lf 1543675923) (lf 3309867) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 119311039013061) (lf 1013430876934635680)) (node (node (lf 119307817394325) (lf 3539287) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558581) (lf 13893198023) (lf 59930565173323)) (node (node (lf 10805829783) (lf 3473791) (lf 10805829783) (lf 10805829783)) (lf 139101174472885) (lf 119311441649815) (lf 7449960551)) (node (node (lf 100067236438178) (lf 126456320278586) (lf 100067236438178) (lf 100067236438178)) (lf 6644392003) (lf 123709890977949) (lf 25636487262))) (node (node (node (lf 46732801122323) (lf 3178809) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 12175328513094859710530) (lf 13134550210374361710628)) (node (node (lf 10404369013426501156891) (lf 3309923) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1531963) (lf 12396716465226540220488) (lf 62129722712165)) (node (node (lf 10625612834976808796184) (lf 131951596797976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 4362592303) (lf 14564384981) (lf 1080995317913600174)) (node (node (lf 129204227498147) (lf 119860189937736) (lf 129204227498147) (lf 129204227498147)) (lf 11953868503918762827842) (lf 1826911) (lf 3514795))) (node (node (node (lf 30238247673875) (lf 3391811) (lf 30238247673875) (lf 30238247673875)) (lf 11363464596172608782356) (lf 6241787981) (lf 13208364209916567371846)) (node (node (lf 4093878299) (lf 3195245) (lf 4093878299) (lf 4093878299)) (lf 104466222637210) (lf 1761493) (lf 110016382146554406048989228)) (node (node (lf 2885984291) (lf 100067638165556) (lf 2885984291) (lf 2885984291)) (lf 105015911309471) (lf 1558297154291458074) (lf 132507057856721)) (node (node (lf 7315267629) (lf 123159664394326) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 123710025195727) (lf 3260687)))) (node (node (node (node (lf 1417373) (lf 3490079) (lf 1417373) (lf 1417373)) (node (lf 7449468971) (lf 138553766936676) (lf 7449468971) (lf 7449468971)) (lf 1035945575865442498) (lf 123710025212065)) (node (node (lf 18143619768341) (lf 3211601) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579666835849238) (lf 6376005711) (lf 15638257893)) (node (node (lf 2214846491) (lf 3219847) (lf 2214846491) (lf 2214846491)) (lf 95507501207548606221221916) (lf 1761367) (lf 9298240007368015970476)) (node (node (lf 98967590576290) (lf 125356540198966) (lf 98967590576290) (lf 98967590576290)) (lf 106115288670369) (lf 68725718605853) (lf 208915598770268))) (node (node (node (lf 3422740499) (lf 3277107) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 8560262142083443769540) (lf 6778806307)) (node (node (lf 7969714099905612644488) (lf 3490139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1405158271937331224) (lf 16040714439) (lf 13355938164705535475786)) (node (node (lf 12819095707) (lf 98966247473176) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 999917878962077846) (lf 7449927759)) (node (node (lf 1400875) (lf 109964048269376) (lf 1400875) (lf 1400875)) (lf 1614019) (lf 123709890928845) (lf 210014103650366))) (node (node (node (lf 10182836931263069331474) (lf 3440955) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3691405347) (lf 129206509461699) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 3424613) (lf 102814874558611) (lf 102814874558611)) (lf 34638576115755) (lf 123709085573321) (lf 68726792478821)) (node (node (lf 123705863954585) (lf 1523770) (lf 123705863954585) (lf 123705863954585)) (lf 4228341815) (lf 14564384921) (lf 62129856946257)) (node (node (lf 129205167055019) (lf 128656283091016) (lf 129205167055019) (lf 129205167055019)) (lf 125907571876035) (lf 53332690034719) (lf 3211529))) (node (node (node (lf 47832447000599) (lf 3342661) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447589) (lf 7315628109) (lf 13208364209366475784230)) (node (node (lf 6241394717) (lf 3342703) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 1794263) (lf 132507057873069)) (node (node (lf 6644097059) (lf 116560312827956) (lf 6644097059) (lf 6644097059)) (lf 864796144030826654) (lf 122610379350171) (lf 1085498367919587536)) (node (node (lf 11611234469) (lf 131955757547606) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 122610245099727) (lf 3522835))))) (node (node (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (node (lf 15906250925) (lf 128657491050586) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 1008928926440472734)) (node (node (lf 100615582834835) (lf 3424585) (lf 100615582834835) (lf 100615582834835)) (lf 103366442524820) (lf 15906480331) (lf 130857454854342)) (node (node (lf 10537361557) (lf 3482023) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 981902380739608722) (lf 139104127639725)) (node (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (lf 11806208975238779568160) (lf 14967070875) (lf 1085497268139327664))) (node (node (node (lf 647215) (lf 3309861) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 138554169589866) (lf 11879702695) (lf 11879702695)) (lf 57729796874309) (lf 123709890961569)) (node (node (lf 84628054252196339615170568) (lf 3473749) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015642742935) (lf 6375989319) (lf 16175145189)) (node (node (lf 4228112411) (lf 3473789) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 1540279456911376406) (lf 7584211051)) (node (node (lf 56628540203047) (lf 105565599039546) (lf 56628540203047) (lf 56628540203047)) (lf 869299194036617376) (lf 68725987057693) (lf 139104127525053))) (node (node (node (lf 1220755) (lf 3522869) (lf 1220755) (lf 1220755)) (lf 132503030849709) (lf 8560262142083443753096) (lf 7181459491)) (node (node (lf 32437673631771) (lf 3375457) (lf 32437673631771) (lf 32437673631771)) (lf 12953526455) (lf 62127843434569) (lf 130307900137643)) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298010295745849426076) (lf 53332287348809) (lf 132507192090799)) (node (node (lf 58827831861283) (lf 125357211287616) (lf 58827831861283) (lf 58827831861283)) (lf 46734143692867) (lf 139103053717709) (lf 3219847))) (node (node (node (lf 99516339658901) (lf 3277119) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 1053962173263995074) (lf 129757741613220)) (node (node (lf 120409073868947) (lf 3424615) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 132506252353741) (lf 68727060930661)) (node (node (lf 123708011454617) (lf 1785946) (lf 123708011454617) (lf 123708011454617)) (lf 96111964126363120197550110) (lf 15101272217) (lf 13577312605488242360368)) (node (node (lf 1053944578930204834) (lf 123159530176596) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377247941) (lf 6510338079) (lf 3244301)))) (node (node (node (node (lf 17716936713) (lf 3408153) (lf 17716936713) (lf 17716936713)) (node (lf 8707709976289488486564) (lf 126458870415456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023060679) (lf 53332690018337)) (node (node (lf 118209782145171) (lf 3195211) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 14832738501) (lf 130857387475110)) (node (node (lf 12684894365) (lf 3424627) (lf 12684894365) (lf 12684894365)) (lf 35738221977645) (lf 1531274456747122708) (lf 139104396091597)) (node (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421873) (lf 53332555817045) (lf 1900760))) (node (node (node (lf 1695919) (lf 3195179) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 119310502125765) (lf 1013431976714764448)) (node (node (lf 119307817394327) (lf 3424599) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552431766) (lf 14027448519) (lf 1080992019110461640)) (node (node (lf 6375858207) (lf 3383707) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 14564384919) (lf 62129856897071)) (node (node (lf 127005338427555) (lf 119859250413626) (lf 127005338427555) (lf 127005338427555)) (lf 6644342851) (lf 105181121531399715726917660) (lf 139104060407996))) (node (node (node (lf 1220629) (lf 3473719) (lf 1220629) (lf 1220629)) (lf 131953275027628) (lf 58829979639883) (lf 55531981545509)) (node (node (lf 50031738707987) (lf 3490145) (lf 50031738707987) (lf 50031738707987)) (lf 12416622745) (lf 62128917192781) (lf 129758144315562)) (node (node (lf 53328528777241) (lf 125354526933016) (lf 53328528777241) (lf 53328528777241)) (lf 4362592315) (lf 53332287332377) (lf 131407411994799)) (node (node (lf 102816082665643) (lf 138551351017536) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 9298167940976811344028) (lf 3350935))) (node (node (node (lf 954862087250813074) (lf 3440961) (lf 954862087250813074) (lf 954862087250813074)) (lf 33538930286629) (lf 6241755211) (lf 61029808365639)) (node (node (lf 1286173) (lf 3391851) (lf 1286173) (lf 1286173)) (lf 103916399583387) (lf 1080987069898670284) (lf 68727060930605)) (node (node (lf 1008911880453062808) (lf 1917034) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115691372719) (lf 52233044189259) (lf 132507192107185)) (node (node (lf 7315234859) (lf 131955623329876) (lf 7315234859) (lf 7315234859)) (lf 1026937276964839618) (lf 6376054863) (lf 3162383)))) (node (node (node (node (lf 368669) (lf 3195163) (lf 368669) (lf 368669)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (lf 963883583378350274) (lf 12986944728738600452128)) (node (node (lf 963870386017198226) (lf 3342667) (lf 963870386017198226) (lf 963870386017198226)) (lf 11437260579666835947558) (lf 1695823) (lf 62129454243913)) (node (node (lf 14832607389) (lf 3252619) (lf 14832607389) (lf 14832607389)) (lf 68723839311901) (lf 14564368581) (lf 9298240007368016167116)) (node (node (lf 125905692565667) (lf 117659958689846) (lf 125905692565667) (lf 125905692565667)) (lf 106115691323553) (lf 68725718605909) (lf 15571026104))) (node (node (node (lf 1812111379) (lf 3211569) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 128107132035269) (lf 6913040483)) (node (node (lf 101715094446217) (lf 3359067) (lf 101715094446217) (lf 101715094446217)) (lf 31339772813337) (lf 14966972619) (lf 59930565173291)) (node (node (lf 12819112095) (lf 3506559) (lf 12819112095) (lf 12819112095)) (lf 139101174472877) (lf 14967038151) (lf 61030076833839)) (node (node (lf 126455515504802) (lf 128655343566906) (lf 126455515504802) (lf 126455515504802)) (lf 11880144576919061954627) (lf 139103053766869) (lf 25636487230))) (node (node (node (lf 46731190542357) (lf 3227961) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 120410416455883) (lf 13134568226422339960868)) (node (node (lf 87421711769747) (lf 3342691) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399019) (lf 12396716473473078771788) (lf 68727060930667)) (node (node (lf 10625756950164884652056) (lf 138548666662936) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 4362592287) (lf 15101272279) (lf 1080995317645164718)) (node (node (lf 129205167038635) (lf 123158724870216) (lf 129205167038635) (lf 129205167038635)) (lf 11953940561512800755778) (lf 53332690034775) (lf 3547567))) (node (node (node (lf 47830433718291) (lf 3490115) (lf 47830433718291) (lf 47830433718291)) (lf 11363446580124630417428) (lf 7315529805) (lf 13208364209916567371814)) (node (node (lf 6241361947) (lf 3342701) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 1794261) (lf 132507057873125)) (node (node (lf 6644080675) (lf 102266661453876) (lf 6644080675) (lf 6644080675)) (lf 864796144299327662) (lf 1558296054712582170) (lf 132507057856689)) (node (node (lf 4094009381) (lf 125358687682646) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 123710025195679) (lf 3293455)))) (node (node (node (node (lf 1679517) (lf 3178785) (lf 1679517) (lf 1679517)) (node (lf 4228243495) (lf 128658296356966) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 123710025179345)) (node (node (lf 31337759301653) (lf 3342673) (lf 31337759301653) (lf 31337759301653)) (lf 11437260579116744491030) (lf 7449747535) (lf 128108608659657)) (node (node (lf 2214846487) (lf 3375485) (lf 2214846487) (lf 2214846487)) (lf 106115557187765) (lf 52232775720983) (lf 9298226494919463764140)) (node (node (lf 125355869642914) (lf 126456051843126) (lf 125355869642914) (lf 125355869642914)) (lf 7121298999747529801888) (lf 53332555767885) (lf 208915598770236))) (node (node (node (lf 3422773267) (lf 3375413) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 7969930299079227113608) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 3277149) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719541) (lf 16040845519) (lf 13355938164705535475754)) (node (node (lf 14966579355) (lf 100065759117336) (lf 14966579355) (lf 14966579355)) (lf 7084401006900703232156) (lf 1777753) (lf 7449927727)) (node (node (lf 32438747504683) (lf 116561118134336) (lf 32438747504683) (lf 32438747504683)) (lf 13624729795) (lf 139103322218709) (lf 210014103650366))) (node (node (node (lf 10182981046451145187346) (lf 3522875) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3691405331) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 120409073885339) (lf 3457381) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115739) (lf 132505178595529) (lf 59930565189709)) (node (node (lf 123708011454623) (lf 1572928) (lf 123708011454623) (lf 123708011454623)) (lf 4228341807) (lf 15101272277) (lf 62129722695729)) (node (node (lf 129205167022243) (lf 131954818023496) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 53332690001999) (lf 3227913))) (node (node (node (lf 47832446984211) (lf 3162439) (lf 47832446984211) (lf 47832446984211)) (lf 103916265447573) (lf 100344827939109294114947140) (lf 131407277777095)) (node (node (lf 4093878293) (lf 3375473) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 1761475) (lf 139104127639781)) (node (node (lf 3422904355) (lf 117659824472116) (lf 3422904355) (lf 3422904355)) (lf 860289795624386718) (lf 14832853195) (lf 1085498367919587504)) (node (node (lf 12684992683) (lf 138552827412566) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 122610245099679) (lf 3178773))))) (node (node (node (node (node (lf 1597587) (lf 3227927) (lf 1597587) (lf 1597587)) (node (lf 12684992677) (lf 131956025983066) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 1004422578034032798)) (node (node (lf 100615985504407) (lf 3457353) (lf 100615985504407) (lf 100615985504407)) (lf 101167217803412) (lf 14027432133) (lf 130857454854310)) (node (node (lf 12684861595) (lf 3506545) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 1744981) (lf 139104396091621)) (node (node (lf 93469629776035) (lf 128654940913716) (lf 93469629776035) (lf 93469629776035)) (lf 11806208975238779502624) (lf 14698504347) (lf 811059))) (node (node (node (lf 148439304618014) (lf 3162407) (lf 148439304618014) (lf 148439304618014)) (node (lf 12819243183) (lf 138554572243056) (lf 12819243183) (lf 12819243183)) (lf 99135754527527676485877828) (lf 123709622460577)) (node (node (lf 84628054252200188107194376) (lf 3490133) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 104465954168998) (lf 7449731143) (lf 132506789388489)) (node (node (lf 6375596059) (lf 3506557) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 12617996333166656798742) (lf 62129856929839)) (node (node (lf 1324087980348203042) (lf 109963645616186) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 869298094524989600) (lf 68725718556749) (lf 16980476124))) (node (node (node (lf 10403111059) (lf 3359031) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 1663051) (lf 106993846205060452603936802)) (node (node (lf 50029859676187) (lf 3408225) (lf 50029859676187) (lf 50029859676187)) (lf 12416639129) (lf 62128917192783) (lf 130857723322570)) (node (node (lf 1318945) (lf 117657945423896) (lf 1318945) (lf 1318945)) (lf 9298023808193998979228) (lf 53332287348761) (lf 132507192058063)) (node (node (lf 10994520702001000833058) (lf 126456722931776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 139103053717661) (lf 3227907))) (node (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 837756402579759250) (lf 3457383) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834533905444192282) (lf 132506252353737) (lf 62129722662989)) (node (node (lf 864779649745649816) (lf 1835104) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115691405495) (lf 14564270233) (lf 13577312604388730732592)) (node (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (lf 954875284611965122) (lf 6376087639) (lf 3260685)))) (node (node (node (node (lf 17717329929) (lf 3424537) (lf 17717329929) (lf 17717329929)) (node (lf 1433647) (lf 128657893703776) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 53332555800609)) (node (node (lf 118209782210711) (lf 3244363) (lf 118209782210711) (lf 118209782210711)) (lf 34638441930775) (lf 15906480325) (lf 1908841)) (node (node (lf 14832378013) (lf 3473779) (lf 14832378013) (lf 14832378013)) (lf 35738221977629) (lf 1531272257522401300) (lf 139104396091565)) (node (node (lf 1315079681447600162) (lf 105565330604086) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 106115691421857) (lf 68725987057755) (lf 1900728))) (node (node (node (lf 13825851550) (lf 3244331) (lf 13825851550) (lf 13825851550)) (lf 16040452267) (lf 128106595147973) (lf 1013431976714698912)) (node (node (lf 101715094462601) (lf 3473751) (lf 101715094462601) (lf 101715094462601)) (lf 104465886920854) (lf 14966989007) (lf 1925227)) (node (node (lf 86441664369572614550798358) (lf 3408255) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138605) (lf 122610110881991) (lf 7584211023)) (node (node (lf 127005875298467) (lf 123157785346106) (lf 127005875298467) (lf 127005875298467)) (lf 5033746499) (lf 123709890977997) (lf 139104060407996))) (node (node (node (lf 29138736029715) (lf 3506487) (lf 29138736029715) (lf 29138736029715)) (lf 131954281685164) (lf 58829979607107) (lf 13134568226422340206660)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526425) (lf 62128917192777) (lf 130857655943338)) (node (node (lf 53330676293661) (lf 126454038577176) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 48933972287513) (lf 1080995317913796814)) (node (node (lf 129204361732267) (lf 116561655005256) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 9298154428528259072156) (lf 3449251))) (node (node (node (lf 954862087519248530) (lf 3522881) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339638464533) (lf 7315497035) (lf 61029808365607)) (node (node (lf 2214830107) (lf 3441003) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 1080987069898670280) (lf 68726792429645)) (node (node (lf 1335331) (lf 1966192) (lf 1335331) (lf 1335331)) (lf 106115691372703) (lf 52233044189211) (lf 132507192074449)) (node (node (lf 3288703013) (lf 138552693194836) (lf 3288703013) (lf 3288703013)) (lf 1026937276964864197) (lf 6376054815) (lf 3211535)))) (node (node (node (node (lf 630813) (lf 3244315) (lf 630813) (lf 630813)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (lf 1035941177416278210) (lf 12986944728738332016672)) (node (node (lf 963870386419851410) (lf 3391821) (lf 963870386419851410) (lf 963870386419851410)) (lf 11437260579666835947542) (lf 5436465227) (lf 62129454227529)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 14832803989) (lf 9298240007368016167084)) (node (node (lf 125906229436579) (lf 119858981978166) (lf 125906229436579) (lf 125906229436579)) (lf 106115557171377) (lf 51133398294557) (lf 15571026104))) (node (node (node (lf 3422724115) (lf 3260721) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 128107668906181) (lf 7181475939)) (node (node (lf 101715631349897) (lf 3391835) (lf 101715631349897) (lf 101715631349897)) (lf 35737953558553) (lf 16040714443) (lf 59930564976683)) (node (node (lf 14966595743) (lf 3539327) (lf 14966595743) (lf 14966595743)) (lf 139101174472861) (lf 14967038103) (lf 7449960527)) (node (node (lf 126456052375714) (lf 131953878499386) (lf 126456052375714) (lf 126456052375714)) (lf 13356277955) (lf 139103053766861) (lf 25636356158))) (node (node (node (lf 46732801155093) (lf 3359035) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 102815008792731) (lf 3375461) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399003) (lf 114912858317001) (lf 62129722712141)) (node (node (lf 106113677910173) (lf 1474612) (lf 106113677910173) (lf 106113677910173)) (lf 34638576148527) (lf 14564384969) (lf 1076488969238724782)) (node (node (lf 102816082649251) (lf 125357748158536) (lf 102816082649251) (lf 102816082649251)) (lf 11953940565911115702338) (lf 53332690034767) (lf 3383707))) (node (node (node (lf 30238650343447) (lf 3178821) (lf 30238650343447) (lf 30238650343447)) (lf 11363464594523139899412) (lf 6241755205) (lf 13208337187768711561254)) (node (node (lf 2214830101) (lf 3285391) (lf 2214830101) (lf 2214830101)) (lf 103366643761306) (lf 1745091) (lf 139104396091627)) (node (node (lf 2886000675) (lf 105565196386356) (lf 2886000675) (lf 2886000675)) (lf 864796144299327646) (lf 1558297154224209946) (lf 132507057660081)) (node (node (lf 7315365933) (lf 126458199326806) (lf 7315365933) (lf 7315365933)) (lf 56630151028807) (lf 123710025162959) (lf 3326223)))) (node (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 123710025179297)) (node (node (lf 31338296188951) (lf 3375445) (lf 31338296188951) (lf 31338296188951)) (lf 105015777091751) (lf 5302214727) (lf 16175145191)) (node (node (lf 4228128799) (lf 3391869) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 48934106488855) (lf 9298240007367613317292)) (node (node (lf 125356406571173) (lf 128655075131446) (lf 125356406571173) (lf 125356406571173)) (lf 869299194305118384) (lf 68725987057749) (lf 208915598639164))) (node (node (node (lf 10109040946669330530323) (lf 3391797) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1369129474381430828) (lf 8560226109437932765320) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 3342685) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 8781650092566125297862) (lf 13355938164155175485482)) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697964) (lf 53332287348821) (lf 110620845065368920025317422)) (node (node (lf 58827831877675) (lf 117660629778496) (lf 58827831877675) (lf 58827831877675)) (lf 1630403) (lf 123709890928797) (lf 3162371))) (node (node (node (lf 99516071190675) (lf 3277117) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 129207314768067) (lf 129757943210180)) (node (node (lf 102815008776339) (lf 3506533) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455804051498) (lf 132506252353743) (lf 59930565189677)) (node (node (lf 106113677893785) (lf 1638472) (lf 106113677893785) (lf 106113677893785)) (lf 4228341791) (lf 14564368585) (lf 13577312605488510992464)) (node (node (lf 837765199746654370) (lf 138551887888456) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 6510338135) (lf 3326217))) (node (node (node (lf 47832447049751) (lf 3211591) (lf 47832447049751) (lf 47832447049751)) (lf 101716973625493) (lf 14027432139) (lf 131407277777063)) (node (node (lf 6241361941) (lf 3408241) (lf 6241361941) (lf 6241361941)) (lf 35738222026797) (lf 1761427) (lf 130307900350669)) (node (node (lf 6644129827) (lf 119858847760436) (lf 6644129827) (lf 6644129827)) (lf 1581121) (lf 14832853147) (lf 8892402629997261095088)) (node (node (lf 15906218155) (lf 123159932829786) (lf 15906218155) (lf 15906218155)) (lf 12027664488512367419458) (lf 1008928926708973774) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c35e4c1f82a22f5c60c8612983b0bec3cf4c1b860e1e7a60ccb2d1189305e39487b2982b2a7c48e4c138ebe24ae4958c11925a23f2607c0670181303659c879e98172ce43d94c09858e02fa603c723180b18f43394c0384a209c2600c0c30ae52ffe2ad8b4097fb1034351855708852fee2ab879297f315345fbc1510c252fd602b827497e7152c5f8c4cf0c212fbe1a88b3517db0a545f5c9311097245c4254be99262239648b88e497cf24d45f2c7d30a152f8e45888cf109d2f86455892112152f7e1fc83cf17bb1484535850a97b72cbc2864bd9809603a25ebc07b0a451f5e44f807b0fae22a42914bd397a609ca5eac3cf0a152f4e596883c97a31c943d94bcf8a06039a5e6c3f1087d2c8631b86d30e4a2c843284bcb962619425e4c1af0d192f1e0d7868890df16c43d547d58faa21ba5e2c7330ce52f0e2ef87b29783167c2868b090f412efe12c82968f9f1f3c46d4bbd85820a0a5ddc4cf0ebd2ee63998674976f0f343274bb586960a5a5d9c6db0f392ec631b86dd07a2193a5d7c69f0f1d211e423892d10152eb612c878894d30fc421f85688847149421180a48f87246c3e147c58f8a0f245344a5394a6009a5d5c3f10a492ea61fc84cf14831d7c47e892d14812e9e1288296974b1afc35e846f08a12e8e02b850e8fc31f8400c4ba18ba618ba5cfc0570a192e761e7864e949b2b0c32747c18f8229325cdc3f90a412e6649387d30a192e5e02b8272972b0f3c32788dd0a1523e6013873f0fea230447c4b93837e07142b98571019203345c8c44f0896291a5c7c34d0f71222e48c888a86830ee424083ec867f0d0400d833e971b0604151828695a72e2c562870d15a52e2e3d587a90b8e2c325c4c79f123a1f5c4958a3a961f13945874ac5866e2b125c3c48b090e197a5c2c749035a1a1a5c0cb810b821c443d34b8195aa2e025c1c1630b8618b25c0c7a70f52170c5624b7f94f211825a9c41316a52df624880210b861c725bdc48d07cd2de6004841116ef1a145bac6890e9206ca5b9ca0b0aaa27d25b8c48d07d92dbe4b7895f0d2e25a25b6c7490f052dae4fa869113ed2d9e5b187110e262d9a5b4cb630e1e1c345b3ca5f00422d9619b87aa96c71e9c3d4833514bd2d864b5869312bd2d7e099813f0745297e2dc8a5e96bb0ccc1424b5b88161a12574c10f09222ba25acc78516af08a43bd4b5584120082443c905110d2d4e3a3868496a31b4432f4b4f835e0aaa5a6c3f10d192d2e1ad8b009693081c0104b4786a21ed25a2c1a10d0d2d0e3d587a90b7228fa5a0c2cd0f212cfe166878e967b06841554b3b8f362ce655c891c966f177c59ac3510f6d2cce2ef8b0116632aa429048ad922e22b2597ca6b0a412cb649688a896572a7c46b4865804e0d943f988f710c92ca626c8492964b0cec19c8b24964f0fe43394aef89362bba592c70d0041230e18e82828fef230c3e6c0270f9a1fda591c30705c12c8658987b2963f0d2456c48a1914224844634b1d8e761eca58dc2c10f252c6607282f8962f1c240104b1586661eaa589cab911ad2c465618a9a961f1c243c24b0d8e1a2ba2585c7cf10812c263e788a2960f1ca4582c6350ce52c0e1b382a89603177c3db4aff89761e0a57ec40d0d092bee3d98af99572231257bc231005d299e533892a95eb1a7c3c64af385821e42578c83f10d52bbe24e87b295db0b2c3c8483f924220fa575cab90f69236649088d895d31c3c0104811919e2042573c6ab0f192b96399867a95c7211c434c92d10d1204e48c881295c3050c1bd4adf8f6e12a43da48159236205256ec521094e1eca56dc3e500412b6616082a895af0c043cf4ad58e260082569c5c50f4d2b46490891e959f15543c64acd957220f2565c5530f212b262ab878c9487290c41e4ac7857a0aa2422c7d510892b1619a80208fa71f4c4534ac38a1e237646e890511492b0613a8abf914e2af64678842957724844504ab9925a24aa55bc58f0f3d20a648a8828956b0b143c748578fae215a559c2c50f212ac616583a6955f1a6c3c648898fa62222556c6fd0f512aae2af878c955322b448b8930954f0b2c3c74aa585820aaa551c40d0d461a22418c8f710612a86129830704e12a7e49688e0953b12340104a9b879e194a54cc6350ca12a5e2b28790952b0cbc0104a79890629e2549c211038d2a463318661091e1c2c0104a8f8cc6198424783e6951b12ec5404a8b83ba1b3a544c6370da61af2543c7410d9d2a1631b86db0d752a0e48e88eb925a23aa540c235005d29fe24281ff004129f60eb82f894f70b1c0494a79890a1e9a53bc07f00fa29ca53ac94b00ae2602426c84d11cf24144734a7383460694519ca33000529c6026850c94df05b40a247d18fa22372536c07b052d29ae53388a894d31f0c0014a678fae227a532c19b0cc92916001818d1489298e2818a618a02002a52fc5b7004129761968a3e94b70cb4195802094b31b24367820b14af12140104a5581ba28fa529c7ef14a300643e287e2949f1c8c33a4a4d8f7e000a525c45f0d9929260298059148f000c522c0190f7e24643f04a43925a211a520c8e10ce528fe3828703004128f618e82f294770d6c3da4a398dca28de188879c946b0f3c4ea4a33804e1f0c48d87ee94631fbc01347cf8f9e248a517c3b90d8d28b627e8a2b89fe002a514c1050041) (q (ReplayFast.packedGroup 6 0x73c3654d37895e12e42214d3583ba32aa699c433086e1dfa698c06906620a12697c07b0a4d34b64cf86db133534ae1f286649a5308bc11981869a4f06b43464d2583ba33cc3644d2399e61b1a690c02d096a1b3c46881de9a3f1a843424d1d927e2f0449e4d1b8a922f5a68cc4b908352ee631e8bb89a1b328c6864d17869a0d6c4c74ca38f6e2f046514d15978226845e8899e9a271c8c35d4d1197c2343e36d864e9a1b269459a898c97bf18dc32749199232288c36d8a1897830d6c3db4b07897a1d54300c0290c0917fe300802b0bfd24b60a080929243050404b491b92b20adc49c49198daa1b9450b49179416163c5004915849a0814489c1f90d91242e002890a92231b1c468871e919f060c467490f92760b1c4b9490d93360b1c4a6490b80c624261438285040e067247bc55f11e71a8c3c948d58abe234e354879291a31b1c0ff86ce919f07ec0cd48c18a7e2f0245dc54117bd219e3488b068033219c00c400390ce000a3efc8670fbd200e4338802804f230401348939182224a3f3c8f70fcd1f2e47b87ca8f9323dc3e4489191ee224241bc8f7106d1fee48a87fa8fe724543f947c7922a1f1a42ac91510a9208e48a8822900f245440347ff922a1ffa3eec9150fb922de48d88f2911b246c446482d923620b2431c91910c520ae48c882a904f2464413483b922e20ea45ac921121511f6490847c876b24841da48b1924222da42cc92110b120e6496883890e324b445a403f90e200fa42ec87110b91fd646787f4825f233c09747eb919e1faa44bc8cf117521d646788b08f13244c3c4487392221e2241dc90d0f1120e648487889037243c3c4464791aa191a3fdc8d10c8d1fe6469864688fb225c23e43b590e60ed23fac8750769098e41d82628fe720e4131412f903604ba01fc7fb007d1fae3fc803e804f1fd401347e78fe6009a00cc7eb00311f963f280188f971f9c00c40038f96000a3e4c7c900051f1e3e38002989b1a446264d0b8c6e31c2632c63518c92e563498b94988f1a546234ae58c7a2b92654c69119510b0e1618c8297f71aa45fd48c38596230a549c1e91525319e2408c6697570a6c0d08bab0d151efe31a863f0c82000c0c887bf12322082684c15105720e12683c1150ba2341600f83469a070c8c574cae9074d34063be84b10f0933fe20f875e99fb11743a586c6920b2f5c4a248f1920a23c2420c9171081339e2f389e291db24844764cd782060e823f7c5df19ad1f8e6748737004e1fbc48d87e319ce1b8c370801899f71bfc36384810cbd33e608482f299ef04f41794cf589ca18ba574c7a915d21eaa679c6f90df60082678c1d505e133be20984be8fdb1fb40134ced83fe0782602c3f9180933ae240866499d3169418c879e99cf1e743cd8319062e168c00c421f8442087c14a4ce586c6338e2f287b699c3060c17847e9803223043f44cdf8bce148266ec6d50f39336e2c789e299b3189c3c24c138efa122c3c14903899e304c5e148cb920624144654cd784a201ec15a829917c6149a66acbd119a72ce46104cd182c60e8a667c63513cd1f0e3e1800290f3245443c4ccd842a084c14a4ccb86461ea2664c043020a01ba663c18505e1331639083f10d09330e49587609983163c3cd4cbf80f6251265ecaa917ad247e490891f0f3932ee0fd82f09973068c3208674996f1ccc3d94cb583ba0bc2659c15d01c60512608c3c3098210f2470cc1111c132c63b0879d195f2b4447f4cad87c2197a655c2f905e2041c52c4b178dfa1b2238bc70b162d1c5638a801f0e2d21f648c887c995318d43948674994f09641ad82e0994b28ec3da8ca3869a263a454c1af055d0dde00e801b0e310dd61bb802906e921a615b815117ae0e1443488a89943248c46485a50f3e03e43094c9f86c632762f787b69937304c51d4c9980f615242924c978f0e31243da4bd985e20bdc1b98bd8992b105425684bb0efd324e1b98a8c9923171c2e28020991f17042e18020991b007400f833c9917050c1bc4c89899e1c8c34a86d50ebd321e29f850a990b0a1c141811100d5320e1b78087055132064da8301139131fe24584e8972b18d45ca490b92161e2263ec6a512d1316e62d8c7b879e257a63cc9a9134e26bc63bc54b17a931d62ab8ae68ccf1a943334c7384a609444c64c71879e31be3c4864f0fa2243a636c4890f0131ae02b893898d316241e0846297c318d431b8a1c975b2eb45f08bd68fdb24643f64c678772118a632c6731656193a631c111161931863c48be10a41317e01380810fe623dc4044c5d84a609c262dc50b11ba194a62cc25114d9315e36d879a98ab1b941e78c538f362c2428548a3922e228a628c54717ed236e48b88da901f245c4074c49989224ca625c35104a230d41598c4a989f1a943c94c4d8dca2c1c60a879a910b245c4424c4b9246212c14b485190e22142624c8e70ce5311e31a86e5173931163728c37924230da621c5210ce6310647388ae987f1a445838be90f6d2fc62a28bf0987b2fa43d94c3b8e421ed261cc69b0d0d30de48f879a986b0c443cf4c33920a240a55ec4cf084d229e4538abd04e530c61a687b4985f1ca41fc8c2d96621eca615c07b056e2f5c1a88be3052d30a600280090a09309e31b8650984b0a5c53b82948fe31fc40134c2395f2184a466c8cf1199308636a879a9507) (ReplayFast.packedGroup 6 0x14fc2c68dad126224bc49a88a3115a22c4466850d0a16148429185710ae6184430980330752112c064841f01360f5402d880310f536b63db8bc1069a25cc55a89769ae7366469e82531ae614f46d88d791b5a14fc5078da1141936b64f48da113d535ce1298d991a7a25946b989e5141e3684506878f056236b449888a31082212c456883b0a42148c321864507e21a240d08db91296015c03a850d04e61f042cb859306061f826dcc2b1058e0b3c6d9c9991a2e34e26d6c7b717820d344cc8ab5138535ce1298d991a7a35cc6d0896c9b331bf43d387a90cbe12346c1c1150b9535ce3248d3d05a636e420e8d731af2159c6c188ab10ea2aec49a87b717820d346d68ab51a3a36cc4c94d838c9235cc3c782b104a6148429183f11b2a1a2439082330f6624c449b88a3108220ec3ea83b11b3206cc1468ab51b5a0d3417e838518ba09cc684814b02ea00cc6c14dad928236cc4de4d99846600240b781811b3219843e186fd0e0e21fc3a98495080135ce6d68d73166136e61698db910ea24d43c6878f0ad20b3c1638d0c9b73192429083f11ae63654344878d0f1e08cc2b482c71b6f06cc6dac00903022a3a6b9c25313d216346b98dad8f6e2f041a6899d156a271a6a0c6a50d5236c46a0897b130225fc6d6898912f216342908c1917e136c66d889e50a8227526d8c53f0a8a273a6a0c6a90d361a946a089d3140e30bc5014d5d95521eca6a0c6a90d361a946a08a11141a30bc4ea4d4184a61aa435286491aba35046d885209a8322ac43a8abb126a1edc3d9834d0e5235044f68db380ae16342864db187f2273c4ee858d0e521ecc6b9c931126a228c41d88cd1ae5350643a8b2d126a23143db87b306be0d743948d4113d9357634d86a513d2365c50f858d17e6232446388a3115a22c4286850b0ae615c402b8053019635723fecad30ffa25c26d7c58b0f4d1ff63fe89569b5b1a6c354898507f225e26d5c3f918851ff63fe89669afb1a9433047fd9a7a1ff46be89629b5336344ca4d7d8a7a15142a38d7d13a6369e354878c9afb094c2838d7d12ba0d3417e8b01126224bc49b8841107621643ea82df05c205fc06480cd1b4e36a43cb82b1070609cc10881e900ba2004418863d039136a6354895e9afb35f46d08da78f1a365e34d86a913b135f66cb8d7d0d52369616787968ffb34f44b187fd12c9368e1ad82968ffb094c2838da312ba0d3417e8b01126224bc49b8841115a20ec42c87d50a42148c16f82e11a120ec40bf80cb019203343e087c90ffa202402e8081056609ca6d1cd7712da36844b5869b0f1e35fc162893912b232f45e04da18c7a1ccc45a8d9f925e1eca6cec4bb0829366e5eb89a09b3300c403e8075001606bc49e4d979aee276a6cac69b0d09364e383865e98f312b42744ad392d20b4c5698c789b230d7c1ae8a5295a734f44b18ad312c9363e12c8d589b1b1e4416282c712812b4e56989669b1715846c4c2c70f212b4e56989569b0f01c41544d85819a291a569c25312e2361445a892f0f6e0d344ae8d7712da2b4c5e8896e9b0b094c28386390c7618dc4b68d7712ba0d3417e8b01126224bc49b884110b21f541708d090192033449c87c10ac21ff43c8805d056209ca6c1c7c31b0320140404d7f8ac235ba6becd7712a135ee11c8147074935e6351878c9aef35942e385c51a9328fc56287a898f335241a48c789aeb23342908d739ac218426b1c3d5000621ea6b0c3b1093214342858053083e11c46b04c799ac631e26b5c253116931e669e89af135226c44ba89ad1356163429f87b71ad624c455d88b1115a31e4643850d0ae615c420e83c900b2014c6b34d6392c234f46b189629adf0b3c3c84d6392ca35bc50589830b1a14fc12987b7126224bc49a88a3115a20ec45888cd0a16143429083b10ae21844235841f00a6358a6b7cd6f1ae314fc4b34d6f92ae1edc1298931125e228c456883b116214844b3858d0ae2127c6a64d499a7a35244d789a9136225d44d689ab0b1a14fc6b58abb116231e4285850d0ae615c420e83c900b2014c6b38875165a24d446287b70f66184c08f84a3044235b669f80ce9acf14842918d67024622d406782550f8e205a6b5c9a9135e14fc4d6858d1156231c49785210a46184430987b70f66126408e82210f9a1f9c440889d103235b42b988b9114631e42858d6b083a0f4439484d29adb047401c80ef019d35ae4d489ad135e163463c850b083a0f242004d69858e1e3a6a4cd4912ad359e31a863b1a9d35266a489609acb1e9c3d58337147d35266a489689ac7127c6b0c3d510ee21f43e08641080135762908523093e107c30888c515721edc5e0835d18bd201e40387f09a93094c69e896512ce258c2c6853f1aba2aec45a850b0c6a0f3c326896b12be35243518d5f85621e3a6aec96712c614fc455892f0a461edc5e08071069a25644ae82c50551356e5e08d59916a24ba6abc48d0f4d355636887a69a9b18ec31c86350a1614341e780531a99354e0a98d518f96207a6a7c49f1a9b10046a5c003110135261298abb107e22d413a8c5d0c7218ec02c805306061f043f08d478b3a0f442854d458c6a22d26a1c9e513c617544f04d418b1a18443098aef0fce207c0a980ef01ee15cc28688a3117134fe40a8a309a7b34ec4ff85e713e534ee2ec85df13e134e612c8294839f))) (q (ReplayFast.packedGroup 6 0x30cc55c88cd12b20f1c3b2853d0a9a36323b2cb430fda214c6e882ba878f0d344ae835b12b20b141ae835f04a63174182827300a6015c49c83c70a7a36321e3cab90eca062c0c683c68ecb1d942ef86110a42358441c4765869236a46fe855b0ace1a3c2248d4113a21a943d889fb099e1d946bd86189b530c0c6d44dfd956a0c0c4ca43c7878e2d0e2f18b42878f1fb41e38a30802b00544ab4dfb8c6e261a6fcc9890e5226126fbc9870e4a26226fac7ab0f521c4c52f46a18d422bf21e3c7e1078e1f0a6f9c88d146137c631d86390f8537be2ef8522802b00544b34ded8e66283a6f5ca110e4a283a00ac01512e1375e6eb8dd09bd30f0c3314ddd830a077a065c36d005d00566ee80150195009617e80249bc7159c6d34dd58ab636226e7c413005d357e1e7850e878f0f1c2854807852e087c403808296872bbc3084b21918e2fca578c3cf0ca92a8e2ab8d7890ab1ca44e34837938a37243528729139520c650c8725142d208e4e4872513951ff631b89f88f2f0b3c162893c88fb16e45b24449929a27d4181c2cf0ff909be2b38d7884db1a943c7421b8c8620ea00ac0150bbe031627d8962804b015c6848af104e500561298015018a25741a682fd0f6e24c44978937115a21643ea82e105be342410d8939004a0ac43cb87910a7a156c4b1883b0a42148c0bf84a707623752012c9370faa24bc42c893110820bf41a6856b18ba09bc2248024818b2da44b787251b9d005612987b3126224bc42088ad10b200541af80c503ce0c0c2248a5f05be31740df879712da35944ae40c588fa0ac4062868f0f1d03163d98931115a24bc42c801506be11f43cb895d16d225bc5b38969004624cc619884b1082094c6ef826d05c20b7c06281231bc61f843f28277164220ac42a805703920aec0bb829c84db0bec13687ab0f522c842dc8a3f12d91e5e158825305fa0ae4170893902461e4429e855b0a46258a23ec01506be1ecc49b87d51262212c129826f12ba2d9c5b4896912de11f45b786910d1e25ac55a8d7912b2155c14b807f12c511f65b4896f16ce25a43d9893110820c144998c3304a6378c62e8b2105f62d0c4b6426f85fa052c1c240158f6624cc619892f10b224c442082530ad609bc00a81e70606297c3d3844918ba09dc158805300ae24e441181bf08fa25b434786fd0dee1e5c2b38b6e90470b9416f80d106b60d3440b8855057511f636881e9037e1d844b686f712dd11261818253031a07ac4b482df16ce0d344ae426f8f6609bc3478d5f0d1e24c442582530ad600944ae8b6716d22ad44b4896f16de2564348835b052e0a544b581a11af22a8c2b3824192c6084603d8938804b24c44208305126e1f54497885904a60d3417e821107060b8416f8c5d04e6009401a817301a2205c40c88230f8e20dc3e58191079209042ce84490dce133423e426f8f6624c44518831056209bc2d080591bcf1e4429e850c9b0314f43c8426f90621ecc2b5826f1b0225745b38b6912d225bc5908dcf9a9225b26c0c2b1126a2334497885912622104129834d05fa0ae41708277127200d40688791103214f42b387cb1b9e257a137c83105621ecc4998c33125e216449888ad1146094c137826d1bc625741a682b905660b8449c87910a7a156c4b1850d0a46375c01c8d8090631ecc4988841060a20c462e82fb05fa1eac3d4895d0b7228fc5868b6712da25bc5908968860b094c1828de580b209ca418c933186624bc42c89311082236c129856b1bc625741a682fd042209cc17082df004a014c0b980d1102e206441188310f9606445d881c89bc7228c5b38b6912d225bc0c58ddf0fca20ec31c86370c9a1f1c4b680531aca162c2884211926e1f54497885912622104129834d05fa0b8416f8273070600d406882111a7d1afe35e846f0d7d378634c86609bbf1b9c266875e9bbb032c6edc4f512c135266b285b70b7235226ecca3f0f51032e4ab80cb12cd36f63a086848ffb156c3c840cb9b7a032c3fe4dd78b4216745284dd5946200e43e14dd3879e228c2854ac180ae2b046e84dcf8b3a13226e5cbf312a537264e2869b138d35ce26785510c21032e4b889650bb225842c682531b9225b46e5895d1b9e227c4388ab9107215cc2b887b70f66033406583b306ba1c842518d730fe225a431d87c69b9f373c3c882cf127237462a68b9e9b9f14f42ad8c6b0a1937365f9895e9b971764129851b069a0bf43db8931125e24dc425883b10b222c43ea82e105be15c468480cd019605fc1d989390f86156c402879101060ac4163829712b137261298da112d63724498892f107621644588dc30c8a2e4c2b9857101920334065844b089a1f1c3f287f106060d7416f4dc997a21edc5e0896f069a256434f8ab512b9371e3d487ab0b8e28fa6e2c5530f191086210841f0c21370e32188b4899313243084dc18cc6197c104819a9b7f02241544dbd89e61ff25bfc6fd16fe32443d34dbb93760b144c84db99446133c4ed4b7f8e261ea410381fd0cca1b2436683df096e2dfa569c88b0fc1200e34d86a51b2e133c50f47fd95a61ff440189709aeb14fc4988935114622b46ba883a9b5b22842854d99919a18426b9c6fd0d8e1e9c3d48a791b05200e40189629a831a9434d86a913f627dc4e88afb8e522bec5f948038c9234f46a08d991ae6261c4bd898112fe) (q (ReplayFast.packedGroup 6 0xc1c3ce86d10dca25a4364869b1c410d76283830704a624c4497884115a2216460d879d1c920b7c17085950b4e16a436886e50daa06ec4b287cb0fd225a4720896c82ab179c4b1409d860e094c3048961013a39ac4978e5d0f6a2b7c392815512462474420885705be0b840938027106607247388aa0839305cc0f581c882ab15bc050c4f512c902764b0830704a61edc498892f108222b4568885918361e7472482df05c203d437586e50b561f2c3f487e5019a2004412883b02fe06443e38aa104ee0ec40aa84f3013a0284293896282eb25bc183825306b60d344ac895d156614f42b2855d0aaa158c49c896112c6257c02b81750f6217b45cb8923124a228c4208c33173e143c13b8b830dda07bc65884250ec505d602b835d06be0c1c1298e3b04ee30b43f88027172e248c45188ad1cce20ec287852102ea0f3c1d683f90ff130b639783f518592bae575891c9cd70c1c1298ad110b2306c3ce8e490ade0b8437587fb81ea16aa0e0c30704a6306c3ce8e490b52169c37286d50f961f94528881914623974498892f115a20ec42c82df05c2070406888bd000214941fc87fa8adf17ac2f4830704a6306c724856f0b32166c1708a5110ba28c449b8e5c972f306c7248b838b52169c6c84b81923a21c42b8482d90ba24a20aac0cd01920172041c253002a0b4c4b8896f02aa174c041853d0aca15742aa8563127225844b1895f00ae179c4b285b11cda2d9c6b2896912da0f3c31b850f103b1f4c43940838ba6094c30482d3103a2574735834d05fa39c44b285e90bd6179c4b184f312c2020c41e883f10ae2ae441c886b05be39743da817f070628c4392823d1059020e4b182fd069a094c139830500ae014c49c8dd512b22e044258807052e1ed4041893710121f543f3823b07052e061a6886d12620e1472e881e903b094c72c8ab312da2564392835b0f6a24c472c896d0ba62e0c5c089690c6e20ea0aac96f04a639bc4ae834d05fa1edc498884102aa15942ae893912c21efe15c8b9682ab39c44b78e6f12ba0bf41a682530f6e24bc42c82e105be24dc3ea8931108218241398c5d070a0e0c02680f1006a05cc0f58147023608ec739896100ae20ec49c81550f7e362440e8959104e06a45f74e738b7a1464319862d095e121c3c6843509d539be1298e5912da2f4449888ad1cde14f42b285551272258c6d08bd7107625ac4ac86371ce62ad2737ce5912da2f444988253156625641ad8e6f12c62b3c6d0883b12d618dc739c69b12d139be55989591cb225b45e88931109639bc14b8e7185621e42737cab312b201ec6b789389cdb16c43d387ab191a082c19e8107021a162431784ab09d539ae2d8862d0f4e1eac08687f784160cf22f8c7f70be139a63168633095e13aa733c21b115a148c41d80751ccb19143e34e638f662f443948a1c9cc3158c6d34b659702170c5b24e599aca170c72c4e5f85aa1ed272ec35d0e621ed256ac71115a9396e31b88389cb335946ec8e57866a323a72ac7250f69394e31e88b4913b006444e4e518aee15c406680c90b26291a727c45909d5393634f87928b4b1694185879e87af0f5c43c87e49c97232465084c90fc1392618486ed0f39391e45688a30a46026c2864e458dd21d82721ce210d91027e1a6809e8fbb1f743f248839106109a40fc81f02a9390640c883314961b3422c8e35031209dc02980d11076008c35ac17f0d6938fe42082729c7b159c4694e3b860e20f44228ab912521ecc60d879d0e5e169c2d486ed1b2138e656888489c6f133c4af4e358cc2199435483e696172c2c60d4e33961609ca718c53d0f25312627984f51a790fde39d83f718922c72441cb2d110538be34d8792804b0ae40124c3f87e230fa716c4cf0e521d7a715c6a315f923ce2b388f2981302242ad8c089c530d343db4e278dea197a712c6651c47233c3664e21919e198270fc5911c3d04763098611023a054c2668d509a130d3417e8d088daf132c36b875e9c3f03242b94b4d83422d3270ec153103f1f9c40f4e1b83621a3270cc4470d8d385e0d582a69c2b1a7457e4e138dfa1eba708c47b14a120b641681c8804b094c0124e0f83761b2200ac01512ad3836184879d03da0b7a705c35f06ba28c26d1c2591b4538161a680c490a71edc1ae835f0f3e1e6c3088b43061211d452942bb88fe13a2062c301013f05441c24015818a005470282b112ce25942c785d91c12306c1af835b06ba0d34491891d124e256445188ad10e22ae446682bb12c2362c49c87910a7a154c3098963013e148a15dc5d90f6637442b884a30fda214c15d4cdb8b3e336a702c0c504a60054183896712ca163c2ec8e0918360d7c1ad835d069a248c48e892712b2257442088ad10e22ae44668c5d04e61ecc1628e0512c2362c3c889390a7a154c30989630136148a702c053107615c40ba8e049c13163c2ec8c1b1c0f2ce43db4e0589460ecc51948bd824600e406845ab8b561f2c45e40c5818a376a701c5610f21380649388cd0c2513262d184c89bff1f3c3ce4dfd8d4a2ad26d4c5530ac2251a35ac6b50391363601c8522878f047c30940c5802a0f1c4b3859f1836247455c8b01018935ee029850c878f00541e389669a83239c40d4add8bda2b723b2c5ed16622c721e3c34d06ba0d6c1af83070b3e306c4918925123a249c4518841115a) (ReplayFast.packedGroup 6 0x1edc2518125006a03c411087e70fe228c440c87c71be2033c12f88b49eaf218c2e18c8f161a35b619587a8976f15dc2b8812501ea35b2431c7ab0f4e0cb458644c9947e0cec3d544c38dde2eda0abc4c30742055c01044c384920e7a1b2c307062e0d9443187e081f313243088613098603e45294f558f6a2b7c08f821714613d4e3438685080e06bc0054f519dde096c3e34f4f803223d43794f4d80c601a40744f4b8a7e01647a288a10a192246229889110313d26024892c9d8709447614f4784a20acc14a44cd899a16747914f45829e16843094f43854e0aac09f80929ceb111473a84409e8301140364f3f850e01146424dd7847a294a1d4c3a90a411f6e02b8151061a029c6eb87db001d3cf608a810905e93cee2f387b29e7312042304f378672324279ac6e515313cce0fd81de9e6308041264f2f8666043c3d54f2d82160e8a795c10f02d13ca608480e89e4f06741444f258bde0d543dd4f238bbe18421e6c3d107920f32790c1670c5d3c7e29284a50a452e862918ba101453c760c5825504e93c6e03d80a29e331aac78bc5630f193c562b18d7896172c2c5504f138e9a3ad2788c13901253c3e2f38bd08ed71dac317430d861a063413c4f0d80e20aba785c5ed16393b7676e81b49e1308941d24edd84663b7259ec07116793c1e2f385229e0b054405144d595de1352781c7210d913c062cf8dd09dff0d545294efd8bce1eda77dc5d50a453be62cf850a9def158c2204121897a1b1a08fc11f02421eda77ac02901253bce11881b49de32b44435421d843a3bc20b8c17902e209c2778c21307053bbe12e88b49ddb00cc5234eeb878a291a5d0c14717412eae42588ad17553ba62c586289dcf150c5eb4ee58b2a1e7a771c5950a1907be186827103de0e0a01fc053007d3b862cf8c1a8fbb076c17c400d8fba003276fc4a50ce53b7611586c89db708d41bd4e078b2a179c7038c349db30c441c1434f84a20acc1a7807f052d37961878de487eb17b41fa85209daf04cc04b4ed587921f1a769c22f05f1108e2a180571c7609cc41e8843165a204421148a780ae150c4538b9e9da30b443c847d78a862e7c2f387d69d9f1aac3ca4ecd9c661e72765c72515110d8e0d9868c82570d8c14b812b0f6d3b261b1807780ee0a5a763c5d90f6e15cc1a48ec581860bca761c63518c13b062d3879a9d7f290c139435d8aca0d7275ec2190fd93aee1d58450952f0b3c54b43c78bc20f1a42fc7cb10be0c6a671c22904990d7e1af8ce29d7311c4239850a81ef3ae41c280fb01ee143275cc10101fa1432616c5ed18593ade2ea8bf09d6b076c3644eb386a20a52758cad10f363abe55d88b50c96142a756c13d05e93aae2aa8aec9d5318e431d87c09d4f1ca46584ea590e63a8e43a8c989d430fe46034bd38a86015c5e98bd69d3f150c6154e9d9a3210f274dc0c1017a04cc0b54e99973630645f94e978a7e3a560a88b9f1d2722843094e918d461052747cc37118d3a361e883c9148d3a2e41c891c9d1314fc5eb8a6b1ba13a1e0a386129d0b18f46214e838bbe3432740c6f106261e8a613c18d184d39fe38086ff004139f603382849cf7007400d871c9cf3149433bcc410ced39de35584449ceb0efc256841a9ce70fec1fe8a329ce30ce419d8020953b1ea43d3833906762a72737c7a90f4e198408a8b489cd70cac1968e6a9cdb21443c44e6b99220084733c48f0f4d39062a18ba29c77150c02b88a70a1d38861db841a99ff139c3194c4d8e421df25cbc2f303fa0be20bbc21902ee071a5c1c2f305ee08b46764abf91b223fa41ac5bd0f4e1eac10588350042122c31486330732291609b8166906b04340888e7287a711ac1e947f989060082305c63b0997095441d43cd8316291211fc3170de21e7210ac63b04aa22d2096c6e50c6a1a44394823f0f6a1ecc0968215079a19cc6328c4d11c6239423b88d915a2240454c879d0ebe04040fa87e115de1fb21e6c729047e1ed410a87b30d2218d437283cd120223fc46d8ad11532193c3cd879d08ee04040fa84ca883f0b0415343cd8e5208fc3d984a5079a1ed410a812d0d2218d4372875f0fda1f3444c8881083e193c3e889250f3611cc30584d0883f12941d4847107fe177c268423f8e521a4431a86e5126224bc49988db11ca2b446198a990c9e32a43cd879d0ec207d40b884770426040452887e9106a209411f8a37031d0f3639486910c6a1b941e687b3126224cc46d8c3319fe193a1e6c41f0e521a4431a86e5120223fc47e88db15a22ae454c864f0f361e743da81f5079a040410a84cb94a21fe220fc7290d2218d4372875f0ec2132c20f864f11ae1f4455c89250f6a1e6c3ce82150ff204040f88a50842b1ca434886e5043a085465488e10ec1293e183859504e62afc28647f9894a04b45184299852e087414c456f809e095c13943b18c7a293a1aec165018107263a086868383157455941758bce27d2093c2490745027612487808107094c00a8083060e25bc0ba809d0a7a049c1ae85650aaa158c3db8e5d0f6a2b7c49c896312be17bc2f3872500ae009c0e0883312462474420885704ee072416f41278aba258204ec30704a602741ae87b71cba1ed456f87210e4a1ca44b6896b0762248c48e884110ae0b7c1708127004e28c441981c9154209dc1588053107637c471789688763)))) (q (q (ReplayFast.packedGroup 6 0xbcc0ea80dd004142d62ea8b9aa167043473e4f9f8c6e3e7a858c10701d142be73887a904120a22856c6db1f2542ae1a889ca980f18b4318848909d52136603884d052d42a627f8090859301941648284a14f167c62b505f8d46417a852c32d06560bac0108a5f08b21622657ccaf0ebd33de0a18cf6a1470d441ad89cd118626e2850c233036516ee2dd85bf0041427e0028aa505820104484509d8a8a2e6a84dc7bb17d23f727f1c7291fc632a284cc3510f75077e36686c7045e077a84bc0950289391611e8e44a12b0b2c142509385820a12848c5b70b7239c46ec44c989921e9a785c9311192177c5e1859f19ca3c2c39e861119421e7c3cd8a311d7207dc528508f91ce24cc3948bc2a11b177c617508b87f215247508c419882149a844c4b3077a1182843c0070125421636a8986a1071a6434350818b2a1e6a83fc0dd05ed41f63998986904f209c410507b84920e9a83cc6d109821dea83bc1ad005d3e762cf85df117614fc498892f126a228c4568ad1119a142c28685210f361e7c79183d101fa0ff43788f9c9d1f1e0c3be84c10da23a3c30842bb89560aea83ac35b04b20a72839c54118a941c62758628a0df302c3cd506d8f362ce459a506b825a2622834d0470ef9419e310816320cb33cc3c050639c8e184a830c6d117293e467c88978a0bf10ec21f8567002141766188b39095140fe1e7903ea0b706c43435059916a24bc3de50579816315a82ac4471509414e2f9802ea0a312a4827cb391c51413655c88710f6e1ecc2b88221094623e2825c2c5054d41267488686a08f07e4125504580f639e2687c6371a1d410e22e845f082939de35584e70ac63b3c31482cf002239dc22183b716e141061e783f9207f1a4c632503d8a822e5281dc97504b225ca81cc53f0baa18425dac2b317693a2e745879aa06f0acc4ac503580361742819c9b70dca26c2818c2b70696031255ec697079e152c55e502f8d261a444ee502d879e2582623c98912f626146238978a05726a402b893ea05340a44f450278c6a409a814c985141a3c044a750278ce64096348896e99b7336c4f2859513fd408e4428426a04312ac23f84ec9e0b35046034e958a9a3a525d0c05705723c12441c2f9030a06d2427c53f18c21e241fe83fb10a23092423c53f0d220fe41e784cf11062e6a051c2b30a7e094403d805702a229b442380a29023094403d80570a860ad45368849109e2aec40888750a1a162c5d04ebf9d7e29b280fc4410886121c1f6501d8da21b1c48c501b846600ba7d4c087005d0d9618883649f271a4c7c94e8386fe3a0a79ac2650029344615b8fa897a709445e94c598d5e3442613c2b518b11d463488f348e9f1b7c61345cd8e9e00b43a845c98b9200742e64d679b1a359a7a8c7871ea10d9618c83649f2718d47c94abf8d2e2afa434c54710d13e4634b8f90949f094c5274e478a86391a041c26501053e9e3918fa697a70ad45e94f798c6e3de26a7c3af1a9d348625e8d20978b18f45e24ea18d2a3a827aec6371eb91ad639987b487a70eac1e941ed83da1ad26eec22b1bb93f362598fcc9e67060c799501998aa26425adcb5b005d3c460238f10a02f27bc6f789fca02b0b1c71e501386461eaa808c2fb009a0a12807c59f190d403600281971909402e2ec861298070acc60150098bb2163c308500783021a22802c5df17a1400e5548b00a00306047794fff990a3e8c0028ef29ffb001c0734ffb8d4a2a9a7fcc057056a09ca7fbc5e316393fd6183879c9fe70d447a34ff1830606727f7c3290f5d3fb60ee86c89fd72aec2854bbf86962efa7f4c005030232127c8c3cf0b3e3e427f3c00908290fa628c84f707d13f96559830301213f8e5f487ba9fc330343da4fdf8b3e1e6a61bc5df0b3e30dc2904fdd8c6a19d27edc19f030d37be29f8dee9fb31b6c31b8bb30ca20bec0c482829faf06040ce4fd592623f4e45685229fa3163c59d8fcf8bb22cd27e6c3bd082d3f2e37b87a69f9322b44988b369f8f177c2a38a6d17c634ba7e2c5e717353f0e1fc852482531edc0948522986f30dc4554fc1862a3efe2d4879e8797169c1e5850a9f7b0b1c3c94dd78476375a7ddc69b0f1d3ee60388ad89f6f0dec0c282f89f6b0adc02b831104a23afc7d44fb380ae09e27d8c0790bde148a56ecb2d15722b727d7c19705113eb61e1865e9f5724c449788a315a2142c5a8c79b07862d42254c3010f39126e24d84a90ebd3ea61a88a6c9f4f1a5431e8f5e9f4b2ae43db4fa3850e01046424fa181ca0bda7cfc6db0ca13e7644e84d29f231b947c84c538daa314a7cdc8e712662f0a7ccc15118453d7634b8f5c9f2f32242cf88ff1f2b2b446104abf899e0f3c3af8abf0c9d3e4e1e78f918c9e3e3e3e889250f353e3645a8f8b909229b27c4cd591df93e1e66381b284c71f241314f8583421a227c1c0c1017e010404b4f81888638842224f7f86ce3dfc0828a3c9eff0af41424f7d860226327bdc32905e13de636986ba9de70aac77982a89eef001c0354f7583ba1b327b6c287050604447b64f7385063dc6192832700413dbe14382830cc2198c088848f1edb082c0104f6b8f361e7c375830b0fc13da616680109ecf15a47b2c011087d3d8e165879712e63d862a18b9e9ebf15246d54f5d8da62e727adc491022a00827acc10301d137c645885710ae6) (q (ReplayFast.packedGroup 6 0x25a43db893111b6193c48c914b944a1b4c51351219eea0d2434791210b12038c177802f15ee08d40c38d2703121aac329d13512d2194c8ad88d7144a452c510515b8ca6235c55c896b025a1ad4511515780fe456c3549156a2cb1edc3da8fe30e5240a28b1c235045a1b228abc07f22b610dc00483ed0682455c00f819f15da2bcc1ba51618ca6235c8afcab91cc5457612c8958a2b700241f583e70cb612048abd15722b3050c09d8588a2af00bc57b822d030d45568aa80151371455600a9153936226cc09689b6a2a30414073508f930a25f44c08989211e451a8a5cab90d6901fe27a807e991300544ad4b2384a62c8a470cea111c232228a3c98512fa261c750897880ff00248a3865b00fe115471a5149817a02fc085806e9f4f18f433a480393d618f44f445fb93da26245d1895280ff451c32d807f005a00ac004800507860df41bc914b1c6a0b1400e801f01ce16242e985fb0be612f436381e3030e068415287a7003a1aa400986a5000a0d24347913322920a0c0378fa7017a02e429e81470f6e24d446680151006269c61789aa9f4f00544d389ab136626d47d3893ea2930d2488491491db214f402687b71262228c28789eb187a27a28a7c21d229b0af4141514b8cb600b40048cfd0d3a06bc1f38187003e078a8a4d109071e02fc806514780fe00b4015800907d610dc1be8ab306f144a689489e680ff13d403f514591b6239489f9143942e27d450a89d722830fe45e2513f98b225b289eca170e66285203fc07f00121aac35283ea80ff13d403f511f93be447c513512b93fa177c509511da25627d2814ca0d0bbe27da7f1c9fb0bbe284203fc00907863f8c354865b07ce447400e801f090217ec2f98f750f4e01fa490c3f913f101fe2e986a900261a6c01680050d1e40a4490853d0f160ba403f89df223f27f45128a131442423c75042e99d0a27ea03fc6a900261a6c24a800506921a3c892913d030e0ba4141806f0f6e24c44998935115a239461988cd0a46148403882ab0172447c0a3807f00fa200c1fc83fb14e62ee44ed48038d36283440186169d0b287c51191370e663a1289ec69b0d520d2434781a122661edc4988935115a2334290913d07f230f44ed513d8d3628344f48d970b3e2fc2899ca1f187a288a814c00500d644cc144902913be289c4fe8a2514423e9c4aa5029a24e0d2489287b71262228c4568521205244ee1fc895ea26f287c1fc89dca2670ba40c381b906ce0a7c7ff83469fc700241a483c30d1e0fb41a083eb003e121c7ba842f0d4644bc2e985fb0be644d48998b131fde1ebc0cf82e9030e068489b8fe32273285c61e8a149fc73f8c4b55137943e288c50c873321352c4e51389fd144a286c50986d30c9e2c4c8025133a26a174c899513597c2285c31e8a14924300b40158d8906f6248446182cf00de02f2899c91906921edc498913191b6193c4b4512f9eea173425f511d89f6196c00483e7223a12047ba85890b9a0bbc33f8186a25b2c4c327512b8bbe282a894c59f1415449e8939129128a151c4f251298a7e150c4a5512793e627842a68946a24b27cc4f089fb13f2448e2cf8c52a243162417587aea23f26444d0899f133a32244cc511d8cb600241f38481090e162425f82ef08321a040c3511b946e1e6c4de859f138544661968020a22f121c1f3511589221b1a691c02108b2348a889c6c90df233cc83fcf7120fd444609f813905f1443e118837aa21b1b4c31b8c6ea21728842ca8a0291130fe4213888910e5442600e801f06890d6600980c086af0d5c1ac8a309e0b18f4782510786da0e926c2c3390e1e1ea20a7c59518a500360a78151001903260648d84a20b08c40d95103827a0be467b81fd03c120b641682e0a20316346e84a4f80ae269452789cca1ff0dc41b9802ea1fb406c34450fb8c6617dc27550f986ce0bca87bc4eb0c6543d61138780950312f40a18a8081970dbc06550f38e9a1d2c01750f18f061dec102824a956f04340b347d98fb2003a435c301018a21ac5688ab6a1df004422150ed990a01ac7aac01b03393bb625684149db3065c1434e11802602fa54ac2250499209e24888270746043c01081ff05e1209e248820519f20082337c5950ae908761988a9483530c4410e827103de06a4413819083e70d44337863f1dd903ee188886d124624c476c8385146e30d40f98f5501f63842875c84b107618fc61248d18d9e23446ee50e98a06002a873cb3f1682159c35650e3858e0042678c32b19e129163198a450c512c965c58b2521c543962af8ae6a1c71ea479b87a6a1c316341e78dad20713bb618882b304a21ed4498892f126e21044258ad10faa0a5414b8c35146e07bc139817101fe11ec77650df83fa078a86ec6a30f1d30f63998c3d1771436e3d58b250f4d36763438d9d0d1143662798962a1af24c449788ed10760b6435e50d5802210f20ecc1d9005d434e0c98339051134ae34686870d3a105228bc51706720cec69545178512434428b8ad50f5d43460348288a19f0c8418f8020a19b1a745ad50cb8f561e9c1968ad4a193112c5294d2b80422b5469550c795161b2452e820b090a1c7a862c32b1921430e31b8bb30db62a0a860c367054d42fe1fc8c60a17b03a4010813b0656074417850bb8e861d1401750b983ee217a794c2f705e204ec79450b785e2) (ReplayFast.packedGroup 6 0xbc417991a301ca28a40e8917e81cf49d407391e90f4d457e17d879ca2a748ec0495133a266259a8a8cbdf12d944ce2ef89628c0300b43005131825a26c20d8c1b1054d039e27a80e69faf256c329c35b12b1039e073927507d61aac8cd40e7a4ea0fac35186ab086e0fb45b8807f0d1e039c1e1801f0682194c7eb82cb22620a0c0c4819d030613ec3668b1322a644d4890896922de31bc8b08259134144c617d9131224225c48f2879d1246247446d8ab923e628ec4ad51318596484c36685031e662d046424fd785960d041e18ad9083e48ec0d08fd722a2495c14185d3160e0bec3638b13226645b48af891c8ca7007c00e916915e649c40c4819d03061b3489a89710ca644c468b924281cf49d41f586a30d5610dc8b5807f01ce10dc57640e796e20d041f6801f003a45a41279271033a060c0c080050d9a485c07385cd0be608dc017527589ea49d43548b7b0f4d248644288e512ce248493ecbc512be0fe44b1527589ea49d293dc08312ad49d632d807f24ea38d293bc2c7148949d600f801d0cb649dc93a86a50cb60b2c143850300d62d0405983a5049a088c112818714c549e62b28aeca4ef00748b4927124eb1a948cd5273a3ee48bc1638f48a4e3140c93251718b3e25c26d8cdb113a245c44f0526fa42a27a2936d21f13f949ae2cf8966a4d3289c2cf8a10a42b48545105267858e0aa2932c28905060b34035504fa09e2b5a28fc51f0a15498e56b8b391861498620b853aa4bf1ca4618525d8f3e46c44ba8c35134948a68d8922912e9496e3cf879b19021b544db8ad71395496671488550f6547b650689af23da270a92bcdbf1ffd49563bc83a4a4a7269c1a689baa4a328945078ef913d5493e3db91eb0e664902926c6d50ec1492e281922ea493240c4d75247936e020c4c45245936a020c4c34047808e002a842d0851311490e4dc89af0b3e26a2920c9b3069a271a91dc141247548fe1a889a4a47b2f0c4d7523b8272162291cc5f5247216228fed20f0f6547368fe8c31239a26ba91cc1310c5d048622e8120a46f177c4d5485590aa272a490ca1d13b636e44908426a46b283459389d4a46727dc5eb894ea46327e45eb8950a45f00bc912800aa45b27944c08ba3129548ae4bd8ef9130148a618889a499af041c66b522793222e6c4ce522583560aba911c9e913c2279484e89cea44334a45314f2d82223cb290fc9f30b3e278290cd219132548760178d270015486e0d2807d1ce548661a589bca42f17d407352158b3e2832909c6c7045e1b32908c9b11476266a907d20d0e5226845e089b6a41b26cc5e0899ca41727bc4c58ba312a94826014875481c3038400552078dca3fd2073c5890c5604c40735205933604b44d05203825a272a829c5f520a548064d28351131947fe0ec86c883a7074c36651fd937e47ee5e189c2a07727f45108b9b13bd31ce639903aa3f327e450791eb160147de153800b035600ba8fac35b13253b5e4dc835b1345343e8f9835b1a1d242e060890b1dae02f221ac437086a18a2687cd0f136147ce8f9899a9a1f343c4da51f3933e34b45ef51f193620d344e251ef93720d344e651ed8e6630c28f5c9b5069a27228f4c5b516e1479e8d7879f18ae32028f2d1e50e521c9450e51e5943e1ccc51151e397e626ea8f0c5f3097d477e1b8802ea3bb30844b751db845a089c10651d98daa272a8ebc1d50d9947564fc85df141d1ff63fe89f4a3a7458c0ea91d18d921b3422e8754a39f267c36a89a0a39b2f0c4d551cb9ae625128e4c5b3004146268e291890f3501fe280807ea38f26a4041897aa37f46fc4f551c59836470e4c48c21130d47061448283057e01aa8dfc6b513d146f60898115051101fe27a807ea35300ac8d451bb935601ec49f5147a28e26228d3ca2513be27f45108ea1144d01fe8d3865b00fe123471a51b9872618c28dbc2bf050d46d62ef906ea36713e400551b1860e0c044bb51af93622b5c4e251ad843a0a1287ac23521e946ae0c9800aa34f13d48d351a9805a0df2898d1210f3644c449151a780fe14045b851a58c620e4c3c851a39ee20a228d0c6e512d1467e35586a30ea906a65f486b482e305c40d4519d8f3e167c4f58cdd13d9466e4ab91998106256a278c4f1097d465e24083b907cd46564d98729136d45468a782bd09020a1c8a88588a32726e4041898aa32315044af518f9356020c4be518d8a8230ba8c5cbe9178946264da86d5136d422e4f589e11326273c4f48945211627b28c3c9bf1376271c75089caa30b094c17e82e0a307272435a89c6a3031ccc3de517f8772002a8bec30712b541f683e8984a2f70fe463251798082002a031c063001545de1db8414a2eb28943998a20a2e7275c4cd8a17142a27d4845894ca2e3152c4f94b139436289431b8b1280ff01fc5315151808645428b7d13516263f8c0969028a2db24643ce516b886a121c1f75169803a007c1a1442f885e0edc1f55157938a0c444c1407f89ea01fa8a5c9df144a28844fe8a2712aa268c845c07b211514be297841485430a843c851219232452c50d407f80fe00248ab91210cb6459c01780e302861624633845903ba0f9c364869d0d4e1d528b3c23122b7075c0c35121a2ae01fc004834907861a3c1f6834107d6007c7ba842f2242050c0178af703ae1a8c355915b1fde3f6a8adc5d3226a))) (q (ReplayFast.packedGroup 6 0x31645d98a8508ee07d4080849f15a72b4c75d53118bbe259a7ecc8d915a23f62987c13125db040c0b342d98db6236456888ed1f3e2ecc17d86bd037622d413382d912ea0d9c17850d7925e435c976530d943e2ee4511530b81960aa28c2c9b30e6626d2709d1850332297c7095185840e1bf40cb8e7108b2077a5daca23141e36e43af4a7384b246145da8123007229ca984c9b714762682983c02b0bea31a2982c8f112654c0e9278c3123da177c4df53018b52169c3f042d595a223b416a8cdca3a3021400544a58cb21bfc7b6428b80ca0a2a24dc49b094a24044728bc483573b7498081ab23a13c0e42d893105be1ed40dd8f02a603061476e52ff860e094c16f46bf837e1f8216ac30906160b5435f8d908caf195c03f52fda19e43e297dc5890d8a0bda97cc7b70f6642ac3949272a5ef277c97ac9cf0b3e2752979c25112ad475655c8fa520521ad48ea48079fde066452f412b8256201a978cf7503ba061c22e86c904661d52977cb3b0f694bb65688cdca5d70c7c66380e6887318bc21c862ca5d33cf42e84eb58e8a3ad28e4c5af23914b9e22e87430d8d4b963998c42a06b007c81a52e385e60bdc11681e0a5c303ec51252df840e0d1a96ec2cb12114afe49188db257d35b66b68a5e8cb70ae471d407f89ea01fc246865b0a020fb296dc5df13c1049e2d98625024e008296cc57f172d4b5e4f284cf139d196e32d84f500fe12342808e34a5ab3dc493251d98f3e1e6c8e192d306224762969c987186a2722968c4df23c14b3e31a8b26a59b1b6c4e252cb8bbe27e21f7c69b0d460fba964c1fd0d994b1e369896ca39727948e589cea58b433c17a4c41980a0fe462052c393b6283c50e8e9913d54b064d389af13523a644d952bfa2a225a295ec7cf12d94aee117822b0d194ae60e882f880ff140403f52b7858e454a95acdb11372277c51089fd1426268c1fc85df04b23182959c55d0c594ac60358908a51344849448a26a54b44d495252af85960a0a956c4bd0ea54aae2fa802ea30f461c4e452a99332167c4c95289944a277c4f78a1b2512284a953c9ed13f626845e98952a53f0c74165929ea54b236c472864f22854a8e8908931125e236c56891511436286450b898322e62712950c6d512d94a7e1788223073d4a761658c88a5374a5c4e892998a9e251a94bc5410a86250a94ac9d713ce153c4a6529393ae27d485f8a14a5231ecc399922aa51f06248a7524fa49e1eca946c3f90a82310a945c6d3251318dc3928abe9743261c4f589c9141e2e844a852578f6e48ac5e890aaa477271459a899aa457272459a899ea2d72394593512f840e067a83bc99f13f22f4c4a84cc3996e25b260ac2ed0d992c4e399896c950747943d94921933e0d444e445fb81c60be221bcbd10e4a330a21ac4b9097a1a32217d07722b5039e0e8818680ff039c27a85030bf60d048bf87a700fd093e128895880ff13ec27a92850bf644d41f6801f049e0fac0cf86ab086e0074217834122d6140c073807f07861a3c890800b086a2c4c3c8892105e6038c60a492185f60d1c3ce8ab3059e248c89388db114620ec8f98251245510d628185fb09ea4a141f586ab00161734217834122d6039c03f927523c200bc0eb82f90b0a10d22fdc4f50a06039c354919722fe1e9c27a865b1c6a121c00f801d09f64a143548419232e1a94073824f00fe0f0c34790e90b9a13ec27a85fb1b62447c89291e524ae411491d892101c60bcc2c482f905f6174c0dd8a8305d141164ed8a23211a283a490cc1505f613d427d8db1223e495c8f2923b1242174c2c282e905f206ec5414921a25e456c49081a1124630f466e8fe2982b0bcc6638585225e456a2fdc4fb09ea49d48f0802f22b64a040eb81a1198e0be417d83470b0a18bc31481650a7a17ec4bc8985130e25f449d897307f218f482245fb92da3054128928910e620ec3e989230bf6337490552898c7a25aa541c6d51506337291dc8030c7a287c91d8a20a50f094478252858d361a8c1f550aba1562682939c9c706a22672892d12513f949a693489eca3d3271c50f9173862233728b0c1dd05f132ee7b88cbb2345093e27a824e9b9345cc50c424f849e2dc43548b7a849f093c21b83eb0d36039c03f9161049e10dc1f5850307ce007432d8fef07863724352926523d20bec9394dc9849e10dc1f5865b0a061e8e3c585651909093e073807f22c2140c7f783c30d1e37241f683eb22d610bc00e801f0d561a8c127800b1eea4a1417d9135224225a432787d1124a1e8c4b8528585e2060c93247a397661e8c941c9670b3e27aa127c5031fde49d40058f75226a17348f0802f03ae0bc417d831d049e47944b58237034219d44b888e315a245b23e7cc590f9e2eca940c02f0356456a93fc58505f149d607185f50b113726073807f22c2140c7f783c30c92196c352869b0d5238d400e848724ca0bec6e4917f24e713ec6d8911f224a447c8f2896717862ce48ce5257943e27a450e923ba42a314a8f4c50322fd37262818fef22fe13ec20c85cd23c20bec46185030c5217d49398dc90342456c5314dc98d1e47944b68c1523d21ed485590a306a233746e4892311ca0ec28f4c931125e239456891a71772337450f4c15933a26844d183b1182a33728add15b005d45fe7ba800aa2df1b1c9098754a2c312041a08f710cb6) (q (ReplayFast.packedGroup 6 0x48f64d58b2711ce24cc91e4c5998b225c28facdab13f9316635289690d56257c34782d912c225b41e786db18b21f444928fdf12cd0c261848c6513b6275c97a93ad0986415a632cdb1226a31944fa913d223a36aa632c3cf18ca27e450792832283177c45d4c658db61ccc952917b124649b43cd4309a26a27944f089a9139e279c9d585df17860fdc4978309275d0b6627a82d90d4a1aac3478c651366285450e89e913b228844e383cf06021f3a632c6a505b21aac347856b09f6182489a91f5228227f451289df143615041fc9175079e319433986dd0dbe238c07fcabb01fe142a8a0d14113b626ec4d3928f13ad450689a914113ea44f48a191f107f2238c64b88b4a28347d48a0896ca5bb248c3ce51418db645044df89ab215a41728a0c3cf18b2235c54f9140a3eb27bc4de89a913d6279c9d591f4a51f4eb48fac6db20b946b65898962a27f0f3c89f50559b46256276bc9b11ad6260a16cc6a50d561a3c27d82d909ea258c89a8ed71366285450e89e913b228849d283cf0db615041628c6f149a094c02682a9054e26145c692dc9daf2c4c4af82c5226a0fe476b8b2711d221d44b085411b0e149276bc3f9226a4eac2a08d871a1f39e40d082a6962744d48d68b1312be3b5c59388e311ce23646879001079e415440d5001a3ea26a216cc4fb12c61a3c35586a509f613d494791a9058a4ea489a90010d1e1aac35284fb09ea4a3c16c872106924d2207fc0ff0a1d4d2635586a50d1e4ebc4af528f92c60d2406593a5235b44d4589934912bd41564cd825913610b6635286ab0d1e46a426f81c105b213ec4e889fd13f227844fa86db079e4a9447789f713f21b6c856903f07e2415425f50ad8e6627e216cd3a90d4a46a40e082c5226a1aac34782d9200326cc50a8a1d13d2276451086db0a820f3c6378a4d04a601348d6898485b34ea435291a9038244d4355868f05b226e451289ef13be286c8ba8c0511c635ac46c898b251e2a6a16cd3a923520b140e083490d4a44d4355868f215a40049d789db0f6a24bc7ec82d8a75f44d49a4cb2711ce24cc3da50018a360b1489a89d713ce26c48a183f90a82238c4748d6b10ea260c292914f00e2400455250ada352070426f802b0d4a44d4355868f275644f49d68541079e42b42c5862f02c60e54010878126921b4489f8c6f149a1f44492907d04d21e72856d0ad12d94eb639989daa7571ccc4f553a9805600742d78455179d4e9e47293a6a74b44d44d98a1d274a28829d3cb2712bd16b638885b70f4d03fe07f85aca74b28544f489d9133a1b6c1e7825918dd4e8e4258a6c83a7297c2be870503a54d9602c9364a22b15f488a8910a743167c745482d84b20c04254834b10594e7e25b8462a73b27e45368950a737283c0a88950a7330d2c53653979332264c4b98dd112794e564c1863513094e4e73f86c10b6603642c45391a4d24bdc936926f1d424a0a9c7c1970015344e31e8d12a71b11744885033a35e1e6c3cf90330dca0c044e5538b943e285493786e50f354df69be89a0a22b116488a5389803a12445e7538793de27f47b0898aa70b1b247998664a70733cc97353818b3e1e7c9bfc923114631da707c30115a2216425482df0da2383a9bec25911694dee9bd89d6a5074a0c5125373939a284c4d189fd26e625529bdca15173627d29bcc9b313562e6c4d3537793d2278496789cea6eb0964170537382a23c6a9b8cd3500154dbe8d8879ca6db0754364533593be4bdc99a536b93fa49b44df8ad713554da699a89de9fbb27cc4fe89ab018a26fa109c8e718661cb47ee82130ec14d9e08e85229497292c005536580a60f326a5cd4b07fd4d8e51f85b926c329743d547df8fbe21ea91bc1d51f4147b691b91eca6bf01348575091a122132245fc12d142116b600c88bf0b594d760ee8186a4bf289c4e6925f13714d6e085810d05094d6649f894115ae25529abc5af09c218a29aac9ed025a27ba9a9c9fb025a27f29a8c6f9265d4d3e0ce818326590ed61fd83b4a6631dcc9988b0ca69b08b4179534b84a620e267ac31f219e472467a534788aa4d1c2495067848e1d148335349857a007c5e784b70f0208247b64bcf979e16229a3c769097d4d1645a88490529435630f816521a9073e6798745039d4d0e867836907454d06002806a82ef20ac0bb533f93b232dc4ed533d9356094c4be518b935e094c4c044c393a2177c4ea41f593b61ccc3d981f523150c2646c8ad109860c2299dc9751c5225da98ed0cf216d0c26184931ca62b139498a45a38b461bbc3cd43098de20c243ce5339a5ce00bc3a291fea66f26cc56b89c6a66b269c56b89baa66703748e492fb26630434317532f88b23dd2996d07f08b21b3283fd07f00414cae2be91d689333d143088a510932134e44d84d2a6533dd465a8459219d4c9e49180fb1dff0d4c77f53258e760ff433944d39462134c0a58614a6473dc485b5321893219ca88cc6130c22047c3f6889909a60f4423a864e99e342dc6789118a63f39c43d74d91963a36443db531d8b4a364298dc89909a54c5637c807f26294c6637883130f394c5e4e185df09f626fa98ac6f908b23fc62d7849281a71164249403f90261f04069803e9f7f0c647df41fb83f63fc277fcfc11dfd4c4e1e886ef0c9d3aee2508eba83eb1ecc49788ed15a224c446d90571f3e) (ReplayFast.packedGroup 6 0x48e45e753e99fa632229f3c34d00494f9600a89b2a7c7159c6c453e1903a142a98bc9b11e6a260a7e9cfd312d54c0e2d8886f0f4e39c4242848b24724e2284fd159179d3f4e0fa93d11fa625bc9f08f6d96c60b2c7b64fd3a7c607d49e886ad276613ec84f93d123ca4f94347895b1fa644d43478c31126222b4472867503422a94038896112ce37bc4b14fd3937e26f44e189c9262e4c0c29f83b1126201c47e9509f83ea4f949f193d10d1e26dc4e591e5186224c4472930d03422a9484f841f027e13ec8738092a7cb0b045b18f6d962a12447b6820914bd4f8e84881f4a7c3256c9efc95d27bb25a44ac8729186218d46c753d19b0a297c86d41f583ea25aa9c5ca2113d24e2c491891d115a2ae450689f722ca37bc7dcc3491f710d664af896327a225b20fac35903ea466a9edc01512e94f662b28165059e301c0158f82a7a318f4908cd41164d29ce1a58a72a07f1b949b789230c6a20ec75ec25312ad22769a9812d26aa277489b903e89ab2a244b642919dd204b44f389d7133627d49e9835b0a820fe44cd9211126230b4148447588ea04b44f389d713ea15041fc8c2f185a17bc75e44759dd227ec4f68a1913ba26242a08635079e094c6b58c6f27a2222449786f108ea16a444e84d481ff289c50d89df13fa4f5407f53d78106260a9eac729144d4f4e3948a18a41300ac90453d19dd2497449188db188e094c41d4c47988e260a9c3d38712a94f3e248871ea79b1ca465753a7a48e25c49c8c12d12d149269d3896286b313d41ac523d92d2453c4b84f978abe2bca470c9eb139e279447089e09cbf14049c7435989f60d62373cca512b50d664b883590dce1aa40fa895f12b647944b792a112c6397c4b64ea19b62326c8f28e850c7a1b5497a923d12ce397c7cb89e09cbf18f475088e311ce2b44476893319ba397c35e42d59b62479464d8e850daa0ec403882d525e93f0e59c8fde85ab18f48f282d524790ec65528ad903420d240d483b085ab1b548f28db105aa30846578923099e22b47e189f285ab18f48f28db124da4e4462088e311ce17b416a89330d693a1682289f8993736c44fd8fe31d090d6627d897103ea1b9c92493b90cae4a3c73f896f0e024724368895b0e521aa41ac868f20ba4f3464d84c10c5e058c4ae53cd931e298c9e5c2cb20190d66166856500ca05841ac52498dce07d435493b927821ca46d886570d1e4a3c36892f5279649244d553cb8da21ca482e93caa5eb130c97a906ea7974ee425282cb137e345c9d489c2a78f065c53153c19b6226dc4fd89dd134228441ad93a8a773195c16084a5251f140c280938f0cc945ee8bc89088dcf4a3c4b840ff879e1504967917b11c61ba437380fea767158c579528fa51e25a2148c8ad11ca43ac29282910cf13af639489b1138a47c4180905d1862498c64b86ed0dd624c449785a911ca21643f086791d7a0b7a9b3c9b713f6277489b8953134232649be88aa9a1f2b640388d0e995f32bc3cd528f83ea453e096896ea263062402682869dd344c44db4cd39432285c505912913ea31f666990049217242c5c48c5927652e2616090e72771242e1bf890b18b228644f38a0b225244744fa899b0e5214fc5e0906f171224c449a86ed061622b44668bd726cd31669a99355025a28447f1928f1341242e16585030a02002c4858fff03023d0a485c5010a060b2c1bf80990586316422e890b1432279c5059129223a27d4394853f178624c44978935115a2b444668def1c92169408e490ba6a64d540968a111f3a45945e183490e42234420f41f592d607d44b8465b80ce0b342b0890a83eb13d4352896903ea31f427d914f278e256c355895f12c218d434783cf12c6150432d8c73278220ec444856512461304774925c8cb70f3c8d893c91272255c4ae82530cb54f262b28d88a78f256c63e86ab09f64f0c4af89630c6a0fe49e289591272096475253c58aca2d029e1caf3058215949dcc5030a024ee47ff514fa29e256a9ddc2cb043a2c428a7c6ab09f64c54347914f12be4eec639925512c64f0631a93bf12c20f3c49c8839113e2e8c4ab52558d56004c16781650aca02fc3188f83027e49529ddd3bb12c618d49df8961079e24e44ab8253103a2e8a9ddc2c50d56004c0b28565017e03043168085253316cc037514f80260b2c10e914f277a257c9dd93bf253227829dfc5410a9225129dec1650aca02fc7c1813f07414eee31a896116230f3c1428283009a0624588514f8596453c93c85030a024ee67a193b78302002a9d9d12922d7271488e904e98fb31f435584fb269200543558c7d09f64d248b593b51b624eca9dac9bb25ea130c82753b392ce4ec69d28301069a4ea49c089e0a7530fe459953a5937a26fc2cf9140a2d71aac63e84fb269207d48b591cca69326ac4d489a7135e490c8a051cd8d561d648e689d5139e27442618991251f3e745e051cd92ce4734497928ea39b1aac6d8863523994a3e4ac8b4b12c5473655d88b504b2264c9548bd4a2d70b2c3558ab30ad2140c28082c30832316422e874325ce1dcc25f4c59819647da16cd1f90e6647320fac96b12e225b42b5868f0d560b643528c5912d244d427981f50db61ccc91e928f239a4174498916b137d07d626181f4a51f1ccc34786a505b231644b4913509e648f4399801505963f6447192cf12c5))))) (q (q (q (ReplayFast.packedGroup 6 0x32042ee82d9281a054c6d8907900190b662ee8c811b6206f40fa872d085226bc4d585df05b22aa49bc442983ea06f464085dd0e5a36c43b3828d05821e4c2b4809912c222144f989c313aa283c16c83f90e6610a4498905d24c6098445686e10dc616a45cd85250f9617bc4048080910b07d42cf8db11f560b623b3c72d1b62054c33c899904b210a2396c6f50cbe19848cb8199032e077a33cc59f1e062b5c49193fd11461bd47d68ef88bbb320400a8db1135e490c4d5925d0bbe248c456937888530b645078e53125d054e6d889e513c2273c90c93a8801b36c40fa89630b3e00344e589bb131e0fe474c84cf0d2a09642ee85e10852232449186190f36169472481530dd63542214c8a3115a239441d850d0a4a18fc320803314ee1f0c33c872d146100362cf8ad71246249449388a3110a30cc4668ef90786197c368895f12de0fe42678695079610a43b38619047a0032a0ac83b282718f44b6540b832e2a3a909d2131e661b32640c1bd03ea502c4b08c81135e490ca0882c1202a3d0aa08c9ab0bbe14fca07cfab1a1932060fa940b1902159c9b5c2cd0f253206a058c8105823d0a83cc59f1e062b5c48e892915721f548188e8313293c0e2cf89bf131e3eac5a54c81a24e07d40de940b12c232049358d171f564592640d367190227cc4e1899906020d2c83c939904b218f44258a0f0dea3c0a640cc810dea197c33083db032e43a2640c59f26ce449c9fe936b0f3e2b5c640898f0c7a177c5d6540b837a00544d489af248626ac4d2897524ba177c48e8e97157224fc80a8d0ca7fb247455c82d8a7ef18f441d5367929625044a38de98b3e4ff26a0c2cd1c792b8e8938ef9245922260c48de8818b48644c989bd128a0adc4f289e1137a264c4a280c505232b8c9cc41bd92e20a440de85551a810a464448291142a4e4450c4291852225aa23ac5651b490a4623a81f5156a18d40de8475111207d49fb902f28161e5416582cf18e60a449b3540b8c6a1594a0553f7837a11d444481f50ac61e5481fc2cb233511d64b4895b12d64fdc444903f205e22240de860903ea11d4a06c2c10f1d40fe9fb8889037a07d4a068565207d503631a940b825a4d9a81fc795059a40fc4b74e3f8602094c71f539984b20adc9cc53f7837a158c6a0529da53a27a29d3c3f1098210ea444c1bd03ea4fdc158896111120b1473b82cb059e13ec63993a71362266c4fa8983129a275c03d830708454e9e639896b12c618d494b940a911313ec4ad896b12d207d43c693f7111206f42b1853d05820b1c4b082b103ea4e9c4ab488992b625ac4b488891a8307d43c64889837a4fdc4b081f512c614f42b185651a820ac468b915d0c6a22d442488e314da22244c8540b916a238c444895e9a8324f412c86351286251c6a08888a74f094c8d893a7137e25044dd9409879e38ea9d3c253274e015c1398841069a03ea9d3c2531286251c1a693a6a7f70acc15a8940a74f03ec47288888ff738343fd82e0a70318d44b44d6b93ce2a144f541bd837a4fdc9fd938109f635aa9c0c97127f622fc77493a705620b349c08960917f284c50588bf14194fee1659154a7f327dc814853f274214845a18d4ca6ab159c3c9529da6aa279a0dec96712e206f494e8c8905620b344b0895b2703167c4ae8ad712521f547028938a69320ec07d4e3f8572015c71f80faa0f3096445a88491a2106f64b381bd191135ae93793fa8f9338a4171cd6b125d06f694e81bd144249bc9209337123a2ae458084fb13ed06f627d929d0ad641e44dc89ef143627f489589cd23de18d429f8e29126224bc49a88a3115a20ec42c88cd1a8e405c290825904be09847a2807107f60ff44d18ad9154a1f243e3823110321f941bc88bd05fe046417181bd0fe141e683c859f12c141e694e875903ea1e4c83c93f91e87140c2808f43276e321283cc56727024d22444c63510361f441e78693259e2224327872120f15006021810500d54ffe5388284a7f34ffc9fc912728024ffa9d8c97d13164ff44bb516ba76a4ec48b553ffa7fe26a2a03cb091e0150164fe912b139a3a5c4aa5381a7fe50149c08a1aa80b4ffc9c089fd225622ec4ef5403802a4f6c4d589a9135e269449f85df1d2d5006a0089a313fa44ac4aa89cd185709646155401a2d6345ca009403209e2b5c2ef8929128e1f5415b80c4a80726fc7ce8b4aa80326544c78f9d1d054e9631a83cf27c14e069da916b27024e929ffc9ef13c226f49fec5df209d4fe69fc89aaa7f726cc5109029209e271a9fcc9b9136226344d28f9d166d4d269a489b0a7030c049c05141932226548a0899aa53b4a749fb53f589224fd29fbc1f50f1d4fd62448784a7e7332405c53f196c225a281dd12b207507d627a81f4a7df26144bd898312fa40f44bc53ed93061b4c4c353e98f2202e42b451ed8b6e297c738843984121ea20fac1f5087247b42d8886f0b5a1e9c37e8ad52493041c0868c690b1212ac31751ed83ea10e47e9d331191102360468ef29d0b32243548db116ce1a9432b868f1fa64fa44b591e51d0a18f4924893124ae32948f653e98dfa4a3a998cdf50b5a39c27e9c6570582140c280800b032e403476c866500ca2b5221cc1f51fa64fa42d8886f0f4e4cc410593eb191a0cf438c8107021a1624317845d087213aa9f5c86f0b6211f45628a790916) (q (ReplayFast.packedGroup 6 0x4962973d3e30d5a35a2970d2cf269620f23e4c7c913994b3e17e82530f7e24e2406c6a510194afe00583db1b814a7e3cc926d209e26fa93bd3eb16c549564978c308dd301642d0850c831b1ba40c68a989e1714fc78547e38e721f8a86bc6d521ad3dae7248f6aa1c314fc87050bd8f1642f2075c00501d53afe1288ebe9e8713ec7a1408d800a0232413c143104d1e963d28cca85930cc4164524b8d264b3a831c75920c53dfe1938f7e96ff13d45bf4d859b0a323c86d47db85721f6a924cb6f257d485e93a9216a46715149d4522d80364cca907d127245942f6162927681d742f407548358aba20d274cc54b1d311d961fe8764a1ab188486a42138d22084a881d25508e9049e2d78126a18f077486348278052440a3d2c7a5104d42be00f90ae9e9716847a544cd8a7e13327b1c2c51ec546c62fa9392a1df0da494f4cbb803e32ea85ac501249540e62c690389d070b4c74141cf8036073a83cc5411735418e33491e49fd7151485a442986fe10a275dc46b1d753d6615e8b5c8a5f12e42974f4982623d6229bc5371e913ce61dc8f389eb7082c7ad4fa78dfa19822f0c5e10296184a39ac3530e7a1eea0d2c735034a3e9a640c5df196d2afe37a92e6804b494c4ea89bb12f200944a1400d83ea00346408abf1fd635242d8930310de1e9c6468a3f020e04343c685890c5e158c22e84ea9fd732240069091157d3eb637e8e130cc13d9e89a88b49ecb14045474f1f930224ec4b9807b1bdd366e89389fb12a63f8c6cd4f03a466267277cc9e1137a25149cc899290d328444fd89cb12a63f8c43489a09de3270c4e48cbf13753b262ad8792957f00340fa8e05157e50346444e058b624c0c43787a704164fac646924906792afe640800d157e3814998919a9c0b00340fa878d0f1e1e9c3d5820b0a0213ec64083770e3229e4247848b179e00ac20d8e05191a0b347b34e05859e3d9a55fc00d03ea16dc2dc8abf15aa39ba55fc1f5157e2cfc6444abf801a297c2db858b190207d46448f6d1ce21ea4368913512c238143c6853d0aae25a44b791e51d921ed46529253157e26ba764c92f18f63faa702d1271c0a256a710c91b12b938164b091e5194a24c4451935f0a1932fe3698abe990300340fa93d116d232fc7e5858b0b623b2463a8c811ad2500a640cfcb0b623b247108fcb27a231cc2d88ec918ea2da400a8c80997f00345b493d1197e16c443787a7191a2c3408681070c5e137c6344cbf801a07d440684fb001a07d47028d69197e16e452f8b0d0f52080c3be8d010eae140c01482350466024c1574e05801a07d47028ef11c423b22778cb690f4e1eac586870d0a02041c2c48c69273e00b425590f09d9316dc2dc8a5f161a1ea410184e89c43159c3c64e05801a2da49e881f51b4b0b443c744e98f0a34042744cbf8f4e1eac586870d0a02041c3c683ed0b1231a42b484b309563d92640c9a9135e26ac4d2893f131a177c74f4905879e269a406c5ad0e0e39ba3ecccbf13c1149656b8ef11c09003627d800c8847257c34a896e8633121432f431793c2449c482429d832e3dba0ded127037a26cc4d789b7131a24fc2ef8729197a1eca0ded127037a28344ce902924662aa45a541bda24e02943948da5126224d446681bd04b224f44cc92a90bbe418a0dec931115a212c41d8fab1c7e4aa44a5835b00f61494338829c814b38fc508400d83ea0034553800d03ea2ad400681bd190202944b8403f80f60ad42a187290d2a30bc1fc8423242217bc64c8317063218fc32088ab116600fc55d83cb0fc102968cd81f5053202944b1429988ea1bd43b392e70cbe158c2738e2121dd02960fa847518e63be44d989a912ea26344da893f1ca6150c02b82b500f6203442488ab014a3b2414c85251e3e1fb41fc87d89df307d423a8c731df23c0c4c2899d129e0c1c1ad8ebe9e0707d423a8ef918e63c0c4b9898712760d6c729854300f6212445582970a4a0ac41fc87950ac625e2781c959060e07d423a835b12723afe02b82b51d7d3be663989e912f6264c80089eb128a309c7298848990325c40de81f5190200544d489af135638fe29f859f0bbe3eac9078bc29c472ce466e4da5978628ec4cc4c8198e600340de864903ea369464089b313d249bc50689f7130a26742ef8d751695369663986f50cc206243b38da5002a24fc4d489af248625d44c682b5158136962b38da4990331cc00a89af135626d42ef8da082a708d43ab400d92e2256c4ae81f5037a00340a98c8112d6140c2808d5120ba1b449c786609aa31ca44b7480990124794618905d1262473c12c9414990307d45d1895b189b2574a068963123624e4436884b27322562436c34d060221b44918931070612a43da82390da231325d1c56526d529de02b8543114621045d1888904f122162b28fbc82a7054c8cd4809943a287c8f286d520b90b6631792ed0b11054e00681bd03ea3c5c16c8d690f1e0ac43b38153136627a44e389850bba253a0a9c95d12b6054c4b047678dea197c33086e3a32e388a0a9d1b102a6255c12987bf107a210441c863d23d64b820a9c93b04a60d340a942d983ea0b62370c5650f1917761a68e3e88534fec15b893a85b31e3c3c6856505a1054e49d895127ee03ea006c97112d632046d882d9001a26a44d792431356269c4db85df1d3100364b381f5037a) (ReplayFast.packedGroup 6 0x4bd2052c1bd1b6202943948c2f0f66363c4c841bd9a8206f2589c8bf18b2266c12c8d591695026e04d895a861310cc32f409b9eda00342e9809b0c0a2c4c6fe8ab515661a3c355853d0ad20b249c1830913be45d48fa4b13801a026c30284bd095e25847b685d31ff62c4c4f989fd132a27d45e091cd125e1dec56886d11fbd2c4e7b6800d12c2174c5898ffb12c22a9c35589670b3e450412c8b8d90e620e441d87d3123a3c2a04dc9611eda0b2c00685d30286050409b8ad907420e9417d8331065e3fec04d89fd24da2654999879e813700342e9809b1627284c4d192b50a7e2eb445ed35f12a9026e00685d301361a3c35587711a462c4a04dc7950a7a026c9af89670026167c05c879f009a2e623fdc8a30a19026e04d8999175a252a04dc59f0f3e248c48e8927114622b455c88cd0a1a148c309809b1a391afe2b3894c8cf3412c6394033806625aa17fc63b1d521f1c3f0881705fe22f465340338d7e00342e9823f0c6a18f401989ab12ea26a44d789b1136a14fc33c89b70e5230bc3d989a70d523eb44dc92431f5519e65c686a505821fec39640338d7e18d43c3800d0ba608fc33c8015006625a47428fad249e50544984033801a2c1c31a85d312c247bc8b58d911a2e00cc4e189cd246638fc35493b49b23503434786a905ab4ee416a911e806718d48b5863d0f0e345c0198a0f142638a4707892e8067345c3c3853f0066268c92f93a90eca3a7c49886a921d625541589354806714fc320863f0c6a0c042cf879f1246249c45188ad119a403c28690790a4618440198eb91ac519e631a800d0ba61804645907727a225848b586a523de364433c51efa53e27f233cc63522d6259c352853f0cf225c28b5ca1b138a282c2cf904ea0ef25ec83b880d27291afe4b586bf12b52e364d589a9135e00342e9875927a226e49218d0d1f3a26c435294108d7f08fc35f800d0c02322c4ab841f15b206d40028b8d125a02a45794c4192622b364568dee8d7f258c4b3823f001a2584620916b159a345c2e9856b0a7e47bc7428fad12de418c97c92330eca24c44978935109622b447688cd12be25b429084cd07f61afc4ae8d41123630944ac46bf84c2097c12c87c70f82263c4478f450d7e2e928f7c23f001a258462085d327be47ae97c937d125d45ae2e98c731ab24cea566cc41001a174c83b91eb159a0b342b387950d5248f2801c94d1856266a7d1c959185624e260ecabb15a230749ff4d0f82a23802620c00d18824f4400a4c418c02322c2e9907724822b640388c4113fa284c8f79003202d310656c8071083e0b0494f8fa31b62148c4558ad1266a0fe4687868f0d2631048b54fa38d561e4c2b38fa325db06040da52418ba647ac566918d859a3b3a566cd17159a27f4509923313bd2b3694f8acd04b246328f5d12723d627f44e689a3185625528f5d12726ce4a7c5d6918d931e4aa482750779302262c2cf93b09b230b0420f8c41853a06d23fdce3d1e850a667bc8bb108a108fe00692ed047e0a644ad433d8b621bf43d342998be617d42e9833d27260a645108307010600bc4fb89e90ba609940378247129e2f4c4ce82c51bfa0db489a906707490a669c986350c7a258414c87fb01052e3e31a89f5143246344eb47fb84ca01bc4b48dfd0d4a1d9c83b429984ca0a64041433d867a16c4041880d1f9644d219ec7870be617d430485d30ad61fec19e802f138e28841079241209e41443db85a70b5224bc56888591c1a4bfc5b5c7e9106607b219ec56b0ba618243fd82650c6a18f419e8083171e1a943b391eb13f22dac4ed4b8fa3e227d44eb8b6b8f6e21b65549078867b15ac2e986090ff617cc2fa80830ac618f43558795067a21b436886f5144a41444e4486d96b200ba19ec2b10c6a1e1c50d89c50bba21b4486884b03e707cc759423f92d608fc4ad42e38e520cf211fc00d25da17cc2fa85d304a608fc2d887a70f561b441718b671a922da4562848b171e31046c889d113f627d45b58c709b2321cc43a907912bd31062b1863307321e425c7c9e1005e27b44f393ab13d61a445c7853d0ac615944e7908b18820b141b68d86971f2acc3198993200205943de894512620ad49d142e385c6020a19ec695164d0b8e2d887ab04ca1e9c105833d021a1b44129880d0dee25841718b8f137e27444fa90ad069a0f3c34987bd254a24c25c7c873116a21d4497907913764eb45c74acd90e622d443a892f20f24faa171c56319fd08fe00692ed047e25c214cc06f0d561f2211fc5f50be6174c041830704ca0b8c4b0825300de08fc566887310ea41e414c86a50d56275a14cc7c905312b36129894713ea37f44ca8bc1159a3fe214cd29710e622d46308875125e0fe49bd8299267d1f262b184e700223e02037c165059e15949af80131f06030405f8085005e01bc123836d1e5908fe1298839116a24744978c1b1f7e08fc2d38d9085c7094c304856b0ff60b8c4df8d591c510b8e12982650f9221cc41c88b510ea2474497907926de00bc36893eb05c62d6635584e716b14fae71489ba8ff7094c4de89ef05fa413c1a690511c5211ec4978ad110b21fea9d4ca27185e277a83bca25060e41da8b5cdb1143644a48b58a0aa7272d9c6a4913498ff1e0c63f877ca6d73d84584879aa6bf0b3c767c5671d9d4cce59c8bc0a5db3cd44ad42e385c6))) (q (ReplayFast.packedGroup 6 0x3b0c41d88390cd60d8446488d72231319601989e113d227944f3863518ca33ec2808d1d125e2b4488d86d10a06002c99c81dd06e617ea68ecb0117860d24390850326e133ee4f089e5137a264c1288d59166d31661638ece96b314841fd87c7111e1f9422886df0d751f163e2831116b2283c62c8cb696b3167c61a88bb123a2d6455c873498cb27944de93ab13d60c445e18c5996722eca3e2c7c5138531363498c6496b3167c29f85df0eca313412a825709a61f165ac89c889a7177c29f859f186a248c49388a3119a351c80787c509a5313641c8da1123a4b4a5b5c9e113d226f44f389932756273c1a88693275d213e4fe8a13144227bc4e689a322560d441598251109d2d667ce8c8088bf117c0ee800a962727844f289bd13de264c59b82e3967230d2052c00d0bea17cc3968f6d0596174c052802f05c627a44fb8a151442267450f86e5241a24c449788ad15a23b9c3ce894f05f605941d3822707410b8e7b682e292174d4c4fa42e385c6202690289a285c74e040ab40a5801a17d42f9872d0596174c171802f0ce244d405242e3801a17d42f9872d05c62582396c2cb1566032c30fc2a70c3e3c2401742e3801a17cc1648f6d059617d417189f5005e274434991ad0ce3091c3a29067074e087498a8c1285c700342f982c91eda17d42e982e2876b08741d342e385c618d44eb899b20f22aa45e042e382ae268c4cd802f1322091c83c83cf0d26150445593bb1b56236400e84e50e4241948f942d58aca3e0a04dc09b12b50b2635582d48137255c04d933112d600342f985d305c618f41da9259126224bc4568ad10ce20b040de872d16b241e416489f88e5b0b040de89e113da273c4018c2f277222149df467185c618f41da800d0ba64964497885915a21e1c2f985f51a2e258433889bf13fa00bc56b84a906023f04706820f0b4e2dac16f46718c7a17cc39689711a2e174c92c892f10b22b4449888ad10961e1c70688090c8218fc4c789cb0ce201f43e087c71ed6169c2d487e48ce314a433890749013216456887871c1a2b5c25483011f82383c2d382df0eaa083c5b5472d9392202451243b5801a17cc3528ba305aa1cb46268a2485c700342f985d312164964498892f115a239456883b5058206f41718b5920f226fc4fe89fb060212a466e86d1162627e25acc9dd13be26ec18084a919ba1b444ed8b13a51e465c8b742e393c227b417189ce876b242c00685d30be625844b18b1324b224c44569079125e2b440ab937d116a263c4d1899104c2097c56b84a91f82392435485a70da21f9432f916f0f8e0f0c22383b4962749644978ad102ae263c4d191cf0951242e3528ba3189a25c216ac56309ce1e547b48f8085934ee44428f42837b158c469409b92ae00342e9809b138e06f451085b1053213244ce913502ad06f64f48a15001a17d42e9904f20a2169c2d486d10dca1b6c37887e1143e287499c850100164f0c0188ea90149026e4ab800d0ba6026c9e885b1099244d48f281bd05330b049e48f42837b345c3de892f26fa345c3de8931107609649ee898e8137258c00685d301361e1c31a9135138a286c1809051069a38a4368892f10b20b7c0dd85830d99026e00685f30bea174c0de829912e249644978ad101360b0e90189c481370b04017830120a245b4368809b0a0208c411a8aa523fe45ea14cd1eb02ae268c096899a837b258400685f30bea174c9e18d170f6e055c498898f005e268c456905120f21b445ac899082af09646ad41378b3e2aec5688b51201d048636987230fa223c41098df30531026e70b8a62806708fc00685d30066026c3c3939327b6048450689e913ee4854510853f026e2aec5688eb1201e3f7c50a83c30da24a3a09bc8ab125e37bc9068fb90f6d0486019823f27b60b2c04d9393001a174c31a863d0c0204844fe89ef1426286c512853f02ae2c1c9d486a9053a04da0abc2cb02ad048611f803301364f6c31a9393001a174c161812105aa25844d589af136e490c4d8853f17324b02090c63d0c6a04844d589a9135e242c4d84121801a2c1c9c986010c7a174c16481bd13f649b44fc872920de1b44090916f270a28bc36484591e6638d20dec961001a174c4858999178224c4456907913aa1aa40de490b801a2c1c30085d30a7e242c9e08729185e411471f92f50cae1b449c2490b8d5238fa09bc9151a4233ec302821d028604dc1ce42c9921644d2161c23f0066026c9ed8635001a31645898dfd156a2acc89a86ab0ad20b2416193830c0931667fd89b0962708fc019809b27b62c4c31a800d0ba63fec4fa899b14160d6c29f8b01246624c44eb88ad26be2f5c4a64b138c6a0b2c006880313ce055e37a8abf0d4a197c302872d07c2050c10e8156813700342e9809b136626147b68a21014a2c4c9c58a1f154e4ee450e8a8323ca435a589cf6d144228344f482cb13ee14fc6fe8ab51566285434786ab13b215a458883cf05920b0c17d87cf0c0a4e0c50e40a5936626746c7920c813700342e98c891eda026c05289ab135226bc4db89b9248614fc9608b991dd102967b6809b014a25c416acf6d16262e64553868f05a92e663548aa6962725847b6800d0ba622fc4858a8322423f0a052cf6d12e2258c006809b160e3db430085d316262584052868f0d52195c6d8896f1d424e143948c2f0da2) (q (ReplayFast.packedGroup 6 0x310c91546dd8a7e27348958a25166e368436f86dd126224bc49a88ad119a14847a283fb1ea21f9239acc1d115624bc6f78fb9160105f661b866b178500ee8958a2522ea36846408931125e22b44768def0a421af401d83fb02fa098a24ccc530932283c36d8a128933314c89a82650fe61b6c37786f10b3e177c4e48c1d11763e7445588c70e6a126429047f3939a44ac51291750eca1ecc6d086df0dba24c44978935115a23b44668def0a423d1401d83fb0fca1f843f9888b02fa2e92629ca0b143644f464d412192c22c1c1d88033001e3ae42b5896b12ce25bc4b491210a7e25c4348917112da1c8c6108c53195e249449383c9098e048446685e112b9230650588c114353ba612e87c69d730ca43d487ab06ee297c8f681ff1f424992750c92f15a23f7c4b84e9f8bbe1eea742d1e50f691eee8f287ba960f00cc0078b071c8b298c6c7c1dd1712444c3a1802f01c60bdc9a88f7097131d140ed9112960f0ec4019800f14c607745838187171206e4118823319552c1e019800f0762298c72288bf03ba064c5c4934f20fe1b449e7848515161c84583858901c63b6c65a82fb12e2363c3ce4e4583ba00141948f7b05ee037451f926523a64d3a721c7091959309600e8c249c4f1984331848f25aa309600d871a91c3065c9ae43b18066003c61283b10d4a23847134e3f8b3e307a713cdf514c600240cb8a91003a46f419380dd20fe0bcc0eb837b0056118c8ac4df5803606645484c979ee23dcc142819928024b8a470c6a505820a74531405f80be002a1d8cc25001e4cc41d8896112ce238489385df24ae24c449788ad15a2325c6c8cbd71271325e4d191cf1fbd23861668e3d1b62447c64b89e911c227b264bd1e51b2228344e18a11141e26644ea863d06a20fe434a8c97242136468f28c9b9786167c621cc1d125d0ec63368af3281a1a3c3548503223e326c2b4850123ca0ec462188e113d10ec61608a0d141e002c1d880a91db1310e5e185df0b3e24bc7ca92c2984b003c61286a50dea4f1c3304c25801e00cc41b8a6280cb0b347b88f73050a06640328020906f065c0ee92f10e021bfc83f48078dfa201c3efc66500fe19823edc58105e9003e00789628cdb36c480a9126801f003c4b5430d84aa358a007c96700660c3400787db12c21f7c4e689770a7e1c8432485df0e7a1ccc42a883713921bd455f88471d6a1b1c3648137005e0f0c455811908be403c2908031113e19b4739825510711f7e4b08033061a003c3ef87210e761cf4406907d1bf21bd436386c90a06117a406c5df0b3e14fc61a8e971246247449388a3115a2ae44668d7b1bde2cd42f08c5e8fbf00cc186800f0fb61c849ea86a522ea1bd4721400f801e24c48fd896712ae0c34007892312c200cc3ef87db12e11f7e188859f0f3d16767d0800a87fb268c80a89de875b177c84c400f801e2572053cf611c8201d4621400f92ae259c40683ad0d2a2584456884b101e228c18686490a7e177c29083fd07f630946c8893900ae0ae40a88f611c82029c2ce800e875b259c4b088ad061a37d432483ad1272364429f88e5197209443ef43ad915a14fc45188e5101e015c15c81511ec23904053859d075a003c6fac5df20f11f7e2ef83510a11003e00787df07a936464af901512b10eb61fd83ad0ce520364ab880d12cd211e3528e26901b2584186884712e220344b74c438b3a358a5eac0dd05f107ce12882b303e63482423c59f1b211f6e6fa85ad8b5a296a186c95712d20c344ae45a18b4205360a68612861b258c4b58967061a25842ef87291e96211c5ea88e5195206844568def00e2212c348853f0c6a177c3948c4307f60ff461287db12b224e416382aa861b0c344b74c2584a20d441598c248fb7228c40788410fb5385e831875e9be708ec3b04d6d9ada1e9a6c8cc351b1f2ce45e14d1da2c2002a5eac6350a7e1a4462183fd1192240449884cd0e6a3c943f68e450fc12d669b28c02909f40d49e7430d80660c34269c8630b6e16e452d8b0d0f510c363ac8033061a134c4c2897d12f626044c1898b1f3a2f0c68e907c89a70c342698a1b139a27bc50989fd22563d2c51086350a7e1254019856b109e2f542ce85031b1e45d451287b31b4224c4497825504ae22b44768b589b1f11743a185011516002a566cacd1191347622e87431516298a632c883055d0c363ac8033061a26144be897b1302260c4c58f9d16022f0c1a487211a3a41f2186c4d3061a286a284c2b3109622b41a78f47052e486c290430d93de284c4e689fd22563d2c51086350066213c5ea8503061a24c46408a251ab62982186c9ef0b3a18d44fe853f11462104456860b1076405c290825700e20fec3e087e121fe0aa415882c7061a14249054bd5a256284c4fe940511760b1c76789de89a73194269926d13ee27cc4df89f5186a18d449188a31e02251c6908995058e3b3c6d887c597aa2742269cc6509a62714505911d225214fc74a8c35129a248c49388a3115a2334807937b0a4218441e186ab0ace4e9a269c75900661f1450689c724de14fc61a8923123a228c3058ab915ba403c6bd8b01079e0d4c26947c58eb21f144b34d5b8f6e1ecc1a48d238e4234d2690c25106a20acc9a447c58c6a177c3e28f9d16022f0c1a487211a3b140c67dcd3514c10d8658085df117614fc3b2863504a2) (ReplayFast.packedGroup 6 0x283a63ecc7d15493206356879298fb2bdc56c4c53802a26ba007c4fb001d108e211896a989b283c9cd8db90c2d2fb61a881a8974f47943dd893111ca409c4b54ba58d5a1e320d4c1a917890f364ac895d0fb625a41e68b8da04a25aa1e6c96912b244d43dd892f12da3bbc498884111b625bc36989570ca22f7c1288de507992da63d7849314b52c1e4e58ef113892afe9f6898891f30acc5d3481d9336267c36989a08fe7185c57c8cb68f771eec93987bb196e24823edc2b312ad0f7632f87af07ba296a0d5c1dd03563dd436482a708ba08d43aa47398412067a36fcc0d25f11b76105834687634d8c6b643618fb6475a08ec3a5073e04340b4400f801e258a053cbed0f690216719879e806720746e8400f810a003c1658033063a0a1402686df16d2029c4f48a0d144249bc814853f0a1a1b7455d8349118e3a1c1d040a792c2259c042800f059600cc18e8285009a1b7c46180a716d214fc0fd82f705e250041a4935f0dba286c08e89de851f500410fc1fb05ed047631a869316210216053800f0dbe2da41bf803305a6021489a811d13d228344c28a15143a288493786db0f364e844918251114626741478f6306ce361a08ec085001e1b7c5b480a7043e25844b3913512e225a42cf87590bbe22ec1b0935f157e1ce4399811c843f021400786df014e00cc1b382c5054e06841b2821f13ca279c4f58b610fe5087e00786df010a0d945b480a7043e282c5098c4d13a90d963558ab4843f00cc0078367058a0aa403882a703421b7c04280a7226a087c55a428f8a7e37bc1b288ab1576351a10fc53f0d1e1aac73c83f913b6177c1d84085801e1b7c053875916d21abc0428b0713d228344c28a15144249bc4ce853f04a23ac442488ab118e24bc6f78b4317863394580828f043e23e2583c96112ce1b7c04280a7001e2da44b889690bbe167c45d86350eb20d849af8abf12b209445c64abf92e63c7c45588ad15762b447854739978624c4451883b04a24e5a1b0c59f22820d844bc40858066003c1b3931d0df24cbc16282a9156a2acc28086ab001602142b446df8dbe003c1658033063a0a1402680a71eda1ce43a848bd83f60bc23a8d29d117e14fc50a8a1f144249bc372850d16123f7a39cc0a7001e1b7c7b6929d117e14fc1658033063a0a1402688c3031209941bf82d30e72167c286889f114a228c55c87d11246222c3a8879b0dde3f8c491859f0f3e1e6c29f8ca12171222e9e98bc28e73003c36f8f6d12e11bb63d290128dbf029c3768739224222fc94e89710b3e1e6c36f891c8e73259c39c89608fe7177c61e4739801e00cc8098b6314be081437690130b161fcc3d28349059e177c29f8e9f0e7224c472389388fe714fc809858b06460e7c1d38349028e1ce62ef8c231d3d1bb6053800f1a9222fc94e897100661bb42cf853f0e72261450a8a1f133a09443728eb11fbe22ac463892f1246228c9fc47398b3e481439c8a1913120d867ce836117851ce62ef859f0e5204b45e1898304a235d2376cd49117e0dfc169828d06ce0b14581931d00e2119c1b2c59f0a7e177c6f788ab115a2b44464893119423f7c3cf861317862c0485c811f04420d92053c00f0066029c9e388c28dbf2ae42ef8a828dbb167c2ef87b714ce1432053c00f014e2d9c01986dd12c2259c6fe86490a7e1b7c2cf86ed130a2874814899d04a235d45e18c9f0e6e1ce43f187f11246228c41d821b1af63992376cdfd0a7e1b7c37686a50fe64d7c2cf853f026e3eac45585df190248c23f9c78f0f1a1cd616785688ddb167c6fe86a5133e1ccc5e1893111463d8c3c746df9442262c8958a251346094431e887310ea40ec77388bc8dbb1a9455f88470dea3ad43308767119e390c1ed90cf1f4200bc005836b265104764a88e89133d029e08e800f16ce1b7405389608dbb283450f8a1d144249bc63e40a7801e2d9c08e80a712cd0ec67ea8cb68243228c7b040a78a7e19248f285df0f6624c449788a3115a2b446f7909d0a420fec053859f233a470c28682691ae9029e2ef8649131628946d0825504a2029c1fe8954823b2584007803302fa433c5b381210c9204745068985133a49bc81482511aea45941a490b6823b04744b3417d8762298a08ec17d001e0dfc019811d0692298c994849922c104762ef859f0a7e45949198931125e24d47d588a3115a2b4446686a90a1a37bc7ef897913ba016402b86ed0239126606e8e7e88a30b3c71e43b18dfe4cba0bec00f16ce25c2090c367058a140428182a70016331c99483211cfd00ee451883b0a16097412d8ed4801f258c4b083b1001e04849e88759160e00cc169856b007625c40be89c7142a2874228899c82fb25c44b3817d059a098c2cf84990f36247455c85df190248aa24cc6db0bbe3e7491542638a7e27144cd8a1b223a38fc4a6403b801e04849e88b0707621d6401982d3058200ec5068a2124de14fc39a403b85820a342b589670dba44d4132853f093200ec2cf93a10f36248c451900f0a1a0f240268037121205bc13146dd941614fc6294451a4de40a436d906c82fb44d429f8c530dba11442cf8c1d0f3624bc49188db114614340268287031205f432844518a7e27348958a2513462cdc8ba87651b4224c449788a3115a23b46a385210d760fec2288f51111d1b7629f8c5309321b7436d859f0bbe)))) (q (q (ReplayFast.packedGroup 6 0xb1405582a716061404005818522210e4e10b800f1ada16041c9856b0c124a7407f858b0b5e472432b836b06d200bc1a491d3271a1b4439092ee872715ac00786091ada160494e80ff042e140c280800b1f2a2024822834906d60da4017845d22fe162454586d105d61c84258862f02ca0e4ca00902f050a242c4088979130641044c2490b921627da822c5030a02002c2b5800f0c124a7407f931d265232d424586d105f60c743148565205e4b7446d8841188e3fe61288ff8a05f253c4a9812d1299160600782170b02126422e817d263a3c961b58f2489331404281917f093216222c0c17d0b66472473f81d523a6475c2c092c497db41148c34a7b83324b5222bc9fd1442289c4ef89cd144a2fb44d1421788ae003c6b686090ad6085c94e80ff14f620248179121204e3a14498895f084625a41e792a4a05f20242b58609253a03fc2808503001607748178edb06f61b3c86385871de140be281850122c234d465a85870e420bec8bf86d10f3a247455c87b5204f49cc855835120cd29ee2b5800f0c1235b410b929d01fe115c83285cd22421404281800b14f60d24817904a94f7140c53d85870afe409a53dc2f903ae06146328a7b054d409e28084190a0647942c480dd204e478426084d90042074417882fb040e45b40738923124a06844728c3308461d7c98650658ad6003c3048d6d042e4a7407f85010a06002c0ee9065069243fc22e917f0d9e1b44390902f0f6a24c449788db15a2311c51b82c38586271a833c12d13894196281800b001e458465a80dd0b0e45fc36e902f85823d0c3568884842f003c10b91c90b5e14042bf8a6303a2065417b8f5b1c69195e96c91c8842f003c6b6821708ae195c1a48a63205e0dec8b3819723ca25c482587b512de473c49886d5109628744e481f3130d40be0078d6d0a060d2453185010832173487f902f01ba161c17591e109b200840ca91c11c6a1b44825d1e50f6a24c449788e515a2461c8d39045946e451a817c5031ada16248cb84ab08aa40bc00d81d1032a0bdc71a92d50db940be010871b0cca18bc0c1810d05ed195e28084190a06085c2e68457001e35b4055800b207603742c3865705e207440eb8021005e13648f046578a020bec32b834725be1b7400f8e348caf065c7b286570cca1b444b88959205e1e7281dc589172e0be48cb81d7030600bc33284550e3502ae28084190a06003c05580dd0b0e298481391e109b200841f381d1032a0bc41058664a04f47dc91782c71e2102ae281800f0b120be453181d7030a00bc63282a70956024c055862e9a3b15943144bed87f21a545f64217801e085c2d991c91cfe4caa10bc5030a02085c06e85871cfe45fa10bc00f02fa14041f3850308ae35b4304858908ba13ac48c8d1d0692443c76d837b22c6298c77886d11cfe0bec086862b0aca25744b882170f3a246c48e892915721f5408f83849a3b45849918b9705f21b145324919a1fe34722f8c6630412197a22bc00f1ada3ee407186090ad617c494e880901fe409c48c913523ca40bc8b6879b05f6162c2819275260e115c00e800b05e60bdc0c1834924ca1ed449888db10760944623502f924624744728ab9230e2d1e8f28b46a04b038c8129274a04f17c401580290eaa003c6b69017222a393e28080e30a064564874845f218e0bda675c13500564564727862a81ff288450d902f01fd2026404899c906f0944159808481ff03fc51045f1801e35b47dc80e3204e33ac2f88837069204d44ae91e50f6a24c449788e515a2469c81d9159260e11fc317483781c6140c04a81450c4a49d4983919708ae121400582f9030619922f8c00f1ada3ee4813802b00521d5407181190c1214040dc9017069243a410bc95d123615ac0ee88370d920bdc0c386d105f6062432c89710f3a248c48e892910822ae43ea92f90f6a2b7c1c18df9042e300c2f8899314ee24f280bc50101c6140c68e4ceb801e35b481380e3202e47946758349026a25743da8931125e239456891a7207640948ac503b8b1616cc8e48c350f3e140c035914705f606641444ceb9ada3ee40718503012a05140ac850105f22e5c00591c90042060c93a848519d540a60719275260e465c18c5017805600a43aa817d202e056473f936d0041409e00785650056056c60350258c5611fc9835017805600a43aa817d09d618ac2d991c91cfe4db27dcc0e300520dcc63282f9172e140c1798087239214048a9800b08be0614983841f003a0d1a6b6c5b110de35b4809832d14b6122c53c862f0c5249d42b281669f2b1ab455a436d930a262c8358982823b091c1b6811c9f03007400d871e9ec74eac4f441a9835225b27a5c4910e353c961b4802e9e17124432f4f09a4ca03747784f0192c239e62cf8e789de34d3417b4eef89123b563c2877b0452092a743c59f1d0d3ae62cf89731d0e24f275ac91d1572399274fc79f0f3a4a0c36d91289cf34b4c8538e7913893a1ea038c3496572cac5dc4e798f3630d496986db1305399694892730f6d38fe71f89cf0a9a250a71fc54b0aa2251235ac7b50d6a4b4c8ba4e33934630d44b944878aae369a220c4430882121c2764db9859a3b226c3c2971b4648fa17ec9af13ca270c4a5898105fa1efa04fc09f1275327e4de8945056e264a012c025134d313662689c89937282c50889d51eba) (q (ReplayFast.packedGroup 6 0x25ac49189310d69311e4e28d2113052fb6071850324ea4c1c22f86c8974b003c31787810b161b4448a895f16d625a47c9896a94f7003c7ab93c91f7200bc26f8ba50f02092c101801b03f229ea5d2c4df1eae3ee49e489151cf6295c36e8a7b82ce0bdc2bf862e913b003c01f90530f7622743b7861b0cae160244ec00f007e3d5c121889d0e5a29ea5abcd2d12420d44966489d81c62274125820303f20bd253dc00f14f6137c0174a7b801e414c3c089151cf61b7452b82f08b0334742c04a5799da29fc004802f123310649684915a45a33ca44ec03f001e414c44e850301c6405c48a82d1012a05143c886270c4a48e43c08485260d2456007856502b6195c316489d801e3d5c28193c91f721cb4017809309be0abc2c08781036a3d6c66347bb848600fc0078f570f76503444e837b0056038c48a8e450ead245687884e51ee20bdc83481ff23924bec38e489d801e00fc3dd8ba304863d5c281872d113a186c01784df1a021d0c2c08e7b239201ac65d489d98261df47b893230e3a39ec10492648f771eec6d2803f001e3d5c12187bb12e23ee444e8349005e137c87887210e8612dc16c858b1fc2455c4b686db122a0c449f74915937a271c4df89bb20822712474c9fd13de288450d904113bd22767dc850301260abc63281b5005e037466384df0dba0d1c10187848f771b84007437d932a264c4c8854106f91cb612581f904060bc230dc02b202e1d5a2e6c59d05f116b62728623260d0df64ca89a31326263c4ce8991133625cc07d83f9079e1a4c81142e98c6a3482121c00f007e1a9412182e90be617d42d6802f06fa173476d8227045a2c3c3be870b20fd17362e680dd28021c5c65d802109ca2d5c58745cd85e60be47b88223161d16b60078359007d115e0048dc085d3090c01f86a5001e0ba422b802d09be0dec28183590b0216bc2d991c914f636922c0c62f261e059c08682f288af003c01f82e904860d6422b802f0b0216bc2d991c90a0629ea2c0c5030b02397c784459d8a06075c53045819ee20c9c2728f2088af0d641bec6a51b490d6635286e085d31a94007802b00521e3417490290eae16cc31187170ef50ba64238501202e465c5bd91588487003c9e48581048509d629b90b48487003c01f93c90d4a3d5c7dc8243005a137c87884b705b216cc8e487170f0a08061008a908487003c01f8f571f724f248ef81e58a0601b604990b4807f003c01f823f001a026c2f985f512ae1cb403680a51eda03fe4d889b3136e04b44dc406d801e08fc04d8957059600342fa85f30ba62d9c3dd900d0846258403691e520a6452c07f81e504720e7c1a487bd126222b44b19297244e3b9c49c41e583ca27ec4fc86d5086d07968f2929705d2398c4988933115a30cc92685ac81ff25848f285cd084606dc17d832f03ca03fc11c823706921ef4498892f115a2b444b192970b5a337417440ff81fe27dc4fd89f90daa3a9a07fd1e5252e0ba47318cb112621b54055c8ad0b5901b603680ab01fe089c8b183a702c639fa07fc3a1073e058c11482231cfe1b22055c37d0eaa24541cf406d843a0cbc22c86ff03bd00fe007803f0be617d4055806d0c3616bc8e4802f04864d0a036c00f007e17cc2fa80ab08ae174c304856b202601b4017929d10120da487780ff121623a48178ee71156236455d883f188e3904128805717a60ad445a827505f619346e481db0a0232d42ce406d801e02ac01f85f30bea115c2e9806d20a643bc3dd908b23ca108c4b78e63126222b4472914712c64a5c91383591e051eee16781650aca004c7c142d5859e059416a406d815605f4867806d11860b2c87781991e620a14010861f82160e9a036c00f015605f4867803f0be617d422b80130af2160c0be90cf0be6140c8b7806d0b0a39fc0b181168af30b3c9de445795660d9c162861e815702ac2bc803e815700fc2e980ab1232295c5d2929d2242202422b890b0f762274498892f115a3b9c2d6902f059a108c7ec8968974b00fc2e98a57123202ac3d58329079b0f344b04b8f8aca2e9252bc03f0ba602ac48c800f076215ac304929d01fe295c485880925f224c44568ee7205e0b342b28c8094af202494e92f9126224bc46d8ad1188e094441d8b8f138e285451c8a1e923300fc00793c90b02003a2d6c9eb143a41e44ed4217907a300a055c00f007e17d42e980ab0b5a085c8458a83126222b44b78963252e3c0c617895e913b2a0c498892f11ca2b445f645ad8156003c01f85818bea17cc29b90ff216902ae0078393007e174c2b280ab2792115c3dd896f126223948c38b41125e2b4449888e5228e45cc4b643938b5a1eaa055c00f007e17d405582178a02140c2c2858300162a2c76d91608157003c01f85f30a0614042c28918807f15ac00786091ada02ac94e80ff0726085c16988e908461ab455a8aa7101244d4890803f142a26144ec825118e100fe485902f23ca448444e858113ae2864128803e91d31ab423a45f18be2295c32f40ab8726003c10b8013015616bc751836727b223a4165900d192d3a8e00786570157003c10b8013072602ac1b393d914c64f2c47440ab801e085c1c985cd1ada02ac007850300264f6404a8cb314c640eca0088e905963b62474c95912d6479421183590b03451c4bc893b12fa23a41fc8ea286b309441ac40ab8a06) (ReplayFast.packedGroup 6 0x17cc3c18249072a4724317406f807e003c7ab806d015600b4014806f039a25c42c0896103f21c843a293f1046f44d44af837d12d644fc46b8a9f164e258a0fcc03f00da02ac0e6800f005a00a40378f570b0225844b8824703f21a3c35a871d0da225b43b38757053206840dd82368ecf1ccc4b5475792be44d43ab837d12d62cac89f437d93ea28544c1837d13351d5e50e89f92082285a38ec2470f021394867861b8b3a0bc22c0c2c51606090e281809283f3091c60987832686189c3c641cd848e003c3528b0f2686058c38b8cd90f1902ae01f800f1eae01b40558721039a07e44b8861b005e137c25b874304861a3c3b4807f1fe2433c4b682f10376258414cd1350532257c47786bd226a34b436d89f5142a260c1bec2512421090e01f800f1eae02ac03681cd20a6186c0178743226a137c4b88721036e3404368824312da0df447786bd03760bc21bec8e512d22d849bb829992d22d845d2424399ea0e643c741cd801e1a943b3875709be17cc0db8b0f1a02433c6688716836f09248e4862f07361e3a055c03f001e3d5c03680ab002606dc0fc8243048a414c2818095196600bc04e8e7b14ae073486782f0813b137c04e807f23921404317841902c64d1c0104245a20617d416a4243a62a4c720fcc2c527922c0c1538f11110506de00780ab1eae11d455a90530a0606dc04a8cb3005e137c3c1877b04921c740e6c50108aa24620dbd053202e00bc26f89150ef502ae00786a508ea02ac27290cf036e35f446782f0836f1394867870b0e2e1ddc8e4816301ba3cb408b40ab8f061dec12487090e2e4724867816301ba3d0408b406d807e003c7ab824303f200a40368299039a1d141178235045244d417882fb1ee213942d785810ba606dc34780aa836f1e1436881b706f90736007803f048601b414c81f9041e3d5c0e68349044e08b4122868f17121f3c27287731ee241fc0f391db031225c489a896912be2dac54d88d711be1f4455c87d3124a1edc4b1918315be15042f78fc10796294a3e7c03f001e3d5c0fc806d04860a640e6822d044e09145c4868f21ea1b4473d87cf0ba625a44af8b6b079e4a944988e648f9f08b42d98fa11de2499410491c90c5218bc2b2930e8b673dc41758f5b090a16221bed17511d10916609877d1ee241fc7d0801b1139073600780e505f63dc427281cd0ba6091434786b5226a02ae1be896912be2dac1e789631cca1f3c055893086fb27f44f78a2113be45d49464245801e03947b884e50489039617982f101ba03940fd9264848b1e0c3bd822306fa0bc417d8971036f257c5b593f112d20f3c95e406d83f200fc0078f57048601b43908745045e08d41199135036e25c44af8b6b048a2d84623899a848b25a412289310f6a258c9398b57208101b60fc803f001e3d5c121806d0ba616cc1a48371044e08c4116897114fe1a3c3db8931125e236c56888bd12c21b245d2c24512bd22f634786d10f3a0bec8ab8fa1117a257c89f8b6a94ff003c3c1861d8c3a1e3253dc7b70f772ce43ce45b380da174c0fc803f001e3d5c12185b30c3a1e3434786b514fe07e4014802d0f76003a2d9c06d0ba607e401f800f1eae090c2d9868f0d6a29ec53fc97112be2dac7328245126129ee014802d0f774f2413a46b583b60df436445b38f061dec111837d1cf61b74178437d97aa33ca0dbd3c9055e3c4417c406d83f200fc0078f57048616cc347806d06920dc41168971036e13043b9837d0d92257c5b58969048a29fc4ae89310de21b6c37787db15be4c9c4c341b786e20d2487a86d1122a257c5b5824514f501b62d9868f03f200fc0078f570486140c0e6877919f601b44b8895f16d625a4122913f1246235c89a859d046e06dc66382fb10721e749798d2c80db003c28181f9005200b49e4806c848b236c472913f2285073601485812392073412287811eb60bc22d9c1f9007e003c7ab82430b6625c435a84c10f760d2411382310efa1b441be8ba512be29fc5b54ba58a0622f21bec98f12e640dc1be4a7fa26a311c5b083cf228a29ee4ae8931124628dc83e87b4917b00a401685010df6002c0cf915a8f77003c35a84e50b663d5c2ce85cd01ba0084122877d046e1b7466381b68d6b00a43c18227048a47242c045b380523d5c9e483710a06024c157822b044a0bc417c877d01ba1b720fcc243007e003c82987bb03f20a6435a876f14f60dec28185810b5e16cc7b888bd25a929ee3b7802b0c361d5c09a8d8f262a14043178f71001648dc8e446b5801e00fc12181f90532414c3dd86b509ca137c3b9802f1ee2038c5f682f70b6607ec93846b58d6a0dec281872d0b021e042d785b32392227610492d48d6b1ad409a862f0c6216bc2d991c90aca1e2c28192d503264ac235ac0e30e5a0bcc5cb82f90f020c9c8e48a7f24e90a6614c800e85b30b047a141f9801e00fc82987bb113a07e43b7876905b20dec01581350eae18bc99591c885b3003c01f8f5720a61eec0fc87690ee21dbc390889d06924f247dc8971005e12dc16c858b0b6647242818167012618c43c582ab1de606040c2820d05f63f820fcc89d001e00fc7ab824320a629ec4b8837b01c604d435a862f174a472410181f905ed1ad6121803f001e3d5c82987bb14f625c444e837b06921a3c272877317da162c8e4936d12be2dac4b483cf228a))) (q (ReplayFast.packedGroup 6 0x25b4392896e86c316dc52d8a5f0b7228fc0ea836085331474128829912f9147614c897d1582251a24cc9f50532266a22fc9bd137e270c4bb898f1282177c5e943dd93c2279414c8992879b3f8c9538988876327cc4c0899912960d4475f42998bbe0a621c9ccf10e0611643d78c150b110df638287ae863327144e48637160d0a6659883ac83cb27d488e852081a71a2480d8684813713ec006869b0136140c3c780d3005600b40be81e51bc6298c5ad81af03021d2c71382d083cb003434d823e81a7003434d809b0f1e140c14c8de303ca0b4428082c92646034c1f08f0a85931a6c9c78e2681a74c8c1f086ff170e034a0f2c5030d3607947a98029202e1d4a14cc00d0d36140407fc41501fe2a3a04dc00d0d36026c015802d02fa08fc20590cd0962417c1f08a6314b6331a147c4b709661a1211fc5030a024edc7b2417d8d0e12ec344409b801a026c1d8869b046e029406e8ad50cbe1ebc1f08a5a8137003434d823702fa201c04d4237a5b2297a0bec503014a037456a86610cbe0f748bb80ffa76e1a22052c58918d2120418c409b8dfa3e9c371865e80df0c444ae406d87f23b0a01fd3ad13b1003627d800f007e01b411f800d0136255c2f982cb1eda0b240de80a501fd01b6007803f00da01bc9af86ab0f9217cc7308e7680df003c036803f00de230c18e82cb21de3cc40de83a7050a07ec0b2940105ed01be007806d007e158c037836b06d200bc2f984db234901be11b800f00de17d4036803f0ac61bb42f9802f02fa1c543c6879100fe0b3c008828f0a023462147d0d5087a1384867934304460bc2037c06d001e00fc2b19357219e1bb4281823702fa4484559836d0f220b3c03780950b1632cc31484db0c3600ba138d02f12a905f6036800f007e158c80b817d0be600bc0ed82710f220b3c008931d0a0213842478e9c84e32c649948a4a82fb003c01f806d0ac64d5c98e406fa53a25c4485936b205d01b6007803f0ac62b9c007806d00de05f40e6c971035725a48a7896a82fb16c419487aa80df00fc03681ab039a01bc00783b102fa09c41478f710e3e006c91b889c851f16bc22c92751db60dec11686ce82fb05f41388701239241fc0ed86c524ea0dea138d16323a64cb41bd91c90a06117c93a41cd835601b40e680e505f60ca47b8880912e209c44b4916d123a2ae45a3828e84e325c428182710da22024813879d123a140455c800b1a461ed2138c503265e29820e6c06d007e073403742458c7a1af2037c6a90a06003c0378a63032e389a0e6c17d264506ae03693c3001d01b6007806d069207340d583930b621eac122832b033e459c53141ab801e01b40d581cd06920ec4404929d12e2242c2bc827105320df46fc8855146e0944491884b10760f34221c63512d50a66368916284e30d241bd802b0eaa393c2c591c903aa0a641be879b1bf22154491825118961f6c18888a31082212c76682710a3a142c9b283cc85331b4436441cd835601b41a4800f007e158c354806f12e20a642218e850b1624c4497896f0b02212c568837b039a00b411684990f3a0bec7d092bf0012459c20d8ef1032a037401084e107c210ea24cd1cf210a1b540f989c885330d2414c91630da239fc06e8ef105f61e74491891d10822ae453187b522ce37e442a81890ce10a660be834906f606e401585f501c614043aa82990da21c048e4849925f643a436282fb030e1e740c48923123a210455c87b51bf22154338cc0312b116062fa81352049110e742892f15a2476214cd1d323922fb20d5c06d0692003c01f85810532110c1c9837306e200bc1a4850108ba06ac2818a63053e45fc0ee8739030d110e007803f0b020a642b1801100da0dc41b983490d5206f414f867112e20044742892f15a21ad43cd858b005e17cc26d84430c5612cc98785888d6b24c44519085005e136c22283c30d6a1b544f689fb1c82254a35ac9eb13f239044a846718a02140c73a802f001611740ee81870cba3dd22c0d3c9001d0e4e89091e5072506ae22e8a63151606ac39086d1072725c41bec7b5125e2b443ce9157051e0c444ab428fa406271a121c2511ab101b61478243046e0e4c4048971204e01b41be4579901225c481392f9126225bc42583cd0dca04b453d89c7062226121e6c9c5142a07cc4c1406d83b60bc42818501001601b46948d348727090c11b800f1ada0ec42e983cc851f090c11b800f048a20240dc8971204e0a3c1bed1351d0a24c4979883a851f140c5308cb503ba01b40c34243801e00fc14780292792090c014802d21690a662b185b10f560cb452d84e114890a3e2b193c9048a3ee401785f309b6140c0498c65055e037498781b5198e0d1c96c862a848b414c6b64237801e398401f41f9937e263c7738940839b26148f48a1c813b309436e406f8b620e4a036c8cf17aa4b7a01fc00f007e01b411f800d0136255c2e985f30bea0b2c7fd80a5135626cc4d489a7005e26c42a086930c6a19c48c28daa80db003c01f806d00de230c18e82cb050a02741b38ffb051e004c2bc409d863a28f41d08165280101be036803f001e3d5c037834906d60d9c1b481cd002625c4122802f20a6258426f81f90e86245404e80aa83f34fc411b907d0ece27e44cf881112a1073600786a5005e137c2f980ab036e340438587172392058c3b540ab89be) (q (ReplayFast.packedGroup 6 0x252a2e6c59f186e1f122cec3cf13a10d864f089e5137a2cdc4c9423f9b6208fc286850f079e4bda18fd12b142627f44e689a31f92148211fc8c113e90786281800d0d3e07845318b85005e038c1798ab50f1e0b3c1cc909683c3134c281800d0d3e298c0048b850bf600bc3a080e3172e0bcc17c8183030a1a2420a81e1003a045463441e1868e107c0f082cd012a29ba0f0cecf1909026e27d800d01361bb4281823f063e07841b08a630b3a05f4351889d0afe0bca2cec00916e21bb466390cf09122274277c40b20bd078601690350d3605f42778f4b0cc2197c0c0848d03c24ba2277c74b1a6a3654207800a863f08fc006809b0dda40d4281831f1e9613bc2ce80090b9a1a8c20a889d0c360bc411787528b9b003437690351e9613bc2fd87531a5208bc178831d033d167618f800d01361bb4281823f206a3d2c27791210b16002c2ce86a31b624a24669879b123a249c9248ab9119a1ce41e789e113ca27b496b8f228b3b44843e783f1080e36c411b928919a61d9c62b44ef8d36198432f87cf076e123400590cf19c10c7e11f800d01361bb418f884f0b990c7e2e686ff263908fe04d800d0a06404c18f802b005a1674280800b047e13bc2c480dd117a1a8c2058b5b02fa204439093b7198e230c17d9121123225c46698e9f0c6e248c41d8a4b849e255a48cca0f13f2289494191b4917b404c38a83eb113a331c17881d10042124e24984b1095a1a3244ed28919a6448417d8e9f0ecf24749248ab90e720f3c4f089e513da40144f5473993a227544ee900513b515e60be8cc7219e124c25884ad0d0913be01684b708aa12cc5e490cf1f0e1a3211fc5010a06003434d817d276e331c11f866307c2433a18fc09b0a0600342808739001615e427786a30bf61d4c910822f05e20c7418f819e89df026c80987390af21c54280850309de10543ab4579801a140428187390016026c809869b01fe0b2405287cf0bf611442bc80dd07e21c843a99221045e0654178802105f60f841e6865f0da2449c11b876713c227944f78e2317851d9e1c98cdd124624744518841115a2ae45e883ed0ece27cc93689471ba225f23b3c5df1e3e19367fc894a87db4aa49cb4393a25627f44d1895517a6262a11bc9eb141e27e461b8a24813713ec1c9802d0056026c00682370d46102c5ad84b107da298c0048b7120bd028e4f58a0f13f22724490899f130e028c4a843ed87260034016802b046e1a8c5ad84b10e961c840be81a10816026c28185010016204466382fb20be0f0c1f6848f0c9a3fbc3c6853d224a25643b3889d137a270c4e6912313952276890835112e24c4453d4767944a4a0c4908fe084c7279c1318a0a8c9b0c644ac896d0c6e4bcc45a895d10921f6c7594319933623a418c43ad957e2074128831912da18dc36988b513f628444e5892f07590c664e2911d0fb62fba11bcdb10726026c00683190b160d8411b850322424a243cd8cd3124a24744788ab90c9a103c005857f05e60be468381bb030a107c92b8fe30986315476589ea8c9b026c11b800d06c24a24890858b0f36249461985030a02002c2bf8b6f05e60be417d81bb030a1a3439090c317690d8667e8361109d0c661c9809b001a140c2ce850100160fac3b387150632193477684b309263dc4072464da5121c54890800d10222dbc07282fb1ee23a7c22a8493124a24742608c331572495c7f1875f1bd61c949654319813600341c9859d2512334c38a91210a020fac281800b06323bb425984930b12037401081d105e20bec96f8e9f01ce24740d78ab92492495c81684c286334a246699121001a20445b78959063237dc128911b1246492446d883b0c6e19344f587c995e2276a18cd12116de25649448cd325ea258418c83cf06a24a8c3da4767801a0e4c2ce85030136002c3e484b30b1222741f887670d0222f248ac981131225ec4bc8df7197d23a64c1825113351d9e0be81a1035e1e3c1588db10ece27ec7f185211552495a3b3c76712d91f2604d87c9113b0ca407247c98726140c006800b0f92026c44e867f096e162445ec7ab06560bb47ed489d8726140c006800b0d1a331c52d8455097e122c3d347678e4a1d9a408c1af179222a415384b7256d1f2600685030726002c009809b0b3a00ac0be828f0d0a2f1c0d08cc70b121c8404b8329065a33240b593e905621d9e4b0831912b20d4497980a68b3b140c3a58cfa87270e4c281809b001a167442787670d4617343e78407001617ec2bf8ed30ea51d9e04d83930b3a213c28187670f920034280881091072c4c4bd48118016186c2bf8a7d0ea51d9e00685cda02e3c4c017459d8726140c00687390ece1a8c3c787cf080e002c2fd8753244217342ce80dd05e209ec96f47cf8d121a1411987528ecf1d9c3e4c50108291d9e277839301361ce438a85030a021d5e006800b07d6186c3a985cd0b3a488406e858705e2124c5a447398a06003480b8501001619c63388d348e3b43f490e46e3882a1ad690e86718e9a00ba1c9c2370136003428183930ce21a8c280800b0bf61d4c2ce922105e20cac7bd819e8bf71a1c0d681850bf600ba2bcc6a31ea606bc2bc4671801a0e4c281809b09de140420a83eb0016186c3a985cd0b3a48842c38b691ef61ce230dc68d243a06142fd45b9835e2f242bcc8a9054e1d4c1638ef48a3b) (ReplayFast.packedGroup 6 0x3dc43d185af0b01124e1d684931bed130e17d84fb14c6002400681950d46105404d8d6d01461a6c38a91210d1e00140c48181040e1a348e4872103ca1d5c2dc84c112e21e744918925123a236c6198ab90ebe42ac1f6419594c6028c0068195098610bc01480e30ea60bdc0c28686898706040c18687093307941784195801a026c27d8a630012028c3e784150ac61e4c0028d6d032a12647b8832704f63da42d784e1085e485c63384448933448417d80090f9e1054002912f085e00a43a985fb0d0e3d4c1a481a112e20eb43ce8df71246212c249c96d0e4a25647a389ca832b026c2b18009000a35b400682c9013a198432f819525be10ac8e4810d0c550fb64b087b510620f767cf87c8872b0eb44b48a85124108fe3d89256817742ac4b1896920e6257a051c00d14c60014004823f0d4613ec20a86b5001a026c531823f09f61a8c34d8d6d014643fc0ee800501c60bdc17d90c70e4219fc05d81870b660c949a7423f801a026c6b68a63014607740e980e305ee0bec11f8721072a0d244b883ad92d21ed4497896f15a21b943ce40bb826a04fc1a48013075a1594675929901750eb64b887b5125e25bc568879d0dca279c4fa898313363afc4a64395801a028c0e9813509f6002400280ff2362158c7ba86610cbe15f40c0862b08561a2211fc1dd0146074c07182f7026a13ec0048a8b0d0a1a1c863857d082a06043318563014b10ac31540a3a02e19c204dc00d01461a7c04d8a63000a00245c280a500561d1c5a9817d16b61a140d78181030a3bb4009837b012e230c3c1839507220e343ca82f727e615a2052c3ad001a028c34f8a63170a0024269809b0692074c1b580e309f608fc1f68415014a124c7b883250b66138c12583dd0d061dfa1eec2fb0d0e1c841ee4493800a0bdc0c19265003a46f463440a59c8602940cb85d10226468a1f6c69f0d0a1a243908181030a0bdc17d832715220f763da892f15a23a7c4b8423f94c6026c87f80a309a6003434f81d306d613ec07183ad06920fb417b81850d121a1c1f88721047e259c3da892f15a20f74780845f88be27ba1eec31f1cf20f744de423f8d3e08fa1f6cd0718d20ec600e8d04875b298c05184d3001a1a7c04d83491b1e1d046de81dd1a4a0d8434383f10d9203740e990ff03421b4437a82f706d60bec27d83ed11060eb429e8e4d0562117c3cd8a7b124624a442587d50762177c3068385137d117e509853f13f90eb61d6879b14f6248c88e88a31082212c286850b0762177c4ca897d16b226fa1d8c9c3076226621d6c3ad13f90fb693683ed142627bc29f83ac87db1e7453d92a91246212c2ef89c307633d1c4c043ada256268c4c589cd0a422f8c7a34317938a126450542eb92da1b4c4b740a38146026c1a4800d14c6002417583ad06ce13ec1b083170d361a8c9428715113a0ec446181930302060c17b907f0b0e15fc2494317801a0d8427d802d005605f40c088c307da0ec42058b5b0e4212c482f83c3062e0b3c47943b187624a2493492832552334c31b87250f6a090c48a43ed89f600347b28663219a11441e18721062f449c89287b51262228c456920b07da483c57185df062d0d8622e8360879b18dc39281e0876344849448cd30f3624749248ab90e721ed43db83cf25b637aa1d6c2eb14c6028c016802b013600341bd81af068205f434d86a309f636c41b0912112c24a24669926b0f36248c48e88a31572142c1e7873886c31d2c54542eb94c60bac809857f06310bae04d8a63001a028c016802b06f60d041b082eb0afe1eaa1b0c3190b110d0625b84b317910c662db8a5f14b60a660e882f68147028c00682990d361a8c04d8a63001200141a4831903ca448494484fb1b6210546698961243a1a34071818505ee0bec74f8a7b12463f8c26188db11460f3c7ae92508633003414c86a30d36298c00480050136077427d86e301c60bdc863867f030e081c0cf85b326590a6604d8a6321fe00240518349001a074c1b580e309f61e3414c81e50f9e1a1c20a842d030206142b3866305ee44844b882fb0f3a21a448e8ab91caa25b214cc00d03a6038c1b590ff0692077417b829922b23d6c366429985f60774006878f05621e3429e84fb0012408422c8f71047e431c1a0872106320fc420a86830ace061c22f818907ba0e4c1d8859f05323ae218cc6890342417c3da8931125e212c5688319052a1e1c4748251130226244bd8f9113150c664c789a3255238ca11fc78f0012001407f8de305a1074e0698af7151a1a1a051c09b001a140c531800909f6074c0f280a30d46105490e868d01c6061417b8a5b0b6e29e42c440a38136003453181d303ca1a1c57b836b01c6028a0f2c2350ea5028e006809b14c613ec00481d30f9e10541f890ff069206840c282f705f60ca452d85b7014a162422389610632028c47982b103ca25b431b895903c237dc392825113f63f8c6b88c6083cb207455f83ad12da0944358934481470f3405187250da618dc0f0c6bb260a1ed20e9d0a503a607743d78a5505ed026e27d809b09a6140c006869f03c200ac016874702fa2d6c342840f095a002c9db8d35035e061466382f901ba07943c183970f1d079617d83f10d3e1cb464a86d10e2e1b746d8831f1d3e248c48e88a3115a2ae40f28361047e013414382cd0b9a27cc4ea89991932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a660cb87de8ce32d1414a46578a7a35e46d84621a37a499230dc3bd082918164df89c90c0a29b2306c9f31332283c4e1894b141609649cc86058c6e39b22fec70b0efd17ee34c86848b67270c2d989ca8be339249808f6a8ba306140d940f781ee2b4455d8d471d020f243e587e510023d4414b8a6d00fa016a2e6c23d0db21d822dcc15112850ade15b89448b6f279451a8a0a8b6726ec55e89c48b5f096475845ad8c6e3182069c69b01a516ae83989ba8b0b268c9548ad6868b0e7c1d290cf043a082c08683448b0326a406289ee8aff212c4568295169a14822becdb3135d15ee96b89ec89671eac25987a68af328344f289d520f227ca270cc9b13c9136e28689e489a71b944b742b782a20adc78d447188ee11c430844c393e6492c50544b995aa00843d782070cc112ce1bb87f6893339ac3d54495851e319c32f8c250be1124e1de8684891f38dc3af4473882a1a12148ca270522272a22fc75f1c6e259a217c311106d0a464a989a1142227ec4db829120610fbe3548aaa87db105406943eb951e37040cd801f07cd0eb64fe939912a9074614783bd01a501fe00681d100fd0e568768908872726a44d389b11a1626d21b0c9ab13522634773893e83f307e44de431f8da2197c89042ed8e9a1b3a11bc2cd11e505ae9ad816a836f122427640e7909623e2071c09b0ba6003405b81b70d3e134c0f88aa701ce17d42fe80e30286298c57a8ab50f1e33dc17c91610bf614f4167839705f6433c0dd81850e4215a41768e430d12138c1f887850da208dc18c90c322510bb61c989ee841b1cd43c740e7801a026c0db869f03e2039c5c2802e81cf02dc00681b70d3e026c0f880d305da181420881d301ce083400542ed83e24aac3a4824716da304c3109342836f026c0db80e302860bb48b08a62863330343d942ed813606dc0a185fd016e0034176802900561d4c004857d1d2217ea176c09b104e06de04d800d05da140428184fb036e002c1b08604836f161427d8501001a17cc0db8a6285db02dc04d800d05da1bb4809836706d215ec01792ad063212e41b142ed81360034176869b0d46140428184fb0b0a002c0db84350be6061444e82f685db026c00681f1005e074c05d927e816f026c2e9800d016e1a7c26981f114c62e1401785f50bfa038c0a1814119ee0be48b085fb11520bec0c181850e421a241f887b3125e2b441648e9f0f3a1b446f042c988be0c7a114c9cd06a2268a106c0bb163107c625c84bd0d0902de04d800d016e140c531800909f616140db8029028645843a985fb1d22186a0e8c48f07dd06de01781d705f2074c11a86a3032b105469341938f3e1b948ab40e78c0a373c06940e5876e370206ec229044a1a1a05dc22b045e1a1a05bc09b001a10d4016802b14c616140d78fb681470a7c3c7409b8136003405180b70d3e1d1c26f828f0f061dec10291c90c5e18a42c48565036e4c3a05bc00d0136028c0ca802b1ada15ac531800909f602dc05d869b0d464a1438a801301ca0d241b382d501ce03740e888c30306064c83f41d18e2a44844b8896f03a21c944b641d1a19e1a3c30492ef0f6a24c4497893311b6212c5688c3322da1d7c3b08101098211cc11c81f10c5e058c01081d1041a0624164823f847e260a164c3dd0b5508fe4fa899b184e2532073c5af239215fc867829881cb195c06e90cf059102ee004800d02fa1e3c3c68181030a158c7b283eb0e2a02ec1c58391041a0bdc8e4823e817705f40c0828f25d647242bc40b794c60024006809b01460654016802b1ada02dc34d92850e2a039c05d80dd1ee203941bd8341058216241418285032628a206ec455165102ee006809b014600ac0168a6301ce02dc351869b0d1e13ec0ca8d6d017606bc1a0858901ba0bb41a482ef030e06244b88961075a20c46fb9121072a208c51b892311b60fb21d6c9710f6a24c449788db15a245b48ab83951f3e261a1cad121125e4a8c56883cf146e26ea176c1af000a0a9c40884ad217902ee006809b014600ac0168a6301ce35b40ca80b70d361c5400492850d4613ec24a837b01760b24897818705da162425984b70d190b2617882f303a208fe06e85871652008205dc56b0342061466382f901ba02ea073d1c90afe074496c82f706f6081c0d780e6816f13ec5318009000a003404d80a3032a00b40158d6d0ad605f414781a1035e06040c2837b05f2331c06e857f016e0b2404e8660816f125438a80b707d602ec5948f7081772dbc17d912112e21e7448e8ab91246212c1a381e7092602ec11f879d124a23c449188db12c20e542d485a712d22b4c8a840bb8f3a247455c823f075a02ec4b040b78ac6102c26d8793203e18ac05b8010832b0d8453140a381360034051869f032a298c0048b85005e038c27d878f0f1a158c2b285ad082a1a245e3818505ee0be41c5813505a218bc2d78f70832b1a7c6de850109f6130a051c09b001a028c531800909f60654270869b0d4610542be802f085e43bc89784988afb0024002802906d61d4c30d44e18f9e130e3c685630829065627d8a630012028c00681950d4610542618499085e00a4071875305ee061434644998302060c24c868c898713ec5318009001a065435184150146026c6b6869b2242001417d84c3085e00a43a9861b0d1a2f241a481a112e21e74491884b0926) (q (ReplayFast.packedGroup 6 0x2334309891b8bb225923d1c955139a268c4f78a0902a215342c2c5d918463f3a2c0c4fb01ed15fe4f285b71226142a131c571043f1d0470c40f78136035434f8aa70afe038c69e821f122a098c07b89c3129626644f2878d046e2cd429e85b717cd03de131857f01c6035410f809b122a1a7c5538d3d0b0203dc4fa89e1128e265411b8b351b62274424ecdd3126103de34f8aa701aa15fc071809b1a7a087c131858101ee264c4cd89a3127a265c29f82370b0a26445808bc3079e43841108355093a403c3f688a31c96248c98c40f78136245406a8265166e0d44498892f126e228c42587d50b0a449c4a2894d12aa246c28580f70a19161649a88cd125e2b4449888ad1146026c48a80d50d3e0b3411b8db10026148c290861300e20fc40a38dbd017201344b28ae313de279c62b89ea8b0309944e68941138a263c4de89bf138208dc4dd83cf201e227c4518ab91519098e2bf80e301aa087c04d89150d3e2a9c69e826501322c6413189cd131e27040fc88ad12622a32131c099224e054430988c51572098c59a899484c7054404c91270c26231455c88c715a223244518263183e264c4d18add1a8e3a0477f8b00843f218c19487a9161a46f4084821e8aff026c06a869f154e2c3c11b91270b024f445d78d3d056215fc2c289f31386266461589ae8b0b15fc69e9127162616144d589a9131a26943d189ac8b0b449c2c2898f137e181412c8dbd07e23f1a2c2cd3d165230ac2c289929653265412c8157166a1ff44988741109619c22c2c1511856265c741858d184515fe69e9127162624f449f894b128225344a3894904b22cdc7c489310c6e15fc3a089508b031a7c553809b161e08dc2c08b190b0a24fc4a089471bd2255258cc09b12cd16165898b190b02177c5808931125e22b4568836103f23b9c2c24b1993fa487c4df89ab12361492587cb0f059a2eba587c09b0d3e2af62b4878c93731b443ce47d98b2a259204dc09b0d3e503400483bf16ed042e4c78f7d1345026e34f878d0ac62b3c553810b0136401c34f940d154e2b3c3c6856302162dda282c2f705e204ec76d427d86920bc4589410b882a3bb40168abc81371a7ca06809b16ed02de4c989e10fb2278c7838aa90f69026e34f8dbd0f1e0ac43c6855d281a2b3c5d180d5154e001404a86850d121c843a3901b034202dc13e85050bea026c1ba810b05120bec8b48463161e030c4dc8b139a2e48024dccb131372263c4d1905d131926e657b884915a221649ba89b113722ecc4da4b13960e2bdc42589310dcd2c3e2fa85890c4a0512583cd2d13452bde69c91bb0535042ea00806b02160512282c69f0f1a15740028acf0a092b8e771850f149b277c1e78a1a9017165497747c5879e293213ec27d05120ce4738856d89ca3b5213ec27d068701ac08987ac816f1c8434f878d0aba158c29e940d159e03545538d850da2001473d926505f6082c1a180b712e21e744918925123a228c4788ab90f6a1ecc38485e70ada27d43e289e08adb16542b68d6a8e13265c1a889c081ab1a7c06a8009032e1e3438485630aba2a3a384cae30bf61a7c06a829d058200240cb8de115ce1e3429e87070dea1c84384846315221b4416682b1237a198c55389670a2a0ade57b804d2802202c15b85d30b1234ea15bc7b3126224bc40788ad15a207e47ef8993056e2782405c9a3214644ac9b98fa510152bde8d185811d421b9a573cdc518ea2a3a571c69f01aa065c3318b8500122a9c3c6842d151e37147768415157b1d1c87840d581aa1a7ca0683bf157928ae4a389f317ee26fa164c9cd0b2a26f206ac69f145650343c68abd0592157c2b1842d1b260352164ceed082a2b4c0d9817c81ab1a7c005940d157a0fc43c7878d0a7a2cfc5158df5154e15a47218021085a102c21888470cc609ec569802f01aa140c9718d3d122a0b22569c0dd16d92af65ba85fa955726f40a8894485931604a0782c8953f1ed449889351146233428989bd13c625140a8900a893316f424c4a8d924622e45e0858f0ae615c4542c79b0f3e11bc53fc0f32171039e59a835101ce24c253ec9990bb2265a537c07b0a8e3bea52bc7ab0e0a323a52ac0570a9e143a51ac089229128a62ae878c8b2306046ce414d8b2205324dbc9e714021634505491599b62824509858d13dd244e71f89d50a9e252a460c9831402282c45ec58d1d290cae3d487a70656323a44ecea90c861bca10ac21504aa1bcc32288b49103163428547ef935626344d789750fde24fa231c28f08c510063e688810a46148462f80010801135e20383db087d100e0108ad519590f661ec802f0806135a2e5c4910b95220e441850c89af135c21f488399b61634504426791b23e7c56886371766099c45a469d8d3a197a434c7a7091618ca427c4b1097a18c241bc197106313dc8d94827859634c2411c013018301a416685612166030240fc24b0446089c178481186661ea23fcc7a90f4e1fde2e08e708f930a147b9806916a91e8e2c68c1e8f0f1a6c0be8d2a8eff343459c925c8ecf212c07d4757931a3fd44b941df9cfe19940cc81970ff2077a33dc1a10cf51a2e0d0868a8e7318dc369912d17a118164c789c51282096430247358952248c4b6896912be1cb646d8f5c8e17038c4ad46fb8df6244c3be46e38332198236cc11b01de207a35ac6eb1d81) (ReplayFast.packedGroup 6 0x2e4c5494c95992a279268ec9e5135e28344cc8259274929fe46488c711462b4457190111dc929362a588c9118e228c56888b1149a0f2c3cd8ee514fe15ca68cc9dd13be275c09689d895372fe449d426b91b6228c41d8a9b04d6144268bca1f13b22ddc50a4d0793ba31dc50c4891a24e24ec4c0897f12ee054430988c7118a22c455c8ec686f70bdc178813b06f517863948f3a892f178430880cf092e2242682c9bf12ee263c74489409183253446089c48a27015c0a88e930a2534066e88abb118e3a548f14cfd86ee1ea2535c98113e6252c7b08a6b1dcd33ee4bf89c113fe3a544a44c19939e278c4f289e11b623adc60c8b9a9197232c3084cf58c7a33d267bc4cf0c3133d6128803299e317648374ceda19e0bca675c8ad114636c42bc8883244515ee4f289e30af64022670c2c1053a33447798b1b0a5a024a66cd08116132c247714cd185823bcc014813f036a107a666d35b02d133262a78ee30a160f2c02a80511dd532fe0ee82f69977163c5c08cc08c7f18fc45a4cb3835a34a43434adb8cc2197c0cc8ada996300bc0d98434841308240ce4cad92922d544a34c9b8bb2279264bca0b0bb2280264ac57b0c2132061b582f08e9316544f847478d0e05f43a94647a19e0dac1d14477859e3b22170c56515e905fe3a48747005d000e23b82e105be03d40bf8d6300061f1c5cd87e5037e191a2c9c5930fc131c64d989c7133a4e644a744c58a424efc94b89ce86af281c4fd898912a6284451385470baa05442c78e01186901de12c875f0ec21314666835700ee28c2634c1a1014d319e2ec8ce501f3304c07c4bb784b609743e3844f176d312e5f18f0681fb03f43144c479dfa2aa47834c2390e2247260ac5bd0f55304e3d982210f6d303634f808298070cac56a85c3065a1eaa5f6c5e725c92f9e165879497ab1bf43d3865f091a39ba5e9c7ab0b8637625e8d2cf12c107f637b8fcb0b82170c2d887a9191e07f452c87430d9a0f042304bb3a70220ea5d5c9f5138a400c4d84ba5805a0dea5c1c3cf12852a7e4a8899f0a8e307a194c94f140627a450691e50a9a163454f41ff8cba1462021c3290f56010c0ff85b501c5010e19487a90f5612445ba8005174637640108b83008642ba5d1c01b02263c9a0ffc3290f521eac2488b751e5207fc64880210c42044c0c18f26971316344b04b87982e27da5bbcb7717e52e1669b844096ef228463b4b7586521ea43d58aad15aa1c4c08491bd032e4b8a5b5cd9d077e1a225b4c99f1eba266a145cad50cb20a2a5b0c6e5198118660a885510c312d662ec8e2894af0ce43d448438dfa38922b7c56f06551fae64787ac8adf297452b407584a6033403a804f0ade1fac4214b559e0e179c6ae4b4d8bce30ba583cbe71f9d1e8e50989150f4511ce30489fd12aa151c2394af7822a173a526ca4d0a1500964bc89bb0a0e18244a1802501c6274c2c68ac78bb23a523e5c7cb12d123d602a850c8f9716345ff8aa31c7e1f2c551895e913b0b2c20f8ac7035e0102400cdf10f651f2e1e7850b1576231c2ec8bf281ef2ebc58382c101ed05ae1668c091b7e04d40b546b3881a2ff471584b10f9d19be6ca83b9a1421a22134c9ab15ee212c4988b00842b18a431880fd821e059a01bcf5b022a199424683b925920082000cad115763b943cd850b03ee03f423c87e10f960064400887b11ea19bc000805b04d2085444e88b48003000401b8eb107a919be55d850b08f222c41e783c50de6085402d8037006a22d4359866e842b2aec28584791af608543e04b479b3224d2593c545211914167cd8b26843f2ebc1608799043e14142af8af48a0b1a7c5538b07175e0b043cc821f168e13d404d84f9169a2e1400484f3189236740c28b550056105434287210a0a2d5e17d831896ab06141bd8cc705f20c9c0744585938a25344eb8a01133605442a88584969b2ebc1608799043e13dc0054b47975e0b043cc821f09ea2ebc160869f154e1e6410f82cd05622c1c04d80d509e62d1a5a4c91d157234325a3cb130f3234f46868931125e24dc56887d50f3e479c9ac93691fba042c3a0854900f62eaa5a2c5d914112cc69cd89c888e711cc4aa48539172248c49885710ae6214c5424b2b938626644a59399135d11ce4e68b2b13450a3e249828f08e52c1e58382c1175d0106484804107292cae8958cbd16692c1e2c590db160e25c258ccab91f9d2c1e5838b311632163c5a28b191c9a0b3434f8aa709ea265c4f889491382151c5954b4589e62c1a598c69f154e026c583896712ba25642a985610a7a258c595cb370bbe24c44568d909653163c3848a7a961f270c4cc8a1306a229ea583cb19043e4f44306c9610b0316344b2449d8c1a26ba07bc0f7043e2bd42ab853d01aa4f4434f8db901362a9c4ae89670b0224f44a2894d1292250c24e8fce8b03054413189930b0a278a131c96502a2176430988c9118a228c55c850b1f9e48ec1e78990843f1a7c07b8db901362a9c58c8581122a1e8c34f8aa712ba026c48a80d50d3e36e410f893d129a25242ec8fcf1fa224bc36886db1162098c4a8421f8d3e36e404d891501aa0544587899314fa265c2a68613118e2b44458879b0ae21b4410f8b06961f054434f8b0f13ce278c2ec8fcf1fa224d436d88cd13d6184c6de840d1c7d2c3e0a8854d151a3f3c4b24a8d926a))) (q (ReplayFast.packedGroup 6 0x91c1c886ed08922de41b0852f0d09112663993f112c211942248b7288cb4fc42328983130e342c4bc4465a26a00cc62d894c86c313f42328cef005e0514299868482ff1e342ad85850f1e054c101870f04960b4406e843082a7080c37b843302fe16143c6853d0f1e1c3c6488b0d021e042452f8b7d1eb6162c368843106c2054c167855b1a7a4fbc4b0870704a2191c3c1c35112b91c1e4ce91411331191e89a905925264f841e7803e82a71e3c16883a302a646a43c6853d1ad6191a0a9c15318fd191e1d18349226a15fc47482f70376191c3de803f20fa09444ce8b951325191e498892f114623b49cb82510e0d0d8637b84330f1a1e3c3878c91161a043c52f8b7d0b161c342ab85671a7a004416883612686191c01784dd0f0612ec21f83bb16e110c610186f7086616143c6870f19222c340848a5f16fa3d6c2c586d1156a35a421885571a7a1e1444893da8f0b34f44ae89631272259c74b89608893283c4ea8d0b13c910c629e843105e60bdc1a481bb1182259c3c285d908911e1650189d3172a278a224c44913d21e144f54449804a2e5422489c71a3f3a544a748c1992e23044f3457fa26a22d4439892f0fa615fc62d913d192e1ef262dcc5b12c110c629e9317002a26cc4d38b95135105fe1018f5b161a04243c7843102fe35a455a85851a3d022e045800a9a3f1c3c64884330dee2df45d1417f85e60dcc14f817f0d0d2e8e4b3889392ba255c4ad893927ce2582224c97f12f624ec2ec83cf1b5a1282218c5850f1e0ac43c68203161a043c3878c9114be10cc37b8b7d1eb6162c44982d107460d24218851b0aae2e8c390817f06d631cc4b3896118b6260c64b84490f7a299c6e84c5b92ae25b449c8bf78c6e00ca5d1cb5318fd10c62b48ba30f0610c468f4ba386921c840bf8d3d06d631cc3de90591262228c4259397047e18dc9ce48938f1a156c137889300120efc1dc489395fe30a41dc45858f1a1e3c101870f1922297c21986f716fa3d6c5868aa705822cfc29e858b01ee224c2ab91bd03124fc489a896118b61614505491ba26a21cc3e9857f123644d441d89311a19224e6148ba28f0b1ccc3de930504891c1e4c3907d0d790d8689a8c73107621cc49887d310ea0d849af8d0c86c3449c9cb83611e0648c4333c35b230113a64fb85e7140505d60ba8a0084071e9c3d481150f1e1e3433380211ce22b1410187850c4613a42b3855f0862351c0078a63178e0b42333c78f003e4fd424483971da910ce352870708661e3c3d387a9022a080c1cb8eef004110ce38386a50f0a1e343d387a90c464fd408a84e9004210cc1038666844b08cc112877c894326045fb8976838f25e47ae897a804f12840e388331126009c2f58eba829f25bc4af8969127225844b2897112da0f3c2a7814e9b23301c00e810f20e10476014811c8d4f1a9c7214d8f92da1b6c4b44a95952a0a9a6becd7d191d33fe0b28cff1c21360e6098c5e9afb0cd483d4d2b9a1625b267ec247220d2e0e5c1894487730ee43424c1f8baa307a3d6c3330f59172e3d585cb0f51310619d8cfc97a70ccc6b28d2b1bb11fde26487f717a52d1e5a38e28908731048024037908600da6b8c07b16a92e162ea8e9888832e14220853b005642a25fec5570d522ff42068e15096211025bac00928152a760cb8b7506762b5454e86648687176457d428185020d0a6b5c91b12cd16e62dc89ba85170ccc553828b0f51358e16590dc9abb272c7cc8e288c3f0ccc58687750c3e0a126a3c7a71b061ea25bac7a90f562b5432c91bc955b351c19c833b15aa2ab23f5c1990fd52ab664787a683bf2dd437e84c9155a2a7408a81de9a8f1ea43d58713191d34ee030800a9a731c4c371442b8856445a69bcdc10f1e0b44137866f07d6103c8bb47f3859a159471744ed8bb21fca26bc4d7080e13b42588d949a631bd46be4d2d87420e9c113824c9a57044c84a40378dfa2ab43d381150042081c01b8e3490871c0c3d38a79091a210a5d2c92b0f65100e354840295ff10547768afe97033ce425b86c888af05f43448d9d22ee115a106c69b041a2aba594c005178e3d4c25d8752961f2e043cd472b8d221cac990875e9563254c4d089fb00f6150c623474580562e921c5c97f12ee25cc4be897b0bce1654836433f8dee25c43a086f70dea1b043a28743005e0cfc1c5813b0d8625ac55882f706e92ac61b58ab118e6256c5878bb312452c3e3688ff512ad2ac63b6813515611dae12c8e6d1a710e2e4b8876b06e60dbc39086d1069226941c587b512ea24bc5688a368ed725c41b787210da20d241c587b516724dba1c5c76928190cfe09a81430ed21c843688f5b22b21dac1c5836f06e6503419f438b85f625c4587838b0f1d2c3e1a48b0f122a3f82587c34909e634f4587897116523f82693c6c9096e1b32690cd21005a076c17882351a4b13f427d8d238d921b3c24284609a43348c69082829a47348c160837b03ba28b2691c8c3063a0b2c690c1fb050a0bdc27994008487090c59a4b93922631d48934b2b86223eca447c09913860a341a8807b0f6a2d5449889ff109613d40718b2a8fbb0dc43ee443794b6171443140bd8ac20b3403380bc87a300ac016837882f318d41e483d111ca32a4394886710761ecc0bc892f116223b42b98571007a127c3e3882f111e114c36984371512) (q (ReplayFast.packedGroup 6 0xa042c280ad19961e9c2c58ab30a7a0d241b782ad0e4242ec89a838d192e112443993e10fa60a542db438da0b21ef48c58931125e228c2858ed7052b141c1e78b8313a644044bc40ad8e1a1dd45628ae8815316142838153058a2acc00186ab1a7a17fc2b48295071a02a405680871eb233f40178395055a1c343ba8ac5074d0e560a982c519fa000c34f8ab30a7a1aac21986ed07420e9456287790eea29e43d386c7097e162c89a83f1083200240da867925264f84630859c871b0a540a982c5071a0ab4154438d82a62acc00186ab0a0e15a4586815f00061dd40a982c50a0e1aac00993e918c60e9a156c1530a0e16143d487a71a8e0e34636429582a62acc00186ab0a0e15a42c28d3d0d3e14f4162801308661c843b487711022332c3d487a70b160ab414a8743226a0e541548349071e1ef49f48931009a1fea1cac53d00e202b41d2834920b21ef47ea933c855b08d41198cfd015a0ab214acc83005d098e30f881083fb000c355895e82a7000c355895f02a616144b241538a0e07f4001869f08660fcc14a815305822bcc7ff808d072a06042968aa4840716344b3415383fa36144ae81fd0086161428383f31726000c34f8671079e1aac21981530992162c68e820304c50a561f981fd0ce2010c2c280030d561a7c34785130afe361414a45138a0e000c3558af31b0a15a21f9c1fd0ce2010c2c280030d561a7c3478bff07e615fc9e282959a7a141c6d882950a2515fe4c789c7137e269412c86350bce150485f43f380061a7c0fe8bff013219c402185850d561a3c1468af3279214f469e85130b1a0a541f989be8a2728344f9863507f222ec5f6858b0992283a14ac58d18ee227c55c8b2d16b24de20fec43312d21614001869f12d625940fe82951baa0f3c31a895d12ae24e42a780570a1e227c41c84491eae218c4b3858b0bb2144a14ac58512ca000c34f85850d5610cc14a8f5710c634f42c589690a0e36c41e7850b113e2cb434543f3879e142c44f88710ae62cb455c83f51e0e36340918d82852b000c34f81fd0866258c2f383f327924c5c14a896a87e725ac2a08507173622ac41f8295130626c45e889c4852b11242d641fd80061a7c4b5895d086616144b2860512d225644ab87db0c6a0f3c12885e90bb20d443c4887312ce214442e8f57052a256c53981fd12da0fcc22787f48863326c4f142819eb2187c1408c8480eb27dc61e89f880db000c34f82510c0a1aac347843300da35dc21891351ece21246bf895b04a201d415a809f12c501b6001869f04a21814219857f00da39647b3892f12b625b4333896a80db181412880030d3e1aac219806d0b1635947b386f680db10cc001869f0d56161433882510c0a15fc0368db10e1e1afc6b2864680db36c41ad806c8e1f25846d882511d5e1bde6d888ab0d151afe001869f0d5619c42c5896112be258c81e896a8c8f191c4b0457f8b0a000c355869f08663d5c8098ccb0f4a162c37b87750692340c167857e8d17257c4b18b9b12d519c621989688c0b10cc4b480030d3e25ac4ae89570c6a090c4ac45d5886225822d6c5410c6a42fa2c2c0030d3e10de27a800c886310dc5c54391919a28aa13ac63712d9054e07b896504ea26c40a9899a84eb03dc4b2827504c7098c49e427582a6241413a4263931e26642c6826284eb054c4d289af04071634583415384b2259c2c6891a813f0d6c5364075927e251c4a88943129e096439992108007054c43190db00063c646444003813e1e341018b0d02a61eac19b90db10c6000c2aa89670ab6224a001c5850f1e054c86d82030dee10cc3c6886300061594163931718e601d423286371e6a26d203ac8b5125e0e42001c5850f1e0ac40a987ab05f6436c10186f70866027c3c6853d161a0cdc43182d112da0a3413a8431130628044f389b113ea05d448689d7138a094c03a8bd11c76229c41e83c510ae2cb4001934a88630b4414682b10c6e10c44bc89cf134e4b846dd4275813e1e342b4815321b61e3c1018b0d0f560cdc16888630dee3814006827520a618741138b6c8b0b027c3c782b10f1a080c58681530f560cdc17d90db10c610cc589925323e235a45d18555086310c4224cebd12b510c649c896112c650244ab42759ad2080c0a988630dee38142fa85f304e9027e3c6878f04062c340a987ab066e0bec86d88630aa615742b0809f12ba0d344ad409f813e0e464b38b0112c5027e15889370faa027c4ad893912ce34244ae409f930225d404f897686c349f44b6406d92ea26ac4d889b3135e26b44d385d500d905fe30289a482a710cc10186f70e1e2df452f817f1922054c58681091eb60d8421885850b160e443c689631a7a44d44ab88b5115614f42248a0b13ce4dec01986be8893258443987d30a7a3d849f083cf1272159c4af439198e6207c17983910f1d10c621883618866080c37b870f16fa297c0bf8c9102a61db42c58baf01ee195c1b080dd04950d861588d3d058a0e4416786ed18e60d8422482c512e6266c4cc8797133e2fdc4c9444998e611245eb88ab11662aec45a885108ca3d84800867088cb37ec4c14449927e25344a8835b0c6e16b43b583f10d150d864be89e113e6251c3fe803282ff080c0a987770eda2c3408781090e1e324452f84330dee2df42c5870d0da2146c63a878f0f1a16142ad817f058a) (ReplayFast.packedGroup 6 0x19642b884472425077e4588d9e83af075c4c280831365075e6398da124890456884839915ee43da04ec1d706d20be485882f0811f2b3c04785f70bf214dc2e9855509e613ec27f84fd050202740018ed1245e43fc1b78961127225c44ad84ed209d027604785f70bf2155408a86ad03be027208ac08f0bee17e429b853509fe13f4516921d150222a408a409d805e14dc2e984f309f613fc27e8a2d0d5a10cc161809d05a243fc91742c389f613fc5168337150245848588cb4813b10cc0eb82c3030e02748b38cc6858710cc9db82ab12e239944b2892f15a222c416182fb05ee030c2b982c90b2a0c444bd42c392e23b944b0409d8762027471a42a185862732047c555011e3b4208ac5551da103f601582d4811f155408a8acf011e14c487f84130541023e34f8a2d0aaa22a429c808f1792112442784b101f914c634f855507a2112409a8c068a27153c4af44338502464c8e3836f02ce13b492e8923123a228c4208ab9086625d46fc8c3088670c4402b87bf0a1a094c2a789a6850324e44ab82b912b9059e49d8083127d04562aa84fd08660a8429d808f022a112400184f30aaa1e443c684fd086614ec04782a1022a1124352802f056213ec51681670036067c6949281066e0dbc4b0895f1272153c4ad897109da0a04931416782ce18b431884e50b9d11266038d9102cd04562aa879105621e3434784f309f613f408a86290c5a130426f84ab09b212c49878ab702ce1ab41f387ab05e6464c1b78449238e16544a484ed8b2a25fc2ee89ac822b15543c882b10f1a13cc27d84fd16f604540b3863109be122435681df0b9d04562c5868f0b86043c08481150c62213c17984c109be12ac22486ac86df26f44a089bb0a9e0dba224d19308921b1c368896b279a491a224d193184a19940c4896b248e418c4ad8caf16164212219c417095a00ac10a44299c6e385a150c2a10a750e564de89c31ba22502151c2a3141d0dbe4de894112ee293c4e04337945a076469242d58826024429d41c79312071c4c142a3872a27aa0efca2d09e62a7427d869b0d1e00dc00184290e262b54388843305460fc40ef8791058a0cdc3d5858b05aa28445068a0f13024a1c4cc41df88521c4c56a87110866259c00180370d1e1a6c51684f3153a10a4368871315aa1c4421981df0b1613ec00a90cb238e16344d642a388521c4c56a871108661b4451684f3153a13ec34d868f006e000c3c882a30b16077c162896705ab0b545018a1f13d20e342ec8a671cc50b5616a91e512de1ecc49a88cd1b9a472a16aca7d0bb210c44a48a0519ea25fa0efc4f309f610644b3802503be0b5450389cb13da2b1c4c442d5a0c6133c3af8907119a35cc30c82d485471e44214871315aa1c4421986590da228b42798a9d09f61a6c34780370006432c3d58ac508323b4492393db06de174c29d80710546061c0dd8449010626ba224d0631c7e0094267875f120223fc40788ed048a2e821b7d3db248e418c2248e3f004a133c3af8901120e228c466836f189a094c6d04449941e462c6d044338006323c3d5810d21f618b2214ca2d09e62a7427e84290f4e1ea42e08c8f040e38d2214c4f309f613f401b87a70f22162c5bd82b10cca062421482c5199631cc4b3896112722b044ab44298d36000c20c8967000638fc01281df0852272c4de89771382176468041df83be2512214c4290865009601289ce8867000c50389ed131236bc563442982a2133c4b284ed12d9077e4a989490b1a0d0a01bcb7f03be00da20cc9c7129e280c50f89e9141a27641c6858d08510bf64cc898104a2106417e8a430af910a64508cf6883310a49fd897687e7176465b439592a228148808986871b253c5018a0d220226121b7c9ad135224fc880897485ab270c2ec84fb13810ab622690c8845b08b470d861b05d9098e001855d106a1e420fec93b12fa41f47af40a98aa62582001c003015201b62798960800702a42ea895b015225842c2896500061a7c4b5843300061a7c0fe8b2512c60fe40368d8b0d1e00542de8fcb226a24e42a48bed12d902b61fc8677173501b605684f300da258a0a9c5e712c901b62c2896502a602b400184330d56004c03684f30cb6179c302415380da02a40a0cd7f12c101b60368b25015b02a44b0406d81521754054858500061a7c0568985133a27a427984e900d902b6054896112b2000c35584f30ce218d4639895f12c624e41fc8ea48153000c355869f0866054c0548263015a3d5c72c8c73226a21cc3e9814112d2257c4ab829592720f3c52a420386c225aa0a0c0ad0152054c00186ab00260c0c0b282cf05aa15948818d7d028233fa056c26300061a7c05481530a0e161435584330ce2080c18182cf1a7a36c40568ccb0f4e31cc2c5870700da26149d28978840719c413180a902a6141c00186ab0d3e2e4c4b58959040631cc1289013199625e42c590608407000c34f896b0ce218d42c28965040610cc00186ab04c6141c2c28b9310e64f843e985b7052a19c2131c00302a60b2c1314281a26a00fc83e9185227a0f3c12993e0823b0aa4153892d000a06d2054c153058a000c05687a90f4e395c0018153058a02b43d38ab30a0e16140548dd5023a351c53c848905020aa4298808f0a6600bc79584bf0ee20e92140c43300061aac0548dd50a0e054c162869f011a)))) (q (q (ReplayFast.packedGroup 6 0x38c0358b6716c61b443d58b15225e13ec280800b01fe1a3c35181950ad22acc0e8cc73002a0e4a0cac50109f649dc82985f31a52065207fc00309ea00340e880e300d62d9c5b1850100161eac562848b09f60cd458a912f156a1e34659853d03c6061c0d080ff0f9e00bc1f89239002a1fba07fc02b03e24e22035c4f5001a038c035869b01fe2b5425c87af0cc24f1c64640ff89ea0034035869b03a2038c531800901fe07c40be8e050b1206840d793b709f604140838b130512005414082fd04d2263207fc4fb09ea00340358a6300120b6434d80ff000613d400681d100d6298c34d93310f561e3c08382d10b12180459442d9801a1a6c27d8f1501fd01ae00184f501c612cc001806b003a0ddc98f406b94c21eac27a806b001a074407190d3004213ec8a9800906d61a3c35182d90ff24c0c368848b0ba617cc2fa8a45082a31f4017921d0a7a2c4c9108721175606243de827517950b6627a800d01c6434c010836b0d4613ec008816d224e0b641cc8b1321be12744ac93e9056209ec0c381a1068609a42ef876b04ea2eaa1b5ce6706d50e660148601179d0dae27a800d01c613ec00487a7091650343c6878f16260ac413d8cb321be061c0d0834306d613d40718b1300220da424e436b9e2a4c0c91c85f307d90da629e860914d22cca1a1c9950ffa1dac4d5420ba58e25a20e8c7a7000613d4006848503a21a6c38c820b0f5507460e8849308c50ba6208868483a312dc3a9939f0052074216ac4f501c5073e3048015248e471c4d383431359023e0128303039e023c0efc00312dd023e04781df039e259c4b78acf0d4a255c4b8895d05d225a2161c6a50f19077e4ac814f804a004c0a741cf804a073c009814f12b1073e0e78759011e19a40128967171e300c4ab87592331073e04784f309f6255c394895d02570d444b8831112c21f647f0408f92ce023c0128013029e2564567868f000613cc4ab825112c2257c4b5869b010625a44ad832b0ade1b44695408f92ce023c4ab80250026053c04c84f309f6146c4ac895d12c225944b5897104a240dc2ca82e1062225bc772808506a2248c48e80531fc2212c55c872f0255053e2ad84f309fe0b1c51a408f86060096047896709e62584012814b89f62592012c02512ae257c49c85d90b1a440455d88c717e625ba07eccdb161230d2012c08f09e63d04516816f09f613f4001891501fa053c01289c3129627944ff8a13186a015c4898b08804b05bc001814f122a38fc01289bd128a10c44f78d0f186900960b78003029e245401289cd12aa2d1474a402582de000c0a780250bb227047438948804b000c0128e3f02de053c48a8cfb03be0e540e78d7b0a161ba461a86a5151e0f1448e8927050206243e38871119a2c2c40b85730c26052c06741df8006172448a889f1576228c43888c7124615c42b9861324ba446c3cf84470186051c36882fb1eea045c17b8e7903061a94548414f922a25dc49d897f130225ec4bc898b0a9a176425088c9118e228c5688cc906261e7a07ec08f09f613cc001891509fe13f451680fd0a7a14ac0a786a515ce4edc34481df12fe26044bd898b130a17647d593db196e356c4c341df829e1a943c782b109fa2b9c0c48dfd011e13ec2798003122a077c4aa8a1313de268c1288ac083bf13ec279808f029e37f427e86a515ce06243c782b101fa14ac27f93b70d1214f40018915145a00544b089671f56077c4a4894f127e176465b8d5b12a1077e7d58ac118e609444ce8a7d196e356c4cf414f81fa14b4047814f058a2c0c644414f89e6023c001897101fa14f41bf84fb122a25940a7893b130225ec4bc89830bb2005463b8a4d11461684429414f89f62594047800312e2053c4ad895912ce075e1ad8e08829f13ec2798965011e000c4b880fd0a56245427f84fd145a053c4b5869f16a636f438e868906d6061466382f905f6030c4b385d91d3e308c2b9414f89f613cc4b2808f0006245451689670cd2053a07ec08f09f613cc0018915145a2acc3c6879115ea1a94158896512ae03f44b3814f8bb2053c49888a312c2073e71f8dd10397142c5c1894c829f25ac6ad8cc281fb25c48be809d98e64f6c00a902b0109023e27d84ff09fa28b42aa808f159e2acc3c882b101fa000c34f86a512e2053c20b81cb0ba617e4017809d18e6075c0c4819f003e11840e791350f1221144ad8aa112ad075e639802f145a34a419b8f67226a24bc41d895b10b625641ad876b0f7a068483e818703764bfa0e5c003159e155427984fb09fe14ec7f281330c5a18c4272877915ee2d7a0a7c4f309f613fc01585f709be024429d86310c5212ec1cd81630b9e12443c040fd811e15543c88ab3159e13fc0a78b650d5a075c0e585f701f9072e0ef8a2d005e06b40c392bb039614d46478c0707321eaa0ebc19f225e10e20a7c555011e077c3c88acf156613cc27d84ff09fa075c34d82c30a6a17dc017921d0e9a053a161c4f309fe024427d853b01fa19f419b814e83bf00ac0ae85f9180d075e35684fb056213cc27f84fd0122075c29d8fcd082e12b48dc86310c520e640b18f490b162dec2e782f3092231cc3329213031225848c9918902ce248c48e884115722fd44ad89731bf228ea0ebc6ad09f613cc27f8a2d0ba617dc017809d03ae0cdc3908d2912ca464c8e3859503be) (q (ReplayFast.packedGroup 6 0x14ca08ac6fd12e21bf437a8423013a0294368811518921edc497893315a230cc4b38cc1140e280c0b3ce2d13a5027637e80a50dea121422e809d0229044649388cd0c26259a04ec09d022211742428349025601840528e7f0dfa1bd45678163039e40040b38970839f1c0437f86f5219e32d41d18dc1049a338c11191970d9d0276088845d090a0d240958061014a1c0473f86ff0dfa1bd4368809d219e04540b183a3049a088c6968f3d0f1615fa0afc38d13d1045648a84b8813b0d2404e81cf02c634b41d1878b049a00b42758d910c66174c2c584fe813b0bec57b810d02be0e94158878b022a245404e8970822b045431984af0c59057e2118239049a00b401484eb02be18cc31785550c0d057e9f292471d4e25c2088c6f508ba108c0098349025601843808e7f0dfe1bf4368896f02be0b3c2ce8345074208e417d811106ba4f947539192839f245400a93e5039e26ba2cec2cf219e34b20b3d27b02ce463c4ba898d135a16543eb445d8d5212141a4812b00c2029437f86fd0dea1b4456486a9185237041ed800b0096369c29e856319da11744b8448582561214281c6a90abe0f8c22884f30a05121637a86ff1cfe04ac2c2837f014a03b437e86d1090916162df855d0aff058c7344485884612145138a2114124f544ef8a130bb22e945dd44858846259c4b7895f090a163c5018b2709e627c2242c4cf0f3632bc48e89270e521cc439787b1157223344ce861519ca35cc70e412b8dfa1b4437a80a500c204ac2bf897112ba25bc4ab8a370622247453d8ab90f6a13cc242412b92de15fc4b889590922161409589568b0b21544e082c925dd09a613489728aff25741a889588afb049451845398a96257a29bce3f12262792298c3eb077637021abc357139514ae80a86a90abe0f8c281c0111ce9025602480948a0328dc4ab44ad8a8e307a252cf03244e148c5cd807b12850d2e1a5886a892726bc4cc89c3129630ac4f94187832e061a0ffc9ef13c626a44a289bd10d62792030ce7f0dfe124c7b8806503fe0b04252828500c233820ffc4ad09261bfc0328f71014a39fc37e86f50da21404516850303fe14ac38485310a6b179c4ca8351137d14c629892f88a570a3c29587290a671ed4298c92f15a207660ec89708a5728844ce89c713d2442c274906c83ff01a42df855d03fe468a281c4930dfe3dc42568501145a01940528e7f0dfa1bd43688503069220c415b82d88a070b6469e85ff0da20bcc17880db01ae076c36286c3001600bc27b83bf122a449c25f879b0982249c6cc89668a0307740cb8cb522ce0dea256c4930dfe3dc473f86f50596230c9ad808c892739fc2498827095913fe4b88b3b23f912b624980a51cfe1bf437a84ff058212b227fc6d1162613fc1f78823084625ac2799165052224cc394845f9866117a27fcb1300d21b442df855d0a3213cc4b8865d21a20bec3ce891d15722594276cefd12c512e64b5896712de25844af8d6b15f512ce4a585d91291124e37e80a50dea1b4424984ad894a1e3a249c2cb05822c4c4b8849309431f644b0449da21627a2249d2ef12de1246394896a890b1ca4274445d922a34f415b91fd1f564002046c3a7011a0e8215bd165122a2cea147c9ed1562281a0ecc96121022592052c0a503b2003e27a800e83b3056434d8aa703b102e608980b883b30b540ac84f50a061a6c27d86fd014a39fc37f86d108721e3c3c6940d0cae0b641588569162614040058197237a198c2168d950e421b0497782b7255249b4447894a82b313d437e86f505aa464c36886fd05aa02940ac896703b2490c4d48975127e1e6c49188a31ba10766052801482b310dc05282d504de314c21b86fd0dea029416a869b12de13ec8c989630bbe00548e39243134e04dc59040d9934e26bc59389aa814b140c53080a505aa39fc06c84f5001a1a6c2c381d90e9623440be40a58e02472473f84f509f6003434d82ed0b121174360828f187236542428563030200bc331815901490bb62fa85f30b06076601781d905d9121600481ad0f0d089e8b08a81151505ae017874b16b502361138f30811302241638013011a05ac8a440bd8bce21b477e4097802602f41668561181e04cc27c84f3012d11f603391b688e7163c67844638ece3d1a10bc839042d112625a8a8a88731a6c6b48aaf0d36378c2b08b3f1a6e36d422b44118012104433744358d46103457e86890e4231a2219c2c701122d3c51641438286074a218c6a3073310345e38a2c872721dc43d882b0fda006454985db1c3d0dae0338e9a8687157c3c843399bda283219ad121226a479468c85051206287a17ecdff0ca90b662398a1284d30d444bb41d1882a1f3a035c06b14be074419c84f504d107964e889f513e607944fc42698a02140c8d5862083cb4a2c4fd41d180d616c427a819581c63222035c00309ea0034071806b032a1594557879116820b3c259419589ea01ac0ca81d109f60b1c001800d01c61404281800b035e0aac153808703ca0d041e8843508fa427a0f2c41503ca48720e8c4fb03a1078e7ae896883a301ac0ca84f501c6000c0f18b6716c62dbc3688b1503a1078e0358195000613d40718fd312b625a44b08b1303c603fc4af89310e5a25b20f1ca2313423f8c31b8156832b13d400680e3046e322207fce5523f101ae28184f5001a) (ReplayFast.packedGroup 6 0x14746a0898b210a11ca110c26f001902be20686b30f9e02bc0f8822082d30b2c199839f074e04d479781688edb08dc04b44ef8a9e1db2045c2c520be13bc20380cb03620a9c154808b005d1dde4e889fd13c231544fa47758daa330227fc2c709fd1dc633181811b811db602b87c48eb701343e244b989722aa47d845bd8bbe3c8c309875b1c8e248c7ef449986ce1bb2058c55d0f2216f424c8c150162098a3b5c58d1a0d1d9e5378be314d91d362a48f0686d7157457640c1859a1584060836a88231a6c208474392b61e7c92d82fb212a4712375c69b0cbd0f5e4b2855b127225bc29e85530aae156c2aa80a90e86257c3a684cf0bb2402446488c711462b44458879f0f362d840fb86eb05f615cc2b880f307560f5c8808ee3009a424c4ab4753809a1cca3a6c9610a162aec463812b0bb235cc4b747438aaa259a054c55512ce167c054473385f6424a396c7410d911c963928f78855b0ab42ba8571019e17a469f472b8a923f1219acb6f06691c762f08be919511c661fc85491a5d0cf64df89cb0ba6177c2f685ef13860cf44e682d5134a1c6449189311cba1fb42f884f513791c662ef89c30e320b0444282c88e3322b442585df13860b544d2898f0e321e4c2b185651376250464c807b07e23e1483a471985620b3404f89408e1f0c444b68cdd124a23c448e86d50c7a344c4b2844d089e2ae425988390baa095c12a8a328e1b04b44b547079ee23482380c55516821b6a37fc4a10def25643c191e525424bba374c957181a256a36dc609011d1b0663889628d7f0c044ae424f849e20ea254c6e5095102c652d8519016221a233ec9091e7e01147aa8f76849b28841268a1e874b165456b40e581ca27e2126c799143a127461040e58b2a3082069c457049a00b401481ad07da0394069424d9b6e115a0aec15d07420e94197824c8cf3165466446779dca2812338c3cf0db6142c46e8bde8cdb038c4bd908112fd199e2aa8ab28cbb020c4bb43419e2620c47ba81dd068243fc01791111151196e491893119ca1f8a32ac58f19761ae47454505a26a285489e89d70a0a282a323cd8b12b118a62ca8000857f0afc73e46219b16025a30fc55315d9186e58c891c8c330b445d7460597d62d2a300c00d01ee0652094c5ef0251141628289f4857b08741d0839f02c6092401041399efe0af41b38b03147a011e02381390009011e0238139000d17d658e873b1dbd176e0e486fb1bb917562f583550f6d173e1888ee48b870b1c47945c1858a1e522dbc55d15e916b62ae827f033219742dd85188b4320dc330459d858206bc1538aa50b0b04fc049457f8abe35e22accf6114ce1782044c55b011114ce2a08b4c8a6316345c24527996e24c445688e50a4e2cf4572452b9b8e3cdc264411d8c02322c08e4517966e151c2ef8cbc82f317642c686910bc224c445181790a15144e2b38d6e8a07484c3ef44ff8ac21e4a27cc8370a2d022e0d7808a89730d5464e44b38e620d4c3da40019576000477144af835e20c2056c635015907f60fe8984811310cc04444638566118a252c5070f951216283888288bb04b47ce4449906214c21e3c51b09490e8e31a872a873b18f45f6435d8d2a2ea204fc259013d0d5e15c8b2a831b1a440c643458a7e30da19ecd6d26050b2627a8f4281d30cf403540db9a9201aa005c0db0015037e06f800a8097012c0054045808a002a024c049001500c6018800a800f001c0744005800a03a2048c0050121024e0028092856f33dc4af4279928a2524772895484730b244e042218812156429d41d99cfe349a0dec0611a4d059e4958bba822b179c83740d992fa27c44a3805719b102762a48b4c80c3027408a806109e614aa030c6fd12e21bd437f8e7f014a027408a80d9037a059c03086d109e6463c0ec85e712fe020c4d641d9a4521eec0e7c7b324b246520dec55d0b7e13dc27984f90016040c0de862b09d612ac2588a8a837b07740de810701ae0bc43038a81089106f68b08227096a43fa081c10d020632fa06cc1670dea1bf404e8115014a01843688d8b07de13cc06c897108460d5c69e896309ee13e40058d5b125e2b4428088551376240c4e141678dea1bfc73f809d022a018438081c10a06059c06cc4f3002a4f9406c9246822b1bf408a897082cf0b141b392fd219e040c54a839c822b01844ab809d0dea04544b0896b12de1aa480a80a50dfa1b44394816705620b144b281d9127225742ca892300ae0c44451884104f2222428841678d522fec0de866d1a7a24547d587b2822b258437a84230026027437e80a500c239fc368811502ce25948408923123a22b455c81cf12de1ca479d814f12c5073e4ec894f058e15940b08c09017e27dc03885411e0d059e36880a500ae144c66c8964822b24543cd8923124a228c61981150132015c29b8ee302ce281a08ac9150f36249c46681150255059e501816713fd04ae4a1894b0966372a08ac91501da36244b78927119a247455c8923115a14f42ad91651a7a15e43d98221170e04445a1880d078e387204ec12b022a140c36886f5014a1bf404e811512e239843548ac9056d045604e812b0dfa029403087011cfe1bfc37a86d1022a25c42c281630472020c0e78a0313d227644d99081219e248c69688a3059e253c02b854f1dc508e64bf8df9101625ea0e7cd510b0a))) (q (ReplayFast.packedGroup 6 0x1aa4074c06101d10396057800b018a07bc008827f001a255c4b8896f12ba1c3c4b5400b83de03141408011015e1aa4005851d2336038c08680e5131225ec4be897f210a261c787815996724202086ca09144e27bc4fe8955144a3c3c2a18931114622b49c3920b19be24541e183f11ded0396072810d13da281c1cf89ca821b043411c89c1137a25044e48f6114ce3c3a086c311021a27ac4f186d5049a3c3a086c311021a248c48e8ab914ee3cec4a4410d862245cc33b40e593c226fc4f8894706223b94491884104f222241ab400b81ca0314354800b001a056434e8a63178e10b46bc400b818a02bc005895b232619748e3918f010625fc2ca85e7209d002e05780e5051a07bc06286a9185203a46e086d100c239fc1e183db001600c402487dd02d604641b982f905e61b0c17d810d1b2a05141f885d305022584137898b127625f44bf85430b2a2f72137c24d0f66304c137879d124622b413c894712a614a43978c5e84f3228c02b8a770e921442137c9fd12aa150c5978e40849b24c44978ad10f3a09e44f78a7713f9039606281ef0d52255c168808312b6038c07280e91f760182072c0af018a07bc168801104de158c717824c818b07bc00880af0d525034062851d01ca0034071827f12b63294498892f109622b4568833b067a0da41d689a286d30c0466e896c867b003419e81f88677254c4e589a1273227ea072c0c50d5202bca0681ef0022039413f824d92c20cec4b8824d140d0cee4b885950dee25ba13fc6a90d650396062851d0d5202bca0681ef01ca28244d189ef13fa25542a18d7081cb07bc354940d051e031428e827f05120b643da892f15a225942f380e485b314d4384428fa1560a3a13fc0c503de1aa4a069257126222b44978ad103f212843cd91cf06a20a3c61089eb12a23b9c4fc426f8a3a1aa448a87a3090e34f492b8931125e228c4568ad10676366c6108a0e818b1aa4057940d03de00441378e6117fa1e343c784030b9203144ad8c290cde101c216827f0096197c3318e7f04f63bc41798117026a05aa062d12705b20da40624403814a1a645314369922a34f47d58ca284ff09fc69d8e7f0cc10a2667389e084df018435486610cbe06640cb828907c200841ed874504de3dc400582f284df02bc1374289801a3ce48b7426f92b600344b8895d12de25ac250872924c507be6a0826f015e029c07fc6a900c20034074c6610cbe233c1f083db0b2502be35480ff01d23984144840506d2100c80a80af12ae25ac6b5895903de25b2057cbfb0d5202ba201c9611cc2259c6b5895712ca257445e893886d31aa407f80e9080a14747308289080611041b4440381d2398420184418c1a259a201ce610d5203fc07484050806259a202cfa70dfa233c32f8b810d99100e80a856701d2398469e82890d52495c4988935114622b4466896112c60ea6643853f078618449d38520861b24d44668931115a228c643853f099a0ea46bd830d1ae90da669e801106d227fc4f2894b13e6260479d8a671ec10da63d98a670677449c3d98931126a22b44668a2b0c26184429084c107e210fc1e1850b15550a261448e6101d203fc3548ccb0dda0c8c8098bd5156a121c3898ad50692162c087851d1a7a1ef46968931126a0b3c451884b119a449c9cb83290c22130419d897b13c2309c4a2433b8022142c1e1844506d2258a194ca6b13c90a2607f895b0d523c5c00a40e981fe03a40ca40ff8d52010c07f8fad00d503fe3548d3908060cec07f8bbd0086198c1ed828305962c4c1448d3b009a0f0c399851d12b635040088aad18522ff419486e712624574a0a40ff8d5234e4201801d1a8200440cb8493155a135c55380ff16360b046688ef30aae421a07fcaad0d52010c3998d410022101407f895a880b155c20284408927010c3548d390e66065c201833b1a8234ec84a9093032e010c4ad8aad145a03fe589828f224e34f407f8493126224d442588ad119a3be40fc85811a7a3e8c51547339f4e1bf4909865f1e720f841ed802d1e66164a386cee50ea63b8a37fc7330f3d10d627b883103ba164c69384348cfb0b042ce867c8cdb04ec00246079062077452c8cbe8b271b2436684b708c110d61d882ac881b3c648cd43fd8bce27021cfc3110b2a179c18c42ada1fe0bc2110c70d12d1086e01680290c0d029e10d8507014e088410d8507014e147480a8451055a473c4cb898f01c641744ad42ad92de086c28380a70a3a40542b386a9049a08dc71780af12da1b5415680e312b6417432e42ad8daa2704156838a849b003437f42219412003407182372325086e4b886a90436088423a83ef04990ab61a88aeb22e509364b7851d202a264c4f589bd0daa0d4482e87b512b624bc5688a371a8219b2110c3ef13c9086e4b7851d07de08844f789e313d61b5423940a7883a029c2ec858d073e09bc10d83fd144a28840f7c2511b41029e4b7840d014e1654610891d15723c3c0f7821ba02a25bc22886f683df159c3548e2f015e258a053cd41081a141c28e856b202a1aa420e83fd1426262c23a8251139a08a415987b5014e24c4497893703422104425821b10762b444588e530faa07bc6f288f90c8a093421a874713fa083c1a7807d01061f042c982ac881b25bc28e90150d52283c51284750b2a27244908fe10622261c3f986f6873f) (q (ReplayFast.packedGroup 6 0x137c79c86c6873f163c660879f0ae215cc0fb846f01e63d3a1ccc25b1dd10b5e2b982d70f6d0de6160867d00823bca1bac9e10b1a27ca116c3d106f208d411643699442127499b4359805200ac156837a84530d4411485ab13890c565b0826e84730c544d14143832608e451c81428327064c3cd435784f2038c373433d8cc60edc547433b96c2275a18ad01913350c1e199914c84ef0ccc957424d99ae011a0f6cfa703da34e437e865f24261ccc240919719224c7a0f6c8071c2507ae879868c83af075c2cd85990fd1075e3cf879b062a1bbc3f44191878614620a1c9e70b2a280206ec63513e903463bd877d0d0e1a1426f84e701ba3f9c0d9405d83e2050a027c58f12cd008e041802312ba3cd402e85b7038235fc27a883f060e094c0688273154221645688959127225ac4b28ca706b6013c31f92ff03d605cc06487c10b3220843d086ef032103464ac82b51271017641f8ad1060e094c13282d300ba003406881d703da09347708a0b0676284466e8ff5141e1b4437587df0312484c13b919708a229d219dca0b1bfa3eec4cc82cf0c99093656881d7240e09343cc92691835093602e800d15a2481c126864903ae0c1c3cc82d31fea3a7c3688741067507b60eb805d001a2b44183879905a63fd436881ed0c92481c74f89ed0e821a7c19dc5db0d9107b656883071fea1b44006883f13ce1a6c330818918ba0ac47dd41d792c2034402e800d15a207b4903824d08ea24e441f81d7049a1e542b1853d1576015c6af895e849b1a7c4b741ed81a20174006883f03ae3eec4b441d785620b3c07a405d80ba0346011895c80bb2b44068883f152e017415880f5860e094c1398c6b12c10176568805d1f7625a49038baf12dd017602e896481a31e6448a8c1a80bb0344011883f04a60994169805d137a279c4f491c70d4a37f44c981d713ca11d44a282b51ca62a844f581891a61017656883071dc9008e5688a370da221641a692ff0376008c02e86491b1e1cb4068c2531a8a25aa02ecad1146e094c42c834d1c1a30d423d8b2301ea20fc02e87e915424bfc412833a80bb008c1bf8265056201744b0828112d21584627405d95a23b841bf8265050225a41ac896680472b4461a8859069a2c8c07a8a3708f64bfc1298e0d107e0c1c12680350fd21f943f0882510661ffc409896f14720cec62e82b900ba0e94068802303da22d219dc1730321093613b817312de1fa451c824c862f131c2eb861085b318ec12f8838849b20940c841b1827243146e34139a6c21e9a088c1b11f520aa2053c0090b250256072808b0272025448a80a70aae2a8c5ff8af305424a7445f80ff04e24be42a681511519029e09c8095122a03940458d3d049a503457993e30d4614f413882a1117e25bc0538151009a044437f8970849b025409c8d3d122a0394045824d0d460a8445f890b12de25c440480a70a2e1b7c026827105f60b34142424d812a04e469e891501ca022c16c8237049a0a3a16cc2a1253a22fc48592f91012145c498893504e2228c45688cd0ace0ea2126c095027234f448a80e5011608dc32b87a3035a0934148c51d2242334c82b8918849b08dc3d18d3d122a30a412683b90e420fc43d98317188a24ba126c6850d0e101c02581b31de2076c1938a58835b2d24819409581ca04e4045800d01c61a8c11b8aa3281a0a441ba824d0e4214745318687012a06140d688d10d9205ac22c85870b061c7c0a2801b02d904e678a813884ff26fc1fe81f884f31ecc16c87b484df05d44a6899b1dce27d2126c24d01c6256c3738931125e22b4568833d095225a2126c9ef139a255411489a313fa1ed403d854312622d544258a0927321c2a09cc13912dd06663778f8f262504e64b8896b01164e4208ac90b02ea13a42f3812d14110396072856315d9043609686e522161e6a072c08b154e1a8c00680e5039903fe45f8c9704de17645a2812d1405039619980cb97a631042e540a7a53a242c45f853f1a7a1d440538c16818b032c44e40a7922a24bc56889311146143426d89ef13c62d844f3408b8d5202bc00580e5014e03141658bfb053a03fc045810d122a449c69e8a83126224bc4568ad1022a334409c8ef3210e01c48bc85230e8627f208acd3d122a25c48938a83126224bc4568ad11b363084918899e821b158c5f3408b801603141658bfb01fe1aa414e80af01ca029c28e8f151c5e022c48a91271a7a19bc3d983f1085a24c4497831f115a2b44290879b13f903fe35480c500160b2c14e8bfb015e0394053851d001a038c78a8e2f12b6022c33783f1085a0c7c48c80ff1346289c4f7895513fa284c03d884281ff03fc4b3834512c103fe4ca921f06b64bba045c6a905963dbc0cc80ff0d3a022c245871a818b031405780e5014e0044354811504fe043478a89150a3a34f412687b284df281c2ec8a10849b24c449788a315a247741514115815e039405380110a3a002c3548ab5090e0434126897b12fe42144be8595022909364b7824d132624f44cb8995133a16542ac424d8a3a258449c896300f6150c5aa896481cb002c5cc80e5018b003407180c512b503960058b9901c903fe35482cb053a0f841ed821d004234ec84940e580161aa41268ab50d522a8c6148dc10cde10b43c640c59e2a0052005c6a903de03140058bfb05a203941cc80fe849b) (ReplayFast.packedGroup 6 0x62c0b0825904ee2d744c98991103a062402684c283173aac5538aed059619240638003060e1ab41e8859d0c4a08243d641618d1e14f4324816113a21ff458889e082c31a3c29e80030a3a256c06385e712da25bc31b86d3116a206c82c818b125e23c48008161170504be0638263025d062e3248c6f20b20d6c40e412f92b6258472c80c7000604bc49d895112a62e0c32e8253221904be4af80db12ca000c72c851d0c922dbc4b7812f04a625b43698d0a825f153c324898708ca2afc0e38d0b0f8a235c1308055025d0326368895b0192062c35b81c31ca215d42f585e90b2e294a0c5c95b05ca0b9c17d8b130fd62ef20b0c6bb0d7a1134227844b038607140df81611072227c0c58a510b2e23d20c5ce0b146217ac82c416184c20b6c3e187bd0bd628c2097c8eb10721aec35e825f089e112c0df8a46818f031c2b28791059e4f1400185b100d60b5443787a7191a28fc0b0862d0c6617cc27540c7800625bc0638969171e1c04370868f278a2594374856f0162257c4b08963079e179c39c896c818f000c9e28c03233501e64b880031e2a158c3c687910d5201e49e282cf279225bc4ab895d12b225a44b5835104a218d43948d590f6901e64b885630f220ac43c686a90d1e3c5421b8965083a18240018027051a4ecc5598079226a14744b7895d12ae25b44b4896b12721b4c24d808312b602c44b080570966095412b80c70e4a0f34477835306aa23940d38bb8818f1b4c24d844f0896031c3e1887f11360ffc2688a4080f3009c9d9856f0819009e03c802706921bb47eb4027800625bc03c8e5912da000c78a85630f1a1aa403c8aed1cb2147489a895912ae24e412890590ac61e3435489690da625644ab825100063c5421b8791056225ac28e91350d1e259420e85e70bd2258c41c88d7107a1d3c8a88a99031613cc4b08bb10792093c45a812f11de238c18287251512069401340799e2a158c3c882b10f1a1aa4347843712ca1074304800305a2010c3fb895b16261474348896300f2174c4b5895d12de30c449889691096239443383f10a7601c482a40798f7a24bc499893511da25bc4b6895d12d225ac5d387250da601e449c4691a26a179c2fac15712b112ce3488635116a20e4471892f107a17d465484b30baa3c740d3470f81c602548cd4475915622b455d89310a1611d428643a992620ea449a470b925e22c449888a30b2e143407885728c0b17546098a308ba32bbc3f6931a8b8b18146d140b58abe02d21d1c5671f79084e3488635116a206c4398c6f11c623fc4788213112e32e41d185cd06b116d611585d089870f3c5618af08977041c02343d38d462d6a1c9c9d50986283214cd089082e12ec36340eb8b8a32442da8a5b01d60a621acc7231a2609146ef876107260f4a126c7a906ee172a082c2c10136123c9e28ffe80bf0b145818367049a43e2003c285050607ec17b835928020414002800700bd1c26021834110621c140d786ff83ba3f6a36fc00305960ccc1e884c9021e172a359c7530f3d0f5e1eb8af28753228c45683a88d3b2ae459b4089a02a13cc044469980c210d234ac00309e6002a0d3c7f11052069a2c8c5910cc10e761fc839c8cef01ec42588ad1a2226ec3a689c08a33154c557450386b6256a247c55d15e5018e0318cd1210d0f8e1f18e7488d3077441843f3859a19da060c013018108f600190e682d335fc0b44167891e25ba05ac3e311aa1aa473a80b50a3105260b383f2825f29443f2887f0f8e0ffc039884c818f1ca42f38f3b126224cc49a88e510ce01e61d7849f18661ca43b082130ebe08f423484d11132226c43e87ed14a20ffc063814906aa01e40974205814a140a0b4c169162a0814648467780ce3b6441843ed805a00a41f6467392de133c4658bba8cd7151c49c44b592ee25cc25a897c8cbf2e344b4465d92861a5c4b7464d906213cc0d78b6a8c7f157416145fd8b3a20c2256c95313f6281c4d0858f095902d605a801084032cd44ae401b803608042fe463b96b2256a24dc63d0e52126c3d98931125e23944768673093e344a306cd8f0f35161e15582a90342161a1d4c8cd0751176e69e92f9126222b44b1883b126a23344b785db1b62488c2bc85210c1a163475b831712f224c44518d4d1ae918365018b9b13a5176e0058443888625a22ebc0030f32287c31a85828b57333c4f440dd81ba27da2c3c3492135161645c8923126215cc2b88bc1150903ee15980fb109607ca2c1ca190006286a2c0c35100f63ed4623897e8ab325ac4ae853586a202f64b1896512be02f44b0415392c6054c4ab893912be309c5f1871889cf25f44bf893b0e5625e226dc6351f1102764b1896512d625bc49c809d12bd135e4ec89f71406253c263c07b0a922d5208ac90b0bce045450344b58a2e24ea250d14f12d112765da8a1d0d2a276a249c9bb0a2e250a241cbf112dd05e629f817888f71a9438b8ada83331d942f385951e761edc65b8c130baa1f3444a819917b614845ee88ab08eb0f2440041998c6a179c2ca866b07f606642298b0f0ae21bc444b89271dfd11164ab895d00464952220cf750906029a202c2ab0b0a0a9a201caa5083e4f242c243fd8d9e12d469143d1866634b41e88a5687c30c7414242938bbe2c04149852287a30e9c1028d2c875b2ffc1608acb1ffd0e9603088470ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc4a1401792ce167c2838053001a25942ec813701d2035c00b8ca3209e26fc4e3845d1389005e06b80e912ce014c06c87590a0e00344b285d9083a167c4ad80c9124624744938ab910e223343d987b7182648ec2b8857324e6128c0928635146220ec40a803d019e005c07785d10c29032606b813712ce014c06c86ab0a0e00344b285d90b3e3b940648567022e0ea44b1412f859a001a08bc7b700de463413440c98a0e014c006896512ce3b9417d80e90b3e183406b813701b21d642ec91270192081425a87b71ab60d2413e82f303aa500479340d781d2141c029800d026e259c06c86ab0eb225942ec859f06fe2a9c9af8015224e256c08b87b30f6e1c841a48e8f0492091c0978ee505f6035a097c5d91826141c8938923124e228c45688cd02be4e5c1378b430c6a339401d87f081af1e6c368877b09c61374010802f01ae0bca08bc5d90b3e24c4497870b114622b4568850d04de1e6c77285a3025d03a64b3805301b21aac3ac8507001a25942ec87990b92167c074837f1b4e2a9c00a826d0a7a045c498892f0e16228c568850b0a1a1e6c7728479025f42e402b8628822f14f42ec859f0f661c84747824907360e5c3538021025e1b446608cd9123a01344388c01022d04be184877a81d304dc4b3805301b21aac3ac8507001a25942ec859f01d2449c09784b502c2081468687b30f6e39943908349108e01843718cab1a66076c12542058b3e141c498892f126a22b446681f9038b184c0a8862882c3141c89386ab001a25942ec88d302c224d41d4839082c334343db8e651ab60d244238d3107b609ec02582f281d303643558507001a25942ec859f0ace35044b183a901d2399209bc05318ea0366283808b0355014e551813700a61a8c4b387990a0e167c89980d9038a02548cd80e3040a102c20381610f66356c39086871a46076c0d941618a0e259c09b80d90f3202548cd80e312ca44cc351859f125e0584568856712de2d841d489f4840b0ee43428689030a1c843a5901b16ae320206cd133026e014c35189670a0e167c07b935f002a449c4ad80e312ca08146de8d8f0c1a0364491891d114622b455c939705461ecc1498654840b0fc4205840703c61b446c78f1303921d040d981851a45078e1a280d8826f014c35189670a0e167c04584511b4e03dc63a912722663eac3d987210d0a1a1c216877080a71a8c4b385070b3e014c04580f7090e44cc4b1877f0a7e04dc0718fab115625940e3c7b3198a337a029caa30d4619a420e89670f32141c2cf9133038e06b404a80e312c625a44b789650a7e2d84372892319760e2c1a2805319b1071e33485070b3e03dc4b189690efe14fc071896508ea337c1f88dbd1b1e183465d838b19b2248c029c0530c16353a0e2c9670b3e141c3cc829083873ad430641bf93f626544fa8bc10dca3f0a0b0c507126224bc4568ad1062a366a06ac4fb001a035425a412f8c92259c283859f019213ec4b285d9025e25041ca898f0a9a015c44f88a304a2336455c8871124600cc3d986b1073d04be132859f186a186c75c40c984ca259c2cf91331a0a30d47438eb9123a1a744a340c79dba107a052c0a5040a465c37540b192d617642ca8afb12bd01e629b8943128a25344a5858d274901ce4b88079018e04bc05881bf02c2098c039895e80ef0bb4531407392ae256c1a680c70fee01ac4b2807315e60b0429e855500ee40347dd8ef300e2311c4b140778fee01ac579855512ca000c28e80bd126201dc4b040bd9e76258a03bc8a3281a2bcc2aa853d0582000c06386ad0b3a2424026850f079e25a2039c7f700d62594001851d12b60dfc06380730f2214f42aa83571262236c42588ad1df2032412c883b017a01dc33b87fc817b256c1a6837f1f7602f436040c9932a2da42f38fbb244d01ce4ac87f7000614744ad8a3b126201cc4b6896111b6078a03bc951128a3d744a64073818e24e44ad80030fee147451d893104b201ac1bf867700ee01cc4b64077959e258a039c2b112b6000c3fb851d147624c44258bbf00e601ac4b2892f04b2370c41d86450f8624cc61988b110b20dfc34780770b9a1b5c0648960837f02c44b8895b0006020a0c5c29512bd05860ef8970816325c4021807912be02c40b08956816302c44b0416192e201e46018161018e25a419586d10ade24e413a84ee82c3000c5b7412f92e201e40638003025e010c2b7832b180602c43688161093226ec4e5894112ee27244e28697031626f20b0c32b0da215bc60180b10086031c00181bf02c209444748977127625e44c3897b038e0f3c809854f11be162c5f241bf9342267c4b9899b127a26444c98697031718dc277416186561b442b780b11806010c001896102c226244bc898713061a5c6854161980602c42b7896106561b440b0895f00062dbc695416185aa259460180c7031605844fa418b938a2534809858b0fad058602181be825f25c403c895d031604bc0b081bf818e00920c5c97100f2256c4ae812f02c2036c4b280c703162d944c1894d13ae27d44cd82b5013e01ec2a48c4a834b1a6c51480d2831725c403c895d025e036c72c8ab3156a14f44b489630d361a3c4b2895f12da0e744b5416192d20b2c576800307a218940b18ad50f5904be06d89651cb2256c0018649025e0dac5768aa71d560b2c199853d0d1e) (q (ReplayFast.packedGroup 6 0x64c491891d124e228c55c8871119a121428585710ae6184c18b8a2b08e20eac07880350236401424b8e471826387206ccab5002d0256058801712ce1e64283859f012a36c406c8931125e228c568879f05f629c484940d98162141c3cc80951b62036400b82c12266259c07087b70f660d24390851d15b2107c08881af14c647444b285ff08b6103c25f8d95098229fc80440e1858216742b48e2f00822b641a487b681b3005c058913312ce1e64283859f012a038406c896e81c3141c0069133002e259c3cc859f126224bc6758ad10d6503668b287b306921ca456c89d913ee01c45668bf28193167c3cc8d1901f2345c45d888a8163005c05884fb07ad02c600b89670b3e141c0588923124e228c46680c908662a8c0ca8018819302c448e8ab91246228c00b89670a0e00344b2896f0bb2375460b838c8163005c0648dd50161032600b8aa3029d02c64b3859f0f32141c3cf82fb002e00344b285d90162022c1b6827122aa30d488082a1113e43e44388c008163141c006896512ce02c44ee89670a0e00344b285d90b3e25bc5f988c911462bec1c6403195f6285200cc96512de04ac2ec910117e625e200bc50700322594071895b001a005c07b8014802f141c00b80c912ce00644b280a501c6256c006869b0b3e1e6428e8031063e194c97740318a0e00644b280e312b600544b380312266174c2838017019200644b280a50a3a003434d8799092a038c4ad8b75082219bc1f38b7b0826119c2c480e1005e083c06c80e99476256206cc5e50bc6167c4978ad10f361e7c2d281f714a500c628380170192259c00c8965014a003434d80e312b600c406c40a5801a038c05240d98b3e3eac68a40319b6238fc6dc8014803303244b3859f0062006434d8fab0a7a2aba00cc9670b3e00c44978ad10f361764458857108de1e7c0fb857301e624d4466893111ca032432480d901d20eac00c887b07aa152c5f984212012287c1cf8425178903a601889311146259c00b859f01d103660188931114624bc064801712ce167c06c80e98a72142a06cc6a50b3e2b445a8403192ce17642b580c9002e141c2cf80d9006203a4771850b009a0f0c09b88471cca3fec13682cf02be32dc15141378f661c8497c8a8323fa018433286c9119e0b2c1f040e98a0e152c6d88e3f060603a2018c967002e032406c85d90c92141c2cf869b0f661c846ca868707e20cf40c080310da21bac1e1850b0a9636c471f847701d100c62ec8c130f661edc2cf8cc119760d14491891d124e128c43888cd0ae604943f68a3110ee20540188bc1022e1444286812f875611ac2a583d4822f00d407880ce80631c8433485d90a0e26444ca854b17e60ba428589a1209a00c41e280f70d721f0c265897281b317642cf889f114621c4491879b0f3e035e0fb857301e615c423787b70f66304c09284a314a5032600b89670b3e035c06c89650bb2045c0648991133626740b0854b0c6a3e4c349889f114632841fb86ef0de22ae44388a510f6e304c2be85728193259c2ec837f0b3e04bc498892f126a228c56888b1119a1e6c306879f0ae215cc23786af01e607dc0648c7713b21fa431a88611076055c128831a825f259c2ec859f0f661c84097889f114621c449185710f360814306412f92ce17643d987210b3e04bc0df81371172248c2b8879b040b111c36886c6837f176468b87290ed504de4b3859f0bb21ecc09786af19ca304c3ac813713ae28542a583cb1fee142c51883c5111a22dc22985711976225c379892703ee1e7a09bcce50bb2304c2838c7713b218d47fb87f1007636c41818e3e825f00fc63b913c822f259c06c89650bb2035c00b859f0cd2045c3ac812f124624744518ab910e215c422381371b1e05846728bc108e61edc609904d09461ae43f88bb7107505864c88c77133504de34f87411b7a072436386f918f22b4c0d98a8b12b62f044ac412f8d3e1e6c30686d10e8207243bd8225057606cc0c286ca822f045c33485d90b3e03e407787b318261abc09781370ed6268444f8ce5209904de2cf879f0f3607dc3978b610d6a266c4c18ce519d2294a097c5d90b3e248c49388a3119a37343b541178bb20dfc283859f04ca0b2c07b80f90f6e0d240978117123a249c43888cd0ae62fcc0618991147a140a08bcb61022d04be2ec859f0ed626844518584822f167c3cc879f0f3607dc4eb899b0a9629fc63340f98b3e24c4497893511462b44466876b17e60cea077c51d1816183206cc4fb0a0e003407c80f701de0364071895b002e259c2cf9133178206fc4c89073134103e6283819481df036428380e312b6259c2cf892f15a21e6c3728015001a03dc4b740d98a0e038c4ad800d002e259c2cf89d701de24bc49a8023119a260c07b8a1901b22fca077c99b0a0e038c4ad8bc101b313ec89940d7802e257c4b489670b3e005c06c896526fe035a06cc0d90b3e176491d80e90a9631dc44f8abb114621c446389230ae6184c3cd879f023607dc07c40e993223f3c4dd40d98b3e24bc56880d700a6259206bc5070f3e0034071922901ee40ca029c59f125e2b4430686af0f3e1e6c0fb8935119a22c449888a30bb215c42b9846f01e6032463b89bb209e014c4ad40c993ae2fcc7a740538a0e167c4978ad10bb215ac3cf82fb126a233449888a318ee26ec1888bf912f2) (ReplayFast.packedGroup 6 0x33a02bc9650b2a033408d8057128226fc2f3811f9ec2028c44f40578b2a173c491891d114622b455c85d5023e015c7b0850d0a9e274208fc5950a0e251c4a193bf1c0e0fd47838d7b06a6317a08dc965019a141c3cc82d300460dbc497834d0bba3bf44a3410d819a141c000800d01c61a6c4ad80fd021a046c22b81af0ee20fac1db8d950e42111208dc0010a0e003434d8ace821b00040668507001a1a6c56780d38d36034a07ec69b159e2ad40d240cd8a0e00042b180cd0586022a079c56b01e625dc4be893b12e6150c2c040f381e6251c4a0893d06a2381a079c59500ae03cc2e7842f124604844ca40f3937e1f5c4c740cd80023c6406640f192ca16544b780f112461e6c37289f513361f5c4a640f1915a09bc0aa85950dca1e6c48e80a312c61f5c49c40d98b2a064c48e8ab912c6179c1008958819b000478a81aa81930bec69040b1945a077447086c9046606e204ac4471ee9016e65a81dd00a719b417b40358a0e449c3088a2b09822f34290402192720d2c4ae401b986a257200bc53f0a42358481c4001812a005c4b385070b3e000455a869f001a25942ec801b002a02c200dc9670a0e025400b8001156a1a7c00689650bb21aac559853d1bfa0b143cc859f14fe184c0a38cfd00364bb420f834918861eda00dc9670a0e025400b8ab50d3e00344b285d90d560b143cc8bbd050e0eb417d804d1dca33ac4914001812a1d6400b8967019203344b280010582360413285d90b3e00843db8c130baa00d4463861316860e043f88ee50ffe006a01ac59f183900862cf892f126a23340e2401b9246247449388a310e22334286857317f23d1401a805a8003259c2cf80c9019a25942ec904f012a005c283801b004219240008c350622248c48e831911462ae44388c130baa15c42b984a30fe21f9c43c8819022e03f4097851080031a942cf85d9209e256c3ac828d009624bc49a88cd17f2243c718800080971edc3d983490e4241f469a86f5108e1b24517804b03b6012463240218036259c06480cd12ca176404a80170b3e00849ca8983130a03cc7e085a32632294406c868f0d5625e402983f70c0903662ec80d901e21cec30240f39246249c45188cd18ee2fe44bc8c59127500864b3859f019203344b285d9209e00844ad401b802e259c2cf80c9019a25942ec904f12b6025434f801b01e21edc2ea83490042006c334801712ce167c06689650bb202543ac898301e62fe446388c515a2315c82640f38bb20a34283893b121e36fc2e182a912fa36c403884751bdd03c62ec859f125e24d40298ad1119a0e8c61a8a9a81b317642cf87b3063224d40298311119a0e8c54d401b812a1a7c00b89670b3e03344b285d9051a006c39087b306323eac188853d0a9a243c726401b812a1a7c00b89670a0e17ec84183f1035e1dc41db842b07d6006c35090150336449c6f086d103c5033604a85070c01032604a8507019218044b240c9812a1d644b3859f0bb2032416980d9157221c43db87b318260d7c2b885730946033416e8a3110721ae41d9904d0c821f0a06cc01712ce167c44f891d0f3e497417d80d88193259c2ec8017051a167c051889f123a1e7c17d80c912ee03661608285009a379a064c9670b3e24743cd85070f3e07dc462889f0bb202543ac801722020e5467482c71d9e26ec2a583cb0002184c497811f1aa5028e55c88710f6e028c3d940218bb2167c2838799186a0c44491891d0632228c55c88710f6e304c2ea85710ae63b1c1a484a301860ec43f68a31172e21dc40a888d0042045c07680fd0a22033c2a583ab08d6095c1ea8e5b08a502c6283895b01c62594146837f00be0bec7728319123a2ae443887b70147304c2b88573024a128c432409592ce141c2cf80b12266028c006896501e2025449780d915a222c43cf857305f63b1204ac967002e02c48998095014603c4064859f15061ecc0308df901e61e7c7708c3505f6256c42a82f1196a0b1458181d500920eec53240f38a0e00344918927114623344b78bf30e52276480a838c8193141c0068965051a1e642cf836d12160324077853f083a03cc3d98c13021a248c48e88a3115a2b744b7910102521784200410d8b3e1e7c7708c3505f6256c42a82f1196a0b1486080f983b606d2079c507001a1e642cf892f15a225bc086830c81e302c40518507001a025489989670f32167c1a49165125e24d456888cd12de04345f980f106da0c3448540f192ce167c3cc8507016244cc04a80a306924594006896f125e2b44086808b01c324d44668bf313a20c344bc40d9812a3222051c0950162005c28380d901c2022c34d80a308ad038606c83490a0e259c2cf8017016244cc04a919b06ce25bc0708d690cae064c48e8927157223345808a2a81b3141c00b80b1012a036434d86a3233636c4071896501c20b14581807101e214745aa81e481e3036400b87990162141c4b3859f012a1a6c8cd80e1058a4304340867f035e2c0c07185ff12ca1a8c02483c1203a24443638cc10916248c49384bf11462334088801881c3259c351869b016244cc28380170f32167c04a919b01c6259407c8db10cd20a344b781930eee1ecc6098923123a249c56e88ad119a04a45f985bd0801036628389670b3e005c0589133012a1e6406c878d1ad2195c2b4808b0e1e466c4b2896f05a6))) (q (ReplayFast.packedGroup 6 0x14445c892312623b9417d801f050a01540ce8282803f007c12482bd01560d2461d878080ab500417d8cbf2682256c0b1811305ae0e9c2e987790c5d01369e2809b00aa041201dc02d0002015c9e2809b0a0e00ec2aa804d020a0b0402ad2ed154a100c020404d8002015c04d85550a7a141c00689650b2a4f14066879900de023c36880bf00aa01344ad895d02aa413a02ac01f0ad901362838f7106f607ec0ea91a3049601343be8ae30e42227c55c8356807700b406680570002026c9f893c515e6017c26084e509be00bc08c80550122236c01d80930e0e44d44b48b9d12bd024e000850700ae026c006896515e6017c272802d09be00bc08c878d09820154048803b109617e43b9879105621654066895b1626256412c8093226a3a2a049c259052e01c427e82990a7500ee02b80010136141c00689650b2a4f1406687991b1e1c1c4ad895f007624bc5688ee526b246bc085854f0b5d00ee5898adf0dce015c000809b00761cf44b5403b9b1e1abc048800100ae4f1404d87590fe21f3447d873f0126247401d40939146141c0068965019a256c4af896905b21bc431a86791076096449e403b80ae000404d8507001a25942ca93c5019a1e6477282fb1a424d648d7810b12be18d42a7803a8123015c000809b0a0e00344b28595278a1e64491893121023b9430682fb03ee34844ad8b1306d246bc373830b15be1bbc39e8a5280ab015c000809b0a0e00344b293c5019a4a6c047805100aa24c460983570e7a13a202fc02d0126015c000809b15e6141c00689650b2a4f140668091253601bc04786d100bd024e02b800101362bcc3c68507001a25949e280cd0e421dbc048929b06ae023c02889308123024401585f90c6204cc27e9260812300bc2fb8214805b015c000809b0a0e00344b28595278a00a401687212176183448e8ab90f663cec2e989630aaa2b3c755876f042900b6014802d0a0e015c000809b001a25949e280cd01220b2c5768eab048e14f405587810da2023c082930b01260822055c62709ca0ed2048c50700ae000404d800d12ca16549e280cd015615545798a2d005200b40048091082e14ec19b85d3038502ae014802d0002015c9e285070156035c1608c7d0126010206bc0cd0002015c9e2929b0a0e026c006821b041e00a44b2808f00aa02fc260821480ab000402b809b019a4fc4283800d12ca16549e28051124624c4772835703ee034c3778055079e142c44f88a5165a221c13f84271f8217542538a52817f000402b809b019a4fc4283800d12ca4f1429e878b00a2248c4988ee505f602fc069c175247502fe02a8b110c6a03749398efc80ab27644dd819913a101464b28595019a141c45188ad0a1a142c1378b830c960f3c378805100aa20ec4c8825b1d1902ae28380570002026c00689650b2a4f14066878d281a14f4037808f0da21df411186c8811f16548408923114622b42858c7b04dd01be9f88d8f12be25a45ca86711439017e36490470f0101660ad8087017d015e02b896912ae01bc02c808f019a017c49188a30315017e4b28595183630d4772895b05f6017c4ae406f81560164000808f00ae0334283800d01c62bd434f8baf12b6155455a82b100de363c9b789231082255c28380f48157141c05580e3233502ae066895f011e02ac068c54f127102ae4b28595011e0164146805700021824068896f015631541bf8667156625349eb8b7302ea047a068c595130631544c440ab8a0e1e644b7814318aa248c4a688a3173d023e00093c900b3000402c8a970156000402c837f00ae0334283860912ae020c4ad80e3011e03c2055c0ab12ca165406680570a0e034449188a312ae062c4a69295173d034602b80cd015625942ca875921023b940fb80d112ae18343578fbf01a625641288839113e062a069c50711d24a547a7847927c1034600080ab12ca420436880570b2a18342218af50d3e1d042aa80d08157033402b8507000201643cc800d01c62bd434f8baf12b61554158806f01ae034c39080aa81af363c6398ff50eae119449d897d06b63e32069c91d157203a2055c69f15ea15540378baf0d0a1a1c0688e7b015600241de81b300522b4c7fe861d0c461622055c5550a5e10547768aff01560e5c1cd81270c5d01be3a081c91b7a1bec6ee9043150d0166283800100b201bc768855501e6259430c800c80df000402c895700ae033428382e1001a4fc44b5896912ca18d42ca806f0f3e257c49183cf04d501664ab8057019a141c000896f00b21c048cd80e301b2259202cc50700b2038c8cc4059819a00043048965011e03ca02bc0cd0242015c08689650b2a0334283800101a60164161853d0aca258c2f383c7115622b456888b112623b9406b879a80b3258c08d8057021a033428380d300b1046e066919112c501664b780cd12ca25ac5a6895e80af04344b280cd00ae1a6c352812500b225e44be89890a66261202cc00100ae1a6c09286a5021a25942ca80cd0a0e020c094896f025e159455981370b9e248c48e88a31572175402c811b13a217846cb411b8a82258a02cc50d1af6016408d8962826f26ec4df8533138d04be4a38943129e4efc5a64129819a026404e4125819a048636d800080af015c567800080af000455a8885051a0434140805712ad046e2f38ab910e22b743028573102a) (q (ReplayFast.packedGroup 6 0xc28e806b019a0e0c1a48353008e024c33d82ae819b08ec049886712d10326035879900e634f40018a83125e23b428e81bb12d225b454481de818f000c28e806b0f5e1b4402981bb0d7a25b2029c05305e10316062851d0179031622f8932817f18dc1e68a890ca2113c0b9905915260e6441740b19712259a055c63b12b902963938df281370c3c139409985563fa477940939ce6095c45a4091945a0774693408f8b8e03aa046ccb522c204f40838004810b12f4904860281073dc41f288370cc901fe31c82fe80ef0ab425d82f880df0c44231825102e1011e17882f9065a011a02fc22f04661f7417884bb055d016636686c9241212dc80d40558622414418c873700a900a6014807280af330c4b54055986a247443887b706aa0c4430288150ae6045c02a403b84ca0a04016879912ba0c4427a883112ca00544ad803b0f6e1ecc2ea8d5b06920ce42c78c35123a21c42b88ec70ae6128c0618605257220541a3811701da01560428257019d00ee01684f512ca25744978ad1009e30d2016c95d005325ac01d80070aba09943cc80290f1a00b427a805100aa256c27b8831086a077467987690ee60ff42df81030c5d01564b2834d004624bc276405189e6001a016c00709e6001c27a8965005a2564128835112d2136c4b14029805a1e6402880291011014601d808312b600b400382650f3213d4418843503ba3e0436e8bd8809b2aa466f403b92d600b46c78a3712462394003803b1e32128201dd3f109e60d82016c0070c7e09943cc802d0106256c27a89650d32147401d896d22e6247455c8f3b21b100ee003863f12dd00b64b5895900530d4407d401f8a7a15547e289e0800f2584000c01f00ae03340008507000e0b2c93c8eab00523eec006809c805325a40008057000e033475592792536007c01489650b2a00b449188a318f6142a016c4d3210100a6003801f00ae000428380290a3a00b2014c00d01c649e41658029050602340b190952682298a014c32f043a0cc48e4845900ee2f3c014915902b900b628380e312b6015c000800d154e01fc34792790596007c06687991b1e1c5401688db07ba062414182fb043a1e7448e8ab90076031422a84d91fe100ee51d9309133e3d744c8402d8a0e038c4ad805700020034553868f019a3aac93c929b0596007c491893122da28ec17d802d133e264431b8b10805b22741a487b4800f001c0a580cd0002001c380802d009a248c4518969019a257c2ca801f079e00ec285854f12a501362ca8057019a007c00080070e0200b4772860d019240ca01dc59501a23152003c02d003e015c0668007058200ec4fd89bf13ea274402a86e50d2e0f3c4b290810b2a248c46d88a315e244c4288403b803e25bc02b8007058200b400f80cd0002141c0268349083e0aa4038805112ca00340718055035e47c401d925316de272448486e50a8218dc3ad4051819a4644783805111550136003802d019a01344eb89c50a8201544b28efd00a224ba02ac007005a015c06680010a0e0034071895b0076363c39a404d8a0e1b9402a896501c600b4066801f16de141c006800700ae00044ad803b009901560ac8efc8077004c160803b0cfa159402c404d80ae0b0400f851d0f6a41744978fd9139100ee1168a63035e107a003c02d00ae000401d804d0132159416687930d1e001c4ac85070002038c4ad8b1312c6015c13280cd0c1225a44ae86e504b20c04254905120ba20b4491891d125217b42f787310db2236c42b82d90faa1fb416f838712be20840f4818f15e1001e4b189650b2a015c166801f019a1e642f381ad000e24bc0698efd20e608a44c840078a0e2b4477282fb000d013601d802d019a1e64283929b009a25942ca87770472179c11487b7188e24c403d88a303950136016801f0a0e038c4ad8b13009a363c28e905d1c4205fa026c50701c62c4c4ad80cd253600ec0168799009a266c4c8893d131e265408584a920e630b425c89290b52169c3ea8dd71c420e0a026c95d0a0e038c4ad8259162600ec016804d0e42383c4248e21127229b44b1404d84b2141c1ab905d12621b94425894d1a2227d2016c02d0077007c4b7402d80ae0334026803b0d36141c5ba8a2d12c6000402680cd00ae00ec3f98507003e3884016896501c602944ad8b130a3a32944ac8931125e09644258ad11076361c9ce85f10c8a190c03e87c0805b000402680cd00ae00ec3f9929b0d3600b201dc0cd0a0e007c000800d12ca00ec4b787010ab226444ce85331329013606680570a0e007c000804d0fe625bc380800d12ca165409b80550bce413c4ad805f125e3bf45418d5b06920184063405f819a4644028405580020334026870112c5013602b82c11f76141c02b82c1201a28b4026405180ae2aec568870c809b141c006801f019a027201dc95d019a007c283800d12ca00ec4b78507001a25942ca8057003e1bdc026895b0922498a026c061016100ee283929b051e04dc01d89f70a6a265201dc5e7078e2aa497c402d8a0e015c0668b75003e16547d583570e42147461c81b3046208ac6558b1309d9007e02b85070002026c00689650b2a007c1618ffb0d4a14f42aa940d1f560d5c39083a51cca179c85684e8803f141c02b8001013600344b28595278a0334016803b154e0b2c5768eab0a7a013404786d11b1e) (ReplayFast.packedGroup 6 0xa4026801300aa012c4b340558d4a23542af90e309e60f8a025c9650b1e004c35280550aa62c6c025801b925e2b4400d895680971a9458d89650bb2004c27f804d0076012a02ac0130d4a0154160829d1061015602689650bb2163c02a895d05c6015a02ac0130d4a13fc4c2804b1552139a026c0b90026013416284af21810136009805b0d3e013425781c8809b2594014804d0192033449388cd123a004c02d869f09fe0a34169805f2266259c55c82810b1e028c2c78055127631444be40558b1e25b449c896300aa151c0a640cd99821e744c083111385016e064896f00b62572062c51d0189032600980898582362c56585fc805300a404480b912d1016e026801309e6016a05cc01301631a6c1f7864c8113004c0e0802d0112255c009855d05860fbc1f984f30139024e009806108d220c402c8186811300a44b440678112258a014c01300ce00a42db896e809b004c36883411b1d00a60268013038200a44ab848f0025019e02f804d0c9208843728649002607042ae805b163617f434782bf08fa019c17d832503120bf42dd819080b71d643cc89650026258c044851d06823e0441886dd00b5022679d892f15a2140202fc4f30025013600981c112b901261eb89708027004c01ec00712e1004e3cc807312ce258401e801303be000c3cc80730a3a010c07189650b1a012469e87b312d62bec4b18179061a038404589828093004c07180c88027038c01e879900e61264021800312ca00dc009804d1852012402f83a31a7a25bc008912712ce25842c6808910aa37e43948d1e81131ecc57c8035806a1634515405f8f3201cc24c80430006038c4b28db100be0d240448d3d010a311c0238071226e3bcc39482c70831017e001879900e6126402180e31a7a017c05882a7058e024c4b740b1836a076c65540938e52106202fc965010a36c45aa87b300e224c415482af115a0b1c0d0937b12de1c7420c404981c600f4614804d002600dc3cc80730e42017c0da804901120a9c1638abc81131e640398db10006038c4b283491a7a1ee40428931008e22b489b937b0af2488c0bc896a8093038c024805f86e2017a024c0130746004401e879900e6449c39080e3185201340218965036a01241a48373192600bc69e84b10f7210fc49883c31146483c440896080930abc071805f00260e8c008804d007a000c788916105e6296c024920907b10136009803701c600f43cc80730932010c4b28c29009a34f42ff80890b86449c0498721016201c45aa8cad13e626fc06889e0816312643cc80730026038c01e8c29009a17fc01b80890b86024c15786830272024452d8489091a417a049d05b0d0a2d6c20380df00920bcc0a2832d02d902263cc80731b62038c24c80430006259469e8085010e02c464a896712ca18444b784cf13ae25e44dd84751d2a3c1c095807124cd021e46488c5115a2ae40e3408593f627cc4fa89e106ea2ddc4e8404d81c600f4009879900e625941a4837306e2074c0b5874b1b621a141f88963008f013477e401381c600f43cc80730006259402386a31852004c09c8087058e024c1b98371005e17fc3a580850112172c08780b8812704e415380910cfe0222043c03d008e04e43cc80730d4636c407189650ad2258c3c8808701220224390867f1e1a2d52048ccf90b95022652d8a5d14f21b1a043c0e30f3201cc4b2834906e60dc414f802f1a7a1d2c77e868d12620fc445684c4810b36c402483bf0782021404381eb21e60a9436381110e0613c2042c07112c63c448438b55027e1c841798a5d0d8d011e001803701c600f43cc80730086259461480471de60b1c09c80890692459449888a302be02144b74089855e3b740da8a3f03b63cf2023c0e3007a30a400180370d5a1e640398049077e0eec0448047058e1e2c8719087087a04e401581b68113038c01e8c29009200dc001837325ce421a023c0e3008e03e4153408592c225a44b3817912c500f624c879900e600f404480430006038c04986950832432c2c5896112ca25bc4b385d915f625e46808942807b146c3cc80730006038c4b280cd083a10c4042851d226a259c2ec8a2d02de25842c6896b0f6624c449788e5107622c42b98571007a25a45c68b05093e0ebc6a54085819a155c218879900e6010c00180e3010a000c0488a2d1fda034e87f805f0ea902163828a5d033e28b427e81dd26ba32d487f82a5081214ec04283fc803325942ec853700323252066c043029d03260008971093201cc4b280c90b861a8c2188d3d019903464be83751d290336000897100061474039801112ce258c01ac58d0a0e449c79d8931126a228c45688cd0a160f0c01a40c98a0e00044b88093008603242198024819300044b880030a3a010c16980730a0e259469e8db103ca2d5479d8931125e1c2c46d88a3115a22c4270876b19be1634070851f18ee15cc2b883c91ace25e2049c04300061a6c057814f18521122040c06b12ca146c89a80030a3a1e6403988b504a2095412b8d3d150624c445680c90a7a2d5429083fb01261f0c1a9823b100a0e0c15c80808193146c035879900e644d445a82511a7a000c541893111ca0954476851d01920ac43c9868f264a19d40d3821909aa25a2064c06b226a22d4128895904a6256c28d879900e634f40018a831262239412a80c9226a)))) (q (q (ReplayFast.packedGroup 6 0xd44108829a800b011402c85b712de004c4ac805905a600240218971008a16dc1b5851d00ea495c4978933186641bc4ae83511262236c0178b6f0ad6162c00289370faa23b43b68e21007625a405f896c800b0024022805906d616dc0099257125e2b44002804500b216dc00484f70d3607c46e281d0800b010c4b8915f00260164022836b09e6086c570855d05e604f46588f4d000a00741f4402f8012010c022805906d616dc009807524ae24bc568856b12e22a8c351879d05f6257403b821b00ba07c43a3802f0b6a3ab203bc04500b216dc4b7804312e20024022805906d616dc009895900ea495c4978ad10eda38841f7879d06260d44077858b106205bc49b87d5126630cc476851d05a600ec4b4896d1d96075c4198a9280771d8c1c484c1028e00ea03ac5e700c3258c02fc4f3008901660218971008a002402c882705962ebc28e82d512ca017c239896680bf1b446c7869b15b501660228967014215ac022804312e2004c10f876d0012176402c92570a3224bc6c7805a80b3163c004801312b244cc4ae84ad00b21b5454f89f880b3016c4558055927229bc4b1404da266346c4f940478c22184c26785b8808b258400089710086000c03980e300120114191824d0d3602bc1068477004901164ae801992c200044b8801312b2010c071896505a600642c685d9009900664b0800100e6259a004c01900e6000400489608033002401e80470012011400c8ccb0086038c009895905a625744b2804d8056255a023c00901c635aa022c58b027100e64de858d138500ae12882b3166a039c1218bef126224bc0bd8841116215cc2b8803902460ecc3e38817022e026c06740298086255a00cc00902721bf40018043005229743828a3f0b16043c0098109008e038c0488ef1145a0bdc36186c501c6004c4ac80191e4a0114015836312ae09442ed402ba092106a00ccd3d0bfe0d244b7895900561d1469682cf224e0ca43db8931126a228c42588cd047e006430883d30982057c61f84be808f16d488282f4808b25944ac8d3d008a176c12888e912f625f44c0898502f22622022c95906c60fc42038db1010a011c66f8351115e26f444385b2805300a452e8a3f197e042409c40298012038c0ee84410f4d00260d8804d09e644cc27a8965001220c48b08cb501860bec02287210f6624bc56888b1005202542bb404d801220c48b084f5196a041c002813100aa02349594045801234d441840099062002427b82ef09ea19b400e8593008a35dc792804d067e1d2c0308f80809b13cc02284f5001219b479281090206259427b82ef01862a2c1fe8447095600ec69e8577116224bc6ad404580120bbc27a84f70276004c76d87451a4500261a4801312b213d4022883103ba32fc27980550012029c7ba8fed22c6349c240847f0e422a040178f25026a0ec401d80031a7a1d543de86eb1262212c02681a100af255c7f9895c801313d44188cbf00aa07744b286d114ba25c40048f250642433c1c781d914b233cc245872115021d2c3178473117d00264188cbf14ba1b4417d84f3069200244b8913314f500264188cbf14ba011436e8103076213d402a81dd0012004c3a284611a46089c19f803b1f020fbc275405583ba3d6c220404589ee015418e9095197e011202ac4f512ca010c4b884f70692004c41884f308d232fc17d8f71064e181c3908a81046a3b6c01581350f6a24c449788e515a222c401484411eea020c223848108fe00ec89985710b1e245c3ce86e51422087c20d83930abe467c21d403b8aba18aa014c9b912e1004e00984f5002620c40148971000601cc009808f0076312427980b1016a01540ee81bd01a62c5a02ac97100062a0c49888e50846080a025ca0f141a27cc31e92348077004c0148971011e000c039896500961c24279803b12de000c5b78d55018900ee009802912e2012c384803b00061a8c594817d06e202ec03b9224809700a4039896512ce1764025896a809b4d74897837d033d012e01489710932257401d802912e2010c4b28003009a012c897935d125e23644998c3311da22c401f816f00e6004c283895712de25a44b38729031a25b4369849b014a05241ac8738809724bc4768013011e010c3d7804b0e0a1bfa026cd5b1505012e89a8013011e000c3d78377018d00ee0148971000601cc4b28013034206bc0c28c4909e600ec01f804b1ab601644978a5d116232d465f82a5053e030c2bb84470d9e1c844b5858712d1012e01f8971000644e44b780750e3a25aa01fc9710006197a01dc029002625c404790ca805300a41628b0321820d9c0098831030a331c17c911106420012014c04d00521e644b28013009600ec07f82a1117e163c6c5902f02a2017c48585470c26232446388c5115a2b4455c8f07186a45940388b1f06d900ee0258029009a2594009828d00aa191c4b385d912ca363c02d892f118e163c3d9803b227a41f402b82c1166225441a186130aa200fa02dcad11981015e4b2858f18ae247455c805680ab1e640098055086a0154009802912ca1b44066891d157213cc00991331ab620c202ac0130582015437c8f710f91015600984691a4e43fc03b8ad8809701343cc80130096018421a88310126065c698404b80520134009804b07de006e3cc896512ce1764541858f1b160274024801a8097) (q (ReplayFast.packedGroup 6 0x140a0802c803f007c00c895700e600041b58960803f007c00c8957000625c400e80050012230c18e82cb15da3fec5538189212a44d46c781fb0d1e1aac282865111ae47541a483a105ea04c401540198032257200fc01912ba002428e801d000a004c4ac801f00d6010c4b2897d1302423c79d8513126224ec4568a6e803f012c00f40458002002407189eb008a278a025caed12e2000400e80050012012c94e88bf1216157c19a404b8a7a25c400080331bb6002400e800512e244cc5418935119a0004009857b012e0272019c55f011500ae0598ccc803f25c4000801d000a00241b6897b07de423a00cc019003a258c015801f21ca257a00fc03307f2007c3498009002625641a881a880570024019801f00960bac015404ba29e01ca015c0090a3a259c4b78033003e00ac096897080570024002801f17c200cc00e801312b2258c1ae896d0a0e01ac021896512ae094410940298abe1aa41f1401f86fe0014009801d0012007c4b88073000601ac02180290bb6007c4b880430026292a014c01d12c6004c4ac801f12e200a4159803305a6004c4ac8009003e25c40358965000a00740398351000645944978d3d12de00a4015858b04a224cc619851d0096394c50b80b50939012e02189570da200240358965003a0014009895906a2000c8b289370faa24bc49888e5109625bc69e851d05a609447a3834f0056068c2c585090f5e0bec1c1838501021d7430780b50095007e009895906a20dfc0298931126e210442587d5003e255c15981f300dd007e1bf801312b20d440298931109622b4027801f0012363c1f7837f002625641a880531262212c456804f003e00246c7800500a21474211805880a3004c027837f12b20d440298931109622b400f84f506fe004c4ac835100a624c442588ad009e007c0048d8f12ca18fc00983f3003a2564456805512cd007e0048d8f0002004c4ac8351003a001407189e313d627a414481f30daa25ec4f68051139e488c00f82c280a300240028f6301c600740098f191a82449c05b404f86fe004c4ac835100a624bc568893111ca0004002801d0012013c02b805101c6278c4f589e913c2200c3cd879d1f1232e40f0859b062609745c8405192d20dfc009895906a2014c497800915a228dc02b804f12622394002801d00a218fc02c914725de162c05a405989ea23940098959003a001400483f307de0d8426b405186fe004c4ac835100a624bc5688a3700ae013c49888e512ae0dfc0028013003a00244ac83f307de258c025851709260144602894e80af000400280090a3a3d8c89e863f0672016c050405380020014009801d00123a143da91bf1cca44f431f913280a3285c1f98950809f24bc5688001002625641a88005003a00243cd879d02020c4c02780e31ec6278c4f589e1100607842cc844f1f120e643f2404f925e2b443ce83130f36040417d858b146e23b449888e5002625641a8804f0b16001400e800905a641f44c28987130625f431e8245016a07844bc846d07f21f840bb8ae4809f00740028969016a108c4188faf00d211ea019c00512d50076279801d004b000c01e401d89e6001c01e896100260014004804301c600743cc803f12de009428e913512b225ac126879105f6296c158846712ae094440d878912da25a43e888e711e2211478286d3031a09cc65c8d13075e2922012c0250aaa155c2ad8032804b007400480250f3201ac191807309e60932012c005039a007600e806d000225c40218487004901164f6877513c9001e00380728067038c4b280050012004c4ac803d008610644ab825112c2259c49c858d282600ca00ec4f3008a00740288971009e1c446ab40458ab60b0c0f78700803b011400e803b009f156c279800312de002403280e3000a004c4ac896d12d6255c4b3863d04a220e447e878d1bc6351c34786d10851011627980e3000a002400989590076010c56a8ccb145a19940c1818900a60bec4ae896d12d6255c31e8251042d00ee279803c805f00b44ab4005800a00bc368803b008a1a6c00983ef0dd60f7c279859108ae0fb40d9403b807600bc36880091b1e1ea44b8403b801200bc01d8d8f12e2000c105896e807700bc3688005008a0fbc34d86eb0cc20f7c103819b09e61642017c02f0d3601141f7800509e62dac3b885150f1900be01d802f12c900ee01d896700b2015c0018971009e1e6c49188ad0d3e011400989591b8a015202cc0570d3e01142b0878c809f015c00189710076013a02bc0450afe017c01d9133001214743d989331866259c5b78166807700bc0098959001201142db851d000a00ec1f7869b01fa1b6c22b8279034224c44258056807700bc00480450b6e1474039800500262564279803b0d1e1a8c4af805d0012001403980450b6e00bc4b2803b0d1e14746bf806700b101764b2805d1276131c4be405d92ca02f4498892f115a0174133896c80bb05d44fa8d1b129901660178013001201142db851d00e6001413c897713922714133892e807728a4022402f89ea0112002c0450012010c4b8802f000a0282017c6d11b1e1a6c2d040058026256402c80450eda0dac71080430b6e002428e855d12e20994169807524ae24c4497884b15a200bc83785990b36017c03080050d3638bc27b85a11b3a16b40d0866307ca1c6c3ce81e710be) (ReplayFast.packedGroup 6 0x14c44b1400f8016004c060400b801e25c4009802d0016006c00e913300660014027924f009225ac498892f11ca25b400f8b1b0a7a258c89d8526803f1a3c3528fd92285006e0078971000225842798013001e00b40028971000200cc0058961009e0b0400d940d023a07d200cc5471285003e007803300d6259400580030a3a005c2ec804309e60062007c00f001600b4001940d09f21ab2007c00b005a004c579801f0ad1002e00786a9281a003c13280170016000c1f780d50069002e00783ef0015003e0078021805a25aa007c02d001e25940108507006e0b0404c80411fd2007c2024037801e2594010803312b200b489a800512b6096443988751072235c41d8901000225c4001851d002e004401f896d12de25a478280550da61d7c32783f10aae3042007c02d0026003a010c0211f2e2582010c00512b6256412c856b0066107400b895d12d225b4010851d12de1b4c109402180060082019c02d0096003401b8033007200d4029800d000a256c4ac825912ca005c58985d90f6e25ac5d98930806f0114016804b001a259401b80170b1a00cc71f8039000a256c4ac8259008e271c4dd93a51389011e009802d0066012c006800512b6259401c895904b2014401b8047006901464b28079129d011e4ac800512b6005c2c6800304b225ac5d988c9056e25ba01bc04b0066005c016800d007200d4001800512b6256412c8013137a25144f689cf008e33dc01b88c50b5620e201ac971006a000464f403980960094028802d009600cc0228038808f162c2648914807300344b28017002600144ad8039008d01160258037007900e62ec8e3f0b1a00e44a289ed069a05440228af90f6d011e00b800d12ca17640098e3f000a256c02b81cf126224d445188cd008e1daa02bc9bd13da4b5c5a34051805a012c0068033007a0144029800d18520de2029c0050d521cca028c033005a007a025c04b0abe2bcc01984f3009f004c027404b8a56012a027d1330031012e02580330aa62bcc27a8020809700b40028033002e10dc4b280ab12e2005c4b2858f005a00144ad8013226624bc568804b15ae4d642a389be809724c4456868a8033001471080188093001400982b105820074899801980322fac6864033859a380c01e8037005a08f2017c9e91a863062016c02f005a00cc34d8aa309f22dd45164043802e25942ec8e3f002600144ad87b3126a23344b0858d0256011c6ae4033805a000c4b78033005e13ec4b28017094a2582019c4f3005f00bc4b1402d805e258c016803309f60122019c0330d3600b44b884fb000a005c4b2858f0bb206b2019d40d1b723884019402192ca25c400b8e2112b20014010895a806b25c40008013000a256c90c81fe806725c40008017000a256c3c68dc5015226f42928944805f00bc01e851b005e004c0258003006a1a6c3c680330ad100d6001896f005e258402786a30096010c00880348087005c28d802f0026012c89385df000a50345d540358086259428d802f0026012c89380170b1a1a8c2ef851b002611d40438035198a1482027c51b005e004c02591270086259400b85df12c2163402388c91146142c63d89688097146c21c800312de08dc017804312ca005c4b0895f099e43844b440458c2e184c2c692d6808700bc00b85df0a3603dc021804512de00144ad8971000210e44de89e70dca4142022d09100d5010e01780f70086004c00b85df0a3600144ad82c91946011449888ad1b35011649a88cd125e216449888ad1096146c0178013224e15ac00b85df000a256c4ac8ef903f200042918ee7099a3d144b8815700fa01fc035894d0d3607b2021c017000a256c15882cd0582256410885c4805f13d4017803b9b161db2017c0170cd6146c2fe802f04222562017c51b0bfa259400b8efb11662144002895b12b238845df895c805b087c4b8402b9212018c779401f85822b2c3c8852d01310076001803a802f259c009c07300022584002895b0aba004c2db878d0f220ac400b848f059a13cc00c884b1262328c2e981f502aa259200cc00512b625641208da2802f004c03985b7005d004e002895b24f643644ae801700260fcc28d800512b60d342ae895f1272152400c8b1b12b201ec62380a080331a6c27a809c802f25744b784f3000a256c03984f512ca258c2f391a120a1004e03983ef00260ac400b401380e60fbc009801791ee06aa009c00512b601cc4b786bf000a00241608959059a0fbc4ad807309e6258c009893912d2027c71c84a8802725044e2809f0dca247c4244009a336001600e896300860064016801d0056005c4b89133003e00040098959000a00244b5896d12c243946bf895f12721c6445689310cb62f0a021c02b12cd00b600e802b12de258c4b3802b002e25c4004801d000a44cc541892f15a20114016858f014100b6015801712e2002400e800522662a0c4978ad1008a24d446680ef17e233541f789da802f0064015801312b2007c1288005003a0024001806b20261bb428e89650b1634f41a487bd126224d4451884b115a23344b18c27127241644b38d7f10062f8400b402b800e13d4002896b000a01cc00f800714521a3c009895904a20074004802b226a20ec40d893111ce00b48728360805b1e6408a8a82805700140038a290056007435283ef013900ae00f80730002))) (q (q (ReplayFast.packedGroup 5 0x940058009007a0ccc06d8001000e032a000c001007a002c00482cb051500060058009059625840008971154e0ccc00882830cb22042008c007001a1074005800912c200044b88aed0ad2036c4b28003002a26dc50c8a0b192e129400840158012001c0058961000225c455380db12ca003420e8aed0ad21a3c19980030a6e0b2c58886350c6e00542ec80190b1a129468b40198016036c001800700121b7c51140158016036c00380090dbe283a004c0090031003e026894a8013003c002895b001216dc00a400f886e006c304800e8037006c27980198032258200dc01912ca0034005801b12ce007c4be897b130a261c54b85e7145218f434781fc80370064006841d001600144ad801b003e25ec00e8984803f01cc00c8965001a1074005800512b6008c45589630bce007c4f48d7f0382253c2a483c6803f25944b185e7000a256c03980231156003420e800b07f23f1429e852900e2007c9df8165059e384200fc00d000a256c20e800b003b35fc0e0895906b6054a00dc019001a002c002895b13ca260450689f31aee35fc4b8894b2266008c2a488ab173500660008073001d0046000800d0062160a006c95f0022002c002895b001a1aa478b808b1ff60052006c011001a0084002895b0032007400a4019803e0084002895b0d56006400d402180160d94072401f80160b1486e401d8016158c2e0400d80220034005800512b63c546b18014801b256400e800b001a259400f801b0a26009c8938d3d004200a406e85d7226a2f4c6b293950b1629ac3eb894d02f2253a014c00d1a7a00142fa895a804300144ad89e1128a16ac5d6401f803a0034002895b00063c644b88d3d000216ac0ab401d801600144ad8557003a2bb478c8014803b002c00e8aa30aae00144ad801b0a262bb40138014803b155c559800a803725c4000929c802300444af89630016157c57690e51546157c00d8da70399006e002895b00331e640398014802f154c576800a8023002c002895b0022005c4ea8073038235fc1b5855d12b21e444a18c7312f20d6c15880231f15005e00590e50abe1e44002903e8023002c008895f0abe2aca008c0111afe002a008c959001600144ad895f0abe004406d879105620d6c4b28959000a256c12c87671271004687280110a3615fc01481cc8027258c2a28018801700144ad800b00260052007c0051911002e00b8013000a256c016800b059a006c0018ecf12e2003c000800d122a27a44e789bd15ae259449188ad1fd600744f0401b801600b400d82cd1c7a439a00dc02d002e003c00689651712257c005802117fe003c016800d002625bc017801712ca) (ReplayFast.packedGroup 3 0x200bc0010016002430f800b001200041b591328023002c00480010022005c6d48aec802f0004050800312de002c004800d15da14f45a64011802200560048001002e258a008c00b001200041b5800d0a361524899800300160024000836b001a30bc5088003001a2c9c4b7400780160024000836b12cd000e001800b00120b2c5d784368007002c00482cb175e25ac00580010012187c4b1896500160024576853d154e1a3c000836b000625c430f913305962ebc006841d0c423fec3ac8fc5073a22ac4568ad1116224c40038959005610140d080ad073e282a003c00b0002002430f836b226600145e0895a8003)) (q (ReplayFast.packedGroup 2 0x35dc00b800512b60d6c3db8935119a25c400d8965001a163c2414013800200440448008800f00740048001002200ec00c800d083a001c00980030a3a006c4b2801716de007c4b891210b1e19ca00fc0090002002c1b5816910210076004801100161a6c553401b89ea0002008c01112d5006600580090c3e) (ReplayFast.packedGroup 1 0x262564005800100120014008803b0032005c1b5800d12b60d6c3db8931115a003c00a801312b2000c0058001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h20 h58 h59 h60 h61 h63 h64 h84 h105 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1095 70),Z4133,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1769 u3 3),(R Z2431 u127 127)⟩,⟨⟨(R Z495 u3 3),Z3651,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1312,(R u70 Z1938 70),Z2630⟩,⟨⟨(R u6 Z653 6),Z3828,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1485,(R u121 (R u105 Z2107 105) 121),Z2786⟩,⟨⟨(R u65 Z821 65),Z4055,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1590,Z2311,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3488,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z1130 7),Z4156,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1801,Z2470⟩,⟨⟨Z543,Z3708,Z543,Z543⟩,Z1354,(R u7 Z1973 7),Z2679⟩,⟨⟨(R u7 Z695 7),Z3875,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1510,(R (R Z2191 u41 41) u59 59),Z2806⟩,⟨⟨Z898,Z4073,Z898,Z898⟩,(R Z1636 u128 128),Z2342,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3566,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1186 u8 8) u20 20),Z1849,(R u57 Z2503 57)⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,(R u124 Z1405 124),Z2011,Z2729⟩,⟨⟨(R u71 Z730 71),Z4019,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1530,Z2225,Z2833⟩,⟨⟨Z1015,Z4093,Z1015,Z1015⟩,(R u105 (R u65 Z1684 65) 105),Z2369,Z3318⟩⟩,⟨⟨⟨Z453,Z3603,Z453,Z453⟩,(R u57 Z1235 57),(R Z1900 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z619,Z3784,Z619,Z619⟩,(R Z1451 u61 61),Z2048,Z2761⟩,⟨⟨Z778,(R (R Z4037 u20 20) u84 84),Z778,Z778⟩,(R u63 Z1552 63),(R u124 Z2265 124),(R Z2881 u64 64)⟩,⟨⟨(R Z1053 u69 69),Z4113,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2389,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3427,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1102 70),Z4138,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,Z2435⟩,⟨⟨Z510,Z3658,Z510,Z510⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1946 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3833,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1490,Z2135,Z2791⟩,⟨⟨Z845,Z4059,Z845,Z845⟩,(R Z1612 u64 64),(R Z2326 u125 125),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3501,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),Z1824,(R Z2482 u128 128)⟩,⟨⟨Z557,Z3716,Z557,Z557⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1978 7),(R u124 Z2687 124)⟩,⟨⟨(R u7 Z703 7),Z3879,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1514,(R (R Z2196 u41 41) u59 59),(R u63 Z2811 63)⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z4079,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,(R u1 Z1644 1),Z2348,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3574,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1204,Z1853,Z2541⟩,⟨⟨Z590,Z3760,Z590,Z590⟩,Z1413,Z2022,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z745,Z4023,Z745,Z745⟩,Z1534,Z2232,Z2839⟩,⟨⟨(R Z1027 u5 5),Z4097,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1701,Z2376,Z3323⟩⟩,⟨⟨⟨Z466,Z3614,Z466,Z466⟩,Z1275,(R u6 Z1909 6),Z2594⟩,⟨⟨(R Z628 u69 69),Z3791,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1456,(R Z2059 u72 72),Z2766⟩,⟨⟨(R Z787 u72 72),(R (R Z4041 u20 20) u84 84),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1562,Z2271,Z2886⟩,⟨⟨(R u6 Z1060 6),Z4117,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1742 u66 66),(R u63 Z2396 63),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3437,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u7 Z1113 7),Z4143,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,(R Z2456 u64 64)⟩,⟨⟨(R Z521 u67 67),Z3666,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1330,(R u70 Z1951 70),Z2648⟩,⟨⟨(R u70 Z676 70),Z3840,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1494,(R (R Z2142 u41 41) u58 58),Z2796⟩,⟨⟨(R (R Z868 u2 2) u20 20),Z4065,(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,Z1618,Z2333,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z368,Z3522,Z368,Z368⟩,(R u71 Z1153 71),Z1830,(R Z2486 u128 128)⟩,⟨⟨Z565,Z3722,Z565,Z565⟩,Z1375,(R u71 Z1994 71),Z2701⟩,⟨⟨(R u71 Z714 71),Z3883,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1519,Z2203,(R u63 Z2815 63)⟩,⟨⟨Z942,Z4083,Z942,Z942⟩,(R u1 Z1656 1),Z2358,(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z425,Z3579,Z425,Z425⟩,(R u57 Z1220 57),(R Z1874 u5 5),(R Z2563 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3769,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1422 u84 84),(R Z2033 u8 8),Z2753⟩,⟨⟨Z758,Z4027,Z758,Z758⟩,(R u63 Z1541 63),Z2241,(R Z2854 u127 127)⟩,⟨⟨Z1035,Z4103,Z1035,Z1035⟩,Z1710,Z2381,Z3335⟩⟩,⟨⟨⟨Z474,Z3620,Z474,Z474⟩,(R Z1291 u58 58),(R u6 Z1918 6),Z2610⟩,⟨⟨(R u6 Z638 6),Z3806,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1476 u89 89) u125 125),(R Z2063 u72 72),Z2771⟩,⟨⟨(R u1 Z795 1),(R (R Z4046 u20 20) u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1571,(R (R Z2297 u41 41) u61 61),Z2892⟩,⟨⟨(R u6 Z1071 6),Z4123,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,Z2404,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3446,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z1122 7),Z4149,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1796 u67 67),(R Z2461 u64 64)⟩,⟨⟨Z527,Z3689,Z527,Z527⟩,(R Z1346 u59 59),(R u7 Z1965 7),Z2674⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,Z1500,(R Z2169 u122 122),Z2802⟩,⟨⟨Z889,Z4069,Z889,Z889⟩,Z1625,Z2337,Z3158⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3557,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,Z1842,(R u57 Z2496 57)⟩,⟨⟨Z574,Z3737,Z574,Z574⟩,Z1387,(R u71 Z2002 71),Z2712⟩,⟨⟨(R u71 Z723 71),(R (R Z4015 u20 20) u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1525,(R u105 Z2211 105),(R u63 Z2821 63)⟩,⟨⟨(R (R Z949 u67 67) u84 84),Z4088,(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,(R u65 Z1673 65),Z2365,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z440,Z3591,Z440,Z440⟩,(R u57 Z1229 57),Z1886,Z2580⟩,⟨⟨Z610,Z3776,Z610,Z610⟩,Z1433,Z2039,Z2757⟩,⟨⟨Z769,(R (R Z4033 u20 20) u84 84),Z769,Z769⟩,Z1546,Z2258,Z2859⟩,⟨⟨Z1043,Z4107,Z1043,Z1043⟩,Z1720,(R u63 Z2385 63),Z3351⟩⟩,⟨⟨⟨Z481,Z3635,Z481,Z481⟩,(R Z1295 u58 58),(R u6 Z1924 6),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3824,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1480 u89 89) u125 125),(R u121 (R u105 Z2100 105) 121),Z2782⟩,⟨⟨(R u1 Z806 1),Z4051,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1584 u127 127),(R u105 Z2303 105),Z2904⟩,⟨⟨(R u70 Z1086 70),Z4127,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1754,Z2415,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3420,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z1097 70),Z4134,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1773,(R Z2432 u127 127)⟩,⟨⟨(R Z496 u3 3),Z3652,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1940 70),Z2639⟩,⟨⟨(R u70 Z661 70),Z3829,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,(R u121 (R u105 Z2109 105) 121),Z2787⟩,⟨⟨(R u65 Z824 65),Z4056,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1609 u64 64),(R u105 Z2313 105),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3491,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1139 71),Z4158,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,Z2472⟩,⟨⟨Z550,Z3710,Z550,Z550⟩,Z1356,(R u7 Z1974 7),(R u124 Z2681 124)⟩,⟨⟨(R u7 Z697 7),Z3876,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1511,(R (R Z2193 u41 41) u59 59),Z2807⟩,⟨⟨Z913,Z4075,Z913,Z913⟩,(R Z1637 u128 128),Z2343,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3569,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1191,Z1850,(R u57 Z2505 57)⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,Z1407,Z2016,Z2730⟩,⟨⟨(R u71 Z732 71),Z4020,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1531,Z2227,Z2835⟩,⟨⟨Z1019,Z4094,Z1019,Z1019⟩,Z1693,Z2371,Z3319⟩⟩,⟨⟨⟨Z457,Z3606,Z457,Z457⟩,Z1237,(R Z1901 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z622,Z3786,Z622,Z622⟩,(R Z1452 u61 61),Z2049,Z2762⟩,⟨⟨Z781,(R (R Z4038 u20 20) u84 84),Z781,Z781⟩,(R u63 Z1553 63),(R u124 Z2266 124),(R Z2883 u64 64)⟩,⟨⟨(R Z1054 u69 69),Z4114,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1733,(R u63 Z2390 63),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3432,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z1103 70),Z4140,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,Z2437⟩,⟨⟨Z512,Z3661,Z512,Z512⟩,(R Z1321 u122 122),(R u70 Z1947 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3835,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1491,(R (R Z2138 u41 41) u58 58),Z2792⟩,⟨⟨Z854,Z4061,Z854,Z854⟩,Z1614,Z2329,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3517,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),Z1826,Z2483⟩,⟨⟨Z559,Z3718,Z559,Z559⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1988 71),(R u124 Z2690 124)⟩,⟨⟨(R u7 Z704 7),Z3880,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,(R u105 Z2198 105),Z2812⟩,⟨⟨Z935,Z4080,Z935,Z935⟩,(R u1 Z1647 1),Z2351,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3575,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R (R Z1210 u72 72) u84 84),Z1860,Z2547⟩,⟨⟨Z596,Z3761,Z596,Z596⟩,(R u124 Z1414 124),Z2023,(R Z2750 u125 125)⟩,⟨⟨Z749,Z4024,Z749,Z749⟩,Z1535,Z2234,Z2844⟩,⟨⟨Z1031,Z4098,Z1031,Z1031⟩,Z1704,Z2377,Z3327⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3615,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1277,(R u6 Z1912 6),Z2600⟩,⟨⟨(R Z631 u69 69),Z3801,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1457,(R Z2060 u72 72),Z2767⟩,⟨⟨(R Z789 u72 72),(R (R Z4042 u20 20) u84 84),(R Z789 u72 72),(R Z789 u72 72)⟩,Z1563,Z2276,Z2888⟩,⟨⟨(R u6 Z1063 6),Z4118,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1743 u66 66),(R u63 Z2398 63),Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3441,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u7 Z1116 7),Z4145,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,(R Z2458 u64 64)⟩,⟨⟨(R Z522 u67 67),Z3668,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1334,Z1952,Z2650⟩,⟨⟨(R u70 Z677 70),Z3841,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1496,(R Z2143 u58 58),Z2797⟩,⟨⟨Z876,Z4066,Z876,Z876⟩,Z1619,Z2334,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3524,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),Z1836,(R Z2487 u128 128)⟩,⟨⟨Z566,Z3724,Z566,Z566⟩,Z1376,(R u71 Z1997 71),Z2706⟩,⟨⟨(R u71 Z717 71),Z3884,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1520,Z2205,(R u63 Z2817 63)⟩,⟨⟨(R (R Z945 u67 67) u84 84),Z4084,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,(R u1 Z1659 1),Z2359,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z431,Z3581,Z431,Z431⟩,(R u57 Z1223 57),(R Z1875 u5 5),(R Z2565 u58 58)⟩,⟨⟨(R Z604 u5 5),Z3773,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1428,(R Z2034 u8 8),Z2754⟩,⟨⟨(R Z760 u8 8),Z4028,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u63 Z1543 63),(R u124 Z2252 124),(R Z2856 u127 127)⟩,⟨⟨Z1037,Z4104,Z1037,Z1037⟩,(R Z1715 u2 2),Z2382,Z3337⟩⟩,⟨⟨⟨Z477,Z3623,Z477,Z477⟩,(R Z1292 u58 58),(R u6 Z1920 6),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3811,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1477 u89 89) u125 125),(R u121 (R u105 Z2093 105) 121),Z2776⟩,⟨⟨(R u1 Z798 1),Z4048,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1572,(R (R Z2299 u41 41) u61 61),Z2897⟩,⟨⟨(R u6 Z1073 6),Z4124,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,Z2410,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3465,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1126 7),Z4151,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1798 u67 67),Z2465⟩,⟨⟨Z528,Z3690,Z528,Z528⟩,(R Z1347 u59 59),(R u7 Z1967 7),(R u124 Z2675 124)⟩,⟨⟨(R u7 Z688 7),Z3868,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1502,Z2170,Z2803⟩,⟨⟨(R (R Z892 u66 66) u84 84),Z4070,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,Z1630,Z2339,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3559,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1172,Z1846,(R u57 Z2497 57)⟩,⟨⟨Z575,Z3739,Z575,Z575⟩,(R (R Z1400 u20 20) u60 60),(R u71 Z2003 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z726 71),Z4016,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1526,(R Z2221 u123 123),(R u63 Z2823 63)⟩,⟨⟨Z1004,Z4090,Z1004,Z1004⟩,(R u105 (R u65 Z1675 65) 105),Z2366,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3593,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1231 57),Z1890,Z2583⟩,⟨⟨Z612,Z3778,Z612,Z612⟩,Z1439,Z2042,Z2758⟩,⟨⟨Z772,(R (R Z4034 u20 20) u84 84),Z772,Z772⟩,(R u63 Z1547 63),(R u124 Z2259 124),Z2862⟩,⟨⟨Z1045,Z4108,Z1045,Z1045⟩,Z1722,Z2386,Z3352⟩⟩,⟨⟨⟨Z484,Z3641,Z484,Z484⟩,Z1306,(R u6 Z1925 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3825,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,(R u121 (R u105 Z2102 105) 121),Z2783⟩,⟨⟨(R u1 Z808 1),Z4052,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1585 u127 127),Z2306,(R Z2906 u128 128)⟩,⟨⟨(R u70 Z1089 70),Z4128,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2419,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1099 70),Z4135,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,(R Z2433 u127 127)⟩,⟨⟨Z503,Z3654,Z503,Z503⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1941 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3830,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,(R u105 Z2112 105),Z2788⟩,⟨⟨(R u65 Z830 65),Z4057,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1610 u64 64),(R u105 Z2315 105),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3495,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1142 71),Z4160,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1811,Z2474⟩,⟨⟨Z551,Z3712,Z551,Z551⟩,Z1365,(R u7 Z1976 7),(R u124 Z2684 124)⟩,⟨⟨(R u7 Z700 7),Z3877,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1512,(R (R Z2194 u41 41) u59 59),(R u63 Z2808 63)⟩,⟨⟨Z916,Z4077,Z916,Z916⟩,(R Z1638 u128 128),Z2345,Z3204⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3570,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1193,Z1851,(R u57 Z2506 57)⟩,⟨⟨Z583,Z3758,Z583,Z583⟩,(R u124 Z1408 124),Z2017,Z2736⟩,⟨⟨Z735,Z4021,Z735,Z735⟩,Z1532,Z2228,Z2836⟩,⟨⟨Z1022,Z4095,Z1022,Z1022⟩,Z1695,Z2372,Z3320⟩⟩,⟨⟨⟨Z459,Z3610,Z459,Z459⟩,Z1269,(R Z1903 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z625,Z3787,Z625,Z625⟩,(R Z1453 u61 61),Z2051,Z2764⟩,⟨⟨Z784,(R (R Z4039 u20 20) u84 84),Z784,Z784⟩,Z1555,(R u124 Z2268 124),(R Z2884 u64 64)⟩,⟨⟨(R Z1055 u69 69),Z4115,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1736,(R u63 Z2392 63),Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z3433,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1105,Z4141,Z1105,Z1105⟩,Z1780,Z2442⟩,⟨⟨Z516,Z3663,Z516,Z516⟩,Z1322,(R u70 Z1949 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3837,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1492,(R (R Z2140 u41 41) u58 58),Z2793⟩,⟨⟨Z863,Z4063,Z863,Z863⟩,Z1615,Z2330,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3519,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),Z1827,(R Z2484 u128 128)⟩,⟨⟨Z560,Z3719,Z560,Z560⟩,(R Z1373 u123 123),(R u71 Z1991 71),(R Z2696 u84 84)⟩,⟨⟨(R u7 Z706 7),Z3881,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,(R u105 Z2200 105),Z2813⟩,⟨⟨Z937,Z4081,Z937,Z937⟩,(R u1 Z1650 1),Z2353,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨Z421,Z3577,Z421,Z421⟩,(R (R Z1212 u72 72) u84 84),Z1866,Z2551⟩,⟨⟨Z599,Z3762,Z599,Z599⟩,(R u124 Z1417 124),Z2025,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z752,Z4025,Z752,Z752⟩,(R u63 Z1538 63),Z2236,Z2845⟩,⟨⟨Z1032,Z4100,Z1032,Z1032⟩,Z1705,Z2378,Z3328⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3616,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1280,(R u6 Z1914 6),Z2606⟩,⟨⟨Z633,Z3803,Z633,Z633⟩,Z1462,(R Z2061 u72 72),Z2768⟩,⟨⟨(R Z791 u72 72),(R (R Z4043 u20 20) u84 84),(R Z791 u72 72),(R Z791 u72 72)⟩,Z1565,Z2278,Z2889⟩,⟨⟨(R u6 Z1067 6),Z4119,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1744 u66 66),(R u63 Z2399 63),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3443,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1118 7),Z4147,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1794 u67 67),(R Z2459 u64 64)⟩,⟨⟨(R Z524 u67 67),Z3670,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1344 u59 59),Z1958,Z2653⟩,⟨⟨(R u70 Z679 70),Z3854,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1497,(R u105 Z2145 105),Z2800⟩,⟨⟨Z878,Z4067,Z878,Z878⟩,Z1621,Z2335,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3546,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),Z1837,(R u57 Z2490 57)⟩,⟨⟨Z567,Z3733,Z567,Z567⟩,Z1378,(R u71 Z1999 71),Z2707⟩,⟨⟨(R u71 Z720 71),Z3885,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1522,(R u105 Z2207 105),Z2819⟩,⟨⟨(R (R Z947 u67 67) u84 84),Z4085,(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,(R Z1661 u41 41),Z2361,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z434,Z3583,Z434,Z434⟩,(R u57 Z1225 57),Z1880,(R Z2567 u58 58)⟩,⟨⟨Z607,Z3774,Z607,Z607⟩,Z1430,(R Z2035 u8 8),Z2755⟩,⟨⟨(R Z761 u8 8),Z4030,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u63 Z1544 63),(R u124 Z2255 124),(R Z2857 u127 127)⟩,⟨⟨Z1039,Z4105,Z1039,Z1039⟩,(R Z1716 u2 2),Z2383,Z3339⟩⟩,⟨⟨⟨Z478,Z3629,Z478,Z478⟩,(R Z1293 u58 58),(R u6 Z1921 6),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3817,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1478 u125 125),(R u121 (R u105 Z2096 105) 121),Z2780⟩,⟨⟨(R u1 Z802 1),Z4049,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1582 u127 127),(R (R Z2301 u41 41) u61 61),Z2898⟩,⟨⟨(R u6 Z1074 6),Z4125,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2412,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3469,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1127 7),Z4153,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2466⟩,⟨⟨Z530,Z3696,Z530,Z530⟩,(R Z1348 u59 59),(R u7 Z1968 7),Z2676⟩,⟨⟨(R u7 Z691 7),Z3873,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1508,Z2177,Z2804⟩,⟨⟨(R (R Z894 u66 66) u84 84),Z4071,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,Z1634,Z2340,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3563,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1178,Z1847,(R u57 Z2499 57)⟩,⟨⟨Z577,Z3746,Z577,Z577⟩,Z1402,(R u71 Z2004 71),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z727 71),Z4017,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1528,Z2223,(R u63 Z2824 63)⟩,⟨⟨Z1006,Z4091,Z1006,Z1006⟩,(R u65 Z1679 65),Z2367,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3596,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1232 57),Z1892,Z2586⟩,⟨⟨Z616,Z3780,Z616,Z616⟩,Z1440,Z2043,Z2759⟩,⟨⟨Z775,(R (R Z4035 u20 20) u84 84),Z775,Z775⟩,(R u63 Z1549 63),(R u124 Z2261 124),Z2872⟩,⟨⟨Z1048,Z4109,Z1048,Z1048⟩,Z1725,Z2387,Z3353⟩⟩,⟨⟨⟨Z490,Z3642,Z490,Z490⟩,Z1307,Z1926,Z2626⟩,⟨⟨(R u6 Z650 6),Z3826,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,(R u121 (R u105 Z2104 105) 121),Z2784⟩,⟨⟨(R u1 Z809 1),Z4053,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1586 u127 127),(R u105 Z2307 105),(R Z2907 u128 128)⟩,⟨⟨(R u70 Z1091 70),Z4130,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2421,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3425,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1100 70),Z4136,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,(R Z2434 u127 127)⟩,⟨⟨Z506,Z3656,Z506,Z506⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1944 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3831,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,Z2117,Z2790⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4058,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1611 u64 64),(R u105 Z2320 105),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3498,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z1144 71),Z4163,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1820,Z2479⟩,⟨⟨Z553,Z3713,Z553,Z553⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1977 7),Z2685⟩,⟨⟨(R u7 Z701 7),Z3878,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,(R Z2195 u59 59),Z2810⟩,⟨⟨(R (R Z919 u3 3) u20 20),Z4078,(R (R Z919 u3 3) u20 20),(R (R Z919 u3 3) u20 20)⟩,(R Z1639 u128 128),Z2346,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3572,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1198,Z1852,Z2511⟩,⟨⟨Z584,Z3759,Z584,Z584⟩,(R u124 Z1411 124),Z2019,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z739,Z4022,Z739,Z739⟩,Z1533,Z2230,Z2838⟩,⟨⟨(R Z1025 u5 5),Z4096,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,Z2374,Z3321⟩⟩,⟨⟨⟨Z463,Z3613,Z463,Z463⟩,Z1274,Z1905,(R Z2593 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3789,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1454 u61 61),Z2054,Z2765⟩,⟨⟨(R Z786 u72 72),(R (R Z4040 u20 20) u84 84),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1561,(R u124 Z2269 124),(R Z2885 u64 64)⟩,⟨⟨Z1057,Z4116,Z1057,Z1057⟩,(R Z1741 u66 66),(R u63 Z2394 63),Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z3434,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1110,Z4142,Z1110,Z1110⟩,Z1784,Z2448⟩,⟨⟨Z519,Z3665,Z519,Z519⟩,Z1328,(R u70 Z1950 70),Z2647⟩,⟨⟨(R u70 Z674 70),Z3839,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1493,(R (R Z2141 u41 41) u58 58),Z2794⟩,⟨⟨(R (R Z866 u2 2) u20 20),Z4064,(R (R Z866 u2 2) u20 20),(R (R Z866 u2 2) u20 20)⟩,Z1616,Z2332,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3521,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1152 71),Z1828,(R Z2485 u128 128)⟩,⟨⟨Z561,Z3721,Z561,Z561⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1993 71),Z2700⟩,⟨⟨Z709,Z3882,Z709,Z709⟩,Z1518,Z2201,(R u63 Z2814 63)⟩,⟨⟨Z939,Z4082,Z939,Z939⟩,(R u1 Z1653 1),Z2357,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z424,Z3578,Z424,Z424⟩,(R (R Z1215 u72 72) u84 84),Z1869,(R Z2562 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3763,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u124 Z1420 124),Z2028,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z755,Z4026,Z755,Z755⟩,Z1540,Z2238,(R Z2853 u127 127)⟩,⟨⟨Z1034,Z4102,Z1034,Z1034⟩,Z1707,Z2380,Z3333⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3619,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1283,(R u6 Z1915 6),Z2607⟩,⟨⟨(R u6 Z635 6),Z3805,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,(R Z2062 u72 72),Z2770⟩,⟨⟨Z792,(R (R Z4044 u20 20) u84 84),Z792,Z792⟩,Z1566,Z2280,Z2891⟩,⟨⟨(R u6 Z1069 6),Z4121,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1745 u66 66),(R u63 Z2401 63),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3445,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1120 7),Z4148,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1795 u67 67),(R Z2460 u64 64)⟩,⟨⟨(R Z526 u67 67),Z3672,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1345 u59 59),(R u7 Z1962 7),Z2659⟩,⟨⟨Z682,Z3861,Z682,Z682⟩,Z1499,(R u105 Z2150 105),Z2801⟩,⟨⟨Z880,Z4068,Z880,Z880⟩,Z1624,Z2336,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3548,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1158,Z1839,(R u57 Z2493 57)⟩,⟨⟨Z570,Z3735,Z570,Z570⟩,Z1381,(R u71 Z2000 71),Z2710⟩,⟨⟨(R u71 Z721 71),Z3886,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1523,(R u105 Z2209 105),(R u63 Z2820 63)⟩,⟨⟨(R (R Z948 u67 67) u84 84),Z4086,(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,(R u65 Z1670 65),Z2363,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z437,Z3589,Z437,Z437⟩,(R u57 Z1226 57),Z1883,Z2579⟩,⟨⟨Z609,Z3775,Z609,Z609⟩,Z1431,Z2038,Z2756⟩,⟨⟨Z768,(R (R Z4032 u20 20) u84 84),Z768,Z768⟩,Z1545,(R u124 Z2257 124),(R Z2858 u127 127)⟩,⟨⟨Z1041,Z4106,Z1041,Z1041⟩,(R Z1718 u2 2),Z2384,Z3341⟩⟩,⟨⟨⟨Z480,Z3632,Z480,Z480⟩,(R Z1294 u58 58),(R u6 Z1923 6),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3823,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1479 u89 89) u125 125),(R u121 (R u105 Z2098 105) 121),Z2781⟩,⟨⟨(R u1 Z804 1),Z4050,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1583 u127 127),(R (R Z2302 u41 41) u61 61),Z2901⟩,⟨⟨(R u6 Z1077 6),Z4126,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1752,Z2413,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1129 7),Z4154,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2468⟩,⟨⟨Z533,Z3707,Z533,Z533⟩,Z1353,(R u7 Z1971 7),(R u124 Z2678 124)⟩,⟨⟨(R u7 Z694 7),Z3874,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1509,Z2179,Z2805⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z4072,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,(R Z1635 u128 128),Z2341,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3564,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R Z1184 u8 8) u20 20),Z1848,(R u57 Z2502 57)⟩,⟨⟨Z578,Z3749,Z578,Z578⟩,Z1404,Z2005,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z729 71),Z4018,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1529,Z2224,Z2829⟩,⟨⟨Z1013,Z4092,Z1013,Z1013⟩,(R u105 (R u65 Z1681 65) 105),Z2368,Z3317⟩⟩,⟨⟨⟨Z450,Z3602,Z450,Z450⟩,(R u57 Z1234 57),Z1895,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z618,Z3782,Z618,Z618⟩,(R Z1450 u61 61),Z2045,Z2760⟩,⟨⟨Z777,(R (R Z4036 u20 20) u84 84),Z777,Z777⟩,(R u63 Z1550 63),(R u124 Z2263 124),(R Z2880 u64 64)⟩,⟨⟨(R Z1051 u69 69),Z4111,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,(R u63 Z2388 63),Z3359⟩⟩,⟨⟨⟨Z493,Z3644,Z493,Z493⟩,Z1309,(R u70 Z1935 70),Z2627⟩,⟨⟨(R u6 Z651 6),Z3827,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1483,(R u121 (R u105 Z2106 105) 121),Z2785⟩,⟨⟨(R u1 Z811 1),Z4054,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1587,(R u105 Z2309 105),Z2908⟩,⟨⟨(R u70 Z1093 70),Z4132,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u3 3),(R Z2429 u127 127),Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
