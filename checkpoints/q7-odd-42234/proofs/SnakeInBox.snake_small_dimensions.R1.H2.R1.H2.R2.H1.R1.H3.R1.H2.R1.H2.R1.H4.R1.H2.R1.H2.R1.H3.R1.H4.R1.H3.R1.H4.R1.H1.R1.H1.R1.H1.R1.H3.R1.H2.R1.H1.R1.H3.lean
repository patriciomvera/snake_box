import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 105564391079976) (lf 1335443) (lf 1335443)) (lf 6863008549520194945170) (lf 14966989007) (lf 139104127639757)) (node (node (lf 10268876937) (lf 131954818023496) (lf 10268876937) (lf 10268876937)) (lf 12953526425) (lf 1761433) (lf 1024085)) (node (lf 15235113123) (lf 106115691372703) (lf 6376087639) (lf 3178785)) (node (lf 129205167038635) (lf 1468229559387799623) (lf 128108608413863) (lf 3375461))) (node (node (node (lf 13825851550) (lf 117659824472116) (lf 13825851550) (lf 13825851550)) (lf 846777897163456660) (lf 123709085573325) (lf 62129856929895)) (node (node (lf 837756402579759250) (lf 138552827412566) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276699) (lf 122610379350227) (lf 140754468831452)) (node (lf 1368103) (lf 11806208974138999439392) (lf 1585320401323032608) (lf 3391797)) (node (lf 15906250925) (lf 180326886875206) (lf 57731139051561) (lf 3482023))) (node (node (node (lf 117108525703317) (lf 126456051843126) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552530086) (lf 14430134419) (lf 131407411994799)) (node (node (lf 10805829783) (lf 128658296356966) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 53332555817045) (lf 141304224555201)) (node (lf 1035923583082487970) (lf 9445602264933327044768) (lf 15369789603) (lf 3522881)) (node (lf 12819226791) (lf 181426532761675) (lf 16175145161) (lf 1474612))) (node (node (node (lf 118209782145171) (lf 116561118134336) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 990909030104334484) (lf 132507192107241)) (node (lf 123708011454623) (lf 9298023808194401697948) (lf 139103322218653) (lf 3211535)) (node (lf 128104984289447) (lf 125908377182403) (lf 130307497435301) (lf 3359063)) (node (lf 132504104607917) (lf 13758980293) (lf 1071986469458690218) (lf 100065759117336)))) (node (node (node (node (lf 110512261243017) (lf 119858042454056) (lf 110512261243017) (lf 110512261243017)) (lf 101716973740197) (lf 16040714443) (lf 132507057823917)) (node (node (lf 155035032076315) (lf 123159530176596) (lf 155035032076315) (lf 155035032076315)) (lf 34638710399003) (lf 1745049) (lf 696373)) (node (lf 99517413499043) (lf 864796144299327646) (lf 123710025195679) (lf 3260711)) (node (lf 129205167022243) (lf 118211393151171) (lf 1044962122311188646) (lf 3424615))) (node (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (lf 34638307581975) (lf 132506252353741) (lf 7584211023)) (node (node (lf 10537361557) (lf 128657491050586) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 121510733439131) (lf 1153060608667254972)) (node (lf 1324114369164197927) (lf 106115691389105) (lf 17248821471) (lf 3424567)) (node (lf 8707709976289488486564) (lf 110514274869385) (lf 128108608659657) (lf 3219847))) (node (node (node (lf 954848893111279762) (lf 105565599039546) (lf 954848893111279762) (lf 954848893111279762)) (lf 855784546461073558) (lf 1744981) (lf 1080995317645164718)) (node (node (lf 14966579355) (lf 138554169589866) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 123709890978005) (lf 1157563658807279808)) (node (lf 1384489) (lf 14161584323) (lf 15772442819) (lf 3375433)) (node (lf 1450033) (lf 129206509478091) (lf 1925227) (lf 1638472))) (node (node (node (lf 963870386017198226) (lf 125357211287616) (lf 963870386017198226) (lf 963870386017198226)) (lf 106115288719529) (lf 188022797295638) (lf 141303419314385)) (node (lf 1008894837821505688) (lf 1564735) (lf 8265136760400524181660) (lf 3227927)) (node (lf 8560118009301034123428) (lf 125908377247941) (lf 1062975421309026468) (lf 3490135)) (node (lf 1080969475564880044) (lf 14832771277) (lf 1941613) (lf 116558433779736)))) (node (node (node (node (lf 1417373) (lf 128654135607336) (lf 1417373) (lf 1417373)) (lf 103916265447589) (lf 8781650092566125297862) (lf 139104127590573)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371881811994) (lf 1008923978503880856) (lf 1908921)) (node (lf 125905692598437) (lf 1581121) (lf 1008928926708973726) (lf 3457321)) (node (lf 1053944578930204834) (lf 963883583378350274) (lf 62129454243941) (lf 3359083))) (node (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 1080987069898670280) (lf 7449960495)) (node (node (lf 12684894365) (lf 126458870415456) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 122610245001371) (lf 210014103650366)) (node (lf 100617059377319) (lf 106115557171377) (lf 17248821469) (lf 3359035)) (node (lf 7449468967) (lf 15638012103) (lf 132506789404841) (lf 3383707))) (node (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 14295916693) (lf 62129856913457)) (node (lf 8191210140627843104918) (lf 106115557138589) (lf 121510733455565) (lf 3285391)) (node (lf 1333122667527872550) (lf 15235342531) (lf 130307766132963) (lf 3490121)) (node (lf 97318524526761) (lf 120410416439491) (lf 131407546245323) (lf 1835104))) (node (node (node (lf 31338296188951) (lf 138551351017536) (lf 31338296188951) (lf 31338296188951)) (lf 12416639129) (lf 14967038151) (lf 9445818464107209818288)) (node (lf 11208532131) (lf 4362592303) (lf 1826911) (lf 3424537)) (node (lf 8560118009301034107016) (lf 1026937276964839618) (lf 1612349146718330950) (lf 3490139)) (node (lf 12550840499) (lf 15906611405) (lf 68727060930661) (lf 125354526933016)))) (node (node (node (node (lf 148439304618014) (lf 102266661453876) (lf 148439304618014) (lf 148439304618014)) (lf 846777897163571364) (lf 62128917192783) (lf 9298240007368015970476)) (node (node (lf 102815008776339) (lf 125358687682646) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648939) (lf 1558297154291458122) (lf 141304224653533)) (node (lf 1026915284316102818) (lf 11806208975238779568176) (lf 53332689952801) (lf 3260715)) (node (lf 12684992683) (lf 1035945575865442498) (lf 62129454243881) (lf 3375473))) (node (node (node (lf 99516339626131) (lf 117659958689846) (lf 99516339626131) (lf 99516339626131)) (lf 101717107859607) (lf 14295916739) (lf 132507192090799)) (node (node (lf 14832607389) (lf 126459138850916) (lf 14832607389) (lf 14832607389)) (lf 68723839311925) (lf 999920078253801626) (lf 17249050849)) (node (lf 127005338427555) (lf 7121298999747529801888) (lf 9445746397716005126304) (lf 3178813)) (node (lf 16040468655) (lf 15638012101) (lf 132506789388489) (lf 3506559))) (node (node (node (lf 100615985504407) (lf 128655343566906) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542185) (lf 14832804037) (lf 13577312605488510992432)) (node (lf 53330676293657) (lf 139100905971885) (lf 139103053766813) (lf 3514795)) (node (lf 97318121824421) (lf 117111478853827) (lf 125909316706469) (lf 3375445)) (node (lf 132503030849705) (lf 981897982156300482) (lf 131407411962027) (lf 1966192))) (node (node (node (lf 153935386247193) (lf 123158724870216) (lf 153935386247193) (lf 153935386247193)) (lf 101716973658265) (lf 999917328870719638) (lf 1859763)) (node (lf 11476983971) (lf 106115691405495) (lf 6510338135) (lf 3162395)) (node (lf 102816082665643) (lf 56630687899719) (lf 1612349146650951718) (lf 3473761)) (node (lf 12282388643) (lf 5302214727) (lf 132507057873069) (lf 138548666662936))))) (node (node (node (node (node (lf 1597587) (lf 109962437656616) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 16040730831) (lf 139104127639725)) (node (node (lf 12416393365) (lf 138551887888456) (lf 12416393365) (lf 12416393365)) (lf 12416524441) (lf 15101239497) (lf 1024053)) (node (lf 8338730055520019054755) (lf 105015911309487) (lf 6376054863) (lf 3277089)) (node (lf 102816082649251) (lf 113812943986883) (lf 131407143297191) (lf 3391845))) (node (node (node (lf 10134659219) (lf 119858847760436) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 132505178595533) (lf 7584211051)) (node (node (lf 981871590655615122) (lf 123159932829786) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 122610379350219) (lf 140754468831420)) (node (lf 30239724216359) (lf 106115691421881) (lf 15101321437) (lf 3424565)) (node (lf 12684992677) (lf 1477237857751474246) (lf 62129453998121) (lf 3506545))) (node (node (node (lf 117110136316053) (lf 128655075131446) (lf 117110136316053) (lf 117110136316053)) (lf 855785096552530070) (lf 14698569923) (lf 1080995317913796814)) (node (node (lf 12819112095) (lf 131956831289446) (lf 12819112095) (lf 12819112095)) (lf 139101174472891) (lf 68725987057755) (lf 17248952545)) (node (lf 1035927981128999074) (lf 9445602263833815416992) (lf 15772475619) (lf 3547567)) (node (lf 16040452263) (lf 1486246157188972619) (lf 16175145129) (lf 1490998))) (node (node (node (lf 118209782210711) (lf 117660629778496) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 1761367) (lf 141303419363565)) (node (lf 123708011454621) (lf 9298023808194401632412) (lf 139103053717709) (lf 3244303)) (node (lf 101716705222821) (lf 117111747322053) (lf 1062977070778040516) (lf 3408215)) (node (lf 132504104607913) (lf 14832738507) (lf 1071986469458493610) (lf 102264782405656)))) (node (node (node (node (lf 11275534473) (lf 123156577386536) (lf 11275534473) (lf 11275534473)) (lf 103915996995749) (lf 14966972615) (lf 139104396091597)) (node (node (lf 155037179559963) (lf 125358553464916) (lf 155037179559963) (lf 155037179559963)) (lf 33539064422427) (lf 1843401) (lf 2105577)) (node (lf 125905692565667) (lf 864796144299262110) (lf 122610245099727) (lf 3375401)) (node (lf 837765199746654370) (lf 127007486173379) (lf 1071984270166769830) (lf 3457383))) (node (node (node (lf 10403111059) (lf 128654940913716) (lf 10403111059) (lf 10403111059)) (lf 1396149973103861798) (lf 1008921229322191048) (lf 7584210991)) (node (node (lf 12684861595) (lf 131956025983066) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 121510733373595) (lf 25636487262)) (node (lf 96218610196643) (lf 106115691323553) (lf 15101321377) (lf 3473719)) (node (lf 3288719399) (lf 14027399367) (lf 128108608659625) (lf 3391869))) (node (node (node (lf 954862087250813074) (lf 109963645616186) (lf 954862087250813074) (lf 954862087250813074)) (lf 1515577) (lf 22817767509) (lf 1076488969238724782)) (node (node (lf 12819095703) (lf 138554572243056) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 123709890977997) (lf 3187075)) (node (lf 57727649128487) (lf 15235326147) (lf 15772442787) (lf 3408201)) (node (lf 62126769446959) (lf 120410282221763) (lf 61030211084363) (lf 1736788))) (node (node (node (lf 963870386419859607) (lf 126456722931776) (lf 963870386419859607) (lf 963870386419859607)) (lf 12953526455) (lf 188022327394326) (lf 9445818464107210014928)) (node (lf 1008911880453079196) (lf 35738356244535) (lf 9298167940976811344028) (lf 3277079)) (node (lf 8560081976655523119240) (lf 954875284611965122) (lf 1062977070777794724) (lf 3539287)) (node (lf 1080969475564880040) (lf 15906513101) (lf 62129722712165) (lf 117657945423896)))) (node (node (node (node (lf 1679517) (lf 131952670539816) (lf 1679517) (lf 1679517)) (lf 103916265447573) (lf 1712209) (lf 9298240007368016167116)) (node (node (lf 102814874558611) (lf 138552693194836) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559987) (lf 1794139) (lf 17181769912)) (node (lf 125906229469349) (lf 35738356162593) (lf 1008928926440472734) (lf 3506473)) (node (lf 1053944579064422562) (lf 1035941177416278210) (lf 57731273498697) (lf 3391851))) (node (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (lf 1396149973036613654) (lf 1080987069898653896) (lf 7449927727)) (node (node (lf 14832378013) (lf 128657893703776) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 120410684874907) (lf 210014103650366)) (node (lf 127005338443943) (lf 106115557171361) (lf 15101304993) (lf 3391803)) (node (lf 11879702699) (lf 13490512009) (lf 15638257865) (lf 3408255))) (node (node (node (lf 47832447000599) (lf 123157785346106) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558569) (lf 121510330785989) (lf 62129722499121)) (node (lf 1318945) (lf 139101174472885) (lf 139103053766869) (lf 3416479)) (node (lf 1333122668064743462) (lf 14161633475) (lf 128108474425541) (lf 3539273)) (node (lf 106114751783085) (lf 129206509461699) (lf 131407546245291) (lf 1867876))) (node (node (node (lf 1261038684137005078) (lf 116561655005256) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 106115288703145) (lf 14967038103) (lf 9445818464106941382832)) (node (lf 11476967587) (lf 4362592287) (lf 53332690034775) (lf 3473689)) (node (lf 1400875) (lf 1026937276964864197) (lf 1612349146718330918) (lf 3375457)) (node (lf 12148170915) (lf 8707854109071898132676) (lf 132507057873125) (lf 126454038577176)))) (node (node (node (node (lf 1433759) (lf 105565196386356) (lf 1433759) (lf 1433759)) (lf 846777897163571348) (lf 62128917192777) (lf 9298226494919463764140)) (node (node (lf 120407194820755) (lf 126458199326806) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648923) (lf 1558297154291458074) (lf 141304224653501)) (node (lf 1026919682362613922) (lf 11806208975238779568160) (lf 1585320401457348688) (lf 3178801)) (node (lf 15906218155) (lf 1646665) (lf 57731273269289) (lf 3408241))) (node (node (node (lf 117108525670547) (lf 119858981978166) (lf 117108525670547) (lf 117108525670547)) (lf 105015642841239) (lf 14295916691) (lf 132507192058063)) (node (node (lf 8117414157133615939732) (lf 128658162139236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1423205656064114740) (lf 990912328639266970) (lf 17249050817)) (node (lf 127005875298467) (lf 9445602264933595545776) (lf 15504023779) (lf 3375425)) (node (lf 11745452199) (lf 13490495625) (lf 132506789388457) (lf 3539327))) (node (node (node (lf 118209782161559) (lf 131953878499386) (lf 118209782161559) (lf 118209782161559)) (lf 35737953542169) (lf 14832803989) (lf 13577312605488510795824)) (node (lf 1297089473536073758) (lf 139100905971869) (lf 123709890928845) (lf 3547567)) (node (lf 101716168335525) (lf 125907571876035) (lf 130307766132933) (lf 3391829)) (node (lf 132504104607919) (lf 1053955576194228418) (lf 131407411765419) (lf 2064508))) (node (node (node (lf 10268893333) (lf 125357748158536) (lf 10268893333) (lf 10268893333)) (lf 12416622761) (lf 1761493) (lf 1728691)) (node (lf 12013854883) (lf 106115691405487) (lf 53332690001951) (lf 3195163)) (node (lf 129204361732267) (lf 56630687948871) (lf 128108608643239) (lf 3490145)) (node (lf 12282388627) (lf 7449862223) (lf 139104127639781) (lf 98967321215016))))) (node (node (node (node (node (lf 1597603) (lf 116559507521576) (lf 1597603) (lf 1597603)) (lf 169328817668149) (lf 13893198023) (lf 139104396091621)) (node (node (lf 6789122479188201341064) (lf 117661971955796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7084382990303170461848) (lf 1843413) (lf 827477)) (node (lf 99517145063587) (lf 105015911309471) (lf 123710025195735) (lf 3211559)) (node (lf 129204361715875) (lf 127007083520195) (lf 1071984270166999238) (lf 3424613))) (node (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (lf 34638441930775) (lf 132506252353743) (lf 62129856929871)) (node (node (lf 981886983818403986) (lf 125358956118106) (lf 981886983818403986) (lf 981886983818403986)) (lf 102816351084699) (lf 122610379350171) (lf 140754468700348)) (node (lf 56628540153895) (lf 106115691421873) (lf 123710025212065) (lf 3359031)) (node (lf 15906218149) (lf 180326886932553) (lf 132506789404901) (lf 3252619))) (node (node (node (lf 117110136348821) (lf 131953610063926) (lf 117110136348821) (lf 117110136348821)) (lf 828762948696850582) (lf 14698569875) (lf 1080995317913796782)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 68725718605909) (lf 17248952513)) (node (lf 1035927981531660455) (lf 13356277955) (lf 15504007363) (lf 3227975)) (node (lf 16040583343) (lf 113813212455107) (lf 15638012073) (lf 1523770))) (node (node (node (lf 819742003801809042) (lf 119859653066816) (lf 819742003801809042) (lf 819742003801809042)) (lf 101717107974297) (lf 52232641372183) (lf 132507192107185)) (node (lf 123708011454617) (lf 9298010295745849426076) (lf 139103053717661) (lf 3162391)) (node (lf 128104984289445) (lf 125907840344261) (lf 1062977070778040484) (lf 3424599)) (node (lf 864788446912544936) (lf 15906480331) (lf 1062978719843958954) (lf 105563317338136)))) (node (node (node (node (lf 13423018121) (lf 125355600674856) (lf 13423018121) (lf 13423018121)) (lf 103915996995733) (lf 16040714439) (lf 139104396091565)) (node (node (lf 87421711769747) (lf 126458065109076) (lf 87421711769747) (lf 87421711769747)) (lf 34638576050203) (lf 1843353) (lf 17248886969)) (node (lf 125906229436579) (lf 864796144030826654) (lf 122610245099679) (lf 3408169)) (node (lf 1053937981860438178) (lf 127008023044291) (lf 1071983720075411622) (lf 3506535))) (node (node (node (lf 12013723795) (lf 131953475846196) (lf 12013723795) (lf 12013723795)) (lf 1396149973103861782) (lf 1080978823360118984) (lf 7449960551)) (node (node (lf 14832345243) (lf 138553095848026) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 122610245066955) (lf 25636487230)) (node (lf 100616656707747) (lf 141300197744817) (lf 123710025113761) (lf 3506487)) (node (lf 7449485359) (lf 128107132035271) (lf 16175145191) (lf 3416479))) (node (node (node (lf 954862087519248530) (lf 116560715481146) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953558581) (lf 14832804051) (lf 1974385)) (node (lf 14966579351) (lf 139100906021021) (lf 139103322218715) (lf 3219847)) (node (lf 1333096279248805926) (lf 13624729795) (lf 8634112179769926238370) (lf 3424585)) (node (lf 62126769446953) (lf 129206375243971) (lf 1630363545496281162) (lf 1753174))) (node (node (node (lf 963870386419851410) (lf 128655746220096) (lf 963870386419851410) (lf 963870386419851410)) (lf 101717107875993) (lf 1540282755446259734) (lf 9445818464107210014896)) (node (lf 1008911880453079192) (lf 4362592315) (lf 9298167940976811278492) (lf 3375385)) (node (lf 8560118005452542083208) (lf 1026932878649893058) (lf 1892455) (lf 3359067)) (node (lf 1080969475564863656) (lf 14832738501) (lf 68727060930667) (lf 119856968712216)))) (node (node (node (node (lf 1679533) (lf 138549740404776) (lf 1679533) (lf 1679533)) (lf 101716973625493) (lf 53331750412361) (lf 9298240007368016167084)) (node (node (lf 120407060603027) (lf 119861129461846) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 52233044189259) (lf 2072701)) (node (lf 125906229502117) (lf 35738221944865) (lf 1843297) (lf 3522857)) (node (lf 11879686315) (lf 1035945575462789314) (lf 57731273498665) (lf 3457387))) (node (node (node (lf 7748434236364146507923) (lf 109963377180726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957927) (lf 14430150867) (lf 132507192090855)) (node (node (lf 12684861589) (lf 131956428636256) (lf 12684861589) (lf 12684861589)) (lf 68723839311931) (lf 999920078253867210) (lf 210014103650366)) (node (lf 127005875314855) (lf 141300197728433) (lf 17248821457) (lf 3440955)) (node (lf 11879702695) (lf 14027399365) (lf 15638257833) (lf 3441023))) (node (node (node (lf 1252047979033116695) (lf 125356808634426) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 35737953558553) (lf 121510330785941) (lf 62129454063665)) (node (lf 53328528793625) (lf 139101174472877) (lf 121510733455517) (lf 3449251)) (node (lf 10920940896786848227366) (lf 15235375299) (lf 128108474425509) (lf 3195211)) (node (lf 132503030849709) (lf 129207314800843) (lf 130307900334251) (lf 1884262))) (node (node (node (lf 153935386189846) (lf 117661166649416) (lf 153935386189846) (lf 153935386189846)) (lf 106115288703129) (lf 14430036119) (lf 9445818463007429755056)) (node (lf 12013838499) (lf 4228341815) (lf 53332690034767) (lf 3490073)) (node (lf 163831125229611) (lf 1630279) (lf 1612345848116068390) (lf 3408225)) (node (lf 12148170899) (lf 1695823) (lf 139104396091627) (lf 128653061865496)))) (node (node (node (node (lf 1695903) (lf 109963242962996) (lf 1695903) (lf 1695903)) (lf 828761849185206420) (lf 1513271052884099144) (lf 9298240007367613317292)) (node (node (lf 120409073901723) (lf 128657222615126) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 12765570287955624935450) (lf 141304224522429)) (node (lf 1026919682631049378) (lf 11806208975238779502624) (lf 1585320401457348640) (lf 3260721)) (node (lf 11879686309) (lf 1477237857751474246) (lf 62129454227529) (lf 3441009))) (node (node (node (lf 117110136283283) (lf 123157516910646) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 14698602707) (lf 132507192058031)) (node (node (lf 2080595991) (lf 131956697071716) (lf 2080595991) (lf 2080595991)) (lf 106115557187765) (lf 999919527894007962) (lf 141304224686305)) (node (lf 127005875364007) (lf 9445602264933595545760) (lf 15772459235) (lf 3408193)) (node (lf 12819226795) (lf 8560226109437932765320) (lf 15638241481) (lf 1245208))) (node (node (node (lf 100615985488019) (lf 138550948364346) (lf 100615985488019) (lf 100615985488019)) (lf 31339638497305) (lf 14295802005) (lf 13577312605488242360368)) (node (lf 88521357631641) (lf 7084401006900703232156) (lf 123709890928797) (lf 3383707)) (node (lf 92919941079177) (lf 117111747289283) (lf 130307766132901) (lf 3424597)) (node (lf 106114751766697) (lf 1053962173263995074) (lf 129207851638955) (lf 92369177608216))) (node (node (node (lf 101715631349911) (lf 126457259802696) (lf 101715631349911) (lf 101715631349911)) (lf 12416622745) (lf 1843415) (lf 15168323762)) (node (lf 15235080355) (lf 106115691405471) (lf 6510338127) (lf 3244315)) (node (lf 102815948431523) (lf 1468220762757857351) (lf 131407277777095) (lf 3514795)) (node (lf 12550824099) (lf 14027448523) (lf 130307900350669) (lf 100066832859176))))) (node (node (node (node (node (lf 13020446866) (lf 117659019165736) (lf 13020446866) (lf 13020446866)) (lf 103916265447603) (lf 14966972619) (lf 132507057823949)) (node (node (lf 1269787) (lf 119860995244116) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 1745097) (lf 827445)) (node (lf 125905424130211) (lf 864796144299327662) (lf 123710025195727) (lf 3227943)) (node (lf 129205167055019) (lf 127007486189767) (lf 1071984270166999206) (lf 3359079))) (node (node (node (lf 12013707411) (lf 125356405981236) (lf 12013707411) (lf 12013707411)) (lf 31339772698647) (lf 132505178579145) (lf 7584211047)) (node (node (lf 10805813403) (lf 126458467762266) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 121510733439179) (lf 139104060407996)) (node (lf 1324087980348211239) (lf 141300197744829) (lf 15101321425) (lf 3408183)) (node (lf 15906349229) (lf 13490512069) (lf 15638257893) (lf 3449251))) (node (node (node (lf 810733705035423890) (lf 138550679928886) (lf 810733705035423890) (lf 810733705035423890)) (lf 855785096552431766) (lf 8043744303020015894674) (lf 1080995317913600174)) (node (node (lf 12819095707) (lf 131957099724906) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 68725987057749) (lf 17248821441)) (node (lf 1035927981531652258) (lf 13624713411) (lf 15504007331) (lf 3260743)) (node (lf 8781505959783715651750) (lf 120410416455883) (lf 8855486620552901755048) (lf 1572928))) (node (node (node (lf 963857191877664914) (lf 123158187999296) (lf 963857191877664914) (lf 963857191877664914)) (lf 12416639157) (lf 188022797295686) (lf 141303419363505)) (node (lf 864779649745649816) (lf 9298023808193998979228) (lf 9298167940976811344076) (lf 3211543)) (node (lf 6789194545579406164104) (lf 125908377215173) (lf 1044961022799544484) (lf 3473751)) (node (lf 1080961229026328744) (lf 14027432133) (lf 1071985919098699946) (lf 109961363914776)))) (node (node (node (node (lf 13423149193) (lf 126455112319016) (lf 13423149193) (lf 13423149193)) (lf 99517816152213) (lf 16040845519) (lf 139104127590605)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (lf 1414164371881812010) (lf 1646745) (lf 2105529)) (node (lf 99517413531813) (lf 860289795624386718) (lf 1008928926708973774) (lf 3424553)) (node (lf 1053944579064430763) (lf 127008023109831) (lf 1908841) (lf 3539303))) (node (node (node (lf 14161207443) (lf 138550545711156) (lf 14161207443) (lf 14161207443)) (lf 1396146674501730326) (lf 1080987069898670284) (lf 61030076833871)) (node (node (lf 10805813397) (lf 125359358771296) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 122610245066907) (lf 25636356158)) (node (lf 127004935774371) (lf 141300197744801) (lf 15101305041) (lf 3522871)) (node (lf 3154468903) (lf 114912455614601) (lf 132506789404873) (lf 3359103))) (node (node (node (lf 954862087519273109) (lf 117660227125306) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339772813353) (lf 14295916741) (lf 62129856946257)) (node (lf 14966841503) (lf 106115557138605) (lf 123709890977949) (lf 3252619)) (node (lf 10920940896786848227366) (lf 14161600707) (lf 195720318353509) (lf 3457353)) (node (lf 1369155863667154990) (lf 129207314784459) (lf 1630363545496281130) (lf 1785946))) (node (node (node (lf 1253401) (lf 131954281152576) (lf 1253401) (lf 1253401)) (lf 12416639145) (lf 14430134423) (lf 8892402629997261095088)) (node (lf 1008911880453062808) (lf 4362592311) (lf 9298167940976408625308) (lf 3408153)) (node (lf 8560118009301034123400) (lf 1026937276696404162) (lf 61029942616103) (lf 3391835)) (node (lf 12282405043) (lf 15906480325) (lf 68726792478821) (lf 123155503644696)))) (node (node (node (node (lf 13691617436) (lf 100067638165556) (lf 13691617436) (lf 13691617436)) (lf 103915996881045) (lf 62127843434569) (lf 8855504637150434525356)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 51133398212635) (lf 1711436585126035516)) (node (lf 810742502202319010) (lf 35737953509409) (lf 53332690051105) (lf 3162411)) (node (lf 11611234469) (lf 1035945575865450695) (lf 62129454243913) (lf 3285391))) (node (node (node (lf 99516071190675) (lf 116560447045686) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091751) (lf 14698586323) (lf 132507192090831)) (node (node (lf 14832345237) (lf 138553498501216) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 999920078253867162) (lf 17249050865)) (node (lf 100617059360931) (lf 106115288670369) (lf 15101206689) (lf 3522875)) (node (lf 12819243183) (lf 128107132035269) (lf 16175145189) (lf 3473791))) (node (node (node (lf 100615582834835) (lf 126456320278586) (lf 100615582834835) (lf 100615582834835)) (lf 31339772715033) (lf 117112149942421) (lf 13577312605488510992464)) (node (lf 53330676293663) (lf 139101174472861) (lf 139103053766861) (lf 3482023)) (node (lf 1333122668064800809) (lf 8338874188302428700867) (lf 130307497681093) (lf 3178833)) (node (lf 106114751783081) (lf 129207314768067) (lf 130307900137643) (lf 1917034))) (node (node (node (lf 1261038684137005078) (lf 119860189937736) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 12953526453) (lf 122609976631447) (lf 1859795)) (node (lf 15235063971) (lf 4228309039) (lf 6510338139) (lf 3522841)) (node (lf 163834346455083) (lf 47834058006599) (lf 13208364209916567142438) (lf 3440993)) (node (lf 12550856883) (lf 5436465223) (lf 132507057873101) (lf 131951596797976)))) (node (node (node (node (lf 1695919) (lf 116560312827956) (lf 1695919) (lf 1695919)) (lf 846776247694688404) (lf 1513271053890756686) (lf 1957999)) (node (node (lf 120409073868947) (lf 131955757547606) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276715) (lf 1558297154224209946) (lf 139104127525053)) (node (lf 1026919682631073957) (lf 11806208975238511067168) (lf 1585320401457250336) (lf 3375413)) (node (lf 12685025453) (lf 180325276262470) (lf 62129454227497) (lf 3457393))) (node (node (node (lf 99516339658901) (lf 125356540198966) (lf 99516339658901) (lf 99516339658901)) (lf 105015642742935) (lf 14430134467) (lf 131407411994831)) (node (node (lf 10805829787) (lf 138553766936676) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 1810525) (lf 141304224686273)) (node (lf 819750800968704162) (lf 9445602264933595480224) (lf 15369789635) (lf 3440961)) (node (lf 16040452267) (lf 1663051) (lf 15638241449) (lf 1376296))) (node (node (node (lf 118208171532435) (lf 109964048269376) (lf 118208171532435) (lf 118208171532435)) (lf 35737953443865) (lf 121510330671253) (lf 13577312604388730732592)) (node (lf 106113677910173) (lf 9298023808194401697964) (lf 139103322218701) (lf 3162383)) (node (lf 128104447402149) (lf 125907840311491) (lf 128108474179749) (lf 3473749)) (node (lf 132503030833321) (lf 14027432139) (lf 1071986469458690250) (lf 98966247473176))) (node (node (node (lf 10805780629) (lf 128656283091016) (lf 10805780629) (lf 10805780629)) (lf 12953526441) (lf 1761481) (lf 1024101)) (node (lf 12013887651) (lf 106115691372719) (lf 52232909938767) (lf 3277083)) (node (lf 129204227498147) (lf 1468229558850879559) (lf 131407277777063) (lf 3539297)) (node (lf 12550824083) (lf 14027448519) (lf 130307900350637) (lf 102265856147496))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x255c4aac5bf12a9255e069806f12961f1c13f871d0faa11fc006816f03ae24844aac7d308f61a143e549538f5a1d6a490c53b0d261624196838f08e20344010471d8d2611f423f86c50fa21f243ec841b0e13189c1d287038d5a1d2418ac7b10f5d073e08982190cf207d40f9856702970d6c00341298cf20862091c12100e202f402881490252073c2c7814b0246014c3e1831507ea048438d87c1010e1c0c3e2808903ee1bec12282490d9a09ac17486e10f8e006406c81b10fa21ab43d786dd0e3e081415882b90fb61ae435282ad0d4613841f889208e071c6c3e080d30c4a1c7c36e87310e061f1c15982ed051d1c0e38d87c104d6091c1748693051e1aec15b87da862b1c6c3e080d312a20c543e387c50566189439086d30e7a0bb418c46df83f607e40034123839e048405e80510f9a048c38e456f8d76107e1358692882b166c23f87c8824704842c78229024a048c3ea847f0f9216842d187d30fb214ec2c4858706ea187c35687af0dba1d241cf841500321b7c3658757083e03643e386c5051b15bc34941cf82520524090807101a602f402881cf00a61f0c14681570e161c3436e86d30f5e1c8431287c5011207dc18a86fb04920fd436682e90dc200640d886ac8c4b1c6c3e0820505620acc15b86870f8e1f6c3e9826b12a21aec349801f068616dc351861103cd0a3609087c30e1206ac38d87c1051a006437086cd0df602243128703051e1b74398428d87ea0c5414687c4862b07dc3cb8248851b0fd44a887c7062a0c4c38187b1051925461358247129f0c044a2c2ff00411e5e1828745860600820e7c12100a21f340e7871d8f861c6c27f470985d20c4c123826b0f8d18960e480d305620c5415b87c70fb609ac35d8342851b072406987310f5e0a3c15883150f8e09ac146834289eb0e841c0c1770e25073e3e6812900e202f41148125024613d423f87c90f9a189400c86df0dc21b8c36586cd0d9e1c0437d874501120e041d087490e961b7436987310f5e1d6c1478315039d18960e480d30f2e1d243a586dd0da61cc43d787210c4a0a3c10287c50f82252c3e3828d057a1bfe13b83428c4b072406982b1062a1f1c14683430adf09dc27fc7c10d1211ec3e5428d8d8a1f6431486ac85170e840bbc6d90ea105d62fd86a28253048403880bd00a206bc0ba828d051605dc09481250f8613fc2b7871b0f82081438f86dd0f5e1ab227fc7c3017a05d4145807100a21bfa094c177017a06bc0ba828b051a048403880510faa1c743e181290e0a1c1c38486cd0d9e1b4437d86e30dd6022c00c805509fe1bfc2c7871b0f82081438f86dd0ec218924a1c6b50f4b1d943d387b48dff055c38686d30e421bfa38ec7d5024201c402987cd09ea163c23f87c90b42168c3e987d90a76161c2c4861f06ea1ab43d786dd0e3e1d24102839f0f82105400c86df0d961d5c20f80d90f8e18be13b86c50d25105620a894889eb1f340ab87130db21d4423f87c90f2e0e8400c83810dc610663d2874482ef02f40d781750516048403880510296106404581770f8613d43e6862f0e361f0410286890e421f2c369874b0e33121c38bc7c906f20e821bdc4ff06f6119a381c71f0dff081438d87c08c5f1f0c0d781210faa04a438386cf0dc6006427f871b0f82081438f87210dba1b4c3b0874b128616cc312c46706ea162429d85178d0e1f4a27ac7c3035e0484028846300aa1ba436786e300321c6c3e082050e421b4c3a5894482ef02f40d7817505161064045814b00a604943e68175051a11fc3e4817700321b7c37186cb0d9e1c043a2838107421d243a586dd0da61ebc3ad894b039f036c357851708f6112c3e541778f2e1d2436e87af039e252c0bb87170d961c0406d84f50d5d073e4a581cf0e3a1b4438180db082a13d41d28749082f1b743d786ae839f073c20b86248833052c0d7812100a21be437d86ff0d961b3436886e10dce1c1438c801902ee18bc3e08419129b1f0c38dc1ef04ce091220cc71b0e02052c02987cd08fe1f2420c894b81b2252623e87d08833036c0e784190c4b0e943a486dd0f5e073c31288d8928f0b4c351462f80e2081438f87210dba1b4c3c3874b0c5e014c3e6894588fe250e3e4879787420fdc1d2462f80aa04a41bd862f0ae105d604481750dfe1e5c38c49418f621e1a49fc3ed002d24f6167801692370f8c48d493b8ace15941f78609002d24e62b3856507de0daa49bc40d124924d62068020926706242f349318bd6173a497c12f0b6a1622496c1c5125718ec01049298c6a179a493c5ef0b991e463d88790924b0714010492387ae062400349218336005a48fc3e5097524763d8870a92370f9435049198cf60a6c25b491782f20aaa48ac5410cf9244e39589118f421e2a487c0ef01a1243615480cf096d242e04f84b69213101c010490780a608b2482c1250455240e2a1867c92031b743ac48ff8ad2158c2df811691fb12ec47dc44511f3110c00348f789ae005a47ac2cd11bd23ce16682cb002d23c60fe88ef83fe001a476c5e10bce069c475c3e5002d23a61e7801691cf18842b948e58a920f5c2f248e38f621c92470c7870ae1237e3018601002d23760f882bd0551236e33c88ce91b30bd435643838706235e1e8835691ab1b8400c48d386960d1c2ef48d1887e110400348cf826a1622466c0a9002d) (ReplayFast.packedGroup 6 0x1b8400c82bb063a072c3ec86c30fa213e428f841d0c630de423342bb8f82092c15882bb0432044c0d8c67f0fa5022e03c86f30dae1c4437686dd0f5e022a0a6c2f912c5022e35781230d5a140c280861f01161bec36686e1003206c4319862b0c6205343ea87d90fae1efc2d68543129704d42c349498e36099c09086930b1e25240a9894b0f9125864b0870492a305843e041ad89f21aba091c6af0d5a140c28081ad02451ba635586e7862a1dca0b0c079040a1ba43774055817a058411180550dce1b3437d808b0f9a036c23e847b0fa21f2c260844b0eb61b4c3ba890189ee1472327c1c1004113f6225841b04531d7429086d50eed089622589010f5d05863e680db017a1f0c0b087c70c9e089411484fd0f8e01e437986d70e221d3c146858f1292054c3e487bf074a170c3ec847d08361f424a4c58f0b8a2542374c7ad0e4113f636387d105ee0bd404486fb0d9a1b8400c84fd0dd21ebc36e86ed00f1193e06d80bd0c9e089c03c86ed0dba1ebc4a443818b1e0e044aac3a508361f624a4c9711291193e32780db12de092c12b87bf12aa1a4a3c1c7ad0f0525ce306801691c7238c38549718d5e1ab427e84f70362048a37ac77d0de925be03c86ed0dba1c94115416182c21f324a0c9410ee5248631685788d831c941fdc7b10e750e062d685c30faa04943df41618f86095406d80790dda1b74392816103570bbc1154161817a08a437886d50e7e1bb436e87af08fa1f4418f86af0d5a06ac1fd84f70247006404586e10f521bea06dc05100e2048c06d805312421f1c3e180d30d821f440b082e905fe13e413583810fb61abc3d787b50dba1b54385876512da19fc34987d30b1e16fc4a8496d84d613e417f830100420c9c341867f0d02119c3e087d30f960dd40f7871b043608640868113022a00f40228141002e001c2a2835d078a10e41ab496b890e1f221c0c26b0d761a4c2c7895d0f821a2434387cb0fa6121c2df85b70f921efc3ec841b02a60e041d249698b861f624aec26b0d761a4c16981ef0e3608641a180f102be06740f385b7023105863e387c304d61c1412182470f8207e40b0891d8d061f6a3d5c3d70975058635d833d06821a4c16a81b502c2079c2d681408d831f1c3e180d3123a257436087aa925b1a243e546c18d820bfc180802105a607bc1308343043209140ce80f102b204640f381410c0a10942d2892d0cd5247648e87c292cf0b4c130833c92cb0b24154496383ee090a490c0d90fa2036c02987c300de0144490895f12ba1eac4b0c1ef0e36099c0e08693090a1f2c34287d30b4e16fc0a0800101e2086410e82db0091257e35c895d8fb61d1e340874692af085c2b4495182a61efa4a5c3a10f7e0de409a87d4924303643e880db00a61f0c028891d8e0a1eae3e0878b8d121d1e24287ca8e3b0da400b470583de099c12146d18dae1c421bec50b07aa12f206dc7cd010e014406d82e90da21f1c38287c505ea0df43e1470591ba1f0434386830d121f4c3ed87cb0d760b0c380c6a50d46138c27286eb8c22005a374c6c50d5618a43ec46e58b6a1b8e13f86928da302f417682ef0112015437d87a90dcd19463d687aa81b71f34091807100a2036c3ea865104561f0c4a587c709fe1c6c093813d02760c044688021071e11e423d840f0f961a143e986cf8a76169c2c246518d9e1efc39287290dba1b5438587b5029a054c0e4894b0b1e1f1c35687050c3e19443e087d90d0e1a0c362866d0fa618143ed46cf8b6a11f43e880d90f8e09fc349864f8d7611ec20ac7db056f1a043e540db8f9a048c03880bd00de01442b684150f86015437286e70dd21bac36586cd0d9e1b4438086fb0dc61d1c04580db08fa1f4406c87c711b613fa06dc7cd04de252c3e380db09ee0adc1fa895102620084180837d824e13fa15bc0190c661ad43da86d50f1215cc2bc858f06fa1a4c2cb82b6882b08ac39286dd0e16193c3df841502a5193e115872b0dae1e2c39286dd0f021d244ae857312961f1c13f871d0b8a16fc2e187c90fa61f641d2864f0a9d1c7e137871e91b709ac0f7871b024e07040a0800101e2086410e82d108f60122398c91d0f5d1c7e09a85b5048a1b7c1c688da8e0f1b0c35686270fb11c1639287290dba1b5438587b5029a054c4a5858f0f8e1ab413b86510d260ade36287d8835f09dc349412783de0984121412380a2048c4908053024e1f0c3df812105d209bc123412780a202f403881231242014c15b858f0f86118c3df812101a601bc137871b048a1f0433c81f70f8a06bc10281270e3e1f5436e85870f5e187c35642b78f86118c3df812101a601bc137871b048a091c3e081f705d21f140d782050e421b4c3a582b7024e1f521bdc3d709790ade36f85b511b60dd41c283a10f9106be15882b705661f6c3e386bb0d261a8c35283430b8a0fc40ee801709c213942484127840a1c7c36e87310ec20a3c0d781270e0a1c1c36686cf0df61b8c045837b003124864ab87cd02461efc04380510b1e0484037895d0faa11fc00687c912421f4c2ce87d908fa1f4406c87c704fe078c0b7492180de11fc00680d312961f1c13f816f03ae24824aec58f12961f1c13f86930d8a11fc3ec85970f91256e16a801692af1f3409187bf024201444ab87c309fe25660f782630489255e3e681230f7e048404380510452)) (q (ReplayFast.packedGroup 6 0xb6c16c815085770de42b8428b8a7a19f20e7c03d013e00d20a8c60b002d048e0f882bd043101c6388874f1291006614580530f86014400c824b00e2073c09187c104ba1efc34985bf0a2d048e028828b00a61f0c00c824b00e2073c09187c7083a1b743d787870e0a1c6c0f7869305fe1b3415d87d107421f6c169895d043214cc07886a90aba05421d0c0510516014c3e1801900e2073c09187c7083a1b743d782bb0e8e1f4215dc4fd0e09073e0e787c104b60fd43e342b98836147a0e7c7050e360ba415d81c1024207bc345824b00de0c4412f87bf026a1f540e787d10d720ae43ed41cf86220ba40f7868b05721f6c35b87d90c4e13e40d6828d0f5e1ed43e486dd0daa121c39d87730f121f2c28f85730d0a19543e9831d0562073a15cc6810cfe1f2c3e984870226003410e821902e21174022819f0ad6005c30381e882c31e1c3d887488033014414580530f86006438b81610f8e09ac15c807907421f04232878b0fa1119613586930b1e034c0a687c50d121a1c3e587d3090e16dc2df85a70f921f643ea841b06f20e943a4874b0dba1b4c3c387210aea048431243a18516014c3e1805100321c5c0b087c704d61a4c2c7806f024e1c6c0f7865305d20bfc09086dd0f0e1b343df81530e261b643a886330faa16cc1d087c885731bcc36b87110e9e25243e086930d121a1c2c787cb0fa6121c24285b70f9225543e8416180de058406c87d1090a1f2c386896109fd058603c86ed0dde1bcc36e86d30dae1db43ad87110e9e25243e0816105720ac43ed86a5097e112c3e5848509a61f443e784f309350e8638587130dba1b643d787510d5e11941d047178e2e257c3e842b98572058238bc7c30d1e1c5c06c87c70d761f6c34187c1024e0ba40d687b50daa1d944b6471780f21bb436e87af0e3e1f1c35d87db035a1a0c38b471f80f21bb436e87af09fa1c1412187c103ee058415987c489fb0ba40d6428b8f9a0144145807109fa11ec3e5870d04961a4c2c7871f0f8e11fc3e4847b0f9611f43e8806f0e6a112c3ad86d30e960e9420d87d90b8616b43df88db04ae1f0a39ac4bf098e1be43ed471f88f61f2c125825f0f7e1a4c2df85198d0a1f4a27ec47d08f611fc3e887cb0f9213f43e3825504b614643e187178f821c26174870489fb1aec36284fc8a3311f43e8847b0f9611fc3e4825504be1f0c3df871f0a321f5227ec7db0fb2131c27e42298452112a28cc28d0fb21adc27fc6810fb50a3620d85970e110a2e3e6801900a20a2c23e847b08fe1f443e587c90a320ba414687170f8d0a3638c875b0da60a343e1870509fd1c6622584bf098e1f6c35282d30e191c5e17482ef0f861c14386c6890f810a3614683818e961c342c7838102a60e943df841b12d1146623e87d108f61f2c23f87c90e2e1f1c38c873508961d643ad86dd0da61ebc3a586af09e2146427b839f0f9e0dd421e84788e6b12fc26387db0d4a0ac416982c30f821f14102872305221b5439a471980f21bbc369875b089612fc26387db0d4a0ac416989508e2f036403c86ef0de21b4c36a875b0e7e112c18d84bf098e0ac435287da8e1f131c225428b8f9a014438787c70d8e1aec36287d10fb61f6423d847f0f961f24263841b08961d6c369874b0eea0e7c28d837509e213dc14584788e1f1f34028847d08f611fc3e887cb0f92036403c86ef0de21bcc36986d50dae1d6c3bb874f0896131c26087db0f9e1adc21e87d90836147c1cf84f106ea11e2383c41b07491c0e04f82ae8df7181c00b46f985a61a92370c6db0e291b2e3d3870e851710f43e7428986ce158a06dc6070ce9015630589728033036c02a80530f86014400c82e90e0a1f0414587c704d6053412387c507ea0a24349816104ba10743df86dd0f0e1b2a1fac6bb12390a2e174808704b6058415882890f8a07dc15441238496096c12f87c10f7e1c6c09a86930faa163c2e287c90d960de405ec28b0f19022e27987ce8033014405e80db00aa014c3e1808b049601bc00c83f50f8e107436e87870f5e048c3e0825d0f7e1b3634986e50b1e17142e187d50f921f641bc84f58c4e15c2091c0bd00a207bc38d870502420bfc349858f0d961efc36687d50b66048c3e44151834a0462091c0bd0d5e048c23284f502a11b363df81210c661d4436c871302460542365c58f024204d42e287d50f920de42ba441d849601bc3a486530f8209743df841d0d25194e3c087490e1607bc38d870502420bfc349858f083a1efc0a886330faa16cc2d385ad0f921f4c3ec83a50ca6153a319c56d028200040788219043a0b4438c8048883b163c37285c50e2e1f521fac24b04b6097c3e087bf0e3604d434987d50b1e17142e187c90fb20de431387030741006600c82bb8f8e1b1c35d86c50fa21f6c3ec84f90d5e1ebc36e87730a3e147420d84c70f92121c3e540198116096c12f87c10f7e1c6c38281350faa0064357870709f21f4200cc1350faa04843e081ef04961ebc3da86dd0daa1cec3b9878900320aec18e83f50fb61ae435b87d10fb213e4313851f0caa15ca1fac1350faa1d1c3da86d50eca1ebc36e87730fa213e428e84c70f96121c31887c885770ac415a82190fb6044c35b87d30fb2072e31385910ae500663da86d50eca1ebc36e87730e761f040f787c501121e5c37c86fb07ea1b2c36687390eae) (q (ReplayFast.packedGroup 6 0x1c8e3d387228f271eb43c94a6f814e0cf2536c3650ad529ae06482a894d317dc2fc801694cf06041534a6583360632531c0f3054d2986280846694bf19ec15440998132001a52ec4c3110d296e33683eb0ce526a620d89a912d929660e481708f3f1e7c3d0877894af014c128822f131a11b21d1c6dd0745295616186a2809b0094054804c94a703cc08e4a5181f603e41534a4f831a0a9a526c7af0cb1292e02987e894931e944c34a47832e0a9a522c121045d290e15581fd0319290631686aa947f06241534a3d881e008251dc113024528e60e4812102dd28de078811c93bb07fc4ee4a35887a19f2519c6ed00ed28c605f80a701d10386070809d01a128be00681708f6316fc34947878f621e1a516c3650ac528ae15782a7015623b237dc5fb0bc1185630486fa8c27184c00a8614933f00cc4cf4a29826a0902513c59f1309289617a8290944723643568a2185da20ca50fc13b0491287600980110c2d26ee21b84d30d4a25343b0c4b5034e02ac48d80168613014c4dd895a860f0c2400d830687f7095406c898706360fec3b04a1b935223624bbc54712ed279e4f386ac943315dc3c4c7890f4e1ed43564a1787220ffc206866e942b139427180169427137c27080169423004c00a82dc941f033c1854a0d883618842cb85ed0cad282e10e8219016a0122504c859056a21b2503c3eb085528161298a0385d608aa500c5c312f527fe2db856a93fb02ac00b49fb8d121a1c44549f9896e12e41a983da93ef02ac25d49f5868e0f6a4f9c48710ed27c605a80548ebb1e9c3ae49ef83ee19f23c2c7a70f0927b647d867c8de31e9c37849e793ce1eda4f5c5dd09791d363d3874c93d300f410d472f8e861cba4f3c9110ae127962ee82ae93c700c405049e18a76277e0f7867c93bb00ac15449db88ce15c44ecc9110ecd275e100867c89eb164427a898f0d5d27564c786aa93a7187c2ef49d183e20a2a4e7c65d139b1e843cf49cb86f2272620d839c938f07d433e49c58a76044c2d5856693870bb435649c18c4e0de44dfc6530d5526f60298255130e0bbc4ddc98d045926e60008005088d26de2d28562936b1b9c28e477b8efa1dea4b9c003013e25ca4d9c67b07ae239415284bc93630d842b1857d06ad26be06c8987135b14744d5c3810ee526a632b87af8f5e1ec63d88798934f19242ef49a583e20aa24d1c6210ae1197e32f877a934300f410f499f931619f24cec5d9055d266e06c851c933304942b949978836146a4cac2ef08ca264e11589918f6a1ca63d38728931f1ed436cc7a70f11197e32f86d90f4526363b4877d0e59262e00080030a9926260e68154930f014c2344985839a19624c1c0f70cf9260631186aa92ff1114050497d84de09124bdc27b0d2525e609d858c92ef04ec2c44975899a1a9215cc0d9057125ce1ed84bc8e831eec18d86db8db61d024b8c37912df18b42b8496d89f21aaa4b4c0d904be01e24b1c26703de08624b0c41b0cad197e20d865e92bf18b42b9495d8b5a1adc349472580ee1c943d886ec92b7014c235416182c20e724aac79911c31ec4470437d887a0df24a8c2ed0d610b861a383e106e10b7e170801105bd08e607882390439253621b84b692931a9435184e500a9036e21480da84d309a4495c13502dd23de16b895a91b70fac1f385628f1718f409c85868f03246c1ec46d7871e1b5a3b6c3ed06d51d7e21f838d0ebe161423c863d0c761d9603180208ebf00141c6875b8b0a1d662c4863d027d1d5e1f683708e6b1cd43ab88030b3e21ea3abc5a30b3a20323a9c63d0ce51d4644c859111351cd639a88bc8e971cec30786110e951d3e29d85668c171cec306860b0e971c7c00b874785ae1a9239dc6a10d460b5438f473984ba01e239ac8810b42204a390c72110fa168440747218b261654401471f89b223da38cc40907fa19ca38bc2d304351c561c385848e2318f4495470b837219aa379c1a5002d1bbe0ee81708dbb1e843a746d78c76161236ac4f30a391b4e17a81ac8d9b1f5c2f787d28cb7068c00b441d85de1ab2146c27d0d25089e2a1858480e301c4146824b00321ef402886930b1e1224247848d09021f2c3e487d10f9a1a2434287c10fa616dc2d387d90faa106c1bc83a50e921b743c385750242089c4a6439f82420912146c0710d160a3218bc6bb0f8d0a3600c87bd00a21224247848d09021f2c3e487d10f9a1a2434086850f821f6c3e986b70d761f643e3841b083a0a3427c81ad0faa1ebc29d86dd0e921dcc3cc83a5073e147c2d18375062e1efc2c281130c3e196c2b2407180e21f0400c87bd0d1212243e5465b8bd2196a312c6df0cf913f627c846585de1aba038c0190f7a09f423286250912123c24680710f961f243e887c70d0a1f4c34985bf0b6e169c3df87d90faa13f420d83790e2a0e7c36d87528cab13e40d686538f4a119a319c7a70ec9189623280190f7a0144244848f091a1a2c3e587c90fa21a0434287db0fa61adc35d87d90f8e106c27c841d0d5e0a343d787b50faa1b7436a853b0e921ca41d2839f0b460dd43df8589024204d411587c280e300643de827d0d260144244848f091a1f2c3e487d100e21c621c0c7b10ec101c63ad875f0da61b5c1c080710f8513f62cc83f488cb00643de84810f99107617482ef0e0a1f0a1fac1cd02ad0e8621083f282a3) (ReplayFast.packedGroup 6 0x17825fcc0cf01920aaa5fbc16d02e206d40f44bf58d1614e25f9c1cd15192fc63b4895a93470de44d14bef8c6226ac4cb4bed8b0e16345f5c5b307212fa620384ba97cf17fc2fe801697cb010c10d461b8026004430d4be388d61bde4ec857482ab049402983790b36256c3b3876b0da21bdc397815500ee0c4c1184be185b20b6c00b493f8d461a8416c82db127d2f7e35186a10aca02e432d4bdd85960b3450a801707de1a825edc9bb09a61a9435082cb059a0fbc00b4bd9812e12ea5ebc2a903320aba5eac2b50ef92f4e4d282ad037a29925e8c1130ac92f3e0fe800692a325443d78a26979b099c38d824100460c140334bcb82262f262ff85fd0432087405a8016978f0f8c00b4b3b8a862cea13ac2670481048e13a8122978b03140324bc38a8a2f062a38006977f04d4137816c96ef1b145bb4bbd95b624f25ddc55d0abe0fca567c679159d26de1b489b68c53140444c43778c520ddc4df4bb98f0a153a5d9c25917652ede36c82ba976b1aac4c0862711811bae30786ea97670bb45d98b0f0d5d2ece1598318976317a43534b7d84be2df25d7c74d07490c7e12f80d9063d2eb61a38bab87c20db25d4cb8308c12de61768b78974f0de41ce47498e920e725d2c5650ad216f41b54ba3886a10dc570474987021d225d0c2ed16130acc5844b9f8c3e188c2c3854310d92e7617686ae970f2e1c25a4b9b8be6158a5ccc7a90bc92e5e2228b9583f619f25c9c2ed14ff0acc53f4b9183f22e3e2a5867c971b1d0c24f4b8b8b460e925c4c0c900692e1e06484ba970b0f5c0034227913a089c44d4b83815200940234b818152118239ec7330e792dfe2fd86a696fb0bb45bdc2b516f3036418d4a5d898e29725bbc5b7083d2dd61a2800696e711ec24487ea8033006403a4b7189121ef25b7c7e916db12044424b6b8b7a12425b4c0550d452d9e416862710512d96415862310592d8e35286a30c221c7a5b0c75511a92d7e27c846896bb14ec29e8b5b916218b44594b59916a188c4594b578a7a15925aac0f903152516285894496a711e4285802096a3150c2f04b4f80aa237c5a54b4d8c4e21aa5a5c86d0c4621ba5a4c4d90e8d2d1e2db8692968b014c3ee4b438a7a17fc2b44b418a7616942b24af189021fa23b0c6a50d421d8425b4aeb95d6135c26c8af093ef237c35149bb89a61a9435081a7086e26ec4fb85fb0c1e005c05580b50976118459fc40713e927de26986a50d42069c21b89bb13ee02d400b891b0976009455f49f7834e10dc2698461090e0fbc1b68017068e27da59ec6a30346045a59dc6350b092ce631188d88e6f1cdc3dd4b379162189c45a4b3589ee1f3a599c8690b4e21aa598c6a30d4a139446f4b2f8836188c32b4b2d81b201da595c5670ac6069408b4b2991b610aa18cc1cd0631016e02d8242964f07343d647818bf61e04592ca150d412c8e092895e9643217c1358834963f231c20d887e8f03184429e86a3034606642b485e10bca0d842048780963b169c2db8b070836230a58dc77b0a352c6631386e9132d2c5e05c84e8962b04fc00280f112712c4e3d286aa962306b453f8b0f8db61eea586c37913b52c2e2db85649613073412c8318960f169c2de887c960b0bd41164b038f661aaa580c40d07212bfe4c3884495fb18142b14afb88720d841ab4af98a76158a57bc5ad0d252bd63da863315c92bce57584e509c62bc646f88f70d452bbe457889909e622923bec1cd0ef92bb6138869295d71a843528ae985ae237a573c5e90d412b96038846895c7208c279882095c32b7c4518501112d2b7e27b84f9112905ee0bd85e295bb0bac15a8318945706245154adb808a0b4410d4ad980a611b256bc3690ad12b560df81c302052b4e09c858c95a3007c2038acf8bce2a0c0c54acd8816101c1ab4acb8fee1fcc50687e6959303340354ac788160e62552ca2115492b1617682f5106528863578abd14412b0e55e88451302210a560c6210b992afe06480a0954b212423288308bdf2a9446385ef11792af617a86ae9577103c3248ab98036144a55bc54b0a2307cc33e450f8a2200742874ab58872152433e4ab3819a019a558c98d045d2abe2a28584955b07cc33e80f704312aae10d822103e60462554caa70ffa09543ee4aa784be094c3f04aa58bda17c445d4aa3915e130c4524aa18fda014c41d4a9f83ea10ec33e4a9d80c2090a54dc1e7034206542f04a99868e0d7454a4a91800207d45484a978026028254ac5df150618723d4c0f30f512a4e2c8880e952300f4547c21d0436068c08c4a8d85d6094c18c4a8b87ae0d5a541c5df0336179a3d6c0d904be0c823d4c197022d1df61758253024a08ac36083188ebf15143af476f83662a0a3aac7a90ea91d0e3d6876e8e671eb439947378e861cda37bc7430ded1dc63be87708ed31df43b449338a9624ca4d8c5451361267e018899e92e711144b9460b8d7e182a11cc1f904712a262df86e2943f07e450f496583e225923c5c5470f1524a62a18928925f151c4974a53832e294a52ac6bb14a92a1e13b8122947709cc51d49f587c227d2542c105021e0632541c19503d12a060fb8a2894ff036412d831a94fb02e42778a7b802a0b9a53cc3d5096929de3d786ac94eb19b4201867494e70f542a1863f0bbd1e86373851e8f2b1e843ca4a71822205c23d3c5d70975)))) (q (q (ReplayFast.packedGroup 6 0x360e41e81251161279e313859713cd36060d180b905c535fe0d381a5044135f62d983bd091e002a6bdc8df0bc135e616682cb052e005c38f83cf09713356122858919aa161a6bbc113043935d60568d2694d7033c5354d7385de0bd44388a8710b935c633c8589155e35be0e1813e89071184241836c89b7136c26e80169adb07ec000871b04ce008c5474d6b8d6635a64c7857299c7189c67181ca9acf134425d4d6585de1aca6b1c4f9137935862f285df037e062a6afc06901a135762ef85e30a96356e0de818a9ab3135c26c8be113ed31d663a86a095d71aec5754d5792221edc313896c9aab13e44e04d53824a166c2ba49d986f2268c4ec846c971319e433b80cd17113546202834d07b1353e1e78017099e024425b4d4d8b6a161a6a5c061049135260838ad49a8f000c0334d27818a349a6a1c0cf1a8535162d285869a87031c25b4d41812e0ab269fc62d105534f606788d49a77032c01a4d3985ea08ca69bc47f0aad34d6097816c91ab141c01047558c5a33621e0c8d50eaa0f02699c3e307b534c6279851a9a5f093412c87fc9a5b206c40c82b518a534ae25e84b5015a0282694c01109dd349e01580a09a4b09541758b7a939316744e44d238b2616444404a5d8d02207a262c5710b2a164440943af94ba222426288a287530ea41d783f29a430ff41ef842e9a3f0b8425e84b5015a0fb42774d1d82620902596c25b1659346e13782af01f205020b0c1610ae11d262c8837908361d243184d19849a014c06c8725120d345e0db816e99ab032c49b4cbf8386008264ec54919392a7612a8cbe8c8b0944483464383f62a72275c643003e1912273c4e7002613aa0aac25302a932ee3108cba993b0f1464e4bcd83ee2f3254cc34b153126de30389b695a3103c56849b1887226c24d1c5971345328631686ac95a7151c5694c8d8a96323257dc53f15f52d560dd8b548aaf101466a45038aae328207fc0ff0a0530f60798c3c978b00ac5e247158e2a0082617c02b185d34565af88a09a270b0c3524d1185ea08aa687c001021a282a686c6f10d9601dc1cf81529a1704fc2c44d0983fa19f2683c6bb0d41341627b84c30a35055e12f81569a0713e44c04d0188da33fe3d281ac99fb00040234cfb83de282c65c8001183933e62db862e965f168c5974cf7869a12d267ac279043933ce1778c5e99e303ec09f40798dea01e2601cc030f1d33be079811899db0b243534ceb83121782674c12d0481339e175822c99cb000c0234ce3931e1aca662c5a104be03640e6841b0a3e33143bb4ce1823e040a66fc1ef04e9337621e89ee99b703c408c4cd985de165409287890ae529de3118a77144d28de0b88a3702dd335e27b846499ab0d341c94cd38bea1a82668c6330f6a13f2667c5010c612a661b08a98999b169c3494ccb80a21c12664c30d01f20aba663c4430cf933163658156921711144854cc38b460fd612f83f49983012410f4cbf85de241a65ec3d70969233e2d588ce864307341904349869219f265dc597161932e610e8023141532de1a88392996b04840b54cb3813e0ab2041c083009d32c648887b712d908161588204995f123c243804e995b1194655c0d9136932a61a58370994f165c4b04ca5813e12ea651c34b06d932861a58c488c57294409f402d805e00b433e42f785ee18ac3594c9f8242162264ec5fd06be177c206835699370be464c80a911b93266130821a992f170c64ac26f0d25324e16481f1054d32462f585cc9757234c5d54c8f90622c8c42c4c1d848a30741214a8d816e1db400180488e7b0bac546873d051d32360c485e4990b087410c80b51909322e0f8821919130b141638016990f07cc2a0821d043215942b380b507de32160d38016990709ec13e800a9903025c05d4c7f8922002c1de47718ee21ee263ec5410ad131ee1f880b9002d2f960f88be489c331dc2708a1300aa31e616586a298ef1a9435082cd00a931d646f82db0d4931ce099858698e314fc2a080068d7f1afc0f1867498df07cc636c1f5000d31ae0fa854303e6001c0f781f1159e0f941a3834d0b0a163409f89c50b621872634c5870b0a0e1409d800698cf00f402280a297d310dc5f4894c98cb10ec631c439000d31860178ab298bf09341154c5d8cf609041228c5b8196019a62cc0b5008d315e40e882d1042165c1bc89db0c4220aa62acc51045608b409280530fe5314e3fd8829102e20b440d877d10313146482889a989f0ee43b64c4d82d61a440b34c4b817202b41554c4987de0db2623c5010d55311635d8af298870f841ec45038332140a620c19f03d130fe05580a0987b065c0c54c3b85a602cc3524c39816603a261bc0ad014530d610d821f04f60462619c0e70a7101ce02980729863150c3208bfa985f03140334c15982a0502616c1b5068130560e18c14873f01441cf4c2b824205b2614c50108d1309e28086ae984b13cc2344c238d761a4a5dfc5b5177d308625a840f0bbd307e0db81e8983b07040a047398e721bd43894c1b839a306620d865c982f061c1574c1583761782609c1c5061930460c682ac981f049452bc37914ad30363118930981704fc2c64c09886e1182603c4f70d5e126c17480870551301610e8323043d300e397822e98030af41534bff8c3e1aca281c29903150dde281837697fb13cc4cb4bfb830e) (ReplayFast.packedGroup 6 0x27644234d2d8d0634b2607c8c31026220442287f7181e227a4ecc05313b13a8623883909d3f033c063894c9d0b389c1dc8e849d3b07344344e9b961e2df274bcd0d0f693a1600d85b9000a00041b68013014238422f7c5ef1d2e22fa713c54b1d1516e60c780051d0a389c2a0855f1d32008404e80cf097227d41e7818906d617842d485b90c913a660fe81c11d2b060c0814e279d0a07f40c7800506e20b841b780151c4e033c010864f030617147448ced1d2a338274bc8c90bd6232a74ac6770d4e0a5c25d4e279c4e3a22749c80d117222ec41f8ca11d23263c5914e8f911e20dc430888b11222234402862319b13a3635786ad1ca2189c7294e8b838a06f42f04e85831e0ee47424e899c5638c2743c6db1b853a16002836f06d615042af801307c239d673a8e81819e031c25c4e758002008432780a1037a12ec33d8102831f0ee40c74983815202820c7c983031e3a0473a4e838b6e39f2740c437003a007c1878e778a8239da73fc47b0b6e121473ece451cf71a0c73cc829104220944168d571c6d39de0fc867c9ceb00744c1818f000a00041b6801301422fa23c3c9a30f0e283271bc829104220ac4d1881c831f001471b85410abe063c1e38ba49ce7203c42b886b161220a2738c8b110ae21ac4148a7f0fe539be344882c9c5b360c405418f9c6e157c2a08983003e00740028001061e0c2c0fc8e2d174a004c00a80a1097213c42858507081e177c0c781030242341c2de85b70b1e3914340888f13aa2232733c93d1cbb098410c4e2d83f2157c2a0801f000a29cc2d4813b06d6040c00a818e95eb38b4445498383fa397421b89151cba10dc57a81fd000a17041b6801507c20f9c4c18e669cdb39a436c8e6b8cfe3992733c437096a142c20784f1191a2fa414b86a703fa399c5438e5b9b4e396a734c7b50d5d399e2d685c30b82007c174858f03ca19c434682190d5e1ed436c8da71106228446489711189399645d8899117225c443d4e63917618b445c4e5d95ea00142e085b706dd2bd60fe8af5086e24540fe8af5086e388c5f482970d4e397428584070a0e32341dc85c71c8a369c6e0c27b1b8139164418e451195398613d82189cbf19fc45e4e5d95ea10dc00284b5078e0ee41b64e5b917e3966343882e9caf04946b54e55914213e445b4e2f9c5e2262729c8b109f2226a728c89f09f222d2711c5470cf92bd60028e370b7a0dac71183e10a16141c6468af51c9f1a2c3504e4d92be15dc43f8e4b86f22272724c86b1162226c40788c10fe6340c723cb0f1b852bd627885bd0b4e163c7148af51106391645088c9116e2314721cd57134538a6720889e95eb0ba47148af50d5d390646188c71c7238fe31689da9c7b230c4ea88c69c772b2c3fa4e3991860de44404145828a040a71bc0051c6b0ee41b74e339176275445c4e31917e1a144494e239c62157c2a081fd000a0dac71183e1191a12e427582a30afe040a718c54103fa28d2717c4f9115d38b626388ae9c5719fc340888a9c531a044424e2789720a5c3534e25906a21144218841141a20f2711c55f0a8207f4002836b07c20f9c25c841105460e542c081029c430b3400b4e1f876a0f9c1b54e1d83e22e0a70dc1f10bc217dc5348d419912350270cc0cb018a0aba70bc25902a532f62218cbc9c2b044c13982209c270b6430686a29c2310dc5f489f50975383e637821e9c1b134c21b8b630d4217ec37580ab016a2fa425d89f508c134d60828d349c1731bc33e4e098cf2087202fc44100be11e2703c53b0b56041c49c4e05821e0882701c53b0b56161a6dbc53b1b6d38060fd8021027a352a6ffc2d70dd537f60808a649bf70e3400348cf8a76233a6fcc2f9055137de0308bc2924b103c06789249beb018422084789be718f40104df18ce619ac0d081e49bdf0f5c6b04ded83de098c5144deb83de098c6eb43c5878a10441f383569bd302dc0244de782de05b40ce81e89bcb07bc1318d1c9bc715140034de1833a079a6efc3ff07213776086821c9777087410d8a8f177624f26edc115190a15a26a7c5091a9d37661f886bb1bb20cfc19d80b30502005c0cd82ab054e28c405f81ff099a028a6ecc3f10342005c0568c4b055206cc0fe81e70bea06326ebc135048924f6168893c9ba7374c25b4dd5886e25346e9c4b5012e23a26e8c6770bce2a0c5aa4dcf888a001a6e6c28d1b97123c2e34a678596299a6e4cc5d1b8f04b40034151929205446e2c6a30d42138c5f049d58c5a27544af4dc3839a0c7a6e0c105043136fe35281510d412c062c38b010b1106160c2802095af16342c385a90721115622a82d905b62b5a22ac67b043e36e422a86eb0d4d36f615680c7014536ee316889a9b7319ec022821e85830b0415f80169b6f16a438a4db58cee15a41b484531b6723cc3534db18d4a1a8416686ea8df719dc37d4ad78cee005c3758ad69b5f19dc49985e111ea069c1f2861c89c31af42704dad8a022c326d5c0a3002e031c1658da982fa0a9a6d3c67f0d06209a6d2c6370c7200826d1c2ad054e30de0638c369b430a9c15481811b3f025c00b45af8b5e18ec1c3858a9b3b309c4564d9b89aa134400b4d9989e618c26cbc105000d36560d1811c9b272f843518d91834a087a6c7ca150c31363633b8d8b87de0fc42304d8982262f442b38d8787de32126c2c2ef10dd)) (q (ReplayFast.packedGroup 6 0xfb478684a11dfa0d6c1b08e6f0a46169c0678513003e3a7c18589df1d061d2e35d874a9cdf16dc06784a109e212fc17485051e2a1c7c78789df0e0f163c35787b50f721d343bd870710e622244cb88908e0f39bc344881d0e0e209278ac4ef016e02e476589df044209dc1834f13899e005a788c0cf0a16193c01081c50b193c3e183830f0e9623dc19681bd03513c360bd8efd0006110c1a3818e9b7736ec44e4f099e12223a785c21f043209940244f0999422232783c0b70172087a77ec17b08b23bf274fc01d1d3d3c161318ecc9e0738dc4164f019192220c45088c51346232a70ac93d1c293bfe4f184bc9dfb275c2af855302f60fb45d24e6783de399a77dc103000d3be61328ecc9d8b07bc7624ef7953e001a77ac035000d3bbe22c837293af05ec22c89d69ddb24f410d4ee59522001a74fc01f061d063e0c784bc9abb007406389f50979275e0bd83ed076f0ee41b942ff97c2275a0c7c0ad018e02820bdc18f05fe05ec1db85531d1635741b08e9f1dea3bc26aec3b70b7a3bbc0bd82ff1dbe357253ccc89043d0ede1db8e9f02f63bbc53c8c0505fe063c7768ee49deb30140034ee5975a357253cc17b05fe07147728a789de71a0c4164ef19216001a777c18f05fe05ec742c90b197a001a6aec92514f3177c2f18677054612ea0bdcd5d1d3e0bfc0bd85531d16063c1b08e851d1629e40034d5d85fe05ec2a98e8b031e3574764c0cf1d0b2b440104d5d85fe05ec2a9818f197a16f45d54a79888a29e40104d2d818e001c22284b697573b7c696836a82f705ec0c782ff1d0a3a7c7648d5d0006008420783b9175535760c782ff1d0a3a7c21b8d5d1ddb0d640034d5d975a12ec05080130022328c6b04bab975635741b64ee587722eb20bdc2ff038a05ec1dc8baa9d0b0b84740817b004223ec25a8ad1081e32a46aec0151ab934b600a8d6082f707140bd8d5c85ff063c69682ff1d0a3b561b08ea51c213a160c78d2d05fe154c2de8edf152e001c2218e849cff263c65049ed83ee27b2652c90b1d6212d2602c021080e2a5e2228ca485ff2a5c17f86a1064e1a9a17fca971a5a157c0c782ff06c20d9c1b48007180a169c73f4c05927a26860fa89a0977b07bc1308bbd04310bfe54b8d2d0abe154c0c7858f05fe16dc2d385bf0b7a3b9476584f11daa0c3c00f89f511f60ba413b8c8f127a0d7c00381f5180a00dc77485051dd727643408ea29dd31abc3da87b70db227347738e250d02223c4468b2310093b9e4648847118a2c8c40a4ee591f63aea69ec47909022f12647c221130612ea4a2c857191e1ffa17fca9705fe3b54696855f031e169c2df85bd02823b7c77289451dce34f47414ee784d61c6c67d807b1d993b962d385bf028209ac2de855f0aa612e44c18ecd1dca3a0c2468ead048a19ec75d4ee5887a3aea771c43308213b7e1f0834706d53b6642b862710b5314641c8c51100d2e5645a88b1116620f4718880a952f3b546968553031e0c1c185801f11f627d454b86a7097602ac5ca80a0952f063c47d83071a5a154c54b8361172a001a54bced909e23b541858d2d05d216dc2d385bd152e3b7a770c68310413b7e76f88a11196220c4e088c49dbf1a0476ec873112222144468edb86f2279a54bc1c1060e141454b871b1d953b6676a830b003e27d40c78e26803300643de49d9911e221441b8873111a1fa44ec88909daf218c42f886b134621ba76ac01d13ea3a02769c2b305213b2e7658ed191263b3e344882e9d971a0c52e4ebf8d02213275dc67d096e12d40188eb09cdb043c7304d2d876e39b40c78e11013e0a846964eb5886e19f2696c4371a593ac61a380069cdb393c1db8e9f1d763afc736830f1d62121474f8e6d1d6a0c3a736c4851d9213c474f82e90b1e25141dc8ecb0b6a39b47224ecb8bde3b2a766c1ef04393b1e76380069d971abc3da87b70f0a27342a7887b117620344578b2f11793b2621b83b91d793b1e0118c1c9a7f34fc4144ec584c22a3a761c023000d3afe1db82e90b1e3afc27883b908f616b473688c9114223144418ec18c5a1ad45db87b49d7f10dc2e08ebd975a12d275dc3b71d3e0c2c7588eb9890a3ad275bc03d000d3ad600f8eb388f6144a74dce9b17393ac61db8437003e27d425a4eaf868a0e42756c02b00cd3aae464862d11893aa672f867f10f620fc45d88b9113227643f8427984f2086a605c5b518153a9e47d84bb1d4b027c0034e85897639d6150867c9c63049447343b7876e0b840c788fb0976027c1508d2d800e0d2c33e43b785c23a040c78d2d076e341c1854bbb83de1c5a1dbc2e11d020edc187830b1cea16e44c1826b0b8a38c46d381ef177539d617088fc9c4f23ec25a4d2d831e34b24c1c025130534b617088fb0976006c1dc85b8952f006c00f84730a2516e61b7837300062a5a1dbc3b707ce0dca1b1c013002a0b8a0c7c18f0b723a7c0108d2d1cea389c1b14e758a82157c74c43639a5a063c2dc8e9f0042384414b86a7086e025c0fe81b7037a071472d8e23000a39d47428dc10b8e0d8c00b810903513a162e0867107ce0db273ac68d155934b60c785b91d3e00840db81bd038a193c21b80051d0a15042af83670bc2040c4fa81f303f2384425a8e750156029c27886a71d422b4c2db85bf09121a2c348847b068634b4751c8831192231445088cb0ff2) (q (ReplayFast.packedGroup 6 0xdbc2af818b02f6063c54b81f10d221234505412b804204ac6604fad895e0aba3aac89b100e218c44e875510713eae04e850909713ea621e8e451f4f3cec74a868105de21827bfca971e4d3cee7978edd0d5a1a043da86d91e013a5641b8681108d2866436887f1182227442183791431330674a8020824707c415e812319813c9e646800685c3177c7aa8648831f07c41f082e11912157c15389a514f2027c466817d1d61062e03f818b031e393a5d5cf2d1d25062e03f8bab0316396c2d98bad06da004c1f689e30b6a10dc22e86911c462a3a787cb2f117538d67bf8066831738d45d5843700fe3c3c2e08f27175a004c00a83ed08f612d425d8b87157e144c000899f003e18dc0c54ab9803e2ae25d3cba71e1a3cec552862d1ca53c3e71a8bab086e01fc1dc8bad06da004c00a83ed08f63c3a7a7cda71c893c3e25a84bb170e2aec55f851300023d3c4cf418b8316178a75dc62719b12e9e79987b50db2251433f8ba69c6b12145d54d07827a09025d5c07f1c692e9e41f82f51d2501fe03f8ba70d1638325d3c07f0b7a16fc2d385b70abe154c0bd858f174a1db476f8013002a341c5d586a10d4e278c35c82b105ba28d475d8ba710a6215c42d89451aae213a5d3cf2f14461ed43dd86db073a230c407886b17e621021cec74d0db22e541ce896f12be2e9c76dce39113d2e9e36c874d174e3e5c0928379100d3aee382827500a2349c09084b909e23cbc35587b50c661b642348573113501fe787807e941b3e9c46288831196228479a8eda92ab1a0c40e882d105220944158955141928661778a1880ff01fc2de85a70b6e3aec23d84851f4e22dc4628883119635544504fa79dc21a0c40e882d105235544124fa5886e032470889f5003a260a7d0c7fb1036281440b4ebb80fe10dc2d385b70aa63aec4d38fa08efb21b442188c10efa20427d0c4370abe38445c380c91f4a3dd43488220934f3d5461089a69d77154c2af807f086e3e844fa84071d761174348821c9f4b10dc7d1c5530cf93e8621b8a9f03cf2adc003407f8abe154c0bd8ba5002a004c2de8edf0eda157c7d08ecb0b7a3b7c4f185bf0b6e157c2a98277043a032422280490d1601fc1a081e7036606d408188fa9f43004c1b18ecb13c63e5410f844501913e7e45c8f9d8d0e20a27cdc1ef04ce3b3433e80f7151d3e6655b8eb6981f303c4164f9790fe38c44014f639ec622827adcf5b11893e5610f821904fa01224f1c67b09762e1c4f14a05824a28127c9cb0f13853e465ce8b4d0d553e3e4e1881a9e673b9c4c78f329cdf22c44298e6f10cd3e3642c88c9116621b44088b7d0fe93e2e0f7805b19f53e2642582ed10bd3e1e35789d70c5a3e0a7a0c5ed14353aee0f98eba95872b0c7a088589f0b11147b647a38056001a0bbc1770f453e0e42b82ed10d53dfe0668f7e9f030bbc4244f7f818a12e27bdc5091ef612e27becf510d553d064c0885a9e1b3d044e18f0d10a53dee05f853898430f546104f7983a606a2725c1851c953dde27c884e969b2d344374f5783de098c10c4bab9dbe0dac5d585df0bca3d5400980011eae00743244f758156278a77dc3d50a0e12d2725c5e1197e3bea1cec8c110fe2c7c725839c9ee722c415d88789ee3207441289cb10513dbe44d89870fe53db60108f67000d2c9e3f48805164e21827b5c807113e0c844314ba7906a20f441c841b174d29be0558a6e98a3213c41c886305d631427b4c8350c6221025d3c835174e21027b3c67b026e09227b2c88d110a18c44394ad58cf62b5447d4f63912e131c4424f619eaa00827aecf5d106d3a7674e880c9ebf008456980069ebb0bac4304f5b898e22c27acc27304393d5e0508185081e12e27aac5df037e17927a9c85511b220fa7a8cf510c4e211455e885a9ea3215c55e88409e9f178c7a6c01f03153ab600d864884db00840988241049209b47564f4b821e08627a4c67f107d3d1e34188249e8b10244fa48d58a1223527a1c84905de20c20bfc54b02fe17927a0c86312da219a79fc03b000d032625a80c909753cf645088c50c62220a79dc89d1166275c0d64f398482001c09b80209e6f0bd441b40c98192260a79ac85d05ea211a799c85d118a2324423862d11b13cb642a82ed10d13bf65d6836d07da12d273ac85d05da21c2737c62d1385275e42c82ed10d9063e269875682f705ec1f6818f1dfa110c1a3834b147a35744eb855f06c227bc79680111cde00841868a5509de141c73a4f319e5e1ab44c78f309e5f3cbc313862311813cc635687b7139a197446188810576227a797c8c30c5a231a796c71f002e02dc53c8eca9e5709dc10d4f298a0e104208dc1f102353c9e2db85c106d93c960de81b70351304618181f7182128f61a583470886179474588d3054612f40678a3c9ceb39d425e4f2383021792737c1b71cde19f2790c89d09f222ca78fc30d1abb033c6ae4f1d91e219f208dc1fd023529e60f88a789e373a2c0c08f198bc217941ea86489e2f032c0104e6f853e0a4c0d4418f82f6275c2a98e6f1d16063c7874ec9905a20a440e8edb1041295e42988310ffe20644258857109e1f8c09284f914ad063e0028ec9031d3c5625185df081e1922787c459189d3c364b6884e9d3f086411081f50091063e221818e98db19f455b8c6c831f000c1eb818e9cdf275c2af855302f6) (ReplayFast.packedGroup 6 0x13c41f684bf02f6163c1b985530abe169c2df8fa300420b844a2871f0e0e245c71e89df1f7e1ee43bd8145139e1a2441289971039273e4e788889c7b2c1c7b087b50f721ca436c877b1d72265c5ca4b079026230c42281251c7925162df85a70b1e13bc05b80b9160e3b2c4ef822104ee2512583c58f03ee3efc3da86d91dce1a0c5834e5f9cbe232a62bc80d10f63c3c457477985820aaa36ec88b0d0e207a1cec58f0b7e16f43bc839d1eca1a2462b8828873b0e743b386330dba24443bb8f711ee61a244e7c99710e51de644f889710ea201c4318997083607344e78778873b230c71c89da8317048c1f6839d09a6062c1db4eef93f6207c39dc685104d1c1e35d873a8317048c1ce84cd0e3e062c1a580051572134c77484f107da12fc2af85a70b7e16f478a8f2f1dde064c35587b50db21d2c0f581a917c228642c78f2f0e0e3e0c7c482ed0576213a777c123073a1c7c477c2cb0d162d8a1cecee9024613c41f6817b11de3bbc55c8f4f06e232a41b985b315763c541ce4f4f88b2048a0c5c123094a05ec0c54eef91de048c2648e8891df3ba409184a309e20fb40bd85530b4e16f47778abb1572177c477839d06d523be09184a502f60d846cd818b831607444778bd69ddf148c0914ee982460fb42db85c11ddd3ae6425880310fa20d4502885e991f06fc0dd858c922f0b2c48b4aab83de3c2a0e8c1fd02fa0aba091c1230006110c1a3834b0b72074425a45b98d4e12ec5c3867d053630fa0f6ca27102907460e885b909e2048c1a3834b077205ec555801f00363ae40f685131d120d1c221858f0abe0d6c2d385bf06be3b2c647894504ce3e2a4a2cac30f6a1b644a28ac51dd1323e13b893d191d07b675c8e8915560d2c1a38443000a000c1ad85bf0a0a13c42c785a71f7e1ed436c8f011e9e13c47df87b50db213ac25d8abf002206440f681c70242050c71e89df0d0638da7a7c4bb0d8e1a447e84eb99556006c75c4aab89e223547548aab1dae0e761ce8e889daf142c2868020873b00142df85a702820d6c1ce8cdf1d052aae46a834b068e110c001836106b22aaa754c40f0c8d2aae27884bb170e032455f8c3f08f6122434880110cfa2aac2da8f4f1c8a07bc7544aab9556396a760c50900412c1e7bf8a5c94333b5c43641d19432048c1a384430976025c2dc834b077205ec58381d11d123e8c736c1f11d952c1e22184f1068e2e1c010840f0a1612ec04b8e6d1d120d2c2df8b069cdb0d2c1a2800506c20d641ae89ef002e302c7a785c703e232247364b0793de0e761a58345000a302c7df87b50f721dec744858f0db22e541ad839d11862c1c4468f5b132d367e0f882bd04ee3f3250cc12308860d1c5c3850700420d2c1dc817b0976025c2dc8ec103a228642df8e889433110c1a38b870a0e008428284bb012e13c4744834b000a163c1ad85a706be27bc2758143002e3d8479781790f6a1edc0e386d9139a07240cf8f01054e07c477986590bda23044088843024a28620e8c34b068a0d841ac835d002e3f3c2da81d109d6367c6448e5a9f9f05e42e3867d0536046c0d481b9036a16327e6c2a703660cea760c34b0d8e19f414d86910a560cf25d3c687105516e67e785b71d1205ec091800308860d1c1a583b90b723f347e985ad0b8617042db84f10b1e122423d8ab3174e1c146d38ec09fa71b1434884bb1fa329bc55f4fcd9f9a3f3e35b86a08b731b0c35081231f9a16e2760c8c9110623144508e751d8116e61a384430a1217042db84850b7212ea7e6c123088616dc1a58fb58cfa3ebe0f88e5a98431aac3168c209f0f3e1c3554b2d905621b44598b2d0fe93de664482a69c970afc7254f618d5e30844c08d849c9705e47bc4da990d2119441f4d9f82f23ebc0d44c2190da119442143b988862e1c6108f60828b20b4344889082473ed40c58e4b1b52048c25a84b7194a367c48c89f5053a388c0d1801f028a0ee477e41458aa616fc0a241239c9e048a7e5c899117a39946ab88ae9f93230443f889d1166231c7978ef19aae0aea091c18b1f6a36a47258b3f09760a6c0918fa31cb505164f781449b53392c7da818b02f63bc46528d9f03fa36a2778cef103fa0a9c7e1c1010cf93bc659f8ea69c973ed40c58ef11f86242c25a84b71ba6246404e81a307aa001c2a58e4a9f8705ec0c58fc31d4e05ec0c58fc31f6a27947e2c8ef0cf93bc60c5817b147e3bc40bd818b147e3f147534fc78bca0a9433e4fc5896223bc1544fc3991a12c452349e58cf212c44f24a3f83fa28fa7e0c29d0bc9291e0fe8a469f7f3cbc3554d9f896a12dc1f08d9e9f7b210c177886c9f7702741574a4d9302188c5264fb98816103c2c64fb782fa040a7dace4f1f6939264618fa91c913ed609184371d953ece43f88c71aaa22ca7d8c5a70b660dba7d7c15f038d36166c288449f5321ac1778840825719ec33b812a989f3da441c4321918e21b41908810948f06241574123831605ec0f88123189e0fb422f8d9b1912291c53c4c4f824610dc0c581f1189e0ee422e8691175a087433e8a9701ee001a749c83f10d20bbc7494f7f83e219f2660ce23000d313e0f88fa2831f07c42a38105025e3302091cc4f07720dbc2d3818b03e205ec0c783b906de154c51a8a9706d6004c2af812319da3ebc24885b70d223dfc10e867d00f61c147d44faf8772))))) (q (q (q (ReplayFast.packedGroup 6 0x2132851c62d1139428645c909f8d0a223284ec62d10fd426e316888ea12f1ca436c9096a1332174441881510e2419c423509785763ae284ac86110e620dc8338804a127183c26b86a0a123132425a4d75896a35d425e44a78e3e129c301817e8cb319643c8c7910f31423e308810b0ad1423638f8699022a15a2845c85b0ffe2614424508990c2421e344881aa10b10241ed495798123f7437589570d4d420e461908190de21145028812a0ff227448387f4a0fb22cc06c87f49e0b044c782507b943a1a9a83cc01d00060f4405084bc93fb2dfc25b81a313f941de1758906a0eb1a2440b4a098e3e1a740878f568efb28243be4ff1881a10247f84f19886e3c642ff8b4320e7065c4724f1987ae32f478c8dee979709cc5e55071821a001a837c4d51b362f9c5a181970bc141b61ea8a82a0d709cc08282209ddb09cc776506980260fc44bf506786f228144898d52a02711148094f4f8a7a3d3a832c3e30979418e7b8822b106d260e4a68c09018e260a830ca691e9d416682c887a9a531294694505f80060f6a82ec55f076d416e6048a8f043a04246cd505390e222dc42388a120a61fe282cc8b90c62226282bc857109e18c44255055911a221415d8872a0a7036403950519456001a1dcc54907ae0ee24f5c677013e27ac6594fdd80223f72545c4431515413e44b88a1109e2dec431504d89a610dc35286a105922f841f783e51943032460447418e823282825c8df09b223d43525049830232ca823c71f0d32077419d4e67879e23ca0b3c27305a6135c38f810f03ba059c733821903e6051c0e081bb06761a640d447a7812e1e9c6a04f7784e60b4c269871f09b23a7e0878e9e9cdf3ddc7375045878e0f2c1cc42798d4e09e401f88de9ab3356463a4dc9888611146e450438312040a820c0af0162086a81fc67f112540f633f88a0a07717dc7ec5021823203dc07990209f6f07f47db4fd7897a02dc7eb503983fa0ab281bc1bd055125fe25a897f097140d63c790338e5e08c24f8c4d31292334c350805513e202ac7088c08a0630b0417d833e82cf09cc0878166a05f262c816c1ff0cf933a60fc8ce8a05720645ce881aa05307dc17c8da185823682813c13100414096162810f03e208626f7c0050a9237ba811c54907ae2a0a7ecc3cf191934ee0ff8fd91a760082810cd41079e179280fc54907ae3d3c5fd818aa03b025c25e4d4183e2350400b501b8cee129c791501984be2de280bc43d013e07fc7ec837d055e143480ac187004128ae2a581fd1455404e0ff8fd89bab366c6ea501183e232246d04e219b42299c710500f97c21a9a545c5491515403638f8dd2a0170f3c1f94cef832e33ba05fc0bf014f029c073407780a201da804c8c312be231a803c94f0485376e00a8ddaa00b00f46045003a006045438f8b7ea007068c2fd853d021a2f841e78d60a003231c4598b1f0cad3e3e7c788189fff216c46c88449ffb007428489f88f2b1e543db4ff989f2218a7f0c53d07ae3f8465e8f19897a02b45f34bcb822614f45e585689d8f07bc2b4821d0a7e15047634bc98aba2f2260ac03f044104de60a8ff9026e3c621d8c3b108f12ea67f98d9b17513f7621b8fdc9ff723ec4e380069fbb01147ee4ff981f230522adc1ef087a277c29f85410aaa3b1c704407f8ab601fa7fbc2c11bf1361635786ab1b0a189c7d44df983ee37e27facd9b17d13fce6cd894c9fdf3fbc4414ff186ae001a7f7c873098e21e27f6c88306f222827f5c2a107a212f27f4c2cb0e3d3f9e0928b23122606aa790c315082e394c6508f20996707fc6594fe599da045438f4fe388863f861eb83570bbe10341704fdf991a062408183d50bc2070c3244fdd9b3611821dbc1f1013e0edc4854fdb888612dc25a80970796005a7ecc09f12162f5c15484bd1b363c4c05c8fd787c613ba1c1c383000d3f5615f8a511f6d064e3d48193022d3f4e33d82ae9fa3312c2774bfb8c722fea789c4cb1e253d3e1ea86370bbd34a65eb8d9a91df0f44010455f802a34a2250c80b11662c8c41e43b7897a0f8c64483a5934a0ab41cec1bd031907ae0d182e68327068c155412382460fb403f8459139d05de0bb83a48317110c010809d097905ee20d887480ff3d3c09183ed076e048c0bd84cd1e9e23bc03f835b0316110c1a284d9068e12f4693847907da128438385bf0006028400d81eb000a007438f855f0aa612fc170819303522f8473c8f2f073a1a2444484f9110905ee09183ed03163d3c2af88ef00fe110c1a3835b09423f442df80050006154c0bd858f097a02b469380a1002e13bc00e801b017e0b840a081931fa61b1c348833d033e0d027e9c1eb03520b7c38d8f331e761a04562884c9fa311f427780ad09793c2e5f08f0a9f9f201c44d899910713f3633d84a917ad3e8e444841b10e523be2af85531e9e062c09183ed0b7a2e9476f8003088612f405680171ef223bc7654f8b9ca2303a7bccc8903e23e527b8c805024a20da787c68310553ba6087821c9c7b29e40f881971ef132a625e81d117ae07fc75849cf8b4e16cc1b949458d122092250c5b70b820dca0c5c123094a128c1f6817b0b1e3ba40c5850b0a1a3d3c25085bd0b8a16cc654802105c225147448707146a3bbc0f78bab0d0a3a3a4a2ce89122e1c7a250cf4f0316143428585051dd2048c25284a30942) (ReplayFast.packedGroup 6 0x1aec37c8f7702ce1c7c0408d7e9e173c2c6ac8aeb0d723bc443d8e2f13822262778c6271d22213c4258ef110a53a463138e9114453c2e6ed8ee991223aee34288bc9d3f09ec2e281b10aae135c26c871f09022f8474f4dcb84ea09ec2e281b11bb6163c7748dcb1aea3aec6e686b9099a12346e487609b9b3cbc7e58fc91b9a3c2c2f589c317732ee43da4ebb9aea09d46e581b11dd217146ac86b91d7621ec79688af0caa226275dc1b11ab21ae42e2858f1d763c2e427884b10a61d2627c87489d77356435c8ee90c4e37344e18e918f6a1b6434290549caf402c8074dcd8c4e217c4318ef110cd35d60d88ddb1aea22f26e5c1ef036210f451a868b1ab21d844c584d709b21c7c0878f0a9aeb06c46ed8685112109d60d88ddb0b1e171c75d827507622834245847f1cad28366ed87070d7609dc5a482d30df21c7c6e681a51afe283410c43b19e5e3a4213acebb0362376c2e3848b0762372c13a43b183de099c0d88ddb0b8e10f451a90ad076235d407b8355214d372e6ed8f2f1dd2163c78c8ddb1b95402644e8b5f11653c6678c884f10aa1ffc4298859109213e40e685eb14993c663e38f1920123cb445787f11c8e270a804c2ed201222cc53bc5eb14ed402617689c30f6e1eec4e686db130a370c2f587f484eb06c477481ef1d76376c2e3858f10b621bc79789c30f6a18cc36c900902421c6c6b68275019611fc028889f00ce2d7c6e686b911693ba60f782670e0e1aec37c83f1190a069438f4ebb8362376c8528d5915d61a3435c87d9026e395e72b88550ffe20c475d88489caf3b742c78e571dd23c66402868510193ba675686851d7620da76ec8af101620f475d88669d5b38bc41f81251d07094c4ca4e5790c620cc4008b4d158a13e472b413795d635646ed81ef215e19dc2228443026e001c30088df0d36321410d80f1007e31726edc6b71c261c7c6df4ccb8b7e099c2aa89de941b009c02441b183621f52118c2e91995079e127825d0fc106c60d8847b1bb506c60d885bd00fe079c1188ddb086e12147418a0d0a7a3c643124ddb83ce3b2a2abc43d096e12d42ab8d3c97ab32f421e84b50cfa155c2a58df5000d2a0e31388ca8143189c45e4031897a2a0c01880a1177b0074756498387e218723bec1d3038d156e36c90971f9d079e348823103ce156c03f8fdd08f6376c2c78bbd0b7e12145ea8f2f1e6610dc2888edd200a302425b84b513061a2c2448a31077e001c29f867d041a083c19e85691e1a1df42f487b30f262b0276ec55b03ce01fc6cd845b1d7d14462a085109d7f04547048d7f0ad1376e03f8be71fc52fbe22d822083cf376c2e2855b0462163c0f3848517dd079e13d85c5086e08c40f38bad1dfa048c25a835d0c3a117c6bf41e78b8a11ec13d84371fba3afc0f3900503ea00f47748d9a9d7f2a2c83c83969bb7156c11884870b8d2f567288b06977b156c13381ef17aa01fc2df8fdd0aaa376c6cd801708f640142448bbd05c608640868c1d000e0f2c71a4bbd83de099c6ed8d9b0912401423d8fdd002e3afc086856907ca2ef275fc1ef04ce307475f80668aab15542a88ec697ab156c118848717a93afe0f7801b0602050413a4bd597aa12142c78bef97de11ec7224bef88f619fc7e54bd583de099c21b8ab7215e2ad42e28efd000e401401e8d9b021e3b322bbc88f0aee21ca473c80b107a2f54433478797de21322bbc8890f0e22122adc1b10b7e163c2bb88e70ab63cca473c8e70aee06c42df85bd0462163c2ad847d1d7d1df63be88589d7f3cbc7488edd1d7e17b479786811fff20dc7d18a1a9dbb1a044474e91918e204c4228e911ffd156e0d885bf11ce099c2ad48e78aee06c42de82310b1e3b7446588a1110623247808e4506f21e343b4846b00a2239c423895b091a1fe276ec577036216f4118858f1dba1f2485f81ef0d023cec447888505d2239c1bc827500a204845f150bf8d02224285ccd0f18393f867208fc91fc21a044394fe18bda3cbc340888913522212473c71b0e0a04841748e7f11cd390644f8e511c8115de0d885bf0b7a01fc118858f21623f8485c88cb1142220c40a88470c4e0de40928f350aee40cc6ab87f9091a22da7f0c53d087a3f8285ec277217707cc68750b9836208c485885bd1dbb1a0479b8edca16f01ac01a4fe19fc22adc7fd4fe38a7a15a47f1810d1ff542d636c82bb110942c629e807f04ce07bc4ef8bc9088a110c8388568a15b099c85650a79d862a3a852c47f0b8d40d60ce819f043d04de0f781370e3609d40658e8b061506c60d887da97df2244402883717aa218257ad03510f622f44578af51c5e2fbc44c50358d0a40fa118c7d50b82429c852847b090a10dc2e185b7206a200c43c884b10ea396c8578489106a1f9c17a812500a6095c3698991046140d63e290a7214a121421b85c30b6e396c85784890f9a0de481a87fd0fba202c27c86d30f4a2b6281ac37921621f0c17a81251aa6014c12b9034a1630de43f790b10fc140ce4ad805304ae40cc3b550b381e2001a32ac3790ca942c6369898f1aa542be1338ab703de3e6c33e8c1d0a923b0a853c7d50fb6163c2e085b7214e429433f90ae977b12245de84d1097238d405080c70e0942be45d847b1c5e39944c78a40a15b120467d50ab8cfe21ea854c8b90cfe2312853c485214b16dc7444f379e6e)) (q (ReplayFast.packedGroup 6 0x2d2634782188727055c1cc84150d3a1c7c25f86b90d7644040d88b49072632ac7ffc84d0d0a2152655cf2f0fb232ac7bb8f8f1ebb3d747d0c68510d13d7651187b90ef61ed436c87291eba1ef27c7c685115d3d7606c852108363d7423f887a9ebb072c090868f08fe003475c810f02d932ae797888d111e222c2c885eb08fe3ffa5a4c69d09b21ae435d8cab22063cbc5a44cab84ce07bc863867d0436262c0244b498f9a238651187b50c661ca43a088671eba20f23a0c07116bd055e1cc84150d321c7c26b86b90d7644040d88eef02ae12042478b491cf2051439c885721ee238239cce410d1222320abceef0732105434c871f097e1ae435d9101036232ac231874102223cbc7c7885710a6212440c885b0fc61ffc06c81cd0b321ce40ab4f8f828a2dbc34488250fbe206c7c787fb05da391a655cf2f1956430c655868921b539ce6ba88989957208441287df10363e3c27c8caa9a5f43745628a230f6a1eec39486db1ce6314c3448fa098a7218440f8d2f20c52d2608885650ad614fc247836a8e8315942b5853f08fe1db21ccd101082a06c43a08399083e43445768693049609bc62986a10ec21a9433d8445087a0ac40d38a1105ba02ac0a289f9003a007c185806704922d24090885710a6213c3ff885909f216644ea4c5389ae136438f8eef16c61bac15881a317be15ac29f876d08fe43745a4d0db0d12251441487df103643ec4154741899a3c644ba86a1034e2d245088c5305b90e66880841503621d043b0843d0d260e643a58ec72136123c1418e790d124254426509b8496440c7978a231d5b1ed45d5c6f100310e6620a81b10ec21a4c35086a5034e110c21e9101143a185c48d83ef07d625fc00e83991756284413e827b18fd2eae140827f18fd1d0620a81b109ae136438f8bab0e962d8c76386eb0562068c5ef856b0a7e1a4c3b6824b08fe123c8818ac521b61a244a288290fbe206c3a0882a975706c45d5828d1ddd372e446909b1116348c6e54bab882a44040d88eef12f628347478ead08fe1cd43428baa87630ec44614ead9d1e392434288691d5a2032880c4150362441470fc6b716c6181488086a10a7e1c7c0d1819f13fe387c33a5105a20a1052883c4d709b21c7c02a86a3033e10ae33a8a75085544166ed8eeea207214c42788490fc6358c4185101a12618145ef4a4b9496221287fc991160943168628888a1fb220c799859b102943ee176874181b21d0287cc1131eae0cd40b850f7a1ee166c2cb8812a1ef22042cc88029e8321cc448888f106e106c2cb8f4094b320f4502880a863b1a04426888d111221843f4888f21360ad417689c301b21d043dd825f0db6201418e811314b143d64778006a1e71b1c0d750f187ca158a819c88d110a1fa441b8f3710e620147b883792065321e0868c86a1df1e9436950b58c4e165c85a50eda1a200348758681212b223484a8884a1d7044c13d8c8702e205b40ec8146814f14e405384b8a1d314f42f985630aca2e6676f8b98a1cf094412a87de8e4b036402982550e4a41da872c53d0be6158c2b28edf022a04346b050e3821a24e2870cedf21bf3d5461e85e4a1bb21343448818a1b722244428861103e1fa417690d997262c3c0d650d78a7a277a86ac53f0ac5434e05980d09ebb41dc3f74b7b9eba20dc43087e904aa22244428861106e1fa45bd86c18d8241da868c2670d2541de12a90768a6f078c0b7817101e2051c0e181c10ce614dc1a04251849a09443f250cf8d0620a2866c59710f5432e45b867f115d40fe81f888aa19311fc2ab50c5a18a2132863c1ef088a110c62e90b3141537d601280a900910e4e133847f03de086c05b8049000637d4030864307261c6c0e0801d061543164498f5d100a1fa443090630d822df2861c6891099430672a87f9137a21c285fc685107d42b61f883e90ce93cf6026808484eb395479e41b1836209d434589baa14b22647f1c68710413f2641385eb10552d0e042849084eb06c413a8b430d7213344ba90930d4217ec3758c53815602c44fc84b907fa14e25a1c1b104ea1d2c2df85b700fe163c58e843d0d221a2c2408b631d8e1d84158871f0d3e068c5a18c7d0ad219e429f80071ef6314c7f181451e5e3f2442b4fe398a605147978fc90ffe20c44248859154e3f9a7e4ca230d121eec44486db164d3dee0308c1c963b1d2c2db85bf0b7a163c58e814520f223863138e41109e1ffc425885310920de420d81cd11c21e6432e4e419c82279c737c8210d1222124f3c9c106f213e44f382ed10cd390682a8872963b16f43a585b70b7e01fc2c78d0f1ef639042ad8fa9101e22c44358b1d039a3cc22adcf2f1f92156c3da8f61144639ba7bdc5fb1fc53b1e5b1909317c1343e2df807f04ce332c2228443000e07bc0868d0f1bba3b1c01f86ea969325d42668b4911ee246c1f58f7b12fd425e344888aa0f32234834c689105108a620d80d904514156344881c96df213440f888910c22dbc4e18fcb961e2e4a74fc71f09b2135c137870711ee07748238343060203a26e5c8851112355c82a427584ea3bba4fdc9fb104d35d63438685103d09d60d8858f1e32372c6ba82750b8a3a7c8508ef19bb63c2c0b38ef084eb09d43ea4dcb9b9642827bbc68511713c6635c84cd12ea1a845f083e507d63dec8344ef19de23f2a0b3c27b0e0e) (q (ReplayFast.packedGroup 6 0x332a052cdab0149364e26691069b1f07ec7bd45558a7615526bac229208d35c612c8fe6874b07c41d24d6783fa3f526abc1891b5d1a7e34f8dd89a9300546c94bd383e22f4a69bc53d20dd34c68468ec69a5b0bec6cf438391f60e0a693c0151c79348622f8fa4993715147884c7b819e34b2630c4431f0931760028e06988700146b84c3b898234c2602cc05121530ae0f98dc092f3151c4bc4bd587e2363a5ddc5411a912ec621b8d6696df07bc64d432f865e30ea5abc31121cd2bfe2a0908e95ab19dc56a4a8d84c22eea4ebc40b1d4126de0f98ddc92ff117c54648e18a7626da27dc29b1ee911de23b8c6084770d1c6214229834e31ea09bc5fb16ad035e27d80d70a3900c62f98f4e801306c420a910100122bac11d8137087a23846ac802b156e11fc240868f12fe155c25f871f0d3a1a6401889d717622bfc42688490fc608a44254aff882a002457581b1220208ec470802b026e10f455b8d5908fe1a3c4bf85570e3e1a7434c803113ae2ec425f848116de2bfa5d8c8b11dba001c08781f504312dbe2ab84bf09022dbc435887d04521fca5b7c1b10c4e3d7257fc88d111221843f48fa30c4e036429086e71385275e88087d892ff356421e81ef215e28245ea4031887a152465e83d71bde28d426c803091c3440420a8009036208ec09b847f0e823bba39bc87910be20745c987e684772bac35c84cd1e3225d43508a1111be02ac05884b90a72122c1ea842c826f105400481b104761d048509101082a0024575823b13ae06c43a088e11ab22bfc39b827d16de3ddc0f78137197a09e41b7869b17c20b6c72b83cf12fe00742184b6f95d6275c57f8b2d0b2e3c2a596c87b1a463a4239bd101082a0024575823b13ae06c43a088e10e6e1ce257fc853109e212c3a4885493af2bfc46148e19dd21f547398d751c5e270443d47418a7a17ec2b190e10ac908ee2478415001208ec57591010fb21cdc39c885710a6213c42487e31062189c27c8a491ac91ce6562855b1d1a394c42087b50c663dba39bc1b1082a00240158d5904ce07bc8638137141212dc25a8df5079e2f8410d455b8f9a189c47043998c661d0211dc415001244040d88eef091e2bac86e823b21b61a245b3423b8bf614f42b1836517be15941ad8aeb04762e5c85986df0cfa1a3c62e423ba1b6288c3da909b1cdd00ae29e85fb20061592004c02b090200ac004841507321ae435d9101036208ec138848f0e72275c8508aff0ab61cda4ebc1ef190e275c0898c1d00ae001c638844313bd156e57f8dcb0ab6268e34288988ab72bfc2ad8f2f13861ed436c8fb3134621ec2c88dcc95ff22d442d889f10de2204560c2ed0ca91ce68808399082a1aec35c802b091e39e456088570e72230a560c02b082a123c1cc86b922021aec0a28e410e6f214c42788591c86212a2adc86710c6355c50c439385da270c39b8ed284771f54015848f072606c420a910107321aec35c802b047609f400489d7022643dc2ad49d78cb212d476f85670ad619e43078c848cb319dc22189388727105488083990d761ae40158c2b0477437411d9078847b1a24410423b8732105435d802b22022b147978a230f6a051411d8689091e3b2211dd0b50323123c439402b801210541cc86b90d76440427590950726118c21e84b7096a43241df89e700a2349c0158063002202ac63886a7146a277c2f481f9047608f436f847f032223bc0e381c91e5e2dbc0a28f2f20d2196435687b50f661bc43c98ac1165919664eb8f891582165c32c49e79a6e11e21c9d095001210541cc86b9220206c41c98aff13ce437257fc26703de431c25b84b513be37d46908ecd0436044c2ac8be1208a31fa4f3d1010732105435d86b9028a436c1c9800913ce2ec474687b30f761b6c57f8e7097630bb48434aff95fe09bc34488251036370c3fd4aff8f261ccc3448825103620ac6e187fb1b9212dc25a8087077e0a4456082b11761279e34487de872710541cc86b92202418c84a8009082a0e6435c86bb22022b1474687b50f7618cc36d8aff13ce218c44b87eb1cde0e4c6e182b1100e044c13d90cc93cf440420a83990d721aec5628e8d0f6a18cc57f87bb0db6425400481b12186279c35c86bb106620f43f08dc309f21ff487d8f6893cf18cc39486b90d7644143f989e72205441683b805316be219a881c6bb0fca1f9c50287dd21f7044c13d90cd14db1a6c5368be0a19b0864110867b1bea12da861cac51d1a1ed43948157213718cc34488250fbe205c0298b5e95ff227c3fb8e5115fd42560048eef212a10f425b84b51bea432413381ef1f363b3451a810506aa153284aceef0012425413381ef218e12dc25a867d1bea0d542a680f70439425620a83990d721aec8808f2f20c6288c3da872902ae1a14434883f0fe241dc44c506390a6213c42d87e31062216427c8a491a053ffe7b788408727218c44b88390fd609545bc4157910a21843f49077106d04a6347821a801310541cc86b90d7644040d8871f0d3a1a640ab839304fa3ddc2408009022a04a42b2400980123ffa7bbc27d0d3a1c7c50481ef0432086c0848cab80f63072004c27d1dd23cbc51187b50db200247bb8c2b9dd2123c6158591219930ae778855a801322344458dcb1d1e072c087800918550e4e0ab8399082a1a6434e871f03620e4c08a85650cf2) (ReplayFast.packedGroup 6 0x13e45af886d1002293442f4b5f85de19545af4b2d908621043fe8835149b18b42cd8b0c947b16dc08990eb010233d24f6c5630e1f0f847ba42758b6e05740f88267190e27b433b853f04ea12442bb8113022a15640058c1d185e31c41d283b719122b1c21383bc8aef322c303836513fd09d62db8267190e27b429f81f104ea044c76e8c1c84eb16dc1338c87165a3be211cc03102ba39c468786c9047215dc3878e4904ea22244308891111e201444984f90bda16640e68a4c84eb09d43e8470f84f61c3a13ac4f91ec21ed43198f2f0aee09d2387cb6b0d2509d627c8e9504ea261c38787e48aef123c7228681111a15dc4484239a1a2163c2de8238806305747388d0f03e214f478f8f5b0b6e00c42ad85f317f6159408681151eee40446448017147a0c345358007088a00e469d4f77879e3dd61af83ed1d4d3d6e738815d03e23dbc7ba4f1584fa171264ec53d0bfa0f3c7aa82e1134e3c5464e84bd013e3c9a774c5bf04f63622387c4f91aca26bc3d9870f0ff117160f88c891916086c08a803f002d09d67ad84c710e22a0c72a8ee90f6a18cc4c385c504e93dd647d828a9edf14f40f8810d03123f7c2ff85fd1a813c7e29e826721ae2e5c6638d311e3e16dc64380069e3f1b24858828c9a1f07c476382c91eba343c7b7869909ae136438f8fe51f2a322c222809f19661a344b281791e3e15aa7b7c2c919da1bac3078611012e35044b28bd303060c34067801d13f1343e7ae82c903e2099c6878c8704323f94375809717a53d7629e85fb1fca048e2b481230ac93d3e38f81811e463c6c7a4c4ab055530662cb8c189e332f5c0c64f11850a1a4a785c53f000d364e6c98c769de307dc1204d6589f23592774ce551ac93b7602b8c709d0721fc2cd88109ce324b43e0455b8b6e156a32ed09311e50c4e3da879d0eee147c35983130cb925f60fb897c9caf1a847f486a29c830f5c0c54e3187ae179a716ca47000d387e2af898296d31adc63b84d709b223cc5b44e13923a1f0268dc1f70486346c1244d598d5e1aac174861f1455331e2a48cc699ff0f5480e9060985b006c04e84b7097a0f8c53e855f09de0ab405b8d3b12460f6c002818c9737059c7444a0da07a22624a8cf49108d1d4613b86c703de253c120852b185a00820abc7c50f82055c4a8875113f622324a8c6b91d8d1d4600484f112a23e443da86330db2122c5068b5f0c621d425afc68111052c7676f82e0941b22144488e3110e5268e2df8bd092a31b0c2db848d21a2122c876800d21d6395a0abc7d50f82002427881571d12376c26686b918ea3cbc50689511345283635c84cd0d4a2f8448d8c7500121424133848d1a62387a4a8cac50d6a1ed431986310d0a122c43d44f58cfe21a20abc00909e22184442888b05da3a246ed84cd0d721a844488d590bd2189c5da84f512a21ed41bc88050e52055c4394a098226321c4a9c17102da06d40a3455b8a7a2e6a0aec92d0ab60572387c9530e1d08c611886ae8ab7156c446882902ce27ee34088c48ab7156c0b384148ea31a04450473982ce33e474445c5891e1fe20b3c74b02ce28322adc00909e22094709882d0c4e1aac3da855b0e963bba2adc75d103e1c3c41742399fc239120aec7d50f8a0024278892d0f9633fc55c8a0f0ab605744108863113e099c66f870505da2e7431381210f6a338c36c88990ae6163c2cb859921a2321c43a88070d9223ec2e2415d80122ae45078cff09e21ce40ae875119be1c140a08001047201ec5594751904a206c3fd82ed205639043dd848f0db6370c3ef415d99fe002455c8a0f0e720574382805109e211a431987b51f2117160668ab90042101c74f848f141230bc25d415d9572283c1378ce909e2209440d82ed205619543da87b9103a18cc3bd848f0b8a2d7c23387df00a20dd406c82470486147c090867903f6104c671800713f60d6c1de815d0acd1ce6416886f116a1c1417681ad00a21ed43198b5e8ab724b43e58cff001213c4738855b1042218c44f88391b0a1ed43948a05100e2c743a88739091e3bc22adc00909e2156c76e8867107a202c7168e829dbb00243e58cff09e236141ccc3990f693a864008daf10652cb601b80068ab724b400487cb19fe3a84738855b163b09ec0048ab9163a044c643814702d231040f48219034219e45e8455b925a00243e58cff1d4239c475d855b1de2165c596455b891e156a750cac509e2209440d88170caa26f440e848f0fbd39c673880089d3f09ec2e286929d231fc441f8e73930e263483b4d15a1ae42ba67fc00919fe376c6ec8eee99ff2ae45078ecb1ce21c140288681114222dc73a8cff1a2939c62788e71091e2b1434088a1116e19544414e718d0222844388847137a1fe272bd0991141390e0908cde9c7b1b1c5444e318c4e32562cb82ba82af123c64a81569b3f07646cf4a078ce6281c3364e1f8976267c61f4e138c163b2a703c2830f6132562e28c949bbb12fc5734dd98b6e387a6e6c003000a08026e4c3eb085d367e2e1866c9b1f13346cf40a580020292698c43d218d15560008d8e8aa7154c2aa49579a62255a34fc69f14a937062c982ba99370e3464d4daf8b3238c26a5c1fb1a952dbe1638b6e8f0338343c046bd8d7a384c5098dbe85ff23cc17f47a78f4e005a69dc09f1a7536ae13090f89b3f1aec74f4ccb93c2)))) (q (q (ReplayFast.packedGroup 6 0x11e280bc941202e294c3428889112231363f48fa301b23dd2529c8b320fa2c7c28f494190d222bc45e88bb0fe221ec06c841b1ee90746018847f090210f48178557097e135c26c871f128223cc024837503a125067f48f2f14a6405c84f8d230ae2250462650178d0a2182626cc4d05de3f527f4d0bf106d3136459907d163e1482529cf2f117221a445e883f10f60bbc2cb878883a3120423f800d1a7a11e4032801b01960aac0e88d2714a61dbc0a38c4c9b8f10f44f7826f1a3a371c76b8fe89b8f11d41a88dc712f93fa61378d1d087a27bc0fb848108fe003423c806300423f9c1e3835511e6001c09681011bce0ab434584ab0ec13f9e25a841109ae10ca7d9cfb311813f9643589d510d93f8645988c710fe1fd466288109fbf1cd445788bd117621ec40689810f5e306a7ecc88d1faa223a68ec1f7060634727eace7f12dd1e2645c88bb0f1225ba7d9c8c3101e17ac5134253849a094c3fd4fa58d0e205a7cbc6a707e623ca687cfc910592d8e126822c8097012c2a0853f0cf2343c48f8031090211fc0038f8509ae136438f876d11e61bac5b18cb30d16065c2b54f85813e10f44858a970a1611cc1ed80350026013a7bdc1110ad53dd628f86e714813d3e04f843d0902018418180350552320605a804e85ff31fc7d48c7f14823ef2025c7cb006210f433e81ff03fa27bc687891f1e9e120423f804b05fe143407688f11dae3dd437584d919013dd627885b9097e1c7c252891705d231fc7ba87b921ee1dec45888c3132e21f217fc47f087a155c26b82ff16c61a2c5958eb106d612f41a28d3c9eeb31fc3da87b90db21dec5ca90751eb63dd47bbc9971f2e21f27bac8c3105a204c6b888c69eb721ac400886d024a27522dcc5b90d4e0f2c4794f4f806210f433e81ff13de343c2df848108fe012c47889830aae14340768dcf0dd632061668c809b9f158c353835f11e5260e26c871f0dd604442b2491f806210f46e781f1156e0a2c33e8cc70f4e001c80b809f13060df428687970042304c0c38cb319120b141e7891f0bc5373e6e78eee9e4b068c08f4f1f9a12001a77cc1a5023d3b760dc816e9d27069c1734e8f834e247a738c50b0f2d39868258e569b9f373c76549a78a7a269c4f584ba9b9f15dc29e85fb11e63d3c3534c9d9e923c8a5afc34305fa30e24c9c9930d592936362841e898b1b142e186e2806313140188b9b14992a16050896c949b131477748fd9ee22752387c3d511f9131626287ca8aef15dc38744c58d0213124f5c09717cd1c3e47d8c9c8aef17f47ec44c580621d2c3ed442782263982018c7cd1ce227ac018432190da41f419041ed921605767ed80068063109c0188e7102ba432c81f870f0bde3cbc27c86ab0f6e27343408871117e07b4465415d806215dc738815d059230ac26284271c3513162bb8e7102ba0b24615842709d600c40f88267155a086408480f301e21c7c6a08c93055a1c6c67683e505d21e5c257805107d610441ba846b0ece18cc48887b51e5e31fc71784c51ca515de01885771d11262e10b82ac8e1f1b245264577884e00c40ae8e7103e20b242bb898b0e1e2d7c04b8f9519de324c1748e451b9e00c4213870f02ba39c40f8857713160b245af80971f2a33bc64982e91c8a04640d28ced094a12fc04e854d06a20d542758267183a0c0c02880210822104c5424e4590c2222c448888f14ee2012542ca850d0a38ba6e5cf2f0d592bd645788b5116629dc4054a8588d218cc3bb851b1f1d1c3e21380310aee15340ae8e71059207c413d8e610436043c38f83a51fb637d42788ab9091e2a146498f2f05d21acc3da863320b21a146e588908aef057473881f115ea05747388427006215dc3878e1b9d1e373e3428cf5917222f440685991d2531fe79786b296bf07c41d282ad002a00446778f788e1f07c413389ef183a110c853457782ba0b240f88e61021e1c7c2bb83a519da0fbc1f2809d11f612d43878006959b07c42a58189159a386c31b8021013a0ab481d8c8893d700c45af4983813e19dc4f589830979109e7388031084e2d7e6ed8e88965b0c1402e870495eb111433e4acd8c72061c70d44278062057473884270cee15242a587a71d112b1e6778119034632ca526ce9f0fb62bd44f6c67f11711e9e16487a72092001a3d3c71f19da18043d3442782ba39c401884271d12062400081f10592324c61582ad012e237c7ca8f1b2041109e0ae84271ce1260e1e78c88923f18744c1891e8e1f2b34289442783e219f46638dce876f181c5164239802608e213ac5650ace0fbc7bc823980221862018c15d1ce2343c0f88031047216dc13a870f084e27b433b853f0a8231c404f83b717ae182408a855f058a31ec7928c04876f07c41db809f15920e94109803493db07c451e89ed000a043449d80131e0e0b1c04b8d41134a060c186801d07b63a024f6ca3d13da15da51ec011022a24ea2bbcc89002e025c1d244278e1e39c401882390b6e057464389fb002a27b433b853f092215dc1b28427022631fc56383b7000d27ee0f88c891916086c08a8df5074927b630389ec8e1f39c4018823904ea16dc0ae827d1e2a321c30389fb111a2224430888f106e13f43da86d90e1e15ac089848f1ee221cc1bc892093f708e40ae8e71006209d468781f1091e28f44fd8681116d27ee27c8b2d13f6) (ReplayFast.packedGroup 6 0x11fc71d4e7193222a9271dc68121f90c7600585b708fe0c7487e4a5990a629644334d938b6e11fc8724d33995a012c4c58ddb0062170c240827b08fe00345048e88995b262c0188061001214342858b1d88e6128a4c5ceef163a012a030c06108fe00c23d8c1f11f2a025c1ce45558a8234221ced037055907466388f1e80c3012c5b48cad073a00c40e880610aaa10f40f8867d19b21ec469984f117f61ed43dc86d90ef613d44c5873a9a6700c421e902f0aaa07c433e8b690aae157c67d854d01ee04045058d410d1e1a441f883e91a2f19d433581b903c933ee1aa83511a5d1cee39d887a8f63336429f854119f613c45fd87b50f721b643bd87b110d620cc42f88010b363d6a3d8c7b1131712844c5888d111e201468b8836894322c4405859b0941262e263898b0a3a036483e87f31a2e1f8267dc5411a6631c23d8c0070f6213c46994cd9918a21c440a88831d562324423859b13320bbc73f4cad8062012c5b48b071d11262e3fe8cad0fb91ec643c8fef106a32b43f3473b90fa42744018cd91069155621e81f10cfa1204133855519f603dc003853f1f3633bc6fa898a80c3012c5b481d10e7601843d88d93111a38ec4304d9383a2421c3ff82ef0d0620a43fd881d1a7e20ac092859b0d5a263c4af406180962da40188cdd006210f476886830cfe209c29f8541000e364c04f806113ce12f271dc88f100a20dc439881f0b3635c268bc59b16451ec64628871102a220c2cd87b08e77012c3e58031160e345c39d8ed09b27143428581f700423d3c003473b8d061cea68bc6b71cc10746018847f0096170c68b81d11d1134be21e8d3d09792e3e0fe8b8e9a2f1adc6c94c9784de347476b4c538cfe1fc2610c6b7192d0746018847f03a12fee6108fa90d5d0746018804b0b8612046ec81d1001a43ac58ecdd91d952c1e21e853d0ab617cc76f8bfb1f8e3b5c25e4a398242264a48fc8470fff1a0c40b47878cce05ba0e8c43d03ee09bc66e8d1d0a7e1504003809f00c2190c01a83050f2e30142858fd68097247c0e88787073a012c00484f114721ed43dd87290db638ec69786271a2e1ffc3428c528f0f247c0e88031009600242788a390f6a1ca471d847f0096247c1ce800909e2074451c87bb0db634bc3c3824b0c4e1ed43948eb91c3600c43db89cd160e142c21e84710d1e3b1c86288e70bd22c743408f32963b2adc29e8b1d1d41239e84586570836239c45b4d2f916221ac7c1880f1b861fca3c3c39d0062012c0e8891f001213c451c87b50e521edc4e68b0721763ae470d87b90ef61b643138d2f00fe39c42388ea11e661a043c34ea18a7a2a2c7fd4e718d163b1a697ce1b0d261b240158a53172a3a8420d851f183603643ee4b07828a2c1c83486271a5d38ee841885a9a2f3cdc4458f7119c5314e434883f140a20323ffc8490ffe215466c8830960f223479b8c52923f00c423f891e845b08b45828f8094733d445108f430d65247e48f803103a212040068e8918323b2a48fc7d10096002427881d1073a247c51c8685111a3cdc43088910fd23e8c31386b301b21e8251cc8b9014222f468b87f0923f00342df891f18322c1c71d8e71158628e43dc877b14a539c643087e904aa20da60cc5bf04f6282251ccac30f6e2734797800d028a38ec83490550496165c60c8a3913a938ee7568ac294a7294c4364d1790d221ec7a980d908361e82626c6850fe1247e2df8740873b120401841d1806211fc1ce81d1009600242788031090211cc6268e89123e07bc13390b8989b00c41ce81d1087a345476541d1806211fc1ce81d10062012c004850d0a1613c42408473123e128e251871a923f422448f8b07928a222248fc145123e2234626888e923f3cbc70d8fbf0f6e1eec4e686db123e1cdc3448c1b0ff5247e4258c1b0ffd0e76018847f04de00c402580090a1a142c2408473001a0e742df8eef12b2128e3278704873b00840988d17048d0746018847f009600c421e81d1073a42bc777439d8062012c004850d0a1609bc2399027048a091c33c81f903f60c2c0de81c51c62001a0e8c0090a1610f486b853d0bf61d0451a82e100fe07e4251856911fe068c5bf404b806210f448f804b090211fc74481d1073a3b2c0f885110cfa31c469984f11b0a1ed43db87b90db227343bd8e1b1dce38947ad8b951c363b9c7128b071c76371c06c888d111e3e8c7ba4e1ba1ee230c40785a310f9371e5838ee7098e3dda699c031087a41742ab4bc585de264a3d8c8c9105e231440a8d71108d0e7602580311d12074424086c90f62092c1ce84f114873ab46c2439d80961b24018891f08fe3a243d8827b03a212042ab855f14fa290c0009013073a32ca521c5570b7e10f452189e7097a025c00b83f107da15ac2b181071e15290e5e28c7100ca19f400d80cb148507460fb80310902012c364891f087a337429f8541000e027c030803502c230741338f85016e013a0b0c26f0f6101de25e8d33096d012e48f804b00ee386c018847f214212040e884f105fe1ee43bd901680ef247c0258031087a40bc23f90a1090213ac0fb8dc70e6a058403b8fa109e211cc4a08fe113aa0484738824880ef00c421e8f2f21421a1403b416183ee391436e82e905923e6c6fa82a880ef1cd443488af117a20343f8887b01b2097c20d8c1b02c21e741ba86f100ee)) (q (ReplayFast.packedGroup 6 0xf6c5eb855687a314f40a142e18d72197435241d183a20a2c5c789a703fe2e120e8c443088a12bc25680071266304c5234143806201f428381f713de2e5c66384af147501f6018838900fa3a22070ca3111d6158a03ec1d100620b841c4807d099612347658277217627ea03ec03105c20e2403e82fd05f6123407088fb217a3b2a070c90b0aaa43d425a407d921600c417086c715120744275838900fa0384638814281c300c4485848d00d2038433d88fb07a237d47658277136d050e48585550cfa12dc25a8ca5028607c404e8097054a15dc00b80070efa23ba2bbc01507ca23fa03ec90b03ee09ac52e807d1de20534221800701f238620e8c03107123a2401882e1124625fc1ea857703a219ec64b8da092ff32f44858f2713d612e2491c5770a7a133c7898be703023c6c79184ab0ef110b608a8f7888433c4c6e942e180620e24744897f00620b84789842d15560c34210867711f6042c74c442180620b84265892312fe10b4555830d003e25cc1c48420955700c41708f13099607dc5558677088612a447d817d02160ab41148ba4955710b4174803105c2132c1c489230aaa2c741338f1513f510b601882e11e260e248098fcd08431554003853f07fb39b433e42e180620e24491897f05c219dc21682e911f60ff41868e99021a2c721fec0310712242c17488fb08860e5433d867709d61e5c1fe809709660a5c7948421002e042c5558b1d9e5e1ab4583c7b50db23c0430cc6831e050ff6485838909723b7c1fe83c70c3200440be810b055a2e947bc8e928c33005c30c85630ad22fd407980b1055910b61708443072a19ec485892309d625fc018838900fa001c1e88097096610b4153817d0306005c01084211e5110b62218677085a0b9c0f58e93002a2e92216c67b0cee3ba47d38cd887a312e45eb82af1dbe060c079802118fa0f1c30c407d88860e5433d890b006201f404b84b311f20f447948421002e0dac0be810b054e069c63e43d18cf63ce47b68271185d01f633d890b006212e415788fb030603cc07c80211a36196477883fd00ce01f45fa42e18aaa329425b8097096a242c4bf8031000e14fc1e883cb1fb610b451882e117e929762aa8f0b13dd248e01883890a7a248c2678f1317ce406c7918f1b0aaa0f5c8098006924700c40e88389124623ea51dc7971c59074665e890b03a128c62b381a50ac525fe018838912fe3a224c5cf2f083925fe01883890c161c644bf898b05d23cea4c5c09d202601a406885331f5612dc7fe8edf079619ec1f28007055e03cc63e497f80620e244178923000e11140ff828a92473dbc76541559142231444187f9102a055442348fd905e02748098e2c905f006c00e8e408f1302747d584b71ffa3b7c33b90f08e331234018460b813a006c0fb83051a360abc5eb9013055201647898fdb1c6a001c49180f91ffa337c2abc01305cd0e2635c84cd12ea395c68982cd11e60fac48d85391f560b8624680e682cf224c341881e80b700746164031806211fc025805b0c163a24025805b0c1633e4765405b8096016c74481671ddd016e02d82e100620024278804b0e960e242ab8481001a306438c8f2f111a22244498f4110991c66767868914b90e26025874b0062016c004850d0a162c7476542e1806211fc0258aeb05c23a2218ec82f0cfe209a170c05b009600c417084c51b2616dc87442e18062012c02d800915d610f429e867d1d9612040fa8ab704ee142c238800707ae2a2c170835f0ac224f4110897f019101fe00980110c39016e018847f0f123a24018804b00b60c743c4838900fe13c42ab86c509021434285843d0aaa16dc67c869308e6020c0038ed70a7e0bec0ed8b2b165219cc1af81bf206228c43bc408383fe027c0108035073a02d404145579c363efc3da87b70f721b644e6877b172a3b9c7128dc7111a23f4447407f809601fc3c4805b07123a2401886c50902155c21e85b70d26262c19482fd05f642b401084ef0e32407203fc7890062016c2ab855f07120c74025843d1d1215544f3807f0a7e001c04f9013097a0bec1f1818d058232ca03fc43d0aaa19f40f881170aca01fc47f49e787e218621c4c03108fe1e24744803100b61e2421e8555160e15dc14581ff07121434285804b16be00c402d8789087a15545838577051607fc1c4850d0a16012c1608021030e001c15583d7094a269a1c4c031087a0e242ab4789806211fc02d80310096120418e813105fa10f43a58aeb205e019417d878906ea2d4a3c4c04b0c160c7470d813105d22bac7ec804b0c160c7470d813105d21d2c5758f2f0d0a1e2218ec04b00620c744f38a3b1d11325e17e8b5f85f600824f3c03100960c74765498b806210f42aa855f2026190c03289e708f212f4003809719f60d14277869f87e2158a321c01d00360274003818b031a0f8c3bc438989de025c5c284bc863b09fc35d87070586344c240871f1aea07745af405b80960be402d813104d600c4321843d13de31c474441318d761a7c689405b8062012c135814d00c60be432181f700b610f464b8d1d19d2008400383d1071212f425a80971b1e13bc1f483ed07e2104454584eb0d8a078c2e1867480c30764098816e8097018400484f1009600c44c58ddb195a34cc7448d9309020c74458886b101e1fcc42b8e9b11890c7618e824b218a) (q (ReplayFast.packedGroup 6 0x12dc0a5c34d013a04ae2c48cbf0b0903961c8892f000d01f6004853b0b4e01f421e8cdd0aaa19f40ff80071bf616242c28d2f188604cc20483d70c8d01f600485a70a761c2c36490130d2601f400e801f0e421ec40958387091e039438a892f027603c431f8275050904ae00485a70d2612443a8827d1c0e2bb453e862a80fb00242d3870b0d921a4c809853b0e8a123c095807d050a07c433e844302ae40440a583650d3d055e2d3853b20e209d20a5d01106ca17f446d900a80fb404c2d3853b00fa31a400d88fd0c8d04ae38586c90012404c3a285a70a763a7c095855f14fa055c4f385650ac6041c0a54157a02628fc003838506b62a2a095d0130012169c29d81570e720274010812b0266155425a85890efb0d340034157a02623f465e802102ae001a3a2c0090b4e1a4c29d849104fa381c5768719000a110c595867d06be1df238cc53b07221d1449c470b8012169c29d8719003a007c39087b10e160e1c6db840311d61e246be890b06ca03944798a5091d714ec4c1812f1c4d1c2e00f853b0e161e243a847b1881210142c2478989ae1c7c4798fcd13de18aa3a8c90b096a110c85986588e43161c20685888e3300242d3853b0e321e243908f5d0ea11c862d3853b0e421c7c5188fcd06b63c72390c739012e1bac2b187210d4d1d4673085fb026e1d4434e87a91e9217923c4c53b13061d4439c809d012e0084375812b0ac6155465247518bf62dfc2b1872186ca23ca38cc0090b4e14ec38c87890ea23d7439047898012169c29d84d70e3e3f344f7867d14621df61b58eaf18851d4629d890b0e72025c37585650ac6373c7578745a166162239cc4b913f20f8487847218bf604dc5cc85628e3300242d3870b8a7631744c1890b000e3f6c3088dce8e07192c010465da13a21f2325c26f1a39186600a84cb1ba50026018847d0011182e6fa82ac8c13314c3fc40098062122c004426d982609b418645778b3226122abc8c5119621c440a88471192262c4c78dae8a6f0f2c1f94525824a264a291c39d19662f3a095c01b003e23ec083812a88ef32041ce442d90c620cc4c387e482af07f45dd8a2a81cf08e474940e582960e0a053c1ff0e0500260188009014e24b40ab87390f81029e01880090d86029c07381f1150e0af413b821b01ca0be467c848d001a37d41568cef0b8610b2072c2bd11ba0cf40728df481cf00240738030866f2e9c45d41e18d8607847898539066e1a4a216c6c304fe14da214c1f1134a0a9c04b809f19de3e521e8c7210fa50c3e61782ae832b07940ca819f054d0b860d2811c83b33c4c7ed415d80a61f92071c2ff1fa612da06dc4290a5e3ff2053c0310012029c2708e88814f00c400486c30b6e038c05385070a12057438c802103b20b8460981b7037a036c33686091a810b8617080971bea1854693801708521c2c06d42e183e226941578c890366036a136c1b70ce5074e0028b2a82bb002401880e3091a003460c80e682871e4c3b140e789c23b2a053c0e3001216dc01884e10d86050c053801f084a0c34809815d091a039c26584cf1e2610b4788415d884a16dc361848d01ce133c789861503be29d2073c539017e039c25b80b114bd029e01880090286029c07181d3091a09b4010815d0996133c789897308590576361890b05c21ec4086811502b90bfe485818302f20572170cc89058e10a4619426d891a07662db86c31e21074e01880a70b6e1b0c246800d0042076406d81d3099e025c4fc41d383b216dc30a80171b3e044465f816a814f1b0c2ad85f31dbe407c3b6836b0852123405341438b6e00c427086c3003a006c0a187890c96133c29786150cd5050e2ad882f11fa3b7c3b68e8081c700242db803109c21b0c246816121a21a4c87480e30a0e142429180210606074c52e814313ba020a0e9c47718c1050e0fb89ef14ba14fc04f8557152d038e01880090d86058424685b709c2182c071801f084a37c420480a70996133c78986150cea06744ff893b06960daa071c03100121384305848d0e8a01f68098a5d00ce3182004c03100fa24b400481570a0e14243e08751173600c449681570f8209dc36380090a12141c278874b091a003485d8c1901c63a8c340903281c714f40a181d304da06dc745834301c62f9a136c53d067a0cec07181b903662f9c2f041d3861e192454d833a828714f449e82cf079e17f46b0407d806201f4283850902861b1c136852509963c4c01081d3206109b601881430d8e344c03e88d51a5a3b2a0e8c6c705f209ac29583411de206d401041438062050c291807c82870744744807d09e209b40a180310d721a94164848d05c21ed417f42e193b21b643448f0284db01f427881d1028600c417087db141a25446c287b50c66261c2468c5282870744018807d0a12141c278814304da00843cb87db1f7e18643da8de50db2386c735426d828601f40e880310d721a94350848d11e60f9454b8ab3059213c40fb80310a12141c2bb84bb052e092413681211c3638cc5d389d51f39050e0fb803100fa141c6638797028627942a58ea685c31ae473041d180620b8403e850909e21c641e881d11dd518667df87b50db218621e8c719006201f428485070cba15dc52e83d1152e434476f8cca87a300c403e82e107a213c45838fbe8cbb00c4294807c8aef11dc3cb8c608aaf) (ReplayFast.packedGroup 6 0x404c00485ad05ce1b1407181fd0f16008404e82a9083e1a4c14083331abd038e3628b69202600242d680e3000e110c0a5855f0c8604ac010838503b618f450342e796d2404c00485ad00ca00140fe878b0ec2008431a809d17ae0aa415780f301f216241c882e7002602e44fc42e785ce337c17f827d00d2243a17fc48f141501965b49013001216b407180070886052c032834d031612f431e80970b0e13bc0da83f107d219ba0a5c4b5096e02743be812a81c7404c4ec8a69000e025c47d837a80cb2da42af80090b5a16242c280070c7a32fc221818d013a3dfc53e82aa809b0024026829d20260dc4071843d029600741c7847909023374032414b8012038c21e857f02950afe45988c70d3e22ea0a5c009009a0a74071901306e20afc17f843d1a3e0dcc0a584b685ff10f4809800913b2387c25a8cbd0ba2414215fc43d053a404c2d38555029637ec25b82bf1391038e004804d053a404c1b880e305fe0e0c7444581853a3a22255c3871af90ea61c588d68707007c2af85a70e420e0c4f385650ac603c41f6818d1fa10e0e31f8a2b0d9e0e2c00343719786002217fc2ff0012013414e901301c6157c4f38e890b4e15942b189c9068a0fb447880070582298a17fc0e30012013414e82bf1c3e276215fc29d13b217f45f38da1012e312c33d85d709790a76098811b8d761b92071c04d121605e4071829d000e046c03e8e88831f1c8452882c107e6100c1ff858482370a7448580090b4e1c843d890b314a21d442b383650581038e026807d1216002408d867b0886063c00382ff0c260dc42d989c90ec2160c32381b915aa06fc07182a709660af416082bf0752047c13f816e86e3013403e818f05fe184c08d8443121610c41c8865a85ff002408d84431216063c026807d02ae3b2a0c7c11b009a01f4485800911fa269c47c411b809a242c00484b5096e02740c78021023623c4660411b85fe01f47ed834d057e27244d982a70b4e046c3098e4a831f01344858cbd1ba60afc51f800680fb1aec689404d801201f4026843d06e2063c8098e1f1a3e2f0c2558a73070515fe0fe8e2289570024026843d031e404c5e1807d1a3e0dc470f89d9070734241b9c55f000e37ec1ab83e309de312c647818c831f00240268371087a01f426b88f3031e0e3c23c847f13ba2f0c1b9418f89ae0e0c2a1818e87071c7c26b843d12fe27bc51a897303fa23c40a58dfb195212ac4e44371887a242c25b8bc3029719f44f781fd1bf634f2026c009009a19e42a28547000e027c809890b17ae1c7a026c14b003e007403e8009009a16cc1c3871508060dc42bf90130706001449787571af90e0e47d8d1f070515fe1b8807d0f1110a6459889d10da3ef4421882b1a321fd21b8c14b0012007c00e804d0b661c54201838700fa242c14e8007125e35f41b883ef1dde33b474443eb907e21a47178253132901360a5807d009a3a241b9c009003e007426b871f06e63f3433e81fd03fe23c47f8838b11de3f9a026c14b00fa0a740268e88853b007c00e844311de12d2026c009029627ac485807d11e2001c1b7804d1bbe10147cb84b9053a0b246158428853b0fac2da858105390fae3908121025e294409d869b0d26092c50e8a3b16ca2d3c3438e2f132a20fa026c90b000e01f4004892f009a0b24214404d8296242c00488f1000e0134497807d07d615fc20484b9053b0a7434586a4853b0b2c14e8ce087d7052c4858009000e01342c68a5111e60f1c20883eb1c9d0136004890b0296001c497800f00fa27ac00e87210f6216144bb812114a212e430f806d05920b3402680eb1686092c51dc6dd1f4227ec5e28fa493f738bc7ef49eb921618fc65e9050829701f40a58e8893b323f46188020939316242c281c30c8d26ce2da81330b11196e00488f1000e0dbc33e87450c8e038c17f8ad5012e12cc15383f30cb5269e515857d8c8200820a5c009029609d62a1817909ae063e4b98bc282f300244858bc28297063c004814b0e3e3f344f7867d11e205e42d981c7870a310a0bcc14b00121c7c7e6867d11e207f426b807d11e627bc1b98275095616042be834d031605e40e381a10d161a8a255c71f1f9a25fc1ab84ab122e262e3238c0a84eb052c4bf80090e3e3f3433e88f100fa063c4f784d711e610a4621837504ea2464447c8910c46223a48ccebb0c461a1445d427584ea236e40d870b8d0e21a213ac7d1214a1c2c7f4414b831e01f4004890b123209d42d9814b0cf6110c00387610c8e0bfc56a82a70596324c08f47618b0e04e407c8fbb004109d600489191216063c03e843104ea19ec221839106de001c3a2864701c60bfc56a84b31f2e324c77c47458b1a3d7c07c8fba84eb00243b0868b0295063e00488db04ea00242da818f0e3e3f3433e897f11e20e143a285890266062a4bfc4d711e61c7c26c88df030232720c7c0090b6a01f448589190296110c003812f0b0e191c00d818f1ddd08f6385823c925b221444488370e1713e4385414b8cfa12d425b814b11e1246648c867b1c4218041e786a71f8212e248cc67d201a2464491c6030d4d23ae1378a8084eb002413a88db8a862f0c4b984d7121509d6004807d04ea1e2638f8fcd0cfa07c477747458e3e0d342558585122e191a385c6531ac91a7e4e4887e8c57237c4d942758b6a242c0728443096a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7423e8007013e404c4858ac705f2133c543848d009e42da05fc00900b6150c33b80bf00cb01945e140bf809a0e24004805b0a76151c2a28677003a007c003809f2026242c25e830d0812101405f85b50af635b472d40bf8b1608dc298869280b70134004805b01b616b4361863b084a1ec4339866b03423c4c29c84b9091a078405f40db8012013402d80db07120cac002837b087a039c0bc85a71f62184c0ab82e905f212340be816703162a1c07981091a81062e2f7814b0316188c19b418b8b1e1ab43da87850e52153c4138899107e19143f8414b829620b20bec1fd09963c4c25482c10479055e0be81670582055a0becfcd1e2505e636381fd000a0024390869301e203e4245865906de184c0bc8323065206a41568f13012e059c00b41798e4203c43d88d671e26063a0b3c3c70741039e004804d0712041c073415783fa0a9c154817d012e12cc1d0801681cf0cac00280010012013402d80db003e00741c48721027603c41868a511d12055c073856482971a1c45e40e593de04fa06dc38f07aa18fc83688fb1e2612d202dc04d0012016c2d686c302f2052c000800503fa1e2c010809d00ee10f4349848b091a036c07283910b1225dc07c82ad055e0c8c06182850a72132c644414b809a002402d85ad02f223ec032800703b2052c0ea818b069a059a0eac6c30b5a0754297875282cf002402d85ad11f601340bc8065029612fc23e83891efe1614095861f013a19f40fb848d0a6601a406882e90d5a08940b341798b5a18d459d81450842076421e8178828b06042fc85e080b7002402d81450099016e1bd8009009a10f4195800500b605e44e4437b88f20cae0268389064b23ec1fe405b8012013402d81458b4e0e24744405b809a0e2402d81451d12002421e80050002122c38c417989160e420a2c47900b723ec00481450b4e01341c486190842016c0bc890b209200841148c3082f315f400383d7152905160268389001223ec30c8421028a09d480989d9000e17fc1eb80210c822a520a2c8fb00b720bc7e2404d8012016c5b4804d0cee151c2a18bc3013e242c03284bd0abe007c1e384d880cb027c032890a809b002402d85ad009a0514000800503fa1e2c0bc801d0c761b5c39087150b0a04bc09d80f101f2377c007830d00da2a1c362867306560ca419282ad1e7a12420bcc1790012016c2d6814503fa00145b4804d04ea0bf404e837b087a18ac32183911d120edc39c810d09de02dc53c464383fa16b42c480f101f20ab4163893b1d1118ae02d8b691d95129e0098a7a82f3051402d8b69159a3b2a0a2c00900b616b447d81450c761ec42c284bd07163a920a2c05b16d2013400485ad04ea0bf4182809d028a3dfc1bd8d5d097a07fc003834d0b0a310c2c481670a3216b43a7856302b6198c349414596d200242d6814511f633fa0a2c00904ea0bf40a2405b8012016c00f81790cee15142a38543000e027c48584bd07c6129c2af84d989de063405c8cb2894f016c0bc86770012151c2a28007013e12f420284090a76242c1f185430cf2007c00e804d0e3e23cc6598a65032e295418681c107d716d42bd8d6d1ddd07062c5823704323bba0bcc05b001205e40e083eb020e002439080f1150e3b2a1c7c3d5071d11e60fe8e23001110a631182e687d707040bc805b003e00740268009061a04ec0838720871f18fc49941c182f207f433e81c100fa12a41b841c1809a05e400481fd0cfa070451a805b003e0074174830d02761c842da85a70b660e3c48c8e44871f39147d0868513f50e0e204840512f10dc60fe84d70e3e23cc11ec17d055905e6026805b11f6038c33e8feb000d016e004805b0cee150c1b88179013e0196832897280b70194004805b020f169c744405b809a016c0fe800500ca002413a82fd06f610f408383331392161c1c883a701e21d3c7444107801209d404e82fd00361e5c0fe82e903120ab462081071d0208a42f241078d920024349824b087a0f3c64481071aae187c1c18375211224b47678945047a1ffa1c1c58902421ab43da87290456247a083c693000a000438c848f050a24bc0978107076605aa1bdcf7f1859016e0268c9711f60194004805b0b4e3ed202dc065009a002413a8145139223ec04e8f7f00b612f41a688f0828b02744178007088a051213ac12b0c9e24dc2c341459efe12dc25e8a7d07c60f5c2778007016e07fc1ce8d3a80cb002413a804d0012038c032800503fa388c51a81c1066605142d983911ebe163404e80f9055a23cc26b84b906e71a2c48d4145809a002403281fd1c46070419985870c9e0bf404e81448667071432341458012013403281fd146a001471181c113920e443cb82e9024204bc07c82ad059223cc26b873909720efc1f5848f028a10a431185eb05cf17343ca86ac838307f46bc84a703121a9c156809711bd019607188f901c6019433e89ef054212dc25e84d905ce001c1a6898b038a07042c642e78c56001a071c4452059019600384430cfa052c15084d9097a18ac1a689c8809b002402685ad16d2404c173843d17861b5c2bf80e300c90b9e0268b69202600242d68bc305ce007400f863b0e421c542c2838b07fe001c0fe812f01f22944157809706661b1433983310d250cce2d68195142e185474442ff9caa22dc4508871108e334423342e796d2) (ReplayFast.packedGroup 6 0x82202c405097912c645e88af0fe2203474e87ad10d11016202834d00ed01ce06c825500e512be8078be11b2112a61c28356894b14f45184479886e12dc5c18c0888ef225c6e088ae88e704842ba447184ca090a200c401118110860ee8a70881f077c08781708803227443f8dc111750ff6007808482171504085856487d71bac00b86a7034615921e3c99f187e41ec55f423997ba1a9204dc09b00ed038629d87b113ea158c11c80e0864b0c942c543a190be20d45f98802871f20f45018866871314ec1b085551f890dee21b84d308c10dce33e8e231bc50dc601e8bc286df07c453c82c5032e0ab219fc59d12c10cce1a68aae86571e44648432987221612192c5450721076e46581db10dd0c8e5488bc285f707e471142bf826a379a14ecab5000d0a6e12c87dc850310dc5d44275804232fc76e426d8cfe22620f0c00d1831076e3fb8845116a227c42d81d98d8234920eac489050907465d685e303832eb428185e6835309ec812418b90d61f94431885f100204244194183886e134c82686a517b63164230417d95961fba0b3c361165504261bc812504ae014c6018d5281d7190463940e5872204aa06dc13504de335451440a78f620d3409540838c82179a02dcfe110d9013e82080ea809b0024026805b0a8a151c2a1804f013a033c083404f8012013c2d68083149a05f4041804f16d200242d6805b0a86151c2a28679009a029c2858bc300420c0c70040a78a262ae4003840b0802103c04f8c050b16039c2af813503ca3044114866e8107002402785ad00b6151c33b804d014e036c36284c50c5e1a4c1408bc301ca142c239808281cb144c55c8491027e16ba06dc0a7009e00242d6805b0a86151c33c804d1786027c0c1801f0c7a2ae4238858b0c9e0422053c009009e16b402686c3014e039446a40a78012013402785ad0a4e1b0c283826d01b6008405381b30ea5036e0048bc300b5013e004805b0a86151c2a2867902ce013c17c826b1a0e001c04f80e6809f059c004805b0a760134027850b00420bec2c0404f8012013c2da818b02ce016c29d85430a8e15140268ab9000e2b1c5438ecb0e0e0b0c5328cb2809f002402d85430a8e1514026804f0a1611c406d404f8316059c004805b0a86151c2a28679009a144c55c80070816103c04f8c050b16039c09f827f0dca308c193855f009d062e0b3800900b614ec2a386790cee013428285070d8e0744372848d00d62f0c04f8ac7004200d4543847682cf059c0c5805b001214ec1f58bc2831700240b3805b02fa2f0c04f85430a8e19e40c1839d0012016c29d8bc31d120b2447982cb03160dcc54b418f8e522d8a0c5c71f14f9060e18680e682fb0134283800900b619e45e1809f00420e74004805b0a763a2435c84cd11e605e648d8a9682cf01340b38179081611c4289417982ce002402d853b0a86151c2a28679009a036c00f840f000e162c04f8c0501ce0c3409a8237158e1a4c364869d0381059e004805b0a86151c2a2804d0a0a141c245839101b7036c32783330b15036e06d80210b16001c084c1bb014d036e75481bf014e001a02dc00900b6036c2d68b690c5e3b2a083c01b0211039631e81db0ea6296c296903081b7013406d8009019e027402d829d11ba3b2a06dc04d0012041c06d8443088a10f40728007071e144a072c4af087a110c33d80090a0e05f447d40db80b6041c575804d0012036c0bc85a702ce03941c7802081cb0024026805b020e2bac06d81790b4e059c0108aeb0b4e059c2da80e51f7105e6071812b02f2144a06dc00915d6141c06d85a702ce008206dc50704ea269c28380db1d81041e02d804d0012041c14e807d05f20bec25280211d520dc42058c0b01c5041e0048107009a0024071802104ea01940c1867b1f59060e004857f0012013407182750042019405380bf0256016c0038157069a1b1c0c1852b067d060e02d82c1099612ec14d867c80b70134004805b0b5a2da40718183000a07f43c580210a1a02740678a6b055e03e42c483911d9632241db8e888307016c5b4832481c7102c207858480b70134004805b01c6060c00281fd1c4628d4257817d0036033c52386470ec22fac3a2418381c623e4004818301c6016c02684f113de062c00d85090a1a0274067800703aa191c0d48c0b0b4e16cc1ba834d031e2e1a0eac97f0f5506a60c189ef009a016c0c5850d0a1200240718007003613c432389c90b0e0dd41c2834d027e2e1c4c1818f89ae23cc5fc81731ec21f4c3da87b30e9a18cc3c9818f181a0afa0c7c467113d062e004804d01c619f40c58007004206a42898dfb1936323c0ea891705561c7c0c788f283ab002407184a5096216e41ab83ef139d06a635c84cd12ea23cc27d818f879612ea0c5c00702ae04ac35c84cd069a25d427d84ba8307016c026800907fa19ec221843d095e0c940be801b019e0abc52380f90c8e2fb20bec02103060abc13a81c50b660e445694179871a3c720b3cc310c82061c2f384b107ae3a3c29141578a2637ec095410991e2039e78c82ae81b719040c385e7014e2e1205fc1b9036a161a032c1bb037e161a02dc04d0012007c7dc840b081e16142da805b0cfa27bc678405b803e007433d88fb095e04ec664404f831a32ca026c04d0012016c2a1853b0a8e151433c8677017e1b1c37280650712)) (q (ReplayFast.packedGroup 6 0x1f341fecead09f9081e1a0847b090e16b425f8063040e00142a284390eb60d14230820f0cf9081e25f82070cee151c08c801506da3adc23042079602336c078819d034a285c3ad41e58682121c23d80630b5a07943478207042e082c0d18a8f0a4e336c0028b00840f0d0403181e50d1e2a445e185ad097e0d040f2868f00c62a44103820d08a219f2109c83b0fda2194036825507f904f63fc8871108e095409e4207843a382433d81f308c22dd43ad41e585620d04243807300c616b431786930426081c108841703ca31242818005068a1d6a0f2c1e5002a40d421544178b5a1a4c12583410c5e01cc25f83b700c611846048ba3219611ec2448417098601b41fe44178ff221c442388a11ae60fea0f2cd1707ce10ac65180bf03c90ff644a87ed10ca2a8420b80d914650d0625f8341076f1adc6df43878ff221c442388ad01b213dc4da8cd686d7226434288848683018c74442ff855a0a9c0638c1281bb2b147a1408d95422252039c48500c61af4744406d90760bbc43240638b5a14ec0318005021a01b42458485127101b603685310b5a018c64382670a7600140868b41011a18142f9861f0c0e1b5c49d827d049607cc78385671dd218bc3e8807308ba29e475687aa80e703746fa813d00e613c425c8ade80e71aac3da86f10c6610b4340883700e6221209ec8471ae6395482984170dd9037610f8a79056213643d587bb0db61a0438a408d88f611fc49c406d80da14ec2d68063021a159c0f98ee90f16001431783a7127211ec6ef83910c7637c2036c0630b5a1a3c64340638a7616b40468003070e1b0c17f806d04ce07bc06d80630d9e13bc634838d068a0e2c09e8491001e158c01080dd0c29018e1c386c3011a198c031406d811a0d041c6808d06820d1403643418a7616b429888d706d501b61c386c30b5a02341db82ff09221a3c35b80030a7618bc4e2856306d6003c30a86070cc600fc78a84ef027e006c55c806d010a034c1a083af15c21f4428e8773062a2a921dbc35b070a27141b542ff870e1b0c046853b0b5a28f431788e106c210e400b8563008a3f74331847b0d1e12242308ae10d9e12fc11483750c32086c0f782ff15490e1e046853b0b5a43444bd869306d60d141a7874f041219f217fc7b50f7218cc3bd846705c71fac44b899b10c5023629d85ad000e07d477488ef05c643441b582ff090e122c1d38afd01190bfe6ef839107fa04fc390408d8b5a14ec00381f51dd20b8c868836b06ea1a4c14688ef147a18bc24883b7002e0e9c1c383ab0ab61d3c10883fd004202341d282fe87fb02fc3a9436b8a761d6429842e391de14ec2d6800703ea3ba451e862f0d6e1b0c33e8a9f005200bc1b58615002e158c1b283e705c6224c31d863d0722342a171c1f504ce124410d804f165a0b8a1b5c6c30d6e16b429d8007153e07d433e8445075e23bc570802f00523ba4317801307fa14c42c487d111f2187c31e8663027e158c1338b2d0e0a0dac10d82e9091e0ac435887b90f761dec36d851d0e2a1a0443080d90fd11c563fc881510e2406442e43fd8d861adc2d6853b000e2a7c0fa867d088a139c4778033005e00a4774862f06ea240447e8583009e03b405d82c70e29013e13e848f009e0ff238ac53b09221c5409e82ff89b21a0417f490186ea1b0c35b853b000e2a7c0fa867d088a0ebc4778ae1005e00a4774801d00360e44480813f04ce1c141d3821b05d216a415885e90d5e1ed43d986330ca2119c34b88a0920314ec2d685870cc60e9c2b148fd8b0e1c846f948f98a6218ec09548ef800e14ec22089c68ebf1ab43da87b90eba1dec2258861110e1fa406c890080c718d429d85ad0ac63d1431e863b17a228f41a2835b06be00842c4800f002e04fc13381ef208223e4477875f00c6033c38248f980b223e206ec05901ba23e601f808491df26c41ad849091af28043318bd09127161c33780bf027d063e23282ef031e1ed23ffc83d09ee20ea3d6cf610f6a1eec39486db0f2a06ac11582f510911e563ca883c8f57288c7a186ac845b1e441168795902e1f844198b9310611e464128867107a0bbc5b1423d83fa08f23c4cf4b002d1df65878a7e8ec3014c612475781e22c023a8c88b114a130445743af875e22b445b84c111251d161148dc48e7316d434947198a861c1e2da80da8de70d3436bc7b107b51b560668512877b0e141ad83bc8d83005c3758a2c8d3f19e433d835683af224c45088ad09821b52099c13303ae05ba339c8a5115e309444c466b927a381400b45a98a7616a42b1465b821a319232cc27715b5193e35b893e8c870b4c35d86a28c571ae435186a109be2f8230cc1f10436322c02286f285cb14ec2d3872105c916e607d867b0cf21c842c386410ba22e1c01045af8a7a2f9c2b48115021a2f1c6b045a5a0e637ba2c0c47b001115f608a85648af716ac5e8455f8a76382a29cc5b512f514ce7838f9480ef027403b45318a7616942c2452d90d621f460d880e8a57296445845278a8e2a3a291c11314da3d5a238c1ef08e1143609a8e0288e30164238450b81b21f9a039c0730fd113be29d8d448683110c1a68d2a85cb14ec56b412b8b4e14ec09540b186760d04160893d034e02c417244d9909a2dec44944d7915e1a1c41244cf9f462242266c8b110f218c444b44cb9f1e222204dc0030136) (q (ReplayFast.packedGroup 6 0x9f410d8037007e2f9402682190b8a109c08681150dd6001c676853f06be0f8c2b185a7183a016405189a518220ba45ff85de832309f41648be5009a1ae40f88219043600dc2408ae1007e1ed43ae863303221714247810d0dd6001c676853f06be12fc2b185a708963d920c8c6b90fa21adc3ec827d05922f9402686b909022b840c887588ea3221c34288a483231ae4164827d17ca01343a881910d0a221a0c8c6b904fa0b245f2804d0ea21d6c260859d03211d6e0f882c904fa086c01f86b70d721d6c25f84c119da17a446f888f16da311c3db89cd0cae123c267475b89ee07c4164827d043600dc01f804d062e1d64232875b184e0ba460389650e86028c3ba848f08e2265c41a475b89020daa3acc7b90ef61adc35c851b0836123c267868510f51d4e6de8c92815b07c416486a30d4a05d43758611015a3c1c08683a48e2b2c041a785888ddb1bac2ae8c148a430364290462189ee2e722bbc6210aed1ac637586110bf60b34527467391be1a9a333cc290a022c4a31dc501138108462b5869304221a8a303c27b00c116ae45b83af070d073e0e788a08b4307bc6c4458b85d2390a298c5b503de37ac6fb80da8a4f14ec36784fd9ade1622223c47f088d13be33c8c8914f22334156839d0baa37f226cc8cf071a04d42d5853b0e4214346a5800703f2287c5dd8764898f10e41b08461045215a220bcb1b0f7110162cb83fd99620aea1c0c01109d909b655a8ef6840f11ec57041a98ec21fc203ac4f711590186031895d00c23a22039cd510bbd018603987d108f62574039806300c2395427c826c80c306a423d84890b5a257403080730c5e0e0403a81cf840e1fe203ac5ad0c5e01cc030848908f606a41c08487001a01d4207806307fa14740e787b50c660dca14ec03d05390dce33f84690fe2014c41f41cf954a06b41b9806d1b36073a1b9c7c719ae0dca1fec0630b5a18bc3b983150cfe36a21c0c86310720b8c3738464835301d42448487001a11ec2d6869312ba01cc03181ef1bda036c09a8dd705d219dc2a1854502de014461786670b160dd44eb840515c206a203ac95d00e6018c03a90ca8427021c17489a480eb16b4317806300e60184244848708f62a4403a821303de2b841fe889910c6201c5b9887505c6097c06c85a107010ff62d6862f0f8e16b4317806300e601844ae848908f62a4403a821315c20ff428e80d90c110ff63bb87730de218cc18a86af05d21c140288c2903d90ede12f80d90a3a0e06686877684271f4457082130702218c41c82e30dce335a1c0cae10f8e2aa41c0863308ce0dd41db87b90ef6147406c83fd0fc10ede355861f178616121c0c7770f6a147427e837381b21f82194c867107a1fbc83b885280eb11ec24485ad12ba01cc031862f00ea0ca430f83730a8a3ad40f881ef188603741ba86ad0f6a1ca43198a0d0702219c41e8a9d0fdd0e0627c8466840f21c4103884686e710dc5488372865310dc548832906e7001c1a0c1f31c450ca621b847b000a15145578587068a0e2c7ee83290a263ad40f88efe86532a4423d801b027e07bc1b9845b20b501d60318a9108f6121c2d68075027b0ccc5e087b1065101d603183bf091216b44ae80730c5e187c31a8381090e2eb40f8905b08b6073a030c063027a099c0f7834100c22a445e18eb500e90e0623d8f0d0f6a1ecc3dd86f10f261b6c7c68381124e22bc43487f1101a2df442a43818ff2205445b896910e10dce71a8e810e0901d609e826700c60d040308a91178616b423d848912ba07bc039862f15c2079403a8cd50276001c18dc4390cf901d666f87050276001c02880750dda0c541c086ab08da187c1ba8aae80eb07b411984c30ff2205403a88708467219c40580750fdd07b63f68865101201d612f807483cb225c45084c31129018609e826706821224243800d0b5a11ec4ae81ef097e01cc031862f1bda036c09a8dd700c20ba40658bc300a20c2c3888c050b162b841ba81a983521abc3da86330cfe19ca0d4c8a11b3a1e94236413d80c604f413d895d035211ec74441a9827a09ec4ae80630352122474441a9827a09ec4ae8063035225420e7c43703e219f45e19005175a2a5a0d4c5ad0c5e01cc09e827b12ba1f440e781e5035201341d741a984f612fc24381a9001a34d411981ed1ac621c42618865086e242c1b941ed897e1fe426181ed0fd908ce25f88a1098607b444a42079caa26f20f2c5ad0c5e01cc09e827b12ba1f440f28f6309b2131c86041e58b5a280413d895d00c618bc243800d03ca18241038d63109d081e3928a0c83cb1f94431884909f2014c36987b50e5218cc1038d38839f16b43178073027a09ec4ae8a010fa213c456481e510e21f9443184c700a62184243800d1a6a073c06e8aa50f6a1ca43198233040f2b6409083750f0e162a0f2c073027a1f44278846500e62ae428785ad04f62574031862f03ca18220e7c50f086e07c433e8545039e001a0f2c7bb0db61ed439482ef097e095406c8a9d0636413c7b182b103e210dc6158a6b0cfa30146f1413d8b5a18bc03984bf06820edc244847b03ca081c09e87d10986268423d8489082e1f94419880110c6219412b805309f210dc1b98aa521fe21221b9c1f106e5105e26189a108f61224554841710721ff43f0883b178613e421b8e9b1efe20c220bc47b0912) (ReplayFast.packedGroup 6 0x6465aa85e682af143426c8135119e24dc0658245071a1b7a094c1610b7e04d4467850d0a76036c39083750c3e19ec0fd81f90dbe04a46fd8345069a198c4318a3102ae219462385010ca5055e0ab86991e261b220abc4b5170e14a40ab414f9b363282094c67b0cf2277c40d86df0b7e158c1b0868910c1035e2808e3e8113178c476867106aa10941ec4059913221a4748885480930b240f881910092053c02c405f803e0c3202cc129032e064418b80890ada089c02480010d6e1aec35c805903e20b2406b8df5005200e401182ad073a084c1a7801711be33b425f83e307d219f42ec827905fe0c3400e8a6b00be11fc65b42ff859201640c886b90d6e0124113808902520c5c0cb82e901ae00a401180011bea084c01c88df19da12fc0f882ad069e005c1f183e90cfa176413c871b024211fc2658b350d5e1ed43dc875d0ef60bfc45a8ce3115d0bfe28d844b099d09e60f8856d15c2143c1b582ff165a128c208837508ce1d8c31987430f6a1f4460387508253089c024800103221ae40f882c904f20dfc109828b005204a21bfc191059207c402480250251084e0f882c9055a0e94008834e8113089c02481910d6e1aec35c805903e20b2404484410cfa0dfc13c853b051621ac3f9888d1162229c79780d9098213dc28e87750ee61d0c18a849b04261aca1bfc08903e20124220867d044e00040c886b900b20b2423d80d71bea00e4156834f074a150c850434f802a066c2748cec81af089c024800103221ae40f882c9186a005400884e9095d022602481910d6e1aec0f882c90112227c431889b01ae065c44c82e906d600f454f821b0a8609ec44e8a77100d0a1e133821a81af01643f581910d76218c11388950d6e227c35c889715c201240f882c9084e09e429d8807110a271c260803305c626943bf82e91d0d02260c886b9044e2b8402486bb00b207c416480d704f20224432886b0a76271c0198029134a086c1748267184e1e942164279809206440f882c9029d022616481f100b2012406b80010112086410d81151bea00a414583a4811301640c886b90092089c57080d700061adc14382670a660224174855f0066259206bc1910d72089c02486b700b20b2418b819705d2035a113c0490006000402684370ea6242c54b90050f4e2cfa0cbc049000207c41648965004a349c61a40d795c207c414381970112099c10d8bcd0242035a044c08911461fbc41e8a49184d022604487ed1ac620ea0cbc1f1029f00f409440f38fea26bc42140d781ae228c3f788b5115e22c461387b50d9618cc234898700a220f46f5880b039a167c12f814e81af07c414380890fda229c6b1883b04ce08fc6f58219043633bc3054089984e1ed43d987b90f7618cc3a1877b0db6119c234805101121fa44488a4b111a370c41b8deb100902262608c3b01ae126c28e83f70112036437e87f708322ff41bf404983221adc35c805903e20b240cb8ced01e60134223831704f2086410d80491bea287415689a50b9217542e981890bae33bc174800709de0c1438189ef087e0d3c5e6850f082204840af813508261714453888d044e1d6c45845c595c217143af88ab116a22443adc75b184d1d7e3138ce30d66222c45788a50eb71ee43bd8c3a8b8b227c671889889df0134345867d087e0d3c557836b05ff14cc3e882ff110e224441b8a4b0c4e199a17fd0bf1ac6313213cc191088e03cc026819719da1adc35d86b900b207c4164824b04f6099c3468279043e3e546fa801300222874156839d09de174c0c4813f0cfa161c003843f05fd14ce3f9889b1082358c45842ff95c2290a13cc1f105920694677811919260ab417f8279000a03dc0638013143a0c342f3801f07b1111e0c881f1059204a40cb8ced0c2217ec16481f101e601340c880591bea0e940028541217604343468939088e2452238c8a7111a22c479784c10ebd03ce0cb8ced03220b24079860f08e103ce299819719da17140c886b70d761dbc02c81f105921a3c34584870432186400680f319de18040c681bb02dd17160c88317032e33b435b86bb0d7201640f882c919260ab417480c70d1e086c30c8c670c020f9421b84b508f613c455c85130d16121c1868ea908162ab40038bcd155e04847978c7f1e421ed43b986d90eb217144a047598fe6230c45882b910f9171669185728a67065c676819105920054238c68f0c31065e0c8805903e20b2434c87531b4611c450a8197169111c629980f3032e001c2e280b708e2086c29f868d06930d242b145c5800e012400b821b186a0fb434690d483230b2435285c503221d4e269804c8b8b0b2435186a507e202b40f8800108e227dc00b8bd3004a3522238c011016e30d20c8c2c90d461a941f880ad03e2368c0cd8a15002e14cc05b80f3186901660f882c904fa2f9410c821b009a00fc01b8279032e005c02c86a307e21a9202cc1f1059209f410d803704322f94026803f04f203cc0038197002e1ae435d805909022b84238801b031a237c1e685490bbe187c0c886aa88e307c4051839d061a269213cc1f105921d4a02cc1f1059209f410d803f04322f9402680370b8a065c00b80f3000e1ae42408ae103220164677864b031a152446f8279079a177c30f8471134a0ba43594471986e11c405145c583e20b2464982ad060a028a02cc1f10592)))) (q (q (ReplayFast.packedGroup 6 0x206194827d01020b4c35d80430dda1a8a040c0810652123c16a886310ce217c3e584f9009203740d687b50c66119c1ba87b90ef609f40eb8685132e2704260886b166621946438ec7076e149a040c04901ba0b540eb864d0f960a340048e8d15c21ed43dc87290c661dec04085bd0b7e313c26690571d72265c2608809140a229a040c2d503ae193402480dd1d1a1edc4e687b50db218cc394800915c20ca413e848f0e82133479783990226381c50480811c12088434d89a28733075c3268e1b1d7214b45868fce851b0ca413e82d50092075c29d85a7091e15f41468c870e820edc2938375073213c4570871f11f633dc2af4399954a1ed43db8633139a119c44b8875113a201c311861a86530b5402481d70f9a16ac06e8329073206b2194c0dd0c9a219c1948853075e1ca41ba87b51d1a270c2d7c61f0d9d16ae3e682d50092075c32686bb0e9602b457085ab16b21fbc41e885305ea250c4c345ab95c2075c32683991585146686f87b104750ede29d81130af61bac34d8c14875f1fbc194883d17e21cb21c3c9b90a210b5635c862b0ca20b6c37542258b7e25ea0ebc7d903ae084628c87ca83af0844112848b1d9616dc31781d68463014c558876083af1f2c34081d7044a3b2c0318009091e16aa0ebc7cb0d0222dc1128ecb00c600244568b77091e21c423f87f91142395406c81d70eee1dcc3198315046230a2112c7cb0d023b2c03188c5001216dc44182d50d861b1445b83af00ea0e1c0f783b71dd214f4464822514810ede1338c8703de21c446288150b36307402885af114212041db87f88b5f0de432a8be305d239d40908ef0870f1f2c34088711d2a0e1c17784810caa228216ac7cb0d02220c7658063118a00242db85d51d2a0a343fc800d1832205408488a108fa33e42d54211842216bc24782d48b5f1f2c3448dd90b6e1adc16a847f0b5e308440b848b0f961a243ef8821104a2b8c37189bd103516be30286b705aa16dc24585af13fe158c2a08b3c8b5f0b541b286b71bb21814270c6a1162e1a8a16ac5b70d6e181435086a309c223dc16a83ed07d227fc2b186bf0a82045a270c6050d6e1a8c35085af09c2104a2d7c6050d6e1a8405c85b714220b745ef81a30a7e1db44ff42118c0a1adc2db864f0421099631386bd112105d601b8265043502b605685fb18ea05d449f80b90b5d194635186a50c22284a31bc039000d15f6308857c8c6b167432b461b8b46306a305cd030f5e2cba300c0510ccd17567658e890b6e43422e2c7af130116c635d8a88885f194434b440389f2014468043bd877a0e1421784030d9d16360f881f51d623582299c53d0be62c2a294cc1b0f5e270a290c7af0d5513be028895886a700141a98d6089d316f436044e7975e1dda26cc0050a8e2c02265c23b08121782257c3891655074e390858916023abc0e94307800225dc634840d0c8d017e00e805e85a317cc53485f50c72174c31b86630cca008406380c305a212bc26588bf1cb2133c37f8306899f07c415644cb8bea29a42f986390c6a18dc01082d10186031c2fc82e90cfe38ac6d388b9008a11ec05d889909b622bc32a83bb890e21ea1d9c91313310a0e141816b001a0ecc1dd869e895f198433190d11cb50b46331866105a20c0418290d105bd0b4672d82c705a20c1a254c6770bc210242f244a38bc2179c1f283d888df0c0c60b444791e61adc2718c768883007400f830a887f014438d443b932e1f62216d0ab1105109e15682a7018e0c3220cc5c915c2225c43a8fbf0dce1062212c627188d10664cb889e88271f2c02684e700921c32207c79f0a350fde20d852087df222444384cf1a090e961338c87022601ec0f78c1d00ce11bc4ef407b83de099c60e801b0196050466f4023990e07bc766837f183a01ec0118ec3197231c41b0856686ff14ec3a78d870ac90dae82080e886af062481c434f907a2af442943399bce006c13a431b818202ea18bc5650ac6045438e420f8fda199c3f541e389ee22220e0c8af09ee22920b4c54f0fa5057e2c2815f0b1904162c28ff1139103ae2c387210c8d00f6075803c80871aec0d7403d808602c41f783f1007a271413981c1025e04142a3810302d2184c2e98d4c82d316c40f18168807b00f421d84608383001c02185450635037e33f8373107e43bc42a40b184e62b6c49e8788808709cc0f981f50b6a001c06f80eb01620d841f7861b0cd6010c10781c0816303ac2da80df03ea07cc33c80070cf609cc4e2861303c602c41f283f109521184021820f145d02c607585b501be271430981e30c3607d40f98679000e19ec139893d0cd6005c021840f001a0e142548585014e198c05840eb8b6a09cc61140b18686030c05840df81be083c0f9867b008a237c021803d0a8609cc00381c101d6005c0ee8171001a0e1425485d10b0907061f78359002e003437740eb8a8603ac33d801507ca31ac1ab84a90b0600340b640df8a8616d418b80eb01be362c0e043178cf610ec18b41c184e635fc70a8eed0c3a18d463540df8b6a09cc6bf85430bf6237c5748601142a1c5c110906b0c3219ec0fa8007187a11841ac83450382162431f8159197e037c05d80c706710c5e21c8d971eb10bfe04884ba8593215c435884120ee1fca13cc82d0d06232a109c0c91c3a12ea0fdc0f1027d065e61387a51851) (ReplayFast.packedGroup 6 0x11947d2804b08ca170c22384718d0e1fea223c04b0b821194223847b08e21f7c23ac109104111c634384658892012c2e085ad0b86058c406887b1172222c41f87f108f6042444c44498892003a129c24304822acc000814083c7078c44341999136275444e40898d0e02220a9c803100e18c440740898112058c413883f02c6012c2d688b90b862034127812502a608ac17482f5026221520a9c1630096163c2d688b90b86203435b872b12222c8c45d8af3212d0226215804b0b5a170c2c781630d6e054c413880d107e21a445288b9024a35c41778c5f11761ca466985f50f6a1a8c66b86b5017222bc30f8a1309be06640cf808882a7012c2d687d502a61a1c02585c30ff6205c40d82ef04a624120a9c46508561ca43da81531046205c40d8cd708fa20920a9c04b0b1e170c238872b0da220044198125049e054a238c16308ca026c39487b50856012c2e1858f08e2202466b847d101511c639586d1024a385a232c04b0b82058c225800f07ea012c2d685c302c611944068855113220fc4349067117111967f1804b0b5a058c7cf8fa50096170c23283791aa61efa232c78d0ed218c2225c87b088f1a1c40e442b809616b435b89f100110fd635b844712910e6606e884f112e1fac410886310721df423242d78d0e1f0202ac2f5120d012e00786b70d26012c02a83990d4a0b5c6df8c7702c627c423d848509120fd420ccf2d082e1a1c40d441785da1f121facae107ea1aba20ac8af035a22621fac24b1d590fb6408880312e2201a1dec7291cd10ede242800e876b121c00743af8d0e208a00cc6f50031017602e80068733012c3068a15001d0d7e13d821a8663226c28088a6846b18a4452409b902e1a1c41f404b86be1adc35086a301721a4c198824b002e2f8447b88f3033e19d43368a750a5e187c215848f090e0eac270804b167618f42c4809b046a19f447d892f12ee0a1211ac23501f6080204dc121172e111404d80dd09e20e3635a87b50f761ca436d822b0f290d7e35b86a10d4602e433b8331002e2f8447b819f0cea19b453a852f0856121c65783ab09c2012c59d87110c7a2f0c5c4809a86631adc34980b9002a42b426f84e307d20cc468b841314020b720b1c6b70b6e18141af86930d421a8c05c819f0662005c1f683e913fe058c68b43878fbe206c41188191042205c2808e7286bf18142db86b70cea1a84351852f215a02e42158017076a068c4ff40c183de090c4b380c106d50d4e66f8c5b0e350d2642982ed15e90ca627e8584863f0bb43108b0f063d0b5632f83f6846707cc2c6421189e626ba105c4171739003e007821083db13e4410400f8f961a2400787c083af014c12b8987131a2c120bac98f133102b63c786e1131102161ba85ae80af014c333403f8a7609ec089857b02e206840ba40358d96330a007c415001e00d42408056806b02b400781d70c9a12040068043006a099c01f81131eae0b640ba403f85aa002401a81ef04ce003c02180ad010a12043e5847d00921d0460e8051007e1ed43ae86f1089608cc26081ec807f075c326820b16b200fa105c1d7041613dc5da42d5806a003c056808511a2278201fc8671386214a01ac00f008602b404288d1090200340eb864d006a00fc29d857d02ea149c1c68e0a82eb044c5fb403f801e12040568043001a01243a0847d0012306401f40ad88fe003a01ac68f04f6003c23e80491d8e02b423f80350a7600fa01ac00f00ae11fc04288d1015a3b1c13d847d0092075c32681750412085401f852708ea37ec01a808705aa219c3f7885310f2202c41e8b590b460fd439888d885ab075c32687cb0416130427b8f61051b1dc424d420b90a2219443b88a91012188c027c5a30a5100fe0eb864d0f96386c0408f2f009e130401f4175801e015c23f8085015a3b1c13d824b08fa012449c8567068a149c0eb864d1c3602043e580dd1b96013c23887b509821ca441d890510110216002854121c5015e02b86912175020629589131729015e348800f08fa169c00485bf0b7a163c02480570a7a15442a986430d161a8425f804f81ba013a02bc00f11a219f40fa80070d16015a027c1d70c9a3cbc6e587b50f6e1ee439486d9139a1dec2958eb90a5a265c02789990ffd015e0fa808100ae08346f486a480af088402b82db0dd61a82040c55d04161a8a02bc22117c208a41af8568809f075c4078809100613dc58c403f90a2219443b8529101100de285885e801f0b540078b6b0102099c00790bb05aa0a340f781d70c9a434424885230046002c08a803709d2004c16d821b0072001c1de83a4806f075c32687cb0a7614f40048f2f183a2b8435580510f6a1ee4319877b08d20b8c44b84c11129003e16a8081051a099c0ba8c87001e00fc01b86eb000e14fc2be856306be005a007c267190e434424781ef1e0a086c007869b00ae1c1404280c3009d015e02b8c710692001a0bac08105aa0a340f782670092169c2df800915c205d44db8c1d00a21a2c056832882eb012416a808104ce0a3424785a70b7e00240ba82db0dd62f842a98217006e15a41af8387000d05d6570855303ae19340f7821902ea1bb408a810d000e3074028867d0d4e0d4c25f8f870f6a18cc234841920110ca67c387b50c6611a43e6428d83de099c16986bb083e2a3454482190b4e16f40868cab0921)) (q (ReplayFast.packedGroup 6 0x61431f8dd10e4104f62ff8f130a7a0b7421b843d0012169c19284b90ba2122c09e43258a12141c25681858042061404142dd8bfe3c4c25d84b71df6353c2e8850500420b74172c48500110b76002813905c90a460268be7012e17fc21b8d9b09760f5c128c8f10515081610286a6844f1454728420b8cf2091407e8c1c836f06dc6f041ff96620b2c47a8b2483eb037c2e341dd9d5619fc731416388f628320afc5ef1e5e10b41fe89a9118505666aa859d1171037e007848501be009c01d90cb001e11ec506867f117a22e46aa83ba81bf009c01d800f08f6232c45f88c50b22232486585ef141a2ee4681403b801e009c2da848908f6121c242800d02c6181c4bd827b1a6a17bc30986c90266060c0ac817100760af406f88c9117e232c45b8883108e2174311841b0b3a286a06fc67f115e226471780de807700ec0fa89e8807707a40878d9b086e001c01d81dd18120d1425a8ea902bd07766cd8437008a117400b83a9086214da0acc43703ba0cd46cd81e901d6056410c89a1044231bc01d821283d319e44f48bc2830724ac1968dec817f07a400f81b9064a02fa053c5b504de029a0b1c0271cb5042e12887e1102e096c4194105907a13e441c40c98b6a09bc23f82fb001a029e5df892b033a047201dc3cb007502260f9808881030d0c19d80c31871011e20d820a804f009c007403b80760ccc5e086d680771024323908500362f0c0534027809610dc269804713761aec35c810508f60dec244868b090e03241df810b0d4e17a401386eb0c22011401d828109e22ae4754813d1e5e3efc3d987b90f261dec2e68a52804f134c21b8047020a0dec064810b0d4e0f94244804b004e2e0c0b1840a804f012c08284870912003402389bb0d16134c08586a7086e0dec06483e50c2e069434781a102e21cd42f483bf08f6009c35c86bb200a3214556896303fe037404083b108521232085c1050912121c00684d3086e011c1bd80c913761a3c345847b004e1ae435d804b0d36042c2b58183200a403c10683cb0cfa001c07e8e2302da0d4c39a8e49069233d41d8873b0e921d520c1c4d3086e03245c1840b1422058e5f4905e821702d40d1821705b90416013804713761ae435d84d30096384423d808709121a2c3478487185e00340b18369020a089c34d8be1015639e416e83eb0346067c085867902e230740c1422789a638440828361001a021c69084370d4e140c37585610cfa025411080071cf239dc07d816d0307295c797839282c7011c24384d31c2210dc0258bad170e12d41e384d3086e011c2438bad096a26ec35c847b170e144c35d844109e238442448c2f0d1e1a2c04380270096038c33c850304861a9c15881631166216444e87f50e4a210a0b1c0dd1ec21ecc399805902c6216c512884482c71ecc39987b50f0a17ac2a7859d0522212a013c04713761ae435d84d3009621bc43688671696009c708847b0d16121c431885f1a06106c3da87b70db2273450c810510d217ac31a410589a610dc1b083690a762c041f5867d01f6027e04a8006804f011c4dd86bb00962d2c35c886710da21bc269843708f60dec345848710c6032442f8d03077e106c3da87b30e9a1b643c98a19192221a43a7853b12ae19f40b1802701ea04a4100404789a610dc025822702f201f435c809f10de21b4433847b0306218c68187b50db20d341bd84890d16121c5c180470816286425d80130aaa14ec3798104869b134c03e809f044e206c7088097069a1c2a04fc1790d72089c2698437009611ec244809f06f611e45c18ab917d2144c6a18183008e31642058011055615540c6418389a600040c1440b808e316483d409f82f2121c345848908f61ae4269807d044e10dc0258e11012e027c04e834d175a12d42788ab90a263aa420584e11f7e1ee43bd84de89c315fc557800689bf39e43ac868712811236463889d118221fc58f8f2f09f2165c189cbb706250d361b486eb1b6507fe0038545086e0dec082834d0425060e21b809f03fe242c5f48ab90a26350c07341798ea60134352848911e605e40c144478a3e26ac4c3442b9b6228543088c78882b04943138bc487eb1d0c581433189ea21c214dc82b103620b453b882684cb19ec33b870684bb09743f2829b0fbd0976132825d04b62002132c81b04be1fea128cb5704a2206a0f1c47b001d058e025886f17162002044c1ef03ea37ec194404b82c6012c2d684471f3e10ac35b8089001e11ec2428ae100962bcc0b184470b821f242d6858f02a21a1c44c8e63161905464108d3f1619022604484490856012c2e1858f02a21204132804904ce07bc23d847d100a218442687e91112078c176825f01b23a5c357426582a211240b1847b0db9054619887c502a21124215804b0b8216b42c7816307ea221c4468861110a1b74132848d15822222132c885092209946d643f58856058c1fa8415075f0ebc4524415809616b43ea816302a20fd48528485199e18cc3da82d71e5a1052266c3790dee18c20a8c449009617040b186b710e6054422544658a022022044c46501121124215804b0b82170c240848910e6221c4028837110a0de46a9878d0ed23664246888888cb112402585ad111a1224044c089088f003c1fac6b702a10cc61fa800e81131124215804b0b5a111c414888d08f60cc40444447801e) (q (ReplayFast.packedGroup 6 0x24f400b8637050d0a463fb886f108a41dc44f406d852201b2292c801106621ac5a68524899714f409b85fb0f52158c26585e48b57204c3fb884503ae227a0e3c1ef038e31ba2d0c36104a116162fe8be7127a157e31b8f2a867727bc0fb8ab518ca06241a184a9067500060638000895707c4136818911da0d5a1a1c5e10bca10241ec433b894e0cba039c61f0b1a01cc2c2432f8f2e0a9a0bbc17712c103a635d827705a60cec1a180c3065e03a20dcc537125606e415f443d803e3aba1c9c26b1afa12ac1c2894f0dbe341c1208243087a00821a4c8b71106211c1c987f90692157a2c8c1e91efd097e4f987ed0572219203cc25f01b201e229bcbbf0a6e04d4137892b0cf209040ce8c1e87ef159c0788b2a86d721b443f88b307ee1fd2180cfcb0c410306471898880b722a427b805a8103285411481a1010102560f780c1012a0c041b5458d8fae188c3ec457d8f0a05a227ec4fd1f3512ce0fb8cc7096512de54188c4896710dc4f78b911d0a3a9405184bb17d2008463d89e482af169c57c40c982ae0322075c26f04ca0bec39c81350d9204cc0c180a70a7612cc075421984320e7425b89090975086604e890c812b0b4c04a82188af71cd40af445f843a117c1104425884a263c0e5404d9d6a01322bbc37915b115ae21b9011159a0f3c2fb84d109760ee475244c780a60dd464f8d38850f07bc143445f8cf2131c63742d9942a0b6422f448d8a82123222fc4e5142a1bac08a845f043e19e463783610ad1117e50a811509ca1bac22f856915fe12322afc41b088d15762f887d28aa302d4155454f83360aaa0e2c1c51e2d11d640b881d0fbe11d43fd41e78bda15da09cc1e70fbe095c40b412b83a6153c00f801b0272039409583451655153e58a81d28a6f16d44a543838a8607dc4f78c3118ca32340c483830f2e008470c8a1e8a6326143d78c468a5f1f0c2428a4d090e163c2d6847b0a5719fc282c8b91cc621ec28288ae8a530be477845239d4a3bd2290c0711851147e13380608a2b0154285c9910da5141e0f790068a0b0ff444c40c58a0a031400045058f46031400140c98a6203220abc26f02ad0cd609a83351295140613381ef04821c6c0658d4689e7099c0f7813b09e513f60f782fb0cfa151475b44f384821c6c274c0cb00cd13862448ce489bf078c0e944dd8bda182a259c625197a0f5c0718b870a250a262de8288873f29043da86330db211b41cf8920895b16847828c87091b14fc75b448b898611be27989ad1b311156598874518e9094e55c8a0f04a5111686f81228887196c22a443d82760172214cbe7062d102e2f6862309ee17144b0440598ca19f21f2c10b0f5905460a88828845b042c116432588c60c921e3c4f91a01053e21b814e842719ec10941078132041a1ddc8fb1949040e0f981028753110c1d443b1886e34c2051c1f708dd024e5758026800f024c00340338066001a014c029000d00960128006805f00bc00340038006028a000c0010145019e0008066874b061425443a18fee1f943ee8b090fc50e4e45688b709e622820c2c00f007311ec2428487012217cc01c88b5114622c443c863b112d00e62f985fb0122121c0c28039072622ac45388771aaa22521c9c683105a20a440e863b10410d4e3558f911db10d3600784870be6121401c80910bf617a470d8353119623144568a8311060d3445b43539c361a0c416882316ce2074412834d89ee14844b04349916e21c406c87f880d325844c2885e805b00b4034415582aa21c219ec87910ee1f9c41a885f0423130c10843259ffe3da4234863100a61f9a18fcaa90fca200412b883285bb214c41e88670fde39cc44b420190f221d43f3885f135e20d20dbc3a11095040e086810280732f9c2fe853d036e07c46448f150402099c4b18bc9043600e41d242918a0220e41778862840314f40db85fd1912080414882dd001e2a7c63142dd93a206da148c1f10a7a06240868a3f1d32109a100c1b703e22f9c32c800e836f02445f385fd0be6003c02281b70cb209dc49e8e150cf607bc24382210912386c2b0846109ba11ec5708f7d0f6a18cc36c8fff189e054c09289990aea189c76d41b7801e02442fd85f3036e07bc1338bc9090a1b2434941b78bd2037424286c9044a121c2448e1b036e11ec74681db0f6a1edc3138729139a239c75c41b79186215c453880f0fe621ac45881cd063d061646588a1118a22b431d8882827b217442388a1102a075c3fc4095868606dc19e40918bfe0a44048800f0a7a10dc0c28a9f05b9020e6478082812314f4192800f086e17fc14881850c4a366c09e8be70b4e121c33e83490b72080404a8ff308f60244289434987aa18fc0c8872081232f9c04882ff096e17444eb86ce866b1c8419c43258be60c943ec433389120022192c0090bf604f414885ff17ce17a46cd818508f60c9486788c4864b121c1928627116e22842028882864b0c9442588531aaa213a192c627090e0c943db89cd0d063d1c653881c864b10dc35588d909e2253423d8095020a39dc00342dd8a22001a0c2c43707ae0d840a7413d8bfe3c4c5f3853d027a000c2228095096e3bec24285050a1200242d3848b01c904f62ff8f130a7a04f40038cbd07ae235424280090b4e0194041413d827a17fc789829117ce14f404884850012169c2dc867d0966) (ReplayFast.packedGroup 6 0x1f6c341858f077e003c243848508f612240fd81390692386c17e8191064e0fcc403432784ee321c0d7800f09f225b43da863308ce11a41ba805115f6149c75b8127064e14220c8c00f04ee321c632853b0c3e16342c384291efe00440c843f390ea168c44f41398c5e29343fd882510421f7c40b813908ea07b4029898710521dac29d81d30e5e291219ec2110b460cf443a42118fee227c455821110890eb63f988a70422210210ac85f10360fcc40041fb801e122423d8485090e1f6c34183bf03f608541d6885f10360fce2cd806310d50eb60078683090e121423d8489042a1f042c7806303760c5c27c83ad064a18cc3da86ab17f60f2e30f81850a7a177a1d6c06304ce07bc6438c1d185e050218bc31710f106ee43a859b1135050613381ef00c6307402884f908d218cc3da81ad173a0ba43e28cdf028206ec15742159002202c3fd88030fba201c03180d909f2358c40787fd06f2122c13381ef10120e7c21b90d71d0507ee007848908f6121424386830b1e0d2417e86c921a207ec40087dd0ffa358c40341fb8b1e003c243847b1c361a0c17e84850d92434410a81fa869b217c2d1886e83f714ec00785630aca0d840868b01065210f40fd42158b1e003c341848705fa386c10a800f0912163c341848705fa121436490d1063e386c29d847b06d20d8422e856114f20d342d181da842b003c24286c90d2614ec3a7818d14620854104846105162f521a6c00f0fce200c440883510be0734177834d14f2011475b8429002e163451c8fb6869b217c00787c515ba1cfc23d872920ee21d21a4c8791016168c45a43178b3622c2182c59b10510bf63fd881d0b4620b216dc4c5114222dc007826f1caa19541748e7519d207dc632828b073e2322162c23318310aa62318348825f04bc26c4263822609ec4e2845d08bd08ce2dd82630959064e44188a11fda02f605e85f4831b003c33b8c65021a159a04ec00f05b21bac16d809c822b138c47b409d8dd6003c2218045013902ee02080ba820f003c8078369001e110c16c8461008a123418b8569022a043410b80171d6e1aa41f98afb0cd20eb429a83ff0861027604e856108c1033e0f881ef1e690336752834c8173187c5a8858c813b36e4022858480ef07dc03b8020803b10dc00d809d003a001405c80cd03e2039c06784bd06aa19f2066c0b9004e063472d40b9803a10dc41783d70a922e1c6cd81811e46069c5fc4077860a039a00ec09d00ee2534269818d1fe623c45eb82fd003a060421382c51cb501de00e88f1086e033c0668d2901722e1a00ec8f1013a007421b8077019e0abc7e18106817302741548bd7079e291c05c8016831b027400d84370aaa064c6cd8ff3170e033c1198461094a0f2c1eb8017031a02d45fc44a58aaa09440834233886e0d841288e108327027421b819306c223c41288d5d17ad064e21b8555013a08cc5eb867903e228c42df81930ad2069c2a742338466027400e8437019e0c1417e847b129a129426985a70b7a16dc2df8bbd1a6e01dc2ab853f1efe39ea252c01d1462129429f807686b714fc2a0835a8c8b091412181210c89086621b82188c9f21a46b188ae8c9b2b846c287b50c662b9473742c98592226a323c60b10e919161748d6a8c87208440e81090fbd19060a48e1b181e189c315463d917a012c45f4465900e11943fd87dd100619144c685768c6f20844118ccf103918d64038809101e204c31d88028afb15f43da40579136229c02b87f28c5704946b486aa8c53432c1988a0d1ac61822311cd630fbd063e038818e8c2f3fe44334613a00223042cb887e8c1b18143da460b90be358c3f346058db218cc2bb8dc10fe117fe2db8615062d17d62cd82ba8bab32341f1815a89d30914274824082d31d8c3c181688b9b22643f8895b107d17160f68824884f006c00e832f084d16e646c81050d5516be0fb87188b53219c26288b48b1319dc38a458585b211841b4836117c2383a28cc1ef05a6397226fc2670045132e3628af6874f29bc062402b874e150c2fd8563026e01240158518874f17ec09b854309961ea42f088e50c820e9c07881fb11f60a721d3c5430bf6158c2c483a709bd157e4558a61113d14260f78c9888f331bc05843bb9b360bfa1d8c1ff13750eae2df84ac872713c475e8478871b0f5c47841238a7a048a1c2cf3f08c10dfe1b0844f0c490d961bc839e853b14f4312410f821e07bc14e821c86b73a94156434d91f60eec59f84ba84c307bc13083b112050bfe5c38513096902e647d80b9016a0bfc1eb8ef48467132404e85091299056e002854b0685027e29e81230b4a10dc312847b046626ec29e82890246437c1ea85a5072212241e78437039e056c34187c1022a043400b809f1fe5056e29e812321be0f542d28ab9187a178432485a7199a1624636815b050908ce29e82890912003409190df079e0f542d284370d921a3c34584d3200627f433e83eb0d4e13c455c86df01ea03fc00885e1022e187c19c8121021603741c641c191f63a9425d8e67043101b6355806d0d5901d686581c10cfe01d20e3c53d0b7a09dc64381c7069a15942b1811506ca0d6c119893d0abe005a0e3c5bd04ee321c0e3837f0a4e0e141d385850b510dfe2de81c704ee0dfc08a90f30b5e16a41c983ab1b9218fc36745af8b7a09dc643836506b6))))) (q (q (q (ReplayFast.packedGroup 6 0x12140e2422d801e121c23d8043009201e4060848500960efc0e281e189a60bfa0e2c0dd0f8a003c5708aa505ba1ed43dc87290ef60a4412f81b900e2065a0dcc7eb10c60ae443a407981820064025800f091215bc03c804909fa121c6f68deb001a11040e2853680f3003c23d800f0032122406082fb036e121426b856f009601e4413882d103607b43ef87fb198a0f0a0dbc0a7090e003203cc00f090a135c34a86870c7a15bc43484890fe22034243887b00f21c4c66140c18032003c242867718ca10d4060848909e604ec4bb90a50b0e0dd430f8ba3137d03060078435086e006424284870912162409080c11846010c12590a50136135c0d4c1a90d0e208c11887de83531fc407a8053156103060078435090e162409081fb091210dc00c8485063e03043e0868715de20fc4ca88688183003c21a848703f61224632858901e20484228844d0cf60064242804b0056012410f821d0f8a0ac434784550d4217a40d4831f116a0e3c43380c1101506a6025858d0f8a003c2448487086a03ec3ec831f001e10d401581a90c2e280c3958729139a1cfc4b081b683530c7c3de800f086a10dc01581a910ca217c11688628353003c21a82eb07f603642238f6a81f720fc41988450fc21ff40828cc5106903d645281a9107d0276256881a8033003c04e844f001e1224007809d08b2003c04e83690a760fac00c86bb0e8d0066007847b077e0234007853b013a0d9c1b08129071219f425d84851602048407d80f50bd217ec025858d0f8a1f6408581b90c2e006408241b980560b740dc81e10fca219442f8833045b25840b3876083c3042c21e41b98216218c00c883881eb003c1b483eb002212ec046804b1ac22b841f2409d877e12ec046853b001e1214025802b0ac628c42b385e90dd617ec50a858d08f602740dc84870cfa118407a804115f637341ba807d15c21aac3da87b70e5218cc4e6838708ce157c4b08874837314ec632843901e2121c580409d801e027424383fe813b15bc00784890a76023402584870c4a39dc0068afb165602741c5826f026a0ce20b3c9cd0ecd04a61ff862481eb003c2b18a310ace1bac50a80f50709041e00785650ac604341b08ef6811b0234007409d801e319428681670c4900ae0dc81e1077e003c015808d85b20274083402b801e121c00781e10b1e121411687c5037200ac2d884890252012c26c85fb0b1a270c3dd86db0e6e1ee43bd87b30e661ed4319872908f6009c570800d011a0afc1378759066b14ec19a44d9845a1f1400781e1090a06e401585b10252122423d804b077e12ec5708b9d0f6a1ecc3dc87bb0e5218cc399877b0db61cdc046800f09120afc3ac853b06fe055a15fc5970c62227a116c22d001e07842c78485037200ac2d881290912003423d804b077e12ec57084fb0b1a1364355864b04de07dc3da87b9057e379c39186330db21dec781812d0eb2101429f8509094a081412d87ef0fce2dcc6cc87ec8a1307dc37586110d361ac40038c1089b307841df81b90976136227dc00f0a7a17ec2b18c8d06c2319478e44bb801e10dc2698027170e12ec14584fb16fd13662c781e1037200ac00784850b6211ec57085090f6a122408584d88a1316c4007847b009636147b0853b03f617ec1c4856289b3003c2448baa895b205c24bc62310410e1e3f78897107a014c3c8422d801e078424281b9005616c4094848908f6012c706878102c22b847b087b50f661ee43dd87290e661dec36d842b011b2b843e280dd07320e1c16e822d0fb21cdc769808d092e2ff2252ca1508b23dea223cbab0e7d10f63e180199406006439641298b62003c23d858f090a012c43788630c2e217c2cb886b10de003c24487e50252042c4198053130e1dac319872f0f6a08bc3558121173d00ae00781e10b1e121402581b900560c44049856f0d7612246228c23090e11ec2c6824b1c3614ec0e9812107ee11646d887c515c216ac2dc87b50e52344459085a30ff900ae00781e10b1e121402581b90862121c70d834905fa14ec015858d004e0d3423d81d315c20fdc355844f0f761b6c1c483a18f8a0bb45c983a0869b0d3440044318912003a0dcc1e103721f4c007804b0d0e20b42ce83c3890e20720dcc1e1001e11ec0dc42f785ee167c54942f79026165446141b98b1e010c007848500960bdc24384891a461cd4006827b078610c42ce88b510de227c4618d6303722112218c87910be21d443e8d63037220d21e1c7e70b3a1f6217bc2f711310dde327883e85ef163c0218869001e121445786950c7a01243e28487091221ec3f8841b01b213e43d08b9c83c3003c3ed867f03c210c441f843d090e11ec244887b090a28343f880d5098a193a06ac67f115e22f420d84f906ee261c223863301aa1ddc3da8d051a060bdc5b083c288d3121c39a443d9cb610f4218827d8cfe09f43f88277107e003c242864f08f6226221ec00f090e0f4403087348863396c007847b090e283421883d10a3e1cd2218c67f001e163c243887b091200343f8848521a2099c23d8429117a165c45c8183037110a633f88af03de099c0078607098a22e4434837901b238bc32a839f09160ba479688bb0ad622921ffcc65086a04ec2c441fb825e31920f0c00f03f61224709826304f6121c1d581e0864f1224243800d1512098c6d58c1883f7) (ReplayFast.packedGroup 6 0x2d9c35587b50db215c41fc83c083230ba40078c4500921f145628f831e5a0bb43138cdf0242072c48887b70d5611ec30b418d801e311426b88670092105a0bdc00f090a038c62280190056063431386ad0f6a1b640bd847b001e121c09e417b801e038c0bd83bf003231140c6862700561ab43da86d90ae604843dc877b0c66078c0cb819110ca218c3f287610cce10fc41941978092003c242843709a6078425a8487088213c40dc8cdf064906463de800f090a038c0bd8019188a063431386ad0f6a00ac36c81e315c215cc09087b90ef618cc0c8848703721954192887709de199a0c8c6270d5a1eec36d8dc30f7d06360078485009621ac0c6847b1d19063602587b90ef611ec2438e530eb105ee0078485011a00647cf808d09ae003c23d90a50caa121c2254167977a0c2a09bc79f12c104ce461884510260ecc84040e3801e0edc23d83b501c503ee35d848901f5038e0138ae100961634046801900563efc3da86d91cca1f6407185eb0801038e0158ae10afa3efa046c04b077e003c25d81e3090a023409986bb02f604cc2fd868b026d02360f183bf0976003c2428ae1011a012c00c802b02ce038c0bd85fb026d05ee007848709122b8400c802b0b1a38a47df87b50f7218cc36c877b027a097c29081b881c71aec0714167801e121c242804b0b7e1a2c21587810f8a39e4714816701c737fc071416786a61ed43dd86330db21b6c0a98ba1143104f67b98896826f14f47aa85e5026e13ec61e41338e02003a091cc6508c104563138530820b00541c040ff8122048a060c53d007b024422240198032169c01e80c081c7003c35181150d4100f600c800f0862169c348868b0b6a121423d8059007a038c0f880cf1b8a03ee07486f903422852071c00f08f6016419184850cfa113422886f904360af4067403d801e00642d385b5086211ec02c8691064616b434585b3007a07c4024804d01ab03fc72f403d801e11ec24280cf001e413422a8dc50bd200f2067ca0d0f8a033c33f8e550279033e3f8880d107e38bc0eb405989fa13cc632403d8f8a003c24280cf0b1a1ef401e88b5113e089c739886e807b00f443a887710f6200c42f88790ec2059c513403d805600f402c8897112a218c4038cc5092a0b52067c0fb10790166029805910ce21944b081671849016683b872b139a25844c2880a807b20fc3278898803305ec02c8019001e121c23d8133007a19ec632858908a203c410e403d803201640bd81330d26018400784870912003423d8a0d090a0efc01e845908ba1b240c680d50ff2211c0678e55130e0bfc25a863301c61ed42a18104819f28340078ae1019e0c8c7bf813c81ab19fc43d87f101aa20fa067c7f9108e22b402981971e6a033c15e835e831b0bec0c18ec48267003c244847b090a09dc133827d039d03fe007847b141a12242428487055219fc1bb87f0807b01640308693001e121400c86c9007a02e615e8590807b003c242847b077e01640bd80b9090e04bc244800d0d26018400c86c9026600f407f8ae103062834015818d0a8617bc2be8ac2831b19f4637869f06ea119c31987b51586274c35540ff80c2003c06f8fdd0a8617947bf826d13c630f407f8bee817305ec00c805900c2397c349800f08f628342448485090e0efc27e8323046219f47bf81f30f8a0ca41ba86c9031a053c17f82cf08b608846bf8cef017216e43da86330b9a119c33f8e54831b28345708467027a18cc33f8aa30eee22bc4cb887a82f7016400c83bf001e14ec13181070bd211ec2428489031a19f47bf851113c231bc3e2832906c20dd45188567029e082466683b5001e098c031802b077e1b2457081910b561aac3da87b70c662734233865702f6225a0c6c00f089e06320b4cf47116d039631f85e68037007c00d80e4820b16343554089902a01e634187fa80b3384c00cc02b001e121400c807900b2135c218847b214a01cc3498487001a02242f4808b012605a4082416b905a1a1c31e4105875e026c07a87610d0e1f7a060c2d70fa502fe238880c8117003c24284d708f642940398693090e0034044824b0136012c142812f05c2022c35281a7017e04840d483b101bd02fe05f816a8117026c00784d3142a06a40d08cb48113092c04d800f0d421a8c27184d3142a23dc0d481a3033e32d41424073a14a135c04d86bb013a1a1c02dc64f0fe101660078489001e121c0e280c100320ae433e8089018200640e282b90cfa31bc03c81f306520d1402487c50086003c242804b00560efc116805908c2011410686a70ce617a42c68ae114460b7407d82bf0c8d0166007845b001e138c5f084bf077e1214060822d0032071415c867d00f207cc194837500921f14021804b0056022c347869915c2088403982dd0b56016410090df0bd6016a045c049001e11546e285e90096163425f831f0f8a00ac1008617020a0bac045889706121fba045c22701161fac403887505ab073416a420180960b7410083858fb20d9e20d840f12c10afe3da87b70e5227344b082908573003c33c85470a8a0c8c75b82b9142a1a3c6a442b9801e11843478c490d4108c600f867d19e21c82116c049001e134c01384b503c2150c55b8ad0838b0124060801900960efc007847b090e04bc11681c509a6037c25a854315a10716025800f090e010c024807908f6)) (q (ReplayFast.packedGroup 6 0x12c3ec4019811a1f6c046801f00b6254400c83b5005619fc43d867f1cb642a40078485115e058c27c86550b16133200fc431076a016c04680190056003c00f87e1108e210441a8683102e008c2428cf9107a20cc06c800f090a1a0c40b8cf9107a019c23d883880cf1a0c40b800f0caa0ff424582e901ba18b441d856b1085008e007802318ca016c00f8019076a20d442083bf108a078c41c8d55138218ec41e84f1212220ea011c05b003e00641da808d108e1a0c40b8835108200ac0078511086e10d441d883906f2008c06b884280470ed402d801f106a10c4007808d108e1a0c40b8511086a20e400c884106f215040068c190ffa00ac1df81850bbe187c05e401f8862023400c83bf001e007c2a08e7703f210d40118185191a05fc2ef8f550bca437c07c85330ad20da422b8453002e02b407b826b05be059c1248c2f0636019a07bc1f909d102b613389b68047003c00f8e77086a10dc1da808d003200ac07b80ad0046041c1338451136d04261878704820f1634341800f103a20844148379090a2552056c00f04de0eac05640238b6e003c242801f1cee10d41da808d003200ac0508267021a008a07bc8c5119222847f680d7115902860b480a10d06231444188a11d563954586401f803e0efc00c83b5001e319423d80f7011a09bc1338089005612140b480a10d062314755819281ef003c29e81850c4a177c57d840d072d007e0078019076a11ec046802b003e16fc1d580ad0a7a06141bf8562815b003c24281691cfa02b40078485118a220c7f682da803f003c00c83b508f6319404683bf090a03dc29f8afb06c2277c33e89ef072e2cac00f840d0b6e2b3c73e40f7801e006423d8c650dbe189460e853d1d86041c2ac8ecd01ed041e218800f00320ed423d86df183a3b0c0288c650c4a14f4242808d0056118425f80f70aa63afc6cd8ae1021204cc0838125118904ce5ae8897161a22c2092c019076a003c218847b18ca189429e86df183a01447618461097e03dc75f8d9b0aa60a1c08482b1020e230444d88a7184a199c3b185cb085d042600788750cba199c4f94107983a30bc0078485020e003c2428ae116321f62083ca4d15c2041c85186e905c5041e1bc8141073e21b207bc00f090a0ed40468019005605a407b80ad8d06028640e81ed02a101ee75b807b1a8d016e0078487011a016c05082791cb610c400c802b077e03dc34188290fbe20740f1882106f2256c3b389111c6e0f2c15d40a180b6023400c800f0142121c05680f7811a1f6a056d0a91cbe003c242867f115e21ec0f18d5514190286007848500b6028411184310032121c0068c19101611ec4098803101e3554403405b8142023402d84c5011233e4056405b814210c40468019001e078c242805b02d21f6c060c683092e206a02dc05b001e12141da800d058a1f7440088071ac6202a02dc223001e283424281cf0cfe016a056c8150cfe2032050c2230862023400c800f029202b405080f70cfe1a0c08383b50181041e007848703c6041c67c90a90fe22834084887a820f190c41440f7801e1fe44628487110604240aa40a18862023400c802b01421fe44628257024a078c4508053045e1cac48884b71331028607b80ad0292088c2188019001e19fc05088690a7a061414480c188f6062a050c00f08f61a0c07b81490862023400c83bf001e028446187f3215220a444d853d030a071c24285e510fa22c40bd80c1114e1d8426189ab17f9028634180f708620524111808d003200ac1df800f02661b1c050853d030a0ed42ef85e508ea187c55d817b020e18ac0d88ae0814319fc8658a0d014205d45424133801e121c0078475035e09dc2e3853d030a17940bd90df08be11742b440f78056163407b89990f1e1cbc0928431011a003c09987f904ae08bc029815588f62282099c02b0b1a03dc4cc86d90f3a10c400c800f02661fd424283b502f904ce015858d13321e3c3978257024a01c411740f78b1a023400c802b001e231446088c30bda12141da88b110fa106c0bb40e38bda26143cc8315083902b6007847b003210c4111800f090a02b455382ef01c606ac4c9872916b61ed40d68dba81c7088c0928d830fe6358c44d40ad829200641df80ad01c614f40c285b70a66179408387a881c702b42188223154e0524046801900560efc0078e5b2152049407187270e561ccc48889990aea187c1ba81330bf217dc53480451cb606343e283110446003c17780f70cf231bc2f3869f02e60d64147847b056a055207bce5b031a1f140078ab501ee0ac4114847b051e05cc2f386770906033a07bcc35043e03dc67785e6831b07c44998c89186904ce188800f0bbe178c33c85490a9605cc6778eb7043e2a3c15882ef051e1f140c38a79052a0654347869114b5038e09281aa815b10c40468019015a397c8548223154e1052056c08d0862088c553801900560efc29e81850bbe179430f80e3118a232c09280ad1331038e0b983110292088c00786830f8205ec3e28133039a038a0bdc1f103121012071c2b50e79026e40d853110410236218804b0fb2003c24280e3011a00640bd818d0322023400780e3188a236c17485c900960064015841903fe0bcc17882ef013607dc5338a1509660ebc27b81971172028435587b50db215cc090868f0481065e01586871052) (q (ReplayFast.packedGroup 6 0xbc01c80751ab207043d988f50e8628fc1ab823f046e021c24f83bf0bce187c32287d480eb00e43ed804b0b1a3efc7f28e330fb206643db8425139a3eca01cc7db00960bdc31e88b90b322032017c023076e003c0fb87db01fa19f421a850f01f203c409d80a5000a012c6d88039090e36d427583950d36183c197843307ba1042011c02f04d6003c03a802302f20edc0a680510a5200e42c684870d2a1f3c23d866702fa225c44d889f03ca2c6443a4039801e07dc01c853d080a06240e04075805e049c6d3402f80460edc34a87cf001e00bc04480750662432c261848918a603640f18a0d0a3a1ddc3b98633062a30a43418e8d00a21c2418e4089805e0edc011800f011211ec081410d8e860432081c7cf02fa040c3da87b30db21d0c0868b5b090e05d2086c4c30213006424c410382fa1a540ee86aa811300bc6d3802f001e099c2438103011217dc64486188207003c0fb8ab500460edc33b854b1f3242bc23d835f0a1e0e54644810300ba1c0c6d283c908461042081c1f70e0a0a5c77a4089801e07dc33e817b09521e5c0c98704805f008c34a800f03ee00bc01c853d06761014081810d0a6500be34a83b700461f3c007802f090e1b240b08e1b0112036c46188c1081621f206dc7cf1c36022427b84c309123efc3dc877b01b60dac46340db88f61f3c70d808909ee3efc3da86d912de1edc4e686351432079c0f64089916a219c45988b1101617b408a847b112d00be1db800f090e1f443e784f70046003c044823308f600ba044c00f08f61f3c27b84c3001e16dc24483b7004607dc0448267190e319460e805100f630bc10d82c7191218541b4846107d2036c35586af0c3e0ba433781090366039a06dc7b50f7218cc3bd8c2505c5022601187cf09ee00be3418829005e1e9431b402b8d2a1a0c0508089060a00aa011c3b70f9e003c0fb81cb090e169c29d83ff01b60a2c0e780230a3e078c0e983f706c20522011c6950f9e1b242c690d108f6008c3ec41cf83ee003c24385a707fe0a2c29d80db04d6132c0a6858d08f601443338897113e201c44e887507e6102a0e5c1cb1b4d07362c681d70399072e1db8695001e147c09386c9091211ec29c805881371f3c1078667112e218c44c880710ea331444f402380461a0c17e402380f21a5404d85ed0045026e341809a8207003c0fb803902f610140e08102837f1e5c0df864882e70b2c6208a3682c71aec0b1400380061aec01383b715c2012c7df87b30f261edc4e6807703ee01240cd81cb03060ac43dd86db0b1a05cc07c82950482092c137827109620c84498801e8307012c2c6802703ee0edc35385e9030605cc2e788c7090e184a0c1c183054d066e0028439080a0d2c091c4e108c101de01383b715c2012c0018fbf0f661d0c28784eb03ee12fc34e84e3014a10142a6835106aa048c1ce80770822121c21941238f9e021c24d4003804e07dc0b18123142a139405282cb080a1a8c2a6819b055a109c0014123804e0edc570804b02c63efc0e784890b1a07dc02486a1047217a450e8487003e075c0f082e9024507b671c847b113d05562d78154839b163462390a48247054413781cd19d2048a0f0c7b7139a16340bf900083af1edc4e6806909ad073e2c7869304de11a20e6ccfd19ca072e2a68404838f152c6754119857a07c410f821b04e60462052c4e50149070e64483690ad2043410b8122832707dc1978193055d049e17c812716de031446e41bf83ee06fc0e180a3054e064c12441c583fa410a0e0c5e50bc22ef42048cbe836f00741dc88f11d4a0abc5f4901482df07fc269816f11e20702041c213010505be269816f0d360ee20dac389075223c2041c3d70a8632f46048ad1068a020c01041af83de240a023c8b1091e1224004887d111a229c34084c109ee2314024804b10ae011c46141178a8219e43d4811706b60412095c53b0b4e11f409586c7083d06b61df8c8c83070004156400b8016320c6bb40f5849e2002064c0f5113100ce1328481019100be0fb86af0d560ba430f8d3f145617cc2ad853d051617844698033030e00bc68d41798d8a2d1a077c0af01dd058e0bc82c302c504ae71e85a7090a04aa0b6c26f08c603dc0b3816d023a1c6c66f82e90805029e13f85b50306029a0d4c50b1609068e1e983c51dc5068602f84a2810b1ddc3b98633062a29840428c46833f187c300824681d709ac24284211b3603aa0cec3d90bc5065e0f882bd1efe123479541958afe14ec2d384ae832702ac0624191801210dc68a418d80c2018c13e40c18d2a03040b4418b901613e4403417f80320b9a04fc091013d05f63e8817789f21f32034c06912c2200a0bac87908ee22c20b7c43709a619cc04b8bd9071a0862052c4e3142a134c47980a50479059e0b6819d02dd05965f4851282c709ac0a682f9074e37e20aac1f70092150c1c184050c0604ec0c48ce082a3099417d81b6829314ec2db8487025100fe08985bf04f605b40b881b5007e31044b1895282831b6464a41398d3e23c2099c1f11801049629d87570ac902c65e583690161041e12b805513222ce205ec5b7027102b633f8aa310d2229406c846e812b17b41b3408d906a1f9c43a887903b2217a033c8c511621fcc4078e9b10d5016e02582670a321aec0748165012900ae44186831039008e78788c8803f) (ReplayFast.packedGroup 6 0x121c0e840298026000c00282a305422ad40008c651d4a009400380c71826101414582970052178c6c68017034a087c72d402987b208ec1f18460802700141508001156a31941458025052e31147958e5a800300141508ab505462e3c2a584370002004c1a18029188a325c01582d10c7e061403f402b971e10d421b80050f9e021c49983bf090a2b8424f87430f663562014c00505462e3c21b82a1156a152c063800318260682002c2e900061f0c015802900ca2e3c2a5818906ae10d404b80a502b632340e38e8b09520f841ef861f192e129c242804b15c21f6432486b502ae1ed43db8729139a02b400280390242160c6be80bb19e603d411540bb9036207430d87fa800b2e3c21a8005125e121c1c840ad971e10d40018489070d0296032835711ea2e3c21a802900561f3c24287db02fa35643d9810d02d1025e0c482290ba9019623d8065156a0a7c1498549012e00a401587cf05d2029424281ff15c21abc3d98743015a02ec25f86990bca0efc24c40bb890a000c0ff867316fe02ec03940ad8186122407640a5812e00a400187db0f86121424480c080cb00a423d806518ca094400180a3890a07fc24480728143012c72d4097812e31143ed8c9700522ad42a483d3053e179407281851b4d025e622806598ca00a41288e5a805307c455a8065057a3cac1ab80291f31019601587cf00921f6c174800300ca19dc632843502f60d5c64482c70956187c35687b30e8602242ea8c8d03860efc242817d0932130c865408994d217f406a406583e22ad40018b8f1efe27447cc8ef501960194609808903020a5461a4089899e178c6c68c8880cb17742678c8907c60f84230402b800610dc00e8b8f00ca0c3401581bd099e32241e78bb080cb10dc64b870f07aa13446cd84bd0582060449282ad0cf241b2015c01d0006017c609802b129a121400e8eb2805710dc5c7816f0fb6366c81182511b4d000e0fb800f000610dc00e802b156a12cc5c8828b09a613242688d9b1d4a1f6c814818109ea432c5eb80a3055a1224174802105623224304837d063a2c44506402b8112099c00180270fb6369c00180270fb6003c24281f7086e19f429d8065076a0224133847b005502260078487001e11ec007800303ee10dc33e848500ca02242a0853b0a7e082c76180970d26028422c80cc8143000c0fb800f086e19f42a0853f1d4a0194013846109a213546cd8ff706de1b2430a89ff03d6045a04bc53b004e12142c785530141022600180270fb601940078437011213f46d340898006009c3ed806507a214aa032c003004e1f6c007801d03ee121c137870300ca0ba417c8075091211ec349800d090a05f436480891bae3c843b98097097e366c17181df02e219fc08880a510f5025e032800f090e09bc001807508f61a4c24281f7003a1c0c244800d011210dc33e897d01fa0be401386c917d2025c752853f0136066a052c8b906ca22ea04dc7db0c122834214842c811308fc61781671fe901d62df85c30b6a07d2032c64b04de000c0fb800f11d633a412180e708f60ccc6174023a196182450690a9015a10b2001c0230fb6003c0018065009201d403bc48902a101d6007848900461f6c025804902c60194007800302aa16340f190a50f9e09747568c468007019400180230fb6012c1db87cf001e07dc23d8ae100ea07fc03b84bf0d3a28540c08a67055a0ba4043828d1d1901de00780230fb607dc001806508f601d455a83b5080a319403b86730d4e3cfc281846080ef003c23d80230fb60edc0018065076a07dc03a8ab5072a07fc345868f091200342878ae118ca058c02588f300ee30740288c2f00ba3b0c04d80a30042118430f83c907ce104203bc1630092012c325817280eb003c0fb84050092012c2a6807703360b3483d4065801e121c01187db009607dc007800318ca0a2c2c684050a7e14ec215816300920edc23d8ae11cf201947df826f0c9612242df87b50f72142400684a50e461b643bd8de714a62864090875912be15e410281ed04b6165c3f3406580461f6c00781f70006101429d8c650516058c1db8ae1011100be40388750c36227a001c0230fb6058c02583b7001e07dc002802f0006150448a8ba3086a01942438075011206241d281bf0df502263ed804b076e16340258fbf0f6a1b6450c87b7139a386c3ec813d0a5a0fb430d87c880cb121c2d38128800700bc00781f700461f6c052800502c6012402583b70f9e000c0aa85470afe163421a826500ca1f640258735039a02245734065801e008c3ed80030afe151c0aa802f009616cc1838721060601940c98f6681134294094868d0c020912001c02f001e000c23d807584de122407b400380461f6c02483b70f9e135c27b8002807303147928923023d000e01187db02c6012446d802f00461f6c02580750072022400187be818b152c0e240398f6e27343d98793001e07dc05280490d4e00e4301854b023e0712044c1f7059a0a5c062824880eb35647df4003805e008c3ed80490006152c1ab8f250389000e01187db02c6012402581f71f7e1ecc3db87bb0f26273436d803905620b3400182af05d20a6c12c83190fb1000e00781f70202000c21a867c8073003c0fb80a500961a9c50e8182805f008c3ed816300960edc3e7800f03ee048409d80fd01f204b433e8ba3086a)))) (q (q (ReplayFast.packedGroup 6 0x21ba011c7dd0ec2201a00bc17d130e225a003c00f000e0124242847b0c0e16d424381fb12f609ec05c86c8800f16d400784890002001c242811b04fe131423d8487001a07ec00b853b01c21084010804d036a0eea010c0010fb616343e78ee1000600e43e14017800e004e08d8e5a800f003c23d80068023146c28e841b006d001e007848900061f0c00387db090a0302003c00f0912000c08585b500021f0c0258027090a11ec2c6800700da1ed439480970242004429d84871c061c84006868f067100460018072800f003c24480030b6a10ac0454005913a227c44c8875037217ac2ce81368003003c0018001000a187c23d8007086e1f3c6328a3f148e02ac04384850022311446f8ba3191a01b41df8b8d0f6500462428001000e31945238437147e02ac04387cf08f600143ed8011002e004c646401797ce369a009c17d0c3e0efc1fa849e8023121423d817d000e10dc3e7800118ca291c51f80ab010e0624002861f000604cc64486ab0f661d0c04481ad093d001e23d800500022e3c00b801111e2094478e8007004a3a942ec82a700261214010802309c6396a011c8f309d9008600187c30092349c08c84890c51004e5c7801700220094128847b00061f0c2448461090a121c1b680150026012408c862880272e3c0088489002e3c74243800d08f63a940028099090a2b843e7800111e2176415380030a863694128861f0f86365403281ff188a1a3c345806d00ae254c3da864121ee3e2c3a6880b100e272c4014011802e000455a8549054a00442f283470026312c5c04013802e2ad41528549002217941a383bf171e004c0f88087090a048c3e7847b000a187c25f8ae107ea1272008c017156a0a940f880010022312c46f8be71cb5004655a81f1002e004423080a909c1004655a835d06b20d8400888df1f5e2ad2008c0050ba217a400b81f108f6187c00187c300222f64047848509123694570861d188a1aac3da87b70e5218cc4e683870192191c19f87d8802f2e3c0028001000600a455a81f1002e174c2e882ab034e08a447a802106ba0d843bc861d023a24a431c86630cca19840a3869305060752010c461016a138200bc001000a00a455a8b8f008201fc00b84610046121424480208047017c0ff401786ba008c00b4021890e004c3e7847b02fa000c2a4802d156a07c4002861f000212fc22c84ed020a23fc1e68f5502720dd401080d30d561ed43dc86330ef6298428e889680ff0004002802900822ad40f884e08027004c472405f8d3a28540c082aa8083000400280290a922e3c23d800300be02d405b8041015e0aac0db802d030e176c22e807e812f06ac117815d10c500860be861f0f86143c06880210c7e1aac02b8a0d0c1a10b203fc001000a00a455a847b02721034242807f0041017e00080050052017c1a385db1896118202fc47b0006000400280290a9212240168485171e179400987cf156a0a647aa87c30a1e017c353846106c2187c032ca0d007300e4333405f88b202cc09c80d1126900a6478899d1e39008e33c88f1068e3c8a002c47b000a008c15288f10cf200045158013030e060463280030052177c46983cd07a6005c0108485091200b428780d1016602bc2304029804623c40328345000a061c02f802100520a9433c80011456004c6328003012e11842428489005a03bc03f4097804600140c3805f00420a9433c80011456004c0c0800309b60fc400b84890166025a032c0050bae008c4788afb00c9025e016807f8a1e0342032c02303e2000c0518e5a80bf00142eb802311e207c40008a2b00260604632805f00fe2bec34f8da706b20d74032407f868a0e2c2308185142a396a032c7db076e012c2878ee280bf008c0f8800300be12140ff85fb11be0104039405f800a175c01188f103e2019454c805e80cb17cc72d4029800a008c15288f103e219e40008a2b0026061c0018c45090a143c244802d0052117467280af01a200841e985df00bf017c09c40298006008c33c8001145631940028181002623c42428489005a143c15281870052118403285df079a0f4c00b90d3004101960008a2b18ca00a42308003004619e40028181002623c40f88485091200b42878c45054a061c2eb83f10272005c05980d10042017e1c581851cb500a601188f103e231141b08e5a80470004515848900063194145847b090a008c024807303fd008e243848508f600045158489005210142a18c650516001400987db1b4e2374011403980a62dc2014c005000228ac20285430bba2ad400981870302001c04c8017004211ec01c84db07d2121c0144039800228ac202854318ca2ad401280050302001c00b847b030e026401085dd00261184242848707ce00a61ca850f0821004e0c38181003a37546cd8021080e2fa475382a5198d00160008a2b000a004c33c8e3111e1004e55a8ea5055d00160008a2b000a004c55a8025055d004e002800103e223c42448ce517061542002c013000a0fc41f185e2800b00040098c4b0009004e0008a2b18ca118424385a103a100160008a2b18ca005c0098f1d1af6051454c800508c1004e00080171456319433c853d14ce00ac002c48509d90006001800505420a8c0638ab5000231947528025000e0a2c0098c13005600a446f84e300be0672014c0030026017c014402b88c2) (q (ReplayFast.packedGroup 6 0x11402483b70f86306406e86471d1a1ed43dc87290ef60a441648627004618140dc402382ee012200ec0010f8a000c0258431008a01241db801d0f860c7c06e801b0c8e14940c58e510046394a00ec1ef003a110c145401d84ce42bc01b845101ee03c47664003876e11ec0be8003000210c40228049003a08945008331141a0d4c21687b90ef61f646aa8758800711ec3ed8431076e017c001806b0f85017e02283b702fa1b24218800d003a0b1402f87b50db218cc39485c300ca01ac3e18a9d0f7901ae02283b70d9210c4006801d00d30b1404d4065801a012443587e510be21a42bb83790b261f0c239816c80bf011400087c5173a2a94357886b10c6217c43482e906f2164c3828cdf00a2048437b846c803b0edc0be804500021f142188049003606443e7801d00ab1f6c02487cf008a00043e283b702fa019c3dd86db0f721dec3da863309860b8c6cc81530fce2df442f401b8002037418f801a809f000402283b7049609ec13381e301ba05f400dce71003501160f187cd008a003a023c071035101160238055009e0edc21b80010912012427c84630f8a017c2a181af068219f43e18a2118de1ed43dc87290ef60a4403184bf132e0112031c3d7086e2e1c041405f876e012400080df004e17bc2c68f0d090e1edc39a89cd00d2397a02ac04f000212242318049076e1f141318063013e169c243858d004e3c343ed86c90f6a1eec86887290db61f0c18f81db011a01547c684dd0fb9013e02787c30f9e000424480490f8a1b4c3da86330ec21ef2027c04f0a86122423181ef09e609b2027c48900e2013a023c04700c1013e3e78049184a18cc3da804f0c0e1634623404f88c6013c0f7805909e614ec202404f8f9e0124612876b0e5e00043e287c3063e339c3e3404d80323242024c3b70fa1011e02587db04ce063201bc1ef151e01ec60e4007800e2e82011c627009d008600087c505da370a00ec6210f8d006e00087c50f8631545828b4518a1001e3138f928007088c43187eb04aa00043e28863056a225c0be8b79161e2882000c003123a008c00383b703c60004025802700fa04c42c687cf097e2b8417486b50f66002e3a18108800f002c3e383b7000e104c3e5807d09fd001e1db80030406002c0f180010912121c00680070f8e09fc2628021086e007406f8075084215546cd8ed51b36302401b8280800f121c24483b70016078c00380010096006c13f86bb00fa020452a401b90c6185c436886b10de32ec42f4003876e006c02587db0d02001c00181e30f86008c26280471052207c3fd84870912190a023c04b0fb6078c003800119f218bc2c785c10a55008e00587c68037002c3e380010b1a078c00380030f86006c01380490f9e20844128e79188e123c3da87df0c661d8200dc00100462a1c02381130035011e3ed868103c6001c0008047207e432c50684870af5011e3ed8681076a011c3e58437032d011e00081e3000e1f6c0be8fbf0f721dec340858d00061f0c1f784890c6a015c70d862a80471f6c34081e3000e0004011881e808b121c03240258cfe1f6a005c311000e000c0f1800100161f6c1db804b004e012432681e3000e002c1db80030f860bbc3ed804b1d1a1ed4394802500e22d8a012c0490002012c0f180070047121c73c400b856e002c34180030622078c242805e80170adc243831100061f0c17780470f6a011415b80010d9a122436c800703c6003460c800b0b1a386c2428fcf02fa0092005c00300020114366800706221f0c15b8489001a30640f881e3090a0104032804d0622000c3e182ef008e1ed436c8007008a0adc00086cd090a128424481e30f9e002c1d6889a80171b6400384850006000425084890c66078c3e180231b32428c00540658c8e21e2011c6d90c66166c01184a0808b0c4400187c305de0114023405f904a122404e400b8622001c00181e30f8607c42448041001630642438fcf027a358c30582bb0fe5013621b801d0cfa1554035853f0a45011e34080070006078c0008f0917f612140be404580061f0c177800703c600043da87290d060064023804500de095454e907f1136428c0bf40479a7e0b9c4154045801e000c3e182ef000e0004022817f076e18b402387f2808b12243fa4041808a12342ff40398376201a012c6330649006e06f87cf000216343ed80292195001e001800f000e009401c85e90082121c2d3815706c211ec29d812503a6006c09f4041807217a4012800100061f0c36687db076e012c0138a551a1e1f3c26b84f7009900e601c85a7001e121c29d8025000e065421a8589089e0fda01cc0250142000401c802703c616341db8025000e003c57086ab0f6e27342438040809b063c38540418e6a112c0a5896109ad00e60128e5a806f2e0c0b2402d846a22644c387f0804b003c24280490fb6000c007848903e200043e18025057a09dc26581e90b1a01343e780290fde00b410386aa805b1ed4319847b002d00a627b810d1605009602487db0006001c007848903e200043e1818d0b1a121c01480250f9e10dc00e804d0afe11ec1b8854500d6148a014c8b3116a219c405834901c50096249800f00921f6c001818d090e001c244847b098600042c680030f8605f40128211005217b4079889c8053084408687630f36008c19e8068804b0d3442f886d012a) (ReplayFast.packedGroup 6 0x7243e1889f112e0bd420d8f30803b000c004800f090a09dc00d80010f8a118c1bc801d05d20bd43e181ef19be090c090805108d618cc3da817d0026003c242801b138222d400f8593099900860018009001e121402d8042803f15b400980030012003c00d8d55150a3efc0588812803b006c2318013001e121400e88b502fa270200ec6550035004e009800900061b145008cf9001e1224000804b090a11ec11180ce8033095c28a401780a60f1a009c01300961f6c001800904ee01843628a0119f2003c3e181910a5d004e001800904ee01843ea800f08f61f343e78003001218bc2c7800f090a11ec0be827700c2006c24486c5140233e466786330f6a004c3e1803701ee04842664013801e11ec242817d00022af43e240098012003a008c0170fdd002600880090006004c00880a10fb2004472d84850022006c1cd8735000631142c6801909ae0cdc28b801b104e3f2400f401188f6000c00e86bb0012006c1cd812b02d2000c00e86bb0fb63b8400480030b4e14ec00d839b0256122400e86bb0fb600843e186c5002201e434187d909ba106c41580270f9e0214682402182fa002400087c5157a1ed439486330d0620843ef84c715b1007600180090b4e107c544801b073611ec29d81d302421f0c666824b025600043e282f51a2205f41de400980360e6c001801d012600243ed8021098a12242c08023090a1a0c05e4023800600740498e5a804300ac010802280570b9400e4023803a006c011802b104220a46aa882c8057000c049891c804f10dc00080ff0122169414e4023803a000c04981688043160400ec4490f9611ec00e801b00021f1401087c305ea008c3ed868310421954414402380021f1401087c305ea11ec3e7801d09ee006c1cd80030096311424487d90b1a106c35580570c821ed431d859708ca18cc44e8a1b0b6217ac016402180060084622804b0f9e007427b8fbf0f6e27343d987430ade163c2c686bb003600643ec84991bba2582010c00304d611ec3ed802102f2396a010c01d0036433c7798d551dc10076224801d08fa11ec444401d876e1f3c00e801b1162225c459837901ae22c400d839b00060c4418b85970b52202a00ec3b70892000c4448825188a247200dc96b001d0046001826b0996118c24485b50e7204d4097800d04d2029c075832d0a1a067c3e7400789e631944f040038f8e000c002c1e30045000e00280030002001c0f183b708620e62003c0050f860124003824d0002011c3e2400588920014001804900021f1400e80110036207c430888d05661204019847f0fd22c9c4028873006a1cfa00ec005000615b402480010f8a11ec40f886100121f3c1808af0802300443ec401b88f60016002800e800f000c3e040058022000c02483b7000e121c00d801d000a206c410882d0b8a20742cb841b16ce0c4a002c0110fb2122400e80070036121c008800300920edc000800500421f3c01384d3086e027c015839300c900ae00087c500921f9c42f88751f124362010c0010f8a004402484f700ca1f9c180885e8037121c244800d003500760038487091200343ea801b84de004400185b5066a01da003c01b000e1f1c00887d900060edc00087c505da3a343dd86db091e3b24584880f1006201c0c589c0800f1f1c00187c10092001c27c801b0022012400087c51f222c3c1d040078036004400180010f8a226c4108863100e001c44f401b8006121c00d85a70a760ffc0e983f706c2189200dc4890006396c34a90a500021f140088003009213e405f841902d6236c5d986af1c8e1f7a008c04b000b384c001c00f0912078c00883b5001a01141db801b0006012c03484908007000c02280010022008c7c387b90ef61ed436c863300360ed402483b70b1a286401087cf0056001443e887b10ea348c00e4005800a333c3ac402b802209ec1da800d0b7e321c01f402184f600c41d580de803f0cac4b0401d89f2276c1bc87c8803700441da801b0fb6012c02f401b808a00441da800d18321a5450680010f8a012402287c30036000c00883b5001a30641db808d06f2007443688690b2603747ea401d8d2a0764304401b90d61fcc0ec889a802300743ed83b7008a0ed400d81e302fa000c101804900021f140088f87009e019c0f787bb0db63e3400f83d1042a00e41cf83790fce2df4401401f808a000c1da801d0fb6006c0f183b7002200040be8f870f6a1b643dd86db1f1a007c3e280670c5a01540188e4d0cfe0484282871b19be140402084df185e110414386d51b020d8c1ed84b8803f163c2db8e6a8037003c23d801b076e0074364804500021f6c00183b5001e004413381ef01b6434412981b0803b01143ea80490006009c3e784f7076a01140258e1b0b1a00043e287c71f221ed43db87bb0c661b644e686db03c60fb40178d990fb200843f3401b808a1f52001c00f090e000a008c3b702fa006a001c47b0002000c0258431008a01241db801d04f6017c0f783ab156a01ac1a987b90ef600443ac886a802301240228003003a10c4025845500be00041db827b075607bc55a806b06a6007c3dc877b001a189c0328f8910f6338c69186450022048425f80f719be31940878eb700ba11046ad868b04ea00aa035c4f115be2e8c77e8f9906f5019631383530f6a1ee40a0877b0371017e00087c5001a))) (q (ReplayFast.packedGroup 5 0x2a3c75b80170a86143c63287cf00262984614837500a2068c2834019801e12143e8800d002a003c004848903c6000c0038c450fb600642ae802a8033005c3e78003001e003462287db0986002400a848903c6006c1cd81ef0e32004c0038735000a0e12006c0150012006429c8019003a006c1cd800d0026163400b87cf000a1cd400f87db0bde130c1c2401f8012003c001848501f6251a00cc00d0026163400b87cf00061aec00c401d801a004c2c680170f9e007c00cc0290fb50036004800f0002005424481e30026000c24287c5116a1fbc44b88b3001a008c003880b020e1f0a006c0030012003c24288b303c6225c00a84890fde004c45a858d00360e6c00688af003a1f0c2798019014e1b9200ec005009a050c4c340198012003c00a848903c6016200bc009001e000400a848903c600140098003090a1f1404987db002e22d43f788970032163445986ab0f6e273400e880b020e1f0c003867f004d007600c8015001e0024131803a8033003c0f180030012121400b88970002005424480930fb610dc0028543003a19f41a78c6f0f6a0f5c319803d06e5005e00987d9001e10dc004801703de0074012867c802f006400d841b0012003c00080150912078c001800504ee1f143e182f5157a1edc3dc89cd0ef6146c25f8021004a009c01185a7190e0ca41ba83a30b46201c00b87dc804f000c04987db0026003c242801b0736037c3668c56804b0054009800f0006002413b853b01be0c8a010c00f086e002400080150912150c33e834100c631ba00ec009001e005424482610005006600180930049005600780190f9e10dc00a40198036000c0078485003a22c400988c3083600043e280191172167401387db188a1224010858d11821f0c2f58a1a804f00744f68019803a078c44d80030012003c24288b10036004c461841b0736008c00f8e1b0fb6130c2738bfc802b00740f1889b0026230c0018009001e1214458801b00021f1404984890fb61fcc00a8023101e137446090d700321f0a00ac01d0026000c04987db001e006c1cd81e31136230c00484851162000445c81590be2057c4d4861f156e00546cd8027175a07447a682fe802b003c001800904ee005481184791dc9009e00780091fba0004474814e803f003c00480030d760b4c16c86a4803b006c00e859b0ada004c007848508f605f400f8027166e2c32013c01b003e004c013401f801e11ec3e6401d801e007c00e8b728057004c3ec40279aaa1f6200fc00f0ada0074037801f08f6003c0048003100e2834011c5bf064d007e00980030012003c242801b073600043e28c45008603a4010847b0b1e) (q (ReplayFast.packedGroup 2 0x18cc00880070f86004c001800f001a311400280010f8a0bd435787b90ef61f6c00b87cf0036130c21d40078006003c0068c45002a002424481e3000e283400b87cf0006003c0068c450fb6012426180050032002c3b140198012003c00a848903c6006c1cd80190c3e13cc0018277001a07bc38c8485000e) (ReplayFast.packedGroup 0 0x1c3e1800f000212240f18005090a1f1417a86af0f6a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  intro h2 h58 h59 h60 h61 h63 h64 h108 h122 h123 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1263,(R u71 Z1993 71),Z2787⟩,⟨⟨(R u108 Z568 108),Z4109,(R u108 Z568 108),(R u108 Z568 108)⟩,(R u124 Z1420 124),(R u124 (R u108 Z2259 108) 124),(R u58 (R u57 Z2952 57) 58)⟩,⟨(R u65 Z837 65),Z1566,(R u63 Z2394 63),Z3469⟩,⟨Z1039,(R (R Z1772 u3 3) u33 33),Z2630,Z3775⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4053,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1321 u122 122),Z2039,Z2807⟩,⟨⟨(R Z627 u69 69),Z4130,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1466,Z2303,(R (R Z3205 u122 122) u125 125)⟩,⟨Z898,(R Z1613 u64 64),(R (R Z2461 u44 44) u64 64),Z3564⟩,⟨(R u70 Z1099 70),(R (R (R Z1823 u4 4) u34 34) u44 44),Z2663,Z3830⟩⟩,⟨⟨⟨Z460,Z4071,Z460,Z460⟩,(R Z1370 u123 123),(R u121 Z2106 121),Z2845⟩,⟨⟨(R u71 Z717 71),Z4153,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1510,Z2330,Z3306⟩,⟨(R Z947 u67 67),Z1638,(R u121 Z2523 121),Z3619⟩,⟨(R u71 Z1153 71),(R (R (R Z1875 u5 5) u33 33) u38 38),(R u124 Z2690 124),(R u2 Z3907 2)⟩⟩,⟨⟨⟨Z516,Z4091,Z516,Z516⟩,Z1402,(R Z2168 u122 122),Z2886⟩,⟨Z775,Z1530,Z2371,Z3384⟩,⟨Z984,Z1727,Z2586,Z3716⟩,⟨Z1204,(R u70 Z1938 70),(R Z2748 u125 125),Z4017⟩⟩⟩,⟨⟨⟨⟨Z187,Z4039,Z187,Z187⟩,Z1297,(R u71 Z2000 71),Z2792⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z4115,(R (R (R Z601 u5 5) u9 9) u14 14),(R (R (R Z601 u5 5) u9 9) u14 14)⟩,Z1431,(R u124 (R u108 Z2265 108) 124),(R u58 (R u57 Z2956 57) 58)⟩,⟨Z876,(R Z1583 u127 127),Z2412,Z3503⟩,⟨Z1048,Z1783,(R Z2644 u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4057,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1339,Z2051,(R u63 Z2814 63)⟩,⟨⟨(R u70 Z664 70),Z4135,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),Z2309,(R Z3210 u122 122)⟩,⟨(R (R Z924 u3 3) u17 17),Z1618,(R u108 Z2467 108),Z3575⟩,⟨Z1105,Z1829,Z2676,Z3868⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4077,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1374 u123 123),Z2117,(R Z2857 u127 127)⟩,⟨⟨(R u71 Z727 71),Z4160,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2356,(R Z3314 u127 127)⟩,⟨Z951,(R u65 Z1675 65),(R u121 Z2531 121),Z3652⟩,⟨Z1163,Z1881,Z2700,(R u2 Z3915 2)⟩⟩,⟨⟨⟨(R Z524 u67 67),Z4095,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1406,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2902⟩,⟨(R Z787 u72 72),Z1534,Z2377,Z3425⟩,⟨Z999,Z1736,(R Z2592 u122 122),Z3722⟩,⟨(R Z1213 u72 72),(R u70 Z1946 70),Z2753,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4043,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1306,Z2005,Z2797⟩,⟨⟨Z610,Z4119,Z610,Z610⟩,(R (R Z1451 u25 25) u61 61),(R u108 Z2271 108),(R u124 (R u108 Z3098 108) 124)⟩,⟨Z884,Z1587,(R Z2431 u127 127),Z3512⟩,⟨(R Z1055 u69 69),(R Z1794 u67 67),Z2648,Z3801⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4063,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1347 u59 59),(R Z2062 u72 72),(R u63 Z2821 63)⟩,⟨⟨(R u70 Z673 70),Z4141,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2317,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z929,Z1624,(R u108 Z2473 108),Z3589⟩,⟨(R u7 Z1129 7),(R u108 Z1833 108),Z2680,Z3881⟩⟩,⟨⟨⟨Z474,Z4081,Z474,Z474⟩,Z1378,(R u108 Z2147 108),Z2866⟩,⟨Z735,Z1519,Z2360,Z3324⟩,⟨(R (R Z974 u4 4) u18 18),(R u65 Z1682 65),Z2568,Z3658⟩,⟨Z1190,Z1889,Z2729,(R u2 Z3923 2)⟩⟩,⟨⟨⟨Z533,Z4100,Z533,Z533⟩,(R u124 Z1411 124),(R u108 Z2201 108),Z2909⟩,⟨(R u65 Z821 65),(R u63 Z1543 63),Z2382,Z3434⟩,⟨Z1003,(R Z1744 u66 66),(R (R Z2615 u49 49) u59 59),Z3739⟩,⟨(R u121 Z1249 121),(R u70 Z1951 70),Z2764,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4049,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1317 u122 122),Z2019,Z2803⟩,⟨⟨Z618,Z4125,Z618,Z618⟩,Z1459,(R (R Z2297 u41 41) u61 61),Z3198⟩,⟨(R Z894 u66 66),(R Z1609 u64 64),Z2444,Z3522⟩,⟨(R u70 Z1091 70),(R Z1798 u67 67),Z2654,Z3826⟩⟩,⟨⟨⟨Z453,Z4067,Z453,Z453⟩,Z1356,(R u121 Z2098 121),Z2836⟩,⟨⟨(R u70 Z679 70),Z4147,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1494,(R Z2326 u125 125),(R u124 Z3302 124)⟩,⟨Z937,Z1634,Z2485,Z3598⟩,⟨(R u71 Z1146 71),(R u108 Z1839 108),Z2685,Z3885⟩⟩,⟨⟨⟨Z506,Z4085,Z506,Z506⟩,Z1386,(R u108 Z2154 108),(R Z2881 u64 64)⟩,⟨Z758,Z1525,Z2365,Z3337⟩,⟨Z978,Z1721,Z2577,Z3707⟩,⟨Z1196,(R Z1900 u69 69),Z2739,(R u2 Z3931 2)⟩⟩,⟨⟨⟨(R (R (R Z553 u4 4) u10 10) u44 44),Z4105,(R (R (R Z553 u4 4) u10 10) u44 44),(R (R (R Z553 u4 4) u10 10) u44 44)⟩,Z1415,(R Z2222 u123 123),(R u121 Z2943 121)⟩,⟨(R u65 Z830 65),Z1561,(R u63 Z2388 63),Z3441⟩,⟨Z1032,Z1754,(R (R Z2620 u49 49) u59 59),Z3761⟩,⟨(R u121 Z1257 121),(R u7 Z1971 7),Z2783,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1269,(R u71 Z1994 71),Z2788⟩,⟨⟨(R u108 Z569 108),Z4111,(R u108 Z569 108),(R u108 Z569 108)⟩,(R u124 Z1421 124),(R u108 Z2260 108),(R u58 (R u57 Z2953 57) 58)⟩,⟨Z840,Z1571,(R u63 Z2399 63),Z3472⟩,⟨Z1041,Z1773,Z2639,Z3776⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4054,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1322,Z2040,(R u63 Z2808 63)⟩,⟨⟨(R Z628 u69 69),Z4132,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,Z2304,(R (R Z3206 u122 122) u125 125)⟩,⟨Z903,Z1614,(R u108 Z2462 108),Z3566⟩,⟨(R u70 Z1100 70),(R (R Z1824 u4 4) u44 44),Z2666,Z3831⟩⟩,⟨⟨⟨Z463,Z4072,Z463,Z463⟩,(R Z1371 u123 123),(R u121 Z2107 121),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z720 71),Z4154,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1511,Z2332,(R u124 Z3307 124)⟩,⟨(R Z948 u67 67),Z1639,(R u121 Z2525 121),Z3620⟩,⟨(R u71 Z1155 71),(R (R Z1876 u5 5) u38 38),(R u124 Z2691 124),(R u2 Z3909 2)⟩⟩,⟨⟨⟨Z519,Z4092,Z519,Z519⟩,Z1403,Z2170,Z2887⟩,⟨Z781,Z1531,Z2372,Z3385⟩,⟨Z988,Z1730,(R Z2588 u122 122),Z3718⟩,⟨Z1207,(R u70 Z1940 70),(R Z2750 u125 125),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4040,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1300,(R u71 Z2002 71),Z2793⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z4116,(R (R (R Z602 u5 5) u9 9) u14 14),(R (R (R Z602 u5 5) u9 9) u14 14)⟩,Z1436,(R u124 (R u108 Z2266 108) 124),(R u124 (R u108 Z3095 108) 124)⟩,⟨Z878,(R Z1584 u127 127),Z2419,Z3508⟩,⟨(R Z1051 u69 69),Z1784,(R Z2645 u123 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4058,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1344 u25 25) u59 59),(R Z2059 u72 72),(R u63 Z2815 63)⟩,⟨⟨(R u70 Z667 70),Z4136,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),Z2311,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z925,Z1621,(R u108 Z2468 108),Z3577⟩,⟨(R u7 Z1116 7),(R u108 Z1830 108),Z2677,Z3874⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4078,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1375,(R (R (R (R Z2139 u10 10) u34 34) u41 41) u44 44),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z729 71),Z4163,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2357,Z3318⟩,⟨Z958,(R u65 Z1676 65),(R u121 Z2532 121),Z3653⟩,⟨Z1172,Z1883,Z2703,(R u2 Z3917 2)⟩⟩,⟨⟨⟨(R Z525 u67 67),Z4096,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u124 Z1408 124),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2906⟩,⟨(R Z789 u72 72),Z1535,Z2378,Z3427⟩,⟨Z1000,(R Z1741 u66 66),(R Z2593 u122 122),Z3724⟩,⟨(R Z1214 u72 72),(R u70 Z1947 70),Z2754,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4044,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1307,Z2011,Z2800⟩,⟨⟨Z612,Z4121,Z612,Z612⟩,Z1455,Z2276,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨Z886,Z1595,(R Z2433 u127 127),Z3514⟩,⟨(R Z1056 u69 69),(R Z1795 u67 67),Z2650,Z3803⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4064,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1348 u25 25) u59 59),(R Z2063 u72 72),(R u63 Z2824 63)⟩,⟨⟨(R u70 Z674 70),Z4142,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,Z2320,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z931,Z1625,(R u108 Z2474 108),Z3591⟩,⟨(R u71 Z1139 71),(R u108 Z1834 108),(R u124 Z2681 124),Z3882⟩⟩,⟨⟨⟨Z484,Z4082,Z484,Z484⟩,Z1380,Z2148,Z2875⟩,⟨Z739,Z1520,Z2361,Z3331⟩,⟨(R (R Z975 u4 4) u18 18),(R u65 Z1684 65),Z2570,Z3660⟩,⟨Z1191,Z1890,Z2730,(R u2 Z3925 2)⟩⟩,⟨⟨⟨(R (R Z550 u10 10) u44 44),Z4102,(R (R Z550 u10 10) u44 44),(R (R Z550 u10 10) u44 44)⟩,Z1412,(R u108 Z2203 108),Z2910⟩,⟨(R u65 Z824 65),(R u63 Z1544 63),Z2383,Z3436⟩,⟨Z1004,(R Z1745 u66 66),(R (R Z2616 u49 49) u59 59),Z3758⟩,⟨(R u121 Z1251 121),Z1952,Z2780,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4050,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1318 u122 122),Z2028,Z2804⟩,⟨⟨Z619,Z4126,Z619,Z619⟩,Z1460,(R (R Z2299 u41 41) u61 61),Z3199⟩,⟨(R Z895 u66 66),(R Z1610 u64 64),(R (R Z2456 u44 44) u64 64),Z3545⟩,⟨(R u70 Z1093 70),Z1799,Z2657,Z3827⟩⟩,⟨⟨⟨Z454,Z4068,Z454,Z454⟩,Z1360,(R u121 Z2100 121),Z2838⟩,⟨⟨Z682,Z4148,Z682,Z682⟩,(R (R Z1506 u14 14) u22 22),(R Z2327 u125 125),(R u124 Z3303 124)⟩,⟨Z939,Z1635,(R u121 Z2516 121),Z3614⟩,⟨(R u71 Z1148 71),(R u108 Z1840 108),Z2686,Z3886⟩⟩,⟨⟨⟨Z510,Z4086,Z510,Z510⟩,Z1387,(R u108 Z2156 108),(R Z2883 u64 64)⟩,⟨(R (R Z763 u8 8) u14 14),Z1526,Z2366,Z3339⟩,⟨Z979,Z1722,Z2579,Z3708⟩,⟨Z1198,(R Z1901 u69 69),Z2742,(R u2 Z3935 2)⟩⟩,⟨⟨⟨(R u108 Z557 108),Z4106,(R u108 Z557 108),(R u108 Z557 108)⟩,(R u124 Z1416 124),(R u124 (R u108 Z2252 108) 124),(R u121 Z2944 121)⟩,⟨(R u65 Z832 65),Z1562,Z2389,Z3443⟩,⟨Z1034,Z1763,Z2624,Z3762⟩,⟨(R u121 Z1258 121),(R u7 Z1978 7),Z2784,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4037,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1290 u10 10) u18 18) u25 25),(R u71 Z1997 71),Z2790⟩,⟨⟨Z574,Z4113,Z574,Z574⟩,Z1422,(R u124 (R u108 Z2261 108) 124),(R u58 (R u57 Z2954 57) 58)⟩,⟨Z873,Z1572,Z2409,Z3500⟩,⟨Z1043,Z1775,(R Z2641 u123 123),Z3778⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4055,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1328,Z2045,Z2809⟩,⟨⟨(R Z631 u69 69),Z4133,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1471,Z2306,(R (R Z3207 u122 122) u125 125)⟩,⟨Z907,Z1615,Z2465,Z3572⟩,⟨(R u70 Z1102 70),(R (R (R Z1825 u4 4) u34 34) u44 44),Z2674,Z3854⟩⟩,⟨⟨⟨Z466,Z4073,Z466,Z466⟩,(R Z1372 u123 123),(R u121 Z2109 121),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z723 71),Z4156,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2335,(R u124 Z3308 124)⟩,⟨(R Z949 u67 67),(R u65 Z1670 65),(R u121 Z2528 121),Z3645⟩,⟨(R u71 Z1156 71),Z1879,(R u124 Z2693 124),(R u2 Z3911 2)⟩⟩,⟨⟨⟨(R Z521 u67 67),Z4093,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1404,Z2188,Z2889⟩,⟨Z784,Z1532,Z2374,Z3422⟩,⟨Z990,Z1731,(R Z2589 u122 122),Z3719⟩,⟨(R Z1210 u72 72),(R u70 Z1941 70),(R Z2751 u125 125),Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4041,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1301,(R u71 Z2003 71),Z2794⟩,⟨⟨Z607,Z4117,Z607,Z607⟩,Z1442,(R u124 (R u108 Z2268 108) 124),(R u124 Z3096 124)⟩,⟨Z880,(R Z1585 u127 127),Z2421,Z3509⟩,⟨(R Z1053 u69 69),Z1786,(R Z2646 u123 123),Z3791⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4059,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1345 u25 25) u59 59),(R Z2060 u72 72),(R u63 Z2817 63)⟩,⟨⟨(R u70 Z668 70),Z4138,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),Z2313,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z926,Z1622,Z2470,Z3578⟩,⟨(R u7 Z1120 7),Z1831,(R u124 Z2678 124),Z3875⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4079,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1376,(R u108 Z2144 108),Z2859⟩,⟨(R u71 Z730 71),Z1517,Z2358,Z3320⟩,⟨(R (R Z972 u4 4) u18 18),(R u65 Z1679 65),Z2537,Z3654⟩,⟨Z1181,Z1884,(R (R Z2721 u49 49) u61 61),(R u2 Z3919 2)⟩⟩,⟨⟨⟨(R Z526 u67 67),Z4097,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1409,(R (R Z2195 u44 44) u59 59),Z2907⟩,⟨(R Z790 u72 72),(R u63 Z1538 63),Z2379,Z3432⟩,⟨Z1001,(R Z1742 u66 66),Z2594,Z3733⟩,⟨(R Z1215 u72 72),(R u70 Z1949 70),Z2755,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4046,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1309,Z2016,Z2801⟩,⟨⟨Z613,Z4123,Z613,Z613⟩,Z1456,Z2278,Z3158⟩,⟨Z889,Z1601,Z2435,Z3515⟩,⟨(R u70 Z1086 70),(R Z1796 u67 67),Z2651,Z3806⟩⟩,⟨⟨⟨Z417,Z4065,Z417,Z417⟩,Z1350,(R u121 Z2093 121),Z2833⟩,⟨⟨(R u70 Z676 70),Z4143,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1485,(R Z2323 u125 125),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z933,Z1628,(R u108 Z2478 108),Z3593⟩,⟨(R u71 Z1142 71),(R u108 Z1836 108),(R u124 Z2682 124),Z3883⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z4083,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,Z1381,Z2150,Z2878⟩,⟨Z746,Z1522,Z2362,Z3333⟩,⟨(R Z976 u4 4),(R u65 Z1685 65),Z2571,Z3663⟩,⟨Z1193,Z1892,Z2733,(R u2 Z3927 2)⟩⟩,⟨⟨⟨(R (R (R Z551 u4 4) u10 10) u44 44),Z4103,(R (R (R Z551 u4 4) u10 10) u44 44),(R (R (R Z551 u4 4) u10 10) u44 44)⟩,Z1413,(R u108 Z2205 108),Z2911⟩,⟨(R u65 Z826 65),(R u63 Z1547 63),Z2384,Z3437⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z1746,(R (R Z2618 u49 49) u59 59),Z3759⟩,⟨(R u121 Z1252 121),Z1958,Z2781,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4051,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1319 u122 122),(R (R Z2034 u8 8) u38 38),Z2805⟩,⟨⟨Z622,Z4127,Z622,Z622⟩,Z1462,(R Z2300 u61 61),Z3200⟩,⟨(R Z896 u66 66),(R Z1611 u64 64),(R (R Z2458 u44 44) u64 64),Z3548⟩,⟨(R u70 Z1095 70),(R (R Z1820 u34 34) u44 44),Z2659,Z3828⟩⟩,⟨⟨⟨Z457,Z4069,Z457,Z457⟩,Z1362,(R u121 Z2102 121),Z2839⟩,⟨⟨(R u7 Z697 7),Z4149,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1508,(R Z2328 u125 125),Z3304⟩,⟨Z942,Z1636,(R u121 Z2519 121),Z3615⟩,⟨(R u71 Z1150 71),Z1848,(R u124 Z2687 124),(R u2 Z3903 2)⟩⟩,⟨⟨⟨Z512,Z4088,Z512,Z512⟩,Z1389,(R u108 Z2158 108),(R Z2884 u64 64)⟩,⟨Z766,Z1528,Z2368,Z3341⟩,⟨Z980,Z1724,Z2580,Z3710⟩,⟨Z1200,(R Z1903 u69 69),Z2745,Z4015⟩⟩,⟨⟨⟨Z559,Z4107,Z559,Z559⟩,(R u124 Z1417 124),(R u124 (R u108 Z2255 108) 124),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u65 Z834 65),Z1563,(R u63 Z2390 63),Z3445⟩,⟨Z1035,(R (R Z1768 u3 3) u33 33),Z2626,Z3763⟩,⟨(R u121 Z1260 121),(R u71 Z1988 71),Z2785,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4038,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1296,(R u71 Z1999 71),Z2791⟩,⟨⟨Z580,Z4114,Z580,Z580⟩,Z1428,(R u124 (R u108 Z2263 108) 124),(R u58 (R u57 Z2955 57) 58)⟩,⟨Z875,(R Z1582 u127 127),Z2410,Z3501⟩,⟨Z1045,Z1778,(R Z2642 u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4056,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1330,Z2049,(R u63 Z2811 63)⟩,⟨⟨(R u70 Z661 70),Z4134,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),Z2307,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z919 u3 3) u17 17),Z1617,(R u108 Z2466 108),Z3574⟩,⟨(R u70 Z1103 70),(R u108 Z1827 108),(R u124 Z2675 124),Z3861⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4075,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1373 u123 123),Z2112,(R Z2856 u127 127)⟩,⟨⟨(R u71 Z726 71),Z4158,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2341,(R u124 Z3309 124)⟩,⟨(R Z950 u67 67),(R u65 Z1673 65),(R u121 Z2529 121),Z3647⟩,⟨Z1158,Z1880,Z2696,(R u2 Z3913 2)⟩⟩,⟨⟨⟨(R Z522 u67 67),Z4094,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u124 Z1405 124),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2894⟩,⟨(R Z786 u72 72),Z1533,Z2376,Z3424⟩,⟨Z998,Z1733,(R Z2591 u122 122),Z3721⟩,⟨(R Z1212 u72 72),(R u70 Z1944 70),(R Z2752 u125 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4042,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1303,(R u71 Z2004 71),Z2796⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,(R (R Z1450 u25 25) u61 61),(R u124 (R u108 Z2269 108) 124),(R u124 (R u108 Z3097 108) 124)⟩,⟨Z882,(R Z1586 u127 127),(R Z2429 u127 127),Z3510⟩,⟨(R Z1054 u69 69),Z1789,Z2647,Z3792⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4061,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1346 u25 25) u59 59),(R Z2061 u72 72),Z2818⟩,⟨⟨(R u70 Z670 70),Z4140,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),Z2315,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z928,Z1623,(R u108 Z2472 108),Z3579⟩,⟨(R u7 Z1122 7),Z1832,Z2679,Z3880⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4080,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1377,(R u108 Z2145 108),Z2862⟩,⟨(R u71 Z732 71),Z1518,Z2359,Z3322⟩,⟨(R Z973 u18 18),(R u65 Z1681 65),(R (R (R Z2564 u18 18) u34 34) u49 49),Z3656⟩,⟨(R (R Z1187 u8 8) u22 22),Z1886,(R (R Z2722 u49 49) u61 61),(R u2 Z3921 2)⟩⟩,⟨⟨⟨Z527,Z4098,Z527,Z527⟩,(R u124 Z1410 124),(R u108 Z2200 108),Z2908⟩,⟨(R Z791 u72 72),(R u63 Z1541 63),Z2381,Z3433⟩,⟨Z1002,(R Z1743 u66 66),Z2601,Z3735⟩,⟨(R u121 Z1246 121),(R u70 Z1950 70),Z2758,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4048,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1312,Z2017,Z2802⟩,⟨⟨Z616,Z4124,Z616,Z616⟩,Z1457,Z2285,(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z892 u66 66),Z1604,Z2439,Z3517⟩,⟨(R u70 Z1089 70),(R Z1797 u67 67),Z2653,Z3823⟩⟩,⟨⟨⟨Z450,Z4066,Z450,Z450⟩,Z1353,(R u121 Z2096 121),Z2835⟩,⟨⟨(R u70 Z677 70),Z4145,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,(R Z2325 u125 125),(R u124 Z3301 124)⟩,⟨Z935,Z1630,(R u108 Z2479 108),Z3596⟩,⟨(R u71 Z1144 71),Z1837,(R u124 Z2684 124),Z3884⟩⟩,⟨⟨⟨Z503,Z4084,Z503,Z503⟩,Z1383,Z2152,(R Z2880 u64 64)⟩,⟨Z749,Z1523,Z2363,Z3335⟩,⟨(R (R Z977 u4 4) u18 18),Z1687,Z2573,Z3689⟩,⟨Z1194,Z1895,Z2736,(R u2 Z3929 2)⟩⟩,⟨⟨⟨(R (R Z552 u4 4) u44 44),Z4104,(R (R Z552 u4 4) u44 44),(R (R Z552 u4 4) u44 44)⟩,(R u124 Z1414 124),Z2209,(R u121 Z2942 121)⟩,⟨(R u65 Z828 65),(R u63 Z1552 63),(R u63 Z2385 63),Z3439⟩,⟨(R (R (R Z1027 u5 5) u17 17) u22 22),Z1751,(R Z2619 u59 59),Z3760⟩,⟨(R u121 Z1255 121),(R u7 Z1965 7),Z2782,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),Z4052,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1320 u122 122),(R (R Z2035 u8 8) u38 38),Z2806⟩,⟨⟨Z625,Z4128,Z625,Z625⟩,Z1465,(R (R Z2302 u41 41) u61 61),Z3204⟩,⟨(R Z897 u66 66),(R Z1612 u64 64),(R (R Z2460 u44 44) u64 64),Z3563⟩,⟨(R u70 Z1097 70),(R (R (R Z1821 u4 4) u34 34) u44 44),Z2660,Z3829⟩⟩,⟨⟨⟨Z459,Z4070,Z459,Z459⟩,Z1365,(R u121 Z2104 121),Z2844⟩,⟨⟨(R u71 Z714 71),Z4151,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1509,Z2329,Z3305⟩,⟨(R Z945 u67 67),Z1637,(R u121 Z2522 121),Z3616⟩,⟨(R u71 Z1152 71),Z1852,(R u124 Z2688 124),(R u2 Z3905 2)⟩⟩,⟨⟨⟨Z513,Z4090,Z513,Z513⟩,Z1392,Z2161,(R Z2885 u64 64)⟩,⟨Z768,Z1529,Z2369,Z3382⟩,⟨Z981,Z1725,Z2583,Z3712⟩,⟨Z1202,(R u70 Z1935 70),(R Z2747 u125 125),Z4016⟩⟩,⟨⟨⟨(R u108 Z566 108),Z4108,(R u108 Z566 108),(R u108 Z566 108)⟩,(R u124 Z1419 124),(R u124 (R u108 Z2257 108) 124),(R u58 (R u57 Z2951 57) 58)⟩,⟨(R u65 Z835 65),Z1565,Z2393,Z3446⟩,⟨Z1037,(R (R Z1769 u3 3) u33 33),Z2627,Z3764⟩,⟨(R u121 Z1261 121),(R u71 Z1991 71),Z2786,Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
